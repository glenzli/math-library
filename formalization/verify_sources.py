#!/usr/bin/env python3
"""Replay pinned textbook source and Lean declaration evidence."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile


PROJECT = Path(__file__).resolve().parent
REPOSITORY = PROJECT.parent
STATUSES = {"mathlib", "proved", "partial", "pending", "correction"}
SOLUTION_STATUSES = {"conclusions_matched", "partial", "pending"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STANDARD_MODULE_PREFIXES = ("Mathlib.", "Init.")
LEAN_NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
ANCHOR_ID = re.compile(r"h-[0-9a-f]+")
AXIOM_REPORT = re.compile(
    r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE,
)


def verify_location(revision, location, blobs):
    path = PurePosixPath(location["path"])
    if path.parts[:1] != ("books",) or ".." in path.parts or path.suffix != ".md":
        raise ValueError(f"Invalid textbook source path: {path}")

    key = revision, path
    if key not in blobs:
        raw = subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=REPOSITORY)
        blobs[key] = hashlib.sha256(raw).hexdigest(), raw.splitlines(keepends=True)
    file_hash, lines = blobs[key]
    start, end = location["start_line"], location["end_line"]
    if not (1 <= start <= end <= len(lines)):
        raise ValueError(f"Invalid lines {start}–{end} in {path}")

    excerpt = b"".join(lines[start - 1:end])
    if location["file_sha256"] != file_hash or location["sha256"] != hashlib.sha256(excerpt).hexdigest():
        raise ValueError(f"Source hash mismatch at {path}:{start}")
    if location["title"] not in excerpt.decode("utf-8"):
        raise ValueError(f"Source title mismatch at {path}:{start}")
    return excerpt


def verify_anchor(anchor):
    path = PurePosixPath(anchor["path"])
    identifier = anchor["id"]
    if (path.parts[:1] != ("source-anchors",) or ".." in path.parts
        or path.suffix != ".md" or not ANCHOR_ID.fullmatch(identifier)):
        raise ValueError(f"Invalid Math Workspace anchor: {path} {identifier}")
    resolved = (PROJECT / path).resolve()
    if not resolved.is_relative_to(PROJECT / "source-anchors"):
        raise ValueError(f"Math Workspace anchor resolves outside its source root: {path}")
    raw = resolved.read_bytes()
    if (hashlib.sha256(raw).hexdigest() != anchor["sha256"]
        or not re.search(rb"#" + identifier.encode() + rb"(?![\w-])", raw)):
        raise ValueError(f"Math Workspace anchor or hash mismatch: {path} {identifier}")


def verify_index(index_paths=None):
    blobs, objects, declarations, modules = {}, set(), {}, set()
    indexed_lines = []
    for index in index_paths or [Path("SOURCE_INDEX.jsonl")]:
        path = PROJECT / index
        records = path.read_text(encoding="utf-8").splitlines()
        if not records:
            raise ValueError(f"The source index is empty: {path}")
        indexed_lines.extend((f"{path}:{number}", line) for number, line in enumerate(records, 1))
    for location, line in indexed_lines:
        record = json.loads(line)
        revision, source, status = record["revision"], record["source"], record["status"]
        locator = revision, source["path"], source["start_line"]
        if not re.fullmatch(r"[0-9a-f]{40}", revision) or locator in objects:
            raise ValueError(f"Invalid revision or duplicate object at {location}")
        if status not in STATUSES or not record["summary"].strip() or not record["review"].strip():
            raise ValueError(f"Missing status or semantic review at {location}")
        objects.add(locator)
        excerpt = verify_location(revision, source, blobs)
        anchor = record.get("anchor")
        if isinstance(anchor, dict):
            verify_anchor(anchor)
        elif anchor is not None and (not isinstance(anchor, str) or not ANCHOR_ID.fullmatch(anchor)):
            raise ValueError(f"Invalid Math Workspace anchor at {location}")

        solution = record.get("solution")
        if record["kind"] == "exercise":
            exercise_id = source["id"]
            if f'data-mb-exercise="{exercise_id}"'.encode() not in excerpt:
                raise ValueError(f"Exercise ID mismatch for {exercise_id}")
        if solution:
            answer = verify_location(revision, solution, blobs)
            if (record["kind"] != "exercise"
                or solution["for"] != source["id"]
                or f'data-mb-for="{source["id"]}"'.encode() not in answer
                or f'data-mb-solution="{solution["id"]}"'.encode() not in answer
                or solution["status"] not in SOLUTION_STATUSES
                or not solution["review"].strip()):
                raise ValueError(f"Invalid solution pairing at {location}")

        evidence = record["lean"]
        if status == "mathlib" and (
            not evidence or any(not claim["module"].startswith(STANDARD_MODULE_PREFIXES) for claim in evidence)
        ):
            raise ValueError(f"Missing Mathlib evidence at {location}")
        if status == "proved" and not any(c["module"].startswith("MathLibrary.") for c in evidence):
            raise ValueError(f"Missing Math Library evidence at {location}")
        for claim in evidence:
            name, module, axioms = claim["name"], claim["module"], set(claim["axioms"])
            if not LEAN_NAME.fullmatch(name) or not LEAN_NAME.fullmatch(module):
                raise ValueError(f"Invalid Lean declaration or module at {location}")
            if not axioms <= ALLOWED_AXIOMS or declarations.setdefault(name, axioms) != axioms:
                raise ValueError(f"Unexpected or inconsistent axiom record for {name}")
            modules.add(module)
    return len(objects), declarations, modules


def verify_declarations(declarations, modules):
    imports = [f"import {module}" for module in sorted(modules)]
    checks = [command for name in sorted(declarations)
              for command in (f"#check @{name}", f"#print axioms {name}")]
    with tempfile.TemporaryDirectory(prefix="math-library-audit-") as directory:
        audit = Path(directory) / "SourceAudit.lean"
        audit.write_text("\n".join([*imports, "", *checks, ""]), encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(audit)], cwd=PROJECT,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    observed = {name: {axiom.strip() for axiom in axioms.split(",")} if axioms else set()
                for name, axioms in AXIOM_REPORT.findall(result.stdout)}
    if observed != declarations:
        mismatches = sorted(name for name in observed.keys() | declarations.keys()
                            if observed.get(name) != declarations.get(name))
        raise ValueError(f"Axiom audit mismatch for {', '.join(mismatches)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", action="append", type=Path,
                        help="source index relative to the Lean project or an absolute path; repeat for multiple indexes")
    arguments = parser.parse_args()
    try:
        object_count, declarations, modules = verify_index(arguments.index)
        verify_declarations(declarations, modules)
        print(f"Verified source hashes for {object_count} index records and replayed axiom reports "
              f"for {len(declarations)} Lean declarations.")
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
