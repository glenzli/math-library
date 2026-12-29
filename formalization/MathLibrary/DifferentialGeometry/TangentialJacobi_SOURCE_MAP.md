# Differential geometry — Tangential Jacobi fields

Exercise 11.2 and its full answer, revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Exact original source/answer/context hashes in JSONL.

- The actual C² geodesic is already proved smooth; the genuine smooth tangent section (a+bt)γ̇ has actual covariant derivative bγ̇, second covariant derivative zero, and actual curvature contribution zero by first-slot alternation. No nonzero-speed assumption is needed.
- For each closed bounded subinterval of the actual open interval, `affineVariation_domain` constructs an explicit uniform slightly larger domain and sufficiently small variation parameter, with nonzero slope and all transformed times in the original interval.
- `reparamVariation` is the actual smooth map F(s,t)=γ(t+s(a+bt)). Each actual time-slice is an affine reparametrization of the original geodesic; the central slice is exactly the original restricted path.
- `reparamVariation_differential` identifies the true map differential dF(∂s) with the actual tangential Jacobi field at s=0 in the genuine curve-quotient tangent spaces. This avoids assuming the still-unverified general smooth initial-value flow of 11.3.

Pinned Lean 4.29.1 / Mathlib 5e932f97; exact original and answer source checks, isolated build, local anchor, standard axiom replay.
