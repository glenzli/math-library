# Compact continuation: sixth independent batch

Frozen chapter 3 at `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Lemma 3.4, exact lines 42–44: both finite endpoints of the genuine maximal
open interval force departure from every compact subset of the admissible
state domain on every prescribed tail. The opposite endpoint may be infinite.
The result is a little stronger than the source's compact subinterval form.

Proof route: for every admissible state choose a closed ball within the
intersection of the state domain and its local Lipschitz neighborhood, and
derive an actual Picard–Lindelöf instance for initial points in a smaller
ball with a strictly positive common time interval. Reuse the Mathlib
Picard fixed-point theorem, including its range bound, and explicitly
construct the actual scalar solution and prove its state-space membership
and derivative. Compact induction combines local durations using minimum.
The earlier maximal-domain and time-translation theorems then force any
time within this common duration of a visited state to belong to the
actual maximal interval. Approaching a finite supremum or infimum closer
than that duration from a compact state would put the endpoint in its open
interval, a contradiction. This proves both directions without assuming
the existence of an endpoint limit or of an extension.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Focused actual module compilation and exact source-hash/axiom verifier passed:
one original source object, four declarations, only standard propext,
Classical.choice and Quot.sound axioms. Isolated Math Workspace verify/capture
reported one current matched anchor, one anchored declaration, zero unknown;
its capture reports build-unverified because a fresh isolated project build
was not run; the actual module (inside the pinned existing Lake environment)
was compiled to an olean and imported in a separate axiom replay.
No custom axiom or proof placeholders, no shared entry or index change,
no stage/commit/push. Previous five source module hashes matched their
earlier evidence. The adjacent 3.6 (joint continuity on maximum domain),
3.8 (general restrictions), 3.9 (global Lipschitz flow) remain unclaimed.
