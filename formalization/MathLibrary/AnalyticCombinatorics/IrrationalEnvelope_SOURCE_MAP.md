# Actual irrational-angle rational function and sharp envelopes

Three complete source objects, one worked example and two paired
exercises, chapter 5, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

- **例题 5.7:** Work with the actual rational function, polynomial numerator
  and denominator. The denominator is factored and its actual root
  multiset is computed. Both complex roots (3±4i)/25 are nonreal,
  have multiplicity one and norm 1/5; the numerator does not vanish
  at either. The exact two-term partial fraction identity holds
  everywhere the denominator is nonzero. Reuse Mathlib's genuine
  geometric series, through a continuous-linear substitution whose
  multilinear-series coefficients are explicitly verified. Their
  sum gives the actual analytic Taylor expansion of the original
  function. The exact first-quadrant argument of λ=3+4i satisfies
  the polar identity with norm 5. Its two characteristic powers
  obey an integer order-two recurrence with initial values 1,3.
  Two-step induction proves that actual Taylor coefficients equal
  the integer recurrence, and their cosine formula is verified
  via the actual complex exponential. Modulo five every positive
  index is 3. If the angle had a rational turn, its positive
  denominator index would make the coefficient a power of five,
  contradicting this modular identity. The already established
  irrational rotation tail theorem gives actual arbitrary-tail
  cosine approximations to every point of [-1,1]. Rule out every
  possible eventual period and prove the actual integer-coefficient
  bounds and both Filter.limsup and Filter.liminf. Coefficients are
  never zero; arbitrary-tail approximations still approach zero.
  The independent comparison function in the subsequent discussion
  at line 158 is not included in the frozen 127–156 source span.
- **练习 5.3:** Actual coefficient sequence is the integer power of five
  plus the above genuine Taylor coefficient, nonnegative by the
  exact bound. Add the true analytic geometric series to the above
  rational-function series; the result is the actual requested
  generating function. The normalized identity is exactly
  1+cos(nθ). Every positive integer multiple of the irrational turn
  is still irrational; actual rotation by a fixed residue angle
  preserves the arbitrary-tail density, proved using open preimages
  of a continuous real-part map on the complex unit circle.
  Therefore for every positive p and residue r the genuine
  Filter.limsup and Filter.liminf are 2 and 0. A supposed eventual
  period would induce an eventual period after subtracting 1,
  contradicted by the prior example.
- **练习 5.4:** Work with the same actual irrational angle. The double-angle
  identity gives the exact quadratic 1+x−2x² and its completed-square
  form; its values on [-1,1] have sharp bounds −2 and 9/8. Prove a
  Lipschitz bound on that interval, so arbitrary-tail approximations
  to −1 and 1/4 give both sharp limiting extrema. Actual order-filter
  limsup/liminf theorems use global bounds and arbitrary late
  approximation, not just pointwise extrema. The two phase
  contributions are genuinely coupled: on any chosen sequence
  of natural indices, convergence of the first to 1 implies
  convergence of the negative double-angle cosine to −1.
  The source explanation is thereby quantified.

The two exercises and their exact paired answers, and the original
worked example with inline solution, have 27 new anchored declarations.
DominantPoles and DominantLayers are immutable dependencies.
Mathlib standard geometric series, irrational scaling, and the previously
checked arbitrary-tail rotation result are reused. Strict scoped compile,
isolated anchor/build/dependency verification, pinned source hashes,
paired answer hashes, and named axiom replay are recorded.
No shared entry, global index, staging, commit or push.
