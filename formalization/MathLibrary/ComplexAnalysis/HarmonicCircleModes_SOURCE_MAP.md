# Harmonic circle averages and finite angular modes (Chapter 11)

Original source spans, exact revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`: 11.3 lines 34–44, example 11.7 lines 125–129, exercise 11.2 lines 160–164 and paired solution lines 860–869.

- 11.3 directly reuses Mathlib's `HarmonicOnNhd.circleAverage_eq`; angular shift and integral translation convert the standard normalized average from [0,2π] into [−π,π] for positive radius. No redundant local theorem.
- `harmonicMode_*`, `quadraticCosineSolution_*`: actual harmonic real powers, general r^n angular factor, concrete quadratic Dirichlet solution, boundary values, center and uniqueness on the closed disk.
- `mixedHarmonicSolution_*`: actual polynomial real part, planar and polar formulas, harmonicity, continuity and full closed-disk uniqueness; actual real derivatives of coordinate restrictions at zero.
- Existing Mathlib Poisson representation and sphere congruence prove uniqueness directly; no assumption of the book's general Dirichlet existence theorem.

Validation: pinned strict module build; exact source/paired answer and axioms replay; 2 proved objects, 1 exact reuse.
