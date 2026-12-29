# Strictly stable spectrum and the actual Lyapunov matrix integral

Two complete source objects, 5.5 and 5.7, exact frozen revision
`37c3c1b29ead8fc126872ee508b73188422f7a03`. Both are **proved**, not
conditional partial results.

## 5.5: actual spectral decay, without diagonalizability

The library does not already provide the exact general nonnormal
finite-matrix decay theorem. A one-sided exponential spectral mapping
theorem is not sufficient. We use a different complete proof than the
source's triangular scaling:

- For a complex square matrix, a genuine spectral value of exp(A)
  is an eigenvalue of its true finite-dimensional linear map. Its
  nonzero eigenspace W is preserved by A since A commutes with its
  actual exponential. Restrict A to W, use the algebraically closed
  field's actual eigenvalue existence, and select a nonzero true
  eigenvector in W. Prove the exponential evaluated on this eigenvector
  equals the scalar exponential times the vector by the actual
  absolutely convergent matrix series; hence z=exp(λ), with λ a true
  spectral value of A. This is a reverse spectral mapping statement,
  not a conjectured spectral equality.
- Strictly negative real parts mean the actual spectrum of exp(A) lies
  strictly inside the unit disk. Its compact nonempty spectrum and
  actual Mathlib Gelfand formula produce N>0 for which
  ‖(exp A)^N‖<1. Choose q strictly between this norm and 1 and set
  a=−log(q)/N. For every real t≥0, decompose t=kN+r, with the natural
  floor k and remainder 0≤r<N. The true exponential addition law and
  integer powers, operator-norm power bound, and the continuous
  exponential's uniform bound on the compact remainder interval give
  M exp(−at), with M≥1.
- The original real matrix is actually complexified via entrywise
  Complex.ofReal ring hom. Its spectrum agrees exactly with complex
  characteristic-polynomial roots. Prove actual exponentiation
  commutes with that ring hom using continuity. The entrywise real-part
  map is a bona fide bounded real continuous linear left inverse on
  complexified matrices. The real Euclidean operator norm of exp(tA)
  is therefore at most a finite constant times the complex norm.
  The constants may differ from the textbook's choice but the exact
  theorem (arbitrary nonzero dimension, no diagonalizability
  assumption) is proved.

## 5.7: actual Lyapunov integral under the original spectral hypothesis

- Construct the actual real matrix Gram function F(t)=exp(tA)ᵀexp(tA)
  and actual Bochner integral over (0,∞) (single endpoint has measure
  zero). The true transpose preserves the L2 norm. The previous
  spectral decay implies absolute integrability of F, and F tends
  to zero. Its actual derivative is AᵀF+FA via actual exponential
  derivative and transpose/product calculus. The infinite-interval
  fundamental theorem plus integrable matrix multiplication yields
  AᵀP+PA=−I, with the correct sign and F(0)=I.
- Transpose is a genuine continuous linear map commuting with the
  integral, yielding symmetry. The true exp matrix is always
  invertible; every actual Gram quadratic form is positive on every
  nonzero vector. Real quadratic evaluation is an actual continuous
  linear map on the matrix space and commutes with the integral.
  Strict positivity follows from the real integral positivity theorem
  (the support is the full real line, positive restricted measure).
  This gives true Mathlib Matrix.PosDef.
- Link that actual matrix quadratic form to the true Euclidean inner
  product and show the exact trajectory norm-square integral identity.
  For the upper bound apply genuine Cauchy-Schwarz and L2 operator
  norm, L=‖P‖. On the genuine compact Euclidean unit sphere the
  continuous positive quadratic form attains m>0; scale to all
  vectors, including zero, and show m≤L. The final theorem starts
  from the original spectral hypothesis; a subordinate theorem is
  conditional on the exact exponential bound, which is now discharged
  by the first proved result.

Actual module compile and independent imported axiom/source replay
on pinned Lean 4.29.1 and Mathlib 5e932f97. The two stable local
anchors have no unknown references. No global umbrella build,
shared-index edit, or Git write.
