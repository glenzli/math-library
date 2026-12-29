# Nonlinear exponential sinks and the Lyapunov equation criterion

Two complete source objects, theorem 5.8 and exercise 5.2 with paired
answer, frozen at `37c3c1b29ead8fc126872ee508b73188422f7a03`.

- Theorem 5.8: actual real Euclidean space, open domain, C¹ vector
  field, actual equilibrium, actual Fréchet derivative represented by
  the matrix inverse of the Euclidean operator equivalence. The actual
  local-flow record embodies only the explicit external finite-dimensional
  local-flow theorem 5.1; the conclusion of global positive availability
  is not a premise. Apply the independently verified general spectrum
  result 5.5 and matrix construction 5.7 to the true derivative matrix,
  with the original complex spectral condition. Fréchet little-o gives
  the actual closed inner ball where the residual norm is at most
  ‖x−p‖/(4L). The actual scalar energy derivative is derived by inner
  product, real matrix adjoint and true differential law, and has the
  stated ≤−‖x−p‖²/2 estimate; its exponential weighting is nonincreasing
  over any actually available segment within that ball.
- A genuine first crossing of the radius is constructed by the
  intermediate value theorem and compact minimum of the closed set of
  crossing times in the actual available segment. Its prior segment is
  inside the closed ball; the true energy estimate contradicts reaching
  radius R for a starting point in the chosen ρ=(R/2)√(m/L) ball.
  Therefore each available positive time stays strictly within distance
  R/2 and the true energy bound holds throughout. The compact
  continuation theorem 5.2 gives the entire nonnegative time domain.
  The actual energy bounds and real square-root/inverse identities give
  true C=√(L/m), γ=1/(4L) and the exact definition of exponential
  stability, not merely decay on a postulated existing orbit.

- Exercise 5.2: existence from the preceding fully proved 5.7.
  For two arbitrary real solutions (not presumed symmetric), their
  difference D solves the true homogeneous matrix equation. Actual
  matrix exponential and product/transpose derivative yield derivative
  Eᵀ(AᵀD+DA)E=0 for EᵀDE. The genuine derivative-zero constancy theorem
  gives D as its value for every real time; 5.5 in actual operator norm
  shows it tends to zero. Therefore D=0, giving uniqueness among all
  real matrices.
- Reverse direction starts only from true Matrix.PosDef P and the
  actual matrix equation. For each complex eigenvalue of the actual
  complexification of A, choose its genuine nonzero eigenvector.
  Entrywise real/imaginary formulas show Re(z*Pz) equals xᵀPx+yᵀPy,
  and positivity follows because at least one real vector is nonzero.
  Map the real matrix equation via actual complexification, and
  compute actual conjugate-transpose products with the eigenvector;
  get (conj λ+λ) z*Pz=−z*z, giving Reλ<0 by real parts and strict
  positivity (also for the identity matrix). No symmetry assumption
  in forward uniqueness and no spectral assumption in the reverse
  direction. The implications match the original source and paired
  solution completely.

Actual new module compile under Lean 4.29.1/Mathlib 5e932f97 and
independent imported declaration axiom/source replay. Isolated local
anchors; no shared umbrella or Git write.
