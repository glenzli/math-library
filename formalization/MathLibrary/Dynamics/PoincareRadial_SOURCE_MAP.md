# Concrete radial annular flow and tilted-section derivative

Two complete original objects, example 4.5 and exercise 4.1 with its
paired solution, frozen at `37c3c1b29ead8fc126872ee508b73188422f7a03`.

- Use the previously checked genuine Cartesian rotation and Euclidean
  radius, never the product sup norm as physical radius. For arbitrary
  real c, construct a genuine `C1LocalFlow`: the curve is the rotating
  initial vector scaled by r(t)/r(0); the actual open domain requires
  both the initial and the evolved radius to belong to the annulus.
  Establish the actual differentiable radial formula and velocity
  equal to c(r−1)x/r+Jx, prove the field C¹ on the annulus, and prove
  the true domain-translation iff, actual time composition, initial
  values and connected time interval. These are constructed, not
  assumed. In the actual domain the radius is exactly r(t); no
  out-of-domain curve values are claimed as solutions.
- For positive radial initial point (1+s,0), the exact domain is
  |s|<ρ and |s| exp(ct)<ρ. The entire segment to a nonnegative
  integer number of turns is available iff the endpoint is interior
  (proved order-connectedness). Actual Cartesian section membership
  is equivalent to t being an integer multiple of 2π. The true
  first positive intersection, exact strict returned endpoint domain,
  unique windows around first and second full periods, fixed center,
  transversality, full return maps, small-neighborhood availability,
  derivative, and nth segment/coordinate are all checked. For c<0
  every turn is available and the deviation tends to zero; c=0 gives
  identity; c>0 and nonzero deviation strictly grows on each available
  return and some finite integer turn cannot be completed.
- For 4.1, actually differentiate the Euclidean radius along every
  affine perturbation; compute the genuine fixed-period map derivative
  A(w)=(mw₁,w₂) from the explicit curve and the calculus of quotient and
  scalar multiplication. For real b, the genuine section function is
  h=x₂−b(x₁−1). Its actual Fréchet derivative on the flow vector is 1.
  Prior verified 4.2 constructs the actual implicit C¹ local return
  branch. The actual path q(s)=(1+s,bs) lies in the section and branch
  domain near 0. Applying the actual 4.4 derivative theorem and chain
  rule yields time derivative b(m−1), returned point derivative
  (m,bm), and returned coordinate derivative m. This also implies the
  indicated nonconstant time for b≠0 and c≠0. No assumed A or return
  derivative.
- Exercise 4.2 remains uncounted: a varying angular velocity requires
  a separate real flow and true first-return branch. No claim of its
  proof here.

Independent scoped module compile and imported declaration axioms on
Lean 4.29.1/Mathlib 5e932f97. Stable local anchors and exact pinned
source/paired-solution evidence. No blanket project build or umbrella
integration and no Git write.
