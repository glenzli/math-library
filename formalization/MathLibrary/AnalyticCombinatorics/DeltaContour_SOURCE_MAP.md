# Chapter 10 Lemma 10.3: general Delta contour transfer

One complete original lemma at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03 (chapter 10 lines
42–51, domain context lines 34–39). No β>-1 assumption.

**Contour choice:** the source uses rays from 1 and a
small connecting circle. Here a rigorously equivalent
log-polar indented contour (two logarithmic spirals
joining two fixed outer-circle arcs) supplies the same
actual Cauchy contour deformation and coefficient bound.
The original geometric rays are not asserted to be
literally the paths constructed here.

* Exact equivalence between the original nonzero argument
  condition and k(Re z−1)<|Im z|, k=tan θ, is proved via
  actual complex argument sine/cosine formulas. This is an
  open star-convex domain about zero, containing the open
  unit disc.
* A genuine radial primitive on any open star-convex
  domain is constructed by the real parameter integral
  ∫₀¹ z f(tz)dt. Actual compactness supplies a uniform
  derivative bound on a closed ball times [0,1]; Mathlib
  dominated parameter differentiation and FTC prove its
  actual complex derivative equals f. No simply-connected
  primitive is assumed as a missing library axiom.
* The actual Taylor decomposition g=Σ_{j≤n}a_j z^j+
  z^(n+1)R(z) gives R analytic throughout the domain (at
  zero by genuine analytic remainder; elsewhere by the
  actual quotient). In log coordinate w, construct an
  actual primitive for g(e^w)e^(-nw): radialPrimitive R
  at e^w plus Σ_{j<n} a_j exp((j−n)w)/(j−n)+a_n w.
  Its derivative is exactly the log integrand, with
  integer exponents making all but a_n w periodic.
* For each log-affine segment w=u+tv the integral is
  precisely the actual complex Cauchy path integral
  of g(z)/z^(n+1) with real parameter derivative z'(t),
  and FTC supplies its actual endpoint difference.
  Fixed c>0 with k c<1/2, a>0 sufficiently small,
  d=1/n and b_n=(a+d)/c give four pieces: x=a for
  −π≤y≤−b_n and b_n≤y≤π, x=c|y|−d between them.
  Explicit trigonometric and exponential inequalities
  put every piece in the true Delta domain. Their log
  endpoints differ by 2πi and intermediate endpoints
  coincide, so the actual total Cauchy path integral
  equals 2πi a_n. The same identity is separately
  proved for the original inner circle |z|=exp(-1),
  giving genuine deformation equality.
* Near the singularity, w=(ct−d)±it, t≥0, and
  (d+t)/3≤‖w‖≤2t+d≤1/2. Actual complex exp estimates
  give (d+t)/6≤‖exp w−1‖≤4(d+t); parameters ensure
  these points meet the local growth bound. For arbitrary
  real β, positive/negative powers are treated
  separately, giving a constant factor times (d+t)^β.
  The log path speed is ≤2 and the exponential norm
  factor exactly exp(1−nct). Global exponential
  domination (1+u)^β≤K exp(cu/2) for u≥0, proved
  using actual asymptotic and compactness, and u=nt
  give the integrand bound D n^(-β)exp(-cnt/2).
  The true interval integral of this decaying exponential
  is at most 2/(cn); reflection handles the lower
  spiral. Each integral is O(n^(-β−1)) for all β.
* Outer arcs are contained in a single fixed compact
  subset of the Delta domain, uniformly away from 1;
  g is bounded. Actual constant-speed path estimates
  yield O(exp(-na)), and the actual exponential-versus-
  power asymptotic gives O(n^(-β−1)).
* Triangle inequality for the four actual path integrals
  and the proved exact coefficient identity give the
  complete claimed Big-O theorem with true normalized
  Taylor coefficient a_n. Neither any real-axis
  asymptotic nor Stirling is used to infer coefficients.

Pinned Lean 4.29.1 / Mathlib 5e932f97; independent anchor
build, fixed source hashes, standard axiom replay and
strict canonical compilation. The subsequent root-tree
global Delta extension and specific coefficient theorem
are not counted here.
