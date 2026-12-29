# Logistic maximum intervals and inverse semiflow: tenth independent batch

Frozen chapter 3 at `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Two complete source objects, one exact paired answer.

- Example 3.11: define actual denominator d=1-a+a exp(t), solution
  a exp(t)/d and time domain d>0. With the genuine factorization
  d=a(exp(t)-(1-1/a)) for a≠0, logarithm/exponential order gives
  the three exact open interval cases for a<0, 0≤a≤1, a>1. Prove the
  logarithmic pole sign and exact vanishing denominator/nonzero numerator,
  characterize the existence of zeros, and prove the constant solutions
  a=0 and a=1. Verify the original logistic ODE derivative at each time
  in the actual domain, also the exact rational derivative contribution
  a(1-a)exp(t)/d², the initial condition and open/order-connected domain.
  If an admissible longer solution contained a time outside the domain,
  order connectedness forces the actual finite pole into its time
  interval. Continuity of d*y-a exp(t) there and equality to zero on the
  original domain imply it remains zero at the pole, contrary to the
  nonzero numerator. This proves true maximality; prior actual overlap
  uniqueness and maximal comparison prove every maximal solution is
  exactly this curve on exactly this domain. Establish that the real
  unit interval is invariant for all real times and the nonnegative
  reals for all nonnegative times; instantiate the previously verified
  restriction theorem to obtain actual Mathlib Flow ℝ (Icc 0 1) and
  Flow NNReal (Ici 0). At every positive time the value is bounded by
  the strict finite upper B=exp(t)/(exp(t)-1), so the actual nonnegative
  semiflow fails surjectivity and cannot be a group of time maps.
  The pole for a=-1 excludes a global semiflow on the real line, and a=2
  excludes the full real-time original flow on the nonnegative states.
  The field x(1-x) is not globally Lipschitz, by the concrete x=L+2
  contradicting any proposed Lipschitz constant L. Lean's total division
  does not imply existence outside the verified actual positive-denominator
  time interval.
- Exercise 3.2: for positive t, prove the exact inverse algebra under
  nonnegative initial states (where the actual denominator is positive);
  b=a(exp(t)-b(exp(t)-1)). For 0≤b<B the right factor is positive,
  giving explicit unique nonnegative initial a=b/(exp(t)-b(exp(t)-1))
  whose genuine positive-time trajectory reaches b. For b≥B the strict
  upper bound rules out every nonnegative initial state. This computes
  the exact half-open image [0,B). Prove the true backward-domain
  criterion using d_b(-t) exp(t)=exp(t)-b(exp(t)-1), and when the inverse
  exists prove x_b(-t) equals the explicit inverse. At b≥B, B>1,
  hence the actual maximum interval J_b has logarithmic lower endpoint;
  that endpoint is ≥-t, with equality when b=B and strict inequality
  when b>B, so both cases have no true backward trajectory to -t. Complete
  source exercise and paired solution conclusions from actual trajectories.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Actual unique module olean compilation and independent import checked.
Source verifier passed two exact source records, one paired answer, 29
named declarations; only propext, Classical.choice, Quot.sound.
Scoped Math Workspace prepare/verify/capture/coverage: two current matched
anchors, two anchored declarations, zero unknown; build-unverified flags
refer to the unperformed fresh isolated whole-project build. Actual
module compilation and import are separate success evidence.
No proof placeholders, custom axioms, shared entry/global index change,
stage/commit/push. Previous nine candidate batches unchanged.
