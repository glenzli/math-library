# The exponential formula on actual nonempty labelled blocks

One complete theorem (6.3), source revision
37c3c1b29ead8fc126872ee508b73188422f7a03, with exact source
paragraphs 28–33 and the contextual nonempty assumption on line 26.

* The actual indexed block data are a function from Fin k to finite label
  subsets, each nonempty, with each label belonging to exactly one subset.
  Actual structures live in the dependent product of the given labelled
  class over the actual block label types. The independent first-block/tail
  equivalence is verified, including k=0. The weighted count of all these
  actual objects is computed using the Sigma and Pi cardinality formulas,
  then the first-block equivalence, actual subset cardinality fibers,
  and the no-empty-structure assumption. The exact binomial convolution
  recurrence follows for all finite ambient label types and every subset of
  labels, and is proved equal to the genuine Nat.card, not used to define it.
  The already verified labelled-product convolution law yields the actual
  fixed-k formal power series A^k.

* The actual unordered blocks use Mathlib Finpartition, with the actual
  block-set cardinality k; local decorations are genuine objects on
  each original block's own labels. The equivalence between indexed blocks
  and partitions equipped with a bijective block numbering is constructed
  in both directions, and the further decorated equivalence explicitly
  transports the same decorations by that numbering. No identification of
  differently labelled structures is made. Mathlib's cardinality of
  equivalences of finite sets supplies precisely k! numberings; summing
  the identical per-numbering decoration counts gives the stated identity
  on the actual cardinalities. The actual unordered EGF therefore is
  A^k/k!. The empty-label zero-block result is unique for either class, and
  an actual partition cannot have more blocks than labels (each is nonempty
  and the sum of block sizes equals the total label count).
  The zero coefficients above the diagonal n<k follow for both classes.

* The bivariate marked EGF is a genuine formal PowerSeries (Polynomial ℚ)
  in z, whose coefficient polynomials in u contain exactly all actual
  normalized counts (including zero for k>n). The marked argument is
  u times the coefficient-mapped A in this actual series ring.
  Its constant coefficient vanishes; the coefficient of its k-th power
  is exactly the monomial of degree k with the corresponding coefficient
  of A^k. Mathlib's formal substitution formula, its finite support
  and the order bound on powers certify the entire finite sum at each
  z coefficient. The actual geometric outer series multiplies 1-X to 1,
  so its substitution is the genuine Mathlib invOfUnit for 1-uA.
  Substitution into the actual Mathlib rational exp series proves exactly
  exp(uA) for the unordered counts. These equalities are formal and do
  not presume convergence.

* Removing nonemptiness admits arbitrary numbers of empty blocks on
  the empty label set: the single all-empty sequence of each length is
  unchanged by every permutation of its indices. This certifies the
  relevant obstruction to a uniform factorial quotient and finite support.

34 named proof/equivalence declarations are replayed with only the standard
three Lean kernel axioms. The verified previous LabelledProducts module
is an immutable dependency. 6.4 and later objects are not counted here.
No shared entry/global index/staging/commit/push.
