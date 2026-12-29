# Finite labelled classes and actual labelled products

Two complete source objects from chapter 6, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

- **Definition 6.1:** An actual finite-valued labelled class assigns
  a structure type to each finite label type; relabelling is a
  structure equivalence for each label equivalence, respecting the
  identity and composition. Cardinalities over finite label types
  are invariant under the actual relabelling equivalence and hence
  depend only on their cardinality. This does not identify or
  quotient structures with different labels. The formal EGF is
  an actual Mathlib rational formal power series with coefficient
  the actual count divided by the factorial. Recover every count
  exactly by multiplication by its factorial, including the empty
  label set. No analytic hypothesis is made.
- **Proposition 6.2:** For an arbitrary finite label type, the
  actual dependent pair consists of the chosen left label subset,
  an actual structure over that subset, and an actual structure
  over its complement. The type is finite, remembers all the data
  of the ordered disjoint decomposition and includes empty parts.
  Its count is computed via Sigma-cardinality and product-cardinality
  by partitioning the index set according to the cardinality of
  the actual left subset; each fibre is identified with the
  corresponding powersetCard and has the Mathlib binomial
  cardinality. The exact coefficient law follows by multiplication
  of genuine formal power series and the standard factorial
  identity for binomial coefficients. In particular the counted
  product is not defined by its convolution or generating series.

The source uses an arbitrary finite label set; its Lean presentation
uses Type-level finite types, which include a representative Fin n
for every finite cardinality. The actual structure types retain
their given labels. The fixed-k and arbitrary-block sequence/set
constructions and outer structure composition from 6.3/6.4 are
not counted in this batch.

All 8 named declarations use only the allowed Lean kernel axioms.
No shared entry, global source index, staging, commit or push.
