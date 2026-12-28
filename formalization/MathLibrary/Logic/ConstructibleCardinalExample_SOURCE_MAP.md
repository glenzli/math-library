# ConstructibleCardinalExample source map

Pinned original chapter revision `dea445f3a2bc0b0ee7af880891724509c0231dc1`,
`books/logic-and-set-theory/18_coherent_well_orders_and_finite_definition_trees.md`,
63–67 (exercise 18.4); chapter SHA-256
`35481331808e4119d1668040aa7674f18c316224ab4648cce3f98e2fea867b3a`.
Paired solution 1008–1012, exact all-five reviewed answer-block digest
`f398d6df9dedac73284a5c80fac8348da784d83bb4d49d0be0bd05d30a403c1d`.
See the JSONL for exact block hashes and source status.

The single original exercise object is fully represented by
`constructible_cardinal_example`. The actual constructible levels and their
external cardinalities reuse `constructible_card_eq` and
`first_birth_example`; ordinal cardinal addition, cardinal of successors and
omega, ZFSet subtype cardinality, and denumerability use Mathlib directly.
The actual ordinal omega+omega witnesses strict inclusion. For arbitrary
uncountable gamma, ordinal members genuinely belong to the layer. A
hypothetical enumeration gives actual nonempty index fibers; `Nat.find`
constructs the least index, whose equality and minimality are proved per
member. Injectivity contradicts the actual external cardinal inequality.
No internal choice-free ZF proof or membership of the enumerations in L is
claimed. This is the original external cardinality problem.

Anchor appendix L in the actual logic-and-set-theory book is a supplement for
the existing exercise, not an additional textbook chapter.
