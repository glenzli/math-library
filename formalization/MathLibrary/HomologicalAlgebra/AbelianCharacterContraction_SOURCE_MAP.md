# 阿贝尔李代数非零字符的全部次数收缩（练习29.2）

来源：《同调代数》第29章 [练习29.2](../../../books/homological-algebra/29_lie_algebra_cohomology_products_and_coefficients.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，73–77行，`ch29-ex02`，区间 SHA256 `09fb5584419b3fc506d6cc9be6b620f40cfde3420a492c0492b5ec6e5de03fe6`，整章 SHA256 `99a8e2144330c682744c9a6bb4a3a01c6853397aa05732856de23a56e8858910`。

配对 [练习29.2 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十九章)，1019–1023行，`ch29-ex02-answer`，区间 SHA256 `8003779bb830edd6b8f0e5c2bafab9a5a3b875a95c3ae4a7e8ab4af8a98c1d9b`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文公式(29.1) 7–20行区间 SHA256 `dd271562df70208c91502ee84b09d2a7b7220473edfe5f150eb7d310c8ed5f8c`。以上精确区间在固定 HEAD、严格独立数学审校冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前逐字一致。

[Lean 源码](AbelianCharacterContraction.lean) · [局部来源索引](AbelianCharacterContraction_SOURCE_INDEX.jsonl)

## 实际系数与任意次数 CE 复形

- `scalarLieRingModule/scalarLieModule` 构造真实一维标量系数李模，并证明李模所有相容性。 `exteriorDual` 是实际交替上链和实际外幂对偶的真实等价。
- `d_apply` 给任意次数、任意输入真实有符号楔积 λ∧ω；`CE_formula_zero/CE_formula_succ` 使用实际李作用与实际成对括号项对照(29.1)，证明完整公式。 `d_square` 使用 Mathlib 已有对称双线性反交替定理，而非额外假设平方零。

## 真缩并及两种字符的完全不同结论

- `contract_apply` 是实际在首向量求值的缩并；`contraction_identity` 对所有正次数、任意上链证明 ι_v d + d ι_v=λ(v)id；`contraction_degree0` 处理零次。 `exists_normalized_vector` 从非零字符推出有 λ(v)=1 的实际向量。
- `CE` 是真正 CochainComplex，`nonzero_H0/nonzero_H_succ/nonzero_H_all` 在真实复形证明实际闭元为边界，使用实际 Mathlib 正合与 homology，给所有次数真实零对象。
- `zero_d` 证明微分实际为零；`zero_H_all` 给所有次数真实上同调与实际外幂对偶同构。 `zero_no_normalized_vector/zero_H0_not_zero` 证明不能正常化并且零次上同调真正非零。
- 配对题答完整，任意域的结果包含教材特征零范围。未声称通用 CE 与 Ext 的比较定理。未重复 Mathlib 现成完整对象；复用标准交替化、外幂和短复形现有工具。29个声明实际核验，全部仅标准公理。只本地冻结，无提交推送。
