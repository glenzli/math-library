# 自由结合代数两项分解的自由双模与投射性

来源：《同调代数》第 26 章 [由相邻切口生成乘法的核](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md)，定理 26.1 的证明末段（固定教材修订 `249ad7078c02f10018d18a209937d21e722cb67f`，第 23 行）。前一模块 [FreeAlgebraWordCutResolution](FreeAlgebraWordCutResolution_SOURCE_MAP.md) 已在修订 `9619e946769a296c10806867a75ce91b94ef6b4c` 独立编译并发布，证明原式（26.1）、（26.2）的张量代数实际映射、正合性和外侧作用相容性；本次完成它尚未明确构造的自由双模基和投射性。该教材章节仍与历史审校结果 `laplace-audit-s4-homological-ch25-36-20261227`（树 `073b282e641563457cc9cb02eb5a400fa84bf726`）字节一致。

[Lean 源码](FreeAlgebraBimoduleProjectivity.lean) · [局部来源索引](FreeAlgebraBimoduleProjectivity_SOURCE_INDEX.jsonl)

## 语义对应

- 对任意域、任意结合含单位 $k$-代数 $A$ 建立实际包络代数 $E=A\otimes_k A^{\mathrm{op}}$。两个坐标同构分别将切口项和标记项送到标准 $E$ 模 $E$ 与 $E\otimes_k V$。虽然由同构传递作用，但 `cut_smul_tmul`、`mark_smul_tmul` 和 `regular_bimodule_smul_tmul` 验证纯张量标量 $a\otimes c^{\mathrm{op}}$ 正是原书外侧左乘 $a$、右乘 $c$。
- 具体基 `cut_basis` 和 `mark_basis` 分别取 $1\otimes1$、$1\otimes v_i\otimes1$；`cut_basis_apply`、`mark_basis_apply` 验证这两个基公式，给出真实 `Module.Free` 和 `Module.Projective` 证明。V 有限维时即原书的有限个自由双模直和；形式化未额外要求有限维、非零维或特征零。复用 Mathlib 的 `opLinearEquiv`、张量结合交换同构、`AddEquiv.module`、`Basis.baseChange` 和自由推出投射的标准实例。
- 专化到 $A=T_k(V)$ 时，`bimodule_boundary`、`bimodule_multiplication` 是由前一模块已发布的实际映射升级的 $E$-线性映射；纯张量输入公式 `bimodule_boundary_tmul`、`bimodule_multiplication_tmul` 保持原文。终结定理 `tensor_algebra_projective_bimodule_resolution` 同时证明两项投射、左射单射、中间 $E$-线性核像相等、右射满射，不将这些性质作为假设。
- 这是原定理 26.1 的补证义务，不增加独立教材对象数量。未做后续 26.2 的 Hochschild 同调计算、平衡张量识别或 `ProjectiveResolution` 的范畴包装。无原文稳定锚的句子继续使用固定修订及字节区间。所有索引声明仅依赖允许的 `propext`、`Quot.sound`，必要时 `Classical.choice`。
