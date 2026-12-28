# 特征零实际 sl₂ 的平凡系数 Chevalley–Eilenberg 上同调（练习29.1）

来源：《同调代数》第29章 [练习29.1](../../../books/homological-algebra/29_lie_algebra_cohomology_products_and_coefficients.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，67–71行，`ch29-ex01`，区间 SHA256 `12047939eab3acb552c62a6235482d21b8b5e4376452cd6170992eb934a984c8`，整章 SHA256 `99a8e2144330c682744c9a6bb4a3a01c6853397aa05732856de23a56e8858910`。

配对 [练习29.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十九章)，1013–1017行，`ch29-ex01-answer`，区间 SHA256 `5025dddb40cd2d0e27ddefde19dfac08f72e246eb9dcffb505a1fde13bebb109`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文 CE 公式及定义7–20行区间 SHA256 `dd271562df70208c91502ee84b09d2a7b7220473edfe5f150eb7d310c8ed5f8c`；[上一章的特征零域假设](../../../books/homological-algebra/28_chevalley_eilenberg_resolution_and_pbw_filtration.md) 第7行区间 SHA256 `50d872b902d47a7cc4b0ec737983b713d574e11113e2a7422358d0098501e913`，整章 SHA256 `a31fe6de3e25b2ab5694a220a239132f344e39a2ba6d7b9ee164254882429b86`。四个精确区间在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）与当前逐字一致。

[Lean 源码](SlTwoTrivialCohomology.lean) · [局部来源索引](SlTwoTrivialCohomology_SOURCE_INDEX.jsonl)

## 真实 Lie 代数和外幂括号同构

- L 是 Mathlib 真实 trace-zero 2×2 Lie 子代数 `LieAlgebra.SpecialLinear.sl`，不是另设结构常数的抽象类型。`coordEquiv` 真线性坐标同构，`slBasis` 给三个具体矩阵 h,e,f 的真基且 `basis_h/e/f` 验证一致。三条 `bracket_he/hf/ef` 核证实际矩阵乘法括号为 2e、−2f、h。
- `bracketAlt` 是真正交替双线性映射，经 Mathlib `exteriorPower.alternatingMapLinearEquiv` 得实际二次外幂到 L 的 `bracketMap`；`bracketMap_ι` 核证任意真实外积上的确切括号。`bracket_surj` 以实际三基向量预像证明满射（特征零使2非零）。真实外幂维数 `ext_finrank` 给二次3维，故 `bracketIso` 为真正外幂括号线性同构。

## 真实 CE 复形及全次数上同调

- `Co n` 是实际 Hom(Λ^n L,k)，即 Mathlib 外幂的真实线性对偶。`d1Equiv` 是借助实际 Λ¹L≃L 的负对偶，因此 `d1_formula` 在任意真实外积上精确给 −ω([x,y])。 `boundary_three_zero` 将三项带符号实际外积括号表达式施加真实单射 bracketMap 后使用 Lie Jacobi 关系，得该表达式为零；`d2_formula_zero` 逐任意 x,y,z 和真实二上链核验 CE 二次微分确为零。零次微分为零对应平凡作用，高次对偶外幂由 `co_subsingleton_high` 核证为零对象。
- `CE` 是实际 Mathlib CochainComplex，`d_square` 核证微分平方零；`CE_d_succ/d0_zero/d1_eq/d2_zero/CE_high_d_zero` 验证实际复形箭头与上述微分一致，`CE_d1_isIso` 核验实际一次微分同构。
- `H0Iso/H3Iso` 经实际短复形同调给真同构；`H1_zero/H2_zero/higher_zero` 经实际正合和真正零对象得真正上同调零。 `all_finrank` 精确计算任意自然次数维数，次数0、3是一维，其余为零。因此原题及配答完整数学结论得到实际核证，不只是矩阵秩或手工维数猜测。

未另声称一般 CE 与 Ext 比较或一般 Lie 代数的 CE 微分构造。未触旧受限/不一致范围。只本地冻结，06:00以后不提交不推送。
