# 真实三次 Chevalley–Eilenberg 六项与平凡系数 Jacobi 消去（练习28.1）

来源：《同调代数》第28章 [练习28.1](../../../books/homological-algebra/28_chevalley_eilenberg_resolution_and_pbw_filtration.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，63–67行，`ch28-ex01`，区间 SHA256 `2ac5e52f03ee19999e89b6a08083c8dddc2d8b68727526b8477420e5afdf96b8`，整章 SHA256 `a31fe6de3e25b2ab5694a220a239132f344e39a2ba6d7b9ee164254882429b86`。

配对 [练习28.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十八章)，974–983行，`ch28-ex01-answer`，区间 SHA256 `02d63028c3e8ccf891755add48b5bd79e4ac814d096b0c5f0d30700ddab68bd0`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文7–21行（公式28.1）区间 SHA256 `b52aff012abcd90f8b1b1195cbab749cf584933aad96359be7f82c471778cc06`。以上精确区间在固定 HEAD、严格独立数学审校冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前逐字一致。

[Lean 源码](CETripleAugmentation.lean) · [局部来源索引](CETripleAugmentation_SOURCE_INDEX.jsonl)

- `U` 是真正的 Mathlib 包络代数，`eps` 真增广并核证在李生成元为零，`K` 是实际 UEA 与真外幂张量。 `unitAlt3` 核证真实六项在三变量多线性且重复任意两向量为零，`unitD3` 经实际外幂泛性质，`d3` 经真实张量泛性质及 UEA 乘法延拓。`d3_six_terms` 对任意 a,x,y,z 给完整六项，不只是写下一个未验证表达式。
- `balancedRel` 是平凡右作用的实际平衡关系子模（先识别 k⊗_k K=K），`balancedRel_eq_ker/augEval_surj` 证明真正增广的核与满射，`trivialTensorIso` 为真实平衡商与外幂同构。`aug_d3_six_terms` 证明真实前三项增广为零、后三项保留；`reducedD3` 由实际单位提升、d3、增广构成，`reducedD3_compat_wedge` 核证任意教材纯张量外积代表的相容。
- `d2Value` 是实际 UEA 上二次 CE 三项公式；`reducedD2_from_formula` 验证该公式经平凡系数增广和实际一次外幂同构后为负括号的真实线性映射。`nested_brackets` 给实际三个双重括号，`jacobi_cancel` 核证准确符号消去；`reduced_d_square` 核证任意纯张量外积，`reducedD_square` 核证真实全部外幂上的二次复合为零。
- 完整题答，只限练习的三次及增广后二次公式、平衡商和 Jacobi，不声称一般 CE 自由分解、PBW、Tor 比较或一般非交换平衡张量 API。58个声明真实核验证，仅标准公理，无未证占位。只本地冻结，无提交推送。
