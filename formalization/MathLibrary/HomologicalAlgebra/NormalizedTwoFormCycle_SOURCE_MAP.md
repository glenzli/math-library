# 二变量正规化反对称链与二次微分形式（练习24.1）

来源：[同调代数第24章练习24.1](../../../books/homological-algebra/24_hochschild_homology_and_connes_operator.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，70–74行，`ch24-ex01`，区间 SHA256 `f60f653be657002c46c92214f4883647203ddde817019a4bf1b6b52f0dc977a0`，固定整章 SHA256 `26e085548c12263eb672cf746ab1d4ba6f6d7b0b491f449ac332614985bc25ac`。独立审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 与当前因前部审校增加2行，题面移至72–76行，按标记提取仍逐字一致。

配对 [练习24.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十四章)，827–831行，`ch24-ex01-answer`，区间 SHA256 `d6a55a225d420d75fdd3cd22531adee79281934eb9cdb9b557d30c96b76d0c90`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。b 公式8–16行 `e8da7863e89973e129478a2ea81e9a1b75c341e55dc5269660f845f5bac99ec9`，J 公式44–52行 `53408159ff37e2a479b98f1f4f64499bc09bb58e6399264ceda0c0a0d1791e50`，三方精确相同。第7行结合性以及一般混合HKR比较/局部化论证的审校差异未采用。

[Lean 源码](NormalizedTwoFormCycle.lean) · [局部来源索引](NormalizedTwoFormCycle_SOURCE_INDEX.jsonl)

- 复用已冻结、当前完全匹配的 [TensorAlgebraHochschildOne](TensorAlgebraHochschildOne.lean) (tree `5930f4e9802d5a7dfef9317fa4455d725ae33629`，SHA256 `4e378f6e7c521cec19e149b91f84055f80e4a33b8f84d91b05e633c9c4862b66`) 与 [TensorAlgebraHochschildZero](TensorAlgebraHochschildZero.lean) (tree `0ecdb030b8a8205297466e59839b91cdae19e1f6`，SHA256 `1abce32a6be89b5bacbdc4e706c4f59555639bf3b1163b75895d01339a07595c`) 实际正规化商与微分。`chain/antiCycle` 是实际张量；`boundary_xy/yx` 展开三项，`cycle_boundary_zero` 证明真实循环。
- `wedge` 是真实 Kähler Ω1 的二次外幂交替映射，`wedgeBilinear` 证明实际双线性。`reducedD` 真正下降到内部 k·1 商，`reducedWedge/coefficient` 及张量泛性质得到实际 k-线性 `JUnnormalized/J2`，`J2_apply` 证明原公式。
- `J2_cycle` 在正式 CharZero k 下证明两项的1/2与换序符号确实得到 dx∧dy。 `formBasis/topFormBasis` 直接复用 Mathlib 实际 Kähler 基与外幂基；`topFormBasis_value/form_nonzero` 证有序基向量非零。
- 完整具体循环与映射计算。不冒认 J2 杀全部三次边界、更高 HKR、实际 HH2 类非零或 Tor 比较。35 个真实 Lean 声明、标准公理及精确来源核验；仅本地冻结，无提交推送。
