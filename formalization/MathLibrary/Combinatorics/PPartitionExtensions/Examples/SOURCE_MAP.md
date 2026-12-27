# 三点 V 形偏序的两种编号

例题 2.7 对应第 96–109 行。练习 2.2 对应第 121–125 行，配对解对应题解第 126–140 行。固定教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`，章和题解已与发布版本、独审结果树逐字节核对。原样章快照未识别出原生 `h-*`，索引以修订、原文区间和双哈希定位，练习与题解保留原配对标识。[教材第 2 章](../../../../../books/enumerative-algebraic-combinatorics/02_p_partitions_of_small_posets.md) · [对应题解](../../../../../books/enumerative-algebraic-combinatorics/SOLUTIONS.md)

- `v_lt_iff` 定出真实偏序的两对严格比较，`naturalLabels` 和 `changedLabels` 给出两套原标号。`extensions_iff_abc_or_bac` 穷尽线性扩张，两套标号的四个下降集合逐项验证。两条权重按扩张相加的等式复用已核验的一般分解。
- `natural_polynomial_expansion` 与 `changed_polynomial_expansion` 分别证明任意有限批次的原文多项式。固定顶点 `c` 的批次，将两个下点的选择相乘。下方批次权重的平方按相同批次和有序的两种不同批次分解，得到立方项、两批次项和三批次项。`earlier` 表示严格较早的批次，所以嵌套和的指标正是原文递增下标。
- 由两套独立取值双射，固定顶点 `c` 在第 `k` 批时，另两点的选择数分别是 `k,k` 和 `k,k−1`。以实际批次分层得到三批次总数 14 和 8。原编号的三组权重另核为 3、9、2，改编号的两组另核为 6、2。
- `natural_coeff_iij` 与 `natural_coeff_ijj` 分别核出两个不同批次的正指数为 `(2,1)`、`(1,2)` 时系数为 1、2。`natural_polynomial_changes_under_first_swap` 用真实的变量交换改名证明，至少两批时交换首两个变量改变多项式。

隔离严格编译使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。另有 6 个有限 Lean 例证，并独立枚举验证了两套编号在批次上界 0–6 时的 231 个单项式系数与 42 个顶点批次纤维。来源重放检查 49 个声明，内核公理审计覆盖 157 个声明。[Lean 模块](ThreeLabels.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../../README.md)
