# 非阿基米德 Banach 空间的级数收敛与重排

Lean 下标 j 对应教材下标 j+1。教材的前 N 项是 Finset.range N，尾和由 j↦x(j+N) 枚举，等价于自然数补集 n∉Finset.range N。连续部分和的相邻差给出项趋零，再用 Mathlib 的超度量可和性判据得到同值的 HasSum。Equiv.hasSum_iff 与 Equiv.tsum_eq 处理任意自然数排列。hasSum_nat_add_iff' 识别真实尾和，IsUltrametricDist.norm_tsum_le 给出尾界。严格重放核验了尾部范数上有界和 N=0 的空前缀边界。

零趋向及可和性复用 `NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero`。有序部分和由 `HasSum.tendsto_sum_nat` 与 `Summable.hasSum_iff_tendsto_nat` 对接。自然数排列复用 `Equiv.hasSum_iff` 与 `Equiv.tsum_eq`。

`hasSum_nat_add_iff'` 给出总和减去有限前缀的实际尾和，`IsUltrametricDist.norm_tsum_le` 给出范数上界。

[第 07 编号页](../../../source-anchors/book-msc-46-non-archimedean-banach-spaces/07-ultrametric-series-convergence-and-tail.md#h-dbb2cf8893ce1144)与[源索引](SOURCE_INDEX.jsonl)记录原文和固定 Mathlib 版本的声明。
