# 折线对弧长的逼近：冻结来源核对

《微分几何》第一章命题 1.1（修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`）。固定 Lean 4.29.1 / Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

`Partition` 把所有严格递增、首尾为 $a,b$ 的有限序列表示为有限前缀（有限前缀以外的取值无关）。`Partition.chord_sum` 是实际向量弦长和；`mesh_lt` 意味每小段长小于指定阈值。`exists_small_mesh` 构造等分，保证任意小网格确实可达。弧长沿用 `C1Arclength.arclength` 的速率积分定义。

- `polygonal_error_uniform` 给任意足够细的分割的一致误差；先局部用基本定理、积分范数界和连续速度估计每段误差，后相邻积分与宽度求和。非正则曲线和一侧端点均允许。
- `polygonal_isLUB`、`polygonal_sup_eq` 精确给出上确界存在及等式。
- `polygonal_tendsto` 给任意指标滤子下当网格趋零时弦长和趋于积分的陈述，不假设特定等分序列。

完整核证命题 1.1，非仅某一划分特例。已隔离构建本模块及未改动的依赖 `C1Arclength`，核验原文哈希、四个声明的标准公理、稳定锚和依赖。没有改动公共入口。
