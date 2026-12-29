# 《数值分析》定理 11.2

[Estimate.lean](Estimate.lean) 对应原书修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的定理 11.2。[SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl) 保存原文片段哈希、稳定锚、实际 Lean 声明和公理依赖。

由实轴周期性和全纯唯一性得到整个开条带上的周期性。矩形柯西积分消去两条竖边，得到水平移线公式。在两条闭线段上取实际最大模，并按频率符号选取边界线，可得 Fourier 系数界。证明将原书归一化的积分与 Mathlib 的圆群 Fourier 系数对齐，使用其可和系数的 Fourier 展开定理。再由命题 11.1 及双侧几何级数，对所有实平移取误差上确界。
