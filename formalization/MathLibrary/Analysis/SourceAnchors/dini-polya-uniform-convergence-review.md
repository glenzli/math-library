# 空间单调与全实轴一致收敛

Dini 定理的非降与非增两个方向直接用 Mathlib。 给实值连续函数空间配逐点序，紧空间实例和每点收敛对应正文。分别实际调用上升与下降的原 Mathlib 定理。

逐项沿空间非降，在闭区间逐点趋于连续极限时一致收敛。 紧区间的有限近邻覆盖控制左右夹逼的测点，并对有限测点选择共同时间。证明没有用到近似的连续性或序号方向单调。

Pólya 判据给出全实轴一致收敛，实际最大误差上确界趋于零。 在一个闭区间复用空间单调收敛，并用连续极限分布的两尾选择左右截点。以实际 Mathlib 概率 CDF 独立核对全部输入。

在 [0,ρ] 上 xⁿ 的准确一致误差为 ρⁿ。单位区间上的点态极限在右端点不连续，实际上不一致收敛。 最大值由右端点实现。单位区间误差上确界为一，使用靠近右端点的实际内部点完成证明。

向右移动的 Dirac 分布函数逐点趋于连续的零函数，误差上确界恒为一。 实际确认每项是 Dirac 的 Mathlib CDF，并验证点态极限、右尾不归一和不一致收敛。

[稳定来源页](42-dini-polya-uniform-convergence.md) · [逐对象索引](dini-polya-uniform-convergence-source-index.jsonl) · [契约](dini-polya-uniform-convergence-contracts.json)

```sh
lake build MathLibrary.Analysis.UniformMonotoneConvergence.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/dini-polya-uniform-convergence-source-index.jsonl
```
