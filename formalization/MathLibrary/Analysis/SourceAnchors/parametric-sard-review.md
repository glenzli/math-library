# 参数 Sard 与一般距离临界点

本批对应《数学分析》第 37 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的三个编号结论和五道配答习题。 [逐对象索引](parametric-sard-source-index.jsonl)

总导数满射时，核上的参数投影由实际块分解给出满射判据。实际局部零集的参数化覆盖完整零纤维，并在每个图点将切空间刻画为总导数的核。将该图投向参数空间，使用光滑 Sard 与可数局部覆盖证明异常集零测。量化使用参数开集上的限制体积，源维较小时实际满射条件不可能成立。

紧无边界嵌入流形采用开环境坐标的光滑展平图表示。浸入点的距离梯度对参数的导数是负伴随，实际总导数因此满射。利用紧性选有限图覆盖，再对这些图的几乎处处结论取交。局部梯度的零集闭于嵌入集，可逆导数经逆函数定理使临界点孤立。实际重叠图的二阶链式法则在临界点只留下合同变换，因此 Hessian 在任一图中可逆。

单位圆习题使用实际周期角度、二阶导和取到的最值。单位球面习题使用实际流形微分、单位速度大圆与极点处的坐标 Hessian。 [稳定来源页](31-parametric-sard-and-distance.md) · [契约](parametric-sard-contracts.json)

Lean 4.29.1 和固定的 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，22 个模块及独立读者用例通过严格编译。来源重放核对 8 个对象、5 对题答和 98 条公开声明的公理报告。Math Workspace 核对 8 项契约与 26 条锚定声明。

```sh
lake build MathLibrary.Analysis.ParametricSard.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/parametric-sard-source-index.jsonl
```
