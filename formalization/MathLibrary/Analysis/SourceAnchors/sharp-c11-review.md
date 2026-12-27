# 一维 C¹,¹ 数据的精确最优延拓

本批对应《数学分析》第 35 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的四个编号结论和五道配答习题。 [逐对象索引](sharp-c11-source-index.jsonl)

端点斜率包络的实际积分给出可行高度差和显式最优上界。证明覆盖内部交点、饱和端点和零常数仿射分支。闭区间用有意义的单侧导数，充分性还构造实际全轴的连续可微函数及同一导数 Lipschitz 界。

紧集点对上确界用扩展实数表示，空配对取零。真实间隙和两侧仿射扩展保持同一个 Lipschitz 常数。闭集上的有向积分余项给出真导数，点对下界证明全轴延拓达到最小值。有限有序数据只需要相邻点对，最大值在某个相邻对取得。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，20 个模块通过严格编译，包括独立导入入口。来源重放结合 9 条来源记录、5 对配答和 89 个公开声明的公理报告。Math Workspace 核验 9 项契约与 23 条锚定声明。 [稳定契约](sharp-c11-contracts.json)

```sh
lake build MathLibrary.Analysis.SharpC11.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/sharp-c11-source-index.jsonl
```
