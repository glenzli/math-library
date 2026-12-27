# 一维有限阶 Whitney 延拓

本批对应《数学分析》第 34 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的四个编号结论和五道配答习题。 [逐对象索引](finite-whitney-source-index.jsonl)

相容模是所有允许闭集点对和导数阶的实际扩展实数上确界。来自全轴光滑有限阶函数的 jet 满足右极限条件，并保留教材的阶乘定量。相邻多项式的真再中心化给出差值公式，光滑截断在闭间隙的两个端点给出全阶统一误差界。

实际延拓在紧集上取给定值，在两外射线取极值点 Taylor 多项式，在每个真间隙取截断混合。最近端点比较统一控制全部趋近方向，证明最高阶连续并逐阶实现真实导数。最高阶 Hölder 界使用同一构造，常数在任意紧集、数据与余项常数之前选定。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，20 个模块通过严格编译，包括独立导入入口。来源重放结合 9 条来源记录、5 对配答和 88 个公开声明的公理报告。Math Workspace 核验 9 项契约与 16 条锚定声明。 [稳定契约](finite-whitney-contracts.json)

```sh
lake build MathLibrary.Analysis.WhitneyFiniteOrder.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/finite-whitney-source-index.jsonl
```
