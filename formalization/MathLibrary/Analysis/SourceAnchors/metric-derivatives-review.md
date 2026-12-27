# 度量导数与弧长对象核对

固定教材来自 Git 修订 `3d168f1f9c5c91646fef8acdae71728fced63090`。《数学分析》定理 28.1、推论 28.2 以及练习 28.2、28.3、28.4 已逐项匹配，本批包含三个配答的区间核验。与先前的命题 28.3、练习 28.1 和 28.5 合起来，对应第 28 章的八个编号定理、推论、命题和练习。 [逐对象索引](metric-derivatives-source-index.jsonl)

- 定理 28.1 构造可测的最小积分控制，验证实际双侧度量差商的几乎处处收敛，并对每个闭子区间证明弧长积分等式。可数标量读数来自实际紧曲线像。
- 推论 28.2 在真实弧长子类型上证明唯一 (1\)-Lipschitz 因子，保留曲线值、单位子段长度、几乎处处单位度量速度和零长度退化。
- 三道练习分别验证欧氏线段折返、平台曲线的弧长钟及 Lipschitz 读数界。读数练习还核对了竖直单位速度曲线的零横坐标读数。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，九个模块的正常 Lake 目标、严格编译与独立导入样例均通过。源索引重放了 49 个不同声明的签名和公理报告，标准依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。隔离 Math Workspace 匹配五个实际稳定锚点并捕获五项已复核的契约。推论的单位速度经弧长原函数导数间接使用定理。读数练习直接复用定理完成几乎处处存在性。 [本批契约](metric-derivatives-contracts.json)

可从 `formalization/` 复验以下作用域。公共入口的导入由共享工程维护者集成。

```sh
lake build MathLibrary.Analysis.MetricDerivative MathLibrary.Analysis.MetricArcLengthParameterization MathLibrary.Analysis.OutAndBackCurve MathLibrary.Analysis.PositivePartArclength MathLibrary.Analysis.MetricSpeedObservableComparison
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/metric-derivatives-source-index.jsonl
```
