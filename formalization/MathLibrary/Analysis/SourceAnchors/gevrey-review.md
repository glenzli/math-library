# Gevrey 局部闭合性质、解析性与精确的平坦截断阶

本批对应《数学分析》第 32 章固定修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的命题、定理、引理、推论 32.1–32.6，以及五道习题和对应解答。 [逐对象索引](gevrey-source-index.jsonl)

局部 Gevrey 谓词使用真正的无穷可微条件，并在每个紧子区间上以同一组常数控制全部导数。相加、相乘、逐阶微分和非零仿射复合保留教材的阶数。阶一与实解析的两个方向分别由 Taylor 余项和复延拓的 Cauchy 界给出。

对每个实数 `p > 0`，标准分段截断在实轴上全阶光滑，在原点平坦，并有 `1 + 1/p` 阶的全局估计。阶一的下界使用 Taylor 余项，更高的次临界阶使用较快的指数衰减与正值比较。乘积包形在两个端点保留精确阶，缩放到长度 `ℓ` 后指数常数为 `A/ℓ`。

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，18 个模块通过严格编译，包括独立导入入口。来源重放结合 11 条来源记录、5 对配答和 76 个公开声明的公理报告。Math Workspace 核验 11 项契约与 25 条锚定声明。 [稳定契约](gevrey-contracts.json)

```sh
lake build MathLibrary.Analysis.Gevrey.Replay
python3 verify_sources.py --index MathLibrary/Analysis/SourceAnchors/gevrey-source-index.jsonl
```
