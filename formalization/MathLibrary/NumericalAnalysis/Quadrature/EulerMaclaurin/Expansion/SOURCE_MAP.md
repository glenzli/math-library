# 《数值分析》第九章 Euler–Maclaurin 展开

固定原书修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`。[SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl) 保存摘录哈希、锚点、精确 Lean 声明和公理依赖。

- 定义 9.1。把 Mathlib 的 Bernoulli 多项式搬到实系数并除以阶乘，验证原书的递推、零平均与唯一性。
- 命题 9.2。Mathlib 已有端点相容、反射式和高阶奇数 Bernoulli 数为零，直接在归一化下复用。
- 定理 9.3。用实际等距复合梯形定义证明式（9.1）、式（9.2）的两个显式上界，以及余项除以 $h^{2p}$ 趋于零。

[Formula.lean](Formula.lean) 使用与原书相同的带符号误差 $T_n-I$、闭区间导数延拓条件与逐单元零均值。
