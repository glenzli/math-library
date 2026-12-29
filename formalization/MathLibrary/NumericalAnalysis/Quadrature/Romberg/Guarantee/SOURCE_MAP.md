# 《数值分析》推论 10.5

[ErrorBound.lean](ErrorBound.lean) 对应原书修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的推论 10.5。[SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl) 保存原文片段哈希、稳定锚、实际 Lean 声明和公理依赖。

对实际梯形误差使用 Euler–Maclaurin 展开。最高阶导数的逐点界同时控制归一化 Bernoulli 核的积分余项，以及通过微积分基本定理得到的端点导数差。任意有效 Romberg 列消去前面的项，保留余项的实际加权和。将粗网格长度换成最细网格长度，可得书中完整的常数 $K_j$ 和 $h_r^{2j+2}$ 误差界。
