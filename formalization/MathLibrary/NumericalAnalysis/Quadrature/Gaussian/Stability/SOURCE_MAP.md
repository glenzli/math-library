# 《数值分析》第八章稳定性与连续收敛

固定原书修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`。[SOURCE_INDEX.jsonl](SOURCE_INDEX.jsonl) 保存正文与题解的摘录哈希、对象锚点和公理报告。

- 命题 8.7。固定节点与权重下的实际读数扰动，以及对任意允许次数的多项式给出的统一误差界。
- 推论 8.8。直接复用 Mathlib 的 `exists_polynomial_near_continuousMap`，其任意闭区间版本由 Bernstein 逼近导出。
- 练习 8.5 与配对解答。证明三个矩方程的充要性、两种公式的最坏扰动可达、任意常数精确的实权规则的放大量及等号条件。

全部对象对应 [Error.lean](Error.lean)。
