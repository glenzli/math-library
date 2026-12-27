# 临界尺寸偏置脊柱的代人数和 Gamma 弱极限

完整核验固定教材的 **命题 7.4（脊柱分布的代人数）**。

- **原树实际二阶矩。** `generation_extended_second_succ` 使用根计数分层，逐个真实 IID 后代树的第 (n) 代人数平方与不同子树的交叉项分别积分。其系数是子代实际均值及阶乘二阶矩，而非把分支过程矩递推作为前提。临界均值为1且实际方差正时，阶乘二阶矩等于实际方差、有限；归纳证明 `critical_generation_second` 为 (1+n\sigma^2) 的有限延伸矩。
- **真实标记树的尺寸偏置。** `marked_count_law_eq` 由前批实际有序前缀边缘相等导出第 (n) 代人数计数分布相等；`marked_count_integral` 使用推前测度及 withDensity 实际积分恒等式。这给出 `marked_generation_mean` 与 `marked_generation_integrable`：(widehat E Z_n=1+n\sigma^2)，真可积。
- **真实通常尺度的弱极限。** 先将此前已经严格证明的 Yaglom 条件 Laplace 极限提升为真实非负实轴上的条件弱收敛。对 (n>0,t>0) 严格验证 `marked_scaled_laplace_identity`：标记树的 (Z_n/n) 的 Laplace 积分等于 (n u_n) 乘上实际存活条件分布下 ((Z_n/n)\exp(-t Z_n/n)) 的期望。空代的乘权观察为零；观察 (x\exp(-t x)) 连续且界于 (1/t)，故直接以有界连续测试函数应用条件弱收敛，无需源证明对一般 (\phi) 的尾项截断。乘上已证明的 (nu_n\to1/a)。实际 Gamma 概率由 Mathlib 定义：shape 2、rate (r=1/a) 的真实 Gamma 测度等于 rate (r) 指数概率乘非负密度 (rx)。`gamma_two_scale_density` 严格证明其全实轴 Lebesgue 密度为 (x/a^2\exp(-x/a)\mathbf 1_{x>0})。(t=0) 两侧都等于1，整数 Laplace 测试确定非负实轴真实弱极限；连续推前得到通常实轴的真实弱极限。最后 `marked_scaled_real_law_eq` 确认实轴推前确实是实际标记空间的随机变量 (Z_n/n)，不是仅比较形式积分或假定极限。

复用 Mathlib 已有 Gamma 测度和概率性、测度推前、积分、独立性、弱收敛连续推前；未找到该实际标记 Galton–Watson 代人数及其临界 Gamma 极限的现成定理。源证明使用一般有界连续函数的尾控制，这里等价地选择有界加权 Laplace 观察并通过已核验 Laplace 确定性引出整个弱极限。不宣称后续习题已完成。

固定提交 `60824fdc9169614e9c27d38686b90b4f7387a47f`，独立审查树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 与当前第7章全文相同；固定提交只有无关练习7.3第78行不同。命题7.4第45–58行、先行第7、9–14、30行及定理7.3第32–39行逐字节一致。无现成 anchor，采用固定 Git 原字节及真实 book manifest locator；无教材、共享或旧模块改动。
