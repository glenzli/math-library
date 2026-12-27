# 临界分支过程：Yaglom 条件规模指数极限

对象：[第三章定理3.4](../../../../books/branching-processes/03_critical_branching_survival_limit.md)。固定教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；全章字节与历史独立证明审核 `review-s3-branching-processes-01-12-result`（树 `083c09d9b60ecfa0da121702cf13f266519eb53b`）和当前文件均一致。沿用书册清单定位、源行范围及两个 SHA-256，无虚构锚点。本批未修改教材。

[CriticalYaglom.lean](CriticalYaglom.lean) **实际证明完整的 Yaglom 条件分布极限**（并非只证明条件 Laplace 变换），主入口 `branching_critical_yaglom`：

$$
\mathbb P(Z_n/n\le x\mid Z_n>0)\longrightarrow 1-e^{-x/(\sigma^2/2)}
\qquad (x\ge0).
$$

假设为原单祖先 IID 自然数标签家系、均值一与正有限通常方差。Mathlib 实值方差在无穷方差时取零，前批已证明正实值方差蕴含真实有限二阶矩。无共同有限子代支撑、三阶矩、或额外分支递推假设。

## 证明链

1. **实际整代 PGF。** 定义 `generation_extended_pgf` 为真实代际人数的幂积分。根据自然数根计数的可测不交分割，利用已验证的独立标签块，经每个实际子树整个标签函数的生成幂乘积积分，得 `generation_extended_pgf_succ`。转为实生成期望，严格证明 `generation_pgf_succ`、零代与零点值、整代 PGF 迭代以及 1−Fₙ(s)=g^[n](1−s)。与前批只在 s=0 的真实灭绝递推不同，这里证明所有 s∈[0,1] 的全分布生成函数。
2. **移动起点的全部迭代。** 前批临界二阶展开给局部倒数增量 d(u)→a；对于 xₙ→0 且 n xₙ→t>0，证明一整列正迭代不超过 xₙ，以邻域统一界控制平均倒数增量，再望远镜相加得 n g^[n](xₙ)→(t⁻¹+a)⁻¹。借 exp 在0处的标准导数真实证明 n(1−exp(−t/n))→t。没有想当然交换固定步数和随 n 移动的迭代。
3. **实际条件 Laplace 变换。** `generation_survival_measure` 是实际非空代事件上的 Mathlib 条件概率测度，正性从前批证明导出。空代上 s⁰=1 包括 s=0；按实际事件积分分割得精确条件 PGF。随后将移动起点极限与前批 n P(Zₙ>0)→1/a 相除，得到 `branching_critical_conditional_laplace_limit` 对所有 t≥0 的极限 1/(1+at)，含 t=0。
4. **实际目标指数分布与弱收敛。** 使用 Mathlib 已有 rate r=1/a 的指数分布、密度、标准 Gamma 积分；证明真实指数概率法的 Laplace 变换 r/(r+t) 与期望 r⁻¹=a。将两个真实概率律推前到 [0,1]（非负变量 x↦exp(−x)，在负轴以 exp(−max{x,0}) 总化而保持目标律几乎必然不变）。条件 Laplace 在所有整数参数的收敛给每个整数幂矩收敛。对任意多项式逐项积分，再用 Mathlib 已有 Weierstrass 一致逼近及质量一的积分误差界，证明 `unitInterval_power_moments_tendsto`，进而得真实两概率律的弱收敛。此处复用标准一致逼近定理而不重复教材的 Bernstein 证明。
5. **从弱收敛到完整 CDF。** 对每个 x≥0，紧区间的反向 exp 阈值精确对应原变量≤x；目标指数律的标准 CDF 即 1−exp(−x/a)。证明变换概率律的这些阈值边界全为零测：x>0 的单点逆像是指数空间中的单点，x=0 的逆像为零及负半轴，质量同为零。应用 Mathlib Portmanteau 零边界形式，得到真正条件 CDF 在所有 x≥0 的收敛，不是假设最终分布，也不依赖弱收敛自动蕴含矩收敛这样的错误逆命题。这里以标准 Portmanteau 代替教材的连续函数上下夹逼手证。

本批只有1个新增完整 proved 原对象，39个新公开声明（31定理、8定义/类型别名）。此前已经完整的15个对象不重复；本批不声称第三章其他习题、条件矩递推、额外路径性质或其他分支领域已完成。无自定义公理、占位符或 unsafe。

## 验证

Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。精确目标独立编译（零警告）到任务私有 olean，依赖前四个已验证的同字节模块概率生成函数、真实标签家系、灭绝阈值及临界存活率；另复用 Mathlib 的独立积分、条件测度、指数分布、Weierstrass 与 Portmanteau 定理。导入独立新模块后对全部39个公开声明真实重放 `#check` 与 `#print axioms`，只用允许的 propext、Classical.choice、Quot.sound。现有 `verify_sources.verify_index` 验证唯一源对象与39个声明。未修改共享聚合入口或已释放的前批。

待聚合维护者集成后：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.CriticalYaglom
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/CriticalYaglom_SOURCE_INDEX.jsonl
```
