# 弱奇异非线性 Volterra 方程

在因果积分中，越靠近当前时刻的输入，有时权重越大。幂型核在端点发散，但只要它仍可积，多次迭代便能把这些短时贡献合成可控的高阶积分。对非线性反馈，局部 Lipschitz 性可以保证轨道能延续到离开每个有界范围为止。另一些反馈只连续，轨道便可能在零点等待任意长的时间再启动。

## 正文

1. [弱奇异核怎样累积 Picard 迭代](01_fractional_kernel_and_picard_convergence.md)。计算核的组合与上确界估计，证明全局空间 Lipschitz 条件下任意有限区间的唯一解和误差界。
2. [局部轨道何时延续，何时会分叉](02_continuation_blowup_and_waiting_time_solutions.md)。通过截断构造最大解，比较线性增长与超线性爆破，并给出无局部 Lipschitz 性时的显式等待解。

两章各有五道配对习题，见[习题解答](SOLUTIONS.md)。

## 先修与出处

读者需要连续函数的一致范数、非负重积分换序、积分换元和 Gamma 函数的递推。积和公式使用正参数的 Euler Beta 积分。本库《积分变换与方程》第九章的标量分数积分是相关先修。[NIST DLMF 5.12.1](https://dlmf.nist.gov/5.12.E1)

本册主题属于 MSC2020 中的奇异非线性积分方程 45G05。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=117)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
