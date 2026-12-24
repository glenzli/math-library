# 第四十九章　无误差乘积分解与补偿 Horner

普通 Horner 每一步通常舍入两次。最终误差里既有各步舍弃的小尾数，也有这些尾数随后被自变量乘放大的贡献。如果这些尾数能够被精确记录，那么就无需从头再用更高精度计算原多项式：可以先算通常的 Horner 值，再用第二个规模小得多的多项式修正它。本章在二进制就近舍入模型内写出精确的残差恒等式，并证明这种补偿何时把主导误差降为舍入单位的二阶量。

## 49.1 一次融合运算读出乘积尾差

使用 $p$ 位有效数、指数无界的理想二进制模型，单位舍入误差 $u=2^{-p}$。$\operatorname{FMA}(a,b,c)$ 表示对实值 $ab+c$ 只作一次就近舍入，不能用先舍入乘积、再做加法替代。对两个浮点输入 $a,b$，令

$$
q=\operatorname{RN}(ab),\qquad \pi=\operatorname{FMA}(a,b,-q).
$$

则在实数中 $ab=q+\pi$。证明只需说明剩余 $ab-q$ 本身可表示。非零正数写成 $a=A2^e,b=B2^f$，其中整数 $A,B$ 各有 $p$ 位。设 $AB$ 的位数为 $\ell\le2p$。目标乘积所在的规格化层间距为 $2^{e+f+\ell-p}$；即使最近点恰好是更高规格层的入口，也仍是这个间距的整数倍。因此 $ab-q$ 是 $2^{e+f}$ 的整数倍，且该整数绝对值至多 $2^{\ell-p-1}\le2^{p-1}$。这样的整数最多需要 $p$ 位，融合舍入不改变它。零输入和负号情形直接归结到此。不受限指数是一个明确假设：实际机器上还须保证不溢出、尾差精确可表示，以及操作没有被改写成分别舍入的乘加。

## 49.2 普通 Horner 的精确误差多项式

设 $P(x)=\sum_{i=0}^n a_i x^i$，$x,a_i$ 是可表示的浮点输入且 $n\ge1$。仍用普通 Horner：从 $h_n=a_n$ 开始，每级先令 $q_i=\operatorname{RN}(x h_{i+1})$，再令 $h_i=\operatorname{RN}(q_i+a_i)$。同时取两个尾差

$$
\pi_i=x h_{i+1}-q_i,\qquad
\sigma_i=q_i+a_i-h_i .
$$

前一个用 49.1 得到，后一个用 [无误差和分解](22_error_free_two_sum_and_compensated_trees.md) 得到（若用 FastTwoSum，则先按绝对值排序）。逐级代入 $a_i+xh_{i+1}=h_i+\pi_i+\sigma_i$，得到严格的实数恒等式

$$
P(x)=h_0+E(x),\qquad E(x)=\sum_{i=0}^{n-1}(\pi_i+\sigma_i)x^i.
$$

两个尾差各自可精确得到，但它们的和未必还是单精度浮点数。一个简单补偿策略先令 $d_i=\operatorname{RN}(\pi_i+\sigma_i)$，再用普通 Horner 在同一个 $x$ 处求 $d_i$ 的多项式，得到 $\widehat E$；最后返回 $\widetilde P=\operatorname{RN}(h_0+\widehat E)$。

## 49.3 补偿为何是二阶，而不是猜出来的

写 $S=\sum_i|a_i||x|^i$、$J=\sum_{i=0}^{n-1}(|\pi_i|+|\sigma_i|)|x|^i$，与 [普通 Horner 误差界](41_horner_rounding_and_polynomial_conditioning.md) 一样记 $\gamma_k=ku/(1-ku)$（要求 $ku<1$，且 $\gamma_0=0$）。在修正多项式中，先合尾差一次再执行 $2n-2$ 次舍入，得到

$$
|\widehat E-E(x)|\le \gamma_{2n-1}J .
$$

事实上可用 $\gamma_{2n-2}\sum|d_i||x|^i$ 控制 Horner 误差，再加 $\sum|d_i-(\pi_i+\sigma_i)||x|^i\le uJ$，组合即得上界。

为了估计 $J$，取正的比较递推 $H_n=|a_n|$、$H_i=(1+u)^2|x|H_{i+1}+(1+u)|a_i|$。它控制 $|h_i|$。两次舍入的尾差之和满足

$$
|\pi_i|+|\sigma_i|
\le [(1+u)^2-1]|x|H_{i+1}+u|a_i|
=H_i-|x|H_{i+1}-|a_i|.
$$

乘 $|x|^i$ 后相加，望远镜给 $J\le H_0-S\le ((1+u)^{2n}-1)S\le\gamma_{2n}S$。最后的合并舍入产生至多 $u|P(x)|$ 加上对修正误差的一点放大，所以

$$
|\widetilde P-P(x)|
\le u|P(x)|+(1+u)\gamma_{2n-1}\gamma_{2n}S
\qquad(2nu<1).
$$

与普通 Horner 相比，按 $S$ 放大的部分现在是二阶的。然而如果 $P(x)$ 很小而 $S$ 很大，公式仍然不能无条件保证正确舍入；下一章会用当次真正产生的 $J$ 检查这一点。

## 49.4 习题

<div data-mb-exercise="ch49-ex01">

**1. 三位有效数下的一个尾差。** 在 $p=3$ 的理想模型中取 $a=b=5/4$。算出 $q$、$\pi$，并解释为什么先舍入乘积再与 $-q$ 相加只能给零。

</div>

<div data-mb-exercise="ch49-ex02">

**2. 普通结果成了零，补偿能恢复吗？** 取 $p=4$、$x=9/8$，用普通 Horner 求 $(x-1)^2$，再用两个尾差和补偿多项式求最终结果。

</div>

<div data-mb-exercise="ch49-ex03">

**3. 合尾差是一个真实的舍入。** 设 $c_i=\pi_i+\sigma_i$ 为精确系数，$d_i=\operatorname{RN}(c_i)$。从普通 Horner 界出发证明 $\gamma_{2n-1}J$ 的估计，注明 $\gamma_{2n-2}$ 与额外的一次舍入如何合并。

</div>

<div data-mb-exercise="ch49-ex04">

**4. 无抵消时剩下多少误差？** 若 $x\ge0$，各 $a_i\ge0$ 且 $P(x)>0$，将最终误差界化为相对界。解释为什么零点附近不再能作同样的化简。

</div>

<div data-mb-exercise="ch49-ex05">

**5. 只有一级时如何读两个尾差。** 对 $P(x)=a_1x+a_0$，写出精确补偿恒等式和 $|\widehat E-E|$ 最直接的界。若两个尾差的实数和本身可表示，最终的补偿值怎样舍入？

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
