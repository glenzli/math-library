# 第四十九章　无误差乘积分解与补偿 Horner 法

普通 Horner 每级乘加通常分别舍入。局部舍入误差经过后续递推传递到最终结果。若局部尾差可以精确取得，则可在普通 Horner 求值的基础上构造由这些尾差作为系数的补偿多项式，无须预先改用更高精度重算原多项式。本章在二进制就近舍入模型下推导精确残差恒等式，以及补偿求值的二阶舍入误差项。

## 49.1　融合乘加与精确乘积尾差

设 $p\ge1$ 为整数，采用 $p$ 位有效数且指数无界的理想二进制就近舍入模型，单位舍入误差 $u=2^{-p}$。$\operatorname{FMA}(a,b,c)$ 表示对实值 $ab+c$ 只作一次就近舍入，与乘积及加法分别舍入的结果不一定相同。对两个浮点输入 $a,b$，令

$$
q=\operatorname{RN}(ab),\qquad \pi=\operatorname{FMA}(a,b,-q).
$$

则在实数中 $ab=q+\pi$。只须证明尾差 $ab-q$ 可以精确表示。对于非零正浮点数，写成 $a=A2^e,b=B2^f$，其中整数 $A,B$ 各有 $p$ 位。设 $AB$ 的位数为 $\ell$，则 $p\le\ell\le2p$。精确乘积所在的规格化区间内相邻浮点数的间距为 $2^{e+f+\ell-p}$；最靠近精确乘积的浮点数不会低于该规格化区间的下端点；即使它是下一个规格化区间的起点，也仍是这个间距的整数倍。因此 $ab-q$ 是 $2^{e+f}$ 的整数倍，且该整数绝对值至多 $2^{\ell-p-1}\le2^{p-1}$。这样的整数最多需要 $p$ 位，故融合乘加结果恰为该尾差。零输入直接成立；负数输入由乘积符号对称性处理。上述论证采用指数无界的模型：实际机器上还须保证不溢出、尾差可精确表示，并保证融合乘加未被替换为分别舍入的运算。

## 49.2　Horner 法的精确补偿多项式

设 $P(x)=\sum_{i=0}^n a_i x^i$，$x,a_i$ 是可表示的浮点输入且 $n\ge1$。仍用普通 Horner：从 $h_n=a_n$ 开始，每级先令 $q_i=\operatorname{RN}(x h_{i+1})$，再令 $h_i=\operatorname{RN}(q_i+a_i)$。同时取两个尾差

$$
\pi_i=x h_{i+1}-q_i,\qquad
\sigma_i=q_i+a_i-h_i .
$$

前一个用 49.1 得到，后一尾差由 [无误差和分解](22_error_free_two_sum_and_compensated_trees.md) 取得（若使用 FastTwoSum，须先按绝对值非增顺序排列其两个输入）。逐级代入 $a_i+xh_{i+1}=h_i+\pi_i+\sigma_i$，得到严格的实数恒等式

$$
P(x)=h_0+E(x),\qquad E(x)=\sum_{i=0}^{n-1}(\pi_i+\sigma_i)x^i.
$$

两个尾差均可精确取得，但其和未必能以一个同精度浮点数表示。一个简单补偿策略先令 $d_i=\operatorname{RN}(\pi_i+\sigma_i)$，再用普通 Horner 在相同的 $x$ 处求以 $d_i$ 为系数的补偿多项式，得到 $\widehat E$；最后返回 $\widetilde P=\operatorname{RN}(h_0+\widehat E)$。

## 49.3　补偿 Horner 的误差界

以下假设 $2nu<1$（并约定零次幂为一），写 $S=\sum_i|a_i||x|^i$、$J=\sum_{i=0}^{n-1}(|\pi_i|+|\sigma_i|)|x|^i$，与 [普通 Horner 误差界](41_horner_rounding_and_polynomial_conditioning.md) 一样记 $\gamma_k=ku/(1-ku)$（要求 $ku<1$，且 $\gamma_0=0$）。在修正多项式中，先舍入各系数的尾差和，再至多执行 $2n-2$ 次舍入，得到

$$
|\widehat E-E(x)|\le \gamma_{2n-1}J .
$$

事实上可用 $\gamma_{2n-2}\sum|d_i||x|^i$ 控制 Horner 误差，再加 $\sum|d_i-(\pi_i+\sigma_i)||x|^i\le uJ$，合并两项，利用 $u+(1+u)\gamma_{2n-2}\le\gamma_{2n-1}$，即得所示误差界。

为了估计 $J$，构造非负的比较递推 $H_n=|a_n|$、$H_i=(1+u)^2|x|H_{i+1}+(1+u)|a_i|$。该递推满足 $|h_i|\le H_i$。两次舍入的尾差之和满足

$$
|\pi_i|+|\sigma_i|
\le [(1+u)^2-1]|x|H_{i+1}+u|a_i|
=H_i-|x|H_{i+1}-|a_i|.
$$

乘 $|x|^i$ 后相加，消去相继项后有 $J\le H_0-S\le ((1+u)^{2n}-1)S\le\gamma_{2n}S$。最后的合并舍入产生至多 $u|P(x)|$ 加上补偿误差的放大项，所以

$$
|\widetilde P-P(x)|
\le u|P(x)|+(1+u)\gamma_{2n-1}\gamma_{2n}S
\qquad(2nu<1).
$$

与普通 Horner 相比，对固定 $n$，与 $S$ 成正比的误差项关于单位舍入误差为二阶。然而如果 $P(x)$ 很小而 $S$ 很大，公式仍然不能无条件保证正确舍入；下一章将利用实际求值过程中的 $J$ 构造舍入证书。

## 49.4　习题

<div data-mb-exercise="ch49-ex01">

**习题 49.1（三位有效数的精确尾差）。** 在 $p=3$ 的理想模型中取 $a=b=5/4$。算出 $q$、$\pi$，并解释为什么先舍入乘积再与 $-q$ 相加只能给零。

</div>

<div data-mb-exercise="ch49-ex02">

**习题 49.2（零值的补偿恢复）。** 取 $p=4$、$x=9/8$，用普通 Horner 求 $(x-1)^2$，再用两个尾差和补偿多项式求最终结果。

</div>

<div data-mb-exercise="ch49-ex03">

**习题 49.3（尾差合并的舍入误差）。** 设 $c_i=\pi_i+\sigma_i$ 为精确系数，$d_i=\operatorname{RN}(c_i)$。从普通 Horner 界出发证明 $\gamma_{2n-1}J$ 的估计，注明 $\gamma_{2n-2}$ 与额外的一次舍入如何合并。

</div>

<div data-mb-exercise="ch49-ex04">

**习题 49.4（无抵消情形的相对误差界）。** 若 $x\ge0$，各 $a_i\ge0$ 且 $P(x)>0$，将最终误差界化为相对界。解释为什么零点附近不再能作同样的化简。

</div>

<div data-mb-exercise="ch49-ex05">

**习题 49.5（一次多项式的精确补偿）。** 对 $P(x)=a_1x+a_0$，写出精确补偿恒等式和 $|\widehat E-E|$ 最直接的界。若两个尾差的实数和可以精确表示，最终的补偿值怎样舍入？

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
