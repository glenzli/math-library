# 第十二章　看向整个天球时，一条径向窗会留下哪些角尺度

前两章把密度沿一组近似平行的视线压成二维图像。若视野跨过整片天空，所有视线都由同一观察点向外发散，再用一张平面作 Fourier 变换就改变了几何。这里改用球谐函数来数角尺度，同时保留径向窗；三维波数并没有直接等于一个角模态，而是通过一个依赖半径的球 Bessel 核进入角谱。

## 12.1 准备一个不随方向偏好的三维随机场

设均值为零的二阶随机场 $\delta(x)$ 定义在 $\mathbb R^3$，其协方差有谱表示
$$
\mathbb E\big[\delta(x)\overline{\delta(y)}\big]
=\frac1{(2\pi)^3}\int_{\mathbb R^3}\mathcal P(|k|)\,e^{ik\cdot(x-y)}\,d^3k,
\qquad
\int_0^\infty k^2\mathcal P(k)\,dk<\infty,\quad\mathcal P\ge0 .
\tag{12.1}
$$
我们在此只讨论平直空间中的同一时刻随机场，不加沿视线演化；可由协方差的连续性知 $\delta$ 均方连续。对可积径向窗 $W:[0,\infty)\to\mathbb R$，定义角图
$$
A_W(n)=\int_0^\infty W(r)\delta(rn)\,dr,\qquad n\in\mathbb S^2.
$$
这是沿各条视线的加权积分，权重定义中已指定测度为 $dr$，不能无故再乘 $r^2$。若问题原本给的是壳层体积权，可把相应的 $r^2$ 纳入 $W$。由固定点方差有限和 $W$ 可积，上式作为均方积分存在。取标准正交归一的复球谐 $Y_{\ell m}$（球面积为 $4\pi$），令
$$
a_{\ell m}(W)=\int_{\mathbb S^2} A_W(n)\overline{Y_{\ell m}(n)}\,d\Omega(n).
$$

## 12.2 一个平面波怎样投到球谐上

记 $P_\ell$ 为 Legendre 多项式（$P_\ell(1)=1$），令
$$
j_\ell(t)=\frac1{2i^\ell}\int_{-1}^1 e^{itu}P_\ell(u)\,du .
$$
这是实变量上的球 Bessel 函数的一种积分定义；由 $P_\ell(-u)=(-1)^\ell P_\ell(u)$ 可见其为实值。以下使用球谐加法公式：
$$
\sum_{m=-\ell}^{\ell}Y_{\ell m}(n)\overline{Y_{\ell m}(k_0)}
=\frac{2\ell+1}{4\pi}P_\ell(n\cdot k_0).
$$
在 Legendre 基中展开 $u\mapsto e^{itu}$，各阶系数为 $(2\ell+1)i^\ell j_\ell(t)$，这是由 $\int_{-1}^1P_\ell^2\,du=2/(2\ell+1)$ 读出的。把 $u$ 换成 $n\cdot k_0$，从加法公式和球谐正交性得到
$$
\int_{\mathbb S^2} e^{it k_0\cdot n}\overline{Y_{\ell m}(n)}\,d\Omega(n)
 =4\pi i^\ell j_\ell(t)\overline{Y_{\ell m}(k_0)}.
\tag{12.2}
$$
这些级数只需在 $L^2$ 里展开，不必先证明其逐点求和。再由 Legendre Parseval，有 $\sum_{\ell\ge0}(2\ell+1)|j_\ell(t)|^2=1$，因为平面波在 $[-1,1]$ 上的模恒为一。

**定理 12.1（全天天球互谱）。** 写 $J_\ell^W(k)=\int_0^\infty W(r)j_\ell(kr)\,dr$。则对两个径向窗 $W,V$，
$$
\mathbb E\big[a_{\ell m}(W)\overline{a_{\ell' m'}(V)}\big]
=\mathbf1_{\{\ell=\ell',\ m=m'\}} C_\ell(W,V),\qquad
C_\ell(W,V)=\frac2\pi\int_0^\infty
                  k^2\mathcal P(k) J_\ell^W(k)J_\ell^V(k)\,dk .
\tag{12.3}
$$
相同窗的 $C_\ell(W,W)\ge0$，不同窗则可有负互谱，但满足
$|C_\ell(W,V)|^2\le C_\ell(W,W)C_\ell(V,V)$。

**证明。** 将 (12.1) 插入两角模态的协方差。由谱的可积性、两窗绝对可积，且固定的球谐在球面有界，有关积分可交换。对两球面分别应用 (12.2) 与共轭公式，再写 $d^3k=k^2\,dk\,d\Omega(k_0)$。$k_0$ 的积分使 $\ell,m$ 与 $\ell',m'$ 分别相等，否则为零；相等时两个 $i$ 的相位相消，系数 $(4\pi)^2/(2\pi)^3=2/\pi$。剩下的径向积分正是 (12.3)。对这个积分用带非负权重 $k^2\mathcal P(k)$ 的 Cauchy–Schwarz，即得互谱的界。

把窗去掉、直接观察固定半径 $r$ 的壳 $A_r(n)=\delta(rn)$ 时，证明里仅将 $J_\ell^W(k)$ 改为 $j_\ell(kr)$ 即可。角协方差也可以从这些谱恢复：
$$
\mathbb E[A_W(n)\overline{A_V(n')}]
=\sum_{\ell\ge0}\frac{2\ell+1}{4\pi}C_\ell(W,V)P_\ell(n\cdot n').
\tag{12.4}
$$
确实，对有限个 $\ell$，对向量 $(\sqrt{2\ell+1}\,j_\ell(kr))_\ell$ 用三角不等式再积 $|W|$，其范数不超过 $\|W\|_1$，所以由 (12.3) 得 $\sum_\ell(2\ell+1)C_\ell(W,W)<\infty$，互谱的相应绝对和也由 Cauchy–Schwarz 有界。加法公式给 $|P_\ell|\le1$，故右边一致收敛。其球谐系数与左边一致，两边连续，因而相等。特别地，若角协方差已知是 $G(u)$（$u=n\cdot n'$），由 Legendre 正交性也可直接写
$$
C_\ell=2\pi\int_{-1}^1 G(u)P_\ell(u)\,du .
\tag{12.5}
$$

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 由 $j_\ell$ 的积分定义求 $j_0(t),j_1(t)$，并写出它们在 $t=0$ 的值。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 若直接观察半径 $r=0$ 的壳，哪些角模态可能非零？求其非零谱与 $\mathbb E|\delta(0)|^2$ 的关系。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 用两个不同半径的薄壳构造一个 $C_0(r,s)<0$ 的例子。可以让三维谱只支撑在某一正波数附近的小区间。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 用 $W$ 与 $V$ 的互谱表达差图 $A_W-A_V$ 的角谱。固定 $\ell$，写出该谱恰为零的充要条件。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 对固定薄壳 $r$，从谱式 (12.3) 直接证明 $\sum_\ell(2\ell+1)C_\ell(r,r)/(4\pi)$ 等于单点方差，与 $r$ 无关。

</div>

[本章习题解答](SOLUTIONS.md#第十二章)
