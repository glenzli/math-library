# 第一百零四章　紧 Kähler 流形上的 Monge–Ampère 方程与唯一性

在有界域上，我们用边界值与行列式比较来证明 Monge–Ampère 方程的唯一性。在紧 Kähler 流形上没有通常意义的边界，边界比较原理需要由另一种结构替代：同调类固定后，所有正势修正都具有完全相同的总体积；再通过一个全局积分分部，若两个势产生相同的体积形式，它们之差的导数就必须全部消失。这种论证说明了 Calabi 问题的唯一性为何可以归结为闭形式与正性的结合，而不需要先解决复杂的存在性估计。

## 104.1　固定 Kähler 类中的正势

设 $X$ 是紧致、连通、无边界的复 $n$ 维（$n\ge1$）Kähler 流形，固定 Kähler 形式 $\omega$。采用本书的 $\mathcal D=\frac{i}{2\pi}\partial\bar\partial$。定义光滑势的集合
$$
            \mathcal H_\omega=\{\varphi\in C^\infty(X,\mathbb R):
                                     \omega_\varphi=\omega+\mathcal D\varphi>0\}.
$$
因为 $\mathcal D\varphi$ 是精确闭 $(1,1)$ 形式，$\omega_\varphi$ 为与 $\omega$ 同 de Rham 类的 Kähler 形式。反之，第六十八章的 $dd^c$ 引理说明同类的实 Kähler 形式可写成这种形式。加入常数不改变 $\omega_\varphi$，所以方程的未知势至多唯一到加常数。$\mathcal H_\omega$ 本身是凸集（两种正形式的凸组合仍正）。

记总体积为 $V=\int_X\omega^n$（本章不除以 $n!$）。任意 $\varphi\in\mathcal H_\omega$ 都满足
$$
                         \int_X\omega_\varphi^n=V.
\tag{104.1}
$$
因为两种闭二次形式的差为 $\mathcal D\varphi$，利用形式之间的可交换性，
$$
           \omega_\varphi^n-\omega^n
             =\mathcal D\varphi\wedge
                   \sum_{j=0}^{n-1}\omega_\varphi^j\wedge\omega^{n-1-j}.
$$
求和中的形式是闭的，而 $\mathcal D\varphi=dd^c\varphi/(4\pi)$。故右侧整体为外微分，Stokes 定理给积分为零。同样可得对任意 $0\le j\le n$，
$$
                        \int_X\omega_\varphi^j\wedge\omega^{n-j}=V
\tag{104.2}
$$
通过逐一把 $\omega_\varphi$ 换成 $\omega$，或者直接利用同调类。这里的等式说明体积形式可能在局部改变，但固定类中总质量不可变化。

## 104.2　相同体积形式的两个势只能相差常数

**定理 104.1。** 若 $\varphi,\psi\in\mathcal H_\omega$ 且 $\omega_\varphi^n=\omega_\psi^n$，则 $\varphi-\psi$ 为常数。

**证明。** 记 $w=\varphi-\psi$ 及闭半正定混合形式之和
$$
                  T=\sum_{j=0}^{n-1}
                             \omega_\varphi^j\wedge\omega_\psi^{n-1-j}.
$$
则 $0=\omega_\varphi^n-\omega_\psi^n=\mathcal Dw\wedge T$。将其乘 $w$ 再积分，由 Stokes 和 $dT=0$ 得
$$
 \begin{aligned}
 0=\int_X w\,\mathcal D w\wedge T
    &=-\frac1{4\pi}\int_X dw\wedge d^cw\wedge T\\
    &=-\frac{i}{2\pi}\int_X\partial w\wedge\bar\partial w\wedge T .
 \end{aligned}
\tag{104.3}
$$
第一步的符号来自 $d(w\,d^cw\wedge T)=dw\wedge d^cw\wedge T+w\,dd^cw\wedge T$；第二步因 $dw\wedge d^cw=2i\partial w\wedge\bar\partial w$。由于 $w$ 为实函数，$i\partial w\wedge\bar\partial w$ 是秩至多一的半正定形式。当 $dw\ne0$ 时，此形式与严格正的 $(1,1)$ 形式 $\omega_\psi$ 的 $n-1$ 次方相乘，得到严格正的顶次密度，可通过对 $\omega_\psi$ 选取酉基并计算迹验证。$T$ 中确实含 $\omega_\psi^{n-1}$ 这一项，而其余各项与该半正定形式相乘也非负（86.1 节的混合正性）。

因此 (104.3) 意味着处处 $dw=0$：若某一点 $dw\ne0$，连续性会给一个正密度的开邻域，使积分严格正，矛盾。$X$ 连通，故 $w$ 常数。证毕。

于是给定正光滑体积形式 $\Omega$ 并要求 $\omega_\varphi^n=\Omega$，条件 $\int_X\Omega=V$ 是必要的；若解已经存在，则可额外规定例如 $\int_X\varphi\,\omega^n=0$，以得到唯一的势。这里只证明了必要条件和唯一性，未给出解存在性所需的 a priori 估计。

## 104.3　从指定体积到指定 Ricci 形式

在局部坐标中将 $\omega$ 写为 $(i/2\pi)\sum_{j,k}g_{j\bar k}dz_j\wedge d\bar z_k$。采用归一化后的 Ricci 形式
$$
                           \rho_\omega=-\mathcal D\log\det(g).
$$
它是全局闭实 $(1,1)$ 形式：坐标变换使 $\det g$ 乘一个非零全纯 Jacobian 模平方，取 $\mathcal D$ 后这个对数因子消失。对于两个 Kähler 形式（同类与否均可），它们的顶部体积形式之比是正光滑函数，直接相减得到
$$
              \rho_{\omega_\varphi}-\rho_\omega
                       =-\mathcal D\log\frac{\omega_\varphi^n}{\omega^n}.
\tag{104.4}
$$
若想得到目标 Ricci 形式 $\rho_\omega-\mathcal D F$，其中 $F$ 是给定实光滑函数，所要求的等式等价于
$$
                 \mathcal D\left(\log\frac{\omega_\varphi^n}{\omega^n}
                                                    -F\right)=0 .
$$
紧连通流形上的实 pluriharmonic 函数必为常数，因为在局部复直线上调和、在紧流形上达到最大值后可由最大原理推出局部常值，再由连通性得全局常值。故右式等价于 $\omega_\varphi^n=C e^F\omega^n$。由 (104.1)，唯一可能的正数 $C$ 为 $V/\int_Xe^F\omega^n$。

这说明指定同调类内的 Ricci 形式可归约为指定正体积形式的问题。深刻的 Calabi–Yau 定理（作为后续理论的外部存在性定理）断言：在紧连通 Kähler 流形上，对任意总质量为 $V$ 的光滑严格正体积形式 $\Omega$，存在 $\varphi\in\mathcal H_\omega$ 使 $\omega_\varphi^n=\Omega$。本章已给唯一性，但没有证明这个存在性部分。结合两者才可得指定 Ricci 形式的完整存在唯一结论。

## 习题

<div data-mb-exercise="ch104-ex01">

**练习 104.1。** 设 $\varphi\in\mathcal H_\omega$，直接用闭性和 Stokes 证明 $\int_X\omega_\varphi^j\wedge\omega^{n-j}=V$，其中 $0\le j\le n$。可对 $j$ 归纳。

</div>

<div data-mb-exercise="ch104-ex02">

**练习 104.2。** 在 $n=1$ 情形，$\omega_\varphi=\omega+\mathcal D\varphi$。证明相同体积形式的两势相差常数，并说明这时为何不需要混合高次外积。

</div>

<div data-mb-exercise="ch104-ex03">

**练习 104.3。** 设给定平滑正函数 $h$。若方程 $\omega_\varphi^n=h\,\omega^n$ 有解，证明必须 $\int_X h\,\omega^n=V$。特别说明当 $h$ 是常数时的唯一可能值与归一化后的势。

</div>

<div data-mb-exercise="ch104-ex04">

**练习 104.4。** 给定光滑实函数 $F$，证明在方程 $\omega_\varphi^n=e^{F+C}\omega^n$ 中，若有解，则常数 $C$ 的值唯一，并写出它。固定 $F,C$ 后再证明零平均势的唯一性。

</div>

<div data-mb-exercise="ch104-ex05">

**练习 104.5。** 设 $\varphi,\psi\in\mathcal H_\omega$，若 $\rho_{\omega_\varphi}=\rho_{\omega_\psi}$，利用 (104.4)、总质量及定理 104.1 证明两势相差常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百零四章)
