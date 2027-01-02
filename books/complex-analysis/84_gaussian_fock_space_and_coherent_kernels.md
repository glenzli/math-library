# 第八十四章　Gauss 加权 Fock 空间、相干核与酉平移

Gauss 加权 Fock 空间由在整个复平面上全纯、且关于 Gauss 权平方可积的函数构成。与有界域上的 Bergman 空间相似，它具有 Hilbert 空间结构和再生核；但其积分遍及全平面，相应的幂函数范数具有阶乘权重。本章给出 Fock 空间的正交归一基、点值泛函的精确范数与归一化再生核的重叠公式，并构造保持加权范数的酉平移及其复合关系。

## 84.1 单项式正交基与系数范数

设 $\alpha>0$，定义

$$
\mathcal F_\alpha^2=
\left\{F\text{ 在 }\mathbb C\text{ 上全纯}:
\|F\|_\alpha^2=\frac{\alpha}{\pi}\int_\mathbb C |F(z)|^2e^{-\alpha|z|^2}dA(z)<\infty\right\}.
$$

在此空间中定义内积 $\langle F,G\rangle_\alpha=(\alpha/\pi)\int_{\mathbb C}F(z)\overline{G(z)}e^{-\alpha|z|^2}\,dA(z)$，取第一个变量线性的约定。该积分由 Cauchy–Schwarz 不等式绝对收敛，其诱导的范数即上述加权范数。若 $F(z)=\sum_{n\ge0}a_n z^n$，圆上的幂函数正交给出径向积分恒等式

$$
\|F\|_\alpha^2
=2\alpha\sum_{n=0}^\infty |a_n|^2\int_0^\infty r^{2n+1}e^{-\alpha r^2}\,dr
=\sum_{n=0}^\infty |a_n|^2\,\frac{n!}{\alpha^n}.
$$

在每个固定圆周上，幂级数一致收敛，故可先对有限和应用角向正交公式再取极限。径向积分与非负级数求和的交换由单调收敛定理保证。令 $s=\alpha r^2$，并通过分部积分得到 $\int_0^\infty s^n e^{-s}\,ds=n!$，即得相应的系数权重。

反过来，每个平方可和的序列 $(c_n)$ 都给一个整函数

$$
F(z)=\sum_{n=0}^\infty c_n e_n(z),
\qquad e_n(z)=\frac{\alpha^{n/2}z^n}{\sqrt{n!}}.
$$

由 Cauchy–Schwarz 不等式及 $\sum|e_n(z)|^2=e^{\alpha|z|^2}$，所得级数局部一致收敛。系数范数恒等式表明该对应为 $\ell^2$ 到 $\mathcal F_\alpha^2$ 的满等距映射，故空间完备，且 $(e_n)$ 构成正交归一基。参数 $\alpha$ 决定各单项式的归一化尺度。

## 84.2 再生核、评价范数与相干核

对 $w\in\mathbb C$，点值泛函的表示元是

$$
K_w(z)=\sum_{n=0}^\infty \overline{e_n(w)}e_n(z)=e^{\alpha z\overline w}.
$$

由于 $\sum_n |e_n(w)|^2=e^{\alpha|w|^2}<\infty$，归一基系数 $\overline{e_n(w)}$ 平方可和，故 $K_w\in\mathcal F_\alpha^2$。再由 Cauchy–Schwarz 不等式知系数配对绝对收敛，并由系数内积得 $F(w)=\langle F,K_w\rangle_\alpha$，而 $\|K_w\|_\alpha^2=K_w(w)=e^{\alpha|w|^2}$，所以

$$
|F(w)|\le e^{\alpha|w|^2/2}\|F\|_\alpha.
$$

非零函数在不等式中取等，当且仅当它是 $K_w$ 的非零常数倍。因此，上述点值估计给出了点值泛函范数的精确值。取等函数随评价点 $w$ 变化；不同 $w$ 所对应的再生核一般不共线。

把 $K_w$ 归一化为 $k_w=e^{-\alpha|w|^2/2}K_w$，则

$$
\langle k_w,k_v\rangle_\alpha=
e^{\alpha v\overline w-\alpha(|v|^2+|w|^2)/2},\qquad
|\langle k_w,k_v\rangle_\alpha|
=e^{-\alpha|v-w|^2/2}.
$$

上述公式说明，归一化再生核之间的内积模随评价点距离呈 Gauss 型衰减。再生性质还给出如下范数积分恒等式：

$$
\frac{\alpha}{\pi}\int_\mathbb C
|\langle F,k_w\rangle_\alpha|^2\,dA(w)=\|F\|_\alpha^2.
$$

因此，利用归一化再生核的连续族即可通过该积分恢复函数的空间范数，而不必先将函数展开为离散正交基上的系数。

## 84.3 加权酉平移及其复合律

通常的 $F(z-w)$ 改变积分中的 Gauss 权。定义

$$
(T_wF)(z)=e^{\alpha z\overline w-\alpha|w|^2/2}F(z-w).
$$

计算模的平方与权的乘积：

$$
|T_wF(z)|^2 e^{-\alpha|z|^2}=|F(z-w)|^2 e^{-\alpha|z-w|^2}.
$$

因此 $T_w$ 保范，且 $T_{-w}$ 为逆，所以是酉算子。它把常数函数 $1$ 送到 $k_w$。两个平移复合则满足

$$
T_uT_v=e^{-i\alpha\operatorname{Im}(u\overline v)}\,T_{u+v}.
$$

该乘子的模为一，因此直接写成 $T_uT_v=T_{u+v}$ 一般不成立，必须保留依赖平移顺序的相位因子。直接计算时附加指数为 $-\alpha u\overline v+\alpha\operatorname{Re}(u\overline v)$，其来源是第二个指数补偿因子在 $z-u$ 而非 $z$ 处取值。

## 84.4 与 Hardy、Bergman 空间的比较

在单位圆盘上的平方可积 Hardy 空间 $H^2$ 中，系数范数平方不带额外权重；采用面积归一化 $dA/\pi$ 的 Bergman 空间 $A^2$ 的系数范数平方则带有 $1/(n+1)$ 的权重。这里的 $n!/\alpha^n$ 来自对整个径向半轴积分，而不是边界或固定圆盘；写成归一基时，核因此变成指数。下一章把这些单项式与实轴上同样具有 Gauss 权的 Hermite 基一一对应。

## 84.5 习题

<div data-mb-exercise="ch84-ex01">

在 $\mathcal F_\alpha^2$ 中算出 $\|z^n\|_\alpha^2$ 与 $\langle z^n,z^m\rangle_\alpha$。说明 $F\mapsto F(\cdot/\sqrt\alpha)$ 是从 $\mathcal F_\alpha^2$ 到 $\mathcal F_1^2$ 的酉同构。

</div>

<div data-mb-exercise="ch84-ex02">

对 $a\in\mathbb C$ 求 $F(z)=e^{az}$ 的范数平方；写出找哪个点 $w$ 可把 $F$ 看作再生核 $K_w$。

</div>

<div data-mb-exercise="ch84-ex03">

求泛函 $F\mapsto F'(0)$ 的范数并确定所有非零取等函数。再对任意 $w$ 写出一个表示 $F'(w)$ 的向量，并求它的范数平方。

</div>

<div data-mb-exercise="ch84-ex04">

令 $u=a$、$v=ib$，其中 $a,b$ 为实数。求交换 $T_u,T_v$ 顺序所带来的相位。指出相位等于一的一类非零例子。

</div>

<div data-mb-exercise="ch84-ex05">

假设 $F\in\mathcal F_\alpha^2$ 与所有 $k_w$ 正交，证明 $F=0$。若仅知道与实轴上的 $k_w$ 全部正交，结论是否改变？给出理由。

</div>

[本章习题解答](SOLUTIONS.md#第八十四章)
