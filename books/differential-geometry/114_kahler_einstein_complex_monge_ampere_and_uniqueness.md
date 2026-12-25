# 第一百一十四章　固定一种复结构与 Kähler 类后，Einstein 方程怎样变成标量方程

前两章把 Kähler 度量的 Ricci 形式化为 Hermitian 矩阵行列式的混合二阶导数。这一步尤其有用：寻找 Einstein 度量不必始终把所有度量系数当作独立的未知量。如果把未知度量限制在由一个全局实函数改变的族中，Hermitian 矩阵的全部变化来自同一个函数的混合 Hessian；由此得到一个确定的非线性标量椭圆方程。本章在这一族中证明总体积保持与若干唯一性结论，并区分方程的建立和它的全局可解性。

## 114.1 由实函数改变基本形式

设 $M$ 是复维数 $m\ge1$ 的闭、连通复流形，$\omega_0$ 是已知 Kähler 形式，$h_0$ 是第112章规范下的 Hermitian 矩阵。对于全局光滑实函数 $\varphi$，令
$$
 \omega_\varphi=\omega_0+i\partial\bar\partial\varphi,\qquad
 (h_\varphi)_{i\bar j}=(h_0)_{i\bar j}+\partial_i\partial_{\bar j}\varphi.
 \tag{114.1}
$$
第二项为实闭二形式，并且由第113章的 $d^c$ 规范，它等于 $\tfrac12 dd^c\varphi$。因此如果 $h_\varphi$ 处处正定，$\omega_\varphi$ 就是与 $\omega_0$ 同属一个实 de Rham 上同调类的 Kähler 形式。称这样的 $\varphi$ 为可容许势函数。此处要求正定，而不是只要求行列式为正；例如实对角 Hermitian 矩阵 $\operatorname{diag}(-1,-1,1)$ 有正行列式却不是度量。

所有此类势的集合是凸的：$h_{(1-s)\varphi+s\psi}=(1-s)h_\varphi+s h_\psi>0$（$0\le s\le1$），因为正定锥凸。增加一个常数不改变度量。这里并不借势表示而假设任意给定同调类的所有代表已经具有 (114.1) 形式；更一般的势表示需要紧 Kähler 流形上的 $\partial\bar\partial$ 引理。本章只处理明确写成 (114.1) 的族，足以推出下面的结论。

对体积有精确代数关系
$$
 \frac{\omega_\varphi^m}{\omega_0^m}
                     =\frac{\det h_\varphi}{\det h_0}.
 \tag{114.2}
$$
例如逐点将 $h_\varphi$ 相对于 $h_0$ 酉对角化，设其相对正特征值为 $a_1,\dots,a_m$，则两边均为 $a_1\cdots a_m$。而差幂可因式分解为
$$
 \omega_\varphi^m-\omega_0^m
  =i\partial\bar\partial\varphi\wedge
                     \sum_{k=0}^{m-1}\omega_\varphi^k\wedge\omega_0^{m-1-k}.
$$
和式为闭形式，故右边是恰当形式。由 Stokes 定理，
$$
 \int_M\frac{\omega_\varphi^m}{m!}=\int_M\frac{\omega_0^m}{m!}.
 \tag{114.3}
$$
逐点体积密度可以变化，但在这一势族中总体积固定。

## 114.2 Einstein 条件降为复 Monge–Ampère 方程

设希望 $\operatorname{Ric}_{g_\varphi}=\lambda g_\varphi$。这等价于 $\rho_\varphi=\lambda\omega_\varphi$，其中 $\lambda$ 是给定实常数。假设参考形式满足已知的全局势关系
$$
 \rho_0-\lambda\omega_0=i\partial\bar\partial F
 \tag{114.4}
$$
（$F$ 为给定光滑实函数）；特别地，当参考度量本来就满足同一 Einstein 常数，取 $F=0$。由 (113.6) 与 (114.1)，目标张量方程等价于
$$
 i\partial\bar\partial
       \left(\log\frac{\det h_\varphi}{\det h_0}
                         +\lambda\varphi-F\right)=0 .
$$
在闭连通 Kähler 流形上，若实函数 $q$ 满足 $\partial\bar\partial q=0$，则 $\Delta_{g_0} q=0$；事实上由 (112.6) 的混合连接为零，$\Delta_{g_0}q=2\sum h_0^{i\bar j}\partial_i\partial_{\bar j}q$。再由积分恒等式 $\int_M q\Delta q=-\int_M|\nabla q|^2$，梯度为零，故 $q$ 为常数。

因此 Einstein 方程在该势族中严格等价于
$$
 \boxed{
  \det\left((h_0)_{i\bar j}+\partial_i\partial_{\bar j}\varphi\right)
            =e^{F-\lambda\varphi+C}\det h_0,\quad h_\varphi>0 .
 }
 \tag{114.5}
$$
这里 $C$ 为常数。反过来，正定光滑解满足 (114.5) 时，对其对数取 $i\partial\bar\partial$，结合 (114.4)，就还原完整 Ricci 张量方程。这种复 Hessian 行列式方程称为复 Monge–Ampère 方程。它只在正定分支上具有所需的椭圆性：对数行列式的变分为
$$
 \left.\frac{d}{ds}\right|_{s=0}\log\det h_{\varphi+sv}
                    =\sum_{ij}h_\varphi^{i\bar j}\partial_i\partial_{\bar j}v.
 \tag{114.6}
$$
右端为正的复 Hessian 迹，在实坐标中为实 Laplace 型椭圆算子的一半；它随 $\varphi$ 而变，并非同时对所有矩阵分支都严格椭圆。

常数 $C$ 受体积限制：
$$
 e^C=\frac{\int_M\omega_0^m}{\int_M e^{F-\lambda\varphi}\omega_0^m}.
 \tag{114.7}
$$
若 $\lambda=0$，$C$ 完全由 $F$ 决定；若 $\lambda\ne0$，可以通过加常数改变 $\varphi$ 的代表而将 $C$ 吸收。式 (114.4) 已蕴含 $[\rho_0]=\lambda[\omega_0]$，这是 Einstein 方程的必要整体条件，但我们没有在此从这种同调关系证明势 $F$ 存在，也没有仅凭它断言 (114.5) 有光滑解。

## 114.3 固定正体积密度时的度量唯一性

先看更直接的情形：两个可容许势 $\varphi,\psi$ 满足 $\omega_\varphi^m=\omega_\psi^m$。设 $v=\varphi-\psi$，定义闭 $(m-1,m-1)$ 形式
$$
 B=\sum_{k=0}^{m-1}\omega_\varphi^k\wedge\omega_\psi^{m-1-k}.
$$
差幂恒等式立刻给 $i\partial\bar\partial v\wedge B=0$。将其乘 $v$ 并积分。因为 $dB=0$ 且类型固定，$\partial B=\bar\partial B=0$；由 Stokes 定理，
$$
 0=\int_M v\,i\partial\bar\partial v\wedge B
             =-\int_M i\partial v\wedge\bar\partial v\wedge B .
 \tag{114.8}
$$
这里使用 $i\partial(v\bar\partial v\wedge B)$ 的积分为零；它与相应的 $d$ 积分相同，因为另一个类型超出复维数。

右端被积形式非负，而且其中 $B$ 的 $\omega_\psi^{m-1}$ 一项严格检测 $\partial v$。为见此，在任意点取使 $\omega_\psi$ 标准、$\omega_\varphi$ 对角的复坐标余标架；各混合幂的系数为正特征值的正和，和 $i\partial v\wedge\bar\partial v$ 楔积时只有其对角项 $|\partial_i v|^2$ 给出最高次数形式，故全为非负。特别地
$i\partial v\wedge\bar\partial v\wedge\omega_\psi^{m-1}$ 的体积系数是非负的复 Hessian 一阶平方和，且只在 $dv=0$ 时为零。由 (114.8) 与光滑性，$v$ 为常数。

因此，在 (114.1) 的势族中，只要正体积密度给定，Kähler 度量至多有一个。尤其是 $\lambda=0$ 时 (114.7) 固定 $C$，所以任何两个解都相差常数，Ricci 平坦度量唯一。这并不是其存在性证明。

## 114.4 负 Einstein 常数的比较与正号反例

设 $\lambda<0$。若 $\varphi,\psi$ 同为 (114.5) 的可容许解，以常数分别调整它们的代表，使各自的 $C$ 都为零。此时 $v=\varphi-\psi$ 满足
$$
 \log\frac{\det h_\varphi}{\det h_\psi}=-\lambda v .
 \tag{114.9}
$$
在 $v$ 取得最大值的点，其实 Hessian 半负定，故复 Hessian $\partial_i\partial_{\bar j}v$ 半负定。由 $h_\varphi\le h_\psi$ 及正定性得 $\det h_\varphi\le\det h_\psi$（把相对矩阵对角化即可）。于是 (114.9) 给 $-\lambda v_{\max}\le0$，而 $-\lambda>0$，即 $v_{\max}\le0$。同理在最小点得 $v_{\min}\ge0$，所以 $v\equiv0$。这是正定分支的比较，不必先证明一般非线性椭圆方程的唯一性理论。

若 $\lambda>0$，上述逻辑中的符号反转，不能排除正的最大值。事实上即使在势族内也可能有不同的 Einstein 度量。取第113章的 $\mathbb{CP}^1$ Fubini–Study 形式（$\lambda=2$）。给定 $a>0$ 且 $a\ne1$，全纯自同构 $[Z^0:Z^1]\mapsto[Z^0:aZ^1]$ 的拉回度量仍满足 $\operatorname{Ric}=2g$，且其形式在仿射图 $z=Z^1/Z^0$ 中为
$$
 \omega_a=i\partial\bar\partial\log(1+a^2|z|^2).
$$
与参考形式相差 $i\partial\bar\partial\varphi_a$，其中
$$
 \varphi_a=\log\frac{1+a^2|z|^2}{1+|z|^2}
    =\log\frac{|Z^0|^2+a^2|Z^1|^2}{|Z^0|^2+|Z^1|^2}
 \tag{114.10}
$$
是整个射影空间上的光滑实函数。$z=0$ 处其度量系数由 $1$ 变为 $a^2$，所以度量不同。由此不能把非正 Einstein 常数的唯一性无条件推广到正号。正号时还可进一步研究模全纯自同构的唯一性，但不由这个例子建立一般结论。

## 习题

<div data-mb-exercise="ch114-ex01">

**练习 114.1。** 对两个可容许势 $\varphi,\psi$，证明其连线对应的度量始终为正定 Kähler 度量；再对任意 $s\in[0,1]$ 求体积总量之导数，直接以 Stokes 定理验证总体积固定。

</div>

<div data-mb-exercise="ch114-ex02">

**练习 114.2。** 设闭连通 Kähler 流形上 $i\partial\bar\partial q=0$ 且 $q$ 为实函数。用混合连接分量和积分分部重新证明 $q$ 常值，并说明为何闭性不能省去（给出非紧平面反例）。

</div>

<div data-mb-exercise="ch114-ex03">

**练习 114.3。** 在已知 (114.4) 的条件下，若 $\lambda=0$，从 (114.5) 与总体积条件解出常数 $C$；若 $\lambda\ne0$，明确写出如何改变势的常数却不改变度量，并把方程化为 $C=0$ 的规范。

</div>

<div data-mb-exercise="ch114-ex04">

**练习 114.4。** 对正定 Hermitian 矩阵 $A,B$，如果 $A-B$ 半负定，证明 $\det A\le\det B$，并说明若行列式也相等为什么必有 $A=B$。再将这一比较写成势函数局部最大值处的对数行列式比较。

</div>

<div data-mb-exercise="ch114-ex05">

**练习 114.5。** 在 (114.10) 的 $\mathbb{CP}^1$ 例子中，直接计算 $h_a$ 与 $\log(h_a/h_0)+2\varphi_a$，验证其确实满足 (114.5)（找出常数 $C$），同时说明 $a\ne1$ 时两度量不同但总体积相等。

</div>

[查看本章题解](SOLUTIONS.md#第一百一十四章)
