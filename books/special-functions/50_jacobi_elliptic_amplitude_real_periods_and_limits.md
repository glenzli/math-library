# 第五十章　Jacobi 椭圆函数的振幅、实周期与退化极限

正弦函数可以看作角度在单位圆上的坐标；如果将角度的行进速度改成依位置而变的正函数，就得到另一类周期函数。前两章的完全椭圆积分确定了这样经过四分之一转动所需的时间，本章则通过不完全积分的严格反函数定义 Jacobi 椭圆函数，并研究它们的微分系统、周期及接近两个参数端点时的极限。

## 50.1 积分定义与全实轴反演

沿用 [第四十八章](48_complete_elliptic_integrals_and_gauss_agm.md) 的参数 $m$（不是模数 $\sqrt m$），先取 $0\le m<1$，对实角度 $\phi$ 定义

$$
F(\phi\mid m)=\int_0^\phi(1-m\sin^2\theta)^{-1/2}\,d\theta.
$$

因为被积式处处正，且在 $1$ 与 $(1-m)^{-1/2}$ 之间，$F$ 是严格递增的光滑函数，向两端各趋于相应无穷，因此有全实轴的反函数 $\phi=\operatorname{am}(u\mid m)$，称为振幅。定义

$$
\operatorname{sn}(u\mid m)=\sin\phi,\qquad
\operatorname{cn}(u\mid m)=\cos\phi,\qquad
\operatorname{dn}(u\mid m)=\sqrt{1-m\sin^2\phi}.
$$

在实轴上平方根取正支，故 $\operatorname{dn}(u\mid m)\ge\sqrt{1-m}>0$。特别在 $u=0$，三者分别为 $0,1,1$。这些函数在整个实轴上良好定义，而不是只在振幅的第一象限定义。

## 50.2 微分系统以及两个守恒量

对 $F(\phi\mid m)=u$ 求导，有 $d\phi/du=\operatorname{dn}(u\mid m)$。为简化书写，以下用 $s,c,d$ 分别表示 $\operatorname{sn},\operatorname{cn},\operatorname{dn}$。直接求导得

$$
s'=cd,\qquad c'=-sd,\qquad d'=-msc.
$$

此外由定义就有

$$
s^2+c^2=1,\qquad d^2+ms^2=1.
$$

反过来，以上微分系统的任意解中，这两个二次型的导数均为零，因此是守恒量。连同初始条件 $(0,1,1)$，多项式右端的局部 Lipschitz 性保证解的唯一性；守恒量和正的 $d$ 则控制真实 Jacobi 解的大小。

消去另外两个函数还可得到

$$
(s')^2=(1-s^2)(1-ms^2),\qquad
s''=-(1+m)s+2ms^3.
$$

应注意平方的一阶式在转折点并不能独立指定导数的符号；若从它构造全实轴的函数，还需通过原微分系统或有向振幅选择恰当的连续延伸。

## 50.3 完全积分确定周期

记 $K(m)=F(\pi/2\mid m)$。由于被积函数为 $\pi$ 周期且关于 $\pi/2$ 对称，

$$
F(\phi+\pi\mid m)=F(\phi\mid m)+2K(m).
$$

对反函数取逆得到 $\operatorname{am}(u+2K\mid m)=\operatorname{am}(u\mid m)+\pi$。因此

$$
s(u+2K)=-s(u),\qquad c(u+2K)=-c(u),\qquad d(u+2K)=d(u).
$$

$s,c$ 的一个实周期为 $4K$，$d$ 的一个实周期为 $2K$。对于 $m=0$，$d$ 恒为一，因此不谈其最小正周期。由于原积分为奇函数，振幅为奇函数，故 $s$ 为奇函数，$c,d$ 为偶函数。振幅在 $K$ 对应 $\pi/2$，于是

$$
s(K)=1,\quad c(K)=0,\quad d(K)=\sqrt{1-m}.
$$

这组四分之一周期的值在下一章导出平移的有理式。

## 50.4 两个端点参数的变化

在 $m=0$ 有 $F(\phi\mid0)=\phi$，因此

$$
\operatorname{sn}(u\mid0)=\sin u,\quad
\operatorname{cn}(u\mid0)=\cos u,\quad
\operatorname{dn}(u\mid0)=1.
$$

对于 $m=1$，积分的正支在 $-\pi/2<\phi<\pi/2$ 上仍给 $F(\phi\mid1)=\int_0^\phi\sec\theta\,d\theta=\operatorname{artanh}(\sin\phi)$。它从该区间严格递增地映到全实轴，故这一退化情形给

$$
\operatorname{sn}(u\mid1)=\tanh u,\qquad
\operatorname{cn}(u\mid1)=\operatorname{dn}(u\mid1)=\operatorname{sech}u.
$$

哪些量在 $m\uparrow1$ 时确实趋于它们？固定 $T>0$，考虑 $|u|\le T$。本章三元微分系统对 $0\le m\le1$ 在三元变量的单位立方体上具有统一 Lipschitz 常数，并且其右端随 $m$ 的变化至多为常数乘 $|1-m|$。各参数下的解都在立方体内、初值相同，由积分式作差后用 Gronwall 不等式，可得固定区间上一致趋于 $m=1$ 的双曲函数组。

这里不声称整个实轴上一致收敛；实际上 $m<1$ 时 $s$ 周期性地达到 $-1$，而 $\tanh u$ 趋近正无穷方向的值为一。周期随 $m\uparrow1$ 得发散的 $4K(m)$，正与这种固定窗口极限和全轴极限的差别相符。

## 50.5 习题

<div data-mb-exercise="ch50-ex01">

证明 $F$ 在 $0\le m<1$ 时严格递增且遍及全实轴，求振幅导数并由此计算 $\operatorname{sn},\operatorname{cn},\operatorname{dn}$ 的一阶微分式。

</div>

<div data-mb-exercise="ch50-ex02">

从三元微分系统独立验证两个守恒量，再消去 $c,d$ 得 $s$ 的二阶方程。

</div>

<div data-mb-exercise="ch50-ex03">

证明 $F(\phi+\pi\mid m)=F(\phi\mid m)+2K(m)$，由此推出半周期关系及 $u=3K$ 时的三个函数值。

</div>

<div data-mb-exercise="ch50-ex04">

在 $m=1$ 情况下，从 $\int_0^\phi\sec\theta\,d\theta$ 推导三个双曲函数，并代回微分系统核对。

</div>

<div data-mb-exercise="ch50-ex05">

证明当 $m\uparrow1$，$\operatorname{sn}(\cdot\mid m)$ 不可能在整个实轴上一致趋于 $\tanh$，虽然在任意固定有界区间内一致收敛。

</div>

[本章习题解答](SOLUTIONS.md#第五十章)
