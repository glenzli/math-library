# 第一章　外圈的两份数据何时相容

有人在圆环外圈测得一项读数，还记下它沿外法线变化的速度。两份数据把每条角向波的系数都固定了，但向内走时，一条波可以分成衰减和增长两部分。增长部分在外圈很小，到内圈却可能已经大到无法组成一条连续曲线。先把每一频率分别解开，再问所有频率能否合在一起，就能得到这道边值问题的精确可解条件。

## 1.1 对数半径把圆环打开

固定 $L>0$，令 $a=e^{-L}$，考察平面圆环 $A_L=\{x\in\mathbb R^2:a<|x|<1\}$。在极坐标 $(r,\theta)$ 中，角变量属于 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$。设外圈的 Cauchy 数据 $f,g$ 都是 $\mathbb T$ 上的光滑函数，允许取复数值。所求函数 $u$ 在 $A_L$ 调和，在闭圆环上各阶偏导均连续到边界，并满足

$$
u(1,\theta)=f(\theta),\qquad
\partial_r u(1,\theta)=g(\theta).
\tag{1.1}
$$

外圈法向为增大半径的方向。取向内的对数半径 $s=-\log r\in[0,L]$，令 $U(s,\theta)=u(e^{-s},\theta)$。直接对 $s$ 求导得

$$
\Delta u=r^{-2}(\partial_s^2U+\partial_\theta^2U),
\qquad U(0,\theta)=f(\theta),\qquad
\partial_sU(0,\theta)=-g(\theta).
\tag{1.2}
$$

例如 $\partial_r u=-r^{-1}\partial_sU$，再求一次径向导后，其中的 $\partial_sU$ 项正好与 $r^{-1}\partial_r u$ 相消。

对 $h\in L^2(\mathbb T)$，采用归一化系数

$$
h_m=\frac1{2\pi}\int_0^{2\pi}h(\theta)e^{-im\theta}\,d\theta,
\qquad m\in\mathbb Z.
$$

以下使用 Fourier 指数构成 $L^2(\mathbb T,d\theta/(2\pi))$ 的完备正交基，以及 $\|h\|_2^2=\sum_m|h_m|^2$。这是书内的外部输入，区间参数换成 $\theta/(2\pi)$ 即得所用归一化。[MIT《Basic Theory of Fourier Series》定理 1.2](https://ocw.mit.edu/courses/res-18-015-topics-in-fourier-analysis-spring-2024/mitres_18_015_s24_lec01.pdf#page=2)

<a id="annulus-outer-cauchy-mode-splitting"></a>

**命题 1.1（外圈数据固定每一模态）。** 若有满足 (1.1) 的光滑调和解，其零模态与非零模态必须满足

$$
U_0(s)=f_0-sg_0,\qquad
U_m(s)=A_m e^{-|m|s}+B_m e^{|m|s}\quad(m\ne0),
\tag{1.3}
$$

其中

$$
A_m=\tfrac12\left(f_m+\frac{g_m}{|m|}\right),\qquad
B_m=\tfrac12\left(f_m-\frac{g_m}{|m|}\right).
\tag{1.4}
$$

因此至多有一个这样的解。对实值数据，系数保留 $U_{-m}=\overline{U_m}$。

**证明。** 对 (1.2) 逐频率积分并在角变量分部积分两次，得到 $U_m''=m^2 U_m$，初值为 $U_m(0)=f_m$、$U_m'(0)=-g_m$。零频率给直线，非零频率的解由两个指数组成，代入两个初值即得到 (1.4)。所有截面上的 Fourier 系数均唯一，完备性给出截面在 $L^2$ 中唯一。截面连续，因而处处唯一。若数据为实值，各对相反频率的初值互为共轭，公式因而保持这一关系。$\square$

## 1.2 精确可解性取决于增长项

称双向序列 $(c_m)_{m\ne0}$ 快速衰减，若对每个整数 $j\ge0$，

$$
\sup_{m\ne0}(1+|m|)^j|c_m|<\infty .
$$

光滑周期函数的系数快速衰减。这由对 $e^{-im\theta}$ 分部积分 $j$ 次、周期端点项相消得到。反过来，对快速衰减系数，每阶求导的 Fourier 级数都绝对一致收敛，故合成一个光滑函数。

<a id="annulus-sharp-smooth-compatibility"></a>

**定理 1.2（闭圆环上的光滑可解条件）。** 给定 $L>0$ 与 $f,g\in C^\infty(\mathbb T)$，存在满足 (1.1) 的闭圆环光滑解，当且仅当

$$
\bigl(e^{|m|L}B_m\bigr)_{m\ne0}
\text{ 快速衰减}.
\tag{1.5}
$$

成立时，解由 (1.3) 的 Fourier 级数给出。对任意较浅深度 $0<S\le L$，只要求解到半径 $e^{-S}$ 时，条件 (1.5) 中改用 $S$。

**证明。** 若解存在，内圈截面 $U(L,\cdot)$ 的系数快速衰减。由 (1.3)，对 $m\ne0$，

$$
e^{|m|L}B_m=U_m(L)-e^{-|m|L}A_m .
$$

$A_m$ 由光滑数据经 (1.4) 得到，所以本身快速衰减，右端两项因而都快速衰减。这给出必要性。

若 (1.5) 成立，按公式构造

$$
U(s,\theta)=f_0-sg_0+
\sum_{m\ne0}\bigl(A_m e^{-|m|s}+B_m e^{|m|s}\bigr)e^{im\theta}.
$$

在 $0\le s\le L$，每个衰减项可按 $|A_m|$ 控制，增长项可按 $e^{|m|L}|B_m|$ 控制。每次对 $s$ 或 $\theta$ 求导最多再乘一个 $|m|$。所以任意阶的求导后级数均绝对一致收敛，在闭圆环上给出连续导数。逐项代入 (1.2) 得调和性及两组外边界系数，Fourier 完备性与连续性给逐点边界等式。由命题 1.1 唯一。对内圈改取 $e^{-S}$，整个论证在 $[0,S]$ 上照样成立。$\square$

例如某个单模态的外圈数据是 $f=0$、$g=\cos(n\theta)$，$n\ge1$，则解是

$$
U(s,\theta)=-\frac{\sinh(ns)}{n}\cos(n\theta)
$$

并且在任何有限深度上光滑。若将无穷多个高频相加，分别可解仍不保证合成后有解。取

$$
f=0,\qquad g(\theta)=\sum_{n=1}^\infty e^{-\sqrt n}\cos(n\theta).
$$

每阶角导数级数都绝对一致收敛。具体地，把 $n$ 按 $j^2\le n<(j+1)^2$ 分组，乘上任意 $n$ 的固定幂后，每组仍由一个关于 $j$ 的多项式乘 $e^{-j}$ 控制。然而对正频率 $n$，$|B_n|=e^{-\sqrt n}/(4n)$。对每个 $S>0$，$e^{nS}|B_n|$ 甚至无界，所以这两份光滑数据无法延拓成任何正深度闭圆环上的光滑调和解。

## 习题

<div data-mb-exercise="annulus-01-mean-mode">

**1.1** 设外圈数据为常数 $f=c$、$g=d$。求解在半径 $r$ 处的值，核对在 $r=1$ 的径向导数，并说明解何时可连续延伸到圆心。

</div>

<div data-mb-exercise="annulus-01-one-sine-mode">

**1.2** 取 $f=0$、$g=\sin(n\theta)$，其中 $n\ge1$。写出实半径 $r$ 下的解，并直接用两个径向幂核对外圈数据。

</div>

<div data-mb-exercise="annulus-01-two-normal-signs">

**1.3** 取 $f=\cos(n\theta)$，分别令 $g=n\cos(n\theta)$ 和 $g=-n\cos(n\theta)$。比较两组数据产生的内圈振幅，并说明相反的通量符号怎样影响所留下的系数。

</div>

<div data-mb-exercise="annulus-01-analytic-depth-threshold">

**1.4** 对固定 $b>0$，设 $f=0$，$g(\theta)=\sum_{n\ge1}e^{-bn}\cos(n\theta)$。求闭圆环上的光滑解存在的所有深度 $L>0$，说明在临界深度 $L=b$ 时哪个条件失效。

</div>

<div data-mb-exercise="annulus-01-disk-compatibility">

**1.5** 若要求调和解从外圈一直延伸到整个闭单位圆盘，证明兼容条件变为 $g_0=0$ 且 $g_m=|m|f_m$ 对每个 $m\ne0$ 成立。提示可先用圆心附近的有界性排除负径向幂，再用正径向幂写成调和多项式级数。

</div>
