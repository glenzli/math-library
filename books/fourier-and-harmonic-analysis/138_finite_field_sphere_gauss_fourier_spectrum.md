# 第一百三十八章 有限素域球面的 Gauss 和、Fourier 谱与距离图

前几章利用有限 Fourier 正交研究抛物面的延拓范数。现在换一个常见对象：有限素域中的二次球面。它既是 Fourier 核，也给出有限空间上的距离关系。通过配方可以把高维球面变换化为一维指数和；这一结构将直接带来距离图的谱和点集间距离计数。本章建立完整的符号和归一化，下一章进一步求出奇维情形的显式谱。

## 138.1 一维 Gauss 和及精确平方

令 $p$ 为奇素数，$\chi(a)=\exp(2\pi i a/p)$ 为固定非平凡加性字符（用整数代表元定义）。二次乘法字符 $\eta:\mathbb F_p\to\{0,\pm1\}$ 在零处为0，非零平方为1，其余为 $-1$。有 $\eta(ab)=\eta(a)\eta(b)$ 及 $\sum_a\eta(a)=0$。定义 Gauss 和

$$
G=\sum_{x\in\mathbb F_p}\chi(x^2)=\sum_{a\in\mathbb F_p}\eta(a)\chi(a).
$$

后一等号来自平方根数 $1+\eta(a)$ 以及 $\sum_a\chi(a)=0$。对 $s\ne0$，同理用变量代换给 $\sum_x\chi(sx^2)=\eta(s)G$。平方和的模可完全用正交性求出：

$$
|G|^2=\sum_{x,y}\chi(x^2-y^2)=\sum_{u,v}\chi(uv)=p.
$$

这里 $(u,v)=(x-y,x+y)$ 为双射，因为 $2$ 可逆；$u=0$ 的内和为 $p$，其余为0。又 $\overline G=\sum_x\chi(-x^2)=\eta(-1)G$，所以

$$
\boxed{|G|=\sqrt p,\qquad G^2=\eta(-1)p.}
$$

本章不需要判断 $G$ 本身的平方根符号。对任意 $s\ne0$ 和 $b\in\mathbb F_p$，配方平移给

$$
\boxed{\sum_x\chi(sx^2+bx)=
\eta(s)G\,\chi(-b^2/(4s)).}
$$

所有除法都在有限域中进行，而复指数和值的模在通常复数域中计算。

## 138.2 球面 Fourier 变换的一维化

令 $d\ge1$、$V=\mathbb F_p^d$，取 $Q(x)=\sum_{j=1}^d x_j^2$，球面 $S_r=\{x\in V:Q(x)=r\}$，其中 $r\in\mathbb F_p$。有限域中的 $r$ 不具有实数半径大小次序；特别 $S_0$ 可能含非零点。定义未归一化变换

$$
F_r(\xi)=\sum_{x\in S_r}\chi(\xi\cdot x).
$$

通过加性正交，$1_{S_r}(x)=p^{-1}\sum_{s\in\mathbb F_p}\chi(s(Q(x)-r))$。插入并先对 $x$ 求和。当 $s=0$，该和为 $p^d$ 若 $\xi=0$，否则0；当 $s\ne0$，逐坐标使用第1节的配方公式，得

$$
\boxed{F_r(\xi)=p^{d-1}1_{\{\xi=0\}}+
\frac{G^d}{p}\sum_{s\ne0}\eta(s)^d
\chi\left(-rs-\frac{Q(\xi)}{4s}\right).}
$$

它把 $d$ 维球面 Fourier 谱完全归结到一维和：偶维为 Kloosterman 型（没有乘法字符），奇维为 Salié 型（有二次字符）。特别 $F_r$ 对非零频率的依赖只经过 $Q(\xi)$，但零频率还另含体积项。由于 $S_r=-S_r$，$F_r(\xi)$ 总为实数；公式中的 Gauss 和因子和一维指数和的积恰保证这个性质。

## 138.3 球面大小及可直接处理的频率

令 $k_r=|S_r|=F_r(0)$。若 $d$ 为偶数，令 $\epsilon_d=\eta(-1)^{d/2}\in\{\pm1\}$，则 $G^d=\epsilon_dp^{d/2}$。利用 $\sum_{s\ne0}\chi(-rs)=p-1$ 当 $r=0$，否则 $-1$，得

$$
\boxed{
k_0=p^{d-1}+\epsilon_d(p-1)p^{d/2-1},\qquad
k_r=p^{d-1}-\epsilon_dp^{d/2-1}\quad(r\ne0).}
$$

若 $d$ 为奇数，令 $\epsilon'_d=\eta(-1)^{(d+1)/2}$。此时 $\sum_{s\ne0}\eta(s)\chi(-rs)=0$ 当 $r=0$，若 $r\ne0$ 则由 Gauss 和的字符代换等于 $\eta(-r)G$，得到

$$
\boxed{k_0=p^{d-1},\qquad
k_r=p^{d-1}+\epsilon'_d\eta(-r)p^{(d-1)/2}\quad(r\ne0).}
$$

可将两组值在 $r$ 上求和，均为 $p^d$，符合整个空间恰分成所有球面。

对非零频率，式中体积项消失。偶维时直接用 $p-1$ 个单位模项给

$$
|F_r(\xi)|\le(p-1)p^{d/2-1}\quad(\xi\ne0).
$$

若 $r\ne0,Q(\xi)=0$，其一维和为 $-1$；若 $r=0,Q(\xi)\ne0$，以 $s^{-1}$ 作变量亦为 $-1$；若 $r=Q(\xi)=0$，则为 $p-1$。于是零球面对全部频率均已显式求出，非零球面的部分频率亦已准确求出。

奇维同样先得粗界 $(p-1)p^{d/2-1}$。若 $Q(\xi)=0$ 且 $\xi\ne0$，则 $F_r(\xi)=k_r-p^{d-1}$，从已算球面大小得到准确值。本章其余频率暂不声称有平方根的一维和估计，下一章将直接证明奇维所需的公式。

## 138.4 球面卷积的谱及两集合关联

对复函数 $g:V\to\mathbb C$，取计数内积 $\langle g,h\rangle=\sum_x g(x)\overline{h(x)}$，定义卷积算子

$$
A_r g(x)=\sum_{z\in S_r}g(x+z).
$$

它是距离图的邻接算子：两个位置 $x,y$ 相连当且仅当 $Q(y-x)=r$；当 $r=0$ 时这一约定包含每点的自环。由 $S_r=-S_r$，算子自伴；常数函数本征值为 $k_r$。对 $\xi\in V$，归一化字符 $e_\xi(x)=p^{-d/2}\chi(\xi\cdot x)$ 构成正交归一基，且 $A_r e_\xi=F_r(\xi)e_\xi$。所以在与常数正交的子空间上，

$$
\|A_r\|_{1^\perp\to1^\perp}
=\lambda_r:=\max_{\xi\ne0}|F_r(\xi)|.
$$

这里取绝对值，不能只取第二大代数本征值。

设 $E,H\subset V$，令 $n(E,H;r)=\#\{(x,y)\in E\times H:Q(y-x)=r\}$，计有序对。定义 $g_E=1_E-|E|/p^d$、$g_H=1_H-|H|/p^d$ 为去中心指示函数。因为非恒定子空间在 $A_r$ 下不变，交叉常数项为零，故

$$
n(E,H;r)=\frac{k_r}{p^d}|E||H|+\langle A_rg_H,g_E\rangle.
$$

而 $\|g_E\|_2^2=|E|(1-|E|/p^d)$，对 $H$ 类同。因此得到带密度修正的混合估计

$$
\boxed{\left|n(E,H;r)-\frac{k_r}{p^d}|E||H|\right|
\le\lambda_r\sqrt{|E||H|(1-|E|/p^d)(1-|H|/p^d)}.}
$$

例如 $E=V$ 时误差恰为0。若 $k_r>0$ 且 $\sqrt{|E||H|}>p^d\lambda_r/k_r$，则主项大于用粗界 $\lambda_r\sqrt{|E||H|}$ 给的误差，保证至少一个距离为 $r$ 的有序点对。

## 138.5 归一化随机游走与零球面自环

若 $k_r>0$，定义概率转移 $P_r=A_r/k_r$，平稳概率为均匀测度。它在去中心子空间的谱模不超过 $\lambda_r/k_r$。对任意 $g$（有限空间全部函数），写 $\overline g=p^{-d}\sum_xg(x)$，正交展开给

$$
\|P_r^ng-\overline g\|_2
\le(\lambda_r/k_r)^n\|g-\overline g\|_2.
$$

只有在 $\lambda_r<k_r$ 时这一界证明严格几何混合。谱上界不能严格小于1的情形，不能仅据该不等式宣称随机游走已遍历或有相同收敛速度。

零距离图去掉自环时，其邻接算子为 $A_0-I$，每个本征值恰减少1，度数变为 $k_0-1$。相应有序距离对计数应减去 $|E\cap H|$。若新度数为0，则不能定义均匀择邻随机游走（可以另设停留核，但那不同于原来的图）。这一区别在非分裂二维零球面中尤其明确：第135章已有 $S_0=\{0\}$。

## 习题

<div data-mb-exercise="ch138-ex01">

证明一维 Gauss 和的精确平方、模及线性项配方恒等式。

</div>

<div data-mb-exercise="ch138-ex02">

由加性正交求任意维球面 Fourier 变换，并证明其为实数。

</div>

<div data-mb-exercise="ch138-ex03">

求奇偶维球面大小，验证总数恒等式及偶维零球面的全部非零频率谱。

</div>

<div data-mb-exercise="ch138-ex04">

对球面卷积证明字符谱分解及带密度修正的距离计数估计，推导距离出现的充分条件。

</div>

<div data-mb-exercise="ch138-ex05">

用谱分解建立随机游走混合估计，并说明去掉零球面的自环如何改变度数、本征值和距离对计数。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十八章)
