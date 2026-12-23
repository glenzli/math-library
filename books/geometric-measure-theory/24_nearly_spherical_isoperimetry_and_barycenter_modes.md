# 第二十四章　离球面已经很近时，多出的周长够不够量出变形

球的第二变分在排除平移后有严格下界。但拿到一张实际曲面时，我们不是在一个参数的零点求导，而是在比较两个已经画出来的区域。要把第二变分变成可直接使用的不等式，需要给剩下的所有高阶项统一记账；还要弄清精确保体积、精确居中并不意味着径向高度恰好没有低次模式。本章把这点差距算成二阶量，再用上一章的球谐谱隙吸收掉。

## 24.1 三种几何量都是球面上的积分

令 $d\ge2$，$S=S^{d-1}$ 为单位球面，$B=B_1(0)$ 为单位球。记球面面积元 $d\sigma$，$\nabla_S$ 为球面梯度。给 $C^2$ 函数 $u:S\to\mathbb R$，设
$$
\varepsilon=\|u\|_\infty+\|\nabla_Su\|_\infty<\tfrac12,\qquad r(\theta)=1+u(\theta),\qquad
E_u=\{t\theta:\theta\in S,\ 0\le t<r(\theta)\}.
$$
沿径向积分，再把边界写成图 $\theta\mapsto r(\theta)\theta$，得到
$$
\begin{aligned}
|E_u|&=\frac1d\int_S r^d\,d\sigma,\\
\int_{E_u} x\,dx&=\frac1{d+1}\int_S r^{d+1}\theta\,d\sigma,\\
P(E_u)&=\int_S r^{d-1}\sqrt{1+\frac{|\nabla_S u|^2}{r^2}}\,d\sigma .
\end{aligned}
$$
前两式来自极坐标体积因子 $t^{d-1}$；积分位置向量时再带一个 $t\theta$。第三式可直接由切导数得到：在球面单位切标架上，Gram 矩阵为 $r^2I+\nabla_S u\otimes\nabla_S u$。沿 $\nabla_Su$ 与其正交补取基，便得到该面积倍率。第十四章的光滑周长公式说明边界面积正是 $P(E_u)$。

以下用 $L=\int_S u^2\,d\sigma$、$G=\int_S|\nabla_Su|^2\,d\sigma$ 区分大小和角向振荡，常数 $C_d$ 可随计算改变，只依赖维数。若 $|E_u|=|B|$，Taylor 展开 $(1+u)^d$ 后有
$$
\int_S u\,d\sigma=-\frac{d-1}{2}L+R_V,\qquad |R_V|\le C_d\varepsilon L .
$$
这只是说常数系数是二阶小的，不是说它完全消失。若质心为零，用 $\int_S\theta\,d\sigma=0$ 比较 $(1+u)^{d+1}$ 的首两项，又有
$$
\left|\int_S u(\theta)\theta\,d\sigma\right|\le C_d L .
$$
一次模式同样只在一阶意义下消失。

## 24.2 将高阶余项压到球谐谱隙以内

**命题 24.1（实际周长差的二次展开）。** 在同体积条件 $|E_u|=|B|$ 下，
$$
P(E_u)-P(B)=\tfrac12\big(G-(d-1)L\big)+R_P,\qquad
|R_P|\le C_d\varepsilon(G+L).
$$

**证明。** 将面积倍率先按角向梯度展开。用 $r\in(1/2,3/2)$ 和 $\|\nabla_Su\|_\infty\le\varepsilon$，
$$
r^{d-1}\sqrt{1+|\nabla_Su|^2/r^2}
=r^{d-1}+\tfrac12|\nabla_Su|^2+R(\theta),
\qquad
|R(\theta)|\le C_d\varepsilon|\nabla_Su|^2 .
$$
具体地，平方根的二次余项至多常数乘 $|\nabla_Su|^4$，而线性项先带 $r^{d-3}$，用 $r^{d-3}=1+O_d(\varepsilon)$ 得所需界。在 $r^{d-1}$ 中保留 $1+(d-1)u+\tfrac12(d-1)(d-2)u^2$，余项点态至多 $C_d\varepsilon u^2$。积分后用前节的体积恒等式消去 $\int_S u$，平方项的总系数是
$$
-\tfrac12(d-1)^2+\tfrac12(d-1)(d-2)=-\tfrac12(d-1).
$$
这就给出所述展开。

**定理 24.2（中心固定的近球形周长稳定性）。** 存在仅依赖 $d$ 的 $\varepsilon_d>0$ 与正常数 $c_d,C_d$，使得当 $|E_u|=|B|$、$\int_{E_u}x\,dx=0$ 且 $\varepsilon\le\varepsilon_d$ 时，
$$
c_d(G+L)\le P(E_u)-P(B)\le C_d(G+L).
$$

**证明。** 令 $u_0,u_1$ 为 $u$ 在常数和一次球谐上的正交投影，令 $u_\perp=u-u_0-u_1$。用 $\int_S\theta_i\theta_j\,d\sigma=(|S|/d)\mathbf1_{i=j}$，前两节的体积、质心界给
$$
\|u_0\|_2^2+\|u_1\|_2^2\le C_d L^2\le C_d\varepsilon^2 L .
$$
一次球谐的梯度能量为 $(d-1)\|u_1\|_2^2$，常数模式没有梯度能量。不同模式不仅在 $L^2$ 下正交，在梯度积分下也正交，因为分部积分将梯度积分化为 Laplace 特征值乘 $L^2$ 内积。

第二十三章给出对 $u_\perp$ 的最低特征值 $2d$。因此
$$
Q(u_\perp)=\|\nabla_Su_\perp\|_2^2-(d-1)\|u_\perp\|_2^2
\ge\frac{d+1}{2d+1}
\left(\|\nabla_Su_\perp\|_2^2+\|u_\perp\|_2^2\right).
$$
低次模式的 $H^1$ 量至多 $C_d\varepsilon^2 L$；其直接二次型贡献是 $-(d-1)\|u_0\|_2^2$（一次项恰抵消）。故 $G-(d-1)L\ge c_d'(G+L)-C_d'\varepsilon^2 L$，其中 $c_d'=(d+1)/(2d+1)>0$。代入命题 24.1，选 $\varepsilon_d$ 使 $\varepsilon$ 与 $\varepsilon^2$ 的余项被主项吸收，得到下界；上界直接由命题 24.1 与 $|G-(d-1)L|\le G+(d-1)L$ 给出。

## 24.3 从图的范数转回两块区域的差

每条射线上，两区域的对称差是一段带符号的径向差取绝对值。因此
$$
|E_u\triangle B|=\frac1d\int_S |(1+u)^d-1|\,d\sigma .
$$
因为 $1+u$ 在固定区间 $[1/2,3/2]$ 上，该量与 $\|u\|_{L^1(S)}$ 只差维数常数。由 Cauchy–Schwarz 和定理 24.2，
$$
|E_u\triangle B|^2\le C_d\bigl(P(E_u)-P(B)\bigr).
$$
这个结论目前只在近球形、定体积且质心重合的情形使用，没有把实际两块区域的差偷换成变分初速度。下一章将把中心选择与最优平移放回问题。关于这类近球形稳定性结果，可参见 [Fuglede 的原论文](https://doi.org/10.1090/S0002-9947-1989-0942426-3)。

## 24.4 习题

<div data-mb-exercise="ch24-ex01">

从映射 $\theta\mapsto r(\theta)\theta$ 的切导数推导面积公式。再解释为何体积与质心公式不需要 $\nabla_Sr$。

</div>

<div data-mb-exercise="ch24-ex02">

给非零光滑 $f$，设 $\int_S f\,d\sigma=0$。令 $u_t=tf+c(t)$，其中常数 $c(t)$ 保证 $E_{u_t}$ 与 $B$ 同体积，且 $c(0)=0$。证明小 $t$ 情形可唯一选择小的 $c(t)$，并算 $c'(0)$、$c''(0)$。

</div>

<div data-mb-exercise="ch24-ex03">

设 $u$ 满足本章的同体积、零质心条件。写出一次球谐投影的精确公式，并用它说明 $\|u_1\|_{H^1(S)}=O_d(L)$。这里的 $L$ 是 $\int_Su^2$，不是 $\|u\|_2$。

</div>

<div data-mb-exercise="ch24-ex04">

若 $u$ 非常值、$\int_Su=0$ 且 $1+u>0$，证明 $E_u$ 的体积严格大于球。说明为什么仅将高度的平均数设为零不能代替同体积条件。

</div>

<div data-mb-exercise="ch24-ex05">

在 $d=2$ 中取 $r_t(\theta)=a_t(1+t\cos2\theta)$，选择 $a_t>0$ 使 $E_{r_t-1}$ 面积为 $\pi$。算周长差的二阶首项和 $|E_{r_t-1}\triangle B|$ 的一阶首项，并说明质心为零。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
