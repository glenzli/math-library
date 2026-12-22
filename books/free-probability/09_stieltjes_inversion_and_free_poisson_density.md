# 第九章　柯西反演与自由泊松的密度

把一个自由概率分布压成 $R$ 变换之后，如何把它变回一张能读的谱图？第六章的自由泊松分布有一套漂亮的矩递推，但仅凭前几阶矩，仍看不出谱有没有一块单独卡在零点的质量。第八章的反函数方程能求出柯西变换；本章把它在实轴附近的虚部放大来看，分别读出连续部分和原子。两种读法的归一化不同：区间质量来自沿水平线做积分，固定点的原子则来自把虚部乘上距实轴的高度。

## 9.1　边界读数为什么能找回概率

沿用 $G_\mu(z)=\int(z-x)^{-1}\,d\mu(x)$ 的符号。对任意实轴 Borel 概率测度，积分在上半平面 $\mathbb H=\{z:\Im z>0\}$ 解析（局部由离实轴正距离给出微分的统一上界）。当 $z=u+i\eta$、$\eta>0$ 时，
$$
-\frac{1}{\pi}\Im G_\mu(u+i\eta)
=\int \frac{\eta}{\pi((u-x)^2+\eta^2)}\,d\mu(x).
\tag{9.1}
$$
右边是概率与 Poisson 核的卷积。不能去掉负号：$G_\mu$ 把上半平面送入下半平面。

**定理 9.1（Stieltjes 反演的两种读法）。** 对任意 $a<b$ 和任意 $c\in\mathbb R$，
$$
\begin{aligned}
\lim_{\eta\downarrow0}-\frac1\pi\int_a^b\Im G_\mu(u+i\eta)\,du
&=\mu((a,b))+\tfrac12\mu(\{a\})+\tfrac12\mu(\{b\}),\\
\lim_{\eta\downarrow0}-\eta\Im G_\mu(c+i\eta)&=\mu(\{c\}).
\end{aligned}
\tag{9.2}
$$

**证明。** 在区间积分里用 Tonelli 定理交换两层积分，内层变成
$$
\frac1\pi\left[\arctan\frac{b-x}{\eta}
                         -\arctan\frac{a-x}{\eta}\right].
$$
它在 $[0,1]$ 内，且当 $x$ 在开区间、两个端点、闭区间之外时，分别趋于 $1,1/2,0$。由支配收敛得到第一式。第二式的积分核为 $\eta^2/((c-x)^2+\eta^2)$，同样被 $1$ 控制，而且只在 $x=c$ 时极限为 $1$。再次用支配收敛即可。

若在开区间 $I$ 上，每个紧子区间内 $-\Im G_\mu(u+i\eta)/\pi$ 一致趋于有限连续函数 $f(u)$，则 $\mu$ 在 $I$ 上无原子，并且恰为密度 $f$。具体来说，第二式先排除 $I$ 内的原子，再由第一式得到任一紧子区间上的积分等式。子区间决定 $I$ 上的有限 Borel 测度，故没有漏掉奇异连续部分。反过来，单独知道某点的虚部趋于零，不足以排除附近的质量。

**例题 9.2（同一个点的两种分辨率）。** 取 $\mu=\delta_0$，则 $-\Im G_\mu(i\eta)=1/\eta$。于是直接读虚部会发散，乘 $\eta$ 则得原子质量 $1$；若对 $[0,b]$ 积分，原子恰居端点，只读到一半。

## 9.2　解开自由泊松的二次方程

记 $\mathrm{FP}_\lambda$ 为第六章的自由泊松分布，$\lambda\ge0$。由于第八章给出 $R(w)=\lambda/(1-w)$，令 $G=G_{\mathrm{FP}_\lambda}$，在无穷远附近有 $z=1/G+\lambda/(1-G)$。乘去分母，得到
$$
z G^2-(z+1-\lambda)G+1=0.
\tag{9.3}
$$
定义两端
$$
\ell_\lambda=(1-\sqrt\lambda)^2,\qquad r_\lambda=(1+\sqrt\lambda)^2.
$$
判别式是 $(z-\ell_\lambda)(z-r_\lambda)$。当 $\lambda>0$，对 $z\in\mathbb H$ 取
$$
Q(z)=\sqrt{z-\ell_\lambda}\sqrt{z-r_\lambda},
$$
每个平方根取主值，在正实边界为正。这样 $Q(z)=z-(1+\lambda)+O(z^{-1})$ 当 $z$ 在上半平面趋向无穷。由 $G(z)\sim1/z$，二次根须取
$$
G(z)=\frac{z+1-\lambda-Q(z)}{2z}.
\tag{9.4}
$$
带加号的分支趋于 $1$，不能是概率的柯西变换。式 (9.4) 两边在 $\mathbb H$ 都解析，靠近无穷远已相等，因此在整个 $\mathbb H$ 由恒等定理相等。这里不会把一个仅在形式幂级数意义下成立的根，未经分支核对就移到实轴。

**定理 9.3（自由泊松的连续部分和零点原子）。** 对 $\lambda>0$，
$$
\mathrm{FP}_\lambda=(1-\lambda)_+\delta_0+
 \mathbf 1_{(\ell_\lambda,r_\lambda)}(x)
 \frac{\sqrt{(r_\lambda-x)(x-\ell_\lambda)}}{2\pi x}\,dx .
\tag{9.5}
$$
当 $\lambda=0$ 时，分布为 $\delta_0$。

**证明。** 在 $(\ell_\lambda,r_\lambda)$ 内，$Q(x+i0)=i\sqrt{(r_\lambda-x)(x-\ell_\lambda)}$。除 $0$ 和端点之外，平方根的边界值在每个紧子区间上一致收敛，且区间外的 $Q$ 为实数，因此 (9.2) 给出式 (9.5) 的密度，并排除其余开区间上的质量。任一非零端点附近 $G$ 有界，因此该点无原子。最后，$-\eta\Im G(i\eta)=\Re(i\eta G(i\eta))$。若 $\ell_\lambda>0$，由于 $0$ 位于两端的左边，$Q(i\eta)\to- \sqrt{\ell_\lambda r_\lambda}=-|1-\lambda|$；负号来自两个根分别取正虚部。由 (9.4)，所得原子质量为 $(1-\lambda+|1-\lambda|)/2$。若 $\ell_\lambda=0$，则 $\lambda=1$，此时 $Q(i\eta)\to0$，原子质量仍为零。这些有限个例外点已经全部处理。$\lambda=0$ 的退化情形见第六章命题 6.8。

## 9.3　三种不同的零点行为

当 $0<\lambda<1$ 时，原子有质量 $1-\lambda$，原子和正谱之间还隔着长度为 $\ell_\lambda>0$ 的空段；当 $\lambda>1$ 时没有原子，但谱仍离零有正距离。只有 $\lambda=1$ 时连续部分真正碰到零，此时密度为 $\sqrt{4-x}/(2\pi\sqrt{x})$，在零点有可积的 $x^{-1/2}$ 发散。局部密度发散与存在点质量是两件事，练习 9.3 给出定量区别。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 令 $\mu=\tfrac14\delta_0+\tfrac34\delta_2$。求 (9.2) 中区间 $[0,2]$、$[0,1]$ 的积分极限和 $c=2$ 的原子极限，并写出所用的 $G_\mu$。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 已知均值零、方差 $s>0$ 的半圆分布的 $R$ 变换为 $sw$。用二次式和反演公式重新算出其密度及支撑；说明端点没有原子。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 当 $\lambda=1$ 时，求 $\mathrm{FP}_1([0,\varepsilon])$ 在 $\varepsilon\downarrow0$ 时的首项。与 $0<\lambda<1$ 的足够小的区间质量比较。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 若 $\lambda>1$，由 (9.3) 求 $\int x^{-1}\,d\mathrm{FP}_\lambda(x)$，并解释为何不能对 $\lambda=1$ 照做。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 由 (9.3) 的无穷远展开，求 $\mathrm{FP}_\lambda$ 的前两个正阶矩和方差，并与第六章的递推核对。

</div>
