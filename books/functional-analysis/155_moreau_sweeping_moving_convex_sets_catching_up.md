# 第一百五十五章 Moreau 扫掠过程、移动凸集与追赶投影

此前各章研究固定极大单调关系及时间相关外力作用下的演化问题。本章考虑法锥随时间变化的非自治关系，由移动闭凸集决定状态约束。无外力时，处于约束集合内部的状态保持静止，而约束边界的运动可引起状态变化。这类微分包含称为 Moreau 扫掠过程。本章在一般实 Hilbert 空间中证明其适定性，并建立追赶投影法的统一误差估计。

## 155.1 移动集合及法锥

设 $H$ 为实 Hilbert 空间，$C(t)\subset H$ 对于 $0\le t\le T$ 为非空闭凸集。集合不必有界，但须满足如下 Hausdorff 距离的 Lipschitz 条件

$$
d_H(C(t),C(s))\le L|t-s|,\qquad L\ge0,
$$

其中 $d_H(C,D)=\max(\sup_{x\in C}\operatorname{dist}(x,D),\sup_{y\in D}\operatorname{dist}(y,C))$。采用外法锥的定义

$$
N_C(x)=\{n\in H:\langle n,z-x\rangle\le0\ \forall z\in C\}\quad(x\in C),
$$

在集合外令法锥为空集。第139章的投影刻画为 $x=P_C y$ 当且仅当 $y-x\in N_C(x)$。扫掠过程满足

$$
u(t)\in C(t),\quad -u'(t)\in N_{C(t)}(u(t))\quad\text{a.e. }t,\qquad
u(0)=u_0\in C(0).
$$

解要求绝对连续，导数为 Bochner 意义下几乎处处存在的向量。具体来说，若 $C(t)$ 固定，则任意可行初值保持常数满足方程；若集合的一侧边界向内运动并碰到旧位置，法锥关系允许状态被推动到新的可行位置。

任意两个对应同一移动集合的解 $u,v$，对几乎处处时刻由法锥的单调性得

$$
\langle-u'(t)+v'(t),u(t)-v(t)\rangle\ge0.
$$

故 $\frac12(\|u-v\|^2)'\le0$，积分后得到初值收缩估计

$$
\|u(t)-v(t)\|\le\|u(0)-v(0)\|.
$$

上述收缩估计保证了解的唯一性。由于 $N_{C(t)}$ 的定义域随时间变化，存在性的证明不能直接归结为固定关系的自治指数公式。

## 155.2 Moreau 追赶方案与插值

取任意有限划分 $0=t_0<t_1<\cdots<t_N=T$，最大步长 $h=\max(t_{i+1}-t_i)$。定义

$$
u_{i+1}=P_{C(t_{i+1})}u_i .
$$

每个节点均满足 $u_i\in C(t_i)$，由 Hausdorff 距离的 Lipschitz 条件得

$$
\|u_{i+1}-u_i\|=\operatorname{dist}(u_i,C(t_{i+1}))\le L(t_{i+1}-t_i).
$$

令 $u_h$ 为节点序列的连续分段线性插值，在 $(t_i,t_{i+1}]$ 上记 $\bar u_h(t)=u_{i+1}$、$\theta_h(t)=t_{i+1}$。则几乎处处有

$$
-u_h'(t)\in N_{C(\theta_h(t))}(\bar u_h(t)),\qquad
\|u_h'(t)\|\le L,\qquad
\|u_h(t)-\bar u_h(t)\|\le Lh .
$$

由此得到插值轨道的一致 Lipschitz 界。然而无限维 Hilbert 空间中，有界性与等度连续性一般不足以保证一致强收敛子列的存在。以下通过不同网格下的轨道比较直接建立强 Cauchy 性。

## 155.3 跨网格误差及强 Cauchy 性

设另一划分的最大步长为 $k$，相同初值对应的追赶插值记为 $u_k$。同一时刻两网格的右端点时刻差不超过 $h+k$，由集合移动条件可得

$$
\operatorname{dist}(\bar u_k,C(\theta_h))\le L(h+k).
$$

记 $\bar u_k$ 至 $C(\theta_h)$ 的投影为 $z$。由第2节的法锥包含式得

$$
\langle u_h',\bar u_h-\bar u_k\rangle
=\langle-u_h',\bar u_k-\bar u_h\rangle
\le\langle-u_h',\bar u_k-z\rangle
\le L^2(h+k).
$$

交换两个网格的角色得 $\langle u_k',\bar u_k-\bar u_h\rangle\le L^2(h+k)$。因此两插值轨道间平方距离的导数满足

$$
\begin{aligned}
\tfrac12\frac{d}{dt}\|u_h-u_k\|^2
&=\langle u_h'-u_k',u_h-u_k\rangle\\
&\le2L^2(h+k)+
\|u_h'-u_k'\|\,\|(u_h-\bar u_h)-(u_k-\bar u_k)\|\\
&\le4L^2(h+k).
\end{aligned}
$$

由初值相同，积分得

$$
\|u_h-u_k\|_{C([0,T];H)}^2\le 8L^2 T(h+k).
$$

因此最大步长趋于零的任意网格序列均产生相同的一致范数极限 $u$；这个结论不要求网格序列具有嵌套性。极限继承 $L$-Lipschitz 性。又由 $\operatorname{dist}(u_h(t),C(t))\le Lh+L|\theta_h(t)-t|\le2Lh$，故由集合闭性知每个 $t$ 上 $u(t)\in C(t)$。

## 155.4 极限满足法锥关系

由于 $u_h'$ 在 Bochner 空间 $L^2(0,T;H)$ 中一致有界，可沿最大步长趋零的网格序列提取弱收敛子列，其弱极限记为 $w$。由 $u_h(t)=u_0+\int_0^t u_h'(s)ds$，将任意固定 $t$ 的积分与任意 Hilbert 空间向量作内积，利用弱收敛及 $u_h(t)$ 的强收敛，得到 $u(t)=u_0+\int_0^t w(s)ds$。故 $u$ 绝对连续且其导数为 $w$ （几乎处处）；$\|w(t)\|\le L$ 几乎处处成立，因为集合 $\{v\in L^2:\|v(t)\|\le L\text{ a.e.}\}$ 是凸且强闭，从而弱闭。

以下将离散法锥不等式传递至 $C(t)$ 对应的法锥，并显式控制集合随时间移动的影响。固定 $t_*\in(0,T)$ 和任意 $z_*\in C(t_*)$，对几乎处处的 $t$，取 $z_h(t)=P_{C(\theta_h(t))}z_*$，有

$$
\|z_h(t)-z_*\|\le L(|t-t_*|+h).
$$

得到如下逐点不等式（积分仅涉及不等式左侧及右端显式上界，故无需额外验证该投影的可测性，左侧采用固定向量 $z_*$）：

$$
\begin{aligned}
\langle-u_h'(t),z_*-u_h(t)\rangle
&\le \langle-u_h'(t),z_* - z_h(t)+\bar u_h(t)-u_h(t)\rangle\\
&\le L^2(|t-t_*|+2h).
\end{aligned}
$$

对任意固定区间 $I\subset(0,T)$ 积分。由于 $u_h$ 一致强收敛至 $u$、$u_h'$ 弱收敛到 $u'$，左端积分收敛到 $\int_I\langle-u'(t),z_*-u(t)\rangle dt$；其中应用 Cauchy–Schwarz 控制替换 $u_h$ 为 $u$ 的误差。令 $h\to0$，右端趋于 $L^2\int_I|t-t_*|dt$。

现在取 $t_*$ 为 $u'$ 的 Bochner Lebesgue 点，此性质对几乎所有 $t_*$ 成立。令 $I=(t_*-\delta,t_*+\delta)\subset(0,T)$，除以区间长度并令 $\delta\downarrow0$。连续性使 $u(t)\to u(t_*)$，由 Lebesgue 点性质知 $u'$ 的平均值趋于 $u'(t_*)$，而右端的平均值趋于零。由此

$$
\langle-u'(t_*),z_*-u(t_*)\rangle\le0 .
$$

上述 Lebesgue 点的满测度集合只依赖 $u'$，而与比较点 $z_*$ 无关。固定任意这样的 $t_*$，上述论证对每个 $z_*\in C(t_*)$ 均成立，故整个法锥包含式在同一满测度集合上成立。

**定理。** 在上述 Hausdorff-Lipschitz 假设下，任意 $u_0\in C(0)$ 均对应唯一的 $L$-Lipschitz 扫掠解 $u$，且任意划分对应的追赶插值满足

$$
\sup_{0\le t\le T}\|u_h(t)-u(t)\|\le\sqrt{8L^2Th}.
$$

由第2至4节的构造，在跨网格估计中令 $k\to0$，结合第1节的唯一性即得结论。若 $L=0$，集合固定，方案和解均为常数，误差为零。

## 155.5 一维单向运动的例子

取 $H=\mathbb R$，$C(t)=[a(t),+\infty)$，其中 $a$ 为非减 Lipschitz 函数。若 $u_0\ge a(0)$，则

$$
u(t)=\max(u_0,a(t)).
$$

事实上，当 $u>a(t)$ 时法锥仅含零向量，$u$ 常数；而在 $u=a(t)$ 时法锥为 $(-\infty,0]$、$u'(t)\ge0$ 几乎处处成立，故 $-u'(t)\le0$ 属于法锥。初值及可行性条件均满足，结合唯一性即得该显式解。离散投影为 $u_{i+1}=\max(u_i,a(t_{i+1}))$，由 $a$ 非减可归纳得到节点值与精确解在各网格时刻的值相同。因而平方根误差估计为普遍上界，在特定问题中可以得到更高精度。

## 习题

<div data-mb-exercise="ch155-ex01">

从法锥的定义证明同一移动集合上的两个解满足初值收缩估计，说明该结论无需假设集合有非空内部。

</div>

<div data-mb-exercise="ch155-ex02">

推导追赶投影的节点位移与插值速度的上界、端点法锥包含式以及插值至瞬时集合的距离估计。

</div>

<div data-mb-exercise="ch155-ex03">

比较任意两个网格（不要求嵌套），严格证明 $\sup_t\|u_h(t)-u_k(t)\|^2\le8L^2T(h+k)$。

</div>

<div data-mb-exercise="ch155-ex04">

在强弱积分极限中，证明第4节不等式的传递，并说明如何在同一满测度时间集合上证明所有比较矢量的法锥不等式。

</div>

<div data-mb-exercise="ch155-ex05">

对下端点单调非减的半轴约束 $C(t)=[a(t),\infty)$ 求显式扫掠解并验证追赶方案在各网格时刻给出精确解。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十五章)
