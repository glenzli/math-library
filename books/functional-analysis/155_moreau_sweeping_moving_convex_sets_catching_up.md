# 第一百五十五章 Moreau 扫掠过程、移动凸集与追赶投影

此前章节研究固定极大单调算子加时间相关外力。若算子本身是随时间移动的可行域的法锥，则问题有不同的结构：当可行域移动，状态必须随它调整，但如果当前位置仍在可行域内，就没有额外运动的驱动力。这称为 Moreau 扫掠过程。本章在一般实 Hilbert 空间中通过逐步追赶投影构造唯一解，并证明统一的平方根步长误差。

## 155.1 移动集合及法锥

设 $H$ 为实 Hilbert 空间，$C(t)\subset H$ 对 $0\le t\le T$ 为非空闭凸集。允许集合无界，但假设其 Hausdorff 距离有限并满足 Lipschitz 条件

$$
d_H(C(t),C(s))\le L|t-s|,\qquad L\ge0,
$$

其中 $d_H(C,D)=\max(\sup_{x\in C}\operatorname{dist}(x,D),\sup_{y\in D}\operatorname{dist}(y,C))$。采用外法锥规范

$$
N_C(x)=\{n\in H:\langle n,z-x\rangle\le0\ \forall z\in C\}\quad(x\in C),
$$

集合外法锥为空。第139章的投影关系为 $x=P_C y$ 当且仅当 $y-x\in N_C(x)$。扫掠过程为

$$
u(t)\in C(t),\quad -u'(t)\in N_{C(t)}(u(t))\quad\text{a.e. }t,\qquad
u(0)=u_0\in C(0).
$$

解要求绝对连续，导数为 Bochner 意义下几乎处处存在的向量。具体来说，若 $C(t)$ 固定，则任意可行初值保持常数满足方程；若集合的一侧边界向内运动并碰到旧位置，法锥关系允许状态被推动到新的可行位置。

任意两个具有相同移动集合的解 $u,v$，对几乎处处时刻均有法锥单调性

$$
\langle-u'(t)+v'(t),u(t)-v(t)\rangle\ge0.
$$

所以 $\frac12(\|u-v\|^2)'\le0$，由此立即得到初值压缩

$$
\|u(t)-v(t)\|\le\|u(0)-v(0)\|.
$$

因而只要构造出解，它必唯一。剩下的主要问题是因为 $N_{C(t)}$ 的定义域在移动，不能简单沿用固定算子的指数公式。

## 155.2 Moreau 追赶方案与插值

取任意有限划分 $0=t_0<t_1<\cdots<t_N=T$，网格宽度 $h=\max(t_{i+1}-t_i)$。定义

$$
u_{i+1}=P_{C(t_{i+1})}u_i .
$$

每一步 $u_i\in C(t_i)$，Hausdorff 假设给

$$
\|u_{i+1}-u_i\|=\operatorname{dist}(u_i,C(t_{i+1}))\le L(t_{i+1}-t_i).
$$

令 $u_h$ 为连接节点的连续分段线性插值，在 $(t_i,t_{i+1}]$ 上记 $\bar u_h(t)=u_{i+1}$、$\theta_h(t)=t_{i+1}$。则几乎处处

$$
-u_h'(t)\in N_{C(\theta_h(t))}(\bar u_h(t)),\qquad
\|u_h'(t)\|\le L,\qquad
\|u_h(t)-\bar u_h(t)\|\le Lh .
$$

这给插值统一 Lipschitz 性；但在无限维 Hilbert 空间中，有界且等度连续并不自动给强收敛子列。因此下面直接比较不同网格，不依赖空间紧性。

## 155.3 跨网格误差及强 Cauchy 性

设另一划分的宽度为 $k$，相同初值的追赶插值为 $u_k$。同一时刻两者的右端点时刻差至多 $h+k$，由移动集合条件，

$$
\operatorname{dist}(\bar u_k,C(\theta_h))\le L(h+k).
$$

取 $\bar u_k$ 在 $C(\theta_h)$ 的投影 $z$。由第2节法锥关系，

$$
\langle u_h',\bar u_h-\bar u_k\rangle
=\langle-u_h',\bar u_k-\bar u_h\rangle
\le\langle-u_h',\bar u_k-z\rangle
\le L^2(h+k).
$$

交换两个网格得 $\langle u_k',\bar u_k-\bar u_h\rangle\le L^2(h+k)$。合并两式，插值间距离的平方导数满足

$$
\begin{aligned}
\tfrac12\frac{d}{dt}\|u_h-u_k\|^2
&=\langle u_h'-u_k',u_h-u_k\rangle\\
&\le2L^2(h+k)+
\|u_h'-u_k'\|\,\|(u_h-\bar u_h)-(u_k-\bar u_k)\|\\
&\le4L^2(h+k).
\end{aligned}
$$

由相同初值积分即有

$$
\|u_h-u_k\|_{C([0,T];H)}^2\le 8L^2 T(h+k).
$$

所以任意逐渐加密网格给一条相同的强一致极限 $u$；这个结论不要求两组网格嵌套。极限保持 $L$-Lipschitz 性。并且 $\operatorname{dist}(u_h(t),C(t))\le Lh+L|\theta_h(t)-t|\le2Lh$，故由集合闭性得到每个 $t$ 上 $u(t)\in C(t)$。

## 155.4 极限满足法锥关系

因为 $u_h'$ 在 Bochner 空间 $L^2(0,T;H)$ 中一致有界，沿某一趋零的网格子列可取弱极限 $w$。由 $u_h(t)=u_0+\int_0^t u_h'(s)ds$，将每个固定 $t$ 的积分与 Hilbert 测试向量配对、通过弱收敛，并利用 $u_h(t)$ 强收敛，得到 $u(t)=u_0+\int_0^t w(s)ds$。因此 $u$ 绝对连续且导数 $w$ 几乎处处存在；$\|w(t)\|\le L$ 几乎处处成立，因为集合 $\{v\in L^2:\|v(t)\|\le L\text{ a.e.}\}$ 是凸且强闭，从而弱闭。

需要把离散的法锥不等式传至真正的 $C(t)$，而不是直接把不同时间的法锥看成同一个图。固定 $t_*\in(0,T)$ 和任意 $z_*\in C(t_*)$，对几乎处处的 $t$，取 $z_h(t)=P_{C(\theta_h(t))}z_*$，有

$$
\|z_h(t)-z_*\|\le L(|t-t_*|+h).
$$

逐点不等式（不需要选择此投影的额外可测性来积分，因为下面的左侧只含固定 $z_*$）为

$$
\begin{aligned}
\langle-u_h'(t),z_*-u_h(t)\rangle
&\le \langle-u_h'(t),z_* - z_h(t)+\bar u_h(t)-u_h(t)\rangle\\
&\le L^2(|t-t_*|+2h).
\end{aligned}
$$

在任意固定区间 $I\subset(0,T)$ 上积分。因 $u_h$ 一致强收敛至 $u$、$u_h'$ 弱收敛到 $u'$，左侧积分收敛到 $\int_I\langle-u'(t),z_*-u(t)\rangle dt$；其中用 Cauchy–Schwarz 控制替换 $u_h$ 为 $u$ 的误差。令 $h\to0$，得右侧 $L^2\int_I|t-t_*|dt$。

现在取 $t_*$ 为 $u'$ 的 Bochner Lebesgue 点，这是几乎所有 $t_*$ 成立的性质。令 $I=(t_*-\delta,t_*+\delta)\subset(0,T)$，除以区间长度并令 $\delta\downarrow0$。连续性使 $u(t)\to u(t_*)$，Lebesgue 点性质使 $u'$ 的平均趋于 $u'(t_*)$，而右边平均趋零。由此

$$
\langle-u'(t_*),z_*-u(t_*)\rangle\le0 .
$$

关键是所选 Lebesgue 点的全集只依赖 $u'$，并不依赖于比较点 $z_*$。对于固定的这类 $t_*$，上述论证对每个 $z_*\in C(t_*)$ 都适用，所以在同一个满测度集合上获得整个法锥条件。

**定理。** 在上述 Hausdorff-Lipschitz 假设下，每个 $u_0\in C(0)$ 都对应一个唯一 $L$-Lipschitz 扫掠解 $u$，且任意划分追赶插值满足

$$
\sup_{0\le t\le T}\|u_h(t)-u(t)\|\le\sqrt{8L^2Th}.
$$

证明是第2至4节的构造、跨网格估计中令 $k\to0$，再结合第1节唯一性。若 $L=0$，集合固定，方案和解均为常数，误差零。

## 155.5 一维单向运动的例子

取 $H=\mathbb R$，$C(t)=[a(t),+\infty)$，其中 $a$ 为非减 Lipschitz 函数。若 $u_0\ge a(0)$，则

$$
u(t)=\max(u_0,a(t)).
$$

事实上在 $u>a(t)$ 时法锥为零、$u$ 常数；在 $u=a(t)$ 时法锥为 $(-\infty,0]$、$u'(t)\ge0$ 几乎处处成立，故 $-u'(t)\le0$ 确属法锥。初值与可行性都成立，唯一性确认此显式解。离散投影为 $u_{i+1}=\max(u_i,a(t_{i+1}))$，由 $a$ 非减可归纳得到各节点恰与精确解一致。这说明一般平方根误差界是统一上界，并不宣称这种简单运动中不能获得更高精度。

## 习题

<div data-mb-exercise="ch155-ex01">

从法锥的定义证明同一移动集合上的两个解满足初值压缩，说明为何此结论不要求集合有非空内部。

</div>

<div data-mb-exercise="ch155-ex02">

推导追赶投影的节点位移、插值速度、端点法锥及插值到瞬时集合的距离界。

</div>

<div data-mb-exercise="ch155-ex03">

比较两个不必嵌套的网格，严格证明 $\sup_t\|u_h(t)-u_k(t)\|^2\le8L^2T(h+k)$。

</div>

<div data-mb-exercise="ch155-ex04">

在强弱积分极限中，核对第4节不等式的传递，并解释如何在同一满测度时间集合上证明所有比较矢量的法锥不等式。

</div>

<div data-mb-exercise="ch155-ex05">

对非减下端点的半轴约束 $C(t)=[a(t),\infty)$ 求显式扫掠解并验证追赶方案在网格点给精确结果。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十五章)
