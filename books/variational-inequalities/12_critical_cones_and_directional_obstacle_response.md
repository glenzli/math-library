# 第十二章　刚好贴住又没有反力的节点，会朝哪边走

先前我们用两个严格不等式保证接触名单稳定：已经悬空的节点有正的间隙，稳稳压在障碍上的节点有正的反力。如果一个节点恰好贴住，却没有任何反力，极小的载荷变化就可能使它朝两个不同方向走。这个情形并非只能靠扰动几次做猜测。对有限维的二次障碍问题，可以把原问题在基准点附近精确地换成一个临界锥上的小问题；哪些坐标应当保留限制、哪些可以自由移动，全部由原解的位移和反力给出。

## 12.1 把载荷和解的距离联系起来

沿用[第十章](10_discrete_obstacle_active_sets_and_stability.md)的记号。设 $A\in\mathbb R^{n\times n}$ 对称正定，最小特征值为 $\alpha>0$，记
$$
w(b)=\arg\min_{w\ge0}\left(\frac12 w^\mathsf TAw-b^\mathsf Tw\right),
\quad
r(b)=Aw(b)-b .
$$
这里和下文的向量不等式逐分量理解。由第十章，$w\ge0$、$r\ge0$，且 $w_i r_i=0$；严格凸性使这些条件确定唯一的 $w$。记 $\|v\|_A^2=v^\mathsf TAv$、$\|g\|_{A^{-1}}^2=g^\mathsf T A^{-1}g$。

**命题 12.1（载荷的 Lipschitz 界）。** 对任意 $b,\widetilde b$，
$$
\|w(b)-w(\widetilde b)\|_A\le \|b-\widetilde b\|_{A^{-1}},
\qquad
\|w(b)-w(\widetilde b)\|_2\le \alpha^{-1}\|b-\widetilde b\|_2.
$$

**证明。** 以 $\widetilde w=w(\widetilde b)$ 测试 $w=w(b)$ 的变分不等式，再以 $w$ 测试 $\widetilde w$ 的不等式。相加、整理，$\Delta w=w-\widetilde w$ 满足
$$
\|\Delta w\|_A^2\le(b-\widetilde b)^\mathsf T\Delta w .
$$
用 $A^{1/2}$ 与 $A^{-1/2}$ 作 Cauchy–Schwarz 给出第一式；也可直接用 $\|\Delta w\|_A^2\ge\alpha\|\Delta w\|_2^2$ 与普通 Cauchy–Schwarz 给出第二式。零差时两式自动成立。

## 12.2 有一批坐标必须等问题解出来才知道接不接触

固定基准载荷 $b_0$，写 $w_0=w(b_0)$、$r_0=Aw_0-b_0$。把坐标分成三个互斥集合：
$$
J_{\mathrm{free}}=\{i:(w_0)_i>0\},\quad
J_{\mathrm{fixed}}=\{i:(r_0)_i>0\},\quad
J_{\mathrm{weak}}=\{i:(w_0)_i=(r_0)_i=0\}.
$$
有正间隙的坐标可以在两方向移动；有正反力的坐标先保持固定；两者都为零的坐标只可以向可行的一侧移动。这样得到临界锥
$$
C=\{v\in\mathbb R^n: v_i=0\ (i\in J_{\mathrm{fixed}}),\
                        v_i\ge0\ (i\in J_{\mathrm{weak}})\}.
$$
对增量载荷 $h$ 定义
$$
v(h)=\arg\min_{v\in C}\left(\frac12 v^\mathsf TAv-h^\mathsf Tv\right).
$$
这是另一个严格凸的二次问题。它允许 $J_{\mathrm{free}}$ 上出现负增量，不允许在 $J_{\mathrm{weak}}$ 上出现负增量。

**定理 12.2（临界锥给出局部精确响应）。** 存在 $\delta>0$，使对每个 $\|h\|_2<\delta$，
$$
w(b_0+h)=w_0+v(h).
$$
所以对任何方向 $h$、任何 $h_t\to h$，
$$
\lim_{t\downarrow0}\frac{w(b_0+t h_t)-w(b_0)}{t}=v(h).
$$
当且仅当 $J_{\mathrm{weak}}$ 为空，$w$ 在 $b_0$ 对整个载荷空间 Fréchet 可微。

**证明。** 以零向量测试锥上的变分不等式，得 $\alpha\|v\|_2^2\le h^\mathsf Tv$，故 $\|v(h)\|_2\le\|h\|_2/\alpha$。令 $s=Av(h)-h$；则 $\|s\|_2\le(1+\|A\|_{\mathrm{op}}/\alpha)\|h\|_2$。锥问题的最优性条件在三个集合上分别是
$$
s_i=0\quad(i\in J_{\mathrm{free}}),\qquad
v_i=0\quad(i\in J_{\mathrm{fixed}}),\qquad
0\le v_i\ \perp\ s_i\ge0\quad(i\in J_{\mathrm{weak}}),
$$
其中 $\perp$ 表示乘积为零。第一条可用正负方向的任意小试探；第三条可分别用坐标增大和把该坐标降到零的试探验证。

令 $\gamma=1+\|A\|_{\mathrm{op}}/\alpha$。取 $\delta$ 为两个可能存在的门槛之最小：$\alpha\min_{i\in J_{\mathrm{free}}}(w_0)_i$ 以及 $\gamma^{-1}\min_{i\in J_{\mathrm{fixed}}}(r_0)_i$（空集合忽略；都为空时可任选正 $\delta$）。此时 $w_0+v$ 在原自由坐标上仍严格为正，$r_0+s$ 在原固定坐标上仍严格为正；弱接触坐标上直接继承锥条件。因此 $(w_0+v,r_0+s)$ 是新载荷的完整互补对，唯一性给出精确响应。

因 $C$ 是锥，$v(th)=t v(h)$ 对 $t>0$ 成立（缩放变量后目标乘 $t^2$）。而命题 12.1 的变分不等式比较同样适用于 $C$，故 $v$ 连续。这得到对变化方向 $h_t$ 的极限。当 $J_{\mathrm{weak}}$ 为空，$C$ 是线性子空间，解一个固定主子系统，$v$ 对 $h$ 线性。反过来，若 $i\in J_{\mathrm{weak}}$，取 $h=Ae_i$，其中 $e_i$ 是第 $i$ 个坐标单位向量，锥问题的无约束最小点 $e_i$ 已可行，故 $v(h)=e_i$；但 $v(-h)_i\ge0$，所以响应映射不可能是线性导数。

**例 12.3（无反力的接触，不是「固定在零」）。** 当 $n=1$、$A=[a]$ 且 $a>0$ 时，$w(b)=(b/a)_+$，其中 $q_+=\max(q,0)$。在 $b_0=0$，同一个基准点对正向载荷的响应为正，对负向载荷的响应为零。若把基准点一律归到固定名单，会丢掉正向响应；一律当成自由又会产生不可行的负间隙。

上述精确结论用到了有限个坐标与严格正间隙的最小值。连续障碍问题中临界锥的方向可微性需要另外的函数空间条件，可以参读 [Mignot 的原论文](https://doi.org/10.1016/0022-1236(76)90017-3)，不能从这里直接把有限维门槛照搬过去。

## 习题

<div data-mb-exercise="ch12-ex01">

**习题 12.1。** 取 $A=I_3$、$b_0=(2,0,-1)$，写出临界锥与对方向 $h$ 的响应。给出一个简单的显式半径，使该响应也等于精确增量。

</div>

<div data-mb-exercise="ch12-ex02">

**习题 12.2。** 取
$$
A=\begin{pmatrix}2&-1\\-1&2\end{pmatrix},\qquad b_0=(2,-1).
$$
先求基准的 $w_0,r_0$；再对任意方向增量 $h=(p,q)$，求 $v(h)$，给出第二个节点离开障碍的条件。

</div>

<div data-mb-exercise="ch12-ex03">

**习题 12.3。** 原问题以 $z\ge\psi$ 为约束、载荷为 $f$，令 $z=\psi+w$ 后有效载荷 $b=f-A\psi$。若分别对 $f,\psi$ 施加方向 $g,\eta$，求 $z$ 的方向响应。再沿用习题 12.2 的基准 $A,b_0$，取 $g=0,\eta=(0,1)$ 算出实际响应。

</div>

<div data-mb-exercise="ch12-ex04">

**习题 12.4。** 当所有原接触坐标有正反力时（没有 $J_{\mathrm{weak}}$），把 Fréchet 导数矩阵按 $J_{\mathrm{free}},J_{\mathrm{fixed}}$ 的顺序写出。证明它对称半正定，秩等于自由坐标个数；解释零自由坐标的情形。

</div>

<div data-mb-exercise="ch12-ex05">

**习题 12.5。** 对习题 12.2 的基准，以 $b_\pm(t)=b_0+t(2,-1)\pm t^2(0,1)$ 改变载荷。计算充分小的正 $t$ 下的解与第二坐标反力。为什么相同的一阶响应不能预报弱接触点最终走哪一边？

</div>
