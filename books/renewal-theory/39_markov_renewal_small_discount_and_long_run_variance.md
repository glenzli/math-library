# 第三十九章　把折现率降到零，留下的是每单位时间怎样的波动

上一章用矩阵算出任意正折现率的均值与方差。把折现率降到零，相当于把眼光放得越来越远，单次段落的差别会被大量段落累积。下面把这两笔账分开：累计均值按实际时间增长；波动中真正积存的是一份鞅差。由此可精确比较低折现率方差与固定时间累计报酬的长期方差。

## 39.1 用一个有界校正抵消入口记忆

沿用上一章的有限状态、时长 $\ell\le H_k\le u$ 及 $|R_k|\le B$ 的条件，现要求入口转移矩阵 $P$ 不可约，记平稳行向量为 $\pi$。令
$$
 h_i=\mathbb E_iH_1,\quad r_i=\mathbb E_iR_1,\quad
 \bar h=\pi h,\quad \rho=\frac{\pi r}{\bar h}.
$$
$\rho$ 是按物理时间折算的总体报酬率，而非访问一次的平均。对 $g_i=r_i-\rho h_i$ 有 $\pi g=0$，所以能解有限链的 Poisson 方程
$$
 (I-P)v=g,\qquad \pi v=0.
\tag{39.1}
$$
不可约性保证 $I-P$ 的零空间只含常量；值域恰为 $\pi$ 均值零的子空间，故这个规范下解唯一，即便链有周期仍成立。

在第 $k+1$ 段定义
$$
 U_{k+1}= R_{k+1}-\rho H_{k+1}+v(J_{k+1})-v(J_k),
 \qquad a_i=\mathbb E_i U_1^2 .
\tag{39.2}
$$
设 $\mathcal F_k$ 为完成第 $k$ 段时知道的全部记录，则 $\mathbb E[U_{k+1}\mid\mathcal F_k]=g(J_k)+(Pv)(J_k)-v(J_k)=0$，且条件二阶矩为 $a(J_k)$。加上校正以后，各段的中心化创新成为有界鞅差；但没有假设原始报酬、持续时间或状态相互独立。

## 39.2 折现总量只和折现鞅差相差一个有界项

**定理 39.1（低折现率的前两阶）。** 对任意固定入口状态 $i$，
$$
 \mathbb E_iY_d=\rho/d+O(1),\qquad
 \lim_{d\downarrow0}2d\,\operatorname{Var}_i(Y_d)
     =\frac{\pi a}{\bar h}.
\tag{39.3}
$$
定义 $W_d=\sum_{k\ge0}e^{-dS_k}U_{k+1}$。证明分两步：$Y_d-\rho/d-W_d$ 有与 $d$ 无关的确定界，而 $W_d$ 的条件二阶矩可用上一章的矩阵精确展开。

**证明：先把时钟和支付时刻对上。** 设 $w_k=e^{-dS_k}$，它从一递减到零。将每笔报酬从段末权重 $w_{k+1}$ 换到段首权重 $w_k$，总差至多 $B\sum_{k\ge0}(w_k-w_{k+1})=B$。对时间项，把 $\sum_k w_k H_{k+1}$ 与 $\int_0^\infty e^{-ds}ds=1/d$ 比较。每段的矩形近似多算
$$
 w_k\int_0^{H_{k+1}}(1-e^{-dr})\,dr
 \le u\,(w_k-w_{k+1}),
$$
相加至多为时长上界 $u$。最后，由求和分部，$\sum_k w_k[v(J_k)-v(J_{k+1})]$ 的绝对值至多 $2\|v\|_\infty$。将三项合在一起，得到
$$
 |Y_d-\rho/d-W_d|\le B+|\rho|u+2\|v\|_\infty .
\tag{39.4}
$$
这里的 $w_k$ 在 $\mathcal F_k$ 下已知，故 $W_d$ 的项是平方可积且正交的鞅差，$\mathbb E_iW_d=0$。这就证明了均值式。

**证明：用折现算子算波动。** 正交性给
$$
 \mathbb E_iW_d^2
   =\sum_{k\ge0}\mathbb E_i[e^{-2dS_k}a(J_k)]
   =[(I-A_{2d})^{-1}a]_i .
$$
由逐段条件期望，第 $k$ 项就是矩阵幂 $A_{2d}^ka$。对 $\delta\downarrow0$，令 $z_\delta=\delta(I-A_\delta)^{-1}a$。行和界给出 $\|z_\delta\|_\infty\le\delta\|a\|_\infty/(1-e^{-\ell\delta})$，于是可沿子序列取极限。由 $(I-A_\delta)z_\delta=\delta a$ 及 $A_\delta\to P$，任何极限都是某个常向量 $c\mathbf1$。再将方程左乘 $\pi$ 并除以 $\delta$：
$$
 \pi\frac{P-A_\delta}{\delta}z_\delta=\pi a.
$$
矩阵 $(P-A_\delta)/\delta$ 逐项趋向 $\mathbb E_i[H_1 1_{\{J_1=j\}}]$，其行和为 $h$，故 $c\,\bar h=\pi a$。各子序列同极限，所以 $2d\,\mathbb E_iW_d^2\to\pi a/\bar h$。由于（39.4）的余项在绝对值上一致有界，方差相差的交叉协方差至多是常数倍 $d^{-1/2}$，余项方差有界；乘 $2d$ 后二者都消失，得到（39.3）。

## 39.3 固定时长累计的方差正是同一个系数

令 $N(t)=\max\{n:S_n\le t\}$，累计报酬 $C(t)=\sum_{k=1}^{N(t)}R_k$。取过界下标 $\tau=N(t)+1$。相应鞅和可写成 $\sum_{k\ge0}1_{\{S_k\le t\}}U_{k+1}$；指标在第 $k$ 段结束时已知，因而鞅差仍互相正交，其方差为 $\mathbb E_i\sum_{k=0}^{N(t)}a(J_k)$。用入口链遍历定理与有界鞅差大数定律，$S_n/n\to\bar h$ 几乎必然：把每段耗时拆成 $h(J_k)$ 和有界条件零均值差即可。于是 $N(t)/t\to1/\bar h$，又因为 $N(t)\le t/\ell$，支配收敛给
$$
 \frac1t\mathbb E_i\sum_{k=0}^{N(t)}a(J_k)
      \longrightarrow \frac{\pi a}{\bar h}.
$$
未完成段引起的超时 $S_\tau-t$ 至多 $u$，多算的一笔报酬和入口校正也都有界，所以 $C(t)-\rho t$ 与该鞅和相差一致有界。与（39.4）同样比较方差，得到
$$
 \lim_{t\to\infty}\frac{\operatorname{Var}_i(C(t))}{t}
   = \frac{\pi a}{\bar h}
   =\lim_{d\downarrow0}2d\,\operatorname{Var}_i(Y_d).
\tag{39.5}
$$
这里特意将鞅和算到首个越过观察时刻的段，再用一个有界项减回去；若直接在鞅差上乘「该段已经结束」的指标，这个指标会偷看当前段的耗时，通常不再可预测。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1（报酬正比于时间）。** 如果 $R_k=cH_k$ 对所有段恒成立，求 $\rho,v,U_k$ 及（39.5）的极限。耗时即使随机，为什么累计报酬的波动仍可有界？

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2（在两个状态之间留或换）。** 状态记为 $+1,-1$，每段耗时一，报酬等于入口状态。每步以概率 $q\in(0,1]$ 换到另一状态，否则留下。求 $\rho,v(i),a_i$ 与长期方差系数。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3（同一耗时下的矩阵极限）。** 若每段耗时都是 $h_0>0$，对任意列向量 $z$ 算出 $\pi\,\delta(I-A_\delta)^{-1}z$；将 $\delta$ 降为零，核对它的极限。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4（可预测和已经发生不是一回事）。** 单状态模型中，每段等概率取 $(H,R)=(1,1),(2,-1)$。求 $U_1$，分别算 $\mathbb E[1_{\{S_0\le1\}}U_1]$ 和 $\mathbb E[1_{\{S_1\le1\}}U_1]$，说明为什么不能在证明中交换这两个指标。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5（相同边际，相关不同）。** 继续用练习 39.2，比较 $q=1/4,1/2,3/4$ 三种环境。三者的平稳单段报酬方差和长期每单位时间方差是否相同？计算精确数值。

</div>
