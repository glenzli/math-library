# 第三十二章　复返维数里的 Green 值都发散，怎样从有限差中恢复一组点的精确长尾系数

上一章在三维及更高维用有限 Green 矩阵计算了一组格点的长期剩余质量。但一维和二维的 Green 值会共同发散，因此不能直接令变换参数为零再对整矩阵求逆。好在发散主要是一份公共的常数项，点与点之间的 Green 差却有有限极限。本章把这部分发散显式分离，并在总权为一的超平面上构造有限的能量最小问题。随后利用单调密度 Tauber 引理，将变换域的系数严格还原为物理时间中的长尾。

## 32.1　公共发散项和有限势差

沿用第三十一章的 $K,z_i,q_i,S_x(t),v_\mu(x),a_\mu,Q$。本章限定 $d=1,2$。记
$$
 g_\mu=G_\mu(0),\qquad D_\mu(x)=G_\mu(0)-G_\mu(x),\quad
 \mathsf D_\mu=(D_\mu(z_i-z_j))_{i,j},\qquad
 H_\mu=Q^{-1}-\mathsf D_\mu.
 \tag{32.1}
$$
第二十九章证明固定 $x$ 时 $D_\mu(x)\to D(x)<\infty$，$D(x)\ge0$ 且 $D(0)=0$。令 $\mathsf D$ 为其对应有限矩阵，并取 $H=Q^{-1}-\mathsf D$。则
$$
 A_\mu=Q^{-1}+\mathsf G_\mu=g_\mu\mathbf1\mathbf1^\mathsf T+H_\mu,
 \qquad g_\mu\to\infty .
 \tag{32.2}
$$
注意 $H_\mu$ 未必在全空间正定，但当 $\mathbf1^\mathsf T h=0$ 时，公共发散项消失，故
$$
 h^\mathsf T H_\mu h=h^\mathsf T A_\mu h
                     \ge h^\mathsf TQ^{-1}h.
 \tag{32.3}
$$
令 $\mu\downarrow0$ 后，$H$ 在该零和超平面上仍严格正定。这是分离发散常数后可以保留的有限信息。

## 32.2　总权为一的最小化与精确变换

**定理 32.1（归一能量问题）。** 对 $\mu>0$，定义
$$
 m_\mu=\operatorname*{arg\,min}_{\mathbf1^\mathsf T w=1}
                         w^\mathsf TH_\mu w,\quad
 h_\mu=m_\mu^\mathsf T H_\mu m_\mu.
 \tag{32.4}
$$
则该最小点存在唯一、各分量严格正，且
$$
 H_\mu m_\mu=h_\mu\mathbf1,\qquad
 a_\mu=\frac{m_\mu}{g_\mu+h_\mu},\qquad
 v_\mu(x)=\frac{h_\mu+d_\mu(x)^\mathsf Tm_\mu}{g_\mu+h_\mu}.
 \tag{32.5}
$$
其中 $d_\mu(x)=(D_\mu(x-z_i))_{i=1}^m$。

**证明。** 上章 $a_\mu=A_\mu^{-1}\mathbf1>0$。令 $C_\mu=\mathbf1^\mathsf Ta_\mu>0$ 和 $m_\mu=a_\mu/C_\mu$，于是归一向量严格正且总和一。由 (32.2)，
$$
 H_\mu m_\mu=(C_\mu^{-1}-g_\mu)\mathbf1 .
$$
左乘 $m_\mu^\mathsf T$，知右侧系数即 $h_\mu$。对任意仿射超平面上的 $w=m_\mu+\xi$（$\mathbf1^\mathsf T\xi=0$），有
$$
 w^\mathsf T H_\mu w=h_\mu+\xi^\mathsf TH_\mu\xi\ge h_\mu
$$
且由 (32.3) 等号只在 $\xi=0$ 时成立。因此该向量恰是唯一最小点。$C_\mu^{-1}=g_\mu+h_\mu$ 给第二式，分母严格正。自由 Green 向量为 $g_\mu\mathbf1-d_\mu(x)$，将第二式代入 (31.3)，整理即得到最后的变换。$\square$

不要将 $h_\mu$ 单独解释为一定非负的能量值。它是在减去公共常数项以后余下的二次型最小值，可以是负数；真正的 $A_\mu$ 在全空间正定，故 $g_\mu+h_\mu>0$ 始终成立。

**定理 32.2（极限势差问题）。** 令
$$
 m=\operatorname*{arg\,min}_{\mathbf1^\mathsf T w=1} w^\mathsf THw,\qquad
 h=m^\mathsf THm.
$$
它有唯一解，且 $m_\mu\to m$、$h_\mu\to h$，$m_i\ge0$、$\sum_i m_i=1$。设
$$
 b(x)=h+\sum_i m_iD(x-z_i).
 \tag{32.6}
$$
则对任意格点 $x$，
$$
 \lim_{\mu\downarrow0} g_\mu v_\mu(x)=b(x)>0 .
 \tag{32.7}
$$
特别 $b(z_i)=q_i^{-1}m_i$，因此实际上每个 $m_i>0$。

**证明。** 先用 $H$ 在零和超平面上严格正的 (32.3) 极限式。任意仿射向量写为固定的 $w_0+\xi$，其中 $\mathbf1^\mathsf T w_0=1,\sum_i\xi_i=0$；二次目标在 $\xi$ 上严格凸且强制，所以有唯一极小点。对 $\mu>0$，$m_\mu$ 皆为非负且总和一的向量，故位于紧的概率单纯形。取任意 $\mu$ 趋零的序列，选择一个收敛子序列，其极限 $m'$ 满足 $m'^\mathsf T Hm'\le w^\mathsf THw$ 对每个总和一的 $w$ 成立：这是最小不等式借有限维矩阵和向量收敛取得的。所以任何子序列极限均为唯一的 $m$，从而完整极限成立；$h_\mu\to h$ 随之成立。由 (32.5) 以及 $g_\mu\to\infty$ 得 $g_\mu v_\mu(x)\to b(x)$。$Hm=h\mathbf1$ 由 (32.5) 取极限；写出第 $i$ 项即得到 $b(z_i)=q_i^{-1}m_i$。

还需证明这个极限系数严格正，不能仅因 $v_\mu(x)>0$ 就得出它的缩放极限严格正。至少有一个 $m_j>0$，故 $b(z_j)=q_j^{-1}m_j>0$。对固定任意起点 $x$，取任意 $T>0$，连续时间最近邻游走在此时有 $p_T(x,z_j)>0$：沿一条有限长度的路径到达 $z_j$ 再不跳跃，正概率事件即给下界。由 Markov 条件化及 $V\le q_{\max}$，
$$
 S_x(t+T)\ge e^{-q_{\max}T}p_T(x,z_j)S_{z_j}(t)=c S_{z_j}(t),
 \qquad c>0.
$$
带时间指数权积分，得到 $v_\mu(x)\ge c e^{-\mu T}v_\mu(z_j)$。乘以 $g_\mu$ 再取极限，得 $b(x)\ge c b(z_j)>0$。应用到所有点 $z_i$，又证明每个 $m_i=q_i b(z_i)$ 严格正。$\square$

上述严格正性使接下来的 Tauber 主项可使用等价符号；仅知道非负系数不足以推出精确主阶。

## 32.3　长时间剩余质量的精确主项

**定理 32.3（有限软点集的复返尾）。** 固定非空有限点集及每个 $q_i>0$，取任意起点 $x$。在一维和二维分别有
$$
 \begin{aligned}
 d=1:\quad S_x(t)&\sim\frac{2\sqrt{\kappa}}{\sqrt\pi}\,b(x)\,t^{-1/2},\\
 d=2:\quad S_x(t)&\sim4\pi\kappa\,b(x)\,(\log t)^{-1}.
 \end{aligned}
 \tag{32.8}
$$

**证明。** 由定义 $v_\mu=\mu\widehat S_x(\mu)$ 与定理32.2，
$\widehat S_x(\mu)\sim b(x)/(\mu g_\mu)$。在一维，第28章证明 $g_\mu\sim(2\sqrt{\kappa\mu})^{-1}$，所以 $\widehat S_x\sim 2\sqrt\kappa b(x)\mu^{-1/2}$。在二维，$g_\mu\sim(4\pi\kappa)^{-1}\log(1/\mu)$，于是 $\widehat S_x\sim4\pi\kappa b(x)/[\mu\log(1/\mu)]$。因为 $S_x$ 非负、非增而且变换有限，定理32.2中的主项系数 $b(x)>0$，这两种渐近可直接应用引理30.1的单调密度 Tauber 形式，分别取 $\rho=1/2$ 与 $\rho=1$（后一种慢变函数为 $1/\log t$）。Gamma 常数分别为 $\sqrt\pi$ 与一，得 (32.8)。$\square$

所以有限点集不会改变一维与二维各自的尾指数，但长尾系数由一个条件正定的有限势差矩阵决定，不能简单把每个单点的长尾系数相加。由 (32.8)，两维的长时间剩余最终都趋零。

## 32.4　一维、两点的显式例子

取 $K=\{0,R\}$、$R$ 为正整数，并令两点强度均为 $q>0$。一维格点 Green 差由第二十九章练习29.3给 $D(x)=|x|/(2\kappa)$。置 $D_R=R/(2\kappa)$，于是
$$
 H=\begin{pmatrix}q^{-1}&-D_R\\-D_R&q^{-1}\end{pmatrix}.
$$
在总和一的约束下，对称性和唯一最小性给 $m=(1/2,1/2)^\mathsf T$。故
$$
 h=(q^{-1}-D_R)/2,\qquad
 b(x)=\frac12\big[q^{-1}-D_R+D(x)+D(x-R)\big].
 \tag{32.9}
$$
当 $0\le x\le R$，两个距离之和为 $R$，从而 $b(x)=1/(2q)$；在区间外，$b(x)=1/(2q)+\operatorname{dist}(x,[0,R])/(2\kappa)$。于是两点之间所有固定起点的领先尾系数相同，强度相等时恰为单点从其自身出发的系数的一半。该结论只适用于距离 $R$ 和正强度 $q$ 均固定后取长时间极限；并不允许将 $R\to\infty$ 与时间极限任意交换。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　极限势差的条件正定。** 对任意 $w$ 满足 $\sum_iw_i=0$，从 (32.2) 直接证明 $w^\mathsf THw\ge\sum_i q_i^{-1}w_i^2$。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　一维双点不同强度。** 令 $K=\{0,R\}$，两强度 $q_1,q_2$ 不同，记 $d_R=D(R)$。将 $m=(s,1-s)$ 代入极限能量问题，求 $s$ 的精确公式，并给 $b(0),b(R)$。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　相等强度的区间内外。** 在第32.4节中，取 $\kappa=1,q=2,R=3$。计算 $b(1)$ 与 $b(5)$，写出两起点的领先时间尾。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　有限能量最小值可以为负。** 对等强度的一维双点例子，给出 $h<0$ 的充要条件；解释它为什么不违背正定性及 $b(x)>0$。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　单个点的还原。** 当 $m=1$ 时，求 $m,h,b(x)$，代入 (32.8) 检验是否恰好恢复第三十章的两维主项。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
