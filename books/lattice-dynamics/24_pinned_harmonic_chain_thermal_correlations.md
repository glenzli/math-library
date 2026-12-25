# 第二十四章　弹簧链在热平衡时，两个位置会一起摆动多远

前面的谱分析描述一个初始扰动怎样传播。现在改问：把一条弹簧链保持在温度 $T$ 的平衡状态，在两个位置同时量位移，它们的读数有多相关？弹簧希望相邻位移接近，固定在基座上的弱弹簧却不让整链一起移动。对含这两种劲度的二次能量，平衡相关函数就是刚度矩阵的逆。这里先在有限环上把概率定义完整，再准确算出无限长链的衰减长度，以及去掉基座弹簧时为什么只能自然地保留位移差。

## 24.1　先从一条有限环定义平衡

令 $N\ge3$，编号 $0,\ldots,N-1$ 按模 $N$ 相加。相邻劲度 $\kappa>0$，每个位置的固定势劲度 $\nu>0$。设热能单位 $\tau=k_{\rm B}T>0$，定义位移的 Gibbs 密度为 $Z_N^{-1}\exp(-V_N(q)/\tau)$，其中
$$
       V_N(q)=\frac{\kappa}{2}\sum_{j=0}^{N-1}(q_{j+1}-q_j)^2
                       +\frac{\nu}{2}\sum_{j=0}^{N-1}q_j^2 .
\tag{24.1}
$$
若原模型还带有独立的动量二次项，积分掉动量只改变归一化常数。故这里的坐标相关不依赖质量；这与质量会影响动力学色散并不矛盾。

令 $K_N$ 是 $V_N=q^{\mathsf T}K_Nq/2$ 的刚度矩阵，作用为
$$
 (K_Nu)_j=(\nu+2\kappa)u_j-\kappa(u_{j-1}+u_{j+1}).
$$
它正定。正交对角化把 Gibbs 密度拆为一组独立的中心正态，各模态方差为 $\tau$ 除以其刚度特征值，故 $\operatorname{Cov}(q)=\tau K_N^{-1}$。环的平移不改变能量，协方差只随两个位置的差变化。

## 24.2　把单位载荷解回去

记
$$
 \Delta=\sqrt{\nu(\nu+4\kappa)},\qquad
 r=\frac{\nu+2\kappa-\Delta}{2\kappa}\in(0,1),\qquad
 C(n)=\frac{\tau}{\Delta} r^{|n|}.
\tag{24.2}
$$

**定理 24.1（有限环与无限链的热相关）。** 环上的协方差在 $0\le j<N$ 有公式
$$
 \operatorname{Cov}_N(q_0,q_j)=\sum_{m\in\mathbb Z} C(j+mN)
        =\frac{\tau}{\Delta}\frac{r^j+r^{N-j}}{1-r^N}.
\tag{24.3}
$$
因此固定距离时，长环的协方差收敛到 $C(j)$。该极限的归一化相关系数为 $r^{|j|}$，相关长度按格点计为
$$
 \xi=\frac{1}{-\log r}
      =\frac{1}{2\operatorname{arsinh}\sqrt{\nu/(4\kappa)}}.
$$

**证明。** 对 $n\ne 0$，因为 $\kappa(r+r^{-1})=\nu+2\kappa$，把 $C$ 代入同一个三点差分式给零。在 $n=0$，左侧是 $(\nu+2\kappa-2\kappa r)\tau/\Delta=\tau$。于是把 $C$ 按周期 $N$ 求和，绝对收敛且可逐项做有限差分；每个剩余类只在零类得到 $\tau$。正定性保证这正是逆矩阵的一列。分开正向与反向的几何级数即得 (24.3)。对任意固定的有限组位置，这些中心高斯向量的协方差均按同一公式收敛，给出长环极限。最后令 $r=e^{-a}$，差分方程的根关系给 $2\cosh a=2+\nu/\kappa$；使用 $\cosh a-1=2\sinh^2(a/2)$ 得所写的 $\xi$。$\square$

在大环上从 $0$ 到 $j$ 有两条路径，(24.3) 中的 $r^j$ 与 $r^{N-j}$ 分别读出两侧衰减；它们不是两种不同的动力学模态。固定势很弱时，$\xi\sim\sqrt{\kappa/\nu}$，远处的位移会在更长的距离上同向起伏。

## 24.3　去掉固定势，能保留什么

先取长环极限，再令 $\nu\downarrow0$。单点方差 $C(0)=\tau/\Delta$ 发散；但对固定整数 $m\ge1$，
$$
 \operatorname{Var}(q_m-q_0)
  =\frac{2\tau(1-r^m)}{\Delta}
  =\frac{\tau}{\kappa}\frac{2r}{1+r}\sum_{j=0}^{m-1}r^j
       \longrightarrow \frac{\tau}{\kappa}m .
\tag{24.4}
$$
第二式用了 $\Delta=\kappa(r^{-1}-r)$。削弱固定势主要放松了整段的共同位移，取差后这部分起伏消掉。若在有限环里直接令 $\nu=0$，常向量成为刚度零模，原坐标相对于全空间 Lebesgue 测度已没有可归一化的 Gibbs 密度；下一章把参考位置固定，改用梯度来描述。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1　具体看一下相邻位移。** 取 $\nu=\kappa=\tau=1$。求无限链的 $C(0),C(1)$ 及 $\operatorname{Var}(q_1-q_0)$。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2　环比无限链多出多少相关。** 对 $0\le j<N$，写出 $\operatorname{Cov}_N(q_0,q_j)-C(j)$ 的精确表达式。若只观测 $0\le j\le M<N$，给出以 $r^{N-M}$ 表示的统一上界。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3　为什么平均位移受基座劲度控制。** 求有限环的平均位移 $\overline q=N^{-1}\sum_j q_j$ 的方差。再用 (24.2) 算出 $\sum_{j\in\mathbb Z} C(j)$，比较两者。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4　观测距离也逐渐拉长。** 若 $\nu\downarrow0$，整数 $m=m(\nu)$ 满足 $m\sqrt{\nu/\kappa}\to b>0$，求 $\sqrt{\kappa\nu}\operatorname{Var}(q_m-q_0)/\tau$ 的极限。这里采用长环后的协方差。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5　空间梯度的相关。** 令 $g_j=q_{j+1}-q_j$。用 $C$ 表示 $\operatorname{Cov}(g_0,g_m)$，并求固定 $m\ge0$ 时 $\nu\downarrow0$ 的极限。何以这个结论比“单点方差发散了”更能解释链的局部形变？

</div>

[查看本章题解](SOLUTIONS.md#第二十四章)
