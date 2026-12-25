# 第二十五章　越过稀有阈值之后，超出的能量通常有多少

假定一组坐标的维数比例只有一半，却已知它分到了至少六成的总能量。大偏差指出最可能的点在六成边界附近，但仍有两个不同的问题：组总量通常比阈值高多少，以及组内分配还会多大幅度波动。因为分级的 Dirichlet 表示能把二者精确分离，这个模型给出两个同时存在而量级不同的极限。

## 25.1　Beta 右尾的端点尺度

沿用[第二十四章](24_sphere_block_energy_large_deviations.md)的记号，固定非空真组 $A$，令 $b_N=\sum_{j\in A}\beta_{j,N}\to b\in(0,1)$。由命题 23.3，$W_N=\sum_{j\in A}P_{j,N}$ 的形状参数为 $Nb_N/2$、$N(1-b_N)/2$ 的 Beta 变量。设 $b<c<1$，记其密度为 $f_N$，并令
$$
                      \kappa=I_b'(c)=\frac{c-b}{2c(1-c)}>0 .
$$

**定理 25.1（超过阈值的指数极限）。** 有
$$
 \Pr(W_N\ge c)=\frac{f_N(c)}{N\kappa}(1+o(1)),\qquad
 \mathcal L\bigl(N(W_N-c)\mid W_N\ge c\bigr)
                  \longrightarrow \operatorname{Exp}(\kappa)
             \quad\hbox{（全变差）}.
 \tag{25.1}
$$
参数 $\kappa$ 是速率，即极限密度为 $\kappa e^{-\kappa u}$，$u\ge0$。

**证明。** 写
$$
   \psi_N(w)=\left(\frac{b_N}2-\frac1N\right)\log w
          +\left(\frac{1-b_N}2-\frac1N\right)\log(1-w).
$$
充分大的 $N$ 时两个括号都为正，$\psi_N$ 严格凹；$\psi_N'(c)\to-\kappa$。对 $0\le u<N(1-c)$，密度比
$$
      R_N(u)=\frac{f_N(c+u/N)}{f_N(c)}
                     =e^{N[\psi_N(c+u/N)-\psi_N(c)]}
$$
由凹性至多 $e^{-(\kappa/2)u}$（$N$ 足够大），区间外补零。每个固定 $u$ 上，中值点趋于 $c$，故指数趋于 $-\kappa u$。控制收敛给 $\int_0^\infty R_N(u)\,du\to1/\kappa$，并给密度比的 $L^1$ 收敛。原右尾积分经换元 $w=c+u/N$ 等于 $f_N(c)N^{-1}\int R_N$，得到首式。条件密度为 $R_N/\int R_N$，由归一化和 $L^1$ 收敛得全变差收敛。$\square$

这里把阈值固定在 $b$ 上方。若 $c=b$，式中 $\kappa=0$，控制端点的线性项消失，不能套用长度约为 $N^{-1}$ 的尾部近似；若阈值和有限体积中心 $b_N$ 相距至多 $O(N^{-1/2})$，应改用中心极限尺度；若中心还在更快漂移，须另外分析该偏移。

## 25.2　组内波动不会被稀有事件挤扁

分别写两组内部比例向量
$$
 Z_j^A=P_j/W_N\ (j\in A),\qquad
 Z_j^B=P_j/(1-W_N)\ (j\notin A).
$$
设 $a_{j,N}=\beta_{j,N}/b_N$、$a_j=\beta_j/b$（$j\in A$），以及 $v_{j,N}=\beta_{j,N}/(1-b_N)$、$v_j=\beta_j/(1-b)$（$j\notin A$）。构造最优阈值向量 $x_N^\ast$，其两组分别为 $c a_N$ 与 $(1-c)v_N$。由命题 23.3，两个组内比例向量彼此独立，且共同独立于 $W_N$。因此在事件 $\{W_N\ge c\}$ 下，它们各自的分布仍是未加条件时的原分布，并保持独立。

**定理 25.2（条件下的两个同时尺度）。** 在该条件下，
$$
    \left(N(W_N-c),\ \sqrt N(P^A-c a_N),\
                          \sqrt N(P^B-(1-c)v_N)\right)
       \ \Longrightarrow\ (U,\,cG_A,\,(1-c)G_B).
 \tag{25.2}
$$
右侧三项独立，$U\sim\operatorname{Exp}(\kappa)$，$G_A,G_B$ 是中心正态向量，分别有协方差
$$
 \frac{2}{b}\bigl(\operatorname{diag}(a)-aa^\mathsf T\bigr),\qquad
 \frac{2}{1-b}\bigl(\operatorname{diag}(v)-vv^\mathsf T\bigr) .
 \tag{25.3}
$$
一个组若仅有一个块，其组内比例恒一，对应的正态向量退化为零。

**证明。** 由定理23.4，在 $A$ 组内以总维数 $Nb_N$ 作为归一化尺度，可得
$\sqrt{Nb_N}(Z^A-a_N)$ 的协方差极限为 $2(\operatorname{diag}(a)-aa^\mathsf T)$；换成 $\sqrt N$ 即乘 $b^{-1/2}$。补集同理。因为各组内向量与 $W_N$ 独立，条件化后有限 $N$ 的联合特征函数仍因子化，所以两个正态极限和定理 25.1 的指数极限联合收敛，且独立。另一方面，条件下 $N(W_N-c)$ 紧，从而 $\sqrt N(W_N-c)\to0$ 依概率。用
$$
  \sqrt N(P^A-ca_N)
       =c\sqrt N(Z^A-a_N)+\sqrt N(W_N-c)Z^A
$$
及 $Z^A$ 的坐标有界，第二项趋于零；补集的对应项只换符号。Slutsky 定理给 (25.2)。$\square$

用总能量单位而不是比例单位时，组总能量是 $NW_N$，比阈值多出的 $NW_N-Nc$ 仍是常数量级；组内能量之差却可按 $\sqrt N$ 波动。它们对不同方向的变化给出了同时的尺度。这里仍以实际的 $a_N,v_N$ 作中心；若只知它们收敛，不能把它们替换为极限而保留同样的中心正态结论。

**算例：一组三分量中的前两个。** 取 $N$ 为四的倍数、块维数比例 $(1/4,1/4,1/2)$，$A=\{1,2\}$，$c=3/5$。则 $b=1/2$、$\kappa=5/24$，组总能量超过 $(3/5)N$ 的部分趋向速率为 $5/24$ 的指数分布。同时，组内两个分量的条件比例 $\sqrt N(Z_1^A-1/2)$ 的极限方差是 $(2/b)(1/2)(1-1/2)=1$。因此 $\sqrt N(P_1-P_2)=2W_N\sqrt N(Z_1^A-1/2)$ 的极限方差为 $4c^2=36/25$，与超出的总能量渐近独立。仅比较未条件化时的协方差矩阵，不能读出这两个同时的极限。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　左尾离边界有多远。** 若 $0<c<b$，模仿定理 25.1，求 $\mathcal L(N(c-W_N)\mid W_N\le c)$ 的极限及 $\Pr(W_N\le c)$ 以 $f_N(c)$ 表示的首项。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　阈值允许缓慢移动吗。** 将右尾阈值改为确定性的 $c_N\to c\in(b,1)$，证明 $N(W_N-c_N)$ 的条件极限和 (25.1) 相同，并说明尾概率首项应在哪一点评价 $f_N$。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　被选中的组只含一个块。** 令 $A$ 只含第一块，补集含至少两个块，$b\in(0,1)$。在 $P_1\ge c>b$ 条件下，写出第一个块与补集内部比例的联合极限，说明第一个块为什么没有非零的 $\sqrt N$ 波动。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　定量比较附加余量的事件。** 对固定 $v\ge0$，求 $\Pr(W_N\ge c+v/N)/\Pr(W_N\ge c)$ 的极限。若换成固定的正余量 $\delta<1-c$，求该概率比的对数指数 $N^{-1}\log$ 极限。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　一种不在宏观假设内的可解情形。** 若前组恰有两个坐标（其他共有 $N-2$ 个），令 $N\ge3$。直接从 Beta 密度写出 $\Pr(W_N\ge c)$，并求固定 $0<c<1$ 时 $N(W_N-c)$ 的条件极限。为什么不必为了这道题把定理 25.1 的假设改成允许所有维数比例为零？

</div>

[查看习题解答](SOLUTIONS.md#第二十五章)
