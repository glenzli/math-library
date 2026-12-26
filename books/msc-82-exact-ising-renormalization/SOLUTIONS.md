# 习题解答

## 第一章　怎样把两条 Ising 键合成一条

<div data-mb-solution="solution-decimation-zero-coupling-normalization" data-mb-for="decimation-zero-coupling-normalization">

**1.1　解。** $K=0$ 时中间自旋两种取值的权重各为 $1$，所以每一对固定端点的权重为 $2$。对四个有序端点对求和，总配分函数 $4\cdot2=8$。任一有序端点对的概率为 $2/8=1/4$。

</div>

<div data-mb-solution="solution-decimation-half-tanh-example" data-mb-for="decimation-half-tanh-example">

**1.2　解。** 式 (1.1) 给 $\tanh R=1/4$，所以 $e^{2R}=(1+1/4)/(1-1/4)=5/3$，即 $R=\tfrac12\log(5/3)$。因为 $\cosh(2K)=(1+\tanh^2 K)/(1-\tanh^2 K)=5/3$，有 $A=2\sqrt{5/3}$。于是同号端点的权重 $Ae^R=10/3$，异号的权重 $Ae^{-R}=2$，和对中间自旋直接求和得到的值一致。

</div>

<div data-mb-solution="solution-decimation-opposite-signs" data-mb-for="decimation-opposite-signs">

**1.3　解。** 对两键串联后，端点积的系数为 $\tanh K_1\tanh K_2=-1/6$，这就是有效耦合的双曲正切。两种端点权重之比为 $(1-1/6)/(1+1/6)=5/7$，所以异号权重较大。

</div>

<div data-mb-solution="solution-eight-bonds-normalization" data-mb-for="eight-bonds-normalization">

**1.4　解。** 依次消去四个、两个、一个内部自旋，得到

$$
Z_8(K)=A(K_0)^4 A(K_1)^2 A(K_2)Z_1(K_3)
      =4A(K_0)^4 A(K_1)^2 A(K_2)\cosh K_3.
$$

最后一条边上，同号和异号的有序端点对各有两种。由此端点乘积的期望为 $\tanh K_3=(\tanh K)^8$。

</div>

<div data-mb-solution="solution-four-cycle-parallel-bonds" data-mb-for="four-cycle-parallel-bonds">

**1.5　解。** 固定两个对角点之后，剩下的两个自旋各同两个端点相连，且它们相互之间没有边。对它们分别求和，所得权重为 $(A(K)e^{R(K)su})^2=A(K)^2e^{2R(K)su}$，所以有效耦合是 $2R(K)$。只有一条路径时，权重为 $A(K)e^{R(K)su}$，耦合为 $R(K)$。除 $K=0$ 外，两条路径给出的端点耦合更大。

</div>

## 第二章　菱形层级格为何出现临界不动点

<div data-mb-solution="solution-diamond-partition-prefactor" data-mb-for="diamond-partition-prefactor">

**2.1　解。** 由命题 2.1，$C_1=A(K)^2$，$K_1=\log\cosh(2K)$。对端点的四种取值求和，配分函数是

$$
Z(D_1,K)=4A(K)^2\cosh(\log\cosh(2K)).
$$

在 $K=0$ 时，$A(0)=2$ 且 $K_1=0$，结果为 $16$。直接数图的两个端点与两个内部中点，共四个自旋。由于无作用，每一个构型权重为 $1$，总权重是 $2^4=16$。

</div>

<div data-mb-solution="solution-diamond-half-tanh-flow" data-mb-for="diamond-half-tanh-flow">

**2.2　解。** $t_1=2(1/2)^2/(1+(1/2)^4)=8/17<1/2$。因为 $\tanh$ 严格递增，这说明 $\Phi(K)<K$，所以 $0<K<K_c$。迭代趋于零耦合，端点同号概率 $\frac12(1+\tanh K_n)$ 的极限是 $1/2$。

</div>

<div data-mb-solution="solution-exact-bracket-diamond-fixed-point" data-mb-for="exact-bracket-diamond-fixed-point">

**2.3　解。** 当 $K=\tfrac12\log2$，有 $\cosh(2K)=(2+1/2)/2=5/4$。因为 $(5/4)^2<2$，故 $g(K)=\log((5/4)/\sqrt2)<0$。当 $K=\log2$，有 $\cosh(2K)=(4+1/4)/2=17/8$，故 $g(K)=\log(17/16)>0$。唯一正根满足 $\tfrac12\log2<K_c<\log2$。

</div>

<div data-mb-solution="solution-diamond-distance-and-edges" data-mb-for="diamond-distance-and-edges">

**2.4　解。** 在 $D_0$ 上距离和边数都是 $1$。构造 $D_{n+1}$ 时只有顶点重合，四份子图的边集合不重叠，所以边数变为四倍。最短路可以取为简单路。一条从端点出发的简单路，在到达另一个端点前只能沿同一条支路通过中点，在两个相连的子图中各走一条端点路径。取各自最短者即可达到两倍的旧距离。归纳给出距离 $2^n$ 与边数 $4^n$，在 $D_3$ 上分别是 $8,64$。

</div>

<div data-mb-solution="solution-diamond-fixed-point-tanh-polynomial" data-mb-for="diamond-fixed-point-tanh-polynomial">

**2.5　解。** 因 $0<t_c<1$，由 $t_c=2t_c^2/(1+t_c^4)$ 除以 $t_c$ 得 $t_c^4-2t_c+1=0$。因式分解为 $(t_c-1)(t_c^3+t_c^2+t_c-1)=0$，第一个因子非零。多项式 $h(t)=t^3+t^2+t-1$ 在 $[0,1]$ 上严格递增，因为 $h'(t)=3t^2+2t+1>0$。它在两个端点分别取 $-1,2$，所以在 $(0,1)$ 中恰有一个根。

</div>

## 第三章　离开临界区需要多少次粗粒化

<div data-mb-solution="solution-diamond-unstable-derivative" data-mb-for="diamond-unstable-derivative">

**3.1　解。** 倍角公式给出 $\lambda=2\tanh(2K_c)=4t_c/(1+t_c^2)$。由定理 2.2 的严格凸性论证，$g'(K_c)>0$，所以 $\lambda>1$。因为 $K_c$ 有限且为正，$\tanh(2K_c)<1$，所以 $\lambda<2$。因此 $0<\log\lambda<\log2$，得到 $\nu=\log2/\log\lambda>1$。

</div>

<div data-mb-solution="solution-linear-exit-time-example" data-mb-for="linear-exit-time-example">

**3.2　解。** 精确偏差为 $s_j=(3/2)^j/16$。退出要求 $(3/2)^j\ge4$。三步时因子为 $27/8<4$，四步时为 $81/16>4$，所以 $N=4$，长度 $2^N=16$。

</div>

<div data-mb-solution="solution-changing-exit-radius" data-mb-for="changing-exit-radius">

**3.3　解。** 记第一次达到 $\rho_1$ 的时刻为 $N_1$。若同时已经达到 $\rho_2$，新增步数为零。否则，只要尚未达到 $\rho_2$，增长率仍至少是 $a$。从 $|s_{N_1}|\ge\rho_1$ 起，最多再经过 $\lceil\log(\rho_2/\rho_1)/\log a\rceil$ 步就有 $|s_j|\ge\rho_2$。因此该上界与初始偏差无关。

</div>

<div data-mb-solution="solution-quadratic-correction-on-product" data-mb-for="quadratic-correction-on-product">

**3.4　解。** 对每一步取对数再相加，可得

$$
\log(s_N/s_0)-N\log\lambda
=\sum_{j=0}^{N-1}\log(1+\gamma s_j/\lambda).
$$

各项非负。用 $\log(1+x)\le x$，总和至多为 $(\gamma/\lambda)\sum_{j<N}s_j$。由 $s_{j+1}\ge\lambda s_j$，这个总和至多是 $\gamma s_N/[\lambda(\lambda-1)]$。退出前 $s_{N-1}<\rho$，故 $s_N<(\lambda+\gamma\rho)\rho$。代入便得一个只依赖 $\lambda,\gamma,\rho$ 的上界。

</div>

<div data-mb-solution="solution-chain-zero-temperature-exit" data-mb-for="chain-zero-temperature-exit">

**3.5　解。** $t_n=(1-\delta)^{2^n}$，所以 $t_n\le1-\rho$ 当且仅当

$$
2^n\ge B_\delta=\frac{-\log(1-\rho)}{-\log(1-\delta)}.
$$

由 $0<\delta<\rho$ 有 $B_\delta>1$，最小步数满足 $B_\delta\le2^N<2B_\delta$。令 $\delta\downarrow0$，$-\log(1-\delta)\sim\delta$，故 $2^N\asymp\delta^{-1}$。这里固定点是 $t=1$，对应 $K\to+\infty$ 的边界；菱形模型的 $t_c$ 严格小于 $1$，对应有限正耦合。

</div>
