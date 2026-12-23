# 第十五章　Lobatto 网格的权重与最高阶模态

用三节点 Lobatto 规则计算 $x^2$ 的平方积分，得到 $2/3$，而真实答案是 $2/5$。不过在同一批点上把 $x^2$ 与它的导数相乘，积分却能算准。这一区别在高阶时仍有极清楚的形状：整个内积只有最高阶 Legendre 模态的自乘项出了偏差。找出这个模态，就能校正质量矩阵，同时保住节点求导的分部积分公式。

## 15.1 每个节点的权重如何从 Legendre 多项式读出

设 $N\ge1$。$P_N$ 表示第五、六章的 Legendre 多项式，取 $P_N(1)=1$，并记 $h_k=\int_{-1}^1 P_k(x)^2\,\mathrm dx=2/(2k+1)$。本章用 **$N+1$ 个节点**，使编号 $N$ 与节点插值的最高次数一致。设 $g(x)=(x^2-1)P_N'(x)$，将其全部根依次记作 $-1=x_0<x_1<\cdots <x_N=1$。由第六章的 Legendre 方程，
$$
g'(x)=N(N+1)P_N(x).
\tag{15.1}
$$
这些根恰是上一章均匀权下的 Lobatto 节点：$P_N'$ 是关于 $1-x^2$ 的 $N-1$ 次正交多项式（差一个非零常数）。确实，对 $\deg q\le N-2$，移走 $P_N'$ 上的一次导数，端点项为零，剩下 $P_N$ 乘以次数至多 $N-1$ 的 $((1-x^2)q)'$，积分为零。按定理 14.1，$g$ 的根互异，权重严格为正，求积精确到 $2N-1$ 次。特别地，由 (15.1) 可知 $P_N(x_i)\ne 0$。

**定理 15.1（Legendre–Lobatto 显式权重）。** 第 $i$ 个节点的权重为
$$
w_i=\frac{2}{N(N+1)P_N(x_i)^2},\qquad 0\le i\le N.
\tag{15.2}
$$

**证明。** 令 $C_g$ 为 $g$ 的非零首项系数。Lagrange 基写成 $\ell_i(x)=g(x)/((x-x_i)g'(x_i))$，因而它的 $x^N$ 系数是 $C_g/g'(x_i)$。比较 $\deg q\le N-1$ 时 $q=\sum_i q(x_i)\ell_i$ 的 $x^N$ 系数，得到 $\sum_i q(x_i)/g'(x_i)=0$。另一方面，$qP_N$ 的次数不超过 $2N-1$，且积分为零，故 $\sum_i w_iP_N(x_i)q(x_i)=0$。在 $\mathbb R^{N+1}$ 内，这些低次多项式的全体采样向量张成 $N$ 维空间：采样是单射，因为次数至多 $N-1$ 的非零多项式不能有那么多根。两列系数都与此空间正交，故成比例。再由 (15.1)，$w_iP_N(x_i)^2$ 不依赖 $i$。

最后，右端的 Lagrange 基为 $\ell_N(x)=(x+1)P_N'(x)/[N(N+1)]$。用分部积分和 $\int P_N=0$ 得 $\int\ell_N=2/[N(N+1)]$，且 $P_N(1)=1$，便定出比例常数。证毕。

低阶可以直接检查。$N=2$ 时 $P_2=(3x^2-1)/2$，节点为 $-1,0,1$，代入 (15.2) 得 $1/3,4/3,1/3$。$N=1$ 时没有内点，式子给两个权重都为 $1$，也就是梯形公式。

## 15.2 精确内积与节点内积只差一个方向

记 $\mathcal P_N$ 为次数至多 $N$ 的实多项式空间。把连续内积记为 $\langle u,v\rangle=\int uv$，节点内积记为 $\langle u,v\rangle_W=\sum_i w_i u(x_i)v(x_i)$。写 $u=\sum_{k=0}^N a_kP_k$、$v=\sum_{k=0}^N b_kP_k$，并令 $\gamma_N=\langle P_N,P_N\rangle_W$。任意 $P_jP_k$ 除了 $j=k=N$ 都至多 $2N-1$ 次，所以全都能精确积分。对例外的一项，由 (15.2) 可知每个节点给 $2/[N(N+1)]$，从而
$$
\gamma_N=\frac2N,\qquad
\langle u,v\rangle
=\langle u,v\rangle_W+(h_N-\gamma_N)a_Nb_N .
\tag{15.3}
$$

**命题 15.2（秩一质量修正）。** 令 $W=\operatorname{diag}(w_i)$，$p=(P_N(x_i))_{i=0}^N$，$z=Wp$。精确节点质量矩阵 $M_{ij}=\int\ell_i(x)\ell_j(x)\,\mathrm dx$ 满足
$$
M=W+\frac{h_N-\gamma_N}{\gamma_N^2}zz^\mathsf T,\qquad
\frac{N}{2N+1}\,\mathbf u^\mathsf T W\mathbf u
\le \mathbf u^\mathsf T M\mathbf u
\le \mathbf u^\mathsf T W\mathbf u
\tag{15.4}
$$
对每个节点向量 $\mathbf u=(u(x_i))_i$ 成立，上下常数均可达到。

**证明。** 在节点内积中 $P_N$ 仍与所有低次模态正交，故 $a_N=\langle u,P_N\rangle_W/\gamma_N=z^\mathsf T\mathbf u/\gamma_N$。将它及 $b_N$ 代入 (15.3)，即得 (15.4) 的矩阵式。两种平方范数在低次模态上完全相同，最高阶模态方向的比值为 $h_N/\gamma_N=N/(2N+1)$；两种范数都是各模态平方的正加权和，于是得到不等式。取 $u=P_N$ 达到下界，取 $u=1$ 达到上界。证毕。

用节点权组成的对角矩阵 $W$ 代替 $M$，只改变一个已知模态的大小，而不是直接删掉原矩阵的小元素。比如 $N=2$ 时，$x^2=(1+2P_2)/3$，按 (15.3) 修正 $2/3$：减去 $(1-2/5)(2/3)^2=4/15$，恰好回到 $2/5$。

## 15.3 在节点上保留分部积分

对节点向量定义微分矩阵 $D$，使 $D\mathbf u=(u'(x_i))_i$，其中 $u$ 是唯一的次数至多 $N$ 的插值多项式。因此 $D_{ij}=\ell_j'(x_i)$。对 $i\ne j$，可直接用前面的 Lagrange 表达式求得 $D_{ij}=P_N(x_i)/[P_N(x_j)(x_i-x_j)]$。对角项从 $g$ 在 $x_i$ 的二阶 Taylor 展开读出：
$$
D_{ii}=\frac{g''(x_i)}{2g'(x_i)}=\frac{P_N'(x_i)}{2P_N(x_i)} .
\tag{15.5}
$$
所以内点的对角项为零。把 $g=(x^2-1)P_N'$ 求导，再由 (15.1) 在 $x=\pm1$ 处得 $2xP_N'(x)=N(N+1)P_N(x)$，所以两个端点的对角项分别是 $-N(N+1)/4$ 和 $N(N+1)/4$。

**定理 15.3（节点分部求和）。** 令 $e_0,e_N$ 为对应首尾节点的坐标向量，$\mathcal B=e_Ne_N^\mathsf T-e_0e_0^\mathsf T$。则
$$
WD+D^\mathsf TW=\mathcal B,\qquad MD=WD.
\tag{15.6}
$$
因此精确质量和对角质量产生同一张一阶弱微分矩阵，但它们给出的零阶质量矩阵不同。

**证明。** 对任意 $u,v\in\mathcal P_N$，$uv'$ 和 $u'v$ 都至多 $2N-1$ 次，因此节点求积准确。相加得
$$
\mathbf u^\mathsf T WD\mathbf v+(D\mathbf u)^\mathsf T W\mathbf v
=\int_{-1}^1(uv)'=u(1)v(1)-u(-1)v(-1).
$$
任意节点向量均来自这样的多项式，故得到第一条矩阵恒等式。又 $\mathbf u^\mathsf T MD\mathbf v=\int uv'$，因为 $v'$ 仍是插值空间内的多项式；同一个积分也等于 $\mathbf u^\mathsf T WD\mathbf v$，所以 $MD=WD$。证毕。

作为小检查，$N=2$ 时 $D$ 的中行是 $(-1/2,0,1/2)$。取 $\mathbf u$ 来自 $u=x^2$、$\mathbf v$ 来自 $v=x$，两个乘积的积分分别是 $2/3$ 与 $4/3$，合计 $2$，正好是两端的边界差。若在乘积中再加一个变化的系数，次数可能超出精确范围；不能把 (15.6) 理解成任何系数下、任意乘积的精确分部积分。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1（四个节点）。** 取 $N=3$，求节点和权。直接计算平方项、四次项、六次项的求积，并给出六次项的精确积分与求积误差（精确值减求积值）。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2（完整的三节点矩阵）。** 在 $N=2$ 时，求 $D$、精确质量矩阵 $M$ 与刚度矩阵 $K$（$K_{ij}=\int\ell_i'\ell_j'$），并核验 $K=D^\mathsf TWD$。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3（什么时候完全不受替换影响）。** 用 Legendre 展开给出 $\langle u,v\rangle=\langle u,v\rangle_W$ 的充要条件。再对非零 $u$ 给出 (15.4) 两处取等的全部情形。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4（多乘一项就可能不精准）。** 取 $N=2$、$a(x)=1+x/2$、$u=v=x^2$。分别用精确积分和节点求积计算 $\int a u v'$ 与 $\int a u'v'$，解释为何一个结果精确、另一个不精确。对一般 $N\ge1$，说明当 $a$ 至多一次时后一个积分仍可准确求出。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5（用秩一修正精确求逆）。** 直接从 $M$ 的表达式证明
$$
M^{-1}=W^{-1}+\frac{N+1}{2}\,pp^\mathsf T.
$$
再取 $N=1$ 写出 $M$ 与 $M^{-1}$ 的元素，并验证两者乘积为单位阵。

</div>
