# 第十四章　Fredholm 择一与紧算子的非零谱

考虑积分方程
$$
u(t)-\int_0^1 k(t,s)u(s)\,ds=f(t).
$$
如果把它看成有限维方程，求解失败通常有两个表现：齐次方程已经有非零解，或者给定的 $f$ 不满足若干相容条件。在无限维空间里，这两件事本来无需同时发生：一个算子可以单射但不满射。若积分算子是紧算子，减去它之后，能不能恢复有限维的这部分结构？

[第十三章](13_compact_selfadjoint_spectrum_and_galerkin.md)利用自伴性，按正交特征方向解同类问题。本章不要求自伴，也不要求在 Hilbert 空间上。重点从分解特征方向转到另一件事：右端在哪个子空间时可解，这个子空间缺少多少个独立方向。

## 14.1 用紧性排除无限多彼此分开的方向

本章取非零实或复 Banach 空间 $X$，恒等算子记为 $I$，$K:X\to X$ 是有界紧算子，令 $T=I-K$。记 $N=\ker T$、$Y=T(X)$；对线性子空间 $M\subseteq X$，记 $\operatorname{dist}(x,M)=\inf_{m\in M}\|x-m\|$。按[第十二章](12_compact_operators_and_finite_rank_approximation.md)命题 12.2，紧性等价于：任意有界输入列的像都有范数收敛子列。

**引理 14.1（Riesz 引理）。** 若 $M$ 是赋范空间 $E$ 的真闭线性子空间，则给定 $0<\alpha<1$，存在 $\|x\|=1$ 使 $\operatorname{dist}(x,M)>\alpha$。因此，无限维赋范空间的单位球中有一个彼此距离大于 $1/2$ 的序列。

**证明。** 取 $z\notin M$，记 $\delta=\operatorname{dist}(z,M)>0$。由下确界定义，找到 $m_0\in M$ 使 $\|z-m_0\|<\delta/\alpha$。置 $x=(z-m_0)/\|z-m_0\|$。在 $M$ 中平移并缩放不改变它作为线性子空间的集合，故
$$
\operatorname{dist}(x,M)=\frac{\delta}{\|z-m_0\|}>\alpha.
$$
若 $E$ 无限维，则每次已选出的有限多个单位向量所张成的空间都是闭的，见第十二章命题 12.4 后的说明，并且是真子空间。以 $\alpha=1/2$ 反复选取，新的向量与之前每个向量的距离都大于 $1/2$。这样的序列没有收敛子列。证毕。

**命题 14.2（核有限、值域闭、余维有限）。** $N$ 有限维。存在常数 $C>0$ 使
$$
\operatorname{dist}(x,N)\le C\|Tx\|\qquad(x\in X).
\tag{14.1}
$$
此外，$Y$ 闭且其余维 $\operatorname{codim}Y=\dim(X/Y)$ 有限。

**证明。** 在 $N$ 上有 $Kx=x$。若 $N$ 无限维，引理 14.1 在 $N$ 的单位球中给出的分离序列经 $K$ 后原样保留，与紧性矛盾。

再证 (14.1)。若不存在这样的 $C$，则可取 $x_n$，先缩放到 $\operatorname{dist}(x_n,N)=1$，同时使 $\|Tx_n\|<1/n$。选 $n_n\in N$ 使 $u_n=x_n-n_n$ 满足 $\|u_n\|<2$。此时 $\operatorname{dist}(u_n,N)=1$、$Tu_n=Tx_n\to0$。由紧性取子列，使 $Ku_n$ 沿该子列收敛。恒等式 $u_n=Tu_n+Ku_n$ 使同一子列的 $u_n$ 收敛到某个 $u$，且由 $T$ 连续有 $Tu=0$。但这与 $\operatorname{dist}(u_n,N)=1$ 矛盾，因为 $u\in N$ 且 $u_n\to u$。

为证值域闭，设 $Tx_n\to y$。由 (14.1) 可取 $n_n\in N$ 使 $\|x_n-n_n\|\le C\|Tx_n\|+1$，令 $u_n=x_n-n_n$。这是有界列，且 $Tu_n=Tx_n\to y$。再用紧性取 $Ku_n$ 收敛的子列，则 $u_n=Tu_n+Ku_n$ 沿它也收敛到某个 $u$。于是 $Tu=y$，所以 $y\in Y$。

最后，因 $Y$ 闭，商空间 $X/Y$ 带有范数 $\|Qx\|=\operatorname{dist}(x,Y)$，其中 $Qx=x+Y$。平移代表元不影响该距离，距离为零恰说明 $x\in Y$，三角不等式由对两个代表分别取近似最短距离得出。商映射 $Q$ 有界，且由 $x-Kx=Tx\in Y$ 有 $Qx=QKx$。对 $X/Y$ 单位球的任何列 $(v_n)$，按商范数选代表 $x_n$ 使 $Qx_n=v_n$、$\|x_n\|<2$。取 $Kx_n$ 的范数收敛子列，再经 $Q$，便得到 $v_n=QKx_n$ 的收敛子列。若 $X/Y$ 无限维，这和引理 14.1 矛盾。因此余维有限。证毕。

估计 (14.1) 不能常常换成 $\|x\|\le C\|Tx\|$：给 $x$ 加上一个任意大的齐次解，$Tx$ 不变。它真正控制的是 $x$ 与整个齐次解空间的距离。

## 14.2 单射与满射为什么重新等价

下面会使用 $T^n$。从 $T=I-K$ 展开可得 $T^n=I-L_n$，其中 $L_n$ 是紧算子：除恒等项外，每项都含有至少一个 $K$；紧算子与有界算子复合、有限个紧算子相加仍紧（[第十二章练习 12.2](12_compact_operators_and_finite_rank_approximation.md#mb-exercise-ch12-ex02)）。因此命题 14.2 保证每个 $T^n(X)$ 都闭。这里允许 $n=0$，约定 $T^0=I$。

**引理 14.3（单射当且仅当满射）。** 对紧算子 $K$，$T=I-K$ 单射当且仅当 $T$ 满射。一旦这两点成立，$T^{-1}:X\to X$ 有界。

**证明。** 先设 $T$ 单射但不满射。令 $Y_n=T^n(X)$。这些都是闭子空间，并且 $Y_{n+1}\subsetneq Y_n$：若 $Y_{n+1}=Y_n$，则对任意 $x\in X$，有 $T^n x=T^{n+1}z$ 对某个 $z$ 成立；$T^n$ 单射迫使 $x=Tz$，与不满射矛盾。按引理 14.1 取 $x_n\in Y_n$，使 $\|x_n\|=1$、$\operatorname{dist}(x_n,Y_{n+1})>1/2$。当 $m>n$ 时，$Tx_n$ 和 $Kx_m=x_m-Tx_m$ 都在 $Y_{n+1}$，故
$$
\|Kx_n-Kx_m\|=\|x_n-(Tx_n+Kx_m)\|>1/2.
$$
这排除了范数收敛子列，与紧性矛盾。

再设 $T$ 满射但不单射。令 $N_n=\ker T^n$。取非零 $z\in N_1$，因为 $T^n$ 满射，有 $x$ 使得 $T^n x=z$，于是 $x\in N_{n+1}\setminus N_n$。故这些闭空间严格递增。取 $x_n\in N_{n+1}$，使 $\|x_n\|=1$、$\operatorname{dist}(x_n,N_n)>1/2$。若 $m>n$，则 $Tx_m\in N_m$，且 $Kx_n=x_n-Tx_n\in N_{n+1}\subseteq N_m$。从而
$$
\|Kx_m-Kx_n\|=\|x_m-(Tx_m+Kx_n)\|>1/2,
$$
再次矛盾。若单射与满射都成立，$N=\{0\}$，(14.1) 就是 $\|x\|\le C\|Tx\|$，给出逆算子有界。证毕。

## 14.3 缺几条相容条件

对偶算子 $T^*:X^*\to X^*$ 定义为 $T^*\ell=\ell\circ T$（沿用第十一章的记号）。因此 $\ell\in\ker T^*$ 恰好说明 $\ell$ 在整个 $Y=T(X)$ 上为零。用这些泛函检验右端，既不需要先给 $X$ 选内积，也不会把未知量的齐次方向错当成右端的限制。

**定理 14.4（Fredholm 择一）。** 设 $K$ 是实或复 Banach 空间 $X$ 上的紧算子，$T=I-K$。则
$$
\dim\ker T=\operatorname{codim}T(X)=\dim\ker T^*<\infty.
$$
对每个 $y\in X$，$Tx=y$ 可解的充要条件是
$$
\ell(y)=0\qquad\text{对所有 }\ell\in\ker T^* .
\tag{14.2}
$$
特别地，若齐次方程只有零解，则每个右端有唯一解，且解算子有界。若齐次方程有非零解，则并非每个右端都可解；对可解的右端，全部解为一个特解加上 $\ker T$。

**证明。** 先证 $\dim N=\operatorname{codim}Y$。有限维的 $N$ 有有界投影 $P:X\to N$。具体地，选一组基，把其坐标泛函有界延拓到 $X$，再用这些坐标乘基向量相加即得 $P$。坐标连续性来自有限维两侧范数估计（第十二章命题 12.4）；实情形的延拓用[第四章](04_hahn_banach_real_extension.md)推论 4.7。复情形，先把坐标泛函 $f$ 的实部作为实线性泛函延拓为 $b$，再取 $\widetilde f(x)=b(x)-i b(ix)$。这个组合有界，满足 $\widetilde f(ix)=i\widetilde f(x)$，且在 $N$ 上等于 $f$，因此是所需的复线性延拓。若 $N=0$，取 $P=0$。

令 $U=\ker P$，则 $X=U\oplus N$，且 $T:U\to Y$ 双射：减去核分量不改变像，而 $U$ 与核相交为零。另一方面，从有限维商空间 $X/Y$ 的一组基取代表，使它们张成 $W\subseteq X$；于是 $X=Y\oplus W$，且 $\dim W=\dim(X/Y)$。令 $A:N\to W$ 的秩为 $\min\{\dim N,\dim W\}$，例如取两边的基并让前面的基向量一一对应，剩下的送为零。算子
$$
\widetilde T=T+AP=I-(K-AP)
$$
仍是恒等减紧算子，因为 $AP$ 有界且有限秩。对 $u\in U$、$n\in N$，有 $\widetilde T(u+n)=Tu+An$，右边两项分别在 $Y,W$。若 $\dim N<\dim W$，则 $A$ 单射而不满射，从而 $\widetilde T$ 单射而不满射；若 $\dim N>\dim W$，则 $\widetilde T$ 满射而不单射。两者都违反引理 14.3，故维数相等。

再证条件 (14.2)。若 $y\in Y$，每个 $\ell\in\ker T^*$ 自然在 $y$ 处为零。若 $y\notin Y$，则 $Qy\ne0$，可以在有限维 $X/Y$ 上选一个线性泛函 $\eta$ 使 $\eta(Qy)\ne0$。有限维性保证 $\eta$ 有界，故 $\ell=\eta\circ Q\in X^*$，且它属于 $\ker T^*$，但 $\ell(y)\ne0$。这证明了充要性。每个属于 $\ker T^*$ 的泛函也可唯一地经 $Q$ 因子化为 $X/Y$ 上的泛函，因为它在 $Y$ 上为零，且商空间有限维。因此 $\dim\ker T^*=\dim(X/Y)$。最后，任意两解的差属于 $N$；反过来在一个解上加 $N$ 的向量仍为解。零核情形的有界性由引理 14.3 给出。

在 Hilbert 空间中，[第六章](06_riesz_representation_for_hilbert_spaces.md)的 Riesz 表示把 $\ell(x)$ 写为 $\langle x,z\rangle$。定义 Hilbert 伴随 $T^\dagger$ 使 $\langle Tx,z\rangle=\langle x,T^\dagger z\rangle$，则 $\ell\circ T$ 的表示向量为 $T^\dagger z$，所以 (14.2) 等价于 $y\perp\ker T^\dagger$。一般不能改成 $y\perp\ker T$。对于复标量 $\lambda\ne0$ 的方程 $(\lambda I-K)x=y$，同一论证把伴随核写成 $\ker(\overline\lambda I-K^\dagger)$；共轭来自内积对第二变量共轭线性。

**例题 14.5（齐次方向不等于相容方向）。** 在 $\ell^2$ 上令 $Kx=(x_1+x_2)e_1$。$K$ 有限秩，故紧。令 $T=I-K$，则
$$
Tx=(-x_2,x_2,x_3,x_4,\ldots).
$$
因此 $\ker T=\operatorname{span}\{e_1\}$，而相容条件是 $y_1+y_2=0$，不是 $y_1=0$。一旦这个等式成立，全部解为 $(c,y_2,y_3,\ldots)$，$c$ 任意。这时 $\ker T^\dagger=\operatorname{span}\{e_1+e_2\}$，正交条件与直接算出的等式一致。

## 14.4 非零谱点为何不能到处聚集

将第十三章的谱定义用到复 Banach 空间：$\lambda\in\sigma(K)$ 意味着 $\lambda I-K$ 没有处处定义的有界线性逆。这个符号顺序比第十三章的 $K-\lambda I$ 多一个负号，不改变可逆性。对 $\lambda\ne0$，可写
$$
\lambda I-K=\lambda(I-\lambda^{-1}K),
$$
其中 $\lambda^{-1}K$ 仍紧。于是，若 $\lambda$ 不是特征值，括号中的算子是单射，引理 14.3 就给出有界逆。反过来，若 $\lambda$ 是特征值，当然不可能可逆。

**推论 14.6（紧算子的非零谱）。** 在复 Banach 空间上，紧算子的每个非零谱点都是特征值，其特征空间有限维。对任意 $\varepsilon>0$，满足 $|\lambda|\ge\varepsilon$ 的不同特征值只有有限个；故所有非零谱点孤立，互异的非零谱点列若有聚点，只能在 $0$。若 $X$ 无限维，则 $0\in\sigma(K)$，但 $0$ 不一定是特征值。

**证明。** 非零谱点必为特征值已在上面证明。对 $I-\lambda^{-1}K$ 用命题 14.2，给出特征空间有限维。若有无限多个不同的 $\lambda_j$ 满足 $|\lambda_j|\ge\varepsilon$，各取相应非零特征向量 $v_j$。不同特征值的向量线性独立：若存在最短的非平凡线性关系，对其作用 $K-\lambda_j I$ 消掉其中一项，会留下更短的非平凡关系。令 $M_j=\operatorname{span}\{v_1,\ldots,v_j\}$，并记 $M_0=0$。选 $w_j\in M_j$，使 $\|w_j\|=1$、$\operatorname{dist}(w_j,M_{j-1})>1/2$。由特征向量的展开，$(K-\lambda_j I)w_j\in M_{j-1}$；对 $i<j$，也有 $Kw_i\in M_{j-1}$。所以
$$
\|Kw_j-Kw_i\|\ge |\lambda_j|\operatorname{dist}(w_j,M_{j-1})
>\varepsilon/2.
$$
这与紧性矛盾，证明远离零只有有限个不同特征值。因而每个非零谱点附近都可以选一个小圆盘排除其余谱点。

若 $X$ 无限维且 $K$ 有有界逆，则 $I=K^{-1}K$ 也紧，违反引理 14.1。因此 $0$ 一定在谱中。但取 $\ell^2$ 上的 $Ke_j=e_j/j$，它是紧的且单射，所以 $0$ 不是它的特征值。这个结尾只说哪里可能有谱点，不说明特征向量能否组成基；非自伴紧算子不一定有足够的特征向量来进行第十三章的正交分解。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1（Volterra 方程对每个参数都可解）。** 在复 $C([0,1])$ 上取第十二章练习 12.5 的紧算子 $(Vu)(t)=\int_0^t u(s)\,ds$。给定 $\alpha\in\mathbb C$ 与 $f\in C([0,1])$，解 $(I-\alpha V)u=f$，并由此求 $\sigma(V)$。注意不要求 $f$ 可微。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2（普通核与高次核不是一回事）。** 在复 $\ell^2$ 上取 $Kx=(x_1+x_2)e_1+x_2e_2$，令 $T=I-K$。求 $\ker T$、$\ker T^2$ 和 $T(X)$，写出 $Tx=y$ 的相容条件，说明为什么没有一组特征向量张成 $\operatorname{span}\{e_1,e_2\}$。再求 $\sigma(K)$。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3（去掉紧性，单射与满射可以分开）。** 在 $\ell^2$ 上给出一个单射不满射及一个满射不单射的有界算子 $T$，并分别验证 $I-T$ 不紧。可用左右移位。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4（核链和值域链停止增长）。** 设 $T=I-K$，$K$ 紧。证明 $\ker T^n$ 和 $T^n(X)$ 都从某一项起不再改变；再证明对充分大的 $n$，有直和分解 $X=\ker T^n\oplus T^n(X)$。提示：若核链或值域链不能稳定，在哪一步可以复用 Riesz 引理的分离论证？

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5（一个非对称积分方程）。** 在实 $C([0,1])$ 上令
$$
a(u)=\int_0^1(4-6t)u(t)\,dt,\qquad b(u)=\int_0^1(12t-6)u(t)\,dt,
$$
并取 $(Ku)(t)=a(u)+(-a(u)+2b(u))t$。给定连续函数 $f$，写出 $(I-K)u=f$ 的可解条件及全部解，并找出 $\ker((I-K)^*)$。

</div>
