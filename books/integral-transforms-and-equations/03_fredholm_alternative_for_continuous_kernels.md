# 第三章　Fredholm 方程在什么条件下有解

若把上一章中的积分区间从 $[0,t]$ 改成整个 $[0,T]$，每次迭代都可以重新取遍完整区间，阶乘界就不见了。最简单的例子是核恒等于 $1$、$T=1$：积分算子把函数变成它的平均值，再算一遍还是同一个常数。当方程要求从一个函数中减去它自己的平均值时，右端的平均值必须为零；即使有解，也可以随意加一个常数。本章要找出一般连续核中的这种相容条件，并分清它与解的不唯一究竟是什么关系。

## 3.1 固定积分区间，先看算子和它的伴随

**定义 3.1（第二类 Fredholm 方程）。** 设 $T>0$、$K:[0,T]^2\to\mathbb R$ 连续。在实 Hilbert 空间 $H=L^2[0,T]$ 中，设
$$
(\mathcal K u)(x)=\int_0^T K(x,t)u(t)\,dt,\qquad
A=I-\lambda\mathcal K\quad(\lambda\in\mathbb R).
$$
给定 $f\in H$，第二类 Fredholm 方程是 $Au=f$。内积为 $\langle u,v\rangle=\int_0^T u(x)v(x)\,dx$，等式在 $L^2$ 等价类意义下理解。我们称有界线性算子为紧的，如果每个有界输入序列的像都有收敛子列。

**命题 3.2（连续核给出紧算子）。** 定义 3.1 的 $\mathcal K$ 有界、紧，并且其伴随 $\mathcal K^*$ 的核为 $K^*(x,t)=K(t,x)$。若 $K(x,t)=K(t,x)$，则 $\mathcal K=\mathcal K^*$。

**证明。** 在输入的 $L^2$ 等价类中选任一代表，积分与代表无关。由于 $\|u\|_1\le\sqrt T\|u\|_2$，
$$
\|\mathcal Ku\|_\infty\le \sqrt T\|K\|_\infty\|u\|_2,\qquad
|(\mathcal Ku)(x)-(\mathcal Ku)(y)|
\le \sqrt T\sup_t|K(x,t)-K(y,t)|\,\|u\|_2.
$$
第一式推出 $\|\mathcal K\|_{H\to H}\le T\|K\|_\infty$。第二式说明 $\mathcal Ku$ 有连续代表，且把 $L^2$ 单位球送到一族一致等度连续的连续函数。连同一致有界性，由 Arzelà–Ascoli 定理，其像中每个序列都有在 $C[0,T]$ 一致收敛的子列，故也在 $L^2$ 收敛。因此 $\mathcal K$ 紧。

对 $u,v\in H$，乘积 $|K(x,t)u(t)v(x)|$ 的双重积分不超过 $\|K\|_\infty\|u\|_1\|v\|_1<\infty$。用 Fubini 定理，
$$
\langle\mathcal Ku,v\rangle
=\int_0^T u(t)\left(\int_0^T K(x,t)v(x)\,dx\right)dt .
$$
这给出了伴随核的公式。核对称时，两算子相同。

## 3.2 相容条件不是猜出来的

**引理 3.3（核有限维，值域闭）。** 设 $C$ 是任一 Hilbert 空间上的紧线性算子，$A=I-C$、$M=\ker A$。则 $M$ 有限维，且存在常数 $c>0$，使
$$
\|Au\|\ge c\|u\|\quad(u\in M^\perp).
$$
此外，$\operatorname{ran}A$ 是闭子空间。

**证明。** 若 $M$ 无限维，可在其中取一列标准正交向量 $u_n$。由 $Au_n=0$，有 $Cu_n=u_n$。任意两个不同的 $u_n$ 相距 $\sqrt2$，像序列没有收敛子列，违反紧性。所以 $M$ 有限维。

若所述下界不存在，可选 $u_n\in M^\perp$ 使 $\|u_n\|=1$ 而 $Au_n\to0$。$Cu_n$ 的一个子列收敛，沿该子列，$u_n=Au_n+Cu_n$ 也收敛到某个单位向量 $u$。由 $A$ 的连续性和 $M^\perp$ 的闭性，$Au=0$ 且 $u\in M^\perp$。这意味着 $u\in M\cap M^\perp=\{0\}$，矛盾。若 $M^\perp=\{0\}$，下界则对任意 $c>0$ 成立。

最后，若 $Az_n$ 收敛，用正交投影将 $z_n$ 写成 $u_n+m_n$，其中 $u_n\in M^\perp$、$m_n\in M$，则 $Az_n=Au_n$。把下界用在 $u_n-u_j$ 上可知 $(u_n)$ 为 Cauchy 列，故收敛到 $u\in M^\perp$，从而 $Au=\lim Az_n$。这就证明值域闭。

**定理 3.4（Fredholm 的相容条件）。** 设 $A=I-\lambda\mathcal K$ 如定义 3.1，则
$$
Au=f\text{ 有解}\quad\Longleftrightarrow\quad
\langle f,v\rangle=0\text{ 对每个 }v\in\ker(I-\lambda\mathcal K^*)\text{ 成立}.
$$
当有解时，解集是 $u_0+\ker A$，其中恰有一个 $u_0$ 与 $\ker A$ 正交，并满足 $\|u_0\|_2\le c^{-1}\|f\|_2$，这里的 $c$ 取自引理 3.3。若 $f$ 有连续代表，则每个 $L^2$ 解都有满足方程的连续代表。

**证明。** 对任一 $v$，
$$
v\perp\operatorname{ran}A
\quad\Longleftrightarrow\quad
\langle u,A^*v\rangle=0\text{ 对每个 }u\in H\text{ 成立}
\quad\Longleftrightarrow\quad A^*v=0 .
$$
引理 3.3 表明 $\operatorname{ran}A$ 已经闭，故取正交补即得 $\operatorname{ran}A=(\ker A^*)^\perp$。命题 3.2 给出此处的伴随核。任意两解之差在 $\ker A$ 中，从任一解减去它在 $\ker A$ 上的正交投影，就得唯一正交解，再用引理 3.3 给出范数估计。最后，若 $f$ 和 $\mathcal Ku$ 取连续代表，则 $f+\lambda\mathcal Ku$ 是 $u$ 的连续代表；把它代回方程不改变积分，得到处处成立的等式。

在相容条件里出现的是伴随方程的解，不一定是原方程的齐次解。若核对称，二者相同；若核不对称，分别用错一个空间就可能把能解的问题判为无解。

## 3.3 为什么恰好两种情形

**定理 3.5（连续核的 Fredholm 择一）。** 对定义 3.1，只可能出现以下两种互斥情形：

1. 齐次方程 $Au=0$ 只有零解。此时对每个 $f\in H$，$Au=f$ 有唯一解。
2. 齐次方程有非零解，且 $1\le\dim\ker A=\dim\ker A^*<\infty$。此时有解的右端恰为 $(\ker A^*)^\perp$，而每个可解的方程都有多个解。

**证明。** 先证单射必满射。若 $A$ 单射但不满射，记 $R_j=A^jH$，$j\ge0$。因 $A=I-\lambda\mathcal K$，每个 $A^j$ 都是恒等算子加一个紧算子：展开有限二项式后，除恒等项外，每项都是紧算子的幂及其倍数。与有界算子复合保持紧性，有限个紧算子之和也紧（可依次提取子列）。引理 3.3 适用于 $A^j$，故各 $R_j$ 闭。且 $R_{j+1}\subsetneq R_j$；如果相等，对任意 $u$ 可写 $A^ju=A^{j+1}v$，用 $A^j$ 的单射性得 $u=Av$，矛盾。

对每个 $j$ 选单位向量 $u_j\in R_j\cap R_{j+1}^{\perp}$。若 $n>m$，那么 $u_n,Au_n,Au_m$ 都属于 $R_{m+1}$，且 $u_m$ 与该空间正交。于是
$$
\bigl\langle\lambda(\mathcal K u_n-\mathcal K u_m),u_m\bigr\rangle
=\bigl\langle (u_n-Au_n)-(u_m-Au_m),u_m\bigr\rangle=-1 .
$$
这让 $\lambda\mathcal K u_n$ 不可能有 Cauchy 子列，与紧性矛盾。单射必满射得证。若 $A$ 满射，则 $\ker A^*=\{0\}$，把刚证的结论用于 $A^*=I-\lambda\mathcal K^*$（$\mathcal K^*$ 的核也连续），得 $A^*$ 满射。再取正交补可知 $\ker A=\{0\}$。故单射与满射等价。

再证两核维数相等。令 $M=\ker A$、$N=\ker A^*$，二者有限维。若 $\dim M<\dim N$，取线性单射 $B:M\to N$，令 $\Pi_M$ 为正交投影。$\widetilde A=A+B\Pi_M$ 仍是恒等算子加紧算子。若 $\widetilde A u=0$，因 $Au\in N^\perp$、$B\Pi_M u\in N$，两者各为零，因而 $u\in M$ 且 $Bu=0$，即 $u=0$。然而 $\operatorname{ran}\widetilde A\subset N^\perp+B(M)$，右边不是整个 $H$。对 $\widetilde A$ 的单射必满射证明同样成立，因为它也是恒等加紧算子；这给出矛盾。若维数关系相反，则对 $A^*$ 重复此论证，也矛盾。故维数相等。结合定理 3.4，即得到两种情形。

这里真正用到的是紧性，它排除了无限多个彼此分离的近似齐次解。一般有界算子不一定满足这种择一，第二章的三角积分结构也不是本章的假设。

## 3.4 两个可以手算的共振

**例题 3.6（对称核，共振处有解也可能无解）。** 在 $[0,1]$ 上取 $K(x,t)=xt$。令 $d=\int_0^1tu(t)\,dt$，原方程等价于 $u=f+\lambda xd$ 和
$$
(1-\lambda/3)d=\int_0^1t f(t)\,dt .
$$
对 $\lambda\ne3$，解由这个标量方程唯一确定。当 $\lambda=3$，需 $\int_0^1t f(t)\,dt=0$，此时任加 $x$ 的倍数仍是解。例如 $f=1$ 时无解；$f=1-\tfrac32x$ 时有解。这正是 $f$ 对齐次解 $x$ 正交，因为核是对称的。

**例题 3.7（非对称核，两个齐次空间不同）。** 在 $[0,1]$ 上取 $K(x,t)=x$、$\lambda=2$。原算子满足 $\mathcal K u=x\int_0^1u(t)\,dt$，其伴随满足 $\mathcal K^*v=\int_0^1t v(t)\,dt$（右边为常数函数）。因此 $\ker A=\operatorname{span}\{x\}$，但 $\ker A^*=\operatorname{span}\{1\}$。取 $f=x-1/2$，其均值为零，所以有解，且 $u=f+\eta x$ 对任意 $\eta\in\mathbb R$ 都是解。这个 $f$ 与 $x$ 的内积是 $1/12$，不为零；把伴随条件误写为对原齐次解正交，就会把这个例子判错。

## 继续阅读

- Rainer Kress，[Linear Integral Equations](https://link.springer.com/book/10.1007/978-1-4614-9593-2)，关于紧算子、双系统与 Fredholm 择一的章节可同本章并读。练习 3.5 也说明，把第二类方程换成第一类 $Ku=f$，即使解唯一，也可能失去对右端的稳定性。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（平均算子的共振点）。** 在 $[0,1]$ 上取 $K(x,t)=1$。对 $f(x)=x$，求 $\lambda\ne1$ 时的解，解释 $\lambda=1$ 时为什么无解。再在 $\lambda=1$ 处改用 $f(x)=x-1/2$，求全部解及与齐次空间正交的唯一解。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（秩二核的两个共振点）。** 在 $[0,1]$ 上取 $K(x,t)=1+xt$。通过 $\operatorname{span}\{1,x\}$ 上的矩阵计算，找出全部使齐次方程有非零解的 $\lambda$。对 $f(x)=1$，分别判断在这些参数下原方程是否有解。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（非零算子也可能没有共振点）。** 取连续的非零实函数 $\phi,\psi$，设 $Ku=\phi\langle\psi,u\rangle$，并假设 $\langle\psi,\phi\rangle=0$。证明 $K^2=0$，求 $(I-\lambda K)^{-1}$。以 $[0,1]$ 上的 $\phi(x)=x-1/2,\psi(x)=1$ 核对，说明为何不能单靠 $\|\lambda K\|$ 是否小于 $1$ 判断方程有无唯一解。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（把连续核替换为有限秩核）。** 将 $[0,T]^2$ 按矩形网格剖分，每块以一个采样值近似连续核 $K$，得到分片常数核 $K_j$，网格直径趋于零。证明对应积分算子 $\mathcal K_j$ 有限秩，且 $\|\mathcal K_j-\mathcal K\|_{H\to H}\to0$。若 $A=I-\lambda\mathcal K$ 可逆，证明 $A_j=I-\lambda\mathcal K_j$ 对充分大的 $j$ 也可逆，且 $A_j^{-1}f\to A^{-1}f$，并给出误差上界。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（第一类方程即使单射也可能不稳定）。** 在 $[0,1]$ 上取 $K(x,t)=\min(x,t)-xt$。写出 $\mathcal Ku$ 在 $x$ 左右两段的积分式，证明 $\mathcal K$ 在 $L^2$ 上单射。再对 $u_n(x)=\sqrt2\sin(n\pi x)$ 直接算出 $\mathcal Ku_n$，说明第一类方程 $\mathcal Ku=f$ 的逆在其值域上无界。这里不需要知道这些正弦函数是否构成完备基。

</div>
