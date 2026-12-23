# 第十九章　积空间上的紧支集，怎样在沿纤维积分时保留下来

普通上同调看不见一条可缩的欧氏纤维，但紧支集上同调却会记住沿纤维积分的一份总量。若直接用收缩同伦把实线压到一点，拉回可能拖出无限长的支集，论证就在这一步失效。本章换用一个保紧支集的链同伦：先取走纤维方向的总积分，再从负无穷处积分剩余量。这个局部构造可以沿 Mayer–Vietoris 粘合，最后还给出两种乘积在积分配对中的准确符号。

## 19.1 实线因子贡献一个紧支集次数

设 $\pi:M\times\mathbb R_t\to M$，固定一个光滑紧支集函数 $\rho$，满足 $\int_{\mathbb R}\rho(t)\,dt=1$。将角或底面方向写在前侧。每个紧支集 $k$ 形式唯一写成
$$
\omega=\alpha(t)+\beta(t)\wedge dt
$$
其中 $\alpha(t)$、$\beta(t)$ 分别是底面上的 $k$、$k-1$ 形式；负次数取零。设 $\bar\beta=\int_{\mathbb R}\beta(t)\,dt$，于是 $\pi_!\omega=\bar\beta$。令 $T(\eta)=\pi^*\eta\wedge\rho(t)dt$，有 $\pi_!T=\mathrm{id}$。对这两算子，$d$ 与其交换：积分 $\partial_t\alpha$ 时端项为零，$\rho(t)dt$ 则闭。

**引理 19.1（保紧支集的纤维同伦）。** 对上面的 $k$ 形式令
$$
H\omega=(-1)^{k-1}\int_{-\infty}^t\bigl(\beta(u)-\rho(u)\bar\beta\bigr)\,du ,
$$
它是一份不含 $dt$ 的紧支集 $(k-1)$ 形式，满足 $dH+Hd=\mathrm{id}-T\pi_!$。

**证明。** 被积形式在一条共同的有限 $u$ 区间之外为零，且对整条实线的积分为零，所以它的原函数在区间的两端外都为零。底面支集包含于原紧支集在 $M$ 的紧投影中，故 $H$ 保紧支集。记不带前方符号的积分算子为 $\mathcal A$，它与底面微分 $d_M$ 交换。直接把 $d$ 后的 $dt$ 移回最后一位，得到
$$
d\omega=d_M\alpha+\bigl((-1)^k\partial_t\alpha+d_M\beta\bigr)\wedge dt.
$$
因 $\alpha$ 对 $t$ 紧支集，$\int \partial_t\alpha\,dt=0$，所以 $\mathcal A(\partial_t\alpha)=\alpha(t)$。于是
$$
\begin{aligned}
dH\omega&=(-1)^{k-1}d_M\mathcal A\beta+(\beta-\rho\bar\beta)\wedge dt,\\
Hd\omega&=\alpha+(-1)^k\mathcal A(d_M\beta).
\end{aligned}
$$
两个底面混合项相消，余下正好是 $\omega-T\pi_!\omega$。对 $k=0$，第一式按 $\beta=0$ 解读；结论仍由第二式给出。

因此 $\pi_!$ 和 $T$ 在上同调上互逆：$H_c^k(M\times\mathbb R)\cong H_c^{k-1}(M)$。迭代 $n$ 次并保持原来的底面在前次序，得 $H_c^k(M\times\mathbb R^n)\cong H_c^{k-n}(M)$。逆映射是与一份积分为一的紧支集纤维顶次形式作外乘积；逐因子取 $\rho_i(t_i)dt_i$ 的外积即可。与普通同伦不变性不同，这里每加一维欧氏因子，就将紧支集非零次数上移一维。

## 19.2 粘合时用零延拓，而不是紧支集限制

**定理 19.2（紧支集外乘积公式）。** 若 $N$ 有第十三章意义的有限球型好覆盖，即每个非空有限交集微分同胚于 $\mathbb R^{\dim N}$，则
$$
\bigoplus_{p+q=r}H_c^p(M)\otimes_\mathbb R H_c^q(N)
\xrightarrow{\ \boxtimes\ } H_c^r(M\times N)
$$
是同构。外乘积用前一章的底面在前约定，此结论不要求两个流形全局可定向。

**证明。** 两份紧支集形式的外乘积的支集包含在两个紧集的乘积中，所以这种外乘积确实给紧支集上同调映射。对 $N=U\cup V$ 和 $W=U\cap V$，现在用第十三章的短正合列
$$
0\longrightarrow\Omega_c^\bullet(W)\longrightarrow
\Omega_c^\bullet(U)\oplus\Omega_c^\bullet(V)\longrightarrow
\Omega_c^\bullet(N)\longrightarrow0 .
$$
第一箭头为带正负号的零延拓，第二箭头为零延拓后相加。紧支集形式不能直接向开子集限制并假定其支集仍紧，因此不能改用普通形式的顺序。

给一份紧支集闭形式 $\beta$ 代表 $N$ 上的类，取 $\beta_U,\beta_V$ 零延拓后相加成 $\beta$。这对提升的导数来自 $(\gamma,-\gamma)$ 的零延拓，其中 $\gamma$ 代表紧支集连接类 $\delta_c[\beta]$。若 $\alpha$ 是 $M$ 上紧支集闭 $p$ 形式，对积覆盖用 $\alpha\boxtimes\beta_U,\alpha\boxtimes\beta_V$ 提升外乘积，其导数分别是 $(-1)^p\alpha\boxtimes d\beta_U$、$(-1)^p\alpha\boxtimes d\beta_V$。因此积的连接类是 $(-1)^p[\alpha]\boxtimes\delta_c[\beta]$。张量后的连接箭头也乘同一符号，两个长正合列的比较图即完全交换；延拓的其他箭头原样交换。

按球型好覆盖的块数归纳。若一块非空，取坐标将它识别为 $\mathbb R^{\dim N}$。引理 19.1 的迭代给所需同构，而且其逆向生成方式正是外乘积；这里只需给这块局部欧氏空间一个积分用的定向。对多块取前面各块的并与最后一块，二者及其交都有更短的球型好覆盖。实向量空间上的张量正合，对相应五项使用五引理，即得到全域外乘积同构。

若 $N=\bigcup_j N_j$ 是递增开集的并，且每个 $N_j$ 都满足定理条件，仍可得到同一结论。支集紧说明每个类的代表都落在某个 $N_j$，若变成恰当，见证恰当的紧支集原像也落在某个更大的 $N_j$；因此 $H_c(N)$ 是按零延拓的这些群的直极限。积空间同理（将支集投影到 $N$），而与实向量空间的代数张量积保持这类直极限。于是对各个 $N_j$ 的同构取直极限便可。这里利用的是紧支集可以在某一级被完整包含，而不是把普通形式限制到各级再拼。

## 19.3 与积分配对相合时，还有一个交换号

设 $M,N$ 分别定向，维数为 $m,n$，积取向先 $M$ 后 $N$。若 $\alpha,\beta$ 为两个因子上的普通闭形式，次数分别为 $p,q$；$\eta,\xi$ 为相应的紧支集闭形式，次数分别为 $m-p,n-q$，则
$$
\int_{M\times N}(\alpha\boxtimes\beta)\wedge(\eta\boxtimes\xi)
=(-1)^{q(m-p)}
\left(\int_M \alpha\wedge\eta\right)
\left(\int_N \beta\wedge\xi\right).
$$
在 Fubini 分开两重积分之前，先将 $\eta$ 搬过 $\beta$，这一步产生唯一的交错符号。若次数组合不是各因子恰好顶次、但总次数仍为顶次，至少一边超过本因子维数，原外积为零。这解释了为什么普通乘积的各双次数分量，只与紧支集乘积的互补双次数互相配对。

关于紧支集乘积与积分对偶的联系，可参阅 [Bott 与 Tu，Differential Forms in Algebraic Topology](https://link.springer.com/book/10.1007/978-1-4757-3951-0) 的 Künneth 公式习题。本章用显式链同伦和零延拓给出直接证明。

## 19.4 习题

<div data-mb-exercise="ch19-ex01">

在实线取光滑紧支集一形式 $\lambda(t)dt$。证明它在紧支集复形中恰当当且仅当 $\int\lambda=0$；在这一条件下给出紧支集原函数。

</div>

<div data-mb-exercise="ch19-ex02">

取两个光滑紧支集函数 $f(x),q(t)$，在 $\mathbb R_x\times\mathbb R_t$ 令 $\omega=d(f(x)q(t))$。计算 $\pi_!\omega$ 与引理 19.1 的 $H\omega$，并直接核对同伦等式。

</div>

<div data-mb-exercise="ch19-ex03">

求 $S^1\times\mathbb R^2$ 的各次紧支集上同调，写出非零次数的显式闭代表。忘掉紧支集后，这两类变成什么？

</div>

<div data-mb-exercise="ch19-ex04">

设 $\rho$ 光滑紧支且 $\int\rho(t)\,dt=1$，在 $\mathbb R_t\times S^1_\theta$ 取 $\omega=\rho(t)dt\wedge d\theta$（$\theta$ 周期一）。给出它的一个普通原像，并独立证明不存在紧支集原像。

</div>

<div data-mb-exercise="ch19-ex05">

在 $M\times N=\mathbb R_t\times S^1_\theta$ 用取向 $dt\wedge d\theta$。取 $\alpha=1,\ \beta=d\theta,\ \eta=\rho(t)dt,\ \xi=1$，其中 $\int\rho=1$ 且 $\rho$ 紧支。计算两边的积分配对，指出为什么不得把两个因子积分简单相乘而不加负号。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
