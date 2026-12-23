# 第二十章　截断多项式模：从幂零链到正次 Ext 与 Tor

给一个线性算子，已知它连乘七次一定为零，把它看成 $k[x]/(x^7)$ 的模就不再需要另加条件。这些模看似很多，实际上每块都只是有限长度的一条幂零链。本章先用一个显式投影拆出最长的链，再把上一章的周期分解用在任意两种链长上。最后会看到：正次数的 Ext 和 Tor 可以有一样的维数，却由截然不同的幂次代表。

## 20.1　用最高次系数拆出一条链

固定域 $k$ 和整数 $m\ge2$，记 $R=k[x]/(x^m)$。对 $1\le a\le m$，记 $M_a=R/(x^a)$，并约定 $M_0=0$。有限生成 $R$-模是有限维 $k$-向量空间；给这样的空间一个 $R$-模结构，等价于指定线性算子 $T$ 作为 $x$ 的作用，要求 $T^m=0$。此时 $M_a$ 对应的基是 $1,x,\ldots,x^{a-1}$，各基向量经 $x$ 送到下一项，最后一项送到零。

**定理 20.1（有限模的链分解）。** 每个有限生成 $R$-模 $V$ 是若干 $M_a$ 的直和。令 $d_j=\dim_k\ker(T^j)$，其中 $d_0=0$、$d_{m+1}=d_m$。长度恰好为 $a$ 的块数是 $2d_a-d_{a-1}-d_{a+1}$，因此分解的块长与重数唯一。每个非零 $M_a$ 不可分解；$V$ 投射恰当所有块均为 $M_m=R$。

**证明。** 零模取空直和。对 $V\ne0$，令 $r$ 为最小的正整数使 $T^r=0$，取 $v$ 使 $T^{r-1}v\ne0$。向量 $v,Tv,\ldots,T^{r-1}v$ 线性无关：若有关系，取最小的非零系数所对应指数 $j$，再作用 $T^{r-1-j}$，便只剩那个系数乘 $T^{r-1}v$，矛盾。因此 $i:M_r\to V$ 定义为 $i(x^j)=T^jv$，是单射。

在这列向量上选线性泛函 $\lambda$，令 $\lambda(T^{r-1}v)=1$、其他值为零，再线性延拓到全空间。定义
$$
p(w)=\sum_{j=0}^{r-1}\lambda(T^{r-1-j}w)x^j\in M_r .
$$
在 $p(Tw)$ 中常数项为 $\lambda(T^rw)=0$，其余项正是 $xp(w)$ 的系数，故 $p$ 是 $R$-线性映射。又 $p(v)=1$，由 $R$-线性得 $pi=\mathrm{id}$。于是 $V=i(M_r)\oplus\ker p$，在后一个更低维的模上归纳即可。

一块 $M_a$ 对 $d_j$ 的贡献是 $\min(a,j)$，所以 $d_j-d_{j-1}$ 数的是长度至少 $j$ 的块，再取一次差得到所述重数。$M_a$ 的非零子模都是 $(x^j)M_a$：在子模内取最低非零指数最小的元素，写成 $x^j$ 乘单位，就得到 $x^j$，其余元素均在这个理想中。子模由包含关系全排序，因而不可能直和分成两块非零子模。

$M_m$ 自由，所以它们的有限直和投射。若 $a<m$，投射性将迫使商映射 $R\to M_a$ 有截面。截面必须把 $1$ 送到 $1$ 加上某个 $x^aR$ 中的元素。这样的原像乘 $x^a$ 有非零的 $x^a$ 项，但 $M_a$ 中 $x^a$ 杀掉 $1$，故截面不可能存在。由于投射模的直和因子仍投射，一个非自由块就能否决整个模的投射性。

## 20.2　两段相邻乘法就够了

沿用[第十八章](18_hypersurface_matrix_factorizations_and_periodicity.md)的分解：当 $a<m$ 时，$M_a$ 的各次自由模是 $R$，第 $n$ 次降次数微分在 $n$ 奇时乘 $x^a$、在 $n>0$ 偶时乘 $x^{m-a}$。取 $B=M_b$ 为目标，$1\le b\le m$。约定下面的 $\ker(x^h:B\to B)$ 取的是乘法映射的核，分母则是指定乘法的像。

**命题 20.2（正次数公式）。** 若 $a<m$，所有正奇数 $n$ 有
$$
\begin{aligned}
\operatorname{Ext}^n_R(M_a,B)&=\ker(x^{m-a}:B\to B)/x^a B,\\
\operatorname{Tor}^R_n(M_a,B)&=\ker(x^a:B\to B)/x^{m-a}B.
\end{aligned}
$$
所有正偶数 $n$ 则把两行的商互换。这些商作为 $R$-模都同构于 $M_\ell$，其中
$$
\ell=\min(a,b,m-a,m-b).
\tag{20.1}
$$
若 $a=m$ 或 $b=m$，两种函子的正次值都为零。次数零另算：$\operatorname{Ext}^0_R(M_a,B)=\operatorname{Hom}_R(M_a,B)\simeq\ker(x^a:B\to B)$，$\operatorname{Tor}^R_0(M_a,B)=B/x^aB$。

**证明。** 对分解取 $\operatorname{Hom}_R(-,B)$ 后，每项由 $1$ 的像识别为 $B$，第 $n$ 个升次数微分来自原分解的 $d_{n+1}$。张量则沿用 $d_n$。因此在同一个正次数上，两边所取的核与像恰好互换。在 $B$ 内，乘 $x^h$ 的核是 $x^{\max(0,b-h)}B$，而像是 $x^h B$。例如
$$
\dim_k\bigl(\ker(x^a:B\to B)/x^{m-a}B\bigr)
=\min(a,b)-\max(0,a+b-m).
$$
当 $a+b\le m$ 时，$m-b\ge a$ 且 $m-a\ge b$，最小值是 $\min(a,b)$；当 $a+b>m$ 时，右边可写成 $m-\max(a,b)=\min(m-a,m-b)$，这就是四个数中最小的那个。另一商交换 $a$ 和 $m-a$，仍得 (20.1)。两个商均由一段连续幂次张成，$x$ 顺次把基前移并杀掉最后一个，所以各自同构于 $M_\ell$，包括 $\ell=0$ 的情况。$a=m$ 时来源自由；$b=m$ 时公式给出零。次数零由两个函子的定义读出。

例如 $m=7,a=3,b=5$。在 $M_5$ 中，正奇数次 Ext 商有代表 $x,x^2$，正偶数次有 $x^2,x^3$；正奇偶 Tor 的两组代表恰相反。两种商的维数都是 $2$，却不应直接把同一幂次当作两边的同一个类。

## 20.3　为什么自由模上的绕行在一次 Ext 里消失

对 $a<m$，短正合列 $0\to M_{m-a}\xrightarrow{i}R\to M_a\to0$ 中的 $i$ 把 $1$ 送到 $x^a$。由[第六章](06_ext_and_extensions.md)的推出构造，$\operatorname{Ext}^1_R(M_a,B)$ 是 $\operatorname{Hom}_R(M_{m-a},B)$ 模掉从 $R$ 限制来的映射。这正是[第十九章](19_factorization_homotopy_and_stable_module_maps.md)的稳定 Hom：任何经有限自由模的映射，第一步到每个 $R$ 分量的像值都被 $x^{m-a}$ 杀掉，故属于 $x^aR$，可以写成 $i$ 后接一个 $R$ 的自同态。把这些分量相加，即得到某个 $R\to B$ 对 $i$ 的限制。反过来，任何这样的限制显然经 $R$ 分解。于是
$$
\operatorname{Ext}^1_R(M_a,B)\simeq\underline{\operatorname{Hom}}_R(M_{m-a},B).
$$
这一同构也解释了 $\ell$ 中为何既有源长和目标长，又有两种“离自由块还差多少”的长度。它只给单个次数的群；[下一章](21_yoneda_products_for_truncated_polynomial_modules.md)还会计算可以把这些类怎样相乘。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 令 $m=5$，已知 $d_0,\ldots,d_5$ 依次为 $0,4,7,9,10,10$。列出全部块及重数，核对总维数，并判定所得模是否投射。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 取 $R=k[x]/(x^4)$、$V=M_4\oplus M_2$、$v=(1,1)$。对 $(f,g)\in V$，取 $\lambda(f,g)=[x^3]f+[x]g-[x]f$，其中 $[x^j]$ 取标准截断代表的系数。用证明中的 $p$ 拆出 $Rv$，写出 $\ker p$ 的一个生成元和它的模同构类型。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 在 $R=k[x]/(x^8)$ 中取 $a=6,b=5$。分别给出正奇、正偶 Ext 与 Tor 的幂次代表，并计算两个零次对象的维数。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 证明有限直和下两个变量都可逐块计算 Ext 和 Tor。然后在 $m=6$ 时取 $V=M_2\oplus M_5\oplus R$、$W=M_1\oplus M_4$，计算 $\operatorname{Ext}^3_R(V,W)$ 与 $\operatorname{Tor}^R_2(V,W)$ 的维数。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 对 $1\le a<m$，每次取循环模 $R\to M_a$ 的商映射计算关系模并继续迭代。证明所得模的最小正周期为 $1$ 当且仅当 $2a=m$，否则为 $2$。当 $a\ne m-a$ 时，进一步证明这两种长的块在稳定 Hom 的范畴中也不同构。

</div>
