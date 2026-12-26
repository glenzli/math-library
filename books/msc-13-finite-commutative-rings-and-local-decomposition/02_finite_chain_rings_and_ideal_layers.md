# 第二章　用一个生成元读出局部环的理想层

有限局部环只有一个极大理想，它的幂最终为零。若这个极大理想由一个元素 $\pi$ 生成，就能逐次问一个非零元素最多可提出多少个 $\pi$，每个理想也可以用这样的最小幂次来描述。下面证明这正是理想排成一条链的条件，再计算每层有多少元素。最后看一个极大理想平方为零却有两条互不包含的理想的例子。

## 2.1 一个生成元何时给出全部理想

设 $R$ 为有限局部环，唯一极大理想记为 $\mathfrak m$，剩余域记为 $k=R/\mathfrak m$。由[第一章](01_finite_rings_and_local_factors.md)命题 1.1，$\mathfrak m$ 幂零。令 $\ell$ 为满足 $\mathfrak m^\ell=0$ 的最小正整数，并置 $\mathfrak m^0=R$。我们称所有理想按包含关系全序的环为**链环**。

**定理 2.1（有限局部链环的判据）。** $R$ 是链环，当且仅当 $\mathfrak m$ 为主理想。若 $\mathfrak m=(\pi)$，则
$$
R=\mathfrak m^0\supsetneq\mathfrak m^1\supsetneq\cdots
\supsetneq\mathfrak m^\ell=0
\tag{2.1}
$$
恰为它的全体理想。每个非零元素 $x$ 可写成 $x=\pi^j u$，其中 $u$ 为单位，$j\in\{0,\ldots,\ell-1\}$ 唯一。称 $j$ 为 $x$ 的**阶**，此处指它在理想幂链中的位置。

**证明。** 若 $R$ 是链环，$\mathfrak m$ 内所有元素生成的主理想彼此可比。它们是一个有限族，故存在最大的一项。任意 $x\in\mathfrak m$ 都在它自己生成的理想内，所以都在这个最大的主理想内。因此 $\mathfrak m$ 等于该主理想。

反过来，设 $\mathfrak m=(\pi)$，则 $\mathfrak m^j=(\pi^j)$。如果在 $j<\ell$ 时有 $\mathfrak m^j=\mathfrak m^{j+1}$，反复乘以 $\mathfrak m$ 就会得到 $\mathfrak m^j=\mathfrak m^\ell=0$，与 $\ell$ 的最小性矛盾。所以式 (2.1) 严格。对非零 $x$，设 $j$ 为它所能属于的最大的理想幂次，即 $x\in\mathfrak m^j\setminus\mathfrak m^{j+1}$。由 $\mathfrak m^j=(\pi^j)$ 可写成 $x=\pi^j u$，而 $u\in\mathfrak m$ 会使 $x$ 落到更高次的理想内，所以 $u$ 不在 $\mathfrak m$ 内，正是单位。反过来，若 $x=\pi^t v$ 且 $v$ 为单位，则 $x$ 生成 $\mathfrak m^t$。由于链的各项严格不同，$t=j$，这表明 $j$ 唯一。

任一非零理想 $I$ 中取一个阶 $j$ 最小的非零元素 $x$，则 $(x)=\mathfrak m^j\subseteq I$。其余非零元素的阶都至少为 $j$，故 $I\subseteq\mathfrak m^j$。因此 $I=\mathfrak m^j$。零理想已经在链中；若 $R$ 是域，取 $\pi=0$、$\ell=1$，非零元素的阶都是零。$\square$

## 2.2 各层有同一个非零的大小

令 $q=|k|$。每一层 $\mathfrak m^j/\mathfrak m^{j+1}$ 上的标量乘法可以经 $R/\mathfrak m$ 给出，因为 $\mathfrak m$ 与 $\mathfrak m^j$ 相乘会落入 $\mathfrak m^{j+1}$。若 $\mathfrak m=(\pi)$，还可确定其维数。

**命题 2.2（层、元素数和单位数）。** 若 $\mathfrak m=(\pi)$，则对 $0\le j<\ell$，乘以 $\pi^j$ 给出 $k$-线性同构
$$
R/\mathfrak m\ \longrightarrow\ \mathfrak m^j/\mathfrak m^{j+1}.
\tag{2.2}
$$
因而
$$
|R|=q^\ell,\qquad |\mathfrak m^j|=q^{\ell-j},\qquad
|R^\times|=q^{\ell-1}(q-1).
\tag{2.3}
$$
对 $0\le j<\ell$，恰有 $q^{\ell-j}-q^{\ell-j-1}$ 个元素的阶是 $j$。

**证明。** 映射 $u+\mathfrak m\mapsto u\pi^j+\mathfrak m^{j+1}$ 良定义、线性，且因 $\mathfrak m^j=(\pi^j)$ 满射。若 $u\notin\mathfrak m$，则 $u$ 可逆；如果 $u\pi^j\in\mathfrak m^{j+1}$，乘以 $u^{-1}$ 会得 $\pi^j\in\mathfrak m^{j+1}$，违反式 (2.1) 的严格性。因此核为零。沿幂链逐层使用大小等式 $|\mathfrak m^j|=q|\mathfrak m^{j+1}|$，从 $|\mathfrak m^\ell|=1$ 开始得 (2.3) 的前两式。单位恰为 $R\setminus\mathfrak m$，所以单位数等于 $q^\ell-q^{\ell-1}$。阶 $j$ 的元素定义为这两个相邻理想的差集，计数即为两层理想大小之差。$\square$

**例 2.3（相同的理想层，不同的特征）。** $\mathbb Z/8\mathbb Z$ 的极大理想由 $2$ 生成，最小幂零指数是 $3$。$\mathbb F_2[t]/(t^3)$ 的极大理想由 $t$ 的像生成，指数也是 $3$。两个环的剩余域都是 $\mathbb F_2$，都有四个理想、八个元素和四个单位。但前者特征为 $8$，后者特征为 $2$，所以它们不可能同构。幂链和层大小只记录理想结构的一部分。

## 2.3 平方为零的极大理想也可能分叉

**例 2.4（一个有限局部环的两条支）。** 令 $R=k[x,y]/(x,y)^2$，其中 $k$ 是含 $q$ 个元素的有限域，仍记 $x,y$ 为它们的像。每个元素唯一写成 $a+bx+cy$，并有 $x^2=xy=y^2=0$。令 $\mathfrak m=kx\oplus ky$。若 $a\ne0$，$a+u$（$u=bx+cy$）的逆为 $a^{-1}(1-a^{-1}u)$；若 $a=0$，元素平方为零，不能可逆。故 $\mathfrak m$ 是唯一极大理想。

每个真理想包含于 $\mathfrak m$，且因常值 $k$ 作用而是一个 $k$-线性子空间。反过来，每个 $\mathfrak m$ 的 $k$-子空间都被 $R$ 的乘法保持，因为对其元素乘 $a+u$ 只留下常数 $a$ 的倍数。于是 $kx$ 与 $ky$ 是两条互不包含的理想，故 $R$ 不是链环。维数为一的子空间有 $(q^2-1)/(q-1)=q+1$ 个。加上零子空间和整个 $\mathfrak m$，它有 $q+3$ 个真理想。这个例子同样有 $\mathfrak m^2=0$，但一层就可以出现许多不同的理想。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="finring-02-four-layers">

**2.1。** 对 $R=\mathbb F_2[t]/(t^4)$，列出全部理想，求单位数，并分别数出阶 $0,1,2,3$ 的元素个数。

</div>

<div data-mb-exercise="finring-02-same-chain-distinct-rings">

**2.2。** 对例 2.3 的两个环分别构造一条从 $R$ 到零理想的链，指出相邻层的大小，再直接计算各自在加法中单位元 $1$ 的阶。

</div>

<div data-mb-exercise="finring-02-square-zero-finite">

**2.3。** 在例 2.4 取 $k=\mathbb F_3$。求元素数、单位数、全部理想的个数，并写出两个不同的一维理想。

</div>

<div data-mb-exercise="finring-02-orders-under-products">

**2.4。** 设非零的 $x,y$ 在有限局部链环中的阶分别为 $a,b$。证明 $a+b\ge\ell$ 时 $xy=0$，否则 $xy$ 的阶为 $a+b$。若 $a\ge1$，求 $x$ 的最小正幂零指数。

</div>

<div data-mb-exercise="finring-02-ideals-of-product">

**2.5。** 证明两个交换环的直积中的每个理想都是两个因子中的理想的直积。再求 $\mathbb Z/4\mathbb Z\times \mathbb F_3[t]/(t^3)$ 的理想数和单位数。

</div>
