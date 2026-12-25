# 第六十七章　原始形式的有限链与 Hard Lefschetz

在紧致 Kähler 流形上，将一个二阶类乘以 Kähler 类，可以升到四阶。通常乘法未必可逆，可是在中间维数两侧对应的位置，Kähler 情形有一系列真正的同构。证明的关键不是先求完整个环，而是找到那些不能再向下收缩的调和形式。从每一份这样的形式开始反复楔乘，就得到一条有明确起点和终点的有限链。

## 67.1　楔乘与收缩把调和空间送到调和空间

令 $Y$ 为复维数 $n\ge1$ 的紧致无边界 Kähler 流形，$\mathcal H^k$ 表示复值 $k$ 次 $d$-调和形式，超出 $0\le k\le 2n$ 时按零空间处理。令 $L(\alpha)=\omega\wedge\alpha$，$\Lambda=L^*$ 如[第六十五章](65_kahler_identities_and_laplacians.md)。先要知道它们确实保持调和性。因 $\bar\partial\omega=0$，$[\bar\partial,L]=0$。将 $[\Lambda,\bar\partial]=-i\partial^*$ 取形式伴随得到 $[\bar\partial^*,L]=i\partial$，因此
$$
             [\Delta_{\bar\partial},L]
                 =\bar\partial[\bar\partial^*,L]
                                  +[\bar\partial^*,L]\bar\partial
                 = i(\bar\partial\partial+\partial\bar\partial)=0 .
$$
再取伴随并用 (65.5)，$\Delta_d$ 同时与 $L,\Lambda$ 交换。于是可在有限维调和空间上使用两者的伴随性。由练习 65.2，对总次数 $k$ 的形式
$$
                          [\Lambda,L]\alpha=(n-k)\alpha .
\tag{67.1}
$$
一方面 $L$ 升两阶，因此每升一次右侧标量减 $2$；另一方面这个交换子还精确控制每一步的范数，
$$
                    \|L\alpha\|^2
                      =\|\Lambda\alpha\|^2+(n-k)\|\alpha\|^2 .
\tag{67.2}
$$

## 67.2　从原始形式出发，走到哪一格才停

令 $P^k=\ker(\Lambda:\mathcal H^k\to\mathcal H^{k-2})$，称其中为**原始调和形式**（也称本原调和形式）。当 $k>n$ 时，(67.2) 的右侧在非零原始形式上为负，故 $P^k=0$。若 $u\in P^k$ 且 $k\le n$，对 $j\ge1$ 逐步交换得
$$
                   \Lambda L^j u=j(n-k-j+1)L^{j-1}u .
\tag{67.3}
$$
当 $j=1$，它就是 (67.1) 与 $\Lambda u=0$。若前一次成立，使用 $\Lambda L^j u=L\Lambda L^{j-1}u+[\Lambda,L]L^{j-1}u$，把 $L^{j-1}u$ 的次数 $k+2(j-1)$ 代入 (67.1)，系数为
$(j-1)(n-k-j+2)+(n-k-2j+2)=j(n-k-j+1)$。
由伴随关系
$$
                    \|L^j u\|^2
                      =j(n-k-j+1)\|L^{j-1}u\|^2 .
\tag{67.4}
$$
所以从非零 $u$ 出发，$L^ju$ 在 $0\le j\le n-k$ 全都非零，而到 $j=n-k+1$ 恰好停止。该链从次数 $k$ 到次数 $2n-k$，以中间次数 $n$ 对称。

有限维伴随性给出 $\mathcal H^q=P^q\oplus L\mathcal H^{q-2}$，因为后者的正交补恰为 $\Lambda$ 的核。对 $\mathcal H^{q-2}$ 反复作此分解，可得 $\mathcal H^q$ 由所有到达该次数的链格张成。不同原始次数的贡献不会重合：若 $L^j u,L^\ell v$ 同次且 $j>\ell$，将右边的 $L^\ell$ 移到左边化为 $\Lambda^\ell$，由 (67.3) 得到一个倍数的 $L^{j-\ell}u$，它正交于原始的 $v$。同一个原始空间内，(67.4) 又保证在合法范围内 $L^j$ 单射。因此有正交分解
$$
              \mathcal H^q
                 =\bigoplus_{\substack{0\le r\le n,\ 0\le j\le n-r\\r+2j=q}}
                          L^j P^r ,
$$
这就是调和形式上的 Lefschetz 分解。

## 67.3　中间两侧的格子成对对应

**定理 67.1（Hard Lefschetz）。** 对上述 $Y$，以及每个 $0\le k\le n$，乘以 $[\omega]^{n-k}$ 给同构
$$
            H^k_{\mathrm{dR}}(Y,\mathbb C)
                   \xrightarrow{\ \ [\omega]^{\,n-k}\,\cup\ \ }
                          H^{2n-k}_{\mathrm{dR}}(Y,\mathbb C).
\tag{67.5}
$$

**证明。** 先在调和形式上算。若 $P^r$ 对次数 $k$ 有贡献，则源格为 $L^jP^r$，$r+2j=k$。目标的同一条链格的指数为 $j+n-k=n-r-j$，在 $0,\ldots,n-r$ 范围内，所以乘上 $L^{n-k}$ 将源格同构到该目标格。反过来每个到达次数 $2n-k$ 的链格也以指数反转 $j\mapsto n-r-j$ 找回唯一的源格，故总和同构。最后用[第六十六章](66_hodge_decomposition_and_harmonic_representatives.md)的调和代表同构：$L$ 与 $\Delta_d$ 交换，所以给 $[\omega]$ 的上同调乘法正好由楔乘调和代表实现。这样 (67.5) 得证。

例如对于连通的 $Y$，最低的一条链由调和常数 $1$ 开始，$1,\omega,\ldots,\omega^n$ 分别给出各自次数中的非零类；中间次数还可能有别的原始链，Hard Lefschetz 保留了它们的成对结构，而没有将整个环简化成 $[\omega]$ 的幂。

## 习题

<div data-mb-exercise="ch67-ex01">

**练习 67.1。** 设 $Y$ 复维数三，$u$ 为范数为 $1$ 的一阶原始调和形式。求 $\Lambda Lu,\Lambda L^2u,\Lambda L^3u$ 和 $\|Lu\|^2,\|L^2u\|^2$，指出链的最后一项在哪个次数。

</div>

<div data-mb-exercise="ch67-ex02">

**练习 67.2。** 设 $Y$ 是连通紧致 Kähler 曲面。证明 $\mathcal H^2=P^2\oplus\mathbb C\omega$，且对 $\alpha\in\mathcal H^2$，原始条件等价于 $\int_Y\alpha\wedge\omega=0$。

</div>

<div data-mb-exercise="ch67-ex03">

**练习 67.3。** 在复维数二的平坦复环面上，用标准单位正交复余切基，验证 $dz_1\wedge dz_2$ 和 $i(dz_1\wedge d\bar z_1-dz_2\wedge d\bar z_2)$ 都给原始调和二形式。直接算它们与 $\omega$ 的楔积。

</div>

<div data-mb-exercise="ch67-ex04">

**练习 67.4。** 若 $k<n$，由 (67.2) 证明 $b_k\le b_{k+2}$。再对 $p+q<n$，说明为何有 $h^{p,q}\le h^{p+1,q+1}$。

</div>

<div data-mb-exercise="ch67-ex05">

**练习 67.5。** 对 $0\le k\le n$，证明 $P^k=\ker(L^{n-k+1}:\mathcal H^k\to\mathcal H^{2n-k+2})$。特别说明不同原始链的项为什么不可能在取幂后互相抵消。

</div>

[本章习题解答](SOLUTIONS.md#第六十七章)
