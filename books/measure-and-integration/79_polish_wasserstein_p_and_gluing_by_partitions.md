# 第七十九章　Polish 空间上的 p-Wasserstein 距离与黏合引理

本章首先证明 Polish 空间概率耦合的黏合引理，再建立一般 p-Wasserstein 距离的度量性质。证明通过公共中间边缘的可数 Borel 分割构造近似黏合，再由弱收敛获得精确黏合。利用黏合引理及 Minkowski 不等式，即可得到高阶运输距离的三角不等式。

## 79.1 具有公共中间边缘的近似黏合

设 $E,F,G$ 为非空 Polish 空间，$\pi\in\mathcal P(E\times F)$、$\tau\in\mathcal P(F\times G)$ 的 $F$ 边缘均为 $\nu$。黏合问题要求构造 $\gamma\in\mathcal P(E\times F\times G)$，使它的 $(E,F)$ 边缘为 $\pi$、$(F,G)$ 边缘为 $\tau$。所得三重概率测度称为黏合测度，不要求 $\gamma$ 唯一。

固定 $n\ge1$，在 $F$ 中相对于 $F$ 的一个相容度量 $d_F$，取可数个半径 $1/n$ 的开球覆盖全空间（由可分性可知这样的覆盖存在），从每个开球中依次去除此前开球的并集，得到可数 Borel 划分 $(A_{n,k})_k$，各分割单元的直径至多 $2/n$。记 $q_{n,k}=\nu(A_{n,k})$。对 $q_{n,k}>0$，定义两个概率测度

$$
\pi_{n,k}=\frac{\pi|_{E\times A_{n,k}}}{q_{n,k}},
\qquad
\tau_{n,k}=\frac{\tau|_{A_{n,k}\times G}}{q_{n,k}}.
$$

在四重空间 $E\times F\times F\times G$ 上定义

$$
\Gamma_n=\sum_{k:q_{n,k}>0}q_{n,k}(\pi_{n,k}\otimes\tau_{n,k}).
$$

零质量单元不参与构造。它的前两坐标 $(x,y)$ 和后两坐标 $(y',z)$ 分别具有分布 $\pi$、$\tau$，因为每个乘积测度中被投影掉的因子均为概率测度，且全部正质量单元上的限制测度之和恢复原测度。又由同一划分单元的直径上界，$d_F(y,y')\le2/n$ 几乎处处。两个中间坐标未必相等，但其距离具有趋于零的确定性上界。

## 79.2 从近似黏合到精确黏合

各坐标的边缘不随 $n$ 改变。给定 $\epsilon>0$，分别为四个坐标取概率不小于 $1-\epsilon/4$ 质量的紧集，则四个紧集的乘积在任意 $\Gamma_n$ 下的质量至少 $1-\epsilon$（并集界）。于是四重空间上的 $(\Gamma_n)$ 一致紧。

由 Prokhorov 定理抽取弱收敛子列 $\Gamma_{n_j}\Rightarrow\Gamma$。前后两坐标投影均连续，所以 $\Gamma$ 仍有指定的两对边缘。取连续有界非负函数 $h(x,y,y',z)=1\wedge d_F(y,y')$，有

$$
\int h\,d\Gamma=\lim_j\int h\,d\Gamma_{n_j}\le\lim_j2/n_j=0.
$$

因此 $\Gamma$ 的 $F$ 两坐标几乎处处相等。令 $\gamma$ 为 $\Gamma$ 在 $(x,y,z)$ 三个坐标上的投影，则其 $(x,y)$ 分布为 $\pi$，而其 $(y,z)$ 分布等于同一测度下的 $(y',z)$ 分布 $\tau$。从而得到精确的黏合测度。

此方法利用可数分割上的条件概率、乘积概率测度与弱紧性证明黏合引理，不依赖一般正则条件分布的存在性定理。

## 79.3 p-Wasserstein 距离及度量性质

令 $(M,d)$ 为非空完备可分度量空间、$o\in M$、$1\le p<\infty$。定义

$$
\mathcal P_p(M)=\left\{\mu\in\mathcal P(M):\int d(o,x)^p\,d\mu(x)<\infty\right\},
\qquad
W_p(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}\left(\int d(x,y)^p\,d\pi\right)^{1/p}.
$$

由距离的三角不等式及 Minkowski，改变基点不改变 $\mathcal P_p$。若两个边缘都属于该类，则任一耦合的成本满足

$$
\left(\int d(x,y)^p\,d\pi\right)^{1/p}
\le\left(\int d(o,x)^p\,d\mu\right)^{1/p}+\left(\int d(o,y)^p\,d\nu\right)^{1/p},
$$

所以所有成本有限。与第77章类似，成本趋于下确界的耦合序列具有固定边缘，故一致紧。由 Prokhorov 定理选取弱收敛子列（重新编号），其极限由连续坐标投影知仍为耦合；连续有界截断函数 $d^p\wedge R$ 给 $\int(d^p\wedge R)\,d\pi\le\liminf_j\int d^p\,d\pi_j$，再令 $R\to\infty$，由单调收敛及可行性得到最优性。因此最优耦合总存在。

当距离为零时最优耦合集中于对角线，故两边缘相等；若两边缘相等，则可取对角线耦合。交换耦合的坐标得对称性。对 $\mu,\nu,\lambda\in\mathcal P_p(M)$ 利用 79.2 将两组最优耦合黏合为 $(x,y,z)$ 的分布 $\gamma$，考察 $(x,z)$ 边缘，有

$$
\begin{aligned}
W_p(\mu,\lambda)
&\le\|d(x,z)\|_{L^p(\gamma)}\\
&\le\|d(x,y)+d(y,z)\|_{L^p(\gamma)}\\
&\le W_p(\mu,\nu)+W_p(\nu,\lambda).
\end{aligned}
$$

故 $W_p$ 是有限值度量。注意未经开方的 p 次运输成本通常不满足三角不等式。

## 79.4 不同阶的 Wasserstein 距离及距离矩

在概率空间上，若 $1\le p\le q<\infty$ 且 $\mu,\nu\in\mathcal P_q(M)$，则每个耦合的 $L^p$ 范数不超过 $L^q$ 范数，对 $q$ 阶最优耦合应用该结论得 $W_p\le W_q$。

若第二边缘为 $\delta_o$，耦合唯一（其第一边缘指定且第二坐标几乎处处为 $o$），所以

$$
W_p(\mu,\delta_o)=\left(\int d(o,x)^p\,d\mu(x)\right)^{1/p}.
$$

这也说明距离矩的 $p$ 次方根关于 $W_p$ 是 $1$-Lipschitz 的。一般地，$W_p^p$ 不构成度量。例如实线上的三个确定点 $0,1,2$ 满足 $W_p(\delta_x,\delta_y)=|x-y|$，当 $p>1$ 时 $2^p>1^p+1^p$。

在紧空间上，单点空间的所有概率测度相同；若直径 $D>0$，则 $d^p\le D^{p-1}d$；取 $W_1$ 最优耦合可得 $W_p^p\le D^{p-1}W_1$，结合 $W_1\le W_p$ 可知这些不同运输距离在紧空间上诱导相同收敛。非紧空间则要另行控制相应阶数的距离矩。

## 79.5 习题

<div data-mb-exercise="ch79-ex01">

用中间空间的可数 Borel 细划分构造四坐标耦合，证明前后两对边缘精确不变、两中间坐标距离至多划分单元直径；处理零质量单元。

</div>

<div data-mb-exercise="ch79-ex02">

证明四坐标耦合的一致紧性，并说明经弱极限如何得到精确的三坐标黏合。

</div>

<div data-mb-exercise="ch79-ex03">

证明 $\mathcal P_p$ 不依赖基点，$W_p$ 定义中的下确界有限且可达到，并证明距离的正定性。

</div>

<div data-mb-exercise="ch79-ex04">

用黏合及 Minkowski 证明三角不等式；给出 $p>1$ 时 $W_p^p$ 不满足该不等式的例子。

</div>

<div data-mb-exercise="ch79-ex05">

证明 $W_p\le W_q$（$1\le p\le q<\infty$ 且边缘属于 $\mathcal P_q$），以及到确定点的距离等式。若 $M$ 紧，证明所有 $W_p$ 诱导同一收敛（包括单点空间的情形）。

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
