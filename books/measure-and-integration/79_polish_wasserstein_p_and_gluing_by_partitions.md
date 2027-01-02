# 第七十九章　Polish 空间上的 p-Wasserstein 距离与黏合引理

第77章的一阶运输利用单个 Lipschitz 势得到了三角不等式。对于高于一阶的运输成本，直接使用该单势公式并不适用；正确办法是把两段运输的公共中间边缘黏合起来，再对运输距离使用 Minkowski 不等式。本章证明一般 Polish 空间上的黏合引理，不把第16章仅对实值条件分布的构造直接推广到未知的值域。

## 79.1 具有相同中间边缘的两个耦合

设 $E,F,G$ 为非空 Polish 空间，$\pi\in\mathcal P(E\times F)$、$\tau\in\mathcal P(F\times G)$ 的 $F$ 边缘均为 $\nu$。目标是构造 $\gamma\in\mathcal P(E\times F\times G)$，使它的 $(E,F)$ 边缘为 $\pi$、$(F,G)$ 边缘为 $\tau$。这称为黏合，不要求 $\gamma$ 唯一。

固定 $n\ge1$，在 $F$ 中取可数个半径 $1/n$ 的开球覆盖全空间（可分性保证），依次去掉前面已覆盖的部分，得到可数 Borel 划分 $(A_{n,k})_k$，每单元直径至多 $2/n$。记 $q_{n,k}=\nu(A_{n,k})$。对 $q_{n,k}>0$，定义两个概率测度

$$
\pi_{n,k}=\frac{\pi|_{E\times A_{n,k}}}{q_{n,k}},
\qquad
\tau_{n,k}=\frac{\tau|_{A_{n,k}\times G}}{q_{n,k}}.
$$

在四重空间 $E\times F\times F\times G$ 上定义

$$
\Gamma_n=\sum_{k:q_{n,k}>0}q_{n,k}(\pi_{n,k}\otimes\tau_{n,k}).
$$

零质量单元不参与构造。它的前两坐标 $(x,y)$ 和后两坐标 $(y',z)$ 恰具有分布 $\pi$、$\tau$，因为每个乘积分布的另一对边缘总质量为一。又由同一划分单元的直径上界，$d_F(y,y')\le2/n$ 几乎处处。这里尚未真正把两个中间坐标设为同一点，但误差确定性地趋零。

## 79.2 从近似黏合到精确黏合

各坐标的边缘不随 $n$ 改变。给定 $\epsilon>0$，分别为四个坐标取拥有至少 $1-\epsilon/4$ 质量的紧集，则四个紧集的乘积在任意 $\Gamma_n$ 下的质量至少 $1-\epsilon$（并集界）。于是四重空间上的 $(\Gamma_n)$ 一致紧。

由 Prokhorov 定理抽取弱收敛子列 $\Gamma_{n_j}\Rightarrow\Gamma$。前后两坐标投影均连续，所以 $\Gamma$ 仍有指定的两对边缘。取连续有界非负函数 $h(x,y,y',z)=1\wedge d_F(y,y')$，有

$$
\int h\,d\Gamma=\lim_j\int h\,d\Gamma_{n_j}\le\lim_j2/n_j=0.
$$

因此 $\Gamma$ 的 $F$ 两坐标几乎处处相等。令 $\gamma$ 为 $\Gamma$ 在 $(x,y,z)$ 三个坐标上的投影，则其 $(x,y)$ 分布为 $\pi$，而其 $(y,z)$ 分布等于同一测度下的 $(y',z)$ 分布 $\tau$。精确黏合得证。

此方法只使用离散条件概率、乘积概率测度、紧性和弱极限；即便不知道一般正则条件分布定理，也能够完成相同中间边缘的拼接。

## 79.3 Wasserstein-p 距离的定义及最优解

令 $(M,d)$ 为非空 Polish 空间、$o\in M$、$1\le p<\infty$。定义

$$
\mathcal P_p(M)=\left\{\mu\in\mathcal P(M):\int d(o,x)^p\,d\mu(x)<\infty\right\},
\qquad
W_p(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}\left(\int d(x,y)^p\,d\pi\right)^{1/p}.
$$

由距离的三角不等式及 Minkowski，改变基点不会改变 $\mathcal P_p$。若两个边缘都属于该类，则任一耦合的成本满足

$$
\left(\int d(x,y)^p\,d\pi\right)^{1/p}
\le\left(\int d(o,x)^p\,d\mu\right)^{1/p}+\left(\int d(o,y)^p\,d\nu\right)^{1/p},
$$

所以所有成本有限。与第77章类似，趋近下确界的耦合具有固定边缘，故一致紧。弱极限仍为耦合；连续截断 $d^p\wedge R$ 给 $\int(d^p\wedge R)\,d\pi\le\liminf_j\int d^p\,d\pi_j$，再令 $R\to\infty$ 便得最优性。因此最优耦合总存在。

零距离时最优耦合集中于对角线，故两边缘相等；相等时可直接选对角线耦合。交换坐标给对称性。对 $\mu,\nu,\lambda\in\mathcal P_p(M)$ 选取相邻最优耦合，经 79.2 黏为 $(x,y,z)$ 的分布 $\gamma$，再看 $(x,z)$ 边缘，有

$$
\begin{aligned}
W_p(\mu,\lambda)
&\le\|d(x,z)\|_{L^p(\gamma)}\\
&\le\|d(x,y)+d(y,z)\|_{L^p(\gamma)}\\
&\le W_p(\mu,\nu)+W_p(\nu,\lambda).
\end{aligned}
$$

故 $W_p$ 是有限距离。注意成本本身的积分没有经过 Minkowski 的开方形式，通常也不满足三角不等式。

## 79.4 矩强度和确定点的距离

在概率空间上，若 $1\le p\le q<\infty$ 且 $\mu,\nu\in\mathcal P_q(M)$，则每个耦合的 $L^p$ 范数不超过 $L^q$ 范数，对 $q$ 的最优耦合应用此结论得 $W_p\le W_q$。

若第二边缘为 $\delta_o$，耦合唯一（其第一边缘指定且第二坐标几乎处处为 $o$），所以

$$
W_p(\mu,\delta_o)=\left(\int d(o,x)^p\,d\mu(x)\right)^{1/p}.
$$

这也说明矩的 $p$ 次方根关于 $W_p$ 是 $1$-Lipschitz 的。一般地，$W_p^p$ 不是距离。例如实线上的三个确定点 $0,1,2$ 具有 $W_p(\delta_x,\delta_y)=|x-y|$，当 $p>1$ 时 $2^p>1^p+1^p$。

在紧空间上，若直径 $D>0$，则 $d^p\le D^{p-1}d$；取 $W_1$ 最优耦合可得 $W_p^p\le D^{p-1}W_1$，与 $W_1\le W_p$ 联合说明这些不同运输距离在紧空间上诱导相同收敛。非紧空间则要显式控制相应高阶矩。

## 79.5 习题

<div data-mb-exercise="ch79-ex01">

用中间空间的可数 Borel 细划分构造四坐标耦合，证明前后两对边缘精确不变、两中间坐标距离至多划分单元直径；处理零质量单元。

</div>

<div data-mb-exercise="ch79-ex02">

证明四坐标耦合的一致紧性，并说明经弱极限如何得到真正的三坐标黏合。

</div>

<div data-mb-exercise="ch79-ex03">

证明 $\mathcal P_p$ 不依赖基点，$W_p$ 下确界有限且达到，并证明距离的分离性。

</div>

<div data-mb-exercise="ch79-ex04">

用黏合及 Minkowski 证明三角不等式；给出 $p>1$ 时 $W_p^p$ 不满足该不等式的例子。

</div>

<div data-mb-exercise="ch79-ex05">

证明 $W_p\le W_q$（$1\le p\le q<\infty$ 且边缘属于 $\mathcal P_q$），以及到确定点的距离等式。若 $M$ 紧，证明所有 $W_p$ 诱导同一收敛（包括单点空间的情形）。

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
