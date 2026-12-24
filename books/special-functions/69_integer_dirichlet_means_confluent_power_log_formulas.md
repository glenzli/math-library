# 第六十九章　整数 Dirichlet 形状的合流幂与对数差商

第62章以来我们研究了参数 $F_{\boldsymbol\beta,q}(\boldsymbol x)=\mathbb E(\sum_iU_ix_i)^{-q}$ 的各种积分公式。一般正实形状会产生多变量超几何函数；但当所有形状参数均为正整数时，可以把它们理解为多个等形状权重合并而成的重复节点。配合上一章的 Hermite–Genocchi 公式，便得到幂函数差商与若干必须特意处理的对数原函数情形。

## 69.1 整数形状与重复节点

设 $\beta_i$ 为正整数、$i=1,\ldots,r$，总数 $N=\sum_i\beta_i$，$x_i>0$。考虑均匀 Dirichlet 权重 $V=(V_1,\ldots,V_N)\sim\operatorname{Dirichlet}(1,\ldots,1)$，将其分组，每组包含 $\beta_i$ 个坐标。由第62章的 Dirichlet 合并性质，分组和 $U_i=\sum_{j\in G_i}V_j$ 服从形状参数 $\boldsymbol\beta$ 的 Dirichlet 分布。令 $\boldsymbol y=(y_1,\ldots,y_N)$ 为节点列表，每个 $x_i$ 在其中出现 $\beta_i$ 次（若原有某些 $x_i$ 相等，可视为更多次重合）。

则

$$
\sum_{j=1}^N V_jy_j=\sum_{i=1}^r U_i x_i .
$$

记 $m=N-1$。选择一个定义在 $(0,\infty)$ 上的 $m$ 次连续可微函数 $H$ 满足 $H^{(m)}(x)=x^{-q}$（若 $m=0$，即 $H(x)=x^{-q}$）。第68章给

$$
\boxed{F_{\boldsymbol\beta,q}(\boldsymbol x)=m!H[y_1,\ldots,y_N].}
$$

右侧为合流差商，全部重复节点均按连续延拓解释。如果将 $H$ 替换为另一个具有相同 $m$ 阶导数的原函数，它们的差是次数小于 $m$ 的多项式，$m$ 阶差商为零；所以公式与原函数的积分常数无关。

## 69.2 一般指数的幂函数

若 $q\notin\{1,\ldots,m\}$，定义

$$
H_{m,q}(x)=\frac{x^{m-q}}{\prod_{j=1}^m(j-q)}.
$$

空乘积取一。逐次求导，

$$
\frac{d^m}{dx^m}x^{m-q}
=(m-q)(m-q-1)\cdots(1-q)x^{-q}
=\prod_{j=1}^m(j-q)x^{-q}.
$$

故所求可写为

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)
=\frac{m!}{\prod_{j=1}^m(j-q)}
(x^{m-q})[y_1,\ldots,y_N].
$$

例如所有形状为一且节点两两不同时，可用第68章的显式系数和式处理；有重复节点时则应使用合流差商。对于负整数 $q=-k$，$k\ge0$，这一公式恢复均匀 Dirichlet 的正幂矩表达及齐次对称多项式。这也说明指数条件不在 $0\le q\le N$ 中，本代数积分工具对所有实指数有效，只要节点正。

## 69.3 共振整数时的对数原函数

当 $q=k\in\{1,\ldots,m\}$，上一节的分母含零，且幂次 $m-q$ 是小于 $m$ 的整数，差商也同时为零，所以不能把该公式的分子分母单独取值。此时令 $n=m-k$，取

$$
H_{m,k}(x)=\frac{x^n\log x}{(-1)^{k-1}n!(k-1)!}.
$$

证明其 $m$ 阶导数为 $x^{-k}$：首先 $d^{n+1}(x^n\log x)/dx^{n+1}=n!/x$。可用 Leibniz 公式证明，在 $n$ 阶导数中 $x^n$ 全被微分的一项为 $n!\log x$，其余项为常数，进一步微分即得到上式。再求 $k-1$ 次导数，给出

$$
\frac{d^{n+k}}{dx^{n+k}}(x^n\log x)
=(-1)^{k-1}n!(k-1)!\,x^{-k}.
$$

因 $n+k=m$，得到共振整数公式

$$
\boxed{
F_{\boldsymbol\beta,k}(\boldsymbol x)
=\frac{m!(-1)^{k-1}}{(m-k)!(k-1)!}
(x^{m-k}\log x)[y_1,\ldots,y_N].}
$$

这是真正的对数原函数，而非给发散的幂分母强行赋值。也可由一般指数公式取极限解释：由于正节点使 $M$ 有正下界和有限上界，$q\mapsto\mathbb E M^{-q}$ 连续，所以共振处的极限必存在。这里直接求导证明，已独立确定其值。

## 69.4 两个节点与单纯形退化

取形状 $\boldsymbol\beta=(2,1)$、节点 $a,b>0$，其中 $a\ne b$，则节点列表为 $(a,a,b)$，总形状 $N=3$、$m=2$。对 $q=1$ 使用 $H(x)=x\log x$（其二阶导数为 $1/x$）。由差商递推与合流一阶值 $H[a,a]=H'(a)$，

$$
\begin{aligned}
F_{(2,1),1}(a,b)
&=2\,H[a,a,b]\\
&=\frac{2}{b-a}
\left(\frac{b\log b-a\log a}{b-a}-(1+\log a)\right)\\
&=\frac{2[b\log(b/a)-(b-a)]}{(b-a)^2}.
\end{aligned}
$$

它也可由 Beta$(2,1)$ 随机权重 $U$ 的密度 $2u$ 直接积分 $\int_0^1 2u/[au+b(1-u)]\,du$ 核对。

当 $b\to a$ 时，虽然显式分母趋零，但 Hermite–Genocchi 公式连续，并给极限 $1/a$。若写 $\delta=(b-a)/a$，原式化为

$$
F_{(2,1),1}(a,b)
=\frac2a\frac{(1+\delta)\log(1+\delta)-\delta}{\delta^2}.
$$

其中分子为 $\delta^2/2+O(\delta^3)$，故接近相等节点时使用对数级数可避开直接减法的主要相消。对全部节点相等 $x_i=a$，一般公式直接给 $F=a^{-q}$，无需应用含消失分母的式子。

## 69.5 习题

<div data-mb-exercise="ch69-ex01">

证明正整数形状 Dirichlet 分布可由均匀单纯形权重分组得到；由上一章公式推导 $F_{\boldsymbol\beta,q}=m!H[y_1,\ldots,y_N]$，说明原函数选择无关。

</div>

<div data-mb-exercise="ch69-ex02">

验证一般实指数 $q\notin\{1,\ldots,m\}$ 的幂原函数公式，并对 $q=-1$ 用齐次对称多项式核查 $\mathbb E\sum_iU_ix_i$ 的值。

</div>

<div data-mb-exercise="ch69-ex03">

证明指标 $q=k\in\{1,\ldots,m\}$ 时对数原函数的导数公式；解释为何不能直接把共振值代入一般幂公式。

</div>

<div data-mb-exercise="ch69-ex04">

取 $\boldsymbol\beta=(2,1),q=1$，从合流差商计算 $F$ 并用 Beta 密度独立验证；求 $b\to a$ 时的极限。

</div>

<div data-mb-exercise="ch69-ex05">

仍取 $\boldsymbol\beta=(2,1)$，对 $q=2$ 使用对数原函数计算显式公式，并直接积分核对；若全部节点均为 $a$，说明任意实指数的公式如何退化。

</div>

[本章习题解答](SOLUTIONS.md#第六十九章)
