# 第十一章　紧支撑方程与 Hartogs 延拓

第五章填掉的缺口是由两个圆盘方向拼出的特殊形状，因此可以在一族现成圆周上直接积分。若把缺口换成任意紧集，边界甚至没有规则形状，就不能沿着它写一条这样的积分公式。这里走反方向：先用截断故意造一个定义到缺口里的光滑函数，再把截断产生的反全纯导数解掉。真正关键的不只是有解，而是解不能在无穷远留下尾巴。至少两个复坐标时，兼容条件让一维积分得到的尾部在一个开集恰为零；恒等原理再把这个零区域扩大，最终保证校正没有破坏原函数。

## 11.1 第二个变量怎样消除积分尾部

设 $n\ge2$，$\alpha=\sum_{j=1}^n a_j\,d\bar z_j$ 是 $\mathbb C^n$ 上光滑紧支撑的 $(0,1)$-形式，且 $\bar\partial\alpha=0$。取足够大的 $R$，使 $\operatorname{supp}\alpha$ 在半径 $R$ 的开球内。用第十章的一维算子定义
$$
u(z)=\frac1\pi\int_{\mathbb C}
\frac{a_1(\zeta,z_2,\ldots,z_n)}{z_1-\zeta}\,dA(\zeta).
\tag{11.1}
$$

**定理 11.1（紧支撑解）。** (11.1) 给出唯一的光滑紧支撑函数 $u$，满足 $\bar\partial u=\alpha$。

**证明。** 光滑性和 $\partial_{\bar z_1}u=a_1$ 由引理 10.1。对 $j>1$ 可以把参数偏导带入积分；闭条件给出 $\partial_{\bar z_j}a_1=\partial_{\bar\zeta}a_j$，再用 (10.2) 的另一半得
$$
\partial_{\bar z_j}u
=T_1(\partial_{\bar z_j}a_1)
=T_1(\partial_{\bar\zeta}a_j)=a_j .
$$
因此 $u$ 在连通开集 $\{\|z\|>R\}$ 上全纯。更强的是，在开集 $\{|z_2|>R\}$ 上，整个被积函数恒为零，而不只是随 $|z_1|$ 变大衰减。故 $u$ 在球外由恒等定理恒为零，支撑紧。两份紧支撑解之差是整空间全纯函数，在非空开集为零，因此恒为零。证毕。

证明没有说 $u$ 的支撑必须等于 $\alpha$ 的支撑；在被支撑集围住的有界区域中，校正仍可非零。关键是 $u$ 在无穷远那个区域消失。可对照 [Jiří Lebl 的多复变讲义，第 4.3 节](https://math.okstate.edu/people/lebl/scv-s14/scv.pdf#page=94)。

## 11.2 在截断之外认出原函数

**定理 11.2（穿过紧缺口的 Hartogs 延拓）。** 设 $\Omega\subset\mathbb C^n$ 为连通开集，$n\ge2$，$K\subset\Omega$ 为紧集，且 $\Omega\setminus K$ 连通并非空。任意 $f\in\mathcal O(\Omega\setminus K)$ 唯一延拓为 $\Omega$ 上的全纯函数。

**证明。** $K$ 为空时无需构造。否则取 $\chi\in C_c^\infty(\Omega)$，在 $K$ 的一个邻域恒为一。令 $v=(1-\chi)f$ 在 $\Omega\setminus K$ 上定义，并在 $K$ 处补零；因为它已在 $K$ 的整个邻域上为零，故 $v$ 光滑。$\bar\partial v$ 在 $\operatorname{supp}\chi$ 外为零，紧支撑在 $\Omega$ 内。把它补零到整空间得光滑 $(0,1)$-形式 $\alpha$，闭性来自 $\bar\partial^2v=0$，在 $\Omega$ 边缘附近也因支撑严格在内部而没有接缝项。应用定理 11.1 得紧支撑 $u$。故 $F=v-u$ 在 $\Omega$ 上全纯。

现在必须找 $\Omega\setminus K$ 内的一个开集，在这里同时有 $\chi=0$ 和 $u=0$。设 $m=\max\{\operatorname{Re}z_1:z\in\operatorname{supp}\chi\}$，取实现最大值的点 $p$。半空间 $H=\{\operatorname{Re}z_1>m\}$ 与支撑不交，故 $u$ 在 $H$ 上全纯；紧支撑使它在 $H$ 的某个开集上为零，再由 $H$ 连通知它在整个 $H$ 上为零。$\Omega$ 开且含 $p$，所以从 $p$ 略向第一实坐标正方向移便落在非空的开集 $\Omega\cap H$。那里 $v=f$ 与 $u=0$ 同时成立，故 $F=f$。由 $\Omega\setminus K$ 连通，恒等原理使等式延伸到整个原定义域。若有两份延拓，它们在非空开集 $\Omega\setminus K$ 相等，故在连通的 $\Omega$ 上相等。证毕。

这里没有要求 $\Omega$ 有界，没有给 $f$ 加有界性条件，也没有要求 $K$ 的边界光滑。若去掉补集连通，$F$ 只保证在已经认出原函数的连通分支上和它相等，不能擅自粘另一个分支的数据。

## 11.3 一维为何不同

在 $\mathbb C$ 上即便 $g$ 光滑紧支撑，也可能不存在紧支撑解 $\partial_{\bar z}u=g$。事实上，若有这样的 $u$，沿全平面先对 $x$、再对 $y$ 积分，紧支撑使两种全导数的积分都为零，故 $\int g\,dA=0$。取一个积分非零的光滑隆起函数就违反这一必要条件。另一方面，一变量删掉一个点后仍然连通，但 $1/z$ 无法延拓到圆盘中心。两者都说明不能仅靠截断和一条一维方程就填补任意缺口。

**例题 11.3（穿过大块而不是一个点）。** 设 $0<r<R$，函数在 $\{r<\|z\|<R\}\subset\mathbb C^n$ 全纯，$n\ge2$。取 $\Omega=\{\|z\|<R\}$，$K=\{\|z\|\le r\}$。补集可由径向线段和球面路径连通，定理 11.2 给在整个半径 $R$ 球上的唯一全纯延拓，包括半径 $r$ 的边缘。没有需要逐点指定的边界值。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 取 $\psi\in C_c^\infty(\mathbb C^n)$，$n\ge2$，且 $\psi=1$ 在原点邻域。令 $\alpha=\bar\partial\psi$，求定理 11.1 的解，并说明为什么它的支撑可以严格大于 $\operatorname{supp}\alpha$。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在一变量中设 $g\in C_c^\infty(\mathbb C)$。证明存在紧支撑的光滑解 $\partial_{\bar z}u=g$，当且仅当 $\int\zeta^\ell g(\zeta)\,dA(\zeta)=0$ 对所有整数 $\ell\ge0$ 成立。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 在定理 11.1 的假设下，对每份固定的 $z'=(z_2,\ldots,z_n)$，证明 $a_1(\cdot,z')$ 的所有一维矩都会消失。要求不用定理 11.1 的紧支撑结论，而从闭条件直接推出。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 在半径三的开球内删掉闭壳 $K=\{1\le\|z\|\le2\}$，在两个剩余部分分别取 $f=0$ 和 $f=1$。证明 $f$ 全纯但无法延拓，并指出它没有满足定理的哪个条件。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 证明在 $n\ge2$ 的复开集上，一个标量全纯函数不可能有孤立零点。为什么这不排除多个全纯函数有孤立公共零点？

</div>
