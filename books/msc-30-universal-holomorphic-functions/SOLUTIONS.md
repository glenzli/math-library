# 习题解答

## 第一章　沿固定方向平移，能看见多少整函数

<div data-mb-solution="universal-01-geometric-cauchy-answer" data-mb-for="universal-01-geometric-cauchy">

**1.1** 在任一 $\overline D_r$（$0<r<1$）上，几何级数余项满足

$$
\left|\frac1{1-z}-p_N(z)\right|=\frac{|z|^{N+1}}{|1-z|}\le\frac{r^{N+1}}{1-r}.
$$

上界趋于零，所以在 $H(\mathbb D)$ 中紧开收敛于 $1/(1-z)$。若把同一批多项式视为 $H(\mathbb C)$ 中的元素，则在 $z=1$ 处有 $p_{N+1}(1)-p_N(1)=1$，故在包含此点的闭单位圆盘上一致范数差至少为一。这排除了紧开度量的 Cauchy 性质。

</div>

<div data-mb-solution="universal-01-endpoint-polynomial-answer" data-mb-for="universal-01-endpoint-polynomial">

**1.2** 当 $m=2$ 时，实积分 $\int_0^1t(1-t)\,dt=1/6$，取原函数得

$$
B_2(w)=6\left(\frac{w^2}{2}-\frac{w^3}{3}\right)=w^2(3-2w).
$$

因此 $1-B_2(w)=1-3w^2+2w^3=(1-w)^2(1+2w)$。两个因子说明 $B_2$ 在 $w=0$ 处二阶消失，$1-B_2$ 在 $w=1$ 处二阶消失。

</div>

<div data-mb-solution="universal-01-explicit-translated-errors-answer" data-mb-for="universal-01-explicit-translated-errors">

**1.3** 由引理 1.3 的构造，$P_n(z)=1+B_2(z/n)(z-n-1)$。当 $|z|\le1$、$n\ge2$ 时，

$$
|B_2(z/n)|\le 3/n^2+2/n^3\le4/n^2,
\qquad |z-n-1|\le n+2\le 2n.
$$

所以第一份误差不超过 $8/n$。对平移后的点，$P_n(z+n)-z=(1-B_2(1+z/n))(1-z)$。上题的分解或直接代入给出 $1-B_2(1+w)=B_2(-w)$。在 $|z|\le1$ 取 $w=z/n$，第一因子绝对值至多 $4/n^2$，第二因子至多 $2$。因此平移后的误差不超过 $8/n^2$。

</div>

<div data-mb-solution="universal-01-complex-step-conjugacy-answer" data-mb-for="universal-01-complex-step-conjugacy">

**1.4** $C_a$ 的逆映射是 $C_{1/a}$，两者连续。确实，$|z|\le r$ 时的 $f(az)$ 只使用 $|w|\le |a|r$ 上的函数值，逆映射的估计同理。对所有 $z$，

$$
(C_aT_af)(z)=f(az+a)=(T_1C_af)(z).
$$

因而 $C_a T_a^n f=T_1^nC_a f$ 对所有 $n$ 成立。$C_a$ 和其逆都保持紧开收敛，又将整函数目标族双射到自身。于是对每个目标能否选严格递增的平移逼近子列，在这两个表示下等价。若已知步长一的万有函数 $g$，取 $f=C_{1/a}g$ 即得到步长 $a$ 的万有函数。

</div>

<div data-mb-solution="universal-01-periodic-obstruction-answer" data-mb-for="universal-01-periodic-obstruction">

**1.5** 当 $n=sq+j$ 且 $0\le j<s$ 时，由周期关系迭代可得 $T_a^n f=T_a^j f$，所以轨道至多有 $s$ 项。具体地，令实常数 $c=1+\max_{0\le j<s}|f(ja)|$。则每个轨道点在零点的取值 $f(na)$ 满足 $|f(na)-c|\ge1$。因此常函数 $g\equiv c$ 的开邻域 $\{h:|h(0)-c|<1/2\}$ 与整个轨道不交，故轨道不能逼近任意整函数。

</div>

## 第二章　Taylor 部分和到了圆盘外还能做什么

<div data-mb-solution="universal-02-rational-corridor-answer" data-mb-for="universal-02-rational-corridor">

**2.1** 取 $V=\{z:|z-3/2|<2\}$。它包含零点，且包含 $z=13/4$，因 $|13/4-3/2|=7/4<2$，所以同时与 $\mathbb D$、$\{|z|>3\}$ 相交。对 $z\in K$，有 $7/4\le|z|\le9/4$，并且 $|z-3/2|\ge7/2-1/4=13/4>2$。所以 $K$ 位于闭圆环 $1\le |z|\le3$ 且避开 $V$，由此 $K\subseteq K_{3,V}$。补集 $\mathbb D\cup V\cup\{|z|>3\}$ 是三个连通开集的并，$V$ 与另外两个均有交，所以整体连通。

</div>

<div data-mb-solution="universal-02-taylor-continuity-bound-answer" data-mb-for="universal-02-taylor-continuity-bound">

**2.2** 在 $|z|=1/2$ 上应用 Cauchy 系数估计，得 $|a_k(f)-a_k(g)|\le2^k\|f-g\|_{\overline D_{1/2}}$。再用 $|z^k|\le2^k$（$|z|\le2$），求和给出

$$
\|S_n(f)-S_n(g)\|_{\overline D_2}
\le \left(\sum_{k=0}^n4^k\right)\|f-g\|_{\overline D_{1/2}}
=\frac{4^{n+1}-1}{3}\|f-g\|_{\overline D_{1/2}}.
$$

因此可取 $C_n=(4^{n+1}-1)/3$。该估计针对固定次数，常数随次数增长。

</div>

<div data-mb-solution="universal-02-three-samples-answer" data-mb-for="universal-02-three-samples">

**2.3** 这三个点互异，均在单位盘外（其中两个在边界上）。它们的补集连通，因为可把穿过这些点的直线段用小弧改道。一个满足指定值的多项式是

$$
q(z)=\frac{(z-1)(z-i)}{(2-1)(2-i)}+2\frac{(z-1)(z-2)}{(i-1)(i-2)}.
$$

代入三点得到 $q(1)=0$、$q(2)=1$、$q(i)=2$。定理 2.2 对 $q|_K$ 给出一致逼近的同一子列，因而三个极限同时成立。整个 Taylor 部分和序列在 $\overline D_{1/2}\subset\mathbb D$ 上一致趋于 $f$，故所选子列同样如此。

</div>

<div data-mb-solution="universal-02-radius-one-answer" data-mb-for="universal-02-radius-one">

**2.4** 因 $f\in H(\mathbb D)$，Taylor 级数的收敛半径至少为 $1$。若半径 $R>1$，选 $1<|\zeta|<R$。在单点 $K=\{\zeta\}$ 上，定理 2.2 分别对常值 $0$ 和 $1$ 给出两列逼近，于是同一数列 $S_n(f)(\zeta)$ 有分别趋于 $0$ 和 $1$ 的子列。但 $|\zeta|<R$ 使整个数列收敛，故不可能有两个不同的子列极限。矛盾说明 $R=1$。

</div>

<div data-mb-solution="universal-02-polynomial-perturbation-answer" data-mb-for="universal-02-polynomial-perturbation">

**2.5** 假设 $f$ 有万有性质。给定允许的 $K$ 和 $g\in A(K)$，函数 $g-p|_K$ 同样属于 $A(K)$。取子列 $S_{n_j}(f)$ 在 $K$ 上一致趋于 $g-p|_K$。当 $n_j$ 足够大时，$S_{n_j}(p)=p$，所以 $S_{n_j}(f+p)=S_{n_j}(f)+p$ 在 $K$ 上一致趋于 $g$。于是 $f+p$ 也具有万有性质。若已知 $f+p$ 有万有性质，把上述论证用于函数 $f+p$ 和多项式 $-p$，就得回 $f$ 的万有性质。

</div>
