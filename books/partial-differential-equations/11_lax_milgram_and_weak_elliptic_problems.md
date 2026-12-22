# 第十一章　Lax–Milgram 定理与高维椭圆弱解

第六章把一维 Poisson 方程写成能量空间里的内积，便能用 Hilbert 空间的 Riesz 表示得到弱解。到了高维，系数可能随位置变动，甚至不对称，方程左边往往不再是内积。仍然够用的条件是：双线性型对两个变量都有上界，并在两变量相同时从下方控制能量范数。

本章先在实 Hilbert 空间中证明这个事实，再应用于可测系数的椭圆方程。非零边界只在上一章已建立迹的立方体上处理，并且要求边界值确实有一个 $H^1$ 提升。

## 11.1 不对称时，仍能求解双线性方程

**定理 11.1（Lax–Milgram 定理，实 Hilbert 空间）。** 设 $V$ 为实 Hilbert 空间，$a:V\times V\to\mathbb R$ 为双线性型。假设有有限的 $M\ge0$ 和 $\alpha>0$，使对所有 $u,v\in V$，
$$
|a(u,v)|\le M\|u\|_V\|v\|_V,\qquad
a(v,v)\ge\alpha\|v\|_V^2 .
$$
后一条件称为强制性。则给定任意有界线性泛函 $F:V\to\mathbb R$，存在唯一的 $u\in V$ 使
$$
a(u,v)=F(v)\qquad(v\in V),
\qquad
\|u\|_V\le \alpha^{-1}\|F\|_{V^*}.
$$
这里 $\|F\|_{V^*}=\sup_{\|v\|_V\le1}|F(v)|$。不要求 $a(u,v)=a(v,u)$。

**证明。** 用到的 Hilbert 空间输入只有 Riesz 表示与闭子空间的正交分解，分别见《泛函分析》第六章定理 6.2 和第五章定理 5.8。对固定 $u$，$v\mapsto a(u,v)$ 是有界线性泛函，故由 Riesz 表示，存在唯一 $\mathsf Au\in V$ 使
$$
(\mathsf Au,v)_V=a(u,v)\qquad(v\in V).
$$
由双线性和表示的唯一性，$\mathsf A$ 线性；上界给出 $\|\mathsf Au\|_V\le M\|u\|_V$。强制性与 Cauchy–Schwarz 又给出
$$
\alpha\|u\|_V^2\le(\mathsf Au,u)_V\le\|\mathsf Au\|_V\|u\|_V,
$$
于是 $\|\mathsf Au\|_V\ge\alpha\|u\|_V$（$u=0$ 时也成立）。因此 $\mathsf A$ 单射，且像空间闭：若 $\mathsf Au_n$ 收敛，下界使 $u_n$ 为 Cauchy 列，取其极限后由 $\mathsf A$ 的连续性知像的极限仍在像中。

若 $w$ 与整个像空间正交，则特别有 $(\mathsf Aw,w)_V=0$，而强制性迫使 $w=0$。像空间闭且正交补只含零，故正交分解给出 $\mathsf A(V)=V$。再由 Riesz 表示取 $b\in V$ 使 $F(v)=(b,v)_V$、$\|b\|_V=\|F\|_{V^*}$，求解 $\mathsf Au=b$，由单射和满射知解存在且唯一。上述下界给出所需估计。

这个证明把两个作用分开了：下界一方面给出单射和闭像，另一方面借助正交补排除了像遗漏的方向。单凭「每个非零 $v$ 都有 $a(v,v)>0$」，而没有同一个正的 $\alpha$，并不能完成这两步。

## 11.2 可测系数、零边界与能量估计

设 $\Omega$ 是 $\mathbb R^d$ 的有界非空开集。选 $a_0<b_0$ 使 $\Omega\subseteq\{a_0<x_1<b_0\}$，记 $\ell=b_0-a_0$。取 $V=H_0^1(\Omega)$，赋内积 $(u,v)_V=\int_\Omega\nabla u\cdot\nabla v$。由[第九章](09_sobolev_and_poincare_inequalities.md)定理 9.2，
$$
\|v\|_2\le\ell\|\nabla v\|_2\qquad(v\in V).
$$
所以 $\|v\|_V=\|\nabla v\|_2$ 是范数，与完整的 $H^1$ 范数等价；$V$ 在 $H^1$ 内闭，因此在这一内积下仍完备。

**定理 11.2（有界可测系数下的弱 Dirichlet 解）。** 设 $A:\Omega\to\mathbb R^{d\times d}$ 可测，存在 $\Lambda<\infty$ 和 $\alpha>0$，使对几乎每个 $x\in\Omega$，都有
$$
\|A(x)\|_{\mathrm{op}}\le\Lambda,\qquad
\xi\cdot A(x)\xi\ge\alpha|\xi|^2\quad\text{对每个 }\xi\in\mathbb R^d.
$$
又设 $c\in L^\infty(\Omega)$ 实值，$c\ge0$ 几乎处处；$f\in L^2(\Omega)$，$G\in L^2(\Omega;\mathbb R^d)$。则存在唯一 $u\in V$，满足
$$
\int_\Omega A\nabla u\cdot\nabla v+\int_\Omega c u v
=\int_\Omega f v+\int_\Omega G\cdot\nabla v
\qquad(v\in V).
$$
称 $u$ 为 $-\operatorname{div}(A\nabla u)+cu=f-\operatorname{div}G$ 的零 Dirichlet 弱解。这里等式的含义是所写的积分恒等式，不要求对 $A$ 作经典微分，也不预设 $u$ 有二阶导数。解满足
$$
\|\nabla u\|_2\le\frac{\ell\|f\|_2+\|G\|_2}{\alpha},\qquad
\|u\|_2\le\frac{\ell(\ell\|f\|_2+\|G\|_2)}{\alpha}.
$$

**证明。** 以左端定义 $a(u,v)$、右端定义 $F(v)$。由系数上界、Cauchy–Schwarz 和 Poincaré 不等式，
$$
|a(u,v)|\le(\Lambda+\ell^2\|c\|_\infty)\|u\|_V\|v\|_V,\qquad
|F(v)|\le(\ell\|f\|_2+\|G\|_2)\|v\|_V.
$$
由椭圆性和 $c\ge0$，$a(v,v)\ge\alpha\|v\|_V^2$。于是定理 11.1 给出存在性、唯一性和第一条估计，第二条由 Poincaré 不等式得出。若先对紧支撑光滑 $v$ 写出该等式，左端和右端对 $v$ 都连续，由 $H_0^1$ 的定义，等式可延伸到所有 $v\in V$。

**例 11.3（变系数也能直接核对）。** 在 $Q=(0,1)^2$ 上设 $A(x,y)=\operatorname{diag}(1+x,1)$、$c=0$、$G=0$。取
$$
u(x,y)=x(1-x)y(1-y),\qquad
f(x,y)=(1+4x)y(1-y)+2x(1-x).
$$
$A$ 的算子范数不超过 $2$，椭圆常数可取 $1$。函数 $u$ 在四面都取值零，故由[第十章](10_traces_and_compactness_on_the_cube.md)推论 10.3 在 $H_0^1(Q)$ 内。直接计算
$$
-\partial_x\big((1+x)\partial_xu\big)=(1+4x)y(1-y),\qquad
-\partial_y^2u=2x(1-x).
$$
所以它满足经典方程；积分分部给出针对紧支撑测试函数的弱方程，再按定理 11.2 的论证扩展到 $V$。存在唯一性表明这就是该右端对应的弱解。

## 11.3 非零迹先减去一个已知的提升

**推论 11.4（立方体上给定可提升边值的弱解）。** 令 $\Omega=Q=(0,1)^d$（$d\ge2$），$A,c,f,G$ 满足定理 11.2 的假设。给定 $w\in H^1(Q)$，把边值指定为 $\gamma w$。则存在唯一 $u\in H^1(Q)$，满足 $\gamma u=\gamma w$，并对所有 $v\in H_0^1(Q)$ 满足定理 11.2 的积分等式。解只依赖于 $\gamma w$，不依赖于所选提升 $w$，且
$$
\|\nabla(u-w)\|_2\le
\frac{\|f\|_2+\|G\|_2+\Lambda\|\nabla w\|_2+\|c\|_\infty\|w\|_2}{\alpha}.
$$

**证明。** 迹的核正是 $V=H_0^1(Q)$，故写 $u=w+z$ 等价于在 $V$ 中求 $z$。用与上节相同的积分公式定义 $a(w,v)$；它有意义，因为 $w\in H^1(Q)$、系数有界，且
$$
|a(w,v)|\le
\bigl(\Lambda\|\nabla w\|_2+\|c\|_\infty\|w\|_2\bigr)\|v\|_V,
$$
这里立方体的 Poincaré 宽度取为 $1$。减去 $a(w,v)$ 后，在 $V$ 中求 $a(z,v)=F(v)-a(w,v)$。定理 11.1 可用，并给出所列估计。若有两个同迹的解，不管它们由哪个提升构造，差都在 $V$ 中，且在齐次弱方程中，故由唯一性它们相等。

这个结论从一个已经给定的 $H^1$ 提升出发，不断言每个 $L^2(\partial Q)$ 边值都有这样的提升。

## 11.4 能量最小化还需要对称性

**命题 11.5（对称情形的最小化）。** 沿用定理 11.2 或推论 11.4 的情形，零边界时取 $w=0$。若 $A(x)$ 几乎处处对称，则在允许的函数集合 $w+H_0^1(\Omega)$ 上，弱解是
$$
J(v)=\frac12\,a(v,v)-F(v)
$$
的唯一最小元。这里 $a,F$ 由同一积分公式作用在 $H^1$ 的输入上。

**证明。** 若 $u$ 是弱解，任取 $h\in H_0^1(\Omega)$。展开 $J(u+h)$，对称性使两个交叉项相同，且弱方程 $a(u,h)=F(h)$ 使一次项消去。因此
$$
J(u+h)-J(u)=\tfrac12 a(h,h)\ge\tfrac\alpha2\|\nabla h\|_2^2.
$$
若 $h\ne0$，Poincaré 不等式保证梯度范数严格为正，所以是唯一最小元。反之，若 $u$ 是最小元，则对任意这样的 $h$，实参数函数 $s\mapsto J(u+sh)$ 在 $s=0$ 处导数为零。用对称性展开得 $a(u,h)=F(h)$，即弱方程。

若 $a$ 不对称，$a(v,v)$ 只记录其对称部分，所以上述能量的最小化不一定求出原弱解。例如在 $\mathbb R^2$ 中令 $a(u,v)=(Au)\cdot v$，其中
$$
A=\begin{pmatrix}1&-1\\1&1\end{pmatrix},\qquad F(v)=v_1 .
$$
强制性仍成立，因为 $a(v,v)=|v|^2$。双线性方程给出 $u=(1/2,-1/2)$，而 $J(v)=|v|^2/2-v_1$ 的唯一最小元是 $(1,0)$。因此能量解释需要对称性，Lax–Milgram 则不需要。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1（严格为正，不等于有统一下界）。** 在实 Hilbert 空间 $\ell^2(\mathbb N)$ 上令
$$
a(u,v)=\sum_{n\ge1}\frac{u_n v_n}{n},\qquad
F(v)=\sum_{n\ge1}\frac{v_n}{n}.
$$
证明 $a,F$ 有界，且 $a(u,u)>0$ 对每个非零 $u$ 成立，但方程 $a(u,v)=F(v)$ 对所有 $v$ 成立的解不存在。指出强制性在哪里失效。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2（零阶项可以有一点负值吗）。** 沿用定理 11.2，允许 $c$ 为任意实值有界函数，记 $c^-=\max\{-c,0\}$。证明若 $\ell^2\|c^-\|_\infty<\alpha$，存在唯一性仍成立，并写出修改后的梯度估计。再在区间 $(0,1)$ 上用一个常负系数 $c$ 给出零右端却不唯一的例子。这里不要求判定前述充分条件的最佳阈值。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3（系数与载荷改变后，解会变多少）。** 两组系数和载荷 $(A,c,f,G)$、$(\widetilde A,\widetilde c,\widetilde f,\widetilde G)$ 在同一域上均满足定理 11.2，解分别为 $u,\widetilde u$。证明
$$
\begin{aligned}
\alpha\|\nabla(u-\widetilde u)\|_2
\le {}&\ell\|f-\widetilde f\|_2+\|G-\widetilde G\|_2\\
 &+\big(\|A-\widetilde A\|_\infty+
 \ell^2\|c-\widetilde c\|_\infty\big)\|\nabla\widetilde u\|_2,
\end{aligned}
$$
其中 $\alpha$ 是第一组的椭圆常数，矩阵的 $L^\infty$ 范数用点态算子范数定义。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4（改提升而不改边值）。** 在 $Q=(0,1)^d$ 上取 $A(x)=\operatorname{diag}(1+x_1,1,\ldots,1)$、$f=-1$、$c=0$、$G=0$，指定边值为 $\gamma(x\mapsto x_1)$。求弱解。若把提升从 $w(x)=x_1$ 换成 $\widetilde w(x)=x_1+\prod_{j=1}^d x_j(1-x_j)$，求减去新提升后零迹问题的解，并核对所得 $u$ 不变。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5（反对称部分不进能量，却能进方程）。** 在 $Q=(0,1)^2$ 上取
$$
A(x,y)=\begin{pmatrix}1&-x\\x&1\end{pmatrix},\qquad
w(x,y)=\sin(\pi x)\sin(\pi y),\qquad
f=-\Delta w+\partial_y w ,
$$
并取 $c=0$、$G=0$ 和零迹。证明 $A$ 满足定理 11.2 的假设，且相应弱解为 $w$。再证明 $w$ 不是 $J(v)=\tfrac12a(v,v)-\int_Q f v$ 在 $H_0^1(Q)$ 中的最小元。

</div>
