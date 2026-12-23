# 第二十一章　提高到素数级以后，为什么要看两个尖点

一个全模群的模形式只需在无穷远检查 Fourier 展开：所有有理边界点在同一条轨道上。把变换群缩小后，原先互换的边界点可能不再能互换；即使都能形成尖点，周期也不一定相同。素数级已经把这两件事分得很清楚：恰有两个尖点，一个周期为一，另一个周期为这个素数。

## 21.1　左陪集直接由底行分类

固定素数 $p$，记 $\Gamma=\mathrm{SL}_2(\mathbb Z)$，并令
$$
\Gamma_0(p)=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma:\ c\equiv0\pmod p\right\}.
$$
用[第十七章](17_modular_fundamental_domain_and_elliptic_stabilizers.md)的变换 $S:z\mapsto-1/z$ 与 $T:z\mapsto z+1$，也用同一字母表示其标准整数矩阵。矩阵的底行模 $p$ 不会两项都为零，因为行列式为一。

**命题 21.1。** $\Gamma_0(p)\backslash\Gamma$ 有 $p+1$ 个元素，可取 $I$ 与 $ST^j$（$0\le j<p$）为代表。

**证明。** 矩阵左乘 $\Gamma_0(p)$ 的元素时，其底行模 $p$ 只乘以一个非零标量。因此每个左陪集确定 $\mathbf P^1(\mathbf F_p)$ 中一个点。反过来，若 $\gamma,\eta$ 的底行 $(c,d),(c',d')$ 模 $p$ 成比例，则 $\gamma\eta^{-1}$ 的左下元 $cd'-dc'$ 可被 $p$ 整除，故两者同属一个左陪集。最后，$I$ 的底行点为 $[0:1]$，而 $ST^j$ 的底行点为 $[1:j]$，恰把所有点取遍。

所以由这些矩阵把全模群的基本域搬动 $p+1$ 次，就给出 $\Gamma_0(p)$ 的一个基本域（仍按通常方式处理边界配对）。这里左陪集的方向很重要：若 $\gamma=\gamma_0\eta$ 且 $\gamma_0\in\Gamma_0(p)$，则 $\gamma\mathcal F$ 在小群下与 $\eta\mathcal F$ 是同一份。

## 21.2　约分后的分母决定尖点轨道

**定义 21.2。** 这里的尖点是 $\Gamma_0(p)$ 在 $\mathbb P^1(\mathbb Q)$ 上的一条轨道。以互素整数列 $(a,c)^{\mathsf T}$ 表示有理点 $a/c$，并允许 $(1,0)^{\mathsf T}$ 表示 $\infty$，整体反号不改有理点。

**定理 21.3（素数级的两个尖点）。** $\Gamma_0(p)$ 的尖点只有 $\infty$ 和 $0$ 两类。$a/c$ 属于 $\infty$ 类当且仅当 $p\mid c$。

**证明。** 对 $\gamma=\begin{pmatrix}u&v\\pw&d\end{pmatrix}\in\Gamma_0(p)$，作用后的分母是 $pwa+dc$。因 $ud\equiv1\pmod p$，它模 $p$ 消失与 $c$ 模 $p$ 消失等价。$\gamma$ 的逆是整数矩阵，故像列仍互素，不会出现“再约一次分母”改变这一判据。于是 $\infty$ 与 $0$ 不等价。

若 $p\mid c$，取整数 $b,d$ 使 $ad-bc=1$，则首列为 $(a,c)^{\mathsf T}$ 的该矩阵属于 $\Gamma_0(p)$，把 $\infty$ 送到 $a/c$。若 $p\nmid c$，因为 $\gcd(c,pa)=1$，存在整数 $u,w$ 使 $uc-pa w=1$；矩阵 $\begin{pmatrix}u&a\\pw&c\end{pmatrix}$ 属于 $\Gamma_0(p)$，它把 $0$ 送到 $a/c$。两种情况取遍所有有理点。

例如 $p=5$ 时，$2/5$ 属于 $\infty$ 类，$3/7$ 属于 $0$ 类。它们的分母都不是零；真正需要看的，是约分过的分母是否含这个级别的素数。

## 21.3　尖点坐标如何知道自己的周期

给有理点 $r=a/c$，取 $\sigma\in\Gamma$ 使 $\sigma\infty=r$，以互素列 $(a,c)^{\mathsf T}$ 为它的首列。其尖点宽度 $h_r$ 是满足 $\sigma T^h\sigma^{-1}\in\Gamma_0(p)$ 的最小正整数 $h$。直接乘矩阵得到
$$
\sigma T^h\sigma^{-1}
=\begin{pmatrix}1-ach&a^2h\\-c^2h&1+ach\end{pmatrix}.
\tag{21.1}
$$
所以 $h_r=1$ 若 $p\mid c$，$h_r=p$ 若 $p\nmid c$。尤其 $\infty$ 处可取 $\sigma=I$，而 $0$ 处可取 $\sigma=S$。

[第九章](09_modular_weight_and_cusp_coordinate.md)的尖点坐标由周期一变成
$$
q_r=\exp(2\pi iz/h_r).
$$
这里的 $z$ 在把 $r$ 搬回 $\infty$ 后的坐标中量度。它确实描述足够高的邻域：若某个 $\sigma^{-1}\gamma\sigma$ 的左下元 $c_0\ne0$，对 $\Im z=y>1$ 有 $\Im((\sigma^{-1}\gamma\sigma)z)\le1/y<1$，不能把两个足够高的点彼此识别。故高处的识别只有整数平移，最小周期就是 $h_r$。若更换 $\sigma$ 但不更换尖点轨道，新的矩阵可写为 $\gamma\sigma(\pm T^a)$，其中 $\gamma\in\Gamma_0(p)$、$a\in\mathbb Z$；因为左去掉前两个因子后必固定 $\infty$。所以同一轨道的坐标至多乘一个 $h_r$ 次单位根，消失阶不变。

设 $k$ 是非负偶整数。一个 $\Gamma_0(p)$ 的权 $k$ 模形式，是上半平面上的全纯函数 $f$，满足 [第十三章](13_hecke_operators_and_coefficients.md)的 $f|_k\gamma=f$（$\gamma\in\Gamma_0(p)$），并且 $f|_k\sigma$ 在 $q_r=0$ 全纯。若两类尖点的常数项都为零，称它为尖点形式。实际只需检查
$$
f(z)\quad\text{在 }q=e^{2\pi iz}\text{ 的展开},\qquad
(f|_k S)(z)\quad\text{在 }q_0=e^{2\pi iz/p}\text{ 的展开}.
$$
两个坐标中的“一重零”都指相应展开的首个非零幂次为一，不是误把第二个坐标也当成 $e^{2\pi iz}$。这正是[下一章](22_prime_level_oldforms_and_up.md)判断旧形式与 $U_p$ 仍保持尖点条件时要用的两次检查。

对照资料：[William Stein，Modular Forms of Any Level](https://wstein.org/books/modform/modform/modform.html)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 取 $p=5$。分别找出 $\Gamma_0(5)$ 中把 $\infty$ 送到 $2/5$、把 $0$ 送到 $3/7$ 的显式矩阵，并给出这两个有理点所属尖点的宽度。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 取 $p=3$，用底行模三判断 $\begin{pmatrix}2&1\\5&3\end{pmatrix}$ 与 $\begin{pmatrix}1&1\\1&2\end{pmatrix}$ 落在哪两个左陪集。用一次左乘等价的矩阵计算核对每个判断。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 对尖点 $5/14$ 与 $4/9$，取 $p=7$。不必求出 $\sigma$ 的第二列，直接从共轭矩阵的左下元算宽度，并解释宽度为什么没有用到第二列。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 令 $r$ 的宽度为 $h_r$，且 $(f|_k\sigma)(z)=\sum_{n\ge m}b_n q_r^n$，$b_m\ne0$。把 $\sigma$ 换成 $\sigma T^a$ 后，新系数是什么？为什么 $m=0$ 或 $m>0$ 的区分不变？

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 对命题 21.1 的左陪集代表，写出右乘 $T$ 的全部轨道。说明这两条轨道的长度怎样分别读出两个尖点的宽度。

</div>
