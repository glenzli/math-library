# 第三十三章　Poincaré 级数怎样表示尖点形式的系数泛函

给定一个尖点形式，用圆周积分可以读出某一项 Fourier 系数；给定 Petersson 内积，又可以问这个系数在尖点空间里对应哪一个向量。本章从一个单独的指数项出发，把它沿模群的轨道加起来，构造出所需的向量。计算中要分清两件事：为了定义级数，只需控制分母衰减；为了把内积的一整片基本域展开成长条，还要证明长条下端的绝对可积性。常数正是在后一计算中确定的，故不是可以略去的归一化细节。

## 33.1　把一个局部 Fourier 项平均成整体形式

写 $\Gamma=SL_2(\mathbb Z)$，对 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ 和 $z=x+iy\in\mathbb H$，记 $j(\gamma,z)=cz+d$，$e(z)=\exp(2\pi iz)$。$\Gamma_\infty$ 为固定无限尖点的稳定子，包括平移矩阵及其负号，故 $\Gamma_\infty\backslash\mathbb H$ 可用宽为一的条带。固定偶数权 $k>2$，对正整数 $m$ 定义
$$
P_m(z)=\sum_{\gamma\in\Gamma_\infty\backslash\Gamma}
         j(\gamma,z)^{-k} e(m\gamma z).
$$
平移使 $e(mz)$ 不变，$-I$ 对偶数权不改符号，故每项与左陪集代表无关。取下排 $(c,d)$ 描述陪集时，是本原整数对模整体变号：相同下排行只相差左乘平移，本原性等价于可补成行列式一的整矩阵。于是可取唯一一项 $(0,1)$，余下各项以 $c\ge1$、$\gcd(c,d)=1$ 为标记。

**命题 33.1（收敛与尖点条件）。** $P_m$ 在上半平面的紧集上一致绝对收敛，且属于级别一的尖点空间 $S_k$。

**证明。** 因 $m>0$，$|e(m\gamma z)|\le1$。对 $c\ge1$ 可去掉互素限制，并用
$$
\sum_{d\in\mathbb Z} \bigl((d+cx)^2+(cy)^2\bigr)^{-k/2}
\le C_k\bigl((cy)^{-k}+(cy)^{1-k}\bigr).
$$
为看出这个界，将 $cx$ 模一平移回长度一的区间，先取离零最近的一个格点，再向两边逐点比较单调递减函数和同一函数的半轴积分。半轴积分由 $u=cy\,v$ 得 $(cy)^{1-k}$ 倍的常数。由于 $k>2$，再对 $c$ 求和收敛；在紧集上 $y$ 有正下界，遂得局部一致收敛与全纯性。又由 $j(\gamma\eta,z)=j(\gamma,\eta z)j(\eta,z)$ 和右乘 $\eta$ 置换左陪集，得到 $P_m(\eta z)=j(\eta,z)^k P_m(z)$。同一估计在 $y\ge1$ 时令余项为 $O(y^{1-k})$，而 $c=0$ 的一项为 $e(mz)$，也趋于零。由平移周期一，可写成穿孔 $q$ 圆盘上以 $q=e(z)$ 为坐标的全纯函数，且在 $q\to0$ 有界趋零，故在原点可去并取值零。级别一只有这个尖点（见[第十七章](17_modular_fundamental_domain_and_elliptic_stabilizers.md)），故得到尖点条件。$\square$

这个构造不保证每个 $P_m$ 都非零。如果某个权的尖点空间为零，上面那个显式的无穷和就恒等于零；单看恒等陪集的一项无法预测整个和。

## 33.2　展开积分，把基本域换成条带

设 $f\in S_k$，写 $f(z)=\sum_{n\ge1}a_n(f)e(nz)$，并用[第十九章的 Petersson 内积](19_petersson_inner_product_and_self_adjoint_hecke.md)，第一个变量线性：
$$
\langle f,g\rangle=\int_{\Gamma\backslash\mathbb H}f(z)\overline{g(z)}y^k\,\frac{dx\,dy}{y^2}.
$$

**定理 33.2（系数的内积代表）。** 对所有 $m\ge1$，
$$
\langle f,P_m\rangle=C_m\,a_m(f),\qquad
C_m=\frac{\Gamma(k-1)}{(4\pi m)^{k-1}}.
$$
因此 $\{P_m:m\ge1\}$ 的复线性张成就是 $S_k$。

**证明。** 记 $d\mu=dx\,dy/y^2$。每项积分令 $w=\gamma z$，用模性、$\operatorname{Im} w=y/|j(\gamma,z)|^2$ 及 $d\mu$ 不变性，得到新的被积函数 $f(w)\overline{e(mw)}(\operatorname{Im}w)^k$，积分域换为 $\gamma$ 送出的基本域。随 $\gamma$ 遍历左陪集，域的不交内部拼成 $\Gamma_\infty$ 的基本域（忽略零测边界），即条带 $0\le x<1,\ y>0$。

这一步的绝对可积性可直接在条带上检验。$y^{k/2}|f(z)|$ 由模性在 $\Gamma$ 作用下不变；它在级别一基本域上有界，因为紧部分连续，趋近无限尖点时 $f$ 由不含常数项的 Fourier 展开指数衰减。故在条带上也有同样的全局上界。取绝对值后的 Euclidean 被积函数至多为常数倍 $y^{k/2-2} e^{-2\pi m y}$，在 $y=0$ 可积因 $k>2$，在无穷处因 $m>0$ 也可积。所以换元、逐项积分和重新拼条带均合法。

对每个 $y>0$，先在 $x$ 方向积分，周期正交性只保留 $a_m(f) e^{-4\pi m y}$；再在 $y$ 方向积分 $y^{k-2}dy$。令 $t=4\pi m y$，得到所写的 Gamma 因子。如果 $f$ 对每个 $P_m$ 正交，那么每个 Fourier 系数为零，从而 $f=0$。而 $S_k$ 有限维（[第十八章](18_valence_formula_and_level_one_modular_forms.md)），所以零正交补意味着线性张成是全部空间。$\square$

**例 33.3（同一尖点直线，两份不同的系数探针）。** 权十二时 $S_{12}=\mathbb C\Delta$，其中 $\Delta=e(z)-24e(2z)+\cdots$。写 $P_m=\lambda_m\Delta$，因内积对第二变量共轭线性，$\overline{\lambda_m}\|\Delta\|^2=C_m a_m(\Delta)$。对 $m=1,2$，右侧实且第一个为正，故 $P_2/P_1=-24/2^{11}=-3/256$。这个比值既记录系数符号，也记录来自条带积分的次数幂，不能只由 $-24$ 读出。

本章只使用级别一、偶整数权及其唯一尖点。Poincaré 构造的更多例子可参见 [Princeton 的 Poincaré 级数讲义](https://web.math.princeton.edu/~charchan/learning/borcherds4.pdf)。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 把定义中的 $m$ 改为零。证明该和仍然收敛且变换律不变，但它不是尖点形式。解释其常数项的来源。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 在权十二，用 $\Delta=e(z)-24e(2z)+252e(3z)+\cdots$ 求 $P_3/P_1$。写出为什么内积约定在导出这个比时不能跳过复共轭。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 已知级别一的 $S_4=0$。证明每个权四的 $P_m$ 恒为零；解释为什么其恒等陪集的一项并不能推出 $P_m\ne0$。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 在权二十四，$S_{24}$ 有基 $U=\Delta E_4^3$ 和 $V=\Delta^2$，其中 $E_4$ 的常数项为一。只用它们的起始项和定理 33.2 证明 $P_1,P_2$ 是另一组基。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 证明 $a_m(P_m)$ 是非负实数，且仅当 $P_m=0$ 时等于零。再写出 $a_m(P_n)$ 与 $a_n(P_m)$ 之间包含 $C_m,C_n$ 的对称关系。

</div>

[查看本章习题解答](SOLUTIONS.md#第三十三章)
