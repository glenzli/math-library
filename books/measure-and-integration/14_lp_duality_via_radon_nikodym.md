# 第十四章　Lᵖ 空间的对偶与等距表示

设 $f$ 为区间 $(0,1)$ 上的可测函数，考虑积分泛函 $\int_0^1 f(t)w(t)\,\mathrm dt$。权重 $w$ 可能在端点附近无界，泛函的有界性取决于给 $f$ 所选的范数。例如 $w(t)=t^{-1/4}$ 的平方可积，故相应泛函在 $L^2$ 上有界；若改用 $L^{4/3}$ 范数，则可构造集中于 $0$ 附近的测试函数，得到无界性。

Hölder 不等式给出了积分泛函有界的充分条件。以下证明其逆命题：在 σ 有限测度空间上，每个有限指数 Lᵖ 空间的有界线性泛函均具有相应的积分表示。证明利用有限测度集的示性函数定义集合函数，再由 Radon–Nikodym 定理取得密度。

## 14.1 共轭指数与积分配对

设 $(X,\mathcal A,\mu)$ 为 $\sigma$ 有限测度空间，$\mathbb K$ 为 $\mathbb R$ 或 $\mathbb C$。沿用[第十一章](11_lp_norm_inequalities_and_completeness.md)的 $L^p(\mu;\mathbb K)$ 记号，函数按几乎处处相等取等价类。对 $1\le p<\infty$，令 $q$ 为共轭指数：$1<p<\infty$ 时 $q=p/(p-1)$，$p=1$ 时 $q=\infty$。$L^\infty$ 范数为本质上确界。

给定 $h\in L^q(\mu;\mathbb K)$，定义
$$
\Lambda_h(f)=\int_X fh\,\mathrm d\mu \qquad (f\in L^p(\mu;\mathbb K)).
$$
即使是复数情形，也使用 $fh$ 而不是 $f\overline h$，因而 $\Lambda_h$ 对 $f$ 线性，且 $h\mapsto\Lambda_h$ 也线性。若将权重写成 $\overline h$，改变相应的线性约定。按第十一章的 Hölder 不等式，$fh$ 可积，且 $|\Lambda_h(f)|\le\|f\|_p\|h\|_q$；换一个几乎处处相等的代表不影响积分。记 $\|\Lambda\|=\sup_{\|f\|_p\le1}|\Lambda(f)|$；若空间只含零向量，该上确界仍为零。

下文先在有限测度的可测子集上构造密度，再验证其全空间可积性。

## 14.2 局部有界泛函的测度与密度

设 $\Lambda:L^p(\mu;\mathbb K)\to\mathbb K$ 为有界线性泛函。选 $X_n\in\mathcal A$ 递增覆盖 $X$，且 $\mu(X_n)<\infty$，例如把 $\sigma$ 有限覆盖的前 $n$ 项取并。固定 $n$，在 $X_n$ 的迹 $\sigma$ 代数上令 $\nu_n(A)=\Lambda(\mathbf1_A)$。这些指示函数属于 $L^p(\mu)$。若 $A$ 是不交并 $\bigsqcup_{j\ge1}A_j\subseteq X_n$，则
$$
\left\|\mathbf1_A-\sum_{j=1}^N\mathbf1_{A_j}\right\|_p
=\mu\!\left(A\setminus\bigcup_{j=1}^N A_j\right)^{1/p}\longrightarrow0.
$$
这是因为余集递减到空集且首项测度有限。由 $\Lambda$ 的连续性，$\nu_n$ 可列可加，且对 $\mu$ 零集取零。但 $\nu_n$ 可以取负值或复值，不能直接对其应用[第十章的非负测度 Radon–Nikodym 定理](10_radon_nikodym_and_lebesgue_decomposition.md)。

**引理 14.1（有限块上的密度）。** 存在 $h_n\in L^1(\mu|_{X_n};\mathbb K)$，使 $\nu_n(A)=\int_A h_n\,\mathrm d\mu$ 对每个可测 $A\subseteq X_n$ 成立。该密度在 $X_n$ 上几乎处处唯一。

**证明。** 对 $A\subseteq X_n$ 可测，令 $v(A)$ 为在 $A$ 的所有有限可测划分 $(A_i)$ 上取 $\sum_i|\nu_n(A_i)|$ 的上确界，空集取零。对每个划分，选择 $c_i=0$ 若 $\nu_n(A_i)=0$，否则令 $c_i=\overline{\nu_n(A_i)}/|\nu_n(A_i)|$（实数情形即为符号）。于是
$$
\sum_i|\nu_n(A_i)|=\Lambda\!\left(\sum_i c_i\mathbf1_{A_i}\right)
\le \|\Lambda\|\mu(A)^{1/p}.
$$
这里左边是非负实数，末尾的不等式来自简单函数的模至多为 $\mathbf1_A$。因此 $0\le v(A)\le\|\Lambda\|\mu(A)^{1/p}<\infty$，并有 $v(A)\ge|\nu_n(A)|$。

若 $A=\bigsqcup_{j\ge1}B_j$，对 $A$ 的一个有限划分，先用 $\nu_n(A_i)=\sum_j\nu_n(A_i\cap B_j)$，再用三角不等式和有限项求和，得到
$$
\sum_i|\nu_n(A_i)|\le \sum_j\sum_i|\nu_n(A_i\cap B_j)|\le\sum_jv(B_j).
$$
反向不等式可先在有限个 $B_j$ 上各取近乎最优的有限划分，再加上剩余的集合，合为 $A$ 的一个有限划分。这给出 $v(A)\ge\sum_{j=1}^N v(B_j)$，让 $N\to\infty$ 即得。于是 $v$ 是有限非负测度，绝对连续于 $\mu|_{X_n}$。

实数时，$v+\nu_n$ 与 $v$ 都是有限非负测度，且绝对连续于限制测度。对它们应用第十章的 Radon–Nikodym 定理，再将两个 $L^1$ 密度相减即可。复数时，同样对 $v+\operatorname{Re}\nu_n$、$v+\operatorname{Im}\nu_n$ 与 $v$ 应用定理，分别相减后合成复密度。若两个密度的差在每个可测子集上积分都为零，取其正负实部或虚部大于 $1/k$ 的集合，就得到这些集合都为零测集。令正整数 $k$ 遍历，差几乎处处为零。

由唯一性，$h_{n+1}|_{X_n}=h_n$ 几乎处处。令 $X_0=\varnothing$，在 $X_n\setminus X_{n-1}$ 上取 $h=h_n$，得到全空间上的可测函数，且在每个 $X_n$ 上与 $h_n$ 几乎处处相同。可以在合并的可测零集上令 $h=0$，使它取有限值。对任意支撑在某个 $X_n$ 上的有界可测 $f$，先由指示函数推出简单函数的表示，再用在 $X_n$ 上一致逼近 $f$ 的简单函数列。误差在 $L^p$ 中趋零，因为 $\mu(X_n)<\infty$；加权积分的误差也趋零，因为 $\int_{X_n}|h|\,\mathrm d\mu<\infty$。所以此时已有 $\Lambda(f)=\int_X fh\,\mathrm d\mu$。

## 14.3 对偶空间的等距表示

有限测度块上的可积密度尚不足以直接在全空间应用 Hölder 不等式。为估计 $h$ 的整体范数，构造相位与 $h$ 的相位相反的测试函数。

**定理 14.2（$L^p$ 对偶的等距表示）。** 在上述条件下，每个有界 $\mathbb K$ 线性泛函 $\Lambda:L^p(\mu;\mathbb K)\to\mathbb K$ 都有唯一的 $h\in L^q(\mu;\mathbb K)$，使 $\Lambda=\Lambda_h$，并且 $\|\Lambda\|=\|h\|_q$。

**证明。** 记 $\vartheta(x)=\overline{h(x)}/|h(x)|$ 当 $h(x)\ne0$，否则 $\vartheta(x)=0$。

若 $p=1$，对每个 $\varepsilon>0$ 与 $n$，取 $A=X_n\cap\{|h|>\|\Lambda\|+\varepsilon\}$，并用 $f=\mathbf1_A\vartheta$。这是有限块上的有界函数，所以
$$
(\|\Lambda\|+\varepsilon)\mu(A)\le \int_A|h|\,\mathrm d\mu
=\Lambda(f)\le\|\Lambda\|\mu(A).
$$
因 $\mu(A)<\infty$，必有 $\mu(A)=0$。取所有 $n$ 和 $\varepsilon=1/k$，得到 $\|h\|_\infty\le\|\Lambda\|$。

若 $1<p<\infty$，在 $A_n=X_n\cap\{|h|\le n\}$ 上取 $f_n=\mathbf1_{A_n}\vartheta\,|h|^{q-1}$。记 $M_n=\int_{A_n}|h|^q\,\mathrm d\mu$，它有限。由 $(q-1)p=q$，有 $\|f_n\|_p=M_n^{1/p}$，而 $\Lambda(f_n)=M_n$。因此若 $M_n>0$，可除得 $M_n^{1/q}\le\|\Lambda\|$；若 $M_n=0$ 也成立。$A_n$ 递增覆盖 $X$，按单调收敛定理得到 $\|h\|_q\le\|\Lambda\|$。

最后，对任意 $f\in L^p$ 令 $g_n=f\mathbf1_{X_n\cap\{|f|\le n\}}$。由支配收敛应用于 $|f-g_n|^p$，$g_n\to f$ 于 $L^p$。两边分别用 $\Lambda$ 的连续性及 Hölder 不等式取极限，得到 $\Lambda(f)=\int_X fh\,\mathrm d\mu$。Hölder 给出的反向范数界完成等距性。若另一个密度也给出表示，它和 $h$ 在每个有限块上都可积（由 Hölder），且在块内所有指示函数上给出相同的积分值；引理 14.1 的局部唯一性再取可数并即可。定理得证。

**例题 14.3（不同指数下积分泛函的有界性）。** 在 $(0,1)$ 上取 $h(t)=t^{-1/4}$。对 $p=2$，$\|h\|_2=(\int_0^1t^{-1/2}\,\mathrm dt)^{1/2}=\sqrt2$，故该积分泛函的范数为 $\sqrt2$，由 $f=h/\sqrt2$ 实现。对 $p=4/3$，试取 $f_\varepsilon(t)=\mathbf1_{[\varepsilon,1)}(t)t^{-3/4}$，$0<\varepsilon<1$。有
$$
\frac{\int_0^1 f_\varepsilon h\,\mathrm dt}{\|f_\varepsilon\|_{4/3}}
=\frac{\log(1/\varepsilon)}{\bigl(\log(1/\varepsilon)\bigr)^{3/4}}
=\bigl(\log(1/\varepsilon)\bigr)^{1/4}\longrightarrow\infty.
$$
所以即使只在单次积分都有限的这些测试函数上，该积分泛函也不满足统一的 $L^{4/3}$ 范数界。问题恰好出在共轭指数 $4$：$h^4=t^{-1}$ 不可积。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1（分段权重的精确范数）。** 在 $(0,1)$ 的长度测度上，取 $h=2\mathbf1_{(0,1/2)}-\mathbf1_{[1/2,1)}$。分别求 $\Lambda_h$ 在 $L^1$ 和 $L^2$ 上的范数，并找出各自实现范数的单位向量。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2（复值积分泛函的范数与相位）。** 在 $(0,1)$ 上取 Lebesgue 测度，令 $h(t)=t\,e^{2\pi i t}$，求 $\Lambda_h$ 在复 $L^2$ 上的范数。找出一个单位 $f$ 使 $\Lambda_h(f)=\|\Lambda_h\|$，并说明为何直接取 $h/\|h\|_2$ 不合适。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3（序列空间中积分泛函的有界性）。** 在正整数的计数测度上，令 $s>0$。对于有限支撑序列 $x$，定义 $\Lambda(x)=\sum_{j\ge1}j^{-s}x_j$。当 $1<p<\infty$ 时，$\Lambda$ 在什么时候可以有界延拓至 $\ell^p$？$p=1$ 时呢？

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4（本质上确界未必取得）。** 在 $(0,1)$ 的长度测度上，取 $h(t)=t$。证明 $\Lambda_h$ 在 $L^1$ 上的范数为 $1$，但没有单位向量使 $|\Lambda_h(f)|=1$；给出一列使读数趋于 $1$ 的单位向量。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5（$p=\infty$ 时的非积分表示泛函）。** 在实 $\ell^\infty$ 中，设 $c_0$ 为所有趋于零的序列，$\boldsymbol1$ 为常值一序列。在子空间 $c_0+\mathbb R\boldsymbol1$ 上证明 $\Lambda_0(u+a\boldsymbol1)=a$ 良定义且有界。用实 Hahn–Banach 定理（实赋范空间中子空间上的有界线性泛函可保范数延拓到全空间）延拓它，并证明所得泛函不由任何 $\ell^1$ 权重给出。

</div>
