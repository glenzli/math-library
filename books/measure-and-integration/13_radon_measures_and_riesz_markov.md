# 第十三章　Radon 测度与 Riesz–Markov 表示

连续函数在固定点的取值 $f(x_0)$ 与相对于测度的积分 $\int f\,d\mu$ 都是连续函数空间上的正线性泛函。本章研究其逆问题：给定连续函数空间上的正线性泛函，能否用一个测度表示？

可测集的示性函数一般不连续，因而不能直接由泛函确定集合测度。测度的内、外正则性及连续函数对示性函数的逼近，是建立表示定理的关键。

## 13.1 有限 Borel 测度的正则性

设 $(K,d)$ 为非空紧度量空间，$\mathcal B(K)$ 为相对开集生成的 Borel $\sigma$ 代数。本章只讨论有限非负 Borel 测度；这里说的 Radon 测度，是指同时满足以下内正则与外正则条件的此类测度：
$$
\mu(E)=\sup_{\substack{F\subseteq E\\ F\text{ 紧}}}\mu(F)
      =\inf_{\substack{U\supseteq E\\ U\text{ 开}}}\mu(U)
\qquad (E\in\mathcal B(K)).
$$
在 $K$ 中，闭集与紧集是同一类。本章的定义限于紧度量空间，不涉及一般局部紧空间上的定义约定。

**定理 13.1（有限 Borel 测度的正则性）。** 紧度量空间上的任何有限 Borel 测度都满足上述两条正则性。更精确地，对每个 Borel 集 $E$ 和 $\varepsilon>0$，可以取紧集 $F$ 与开集 $U$，使
$$
F\subseteq E\subseteq U,\qquad \mu(U\setminus F)<\varepsilon.
$$

**证明。** 若 $E$ 是开集且 $K\setminus E\ne\varnothing$，令
$$
F_n=\{x\in K:d(x,K\setminus E)\ge 1/n\},
$$
其中 $d(x,A)=\inf_{y\in A}d(x,y)$。到非空集合的距离是连续函数（由三角不等式知它是 $1$-Lipschitz），故 $F_n$ 闭且紧。开集的每个点到补集都有正距离，所以 $F_n\uparrow E$。由测度从下连续与 $\mu(E)<\infty$，可取 $n$ 使 $\mu(E\setminus F_n)<\varepsilon$。这里可取外侧开集为 $E$ 本身。若 $E=K$，直接取 $F=U=K$。

记 $\mathcal R$ 为具有所述逼近性质的 Borel 集族。它对补集封闭，因为从 $F\subseteq E\subseteq U$ 取补，得到闭集 $K\setminus U$ 与开集 $K\setminus F$，两者夹出的差集仍为 $U\setminus F$。再设 $E=\bigcup_{j\ge1}E_j$，每个 $E_j\in\mathcal R$。取紧 $F_j\subseteq E_j\subseteq U_j$ 开，使 $\mu(U_j\setminus F_j)<\varepsilon 2^{-j-2}$，并令 $U=\bigcup_j U_j$。则
$$
\mu(U\setminus E)\le\sum_j \mu(U_j\setminus E_j)\le \varepsilon/4.
$$
由 $\mu(E)<\infty$ 与从下连续，取 $n$ 使 $\mu(E\setminus\bigcup_{j=1}^nE_j)<\varepsilon/2$。令 $F=\bigcup_{j=1}^n F_j$，它紧且包含于 $E$；于是
$$
\mu(E\setminus F)\le
\mu\!\left(E\setminus\bigcup_{j=1}^nE_j\right)
+\sum_{j=1}^n\mu(E_j\setminus F_j)<3\varepsilon/4.
$$
合并两边给出 $\mu(U\setminus F)<\varepsilon$。所以 $\mathcal R$ 是包含所有开集的 $\sigma$ 代数，因而等于 $\mathcal B(K)$。最后，$\mu(F)\le\mu(E)\le\mu(U)$，两端的差可任意小，给出两条正则性。

## 13.2 连续截断函数与积分范数稠密性

记 $C(K)=C(K,\mathbb R)$，范数为 $\|f\|_\infty=\max_{x\in K}|f(x)|$。记 $\operatorname{supp}f$ 为 $f$ 非零点集在 $K$ 中的闭包。

**引理 13.2（紧集与开集之间的截断）。** 若 $F\subseteq U\subseteq K$，其中 $F$ 紧、$U$ 开，则存在 $\psi\in C(K)$ 使 $0\le\psi\le1$、$\psi|_F=1$，并且 $\operatorname{supp}\psi\subseteq U$。

**证明。** 若 $F=\varnothing$，可取 $\psi=0$；若 $U=K$，可取 $\psi=1$。其余情形，紧集 $F$ 与闭集 $K\setminus U$ 不交，二者距离 $\delta=\min_{x\in F} d(x,K\setminus U)$ 为正。取
$$
\psi(x)=\max\{0,1-2d(x,F)/\delta\}.
$$
它在 $F$ 上为 $1$，支撑包含于 $\{x:d(x,F)\le\delta/2\}\subseteq U$，满足要求。

**推论 13.3（连续函数在有限指数 $L^p$ 中稠密）。** 若 $\mu$ 是紧度量空间 $K$ 上的有限 Borel 测度，$1\le p<\infty$，则由实连续函数 $C(K)$ 给出的等价类在实 $L^p(\mu)$ 中稠密；复值情形相应地使用复连续函数。

**证明。** 对 Borel 集 $E$，取定理 13.1 的 $F\subseteq E\subseteq U$，再取引理 13.2 的 $\psi$。$F$ 上两函数 $\psi,\mathbf1_E$ 都为 $1$，$U$ 之外都为 $0$，所以
$$
\|\psi-\mathbf1_E\|_p^p\le\mu(U\setminus F).
$$
因而每个指标函数可用连续函数逼近，有限个指标函数的线性组合也可。最后用[第十一章](11_lp_norm_inequalities_and_completeness.md)命题 11.6 的简单函数稠密性即得实值结论；复值时分别逼近实部与虚部，再用三角不等式即可。如果先将 $\mu$ 完备化，则每个完备化可测集都和某个 Borel 集只差一个零集，故逼近用的简单函数可以在不改变其等价类的前提下换成 Borel 简单函数，稠密结论仍成立。上述逼近为积分范数意义下的逼近，并非一致逼近。

## 13.3 由正线性泛函构造外测度

称实线性泛函 $L:C(K)\to\mathbb R$ 为正，若 $f\ge0$ 蕴含 $L(f)\ge0$。由
$$
-\|f\|_\infty\,1\le f\le\|f\|_\infty\,1
$$
和正性，$|L(f)|\le L(1)\|f\|_\infty$，所以这样的泛函自动有界。对每个开集 $U\subseteq K$，定义
$$
m(U)=\sup\{L(f):f\in C(K),\ 0\le f\le 1,\ \operatorname{supp}f\subseteq U\}.
$$
由于零函数属于定义中的函数族，有 $0\le m(U)\le L(1)$，且 $m(\varnothing)=0$、$m(K)=L(1)$；由可用函数族的包含关系，$m$ 随 $U$ 单调不减。

**引理 13.4（开集集合函数的次可加性与可加性）。** 对任意开集列 $(U_j)$，$m(\bigcup_jU_j)\le\sum_j m(U_j)$。对不交开集 $U,V$，$m(U\cup V)=m(U)+m(V)$。

**证明。** 为证第一条，固定定义中对应于 $\bigcup_jU_j$ 的函数 $f$。对其紧支撑的每个点，在某个 $U_j$ 内选一个小邻域，其闭包也含于 $U_j$。用紧性只保留有限个仍能覆盖这个支撑的邻域，再用引理 13.2 取截断 $b_i$，使 $b_i$ 在对应邻域的闭包上为 $1$，$0\le b_i\le1$ 且支撑落在相应 $U_{j(i)}$ 内。令 $s=\sum_i b_i$，在 $\operatorname{supp}f$ 上有 $s\ge1$。于是
$$
f_i=\frac{f b_i}{\max\{1,s\}}
\quad\Longrightarrow\quad f=\sum_i f_i,\qquad f_i\ge0.
$$
把具有同一指标 $j(i)=j$ 的项合并为 $f^{(j)}$。每个合并项在 $0$ 与 $f\le1$ 之间，且支撑含于 $U_j$。所以
$L(f)=\sum_j L(f^{(j)})\le\sum_jm(U_j)$，左边只涉及有限个非零合并项。对 $f$ 取上确界得第一条（$f=0$ 不需分解）。

若 $U,V$ 不交，分别选允许用于它们的 $f,g$，则二者的支撑也不交，故 $0\le f+g\le1$，而支撑含于 $U\cup V$。由线性，$m(U\cup V)\ge L(f)+L(g)$，两边分别取上确界得反向不等式。结合第一条即得等号。

**命题 13.5（外测度及其 Borel 测度限制）。** 对任意 $A\subseteq K$ 定义
$$
\mu^*(A)=\inf_{\substack{U\supseteq A\\ U\text{ 开}}}m(U).
$$
则 $\mu^*$ 是外测度，所有 Borel 集都满足 Carathéodory 可测条件。记 $\mu$ 为它在 $\mathcal B(K)$ 上的限制，则 $\mu(U)=m(U)$ 对每个开集成立，且 $\mu(K)=L(1)$。

**证明。** 空集取零与单调性由定义直接得出。对可数列 $A_j$，选开集 $U_j\supseteq A_j$，使 $m(U_j)<\mu^*(A_j)+\varepsilon 2^{-j}$。用 $\bigcup_j U_j$ 覆盖 $\bigcup_j A_j$，再用引理 13.4，得到
$$
\mu^*\!\left(\bigcup_j A_j\right)\le\sum_jm(U_j)\le\sum_j\mu^*(A_j)+\varepsilon.
$$
让 $\varepsilon$ 趋零即得次可加性。若 $U$ 自身开，单调性给出 $\mu^*(U)=m(U)$。

接下来先处理相距正距离的集合 $A,B$，即 $\inf\{d(x,y):x\in A,\,y\in B\}>0$，空集的情形直接成立。在任一包含 $A\cup B$ 的开集 $V$ 中，可用到 $A,B$ 的小距离邻域与 $V$ 取交，得到分别包含它们、还彼此不交的开子集 $V_A,V_B$。引理 13.4 给出
$$
\mu^*(A)+\mu^*(B)\le m(V_A)+m(V_B)=m(V_A\cup V_B)\le m(V).
$$
对 $V$ 取下确界并结合次可加性，证明 $\mu^*(A\cup B)=\mu^*(A)+\mu^*(B)$。

现在固定一个开集 $U$ 与 $\varepsilon>0$，取定义中的函数 $f$ 使 $L(f)>m(U)-\varepsilon$，置 $F=\operatorname{supp}f$。对于任何允许用于 $U\setminus F$ 的函数 $g$，$f+g$ 仍允许用于 $U$；故
$$
\mu^*(U\setminus F)=m(U\setminus F)\le m(U)-L(f)<\varepsilon .
$$
由于 $F$ 紧且包含于 $U$，$F$ 与 $K\setminus U$ 相距正距离（其中一方为空时可直接使用可加性）。因此对任意 $A\subseteq K$，
$$
\mu^*(A)\ge\mu^*(A\cap F)+\mu^*(A\setminus U)
\ge\mu^*(A\cap U)+\mu^*(A\setminus U)-\varepsilon,
$$
第二步用了 $\mu^*(A\cap U)\le\mu^*(A\cap F)+\mu^*(U\setminus F)$。令 $\varepsilon\downarrow0$ 即得 Carathéodory 的正向不等式，反向已由次可加性给出。所以 $U$ 可测。由[第二章](02_outer_measure_and_measurable_sets.md)定理 2.9，Carathéodory 可测集构成 $\sigma$ 代数，故它包含所有 Borel 集。其上的限制为测度，且 $\mu(K)=m(K)=L(1)$。因它有限，定理 13.1 说明它确是本章意义下的 Radon 测度。

## 13.4 Riesz–Markov 表示定理

**定理 13.6（Riesz–Markov 表示，紧度量正泛函情形）。** 对紧度量空间 $K$，每个正实线性泛函 $L:C(K)\to\mathbb R$ 都由一个唯一的有限非负 Radon 测度 $\mu$ 表示：
$$
L(f)=\int_K f\,d\mu\qquad(f\in C(K)).
$$
反过来，每个这样的 $\mu$ 都给出正线性泛函，且其算子范数等于 $\mu(K)$。

**证明。** 若 $K=\varnothing$，则连续函数空间仅含零函数，唯一表示测度为零，结论成立。以下设 $K$ 非空，取命题 13.5 构造的 $\mu$。先令 $f\in C(K)$ 非负，对给定 $\delta>0$，取正整数 $N$ 使 $N\delta\ge\|f\|_\infty$。令 $U_j=\{x:f(x)>j\delta\}$（$1\le j\le N$）。对任意允许用于各 $U_j$ 的 $h_j$，有
$$
0\le\delta\sum_{j=1}^{N} h_j(x)\le f(x),
$$
因为对固定 $x$，$h_j(x)$ 非零仅可能在 $j\delta<f(x)$ 的那些指标上，而且各项不超过 $1$。由正性和线性，$L(f)\ge\delta\sum_j L(h_j)$。这只有有限项，并可分别取上确界，故
$$
L(f)\ge\delta\sum_{j=1}^N m(U_j)
=\int_K \delta\sum_{j=1}^N \mathbf1_{U_j}\,d\mu.
$$
逐点地，该简单函数与 $f$ 的差介于 $0$ 和 $\delta$ 之间：每个满足 $j\delta<f(x)$ 的指标贡献一项；当 $f(x)$ 等于某个阈值时，该指标不计入，误差恰为 $\delta$。因此 $L(f)\ge\int_K f\,d\mu-\delta\mu(K)$，令 $\delta\downarrow0$ 得 $L(f)\ge\int f\,d\mu$。

对非负的 $M-f$ 应用同一不等式，其中 $M=\|f\|_\infty$，并用 $L(1)=\mu(K)$，得到 $L(f)\le\int f\,d\mu$。故非负 $f$ 时等号成立。对任意实连续函数，加一个常数使其非负，再减去常数的积分，等号仍成立。

为证唯一性，设 $\nu$ 是另一个给出同一泛函表示的有限非负 Borel 测度。对允许用于开集 $U$ 的 $f$，有 $L(f)=\int f\,d\nu\le\nu(U)$，所以 $m(U)\le\nu(U)$。反过来，任取紧集 $F\subseteq U$，引理 13.2 给出允许的 $\psi$ 在 $F$ 上恰为 $1$，故 $m(U)\ge\int\psi\,d\nu\ge\nu(F)$。用内正则性即得 $m(U)=\nu(U)$。于是两个测度在所有开集上相同，再用外正则性，知它们在所有 Borel 集上相同。

反向显然由积分线性和单调性成立；由 $|\int f\,d\mu|\le\|f\|_\infty\mu(K)$ 与常函数 $1$ 取等，算子范数恰为 $\mu(K)$。

例如在 $[0,1]$ 上，令 $L_n(f)=n\int_0^{1/n}f(t)\,dt$。由连续性，对每个连续函数 $f$，泛函值均趋于 $f(0)$，极限泛函由原点的单位点质量 $\delta_0$ 表示。然而每个 $L_n$ 对应的测度在单点 $\{0\}$ 上均为零，而 $\delta_0(\{0\})=1$。因此对连续测试函数积分的收敛并不蕴含对所有 Borel 集的逐集收敛。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1（原子测度下的连续函数逼近）。** 在 $[0,1]$ 上取 $\mu=dx+\delta_0$，其中 $dx$ 为 Lebesgue 测度。令 $\psi_n(x)=\max\{0,1-nx\}$（$n\ge1$）。对 $1\le p<\infty$ 求 $\|\psi_n-\mathbf1_{\{0\}}\|_{L^p(\mu)}$。如果只允许用在 $0$ 处取值为零的连续函数逼近，误差下确界是多少？

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（测度支撑与原子）。** 在 $[0,1]$ 上令 $L(f)=\sum_{j=1}^\infty 2^{-j}f(1/j)$。确定其表示测度，求 $\mu(\{0\})$ 及 $\mu([0,1/n])$（$n\ge1$），再确定支撑。这里支撑指每个相对开邻域都有正质量的点组成的集合。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（有界实线性泛函的有符号测度表示）。** 设 $L$ 是 $C(K)$ 上的有界实线性泛函。对 $f\ge0$，令 $A(f)=\sup_{0\le h\le f}L(h)$，其中 $h$ 取连续函数。证明 $A$ 在非负函数上可加、正齐次，且可延拓为 $C(K)$ 上的正线性泛函。进而用定理 13.6 证明 $L$ 由唯一的有限有符号 Borel 测度 $\sigma$ 表示，并证明 $\|L\|=|\sigma|(K)$，其中 $|\sigma|$ 是全变差测度。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（紧度量空间上概率测度的弱序列紧性）。** 设 $(\mu_n)$ 是同一紧度量空间 $K$ 上一列 Borel 概率测度。证明存在子列和 Borel 概率测度 $\mu$，使 $\int f\,d\mu_{n_k}\to\int f\,d\mu$ 对每个 $f\in C(K)$ 成立。可先用有限网、连续权重和有理系数构造 $C(K)$ 的一个可数稠密子集。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（有限支撑测度的弱逼近）。** 设 $\mu$ 是 $K$ 上的有限非负 Borel 测度。对每个 $\delta>0$，构造有限支撑的点质量组合 $\nu_\delta$，使 $\nu_\delta(K)=\mu(K)$，并对所有 $f\in C(K)$ 同时有
$$
\left|\int f\,d\mu-\int f\,d\nu_\delta\right|
\le\mu(K)\,\omega_f(\delta),\qquad
\omega_f(\delta)=\sup_{\substack{x,y\in K\\d(x,y)\le\delta}}|f(x)-f(y)|.
$$
若 $K=[0,1]$、$\mu=dx$，证明这些近似的全变差距离 $|\mu-\nu_\delta|(K)$ 不趋零。

</div>
