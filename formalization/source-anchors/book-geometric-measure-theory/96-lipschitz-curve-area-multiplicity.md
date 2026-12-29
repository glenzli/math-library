# #h-e8ab66cc48f04360 曲线面积公式

取 Lipschitz 参数 $\gamma:I=[a,b]\to\mathbb R^n$，其中 $a<b$（退化区间的长度积分与公式两边都是零）。沿用第一章的一维归一化 $\mathcal H^1$；由第八章，它在 Borel 集上可列可加，在数轴上等于 Lebesgue 测度，且它的零测集的任何子集仍可测。记 $dt$ 为参数的 Lebesgue 测度。Lipschitz 实函数绝对连续，故坐标逐个应用绝对连续函数的微积分基本定理，可知 $\gamma'(t)$ 几乎处处存在且可积；未定义的地方可把速度置零，不影响参数积分。

定理 #h-cbe1ed4af14be25f（曲线面积公式）：对任意 Borel 参数集 $A\subset I$，定义
$$
N(\gamma,A,y)=\#\{t\in A:\gamma(t)=y\}\in\{0,1,2,\ldots,\infty\}.
$$
它关于 $\mathcal H^1$ 可测，且
$$
\int_A |\gamma'(t)|\,dt
=\int_{\mathbb R^n}N(\gamma,A,y)\,d\mathcal H^1(y).
\tag{10.3}
$$
这里右边逐次计数经过的点，而不是把每个像点只算一次。

**证明。** 先取引理 10.1 中一块 $B$，以及一个 Borel 子集 $A'\subset B$。距离下界随连续延拓在闭包 $\overline B$ 上仍成立。因此 $\gamma|_{\overline B}$ 是到紧像的同胚，任何 $B$ 的 Borel 子集的像都是 $\mathbb R^n$ 的 Borel 集。这允许我们对**块内**不同子集的像用可列可加性，而不是只用覆盖的不等式。

给任意 $\varepsilon>0$，对每个 $s\in A'$ 选择有理向量 $u$，使 $|\gamma'(s)-u|\le\varepsilon$，并选择 $k$ 使
$$
|\gamma(t)-\gamma(s)-u(t-s)|\le2\varepsilon|t-s|
\qquad(t\in I,\ |t-s|<1/k).
$$
按与引理相同的可数枚举、切小区间和扣除先前部分，分成不交 Borel 块 $D_j$；每块共享 $u_j$，且任意两参数点都在上述比较半径内。于是每块像的测度界为
$$
\max(0,|u_j|-2\varepsilon)|D_j|
\ \le\ \mathcal H^1(\gamma(D_j))\
\le\ (|u_j|+2\varepsilon)|D_j|.
$$
上界把覆盖往前送；若左边系数为正，下界把像的覆盖用 Lipschitz 逆映射拉回，否则下界只是非负性。由于 $\,\big||\gamma'|-|u_j|\big|\le\varepsilon$，这两个界与 $\int_{D_j}|\gamma'|$ 的差距至多 $3\varepsilon|D_j|$。所有 $\gamma(D_j)$ 不交（它们在同一块 $B$ 里，$\gamma$ 在 $B$ 上单射），可相加得到
$$
\left|\mathcal H^1(\gamma(A'))-\int_{A'}|\gamma'|\,dt\right|\le3\varepsilon(b-a).
$$
令 $\varepsilon$ 趋零，证得块上的等式。

回到一般的 $A$。除去引理给出的 $\mathcal H^1$ 零测像，在每个点 $y$ 上，一块 $A\cap B_i$ 至多贡献一个参数，故
$$
N(\gamma,A,y)=\sum_i \mathbf1_{\gamma(A\cap B_i)}(y).
$$
每项 Borel 可测，等式之外的零测集及其任意子集亦可测，所以 $N$ 可测。用单调收敛和已证的块上等式，积分即为 $\sum_i\int_{A\cap B_i}|\gamma'|\,dt$。其余参数在不可微集或零速度集上，左端积分没有贡献，得到 (10.3)。
