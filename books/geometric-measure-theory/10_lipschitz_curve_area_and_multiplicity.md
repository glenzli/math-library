# 第十章　Lipschitz 曲线的长度公式：每次经过都要计数

第三章的折线走到尽头再折返，纸上没有多出一段线，走过的路却变长了。第八章的光滑面积公式避免了这种差别，因为它只算单射参数。现在让参数曲线可以折返、相交、在原地停留，甚至只在几乎处处有速度。要把行程和图形的长度联系起来，必须在图形上标出每个点被经过的次数。关键是先把有非零速度的参数点分成许多小块：每块虽未必是一个区间，却能用一份近似的线性速度同时控制任意两点之间的距离。

## 10.1 找到能双向比较距离的小块

取 Lipschitz 参数 $\gamma:I=[a,b]\to\mathbb R^n$，其中 $a<b$（退化区间的长度积分与公式两边都是零）。沿用第一章的一维归一化 $\mathcal H^1$；由第八章，它在 Borel 集上可列可加，在数轴上等于 Lebesgue 测度，且它的零测集的任何子集仍可测。记 $dt$ 为参数的 Lebesgue 测度。Lipschitz 实函数绝对连续，故坐标逐个应用绝对连续函数的微积分基本定理，可知 $\gamma'(t)$ 几乎处处存在且可积；未定义的地方可把速度置零，不影响参数积分。

把可微点和其导数当作 Borel 数据是合理的：在内点，可用差商的 Cauchy 条件刻画可微性，只需用可数个有理的比较端点及有理误差；对固定的中心点，差商在比较端点不等于中心点的地方连续，故有理检验足够。导数本身在可微集合上是沿任一趋零步长取差商的极限。两端点可单独作为零测集处理。

**引理 10.1（零速度不产生长度；非零速度可拆成双 Lipschitz 块）。** 不可微点和导数为零的点的像，合在一起是 $\mathcal H^1$ 零测集。其余参数点可分成可数个不交 Borel 集 $B_i$，使 $\gamma|_{B_i}$ 为双 Lipschitz，即存在 $0<c_i\le C_i$ 使
$$
c_i|s-t|\le|\gamma(s)-\gamma(t)|\le C_i|s-t|\qquad(s,t\in B_i).
\tag{10.1}
$$

**证明。** 不可微参数集合 Lebesgue 零测，像由命题 3.2 仍为 $\mathcal H^1$ 零测。记导数为零的点集为 $Z$。给定任意 $\varepsilon>0$，每个 $s\in Z$ 都有某个整数 $k>0$ 使
$$
|\gamma(t)-\gamma(s)|\le\varepsilon|t-s|
\qquad (t\in I,\ |t-s|<1/k).
$$
按可用的 $k$ 和长度严格小于 $1/k$ 的网格区间，列出一批覆盖 $Z$ 的 Borel 集（如前，只用有理比较端点即能检验）。按列出次序扣去已经出现过的部分，得到不交小块 $Z_j$；任意两点在同块时，上式成立。因此
$$
\mathcal H^1(\gamma(Z))
\le\sum_j\mathcal H^1(\gamma(Z_j))
\le\varepsilon\sum_j|Z_j|
\le\varepsilon(b-a),
$$
其中 $|Z_j|$ 为 Lebesgue 测度。不要求这些像不交，因为这里只用上界。令 $\varepsilon$ 趋零。

对 $\gamma'(s)\ne0$ 的点，取一个非零有理向量 $u$，使 $|\gamma'(s)-u|<|u|/6$，再用可微性选 $k$，使得
$$
|\gamma(t)-\gamma(s)-u(t-s)|\le\frac{|u|}{3}|t-s|
\qquad(t\in I,\ |t-s|<1/k).
\tag{10.2}
$$
对所有有理 $u$、整数 $k$ 和相应的小网格区间列出可用块，仍是可数 Borel 覆盖；同样扣去先前部分后得到 $B_i$。同块内两点用 (10.2) 就有距离界 $(2|u|/3)|t-s|$ 与 $(4|u|/3)|t-s|$。所以每块都双 Lipschitz。

## 10.2 先在不折叠的小块上积速度，再把重数相加

**定理 10.2（曲线面积公式）。** 对任意 Borel 参数集 $A\subset I$，定义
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

**推论 10.3（带权计数与实际路程）。** 若 $u:A\to[0,\infty]$ 是 Borel 函数，则
$$
\int_A u(t)|\gamma'(t)|\,dt
=\int_{\mathbb R^n}\sum_{\substack{t\in A\\\gamma(t)=y}}u(t)\,d\mathcal H^1(y).
\tag{10.4}
$$
**证明。** 对 $u=\mathbf1_B$ 用 (10.3)，再线性扩到非负简单函数，最后单调逼近即可。零测的坏像之外，纤维的加权和有可数块上的表示；在其余纤维上把非负和理解为有限子和的上确界，不影响积分。左边也可视为对测度 $|\gamma'|dt$ 的积分，零速度集不贡献。

在 $A=I$ 时，参数长度 $\ell(\gamma)$ 等于 (10.3) 左边。绝对连续性和 $\gamma(v)-\gamma(u)=\int_u^v\gamma'(t)\,dt$ 使每份分割的距离和都不超过 $\int_I|\gamma'|$。反方向，记 $L(t)=\ell(\gamma|_{[a,t]})$。参数长度可在 $s$ 处分段相加：插入 $s$ 不减少原距离和，而各段接近其上确界的划分可拼接。故 $L$ 和 $\gamma$ 有一样的 Lipschitz 上界，并且 $L(t+h)-L(t)\ge|\gamma(t+h)-\gamma(t)|$（$h>0$）。在两者均可微处取右导数，得 $L'(t)\ge|\gamma'(t)|$。再用 $L$ 绝对连续，故 $\ell(\gamma)=\int_I L'\,dt\ge\int_I|\gamma'|\,dt$。两边合起来就是等式。

**例题 10.4（完整绕圈与又走半圈）。** 令 $\gamma(t)=(\cos t,\sin t)$，$t\in[0,3\pi]$。速度恒为 $1$，所以参数长度是 $3\pi$。在开上半圆，每点来自一圈内和第二圈内两个不同的参数；开下半圆每点只经过一次。两处端点是零测点，故 (10.3) 右边为 $2\pi+\pi=3\pi$。若只量像集，整圆只计一次，其 $\mathcal H^1$ 为 $2\pi$。

更高维的原始面积和余面积公式可对照 [Federer, *Curvature Measures*](https://users.math.msu.edu/users/iwenmark/Teaching/MTH995/Papers/MMod_Federer.pdf)。本章只处理一维参数，但保留了最关键的两件事：零速度像没有长度，重复出现的像点要按重数读数。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 取 $\gamma(t)=(|t|,0)$，$t\in[-1,1]$，以及参数集 $A=[-1,0]\cup[1/4,3/4]$。算出像集长度、像上重数函数及式 (10.3) 的两边。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 令 $\gamma(t)=t^3$，$t\in[-1,1]$，取权 $u(t)=t^2$。分别在参数端和像端计算式 (10.4)，并说明 $t=0$ 的速度为零对像中的加权函数有没有额外贡献。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 用例题 10.4 的绕圈曲线，给第一整圈的参数权重 $2$，给最后半圈权重 $1$。求式 (10.4) 右边的密度在开上、下半圆上各是多少，并核对总加权长度。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 对任意 Lipschitz 曲线证明，图形长度 $\mathcal H^1(\gamma(I))$ 等于参数长度 $\ell(\gamma)$，当且仅当 $\mathcal H^1$ 几乎每个像点恰经过一次。给一个不是处处单射却有等号的曲线。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 令 $C:[0,1]\to[0,1]$ 为 Cantor 阶梯函数：它连续、$C(0)=0,C(1)=1$，且在三分 Cantor 集之外的每个开隙中恒定。证明它的导数几乎处处为零而像长为 $1$。这与定理 10.2 的哪个前提相关？

</div>
