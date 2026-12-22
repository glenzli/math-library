# 第八章　Haar 密度、右平移与模特征

把地面上一个单位面积的小片向左平移，在哪儿都可以用同一条规则量面积；但在李群里再向右平移，它未必还是单位面积。差别出现在单位元的共轭微分中。学会算这一倍数，就能判断什么时候左右平移共享同一份体积，并给下一章的紧群平均准备可靠的换元法则。 仿射群是值得先看的例子：左平移和右平移的坐标雅可比已经不同，改用同一份普通坐标面积无法消除这件事。

## 8.1　把单位元处的密度左移到每一点

令 $G$ 是有限维实李群，$e$ 为单位元，$\mathfrak g=T_eG$。仍记 $L_g(a)=ga,\ R_g(a)=ag$。在一个 $n$ 维向量空间中，正密度给任一有序基赋一个正数，换基时乘行列式的绝对值；它与有号的最高次形式不同，不必先选定向。光滑正密度在每个坐标图中都有表达 $\rho(x)|dx^1\cdots dx^n|$，其中 $\rho$ 光滑正值。

**命题 8.1（左 Haar 密度）。** 在 $G$ 上任选单位元处的一份正密度 $\omega_e$，存在唯一左平移不变的光滑正密度 $\omega$ 延拓它。任何两份左不变光滑正密度相差正的常数倍。

**证明。** 对 $g\in G$ 及切向量 $v_1,\ldots,v_n\in T_gG$，定义
$$
\omega_g(v_1,\ldots,v_n)
=\omega_e(dL_{g^{-1}}v_1,\ldots,dL_{g^{-1}}v_n).
$$
$L_{g^{-1}}$ 处的微分随 $g$ 光滑，因此这给光滑正密度。由 $L_{(hg)^{-1}}\circ L_h=L_{g^{-1}}$，拉回 $L_h^*\omega$ 得同一密度。反过来，不变性把 $g$ 处的值定为左移后的 $e$ 处值，所以延拓唯一。单位元处正密度空间是一条射线，故任何两份相差固定正倍数。$\square$

把密度积分得到左不变测度，在本书也称这份密度为左 Haar 密度。这里证明的是李群上光滑密度的存在唯一性，不需要先证明一般局部紧群上的 Haar 测度定理。

## 8.2　一次右平移会乘什么倍数

第四章的 $\operatorname{Ad}_h$ 是共轭 $a\mapsto hah^{-1}$ 在 $e$ 处的微分。设
$$
J(h)=|\det(\operatorname{Ad}_h:\mathfrak g\to\mathfrak g)|.
$$
这是连续正实值乘法特征，因为 $\operatorname{Ad}_{gh}=\operatorname{Ad}_g\operatorname{Ad}_h$。本章以 $J$ 记模特征，并用下式固定它的方向。

**定理 8.2（右平移与换元）。** 若 $\omega$ 为左 Haar 密度，则
$$
R_h^*\omega=J(h)^{-1}\omega,\qquad
\int_G f(gh)\,\omega(g)=J(h)\int_G f(g)\,\omega(g)
\tag{8.1}
$$
对紧支撑连续 $f$ 成立。转为右 Haar 密度可取 $\omega^{\mathrm R}=J\omega$；这也等于反演 $g\mapsto g^{-1}$ 对 $\omega$ 的拉回。

**证明。** 在左移后的标架中比较 $R_h$ 的微分：先从 $e$ 左移至 $g$，再右移至 $gh$，最后左移回 $e$。三个映射的复合在 $a$ 上为
$$
a\longmapsto ga\longmapsto gah\longmapsto h^{-1}ah.
$$
所以密度的倍数是 $|\det\operatorname{Ad}_{h^{-1}}|=J(h)^{-1}$。对 $R_h$ 用通常的密度换元公式，把这个常数提出积分，即得 (8.1)。由乘法特征性，
$$
R_h^*(J\omega)_g=J(gh)J(h)^{-1}\omega_g=J(g)\omega_g,
$$
所以 $J\omega$ 右不变。反演交换左、右平移（并反转平移元素），故反演拉回的 $\omega$ 右不变。它在 $e$ 处与 $\omega$ 同值，因为反演微分是 $-I$，其行列式绝对值为 $1$。右侧版本的命题 8.1 给唯一性，故两份右不变密度相等。$\square$

称 $J\equiv1$ 的李群为**幺模群**，正是在这种群上，同一份光滑正密度同时左、右不变。公式中的两个倍数互为倒数：前者拉回的是密度，后者搬动的是被积函数，不能用同一个方向记号代替。

## 8.3　连通性的作用与紧群的归一化

**定理 8.3（李代数迹判据）。** 对每个 $X\in\mathfrak g$，
$$
J(\exp(tX))=\exp\bigl(t\,\operatorname{tr}(\operatorname{ad}_X)\bigr).
\tag{8.2}
$$
若 $G$ 连通，$G$ 幺模当且仅当 $\operatorname{tr}(\operatorname{ad}_X)=0$ 对所有 $X$ 成立。对任意 $G$，这条迹条件只必然推出单位连通分支幺模。若 $G$ 紧，无论是否连通，它都幺模，其 Haar 密度可唯一归一化为积分为 $1$。

**证明。** 第四章给 $\operatorname{Ad}_{\exp(tX)}=\exp(t\operatorname{ad}_X)$。把实矩阵复化并三角化，指数的对角元是对角元指数，故 $\det(e^{tA})=e^{t\operatorname{tr}A}$，对实 $A$ 为正，这给 (8.2)。若 $J\equiv1$，在 $t=0$ 求导得迹为零。反过来，若迹为零，$J$ 在所有指数上为 $1$；按第六章，连通分支由单位元附近的指数生成，所以 $J$ 在该分支恒等于 $1$。若整个群连通，便得到全部结论。紧群时，$J(G)$ 是 $\mathbb R_{>0}$ 中的紧子群；若它含一个非 $1$ 的数，该数或其逆大于一，幂次无界，矛盾。因此 $J\equiv1$。紧群上 $\omega$ 的积分有限且为正，以其倒数乘 $\omega$ 即可归一化，唯一性由命题 8.1。$\square$

**推论 8.4（两种不变向量场的散度）。** 给定 $X\in\mathfrak g$，记相应的左不变、右不变向量场为 $X^{\mathrm L},X^{\mathrm R}$。相对于左 Haar 密度，
$$
\operatorname{div}_\omega X^{\mathrm L}=-\operatorname{tr}(\operatorname{ad}_X),
\qquad
\operatorname{div}_\omega X^{\mathrm R}=0.
$$

**证明。** $X^{\mathrm L}$ 的流是 $g\mapsto g\exp(tX)$，因为对 $t$ 求导的速度是在当前位置左移 $X$；同理，$X^{\mathrm R}$ 的流是 $g\mapsto\exp(tX)g$。对两条流拉回 $\omega$ 后在 $t=0$ 求导，前者用 (8.1)、(8.2)，后者用左不变性，即得结论。$\square$

**例 8.5（正仿射群）。** 在 $(a,b)$，$a>0$，上用乘法 $(a,b)(a',b')=(aa',b+a b')$。固定左因子时，雅可比绝对值为 $a^2$；固定右因子时，其雅可比绝对值为 $a'$。因此 $a^{-2}|da\,db|$ 左不变，$a^{-1}|da\,db|$ 右不变，由两者的比可见 $J(a,b)=a$。所以即使群连通，左右体积仍可不同；迹判据检验的不是连通性，而是共轭的一阶体积变化。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 针对例 8.5 的仿射群，直接从上三角矩阵的共轭求出 $\operatorname{Ad}_{(a,b)}$、$J(a,b)$。再用坐标散度检验单位元处的放缩方向对应的左不变向量场之散度。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在实 Heisenberg 群上取坐标 $(x,y,z)$，乘法为 $(x,y,z)(a,b,c)=(x+a,y+b,z+c+xb)$。算左、右平移的雅可比，找一份双侧 Haar 密度。计算其李代数中 $\operatorname{ad}$ 的迹以作核对。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在 $\operatorname{GL}_n(\mathbb R)$ 中用所有矩阵元作坐标，证明 $|\det A|^{-n}|dA|$ 同时是左、右 Haar 密度，并说明为什么 $\det A<0$ 的分支也不需另作修正。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 给 $\mathbb Z\times\mathbb R$ 乘法 $(n,x)(m,y)=(n+m,x+2^n y)$，视为由可数条直线组成的一维李群。求两种 Haar 密度及 $J$，并说明它为什么不与连通群的迹判据矛盾。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 固定实 $k\times k$ 矩阵 $A$。在 $\mathbb R\times\mathbb R^k$ 上用 $(t,v)(s,w)=(t+s,v+e^{tA}w)$ 作乘法。求左、右 Haar 密度和幺模的充要条件，要求直接从坐标雅可比推得。

</div>
