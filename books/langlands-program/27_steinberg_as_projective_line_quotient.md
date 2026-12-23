# 第二十七章　删去常值函数以后：Steinberg 表示

在第二十五章的一个特殊参数处，未分歧主级数的球形向量正好是一条常值函数直线。常值当然不能记录方向；但把它商掉以后，剩下的全部方向差异恰组成一个不可约表示。这个结论不靠局部表示分类：只要允许沿射影直线移动函数，再在一个足够大的紧开球里平移平均，任何非零方向差异都能生出同一个球的指示函数。我们还会检查原表示为什么不能拆成常值与一个不变补空间，区别「有一个商」与「已经直和分解」。

## 27.1　射影直线是左陪集的空间

沿用[第二十五章](25_unramified_principal_series_and_spherical_vectors.md)的 $G=\operatorname{PGL}_2(F)$、上三角群 $B$、$K$、$q$、$\varpi$、$V_z$。当 $z=\sqrt q$ 时，诱导因子 $q^{-\nu(a/d)/2}z^{\nu(a/d)}$ 恒为一。所以 $V_{\sqrt q}$ 的函数在 $B$ 左乘下不变。送矩阵到第二行的射影方向，得到
$$
B\backslash G\simeq \mathbf P^1(F),\qquad
g\longmapsto [g_{21}:g_{22}].
\tag{27.1}
$$
左乘上三角矩阵使第二行只乘一个标量；反过来，若矩阵 $g,g'$ 的第二行成比例，则 $g'g^{-1}$ 的第二行与 $(0,1)$ 成比例，故为上三角。任一非零第二行都可补成可逆矩阵。把第二行归一成 $(x,1)$ 或 $(1,y)$ 还给出局部连续代表，所以 (27.1) 是局部拓扑坐标的识别。

记射影行向量的右乘为 $p\cdot g$。在 (27.1) 下，$G$ 的表示是 $(\pi(g)f)(p)=f(p\cdot g)$。函数空间正是局部常值函数 $C^\infty(\mathbf P^1(F),\mathbb C)$；这里的上标只指局部常值。任何光滑函数都局部常值；反过来，局部常值函数限制到紧群 $K$ 后，可由有限多个右开陪集上的值描述，故被某个开子群右固定。由 $G=BK$，这一固定性延伸到整个 $G$。在 $\mathbf P^1(F)$ 中，记行方向 $(x,1)$ 的坐标为 $x$，方向 $(1,0)$ 为 $\infty$。

常值函数构成平凡子表示，定义
$$
\mathrm{St}=C^\infty(\mathbf P^1(F),\mathbb C)/\mathbb C\mathbf 1 .
\tag{27.2}
$$
这是本章所用的 Steinberg 表示。每个类有唯一一个在 $\infty$ 处取零的代表。这样的代表在 $\infty$ 的某个邻域恒零，所以限制到 $F$ 是紧支的局部常值函数；任意这类函数也可在 $\infty$ 延拓为零。这个识别是向量空间识别。一般的群作用不是简单的代入，而是
$$
(\pi_{\mathrm{St}}(g)f)(x)=f(x\cdot g)-f(\infty\cdot g).
\tag{27.3}
$$
例如下三角幺幂矩阵在坐标上给平移，且固定 $\infty$，于是对这类矩阵不需减去任何常数。

## 27.2　为什么任一个非零类都能生成整个表示

**定理 27.1（秩一 Steinberg 不可约）。** $\mathrm{St}$ 没有非零真 $G$-不变复线性子空间。

**证明。** 任取一个非零子空间中的非零类，用 (27.3) 的紧支代表 $f$。先给 $f$ 乘一个复单位，使其实部在某个点为正；因 $f$ 局部常值且紧支，它取有限多个值，可以选 $x_0\in F$ 使 $\operatorname{Re} f(x_0)$ 为实部最大值，且这个最大值正。矩阵 $\begin{pmatrix}x_0&1\\1&0\end{pmatrix}$ 使坐标 $x$ 变为 $x_0+1/x$，把 $\infty$ 送到 $x_0$。因此同一子空间含紧支函数
$$
f_1(x)=f(x_0+1/x)-f(x_0).
$$
这里在 $x=0$ 用 $f(\infty)=0$。对所有 $x$，$\operatorname{Re} f_1(x)\le0$；在 $0$ 的某个开邻域，$x_0+1/x$ 离开 $f$ 的支撑，故该实部严格为负。用加法 Haar 测度 $dx$，取 $\mathcal O$ 的体积一，就有 $\int_F f_1(x)\,dx\ne0$。

取一个包含支撑的加法紧开子群 $H=\varpi^{-m}\mathcal O$（某个充分大的整数 $m$），在 $H$ 上对平移平均。平移固定 $\infty$，所以平均代表可直接写成
$$
\frac{1}{\operatorname{vol}(H)}\int_H f_1(x+y)\,dy
=\frac{\int_F f_1(u)\,du}{\operatorname{vol}(H)}\,\mathbf 1_H(x).
\tag{27.4}
$$
当 $x\in H$，积分扫过同一个 $H$；当 $x\notin H$，积分扫过与支撑不交的陪集。注意这里不需要假定子空间闭：在紧群 $H$ 上，平均是有限加权和，因为向量的固定子群在 $H$ 内开且有限指数。故子空间包含 $\mathbf 1_H$ 的类。再做平移及以 $\varpi$ 的幂伸缩，得到所有紧开球的指示函数。每个紧支局部常值函数都可在支撑上用有限多个相同半径的球分段，故是这些指示函数的有限线性组合。子空间只能是整个 $\mathrm{St}$。$\square$

## 27.3　失去球形向量，并不等于常值可分离

**命题 27.2（球形消失与不分裂）。** $\mathrm{St}^K=0$，且短正合列
$$
0\longrightarrow\mathbb C\mathbf 1
\longrightarrow V_{\sqrt q}
\longrightarrow\mathrm{St}\longrightarrow0
\tag{27.5}
$$
在光滑 $G$-表示中不分裂。

**证明。** 若一个商类被 $K$ 固定，先选它的提升，再对 $K$ 作体积一平均。所得提升仍在原商类里，又被 $K$ 固定。但 $V_{\sqrt q}^{K}$ 就是常值，故该商类为零。

若 (27.5) 分裂，会有 $G$-不变的复线性泛函 $L$，且 $L(\mathbf 1)=1$。仿射作用把任意紧开球搬到任意另一个紧开球，故 $L$ 在所有这些指示函数上取同一个值 $c$。将 $\mathcal O$ 划成 $q$ 个 $\varpi\mathcal O$ 的陪集，给出 $c=qc$，所以 $c=0$。在射影直线上，$x\mapsto1/x$ 把 $\varpi\mathcal O$ 搬到 $\mathbf P^1(F)\setminus\mathcal O$，包括 $0$ 对应的 $\infty$。因此补集的指示函数也被 $L$ 杀掉。将 $\mathbf 1$ 写成 $\mathcal O$ 与其补集的两个指示函数之和，得 $L(\mathbf 1)=0$，矛盾。$\square$

于是参数 $z=\sqrt q$ 给了一个具体可约但不可拆成直和的主级数。球形直线只落在平凡子表示上，完全看不见非零的商 $\mathrm{St}$。这不是对其他参数的可约性分类。背景可参见 [Bill Casselman，Introduction to admissible representations of p-adic groups，第 9 节](https://personal.math.ubc.ca/~cass/courses/seminar/casselman.pdf)；这里的不可约性由紧开球平均直接证明。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 用射影行坐标计算 $\begin{pmatrix}1&0\\u&1\end{pmatrix}$、$\begin{pmatrix}a&0\\0&1\end{pmatrix}$（$a\ne0$）、$\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 分别如何作用在 $F\cup\{\infty\}$ 上。指出哪些代入需要在紧支代表中额外减去一个常数。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 令 $H=\varpi^{-2}\mathcal O$，取 $f=\mathbf 1_{\mathcal O}-\mathbf 1_{1+\varpi\mathcal O}$。按 $\operatorname{vol}(\mathcal O)=1$ 计算 $H$ 平移平均的每个值，并核对其总积分与 $f$ 相同。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 令 $f=\mathbf 1_{\varpi\mathcal O}-\mathbf 1_{1+\varpi\mathcal O}$。它的积分为零。按式 (27.3) 施加 $x\mapsto1/x$ 的作用，写出所得紧支代表并计算其积分。这为什么不与 Haar 测度的平移不变性冲突？

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 若 $f=\mathbf 1_{\varpi\mathcal O}$ 视为射影直线上的函数，求其 $K$ 平均。再求 $1+\varpi\mathcal O$ 的指示函数的 $K$ 平均，并由这个例子解释为什么常值子空间与商空间都有向量，却只有前者有 $K$ 固定向量。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 对任意矩阵代表 $C$ 定义 $\epsilon([C])=(-1)^{\nu(\det C)}$，证明它给出 $G$ 的良好定义且在 $K$ 上平凡的一维表示。把 $f$ 替换为函数 $g\mapsto\epsilon(g)f(g)$，确定怎样从 (27.5) 得到参数 $-\sqrt q$ 的不分裂列，并标出它的球形向量落在哪里。

</div>
