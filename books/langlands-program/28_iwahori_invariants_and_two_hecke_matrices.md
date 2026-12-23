# 第二十八章　固定一条边以后：两张 Iwahori–Hecke 矩阵

固定树的一个顶点，主级数只剩一条球形直线，两个局部根只以它们的和出现。若额外指定相邻顶点，就不得不把那个方向和其余方向分开；固定向量变为二维，求和的矩阵也分别保留了两个根。我们先从两个剩余方向轨道构造坐标，再逐个枚举双陪集代表。在某些参数处，两根相同但矩阵并不标量；在另一些参数处，新坐标还能看见前一章中球形直线漏掉的 Steinberg 商。

## 28.1　从一个顶点到一条有向边

沿用 $G,K,B,V_z$，令 $\kappa=\mathcal O/\varpi\mathcal O$。定义 $I\subset K$ 为归约后上三角矩阵在 $K$ 中的原像，即整可逆代表的左下项属于 $\varpi\mathcal O$ 的元素。根据[第二十三章](23_bruhat_tits_lattice_tree_and_cartan_decomposition.md)的格与剩余直线对应，它正是既固定标准格顶点，又固定对应列方向 $(1,0)$ 的相邻顶点的子群，称为 Iwahori 子群。列方向描述格；接下来描述 $B\backslash G$ 时则用**第二行**，两者不要互换。

在射影行方向上，取至少一坐标为单位的整代表，然后模 $\varpi$。上三角群使剩余方向 $[0:1]$ 固定，而对其余 $q$ 个方向传递：写这些方向为 $[1:y]$，右乘 $\begin{pmatrix}1&a\\0&1\end{pmatrix}$ 在 $y$ 上作平移。每个归约纤维上，归约为恒等的子群也传递。若第二坐标单位，则写作 $(x,1)$，用下三角幺幂的参数 $x'-x\in\varpi\mathcal O$ 送到另一点；若第一坐标单位，则写作 $(1,y)$，用上三角幺幂同理。所以 $I$ 的两轨道以第二行 $(0,1)$ 和 $(1,0)$ 为代表。对应矩阵选
$$
1,\qquad s=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
由 Iwasawa 分解，$V_z$ 在 $K$ 上的限制是左 $B\cap K$ 不变的局部常值函数：诱导角色在 $B\cap K$ 上恒为一；反过来这样的函数用诱导角色唯一延拓到 $G$。于是
$$
V_z^I\simeq\mathbb C^2,\qquad f\longmapsto(A_f,B_f)=(f(1),f(s)).
\tag{28.1}
$$
对任意 $g$，先由第二行的最小赋值算出 $m(g)$，再归约归一后的行方向。若归约为 $[0:1]$，取 $A_f$；否则取 $B_f$。最后乘诱导因子 $\alpha^{m(g)}$，其中 $\alpha=q^{-1/2}z$。这是因为 Iwasawa 分解左边的上三角因子只将第二行乘标量。

## 28.2　一张矩阵来自紧群，一张来自平移

令 $t=\operatorname{diag}(\varpi,1)$，以 $I$ 的体积为一。对紧的 $I$ 双陪集 $IgI$，在 $I$ 固定向量上，用右陪集 $xI\subset IgI$ 的代表作 $\sum_x\pi_z(x)$。每项与代表选择无关，左乘 $I$ 又只重排求和，所以输出仍被 $I$ 固定。记 $H$ 为 $IsI$ 的算子，$U$ 为 $ItI$ 的算子。

**定理 28.1（两个矩阵）。** 在列坐标 $(A_f,B_f)^{\mathsf T}$ 下，
$$
H=\begin{pmatrix}0&q\\1&q-1\end{pmatrix},\qquad
U=\begin{pmatrix}q\alpha&0\\(q-1)\alpha&\alpha^{-1}\end{pmatrix}.
\tag{28.2}
$$

**证明。** 归约到 $K$ 的剩余群，$I$ 成为上三角群，固定一个列方向，故 $[K:I]=q+1$。在双陪集层面 $K=I\sqcup IsI$：对第二行的剩余方向，左上三角乘法保持方向，右乘 $I$ 按上节恰成两个轨道。求和 $1+H$ 是 $(q+1)$ 倍的 $K$ 平均。平均后是常坐标，两个值都等于 $(A_f+qB_f)/(q+1)$；在单位元求平均时，剩余的 $q+1$ 个行方向等测，而 $A_f$ 对应其中一个。减去原坐标，即得 $H$。

对 $U$，$I\cap tIt^{-1}$ 是 $I$ 中上右项也属于 $\varpi\mathcal O$ 的子群，因为用 $t$ 共轭使上右乘 $\varpi$、下左除 $\varpi$。设 $n(u)=\begin{pmatrix}1&u\\0&1\end{pmatrix}$，让 $u$ 取 $\kappa$ 的整提升，零元取 $0$。任何 $I$ 的代表下右项都是单位，左乘某个 $n(-u)$ 恰能使上右模 $\varpi$ 为零，所需的 $\bar u$ 唯一。所以 $n(u)t$ 确实列出 $ItI/I$ 的 $q$ 个代表。在 $1$ 求值，每项 $f(n(u)t)=\alpha A_f$。在 $s$ 求值，
$$
s n(u)t=\begin{pmatrix}0&-1\\\varpi&u\end{pmatrix}.
$$
若 $u=0$，它是 $\operatorname{diag}(1,\varpi)s$，给 $\alpha^{-1}B_f$。若 $u$ 为单位，归约第二行得到 $[0:1]$ 且 $m=1$，每项给 $\alpha A_f$。合计得到 (28.2)。$\square$

第一张矩阵满足 $(H-q)(H+1)=0$，其 $q$ 特征线正是 $K$ 固定线。第二张的两个有序对角值为 $\sqrt q\,z,\sqrt q\,z^{-1}$。它们的和除以 $\sqrt q$ 是球形算子读到的 $z+z^{-1}$，而它们相等时并不意味着 $U$ 是标量：$z=1$ 或 $-1$ 时，$(q-1)\alpha\ne0$，$U$ 有一个二阶 Jordan 块。这只是固定向量上的算子事实，不能单靠它判断整个群表示是否可约。

## 28.3　翻转边的算子与真正在商中留下的成分

用
$$
r=\begin{pmatrix}0&1\\\varpi&0\end{pmatrix},\qquad R=\pi_z(r)|_{V_z^I}.
$$
因为 $r\begin{pmatrix}a&b\\c&d\end{pmatrix}r^{-1}
=\begin{pmatrix}d&c/\varpi\\\varpi b&a\end{pmatrix}$，它正规化 $I$；而 $r^2$ 是标量，所以 $R^2=1$。直接用 $r=\operatorname{diag}(-1,\varpi)s$ 和 $sr=\operatorname{diag}(-\varpi,1)$ 求两个坐标，得到
$$
R=\begin{pmatrix}0&\alpha^{-1}\\\alpha&0\end{pmatrix},\qquad U=HR .
\tag{28.3}
$$
后一等式既可矩阵相乘核查，也可用陪集说明：$sr$ 与 $t$ 只差一个属于 $I$ 的对角单位，而 $r$ 正规化 $I$，所以将 $IsI/I$ 的各右陪集代表右乘 $r$，正好列出 $ItI/I$。

对于 $z=\sqrt q$，常值子表示在 $V_{\sqrt q}^I$ 中是 $(1,1)$ 的直线。第27章的商在 $I$ 固定向量上仍可取商，因为任意固定商类的提升都可用 $I$ 平均变成固定提升。故 $\mathrm{St}^I$ 是一维，$H$ 在其上取 $-1$，$R$ 也取 $-1$，$U=HR$ 取 $1$。反观 $K$ 固定向量在商中为零。这条一维线是给定有向边后看到的成分，不是新的球形直线。

参见 [Casselman 的秩一主级数计算，第 9 节](https://personal.math.ubc.ca/~cass/courses/seminar/casselman.pdf)，以及 [Haines、Kottwitz、Prasad 的 Iwahori–Hecke 代数讲义](https://math.umd.edu/~tjh/IHA.apr.09.pdf)。这里仅从具体双陪集计算固定向量上的两个算子，不把它当作整个局部表示分类或一般的 Langlands 对应。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 取 $f\in V_z^I$，其坐标为 $(A_f,B_f)=(2,3)$。计算它在 $\begin{pmatrix}1&0\\\varpi^{-2}&\varpi^{-1}\end{pmatrix}$ 和 $\begin{pmatrix}1&0\\1&\varpi^{-1}\end{pmatrix}$ 的值，说明为何第二行的赋值和归约方向分别回答两个不同问题。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 求 $H$ 的两条特征线，写出向 $K$ 固定线的平均算子。取 $q=3$，把 $(5,2)$ 明确写成这两条线上的向量之和。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 取 $q=3,z=1$，求 $U$ 的特征线和一个广义特征向量，然后写出 $U^m$（$m\ge1$）的矩阵。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 记 $\overline U$ 为 $It^{-1}I$ 的算子。验证 $rs$ 与 $t^{-1}$ 只差标量及对角单位，推出 $\overline U=RH$ 并算出它的矩阵。为什么它不是 $U^{-1}$？

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 在 $z=\pm\sqrt q$ 的两个参数处，分别求 $H,R,U$ 在一维子表示的固定线上以及一维商的固定线上的标量。进一步证明在二维 $V_z^I$ 内，一维子表示的固定线没有同时被 $H,U$ 保持的补线。

</div>
