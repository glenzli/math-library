# 第二十三章　Banach–Alaoglu 定理、Goldstine 定理与反身性

有界线性泛函之间的范数距离要求在整个单位球上作一致控制，而在给定的有限个向量 $x_1,\ldots,x_m$ 上，仅需比较相应的标量取值。对偶单位球在范数拓扑下未必紧，但由此类有限坐标取值生成的弱星拓扑使其成为紧空间。本章还研究原 Banach 空间在其二次对偶中的典范像。

## 23.1　弱拓扑、弱星拓扑与 Banach–Alaoglu 定理

设 $X$ 是标量域 $\mathbb F$ 上的 Banach 空间，其中 $\mathbb F$ 为 $\mathbb R$ 或 $\mathbb C$。$X^*$ 是同一标量域上的连续线性泛函空间，$X^{**}=(X^*)^*$。弱拓扑 $\sigma(X,X^*)$ 是使 $x\mapsto f(x)$（$f\in X^*$）连续的最粗拓扑。$X^*$ 上的弱星拓扑 $\sigma(X^*,X)$ 则由求值映射 $f\mapsto f(x)$（$x\in X$）生成，而其弱拓扑 $\sigma(X^*,X^{**})$ 由全部 $X^{**}$ 元素生成。弱星基本邻域由有限个测试向量指定，可以写成
$$
\{g\in X^*: |g(x_i)-f(x_i)|<\epsilon,\ i=1,\ldots,m\}.
$$
若记第十一章的典范嵌入为 $J:X\to X^{**}$，则 $Jx(f)=f(x)$；两种拓扑分别由 $J(X)$ 中的元素和全部 $X^{**}$ 中的元素诱导的求值映射生成。

**定理 23.1（Banach–Alaoglu）。** $X^*$ 的闭单位球 $B_{X^*}$ 在弱星拓扑下是紧 Hausdorff 空间。若 $X$ 可分，该拓扑在 $B_{X^*}$ 上还可度量化，因此球内每个序列都有弱星收敛子列。

**证明。** 对每个 $x\in X$，取标量闭球 $D_x=\{z\in\mathbb F:|z|\le\|x\|\}$。它在实情形是闭区间，在复情形是闭圆盘，两者都紧。《点集拓扑》第七章的 Tychonoff 定理给出带乘积拓扑的 $P=\prod_{x\in X}D_x$ 紧。将 $f$ 映为 $(f(x))_{x\in X}$，则 $B_{X^*}$ 的像恰是同时满足所有
$$
u_{x+y}=u_x+u_y,\qquad u_{\alpha x}=\alpha u_x
\quad (x,y\in X,\ \alpha\in\mathbb F)
$$
的点。这些等式保证 $\mathbb F$ 线性，而坐标约束给出 $\|f\|\le1$。每个等式只涉及有限个连续坐标，是闭条件，故像是紧 Hausdorff 空间 $P$ 的闭子集。其子空间拓扑正由有限多个坐标的求值映射生成，因此就是原来的弱星拓扑。

若 $X$ 可分，取 $B_X$ 中稠密序列 $(x_j)$，在 $B_{X^*}$ 上定义
$$
d(f,g)=\sum_{j\ge1}2^{-j}|(f-g)(x_j)|.
$$
范数界给每个绝对值至多为 $2$，故和一致收敛；三角不等式逐项成立，若各项全为零，由 $x_j$ 的稠密性可知两个线性泛函相等。对固定 $g$，部分和弱星连续且一致收敛，所以 $d$ 的球是弱星开集。反过来，取 $x\ne0$，将 $x/\|x\|$ 以适当的 $x_j$ 任意逼近，便有
$$
|(f-g)(x)|\le 2\|x-\|x\|x_j\|+2^j\|x\|d(f,g).
$$
先控制近似误差，再令 $d(f,g)$ 足够小，即可控制有限个坐标取值。因此该度量生成相同拓扑。最后用紧度量空间的序列紧性。这里的可分性用于保证球上的弱星拓扑可被可数个求值映射生成，并非一般紧性定理的条件。

## 23.2　Goldstine 稠密性定理与反身性

**定理 23.2（Goldstine）。** $J(B_X)$ 在 $B_{X^{**}}$ 的弱星拓扑 $\sigma(X^{**},X^*)$ 中稠密。具体地，对任意 $x^{**}\in B_{X^{**}}$、$f_1,\ldots,f_m\in X^*$、$\epsilon>0$，存在 $x\in B_X$ 使
$$
|f_i(x)-x^{**}(f_i)|<\epsilon\qquad(i=1,\ldots,m).
\tag{23.1}
$$

**证明。** 定义有限维线性映射 $T(x)=(f_1(x),\ldots,f_m(x))\in\mathbb F^m$，目标为 $y=(x^{**}(f_i))_i$。在该有限维空间上取 Euclidean 范数。闭包 $\overline{T(B_X)}$ 关于实系数的凸组合封闭，在复情形也如此。若 $y\notin\overline{T(B_X)}$，取后者中距 $y$ 最近的点 $z$，其存在性由该集合非空、闭且有界得到。对 $w\in\overline{T(B_X)}$，沿 $z+t(w-z)$（$0\le t\le1$）对到 $y$ 的距离平方在 $t=0$ 取右导数。由最小性得到
$$
\operatorname{Re}\sum_{i=1}^m\overline{(y_i-z_i)}(w_i-z_i)\le0.
$$
令 $g=\sum_i\overline{(y_i-z_i)}f_i\in X^*$。上式取 $w=T(x)$，可知对所有 $x\in B_X$，$\operatorname{Re}g(x)\le\operatorname{Re}\sum_i\overline{(y_i-z_i)}z_i$。将右端的 $z_i$ 替换为 $y_i$，所得表达式增加正数 $\|y-z\|^2$，替换后的表达式为 $\operatorname{Re}x^{**}(g)$。因此
$$
\operatorname{Re}x^{**}(g)>\sup_{x\in B_X}\operatorname{Re} g(x)=\|g\|.
$$
最后一个等号来自单位球的相位不变性。给定 $x\in B_X$ 且 $g(x)\ne0$，取单位标量 $\zeta=\overline{g(x)}/|g(x)|$，便有 $\operatorname{Re}g(\zeta x)=|g(x)|$，而 $\zeta x\in B_X$。实情形即选取适当的符号。另一方面，$\operatorname{Re}x^{**}(g)\le\|x^{**}\|\|g\|\le\|g\|$，矛盾。因此 $y$ 在闭包中，故可用有限维范数任意逼近，从而得到 (23.1)。

**推论 23.3（反身性与弱紧单位球）。** $X$ 反身当且仅当 $B_X$ 在弱拓扑下紧。

**证明。** $J$ 保持范数，且按 $Jx(f)=f(x)$，将 $B_X$ 连同其弱拓扑同胚地映至 $J(B_X)$ 上的弱星子空间拓扑。若 $X$ 反身，$J(B_X)=B_{X^{**}}$，定理 23.1 应用于 $X^*$ 给出弱紧性。反之，若 $B_X$ 弱紧，其像是 Hausdorff 弱星球中的紧子集，因而闭；又由定理 23.2 稠密，因而等于整个闭单位球，由齐次性得 $J(X)=X^{**}$。

**例 23.4（弱星收敛而非范数收敛）。** $c_0^*=\ell^1$，故 $c_0^{**}=\ell^\infty$，其典范像是原来的 $c_0$。令 $s_n=(1,\ldots,1,0,\ldots)$ 前 $n$ 项为 $1$，$\mathbf 1$ 为常数序列。对任意 $f\in\ell^1$，$\sum_{j\le n}f_j\to\sum_j f_j$，因而 $J s_n\to\mathbf 1$ 弱星成立；但 $\|s_n-\mathbf 1\|_\infty=1$。这是定理 23.2 的一个具体实例，亦说明对每个有限组坐标取值的逼近并不蕴含在单位球上的一致逼近。序列空间的对偶可先在有限支撑序列上测试得到系数。$c_0$ 的有限支撑序列范数稠密，在有限多个坐标选单位相位，使各项配对值均为非负实数，便得到系数的 $\ell^1$ 界。对 $\ell^1$ 则逐个测试单位坐标向量，得到系数的 $\ell^\infty$ 界。

## 习题

<div data-mb-exercise="ch23-ex01">

**习题 23.1。** 在 $X=\ell^1(\mathbb N)$、$X^*=\ell^\infty(\mathbb N)$ 中证明：在共同的范数有界球内，逐坐标收敛蕴含弱星收敛；在没有共同范数界时此蕴含可失败。构造一个序列说明。

</div>

<div data-mb-exercise="ch23-ex02">

**习题 23.2。** 在 $\ell^\infty$ 中令 $g_n(k)=\mathbf 1_{\{k\ge n\}}$。证明 $g_n$ 弱星趋零，但并不弱趋零。提示：在收敛序列的子空间上取极限泛函。

</div>

<div data-mb-exercise="ch23-ex03">

**习题 23.3。** 取 $I=\mathcal P(\mathbb N)$、$X=\ell^1(I)$，其中每个绝对可和族只有可数支撑。构造 $B_{X^*}$ 中一个没有弱星收敛子列的序列，并解释为什么它没有否定定理 23.1。

</div>

<div data-mb-exercise="ch23-ex04">

**习题 23.4。** 对例 23.4 的 $\mathbf1$ 和任意固定的 $f_1,\ldots,f_m\in\ell^1$，给出满足 (23.1) 的显式选取方法，并证明原空间中不可能存在弱极限 $s$ 满足全部坐标取值条件。

</div>

<div data-mb-exercise="ch23-ex05">

**习题 23.5。** 设 $\Lambda:X^*\to\mathbb F$ 对 $\mathbb F$ 线性。证明 $\Lambda$ 弱星连续，当且仅当存在 $x\in X$ 使 $\Lambda(f)=f(x)$。说明如何通过有限维线性映射刻画弱星基本邻域。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
