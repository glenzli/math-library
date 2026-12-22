# 第十三章　用交替 Fourier 基算酉群上的迹矩

上一章把酉群的平方积分变成特征角的带权积分。权重正好是一个交替行列式的模平方，所以乘上这个行列式，就能把带权的对称函数变成无权的交替函数。普通 Fourier 基经过交替化以后仍容易逐项比较。这样算迹的平方平均时，不必在一大串矩阵元中寻找哪些项抵消：只要看某个整数频率被移走后，会不会撞上已经占用的位置。

## 13.1 从有权对称空间到无权交替空间

沿用 $V(z)=\det(z_j^{n-i})$。对严格递减的整数列 $\mathbf a=(a_1,\ldots,a_n)$，记
$$
D_{\mathbf a}(z)=\det(z_j^{a_i})_{i,j=1}^n .
$$
为构造对称函数，设 $\lambda=(\lambda_1,\ldots,\lambda_n)$ 是任意弱递减整数列，取 $a_i=\lambda_i+n-i$。定义
$$
s_\lambda(D(z))=\frac{D_{\mathbf a}(z)}{V(z)}
\tag{13.1}
$$
（先在特征值不同处定义）。它实际上延伸为对称 Laurent 多项式：取整数 $b\ge0$ 足够大，让所有 $a_i+b$ 非负，则 $(z_1\cdots z_n)^b D_{\mathbf a}$ 是交替多项式。它被每个 $z_i-z_j$ 整除，因此被 $V$ 整除。约掉 $V$ 后保留对称性，再乘回 $(z_1\cdots z_n)^{-b}$ 即得。若 $\lambda$ 非负，这就是通常的 Schur 多项式写法。这里仅需其作为函数的性质，并不预先使用不可约表示的分类。

**定理 13.1。** 这些 $s_\lambda$ 是 $\mathrm U(n)$ 平方可积类函数空间的正交归一基。

**证明。** 由 Weyl 积分公式，类函数用特征值写成带权的对称函数；反过来，给定对称函数可按特征值定义类函数，譬如将主辐角排序即可给出可测的选择。映射
$$
F\longmapsto \frac{V(z)}{\sqrt{n!}}F(D(z))
$$
等距到无权 $L^2(\mathbb T^n,\nu^{\otimes n})$ 中的交替子空间，即置换变量后只变相应的符号。其逆在 $V\ne0$ 处除以 $V/\sqrt{n!}$，零集可任意赋值（例如零）。所以只需证明这些 $D_{\mathbf a}/\sqrt{n!}$ 是交替空间的正交归一基。

严格递减的 $\mathbf a$ 有 $n!$ 种不同排列，行列式中的每项对应一种排列，符号为 $\pm1$，所以范数平方为 $n!$。不同严格递减列的指数集合不同，两个展开没有公共的 Fourier 单项式，故正交。为证完备，将普通 Fourier 单项式按所有变量置换作带符号的平均。这是交替空间的正交投影：它将任意函数送成交替函数、保留交替函数，并且每个置换算子的伴随是它的逆置换，而逆置换的符号不变，所以平均算子自伴。一个单项式若有重复指数，交替平均为零；若没有，经排序是某个 $D_{\mathbf a}$ 的常数倍。既然有限 Fourier 和在环面上稠密，其交替投影也在交替空间中稠密。归一化与 (13.1) 合起即证。$\square$

## 13.2 乘以迹，就是移动一次频率

对正整数 $m$，写 $p_m(z)=\sum_j z_j^m$。对任意整数列 $\mathbf a$（允许有重复值），有
$$
p_m(z)D_{\mathbf a}(z)=\sum_{i=1}^n D_{\mathbf a+m\mathbf e_i}(z),
\tag{13.2}
$$
其中 $\mathbf e_i$ 是只在位置 $i$ 有一个 $1$ 的整数列。展开行列式后，每个乘积给每一行恰分配一个列坐标。再乘 $\sum_j z_j^m$，相当于逐一选该乘积中的一行，把那行对应的指数增加 $m$；对所有项加总即得。若新指数重合，两个相同行使该项为零；否则排序后只改变行列式符号。

**定理 13.2（迹的二阶矩）。** 对 Haar 酉矩阵 $U$ 及正整数 $m,l$，
$$
\mathbb E\operatorname{tr}(U^m)=0,\qquad
\mathbb E\!\left[\operatorname{tr}(U^m)\overline{\operatorname{tr}(U^l)}\right]
=\begin{cases}
\min(m,n),&m=l,\\
0,&m\ne l.
\end{cases}
\tag{13.3}
$$

**证明。** $\operatorname{tr}(U^m)$ 在特征值坐标就是 $p_m$。将 $U$ 左乘 $cI$（$c\in\mathbb T$）不改变分布，却会给第一期望乘 $c^m$、第二期望乘 $c^{m-l}$，故只需处理 $m=l$。由 Weyl 积分公式，这个均方等于 $\lVert p_m V/\sqrt{n!}\rVert_{L^2(\nu^{\otimes n})}^2$。用 (13.2) 取原指数 $n-1,n-2,\ldots,0$。若被抬高的指数仍在 $\{0,\ldots,n-1\}$ 中，必与另一个原指数相撞，该项为零。恰有 $\min(m,n)$ 个原指数被抬高后超出这个区间。它们分别删去不同的原指数、补进一个新指数，因此是互不相同的指数集合。每个排序后的行列式除以 $\sqrt{n!}$ 都有范数一，且不同项正交；排序符号不影响范数。故均方为 $\min(m,n)$。$\square$

例如，对 $\mathrm U(2)$，一阶迹的均方是 $1$，二阶与更高阶都是 $2$。如果误把特征值当成两枚独立的均匀复数，一阶的均方也会算成 $2$；差别正来自上一章的特征角权重。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 设 $n=2$、$\lambda_1\ge\lambda_2$ 均为整数。由两阶行列式把 $s_\lambda$ 写成一个幂和乘 $(z_1z_2)^{\lambda_2}$，并求 $z_1=z_2$ 时的值。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 设 $h$ 为整数。求 $\int s_\lambda(U)\overline{(\det U)^h s_\mu(U)}\,\mathrm dU$，并说明负的 $h$ 在证明里为何没有障碍。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 在 $\mathrm U(3)$ 上，将 $\operatorname{tr}(U^2)$ 写为 $s_\lambda$ 的线性组合，并从组合直接算出均方。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 对复常数 $c_1,\ldots,c_M$，令 $Z(U)=\sum_{m=1}^M c_m\operatorname{tr}(U^m)$。求 $\mathbb E|Z|^2$ 和 $\operatorname{Var}(\operatorname{Re}Z)$。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 利用交替行列式，证明 $\int_{\mathrm U(n)}|\det(I+tU)|^2\,\mathrm dU=\sum_{k=0}^n|t|^{2k}$，其中 $t$ 可为任意复数。提示：将 $V$ 同时乘入所有 $k$ 个不同特征变量之积，再对这些变量选择求和。

</div>

[查看本章题解](SOLUTIONS.md#第十三章)
