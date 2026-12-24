# 第四十二章　全旗标上的支配权：零次截面到底是谁的对偶

在三维全旗标上，可以用点与平面的入射方程直接算截面。维数升高后，若逐个写入射方程，最高权的方向反而容易埋在坐标中。这里换一种判法：把截面在标准旗标上的取值视为一条线，再问哪些不可约表示能够等变地落到这条线上。这样一眼就能辨认为什么出现对偶。最后从切空间各方向的权算出典范丛，将正次上同调消失归结到一个明确的正性条件。

## 42.1 用各层的商线标记线丛

设 $V=\mathbb C^n$，$n\ge2$，$G=\operatorname{GL}(V)$，$X=\operatorname{Fl}(V)$ 是全旗标簇。一个旗标写成

$$
 0=F_0\subset F_1\subset\cdots\subset F_n=V,\qquad \dim F_i=i.
$$

记 $L_i=F_i/F_{i-1}$，即每层的商线丛。对整数向量 $\lambda=(\lambda_1,\ldots,\lambda_n)$，定义

$$
 \mathcal L_\lambda=\bigotimes_{i=1}^n L_i^{-\lambda_i}.
$$

选标准旗标 $o$，其稳定子 $B$ 是上三角群，故纤维上的 $B$ 作用是对角字符 $-\lambda$。在线丛的编号中，共同平移各 $\lambda_i$ 只改变等变结构：$\bigotimes_i L_i=\det V$ 是底层平凡的常值线丛，但其 $G$ 作用是行列式。拆成旗标的行列式线记号就是

$$
 \mathcal L_\lambda=
 \left(\bigotimes_{i=1}^{n-1}(\det F_i^\vee)^{\lambda_i-\lambda_{i+1}}\right)
 \otimes(\det V^\vee)^{\lambda_n}.
$$

因为 $\det F_i^\vee$ 是第 $i$ 个 Grassmann 簇 Plücker 线丛的拉回，所以它的指数恰是两个相邻权坐标之差。限制到 $\operatorname{SL}(V)$ 时，共同平移不再改变等变结构。

## 42.2 在标准旗标取值是一个等变映射

记 $V_\lambda$ 是最高权为 $\lambda$ 的不可约有理 $G$ 模，约定上三角幺幂群固定最高权线。它只在 $\lambda_1\ge\cdots\ge\lambda_n$ 时存在，这时称 $\lambda$ 支配。与[第五章](05_highest_weight_classification_for_sl_n.md)的 $\operatorname{SL}_n$ 记号相比，$\operatorname{GL}_n$ 额外记住共同平移给出的行列式扭转。

**定理（零次 Borel–Weil 的对偶方向）。** 对支配 $\lambda$，有 $H^0(X,\mathcal L_\lambda)\simeq V_\lambda^\vee$；若 $\lambda$ 不支配，零次截面为零。

**证明。** 取任一不可约有理 $G$ 模 $W$。一个等变映射 $T:W\to H^0(X,\mathcal L_\lambda)$ 在 $o$ 取值，就得到 $\phi:W\to(\mathcal L_\lambda)_o$ 的 $B$-等变映射。反过来，给定 $\phi$，定义相应截面在 $go$ 处的值为 $g\phi(g^{-1}w)$。若把 $g$ 换成 $gb$，$B$-等变性抵消 $b$，值不变；在商映射 $G\to X$ 的局部截面上，这个表达式是正则的。这样的局部截面可由大胞上的三角分解给出，平移大胞覆盖全簇。这两个操作彼此互逆。

因此，$W$ 在全局截面里的重数由 $\operatorname{Hom}_B(W,\mathbb C_{-\lambda})$ 给出。对偶化后，它等同于 $W^\vee$ 中上三角幺幂群固定、且权等于 $\lambda$ 的空间。由最高权理论，这个空间只在 $W^\vee$ 的最高权为 $\lambda$ 时非零，而且恰为一维。全局截面是有限维有理表示，复数域上的 $\operatorname{GL}(V)$ 完全可约，故所得到的重数决定整个零次截面。

例如 $\lambda=(1,0,\ldots,0)$ 时，线丛是第一条直线的对偶，其截面就是 $V^\vee$，不是 $V$。这是一眼能检验符号的例子。

## 42.3 典范丛把弱支配的不等式变成严格正性

令 $\kappa_i=n+1-2i$，例如 $n=4$ 时是 $(3,1,-1,-3)$。

**命题（典范丛与支配权的正次消失）。** 有 $K_X\simeq\mathcal L_{-\kappa}$。若 $\lambda$ 支配，则 $H^j(X,\mathcal L_\lambda)=0$ 对所有 $j>0$ 成立。

**证明。** 在 $o$ 的切空间 $\mathfrak{gl}(V)/\mathfrak b$ 中，下三角矩阵方向 $E_{ji}$（$i<j$）的权是 $\varepsilon_j-\varepsilon_i$。因此余切顶外幂的权是 $\sum_{i<j}(\varepsilon_i-\varepsilon_j)=\kappa$。$B$ 的幺幂部分在线上只能平凡作用，所以纤维字符已确定这个 $G$-等变线丛。按本章编号，就是 $\mathcal L_{-\kappa}$。

若 $\lambda$ 支配，则 $\lambda+\kappa$ 的每个相邻差至少为二。在 42.1 的行列式表达里，所有 Plücker 指数都严格为正。全旗标簇是各 Grassmann 簇乘积中的闭入射子簇，外张量的正次 Plücker 线丛为丰沛线丛，限制仍丰沛。行列式的常值因子不影响底层线丛的丰沛性。于是

$$
 \mathcal L_\lambda\simeq K_X\otimes\mathcal L_{\lambda+\kappa}
$$

满足复数域上光滑射影簇的 Kodaira 消失定理，得到所需结论。

这里用了复数域和 Kodaira 消失。即使某个相邻差恰等于零，$\mathcal L_\lambda$ 本身并不必丰沛，但在写成典范丛乘另一个线丛之后，担任正性角色的 $\mathcal L_{\lambda+\kappa}$ 仍然满足条件。下一章将一般整数权搬到这个已算完的支配区域。

## 习题

<div data-mb-exercise="ch42-ex01">

当 $n=4$、$\lambda=(4,2,2,-1)$ 时，用三个 Plücker 线丛和一个常值行列式因子写出 $\mathcal L_\lambda$。指出哪个 Plücker 方向没有进入。

</div>

<div data-mb-exercise="ch42-ex02">

分别算出 $\lambda=(1,0,\ldots,0)$ 与 $\lambda=(1,\ldots,1,0)$ 的零次截面。再说明把第二个权所有坐标同时加三，给表示变换了什么。

</div>

<div data-mb-exercise="ch42-ex03">

在四维全旗标簇上重新求典范丛的纤维字符与线丛指标，并求簇的维数。对 $\lambda=(2,2,2,2)$，列出应用 Kodaira 消失时的丰沛线丛的三个 Plücker 指数。

</div>

<div data-mb-exercise="ch42-ex04">

当 $n=3$、$\lambda=(1,0,1)$ 时，为什么没有零次截面？请用标准旗标取值解释，而不仅是照搬结论。

</div>

<div data-mb-exercise="ch42-ex05">

设 $n=4$，$\lambda=(3,1,1,0)$。求唯一可能的非零上同调次数、该表示相对上三角群的最高权，并以 Weyl 维数公式算出维数。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
