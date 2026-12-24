# 第三十六章　第二基本形式的方程里，为什么能多留一份梯度

对一个极小超曲面，平均曲率等于零并不表示每个方向都不弯。若想直接控制曲率总量，需要对整个第二基本形式作一次 Laplace 运算。这会给出一个负的四次项；而极小条件还让曲率的协变导数成为无迹的对称三阶张量，额外赠出一部分正梯度。后者看似很小，却决定下一章能将曲率积分推到多高的指数。

## 36.1 交换两个协变导数，读出 Simons 等式

设 $\Sigma^n\subset\mathbb R^{n+1}$ 是光滑极小浸入，$n\ge2$。在局部任选单位法向，记第二基本形式为 $h$、形算子为 $S$、$u=|h|$，以及 $\Delta=\operatorname{div}\nabla$。曲率号取 $R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$，故球面为正截面曲率。Gauss 与 Codazzi 关系在这个号下分别是
$$
R(X,Y)Z=h(Y,Z)SX-h(X,Z)SY,\qquad
(\nabla_Xh)(Y,Z)=(\nabla_Yh)(X,Z).
$$
由于 $h$ 对称，$T_{ijk}=(\nabla_{e_k}h)(e_i,e_j)$ 全对称；对 $\operatorname{tr}h=0$ 求导，知任意两个指标收缩都为零。

在一点取正交测地标架，同时令 $h$ 在该点对角化，主曲率为 $\kappa_i$。由 Codazzi、零散度和协变导数交换规则，
$$
(\Delta h)_{ij}
=\sum_k(\nabla_k\nabla_i h)_{kj}
=-\sum_k\left[h(R(e_k,e_i)e_k,e_j)+h(e_k,R(e_k,e_i)e_j)\right].
\tag{36.1}
$$
第一步将 $\nabla_k h_{ij}$ 改为 $\nabla_i h_{kj}$，交换后出现的散度项为 $\nabla_i(\nabla_j\operatorname{tr}h)=0$。在主标架中，对 $k\ne i$，括号取负后的两项分别是 $\kappa_k\kappa_i^2\delta_{ij}$ 和 $-\kappa_i\kappa_k^2\delta_{ij}$；$k=i$ 时为零。相加并用 $\sum\kappa_k=0$，得到
$$
\Delta h=-|h|^2h,\qquad
\tfrac12\Delta u^2=|\nabla h|^2-u^4 .
\tag{36.2}
$$
第一式是张量式，第二式来自和 $h$ 作内积再加上导数平方。将局部法向反过来，两式相容，$u^2$ 不依赖这一选择。这与[二次变分中的曲率势](08_normal_second_variation_and_catenoid_index.md)使用同一个 $|h|^2$，但这里算的是 $h$ 本身的方程。

## 36.2 普通 Kato 只用 Cauchy–Schwarz，改良项用了无迹条件

在 $u>0$ 的点，测地标架中
$$
\partial_k u=\frac{1}{u}\sum_i\kappa_iT_{iik},
\qquad
|\nabla u|^2\le \sum_{i,k}T_{iik}^2 .
$$
要比较这个和与完整的 $|\nabla h|^2$，记 $D_0=\sum_iT_{iii}^2$，$B_0=\sum_{i\ne k}T_{iik}^2$。全对称性使每个两指标相同的非对角项在全平方和里出现三次，因此 $|\nabla h|^2\ge D_0+3B_0$。对每个 $k$，无迹给 $T_{kkk}=-\sum_{i\ne k} T_{iik}$，由平方和不等式得到 $D_0\le(n-1)B_0$。故
$$
(n+2)(D_0+B_0)\le n(D_0+3B_0),\qquad
|\nabla h|^2\ge\left(1+\tfrac2n\right)|\nabla u|^2 .
\tag{36.3}
$$
若只用 $|\nabla u|\le|\nabla h|$，没有这项额外的 $2/n$，下一章即使把稳定性代进去，也不能吸收同样多的梯度。

## 36.3 正则化使零曲率的点也可以进入积分

由 (36.2)–(36.3)，在 $u>0$ 处有
$$
u\Delta u+u^4\ge\tfrac2n|\nabla u|^2 .
$$
然而 $u$ 在其零点不一定光滑。为后续积分，不删掉零点取极限，而取 $u_\varepsilon=(u^2+\varepsilon^2)^{1/2}$。在 $u>0$ 处 $|\nabla u_\varepsilon|\le|\nabla u|$，在 $u=0$ 处 $\nabla u_\varepsilon=0$；由 (36.2) 得到全域光滑不等式
$$
u_\varepsilon\Delta u_\varepsilon+u^2u_\varepsilon^2
\ge \tfrac2n|\nabla u_\varepsilon|^2.
\tag{36.4}
$$
这里第二项保留的是未正则化曲率 $u^2$，以便与下一步的稳定势项正好配对。等式左减右还含非负项 $u^2\varepsilon^2$，因此换零点的处理没有扔掉错误符号的项。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在主标架中固定 $i$，从 (36.1) 的两个曲率项分别求和，写出 $(\Delta h)_{ii}$。若误将第一个曲率项整体换号，会在哪里破坏简化？

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 对 $n=2$ 且 $u>0$，证明改良 Kato (36.3) 在极小曲面上恰为等号。提示：检查 Cauchy–Schwarz 的两向量是否必平行。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 在[乘积极小锥](18_spherical_links_and_minimal_cones.md)去顶点的部分使用 $u=\sqrt{n-1}/r$。直接求 $(u\Delta u+u^4)/|\nabla u|^2$，与 (36.3) 给出的下界比较。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 若某极小超曲面的第二基本形式在一个开集上协变平行，证明该处平坦。仅知道 $|h|$ 恒定时，Simons 等式还允许怎样的等式，为什么不能直接作同一个推论？

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 给出 (36.4) 左边减右边的精确表达式，并说明在零曲率点梯度项为什么不会因为除以 $u$ 而出现问题。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
