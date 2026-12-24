# 第三十九章　圆锥曲线有四个公共点，是否也一定有四条实公切线

两条圆锥曲线的公共点由两个二次方程控制，公切线则是对偶射影平面中的公共点。因此可以沿用上一章的同时对角化，把四条复公切线精确算出来。实结构却多出一个变化：对偶二次式含逆广义特征值，使公共点与公切线的实数目不必相等。为了补上实广义谱不全实的情况，我们还将计算共轭特征值导致的二维实块。

## 39.1 把切线看成对偶平面中的点

对非退化对称矩阵 $A$，若 $x$ 是 $C_A$ 上的点，则该点切线为 $x^{\mathsf T}Ay=0$。用非零列向量 $\ell$ 表示射影直线 $\ell^{\mathsf T}y=0$，上述切线条件等价于 $\ell\propto Ax$，即 $x\propto A^{-1}\ell$。代回圆锥曲线方程，得到对偶曲线的方程

$$
\boxed{\ell^{\mathsf T}A^{-1}\ell=0.}
\tag{39.1}
$$

反过来只要该式成立，$A^{-1}\ell$ 就确定一个唯一切点，所以无遗漏。由此，两条圆锥曲线的公切线是对偶平面中 $C_{A^{-1}}$ 与 $C_{B^{-1}}$ 的公共点。这里对偶坐标的变换与原向量相反：若原坐标变换为 $x=P x'$，则 $\ell'=P^{\mathsf T}\ell$；因而在原同时对角基中，使用相应的对偶基就可直接使用逆对角矩阵。

沿[上一章](38_conic_pencil_generalized_eigenvalues_and_self_polar_triangle.md)的简单广义谱假设，$A$、$B$ 具有 (38.1) 的形式，逆矩阵分别是 $\operatorname{diag}(a_i^{-1})$、$\operatorname{diag}((a_i\lambda_i)^{-1})$。其对偶广义特征值为 $1/\lambda_i$，同样互异而非零。上一章的四个横截公共点结论马上表明原曲线有四条不同的复公切线。

## 39.2 实广义谱下直接算平方坐标

令 $z_i=\ell_i^2/a_i$。两条对偶曲线的方程成为

$$
\sum_i z_i=0,\qquad \sum_i z_i/\lambda_i=0 .
$$

上一章的向量 $d$ 满足 $\sum_i d_i=\sum_i\lambda_i d_i=0$；故此处解空间由 $(\lambda_i d_i)_{i=1}^3$ 生成。因此

$$
\boxed{(\ell_1^2,\ell_2^2,\ell_3^2)
\propto (a_1\lambda_1 d_1,\ a_2\lambda_2 d_2,\ a_3\lambda_3 d_3).}
\tag{39.2}
$$

在复平面中各分量非零，开方仍给四条不同射影切线。公切线上的两个切点也不同：若在同一点 $x$ 相切，则该点既为两圆锥曲线的公共点，且两切线重合，与上一章的横截性矛盾。

若所有谱值均实、实基已选好，则有实公切线恰当且仅当 (39.2) 的三个比例分量同号；同号时有四条，否则一条也没有。由于 $\operatorname{sgn}(1/a_i)=\operatorname{sgn}(a_i)$，公共点条件 (38.3) 可比较为 $a_i d_i$ 同号。因而当三个 $\lambda_i$ 同号，公共点与公切线实数目相同。如果它们混号，则两种同号条件不能同时成立。

**例 39.1。** 取 $A=\operatorname{diag}(1,-1,1)$、$B=\operatorname{diag}(-1,-2,3)$。广义谱为 $(-1,2,3)$，故 $d=(1,-4,3)$。原公共点平方比例为 $(1,4,3)$，所以存在四个实公共点。而公切线平方比例为 $(-1,8,9)$，混号，因此没有任何实公切线。若改为 $A=\operatorname{diag}(-1,-1,1)$、$B=\operatorname{diag}(1,-2,3)$，广义谱仍相同，但公共点平方比例为 $(-1,4,3)$，没有实公共点；公切线平方比例为 $(1,8,9)$，有四条实公切线，分别为 $[1:\pm2\sqrt2:\pm3]$。两种例子中的非退化实二次式均不定，故所讨论的并非空的实圆锥曲线。

## 39.3 一对非实广义特征值如何形成实二次块

对于实对称 $A,B$、$A$ 可逆，简单广义谱还有一种可能：一对非实共轭 $\alpha\pm i\beta$（$\beta\ne0$）和一个实根 $\lambda$。在复向量空间中取谱值 $\alpha+i\beta$ 的特征向量 $v=u+iw$，另外两个分别由 $\bar v$ 及真实特征向量 $e$ 代表。上一章的双线性正交给 $v^{\mathsf T}A\bar v=0$，即 $u^{\mathsf T}Au+w^{\mathsf T}Aw=0$，且 $v^{\mathsf T}Av\ne0$。乘 $v$ 一个非零复数，可使 $v^{\mathsf T}Av=2$；此时取其新实部、虚部，就有

$$
u^{\mathsf T}Au=1,\qquad w^{\mathsf T}Aw=-1,\qquad u^{\mathsf T}Aw=0.
$$

同时 $u,w$ 都与 $e$ 关于 $A$ 正交，且 $e^{\mathsf T}Ae\ne0$，以实倍数把其归一为 $\varepsilon=\pm1$。由 $T(u+iw)=(\alpha+i\beta)(u+iw)$ 得 $Tu=\alpha u-\beta w$、$Tw=\beta u+\alpha w$，所以在实基 $(u,w,e)$ 中得到

$$
A=\begin{pmatrix}1&0&0\\0&-1&0\\0&0&\varepsilon\end{pmatrix},
\qquad
B=\begin{pmatrix}\alpha&\beta&0\\\beta&-\alpha&0\\0&0&\varepsilon\lambda\end{pmatrix}.
\tag{39.3}
$$

这是实合同标准形的这一谱型，而不是强求 $T$ 在实空间有三根独立实特征向量。因为 $B$ 非退化，$\lambda\ne0$。

在此坐标中公共点 $[x:y:z]$ 满足

$$
x^2-y^2+\varepsilon z^2=0,\qquad
2\beta xy+\varepsilon(\lambda-\alpha)z^2=0 .
$$

第二个式子是 $B$ 二次式减去 $\alpha$ 倍的 $A$ 式。若 $z=0$，则 $x^2=y^2$ 且 $xy=0$，无非零解；故在实射影平面可以归一 $z=1$。此时两个方程等价于复数平方方程

$$
(x+iy)^2=-\varepsilon-i\,\frac{\varepsilon(\lambda-\alpha)}{\beta}.
\tag{39.4}
$$

这里 $x,y$ 为实数。右端非零，恰有两个不同复平方根；从每个根取其实部和虚部，就得到两个不同的实公共点（因为 $z=1$ 的归一化固定了整体比例）。另外两个公共点则是非实共轭的一对，复总数仍为四。

## 39.4 同一非实谱型下也恰有两条实公切线

在 (39.3) 的对偶坐标里，$A^{-1}=A$，$B^{-1}$ 的左上块为原块除以 $\alpha^2+\beta^2$，因为原块平方为该数乘二阶单位阵；第三对角元为 $\varepsilon/\lambda$。所以 $A^{-1},B^{-1}$ 又满足相同实标准形，只需作替换

$$
(\alpha,\beta,\lambda)\longmapsto\left(
\frac{\alpha}{\alpha^2+\beta^2},
\frac{\beta}{\alpha^2+\beta^2},
\frac1\lambda\right).
$$

此处第二项仍非零。由 (39.4) 的同一求解过程，两条对偶曲线也恰有两个不同实公共点，即原曲线恰有两条不同的实公切线。于是，在非奇异且广义谱简单这一前提下，实公共点和实公切线的数目各可为零、二或四。三根全实的情况由平方比例的符号判定；一对非实共轭根的情况下两者都为二。重特征值、曲线相切、退化圆锥曲线等情况不能直接套用这一计数。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 取 $A=\operatorname{diag}(1,-1,1)$、$B=\operatorname{diag}(1,-2,3)$。计算其全部实公切线，并选择其中一条，分别求两个切点，验证二者不同。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 取 $A=\operatorname{diag}(1,1,-1)$、$B=\operatorname{diag}(1,2,-3)$。判断有多少实公共点与多少实公切线，并给出所用平方比例。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 用 $A=\operatorname{diag}(1,-1,1)$、$B=\operatorname{diag}(-1,-2,3)$ 验证实公共点的数目与实公切线数目不同，写出四个实公共点。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 取标准形 (39.3) 中 $\varepsilon=1,\alpha=0,\beta=1,\lambda=1$。求其两个实公共点的坐标平方及坐标符号关系，找出两条实公切线。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 证明在简单全实谱情况下，如果存在四个实公共点同时又存在四条实公切线，则三个广义特征值必须同号。反之若广义特征值同号，仅能断言两个实数目相等还是都为四？举例。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
