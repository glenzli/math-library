# 第一百二十六章　复环面的平坦 Hodge 结构与周期

一个紧 Kähler 流形不一定是射影流形。复环面提供了理解区别的一组重要例子：所有复环面都有自然的平坦 Kähler 度量，然而只有其中具有某种整性条件的才具有正线丛。这里先把环面的复结构、常系数形式与积分周期用线性代数写出来，为下一章的极化判据作准备。

## 126.1　格与紧复流形

设 $V=\mathbb C^g$，视为实维 $2g$ 的向量空间，并记 $Jv=iv$。一个满格 $\Lambda$ 是由实线性无关的 $2g$ 个向量 $\lambda_1,\ldots,\lambda_{2g}$ 生成的整数加法群。其作用 $z\mapsto z+\lambda$ 是自由、适当不连续的：任意有界集与自身的平移相交只可能对应有界的格向量，而有界区域含有限个格向量。商
$$
                               T=V/\Lambda
$$
因此继承复流形结构。闭基本平行多面体在商中覆盖 $T$，所以 $T$ 紧。乘法在此处只指平移群的加法结构，并没有假设 $\Lambda$ 在乘 $i$ 后保持不变。

在 $V$ 上任选正常数 Hermitian 矩阵 $h$，对应平坦度量及常系数严格正 $(1,1)$ 形式。它们在平移下不变，故下降为 $T$ 上的 Kähler 度量及 Kähler 形式。进一步，任何平移不变的 Hermitian 度量都是平坦 Kähler 度量，因为其系数是常数。

若 $\Lambda'$ 是另一个满格，而 $A:V\to V'$ 是复线性同构，且 $A\Lambda=\Lambda'$，则 $A$ 下降为复环面同构。反过来，每个全纯映射 $F:V/\Lambda\to V'/\Lambda'$ 都由仿射复线性映射 $z\mapsto Az+b$ 下降而来，其中 $A\Lambda\subseteq\Lambda'$。为证明后者，先把 $F$ 与全局覆盖 $V\to T$ 复合，由 $V$ 单连通提升到 $V'$ 中的全纯映射 $\widetilde F$；对每个 $\lambda\in\Lambda$，差 $\widetilde F(z+\lambda)-\widetilde F(z)$ 落在离散格 $\Lambda'$，由连通性为常向量。所以 $D\widetilde F$ 是 $\Lambda$ 周期的全纯矩阵函数，在紧基本区域上有界，在整个 $V$ 上有界。沿各复坐标线应用 Liouville 定理，矩阵各项为常数，故 $\widetilde F(z)=Az+b$。特别地，固定零点的映射恰好由复线性映射诱导；一个双全纯映射的 $A$ 必为复线性同构并将格映成格。

## 126.2　常系数形式给出全部调和代表

取格基给实坐标 $z=\sum_{a=1}^{2g} x_a\lambda_a$，其中各 $x_a$ 在商中模整数。对应的 $dx_a$ 是全局定义的平坦实一形式。平坦度量的 Laplace 算子在这些坐标的常系数形式基上逐系数作用；例如函数的正 Laplace 算子为 $-\sum G^{ab}\partial_{x_a}\partial_{x_b}$，其中 $G=(G_{ab})$ 是正定实度量矩阵，$G^{ab}$ 为其逆矩阵元。对任意光滑周期系数函数 $f$ 展成 Fourier 级数，
$$
                  f(x)=\sum_{k\in\mathbb Z^{2g}}\widehat f(k)
                                          e^{2\pi i k\cdot x}.
$$
Laplace 特征值为 $4\pi^2 k^{\mathsf T}G^{-1}k$，仅在 $k=0$ 时为零。因此形式为调和当且仅当每个系数为常数。Kähler 恒等式给 $\Delta_d=2\Delta_{\bar\partial}$，所以 Dolbeault 调和形式也恰好是相应型别的常系数形式。由第六十六章的 Hodge 定理，
$$
            H^{p,q}_{\bar\partial}(T)\simeq
                   \bigwedge^p V^{1,0*}\otimes
                   \bigwedge^q V^{0,1*},\qquad
            h^{p,q}(T)=\binom gp\binom gq .
\tag{126.1}
$$
这里 $V^{1,0*}$ 表示复线性协向量空间，$V^{0,1*}$ 表示其共轭空间。超出 $0\le p,q\le g$ 时相应维数为零。同理实 de Rham 上同调环为常系数实形式的外代数，其中楔积本身就是乘法代表。特别地 $b_j=\binom{2g}j$，符合按 $p+q=j$ 求和的二项式恒等式。

此外 $dz_1\wedge\cdots\wedge dz_g$ 是在所有点非零的全纯顶次形式，故 $K_T$ 平凡。环面上的全纯函数只为常数，所以所有全纯顶次形式都为这一形式的常数倍。

## 126.3　整数周期与形式的型别

常系数实二形式 $\eta$ 可由实交错双线性形式 $E(v,w)=\eta(v,w)$ 表达；在格坐标中写为
$$
                  \eta=\sum_{a<b} E(\lambda_a,\lambda_b)
                                      \,dx_a\wedge dx_b .
$$
坐标二维子环面（其余坐标固定为零）上按给定坐标方向积分，只有对应的一项贡献，积分值为 $E(\lambda_a,\lambda_b)$。这些二维子环面的整数同调类生成 $H_2(T,\mathbb Z)$：将实环面识别为 $(\mathbb R/\mathbb Z)^{2g}$，用每个圆的一点和一条开边给乘积 CW 分解，细胞边界为零，二阶细胞正是不同两坐标圆的乘积。因而常系数形式的上同调类为整类的充要条件是
$$
                        E(\lambda,\mu)\in\mathbb Z
                              \quad(\lambda,\mu\in\Lambda).
\tag{126.2}
$$
这里整类指来自整数上同调到实 de Rham 上同调的像。其充分性可用乘积圆的整数上同调基 $[dx_a]\smile[dx_b]$ 直接看出。

对于实二形式，具有 $(1,1)$ 型等价于
$$
                                E(Jv,Jw)=E(v,w).
\tag{126.3}
$$
确实，复化的实切空间分为 $J$ 的 $i$、$-i$ 两特征空间。若 (126.3) 成立，取 $v,w$ 都来自同一特征空间，左边为 $-E(v,w)$，迫使它为零，消去了 $(2,0)$ 和 $(0,2)$ 成分。反之，异特征空间的特征值乘积为 $1$，故 $(1,1)$ 形式满足 (126.3)。在 (126.3) 下，二次测试 $E(v,Jv)>0$ 对一切非零实切向量 $v$ 成立，正是实 $(1,1)$ 形式的严格正性。这样，Kähler 整性问题被化成实交错矩阵的整数条件、型别条件及正定性条件。

## 126.4　椭圆环面的周期归一化

对于 $g=1$，设 $\Lambda=\mathbb Z+\tau\mathbb Z$，$\tau=a+ib$、$b>0$。格坐标 $z=x+\tau y$，有
$$
               \frac i2 dz\wedge d\bar z=b\,dx\wedge dy .
$$
故 $\eta=\frac{i}{2b}dz\wedge d\bar z=dx\wedge dy$ 是严格正的整 $(1,1)$ 形式。一般 $g$ 维乘积 $\prod_j\mathbb C/(\mathbb Z+\tau_j\mathbb Z)$ 上，令 $\eta_j$ 为各因子这一形式的拉回，则 $\sum_j\eta_j$ 仍严格正且整；其正性来自任意非零向量至少有一个非零坐标。但对于一般格，(126.3) 是额外方程，未必有满足条件的非零整交错矩阵；这正是下一章 Riemann 形式问题的来源。

## 习题

<div data-mb-exercise="ch126-ex01">

**练习 126.1。** 证明复环面 $T=\mathbb C^g/\Lambda$ 的所有全纯 $(1,0)$ 形式都是 $dz_j$ 的常系数线性组合。

</div>

<div data-mb-exercise="ch126-ex02">

**练习 126.2。** 计算复维 $3$ 的复环面的 $h^{2,1},h^{1,1},h^{3,0}$ 及 $b_3$，并核对 $b_3$ 的 Hodge 求和公式。

</div>

<div data-mb-exercise="ch126-ex03">

**练习 126.3。** 在实维 $4$ 的标准格环面上取 $J\partial_{x_1}=\partial_{x_2}$、$J\partial_{x_3}=\partial_{x_4}$。判断 $\eta=dx_1\wedge dx_3+dx_2\wedge dx_4$ 是否是整 $(1,1)$ 类、是否严格正。

</div>

<div data-mb-exercise="ch126-ex04">

**练习 126.4。** 设 $T=\mathbb C/(\mathbb Z+i\mathbb Z)$，求固定零点的全纯自同构的全部可能，及所有固定零点的全纯自映射。

</div>

<div data-mb-exercise="ch126-ex05">

**练习 126.5。** 在两个椭圆环面的乘积上，令 $\eta_1,\eta_2$ 为归一化整形式。判断 $a\eta_1+b\eta_2$ 的整性与严格正性，并计算 $\int_T(a\eta_1+b\eta_2)^2$。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十六章)
