# 第四十三章　把 Ricci 方向收缩成一个尺度方程，为何 Einstein 条件不必等于常截面曲率

一维底的翘曲积将各类截面曲率分成了两个简单表达式。如果进一步取 Ricci 迹，整个空间的 Einstein 方程也可以被压成尺度函数的一组普通微分方程。这不意味着所有方向的截面曲率已经相同：Ricci 曲率只记录一系列截面曲率的和，而切片本身的曲率张量仍然保留自由度。本章先推导 Ricci 与标量曲率，再分类由给定 Einstein 切片产生的一维尺度方程，并构造一个 Ricci 平坦却并不平坦的圆锥例子。最后利用同一个尺度因子写出体积和 Laplace 算子，使曲率比较与径向分析能够用一套公式相互验证。

## 43.1 翘曲积的 Ricci 张量

继续使用[第四十二章](42_warped_product_connections_and_sectional_curvature.md)的记号 $g=dr^2+f(r)^2h$，$T=\partial_r$，切片维数 $m\ge1$。Ricci 曲率约定为

$$
 \operatorname{Ric}_g(U,V)=\sum_{\alpha=0}^m g(R(E_\alpha,U)V,E_\alpha),
$$

其中 $E_\alpha$ 是任意 $g$ 标准正交基。

**命题 43.1（Ricci 与标量曲率）。** 有

$$
 \begin{aligned}
 \operatorname{Ric}_g(T,T)&=-m\frac{f''}{f},\\
 \operatorname{Ric}_g(T,X)&=0,\\
 \operatorname{Ric}_g(X,Y)&=\operatorname{Ric}_h(X,Y)
 -\big(ff''+(m-1)(f')^2\big)h(X,Y),\\
 \operatorname{Scal}_g&=\frac{\operatorname{Scal}_h}{f^2}
 -2m\frac{f''}{f}-m(m-1)\frac{(f')^2}{f^2}.
 \end{aligned}
 \tag{43.1}
$$

**证明。** 取 $h$ 标准正交基 $e_1,\ldots,e_m$，则 $g$ 基为 $T,f^{-1}e_i$。径向 Ricci 是所有径向平面的曲率和，由 (42.4) 得第一式。混合项 $g(R(e_i,T)X,e_i)$ 为零，因为 (42.3) 表明 $R(e_i,T)X$ 只沿径向，且 $R(T,T)=0$，故第二式成立。第三式的径向贡献 $g(R(T,X)Y,T)=-ff''h(X,Y)$；切片部分由 (42.3) 求迹得 $\operatorname{Ric}_h(X,Y)-(m-1)(f')^2h(X,Y)$，因为 $\sum_i h(X,e_i)h(e_i,Y)=h(X,Y)$。最后用同一组标准正交基对前三式取迹，得标量曲率公式。证毕。

特别要注意，切片方向的 Ricci 张量作用在 $X,Y$ 的自然提升上，其公式首项是 $\operatorname{Ric}_h(X,Y)$，不需要附加 $f^{-2}$。在单位于 $g$ 的切片向量上取值，才将它们各缩放 $f^{-1}$。

## 43.2 Einstein 条件的两个标量方程

设 $m\ge2$，且给定实常数 $k$ 使切片 Einstein：

$$
 \operatorname{Ric}_h=(m-1)k h.
$$

在二维切片中这已经是常 Gauss 曲率；在更高维中它只固定 Ricci 张量。

**定理 43.2（一维底 Einstein 方程）。** 给定实 $\lambda$，记 $C=\lambda/m$。翘曲积满足 $\operatorname{Ric}_g=\lambda g$ 的充要条件为

$$
 f''+C f=0,\qquad (f')^2+C f^2=k .
 \tag{43.2}
$$

**证明。** 径向 Ricci 方程由 (43.1) 等价于 $-mf''/f=\lambda$，即首式。切片 Ricci 方程是

$$
 (m-1)k-ff''-(m-1)(f')^2=\lambda f^2.
$$

用 $f''=-Cf$ 与 $\lambda=mC$ 化简，得 $(m-1)(k-(f')^2-Cf^2)=0$。因 $m\ge2$，得第二式。反向将两式代入 (43.1)，径向、混合、切片分量均正好符合 $\lambda g$。证毕。

沿首式，$\frac{d}{dr}((f')^2+Cf^2)=2f'(f''+Cf)=0$，故在连通区间上只需在一个点核对第二式即可。没有必要除以 $f'$；因此尺度函数出现驻点时这一推导仍然有效。

对 $C=0$，首式给 $f(r)=ar+b$，且 $a^2=k$；需要限制在 $f>0$ 的区间上。对 $C>0$，令 $\omega=\sqrt C$，首式的解为 $A\cos(\omega r)+B\sin(\omega r)$，其第二式要求 $\omega^2(A^2+B^2)=k$；正函数解故要求 $k>0$。对 $C<0$，令 $\omega=\sqrt{-C}$，可写 $f(r)=Ae^{\omega r}+Be^{-\omega r}$，条件为 $-4\omega^2AB=k$。这些写法按初值直接验证，并未自动保证端点光滑性或完备性。

## 43.3 常截面曲率与真正的非平坦 Einstein 例子

若切片 $h$ 具有常截面曲率 $k$，则 (43.2) 说明

$$
 K_g(T,X)=C,\qquad
 K_g(X,Y)=\frac{k-(f')^2}{f^2}=C.
$$

配合完整曲率张量 (42.3)，任意截面曲率都等于 $C$。但如果切片只满足 $\operatorname{Ric}_h=(m-1)k h$，截面公式改为

$$
 K_g(X,Y)=C+\frac{K_h(X,Y)-k}{f^2}.
 \tag{43.3}
$$

因此切片上截面曲率的偏差没有被 Einstein 方程消掉，而是按 $f^{-2}$ 缩放。

**例题 43.3（Ricci 平坦但非平坦的圆锥）。** 取 $N=S^2(1/\sqrt3)\times S^2(1/\sqrt3)$，$m=4$；每个因子半径平方为 $1/3$，截面曲率为 $3$，二维 Ricci 等于 $3$ 倍自身度量。直积 Ricci 张量为两因子的直和，故 $\operatorname{Ric}_h=3h=(m-1)h$，即 $k=1$。取 $f(r)=r,\ r>0$。由 (43.2) 以 $C=0$ 得 $\operatorname{Ric}_g=0$。然而切片中分别来自两因子的一个方向所张成的平面具有 $K_h=0$，所以沿它的锥截面曲率由 (43.3) 为 $-1/r^2$；若取来自同一因子的平面，则 $K_h=3$，锥截面曲率为 $2/r^2$。故这个五维度量是 Ricci 平坦但非平坦的。

注意这只构造开锥 $(0,\infty)\times N$。由于曲率在 $r\downarrow0$ 时无界，不能把锥尖当成一个平滑 Ricci 平坦点补入。

## 43.4 径向体积及 Laplace 方程

在切片的局部坐标写 $h$ 的矩阵，$g$ 的块对角矩阵为 $\operatorname{diag}(1,f^2h)$，故其行列式为 $f^{2m}\det h$。于是体积密度为

$$
 dV_g=f^m\,dr\,dV_h.
 \tag{43.4}
$$

特别地，若 $N$ 紧且 $r$ 在 $[a,b]\subset I$ 上，整个截段的体积是 $|N|_h\int_a^b f(r)^m\,dr$。

采用 Laplace–Beltrami 的符号 $\Delta=\operatorname{div}\operatorname{grad}$（在 Euclidean 空间为 $\sum_i\partial_i^2$）。

**命题 43.4（翘曲 Laplace 算子及径向调和函数）。** 对光滑函数 $u=u(r,y)$，

$$
 \Delta_gu=\partial_r^2 u+m\frac{f'}f\partial_r u+\frac1{f^2}\Delta_hu.
 \tag{43.5}
$$

特别地，径向函数 $u=u(r)$ 调和当且仅当存在实数 $A,B$ 使

$$
 u(r)=A+B\int_{r_0}^r f(s)^{-m}\,ds .
 \tag{43.6}
$$

**证明。** 使用坐标公式
$\Delta_gu=(\det g)^{-1/2}\partial_i((\det g)^{1/2}g^{ij}\partial_j u)$。逆矩阵为 $\operatorname{diag}(1,f^{-2}h^{-1})$，行列式平方根如 (43.4)。径向部分为 $f^{-m}\partial_r(f^m\partial_ru)$，切片部分为 $f^{-2}\Delta_hu$（在切片坐标微分时 $f$ 不变）。得到 (43.5)。若 $u$ 径向，调和方程等价于 $(f^mu')'=0$，在连通区间积分两次即得 (43.6)。证毕。

例如圆锥 $f=r$，$m\ge2$ 的径向调和函数为 $A+B'r^{1-m}$；$m=1$ 时为 $A+B\log r$。若 $f=e^r$，积分给 $A+B'e^{-mr}$。这些都是开翘曲积上的局部或全区间解，是否能跨过端点延拓或满足指定边界值，取决于尺度函数及使用的区间。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 取 $h$ 为单位 $S^m$ 的度量，$m\ge2$，$f(r)=\sin r$。利用 (43.2) 求 Einstein 常数，再求标量曲率。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 令 $h$ 为平直 $m$ 维环面度量，$m\ge2$，$f=e^{ar}$，$a>0$。计算 $\lambda$、$C$，并判明是否具有常截面曲率。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 核对例题 43.3 中圆锥的 Ricci 曲率确为零：对一个切片单位方向，把其与径向、同因子、不同因子方向的截面曲率逐项相加。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 对紧的 $m$ 维切片 $N$、$m\ge2$，尺度 $f(r)=r$，计算截段 $[a,b]\times N$（$0<a<b$）的体积，及满足边界值 $u(a)=0,u(b)=1$ 的径向调和函数。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 若 $h$ 为 Einstein 切片且 $k=-1$，希望总度量满足 $\operatorname{Ric}_g=-m g$。验证 $f(r)=\cosh r$ 与 (43.2) 相容，计算截面平面的曲率（用 $K_h$ 表示）及径向 Laplace 算子。

</div>
