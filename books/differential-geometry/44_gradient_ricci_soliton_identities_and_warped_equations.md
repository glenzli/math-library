# 第四十四章　如果 Ricci 曲率可以被一个势函数的 Hessian 抵消，度量就会怎样随流演化

上一章研究了 Ricci 张量是度量常数倍的 Einstein 方程，这是一种曲率分布与度量缩放相容的情形。更灵活的情形是允许度量在缩放时还发生坐标变换，使 Ricci 张量与一个势函数的 Hessian 之和成为度量常数倍。这个条件定义梯度 Ricci 孤子，并且与 Ricci 流的自相似解直接相连。本章从微分恒等式推导孤子的标量曲率方程、不变的势函数组合和加权积分恒等式，最后将这些方程代入前章的翘曲几何，为计算具体非 Einstein 的稳态模型做好准备。

## 44.1 梯度孤子与自相似 Ricci 流

设 $(M^n,g)$ 为连通光滑黎曼流形，$u:M\to\mathbb R$ 为光滑函数，$\lambda\in\mathbb R$。梯度 Ricci 孤子方程取约定

$$
\operatorname{Ric}_g+\nabla^2u=\lambda g.
\tag{44.1}
$$

这里 $\nabla^2u(X,Y)=g(\nabla_X\nabla u,Y)$ 是 Hessian。若 $\lambda>0$，称收缩型；$\lambda=0$ 称稳态型；$\lambda<0$ 称扩张型。常值势函数使孤子恰为 Einstein 度量；但非恒定势不一定产生非 Einstein 度量，例如 Euclidean Gaussian 孤子。

采用 Ricci 流 $\partial_t g(t)=-2\operatorname{Ric}_{g(t)}$ 的符号约定。

**命题 44.1（自相似表示）。** 若 (44.1) 成立，在 $c(t)=1-2\lambda t>0$ 的区间内，令 $\phi_t$ 为从恒等映射起始的时间依赖向量场 $X_t=c(t)^{-1}\nabla_g u$ 的流。只要这些流映射存在，便有 Ricci 流解

$$
g(t)=c(t)\phi_t^*g.
\tag{44.2}
$$

**证明。** 利用随流的拉回微分公式与 $\mathcal L_{\nabla u}g=2\nabla^2u$，

$$
\partial_t(c(t)\phi_t^*g)
=\phi_t^*(-2\lambda g+2\nabla^2u)
=-2\phi_t^*\operatorname{Ric}_g.
$$

Ricci 作为 $(0,2)$ 张量在常数正缩放度量时不变：Levi-Civita 联络不变，Ricci 由曲率算子的迹得到；同时它和拉回相容。因此右边等于 $-2\operatorname{Ric}_{g(t)}$，证明公式。证毕。

如果 $M$ 不紧，须另外保证 $\nabla u$ 的流能存在到所声称的时间；局部孤子方程本身不能代替全局完备性分析。对平直 $\mathbb R^n$，取 $u(x)=\lambda |x|^2/2$，则 Hessian 为 $\lambda g$，Ricci 为零，给出 Gaussian 孤子。其自相似表达中坐标伸缩与度量伸缩相消，实际 Ricci 流度量保持平直且不变。由此也说明“收缩型”指的是自相似表示中的尺度符号，不等于每个流形点间距离都必随时间缩小。

## 44.2 标量曲率梯度和 Hamilton 常数

记 $R=\operatorname{Scal}_g$，Laplace 算子仍采用 $\Delta=\operatorname{div}\nabla$ 的符号。取 (44.1) 的迹得到

$$
R+\Delta u=n\lambda .
\tag{44.3}
$$

下面使用两条标准黎曼几何恒等式：缩并 Bianchi 恒等式 $\nabla^i\operatorname{Ric}_{ij}=\frac12\nabla_j R$；由协向量联络交换给出的 Hessian 散度公式 $\nabla^i\nabla_i\nabla_j u=\nabla_j\Delta u+\operatorname{Ric}_{jk}\nabla^k u$（这里 Hessian 的散度与上述式对应）。它们采用此前 Ricci 曲率的约定。

**定理 44.2（梯度与守恒恒等式）。** 梯度 Ricci 孤子满足

$$
dR=2\operatorname{Ric}(\nabla u,\cdot),\qquad
R+|\nabla u|^2-2\lambda u=C
\tag{44.4}
$$

其中 $C$ 为连通流形上的一个实常数。

**证明。** 对 (44.1) 取散度，因右侧平行，由上述两个恒等式及 (44.3) 得

$$
0=\frac12dR+d\Delta u+\operatorname{Ric}(\nabla u,\cdot)
=-\frac12dR+\operatorname{Ric}(\nabla u,\cdot).
$$

这正是第一式。再用 $d|\nabla u|^2=2\nabla^2u(\nabla u,\cdot)$，取第二式左侧的外微分：

$$
dR+2\nabla^2u(\nabla u,\cdot)-2\lambda du
=2(\operatorname{Ric}+\nabla^2u-\lambda g)(\nabla u,\cdot)
=0.
$$

连通性给其常值。证毕。

对 $\lambda\ne0$，可以通过给 $u$ 加常数来改变 $C$ 而不改变孤子方程；稳态 $\lambda=0$ 时该常数不受势平移影响。Gaussian 孤子的 $R=0$，$|\nabla u|^2=\lambda^2|x|^2=2\lambda u$，规范常数为零，核对了符号。

## 44.3 加权 Laplace 方程及闭流形稳态和扩张刚性

定义漂移 Laplace 算子

$$
\Delta_u h=\Delta h-\langle\nabla u,\nabla h\rangle_g
=e^u\operatorname{div}(e^{-u}\nabla h).
\tag{44.5}
$$

对于紧支撑光滑函数 $f,h$，它在加权测度 $e^{-u}dV_g$ 下是对称的，因为散度定理给

$$
\int f\Delta_u h\,e^{-u}dV_g
=-\int \langle\nabla f,\nabla h\rangle_g e^{-u}dV_g .
$$

闭流形上无需紧支撑条件。这不是原始 Laplace 算子在体积测度上的重新命名，必须同时保留漂移项和所配的测度。

**定理 44.3（孤子标量曲率的漂移方程）。** 有

$$
\boxed{\Delta_u R=2\lambda R-2|\operatorname{Ric}|^2.}
\tag{44.6}
$$

**证明。** 对 $dR=2\operatorname{Ric}(\nabla u,\cdot)$ 取散度，使用缩并 Bianchi：

$$
\begin{aligned}
\Delta R&=2(\nabla^i\operatorname{Ric}_{ij})\nabla^ju
+2\operatorname{Ric}_{ij}\nabla^i\nabla^ju\\
&=\langle\nabla R,\nabla u\rangle_g
+2\langle\operatorname{Ric},\lambda g-\operatorname{Ric}\rangle_g\\
&=\langle\nabla R,\nabla u\rangle_g+2\lambda R-2|\operatorname{Ric}|^2.
\end{aligned}
$$

移项得 (44.6)。证毕。

**推论 44.4。** 若 $M$ 为闭连通流形且 $\lambda\le0$，任一梯度 Ricci 孤子都是 Einstein 度量，势函数必为常值。

**证明。** 稳态 $\lambda=0$ 时在闭流形积分 (44.6)，用 (44.5) 得 $0=-2\int|\operatorname{Ric}|^2e^{-u}dV_g$，因严格正的测度和连续性，Ricci 恒零。于是 (44.1) 给 $\nabla^2u=0$，取迹及闭流形分部积分得 $\int|\nabla u|^2=0$，故 $u$ 常值。

扩张 $\lambda<0$ 时，令 $R_{\min}$ 为标量曲率最小值。在达到最小处 $dR=0,\Delta R\ge0$，(44.6) 及 $|\operatorname{Ric}|^2\ge R^2/n$ 给

$$
0\le2\lambda R_{\min}-2R_{\min}^2/n.
$$

由于 (44.3) 取原始体积积分有 $\int R\,dV_g=n\lambda\operatorname{Vol}(M)<0$，最小值严格负。故除以它时反向不等式，得到 $R_{\min}\ge n\lambda$。而平均值恰为 $n\lambda$，所以 $R\equiv n\lambda$。再由 (44.3) 得 $\Delta u=0$，闭流形上 $u$ 常值，于是 $\operatorname{Ric}=\lambda g$。证毕。

收缩型 $\lambda>0$ 时这个论证不能直接使用负的最小值推理，也不宣称所有闭收缩孤子均 Einstein。上述刚性同样不能自动推广到非紧区域，因为对无紧支撑函数作加权积分时可能产生边界项；下一章的稳态非紧例子将明确体现这种差别。

## 44.4 一维翘曲积上的孤子方程

设 $g=dr^2+f(r)^2 h$，切片维数 $m=n-1$，且 $u=u(r)$。由上一章翘曲联络，$\nabla u=u'T$ 和 $\nabla_XT=(f'/f)X$，故

$$
\nabla^2u(T,T)=u'',\quad
\nabla^2u(T,X)=0,\quad
\nabla^2u(X,Y)=u'\frac{f'}f g(X,Y).
$$

若切片满足 $\operatorname{Ric}_h=(m-1)kh$（$m\ge2$），或 $m=1$ 时 Ricci 恒零，结合第 43 章的 Ricci 分量，孤子方程等价于

$$
\boxed{
-m\frac{f''}{f}+u''=\lambda,\qquad
\frac{(m-1)(k-(f')^2)-ff''}{f^2}
+u'\frac{f'}f=\lambda.}
\tag{44.7}
$$

其中 $f>0$，在卷缩端点须单独检查平滑性。混合项本来为零，故这两条标量方程为完整条件。加权 Laplace 对径向函数 $w=w(r)$ 则化成

$$
\Delta_u w=w''+\left(m f'/f-u'\right)w'
=\frac{e^u}{f^m}(e^{-u}f^m w')' .
\tag{44.8}
$$

由此看见加权体积密度 $e^{-u}f^m$ 同时出现在漂移扩散算子和孤子势中。若 $u$ 常值，(44.7) 恢复前章 Einstein 方程。对 $m=1$ 的二维旋转曲面，两条 Ricci 项恰相同，这使稳态方程可以彻底积分，下一章将给出分类。

## 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** 对 $\mathbb R^n$ 的 Gaussian 孤子 $u=\lambda |x|^2/2$，求 (44.2) 中 $\phi_t$ 的显式形式，核对 Ricci 流度量保持不变。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 对任意梯度 Ricci 孤子，求 $\Delta_u u$ 与 $u$ 的关系，用到 (44.4) 中的常数 $C$。

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 若孤子本身 Einstein，$\operatorname{Ric}=\mu g$，且 $M$ 闭连通，证明 $\mu=\lambda$ 且 $u$ 常值。

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 对 $\mathbb R\times S^m$ 的普通乘积，球半径 $a$、$m\ge2$，取 $u(r)=br^2/2$，确定何时是梯度 Ricci 孤子，并计算常数 $C$。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 在翘曲度量 $dr^2+f(r)^2h$ 与径向势 $u(r)$ 下，求径向漂移调和方程 $\Delta_u w=0$ 的通解，并说明为何它不同于普通径向调和函数。

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
