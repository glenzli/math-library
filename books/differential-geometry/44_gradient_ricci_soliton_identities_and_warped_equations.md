# 第四十四章　如果 Ricci 曲率可以被一个势函数的 Hessian 抵消，度量就会怎样随流演化

Einstein 度量的 Ricci 张量为度量的常数倍。若允许在度量缩放之外同时进行微分同胚变换，则相应的自相似 Ricci 流与梯度 Ricci 孤子方程相关。本章推导该方程的标量曲率及势函数恒等式，建立加权积分和闭流形刚性结论，并将其应用于一维底的翘曲度量。

## 44.1 梯度孤子与自相似 Ricci 流

设 $(M^n,g)$ 为连通光滑无边界黎曼流形（$n\ge1$），$u:M\to\mathbb R$ 为光滑函数，$\lambda\in\mathbb R$。梯度 Ricci 孤子方程取约定

$$
\operatorname{Ric}_g+\nabla^2u=\lambda g.
\tag{44.1}
$$

其中 $\nabla^2u(X,Y)=g(\nabla_X\nabla u,Y)$ 是 Hessian。当 $\lambda>0$ 时，称为收缩型孤子；$\lambda=0$ 时称为稳态孤子；$\lambda<0$ 时称为扩张型孤子。势为常函数时，该孤子方程就是 Einstein 方程；反之，非恒定势并不排除 Einstein 度量，例如 Euclidean Gaussian 孤子。

采用 Ricci 流 $\partial_t g(t)=-2\operatorname{Ric}_{g(t)}$ 的符号约定。

**命题 44.1（自相似表示）。** 若 (44.1) 成立，在含 $t=0$ 且满足 $c(t)=1-2\lambda t>0$ 的时间区间内，令 $\phi_t$ 为从恒等映射起始的时间依赖向量场 $X_t=c(t)^{-1}\nabla_g u$ 的流。只要这些流映射在相应空间域存在并为微分同胚，便在该空间域上有 Ricci 流解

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

Ricci 作为 $(0,2)$ 型张量在度量的正常数缩放下不变：Levi-Civita 联络保持不变，Ricci 为曲率算子的迹。此外，Ricci 张量与拉回相容。因此右侧等于 $-2\operatorname{Ric}_{g(t)}$，即得所述公式。证毕。

对于非紧流形 $M$，需另行验证 $\nabla u$ 的流在所述时间区间存在；局部孤子方程本身不保证相应流的全局存在性。在平直 $\mathbb R^n$ 上，取 $u(x)=\lambda |x|^2/2$，则 Hessian 为 $\lambda g$，Ricci 为零，得到 Gaussian 孤子。其时间依赖流为 $\phi_t(x)=c(t)^{-1/2}x$（由 $\partial_t\phi_t=(\lambda/c(t))\phi_t$ 积分），因此该自相似表达中的坐标伸缩和整体度量伸缩相消，所得 Ricci 流的度量恒定。因此收缩型的名称指自相似表示中尺度因子的演化符号，并不意味着固定点之间的距离均严格减小。

## 44.2 标量曲率梯度和 Hamilton 常数

记 $R=\operatorname{Scal}_g$，Laplace 算子仍采用 $\Delta=\operatorname{div}\nabla$ 的符号。取 (44.1) 的迹得到

$$
R+\Delta u=n\lambda .
\tag{44.3}
$$

以下使用两条标准黎曼几何恒等式：缩并 Bianchi 恒等式 $\nabla^i\operatorname{Ric}_{ij}=\frac12\nabla_j R$，以及由协向量的协变导数交换得到的 Hessian 散度公式 $\nabla^i\nabla_i\nabla_j u=\nabla_j\Delta u+\operatorname{Ric}_{jk}\nabla^k u$。两式均采用前文的 Ricci 曲率符号约定。第二式的符号可直接由第三十章的一形式交换式复核：令 $\alpha=du$，利用 Hessian 对称性，
$$
\nabla^i\nabla_i\alpha_j-\nabla_j(\nabla^i\alpha_i)
= g^{i\ell}(\nabla_\ell\nabla_j-\nabla_j\nabla_\ell)\alpha_i
=\operatorname{Ric}_{jk}\nabla^k u .
$$
这里该记号表示二阶协变导数的缩并；在正规正交标架中即 (30.4) 的 Ricci 交换项。缩并 Bianchi 恒等式则是标准第二 Bianchi 恒等式的缩并形式。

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

当 $\lambda\ne0$ 时，给势函数 $u$ 加常数可以改变 $C$，而不改变孤子方程。稳态 $\lambda=0$ 时，该常数不随势函数的常数平移改变。Gaussian 孤子满足 $R=0$、$|\nabla u|^2=\lambda^2|x|^2=2\lambda u$，在该规范下相应常数为零，与上述符号一致。

## 44.3 加权 Laplace 方程及闭流形稳态和扩张刚性

定义漂移 Laplace 算子

$$
\Delta_u h=\Delta h-\langle\nabla u,\nabla h\rangle_g
=e^u\operatorname{div}(e^{-u}\nabla h).
\tag{44.5}
$$

对于无边界流形上的紧支撑光滑函数 $f,h$（或其中被分部积分的向量场具有紧支撑），它在加权测度 $e^{-u}dV_g$ 下是对称的，因为散度定理给

$$
\int f\Delta_u h\,e^{-u}dV_g
=-\int \langle\nabla f,\nabla h\rangle_g e^{-u}dV_g .
$$

在闭流形上，无须额外的紧支撑条件。漂移算子与加权测度共同构成上述对称积分结构，不能将普通 Laplace 算子直接代入加权积分公式。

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

**证明。** 稳态 $\lambda=0$ 时在闭流形积分 (44.6)，用 (44.5) 得 $0=-2\int|\operatorname{Ric}|^2e^{-u}dV_g$，因测度密度严格为正、被积函数连续非负，Ricci 范数平方恒零。于是 (44.1) 给 $\nabla^2u=0$，取迹及闭流形分部积分得 $\int|\nabla u|^2=0$，故 $u$ 常值。

扩张 $\lambda<0$ 时，令 $R_{\min}$ 为标量曲率最小值。在达到最小处 $dR=0,\Delta R\ge0$，(44.6) 及 $|\operatorname{Ric}|^2\ge R^2/n$ 给

$$
0\le2\lambda R_{\min}-2R_{\min}^2/n.
$$

由于 (44.3) 取原始体积积分有 $\int R\,dV_g=n\lambda\operatorname{Vol}(M)<0$，最小值严格负。故除以它时反向不等式，得到 $R_{\min}\ge n\lambda$。而平均值恰为 $n\lambda$，所以 $R\equiv n\lambda$。再由 (44.3) 得 $\Delta u=0$，乘以 $u$ 后分部积分得 $\int_M|\nabla u|^2\,dV_g=0$，由连通性知 $u$ 常值，于是 $\operatorname{Ric}=\lambda g$。证毕。

对于收缩型 $\lambda>0$，不能应用上述关于标量曲率负最小值的论证；这里不主张所有闭收缩孤子都是 Einstein 度量。上述刚性也不能直接推广到非紧区域，因为无紧支撑函数的加权积分可能产生边界项。下一章将构造非紧稳态孤子。

## 44.4 一维翘曲积上的孤子方程

设 $g=dr^2+f(r)^2 h$，切片维数 $m=n-1$，且 $u=u(r)$。由上一章翘曲联络，$\nabla u=u'T$ 和 $\nabla_XT=(f'/f)X$，故

$$
\nabla^2u(T,T)=u'',\quad
\nabla^2u(T,X)=0,\quad
\nabla^2u(X,Y)=u'\frac{f'}f g(X,Y).
$$

若切片满足 $\operatorname{Ric}_h=(m-1)kh$（$m\ge2$），或 $m=1$ 时 Ricci 恒零（以下可任取 $k$，因所有含它的项均乘 $m-1=0$），结合第 43 章的 Ricci 分量，孤子方程等价于

$$
\boxed{
-m\frac{f''}{f}+u''=\lambda,\qquad
\frac{(m-1)(k-(f')^2)-ff''}{f^2}
+u'\frac{f'}f=\lambda.}
\tag{44.7}
$$

其中 $f>0$，在尺度函数为零的端点处须单独检查度量及势函数的光滑延拓。混合项本来为零，故这两条标量方程为完整条件。加权 Laplace 对径向函数 $w=w(r)$ 则化成

$$
\Delta_u w=w''+\left(m f'/f-u'\right)w'
=\frac{e^u}{f^m}(e^{-u}f^m w')' .
\tag{44.8}
$$

加权体积密度 $e^{-u}f^m$ 是径向漂移 Laplace 算子散度表达式中的密度因子，它同时依赖翘曲函数与孤子势。若 $u$ 为常值，(44.7) 恢复 Einstein 张量方程；当 $m\ge2$ 时等价于 (43.2)，而 $m=1$ 时只给 $-f''/f=\lambda$，不额外规定其中的常数 $k$。在 $m=1$ 的二维旋转曲面情形，两 Ricci 分量相同，稳态方程可进一步积分，下一章将进行相应分类。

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
