# 第三十八章　接触 Hamilton 函数恰好为零时，留下的是曲面的特征方向

上一章发现非零 Hamilton 区域可以重新标定接触形式，使原速度场等于 Reeb 场或其反向；但在零层上这种标定会发散。零层本身却是一个不变的几何对象。只要零值正则，接触 Hamilton 向量场就能在其上给出一个特征线场，并把线场的奇点精确定位为接触平面与零层相切的位置。特别在三维图曲面上，这个场可以完全写成两个平面坐标的方程，并且具有一个鲜明的散度性质。

## 38.1 零层的接触超曲面分布

仍设 $(M^{2n+1},\alpha)$ 为接触流形，此处 $n\ge1$。令光滑 $H$ 的零值正则，$\Sigma=H^{-1}(0)$ 为光滑的 $2n$ 维超曲面。由[第四章的 Hamilton 方程](04_contact_hamiltonians_and_symplectization.md)，$X_H(H)=H R_\alpha(H)$ 及 $\alpha(X_H)=H$，故在零层上

$$
X_H\in T\Sigma\cap\xi,\qquad \xi=\ker\alpha.
$$

在一点 $p$，若 $dH|_{\xi_p}\ne0$，则

$$
D_p=T_p\Sigma\cap\xi_p
=\ker(dH|_{\xi_p})
$$

维数为 $2n-1$，是辛向量空间 $(\xi_p,d\alpha)$ 的一个超平面。其辛正交补 $D_p^{\perp_{d\alpha}}$ 是一维，且包含在 $D_p$ 内。具体地，令 $Y\in\xi_p$ 由 $d\alpha(Y,\cdot)|_{\xi_p}=-dH|_{\xi_p}$ 唯一确定，则 $Y$ 生成该正交补，且 $dH(Y)=-d\alpha(Y,Y)=0$ 说明它属于 $D_p$。所以在此零层正则区域上有

$$
\boxed{
\ker(d\alpha|_{D_p})=D_p^{\perp_{d\alpha}}
=\mathbb R X_H(p).
}
\tag{38.1}
$$

最后的等式来自 $H=0$ 时 $X_H=Y$。这就是特征线场：它不仅落在接触超平面与零层的交内，在这个交空间中又是唯一的退化方向。若 $n=1$，$D$ 本身即一维，式 (38.1) 正是[凸曲面一章](15_convex_surfaces_and_dividing_curves.md)用的特征线；在高维时 $D$ 的维数较大，不能把它整体叫一根特征线。

## 38.2 奇点属于哪一种正则性失败

若 $dH|_{\xi_p}=0$，由零值正则 $dH_p\ne0$，可知 $dH_p$ 非零且与 $\alpha_p$ 成比例，因此 $T_p\Sigma=\xi_p$。此时 $X_H(p)$ 在 $\xi_p$ 中，且 $d\alpha(X_H,\cdot)|_{\xi_p}=0$，由非退化性得 $X_H(p)=0$。反过来 $X_H(p)=0$ 也迫使 $dH|_{\xi_p}=0$。故

$$
X_H(p)=0
\quad\Longleftrightarrow\quad
T_p\Sigma=\xi_p\qquad(p\in\Sigma).
\tag{38.2}
$$

在这里零层仍然是光滑超曲面；失去正则性的只是上述维数 $2n-1$ 的接触交分布。特别不能由 $dH_p\ne0$ 误判 Hamilton 向量场必不为零。

若用另一个定义函数 $\widehat H=fH$（$f$ 在邻域内光滑且处处正），则在零层上 $d\widehat H=f\,dH$，并有

$$
X_{\widehat H}|_\Sigma=f\, X_H|_\Sigma.
\tag{38.3}
$$

因为两个场都在 $\xi$ 内，且它们相对于 $d\alpha|_\xi$ 的缩并方程恰差这个因子。正乘数只改沿特征叶的速度，不改有向轨迹和奇点。若乘数恒负，就会反转定向，但无向特征叶仍相同。

## 38.3 三维图曲面的特征线有固定散度

在三维 Darboux 模型 $(x,y,z)$ 中令 $\alpha=dz-y\,dx$。设 $f:D\to\mathbb R$ 光滑，$D\subset\mathbb R^2$ 为开集，取图曲面 $z=f(x,y)$，定义 $H=z-f(x,y)$。因 $H_z=1$，零层始终正则。利用[显式接触 Hamilton 场](04_contact_hamiltonians_and_symplectization.md)，该零层上的二维投影场为

$$
Y=f_y\,\partial_x+(y-f_x)\,\partial_y.
\tag{38.4}
$$

确实其第三坐标速度为 $yf_y$，也等于沿此平面场求 $f$ 的导数 $f_xf_y+f_y(y-f_x)=yf_y$，核对了零层不变性。图上的接触形式为 $\beta=(f_x-y)dx+f_y\,dy$，而 $d\beta=dx\wedge dy$。取平面面积形式 $\sigma=dx\wedge dy$，则

$$
\iota_Y\sigma=\beta,\qquad
\mathcal L_Y\sigma=d\beta=\sigma,\qquad
\operatorname{div}_\sigma Y=1.
\tag{38.5}
$$

这也可直接从 $\partial_x f_y+\partial_y(y-f_x)=1$ 看出。这份固定正散度是与所选定义函数 $H=z-f$ 及标准平面面积有关的；若正乘 $f_0(x,y)$ 改变定义函数，散度一般改变，但特征叶不变。在流存在的时间内原二维流使平面面积乘 $e^t$。零层的这种特征运动与非零层的加权体积守恒是两个不同的结论。

## 38.4 不围洞的图内没有闭特征叶

若 $D$ 单连通，假设有一条非平衡周期轨迹。常微分方程的唯一性说明取最小周期后其像是光滑简单闭曲线。由 Jordan 曲线定理，其有界内部 $U$ 完全落于 $D$：否则某个不在 $D$ 的内部点会被这条闭曲线以非零绕数围住，与曲线在 $D$ 内可缩矛盾。

周期曲线上的向量场处处切于曲线，因此向外的通量为零。由平面散度定理，

$$
0=\int_{\partial U}Y\cdot\nu_{\rm out}\,ds
=\int_U\operatorname{div}Y\,dx\,dy
=\operatorname{Area}(U)>0,
$$

矛盾。这便直接证明单连通图曲面内没有非恒定的闭特征叶。对于有孔的图域，若闭曲线包住域外的孔，上面的内部积分可能无定义，不能照搬这个论证。其他不呈单图的曲面也不在此证明范围之内；例如凸曲面的全局特征叶图案不能只用一张 Darboux 图覆盖。

## 38.5 二次图的特征奇点分类

图曲面的奇点由 $f_y=0,f_x=y$ 联合决定。考察原点的二次函数

$$
f(x,y)=\frac12(ax^2+2bxy+cy^2).
$$

原点始终是奇点，特征向量场为线性场

$$
\binom{\dot x}{\dot y}
=\begin{pmatrix}b&c\\-a&1-b\end{pmatrix}\binom{x}{y}.
$$

矩阵迹为一、行列式 $D_0=b(1-b)+ac$。若 $D_0\ne0$ 则原点为孤立奇点。由特征多项式 $\lambda^2-\lambda+D_0$：

- 若 $D_0<0$，两个特征值一正一负，原点为鞍点；
- 若 $0<D_0<1/4$，两个不同正实特征值，原点为源点（实结点）；
- 若 $D_0=1/4$，重特征值 $1/2$，仍为源点，可能有非平凡 Jordan 块；
- 若 $D_0>1/4$，共轭复特征值的实部为 $1/2$，原点是螺旋源。

因迹固定为正，不会得到线性汇点。这些结论关于本文选定的定向特征场；反向流会交换源汇，但不改无向特征叶。若 $D_0=0$，二次模型的线性场有非平凡核并造成一整条奇点，需另外讨论，而对一般非二次图函数的相应线性化退化也不能直接用这份分类。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 取三维 $H=z$ 的正则零层。求其特征场、奇点集与非奇点的轨迹，说明 $dH\ne0$ 为什么仍容许一条奇点集。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 在标准 $\alpha=dz-y\,dx$ 中取 $f=(x^2+y^2)/2$。求图面上的特征线性场、特征值及奇点类型，核查其散度。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 分别取 $f=(-x^2+y^2)/2$ 与 $f=xy/2$，求特征线性场的行列式及奇点类型。为什么第二例不能从重特征值直接推断有一条奇点集？

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 取任意光滑图 $f$，将定义函数改为 $\widehat H=e^x(z-f)$。求新老特征场之间的关系，并计算新平面散度。说明 38.4 的无闭特征叶结论为什么不依赖这次改写。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 设 $H$ 的零层为正则超曲面且 $dH|_\xi\ne0$。在维数五的接触流形中，分别计算 $\dim\Sigma,\dim D,\dim\ker d\alpha|_D$，并解释为什么不能用整个 $D$ 当作特征流线的切方向。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
