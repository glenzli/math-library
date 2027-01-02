# 第三十七章　双曲空间 Busemann 函数的 Hessian 与边界重心

度量树上的边界质量中值给出局部分支平衡，但可能留下整段极小连线。真实的负曲率空间中，无穷远方向却能连续分布，而不是只能分叉。对常负曲率空间，Busemann 函数有一个特别精确的 Hessian 公式，它将所有横向方向压成正曲率二次型。结合上一章的长期斜率，我们可以严格分类有限个带权边界点的势：何时有唯一重心，何时势无下界，何时虽有下界却没有有限极小点。

## 37.1 Lorentz 模型的 Busemann 函数

设 $n\ge2$，取实双曲空间 $\mathbb H^n$ 的双曲面模型：

$$
\mathbb H^n=\{x=(x_0,\mathbf x)\in\mathbb R^{n+1}:
\langle x,x\rangle_L=-1,\ x_0>0\},
\quad \langle x,y\rangle_L=-x_0y_0+\mathbf x\cdot\mathbf y.
$$

其黎曼度量为 Lorentz 内积限制在切空间上，距离满足 $\cosh d(x,y)=-\langle x,y\rangle_L$。取 $o=(1,0)$ 为归一基点。任一视觉边界点由单位向量 $u\in S^{n-1}$ 给出零向量 $l_u=(1,u)$，从 $o$ 出发的射线为 $c_u(t)=(\cosh t,u\sinh t)$。记

$$
L_u(x)=-\langle x,l_u\rangle_L=x_0-\mathbf x\cdot u>0.
$$

由距离公式，

$$
\cosh d(x,c_u(t))
=\frac{e^t}2 L_u(x)+\frac{e^{-t}}2 L_{-u}(x).
$$

因为 $\operatorname{arcosh} y=\log(2y)+o(1)$ 当 $y\to\infty$，减掉 $t$ 取极限就得到

$$
\boxed{b_u(x)=\log L_u(x).}
\tag{37.1}
$$

特别 $b_u(o)=0$；沿从 $o$ 指向 $u$ 的射线，$L_u(c_u(t))=e^{-t}$。若沿另一个边界点 $v\ne u$ 的射线，则 $L_u(c_v(t))=\cosh t-(u\cdot v)\sinh t$，其主项为 $e^t(1-u\cdot v)/2$，所以 $b_u(c_v(t))/t\to1$。这既与[长期角斜率](35_cat_zero_angular_boundary_asymptotic_distance_and_busemann_slopes.md)给出的双曲异端角距离 $\pi$ 一致，也给出更细的常数余项。

## 37.2 每个 Busemann 函数的 Hessian

在 $x$ 处任取单位切向量 $v$，测地线表达为 $\gamma(t)=x\cosh t+v\sinh t$。沿它令 $k(t)=L_u(\gamma(t))>0$，满足 $k''=k$，因此

$$
(b_u\circ\gamma)''=1-\left(\frac{k'}k\right)^2.
$$

这正是单位切向量上的 Hessian；对一般切向量作齐次延拓并用极化得到

$$
\boxed{\operatorname{Hess} b_u=g-db_u\otimes db_u.}
\tag{37.2}
$$

也可从 (37.1) 直接算梯度：

$$
\nabla b_u(x)=x-\frac{l_u}{L_u(x)}.
$$

它确实与 $x$ Lorentz 正交，且其平方长度等于 $-1+2=1$，对任意切向量 $v$ 的内积为 $-\langle v,l_u\rangle_L/L_u(x)=db_u(v)$。因此 (37.2) 为非负二次型，恰有一维零空间，即 $\mathbb R\nabla b_u(x)$。这条轴线指向从 $x$ 朝向 $u$ 的测地线（梯度为反方向）。

令有限不同边界点 $u_i$ 的权为正数 $w_i$、总权 $W$，并取 $F=\sum_i w_i b_{u_i}$。如果至少三个不同边界点参与，则任一点处它们的零方向线不可能全部相同：同一条双向测地线只有两个边界端点。于是对任意非零切向量，至少一个 Hessian 加数严格为正，得到 $\operatorname{Hess} F$ 正定。沿任何非平凡测地段 $F$ 便严格凸，所以至多有一个极小点。若存在，梯度条件是

$$
\boxed{W x=\sum_i w_i\frac{l_{u_i}}{L_{u_i}(x)}.}
\tag{37.3}
$$

这是一份 Lorentz 模型中的向量方程，等价于在 $x$ 处各边界方向单位切向量的加权和为零。

## 37.3 有限边界权重的重心存在唯一性条件

由 37.1 的长期斜率计算，不论有多少个不同边界点，沿第 $i$ 个边界方向的斜率为 $W-2w_i$，其他边界方向为 $W$。由[加权势强制性判据](36_weighted_busemann_slopes_coercivity_and_tree_medians.md)，若所有 $w_i<W/2$，则 $F$ 强制而达到最小值。此时必有至少三个点，故由严格凸性知极小点唯一。称它为该带权边界数据的 Busemann 重心。

若某个权重 $w_i>W/2$，则对应射线负斜率，$F$ 无下界。最后考察 $w_i=W/2$。为证明势仍然有下界，对任意两个不同边界点 $u,v$，设

$$
D=-\langle l_u,l_v\rangle_L=1-u\cdot v>0.
$$

零向量张成一个 Lorentz 符号为 $(1,1)$ 的平面。将 $x$ 正交分解为

$$
x_\parallel=\frac{L_v(x)}D l_u+\frac{L_u(x)}D l_v,\qquad
x_\perp=x-x_\parallel.
$$

正交补中的 Lorentz 内积正定，因此

$$
-1=-\frac{2L_u(x)L_v(x)}D+\langle x_\perp,x_\perp\rangle_L
\quad\Longrightarrow\quad
b_u(x)+b_v(x)\ge\log(D/2).
\tag{37.4}
$$

等号恰当且仅当 $x_\perp=0$，即 $x$ 位于两端之间的测地线上。此处可直接由该 Lorentz 平面与双曲面的交是一条完整测地线（取一组 Lorentz 正交基便有 $\cosh,\sinh$ 参数）看出。

临界权重时，将 $F$ 写成 $\sum_{j\ne i} w_j(b_{u_i}+b_{u_j})$，用 (37.4) 给出下界。沿 $c_{u_i}(t)$，每一项 $b_{u_i}+b_{u_j}$ 趋向 $\log((1-u_i\cdot u_j)/2)$，所以该下界也等于真实下确界。

若至少三个不同点参与，这些配对测地线不可能在双曲面内共享一点：它们若通过同一点且具有同一个正端点 $u_i$，从该点的向 $u_i$ 单位射线唯一，逆向延长也唯一，另一端点就必须相同。故没有点能让所有 (37.4) 同时取等，$F$ 的下确界不能达到。这个事实也可由局部方向导数看出：在任意点朝 $u_i$ 行走，其他方向的夹角余弦均不小于负一，且至少一个严格大于负一，因为其他方向不可能全部是反方向。加权和余弦严格为正，朝 $u_i$ 的导数严格为负。

若只有两个不同端点且各占一半，则 (37.4) 证明整条连接它们的测地线恰为全部极小点。于是从重心角度看，双曲空间中临界情形至少三个点时极小点退到无穷远；两点平衡才留下实际的整条极小线。与度量树的临界半权重已经产生最小射线这一情形，形成明确对比。

## 37.4 对称三边界点的例子

在 $\mathbb H^2$ 中，取三个边界方向 $u_i$ 的 Euclidean 方位角为 $0,2\pi/3,4\pi/3$，权重均一。在基点 $o$，$L_{u_i}(o)=1$ 且 $\sum_i u_i=0$，所以 (37.3) 成立，$o$ 就是唯一重心。梯度 $\nabla b_i(o)=(0,-u_i)$，平面上的 Hessian 由 (37.2) 为 $I_2-u_i u_i^{\mathsf T}$。三向量的外积之和为 $3I_2/2$，故

$$
\operatorname{Hess}_o F=\frac32 I_2.
$$

这里的重心不仅由对称性猜测得到，还满足切向量平衡、严格凸性及存在判据。若把第一个权重增加到其他两权重之和，方向斜率变成零，最小点不再在空间内部；函数虽有有限下确界，却只能沿第一方向送到无穷远而接近。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对双曲面点 $x=(\cosh r,\sinh r,0)$，取边界方向 $u=(1,0),v=(-1,0),w=(0,1)$，分别求三个 Busemann 值。用它们求相等权重势沿该坐标测地线的表达。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 在 $\mathbb H^2$ 的基点处取前一题三个方向，权重为 $1,1,1$。写出切平面中的势梯度与 Hessian 矩阵，说明该点是否是重心。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 两个双曲边界点的 Euclidean 单位方向满足 $u\cdot v=1/2$，各赋权一。求组合势的最小值，并说明所有取等号的点如何由 Lorentz 分解识别。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 仍取 $\mathbb H^2$ 中三个相隔 $2\pi/3$ 的方向，给第一方向权二，其余各权一。求势的下确界及是否达到，并求沿第一射线的长期斜率。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 四个互异双曲边界点的权重为 $a,1,1,1$，$a>0$。分别在 $0<a<3$、$a=3$、$a>3$ 时说明是否存在唯一重心、只有有限下确界、或无下界；为何三个情形的判定与它们在球面上的具体位置无关？

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
