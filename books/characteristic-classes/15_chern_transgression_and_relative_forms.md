# 第十五章　两条联络之间的曲率差，怎样沿边界补回来

第八章证明换联络不会改变陈形式的上同调类，因为新旧曲率形式之差是一个外微分。但这还留下了一个有用的问题：若联络先换一次再换一次，得到的两个三形式相加，和直接换到终点得到的三形式有什么关系？如果底空间有边界，即使两个四形式之差是恰当的，它们在整个空间上的积分也可以相差一个边界项。本章用一条参数路径做一次传递，再用一个参数三角形找出两种传递方式之间的差，最终把体内与边界的积分写在同一个式子中。

## 15.1 在路径上记录变了多少

设 $E\to X$ 是光滑 Hermitian 复向量丛，使用酉联络；局部连接矩阵记为 $A$，曲率 $F=dA+A\wedge A$。矩阵形式相乘时同时作矩阵乘积与外积，后文简记 $A^2=A\wedge A$ 等。沿用[第八章](08_chern_weil_and_higher_chern_forms.md)的 $\Theta=\tfrac{i}{2\pi}F$，本章只使用四形式
$$
C(\nabla)=\kappa\operatorname{tr}(F\wedge F),
\qquad
\kappa=\frac{1}{8\pi^2}.
$$
它是第八章中 $-\tfrac12p_2(\nabla)$；若 $\operatorname{tr}F=0$，也是第二陈形式。以下构造适用于一般酉联络，但不把 $[C]$ 无条件说成整数第二陈类。

设 $\nabla_t$ 是光滑联络路径，从 $\nabla_0$ 到 $\nabla_1$。其相对传递三形式为
$$
T(\nabla_\bullet)=2\kappa\int_0^1 \operatorname{tr}(\dot A_t\wedge F_t)\,dt.
\tag{15.1}
$$
写 $T_{ij}=T(\nabla_i,\nabla_j)$ 时专指从 $\nabla_i$ 到 $\nabla_j$ 的仿射直线路径（联络的差是全局自同态值一形式）。在由 $X$ 取来的同一局部标架中，$\dot A_t$ 与 $F_t$ 都按共轭变换，故 (15.1) 拼成全局三形式。定理 8.1 的证明同样适用于任意光滑路径，因为 $\dot F_t=D_{A_t}\dot A_t$、$D_{A_t}F_t=0$，给出
$$
d T(\nabla_\bullet)=C(\nabla_1)-C(\nabla_0).
\tag{15.2}
$$
路径倒过来时积分变号。这个公式只确定三形式的外微分，还没有说明不同路径所得的差是恰当形式而不只是闭形式。

## 15.2 为什么一个三角形给出一个二形式

**命题 15.1（路径比较与三角形公式）。** 同端点的任意两条光滑酉联络路径，其传递形式之差为恰当形式。对三条联络，记 $a=\nabla_1-\nabla_0,\ b=\nabla_2-\nabla_0$，则
$$
T_{01}+T_{12}-T_{02}=d\bigl(\kappa\operatorname{tr}(a\wedge b)\bigr).
\tag{15.3}
$$
在连接的是同一丛上两条联络的意义下，这对非平凡丛也成立。

**证明。** 用 $(s,t)$ 参数的一族联络，将 $E$ 拉回 $X$ 与参数域的乘积，在取自 $X$ 的标架里令连接矩阵沿 $X$ 方向是 $A(s,t)$，无 $ds,dt$ 分量。因为换标架矩阵不依赖参数，这样的联络在乘积上良定。总曲率是
$$
\widehat F=F+ds\wedge A_s+dt\wedge A_t,\qquad
A_s=\partial_s A,\quad A_t=\partial_t A .
$$
把参数形式统一放左面，可写
$$
\kappa\operatorname{tr}(\widehat F^2)
=C+ds\wedge\alpha+dt\wedge\beta+ds\wedge dt\wedge\gamma,
$$
其中 $\alpha=2\kappa\operatorname{tr}(A_s\wedge F)$、$\beta=2\kappa\operatorname{tr}(A_t\wedge F)$，而 $\gamma=-2\kappa\operatorname{tr}(A_s\wedge A_t)$。最后的负号来自把 $dt$ 越过 $A_s$ 以及迹的带符号循环律。总四形式闭，比较 $ds\wedge dt$ 的系数得
$$
\partial_s\beta-\partial_t\alpha=-d_X\gamma.
$$
参数域上按 $ds\wedge dt$ 定向，对一形式 $\alpha\,ds+\beta\,dt$ 的参数系数使用平面 Stokes 公式（每个 $X$ 方向的系数分别积分），就得
$$
\int_{\partial D}(\alpha\,ds+\beta\,dt)= -d_X\int_D\gamma\,ds\,dt .
\tag{15.4}
$$
每条参数边上的积分正是那条联络路径的传递三形式。

连接同端点的两条路径时，取方形参数域，在两条路径之间逐点作仿射插值。两个端点固定，连接端点的两条参数边均给零，另外两边的方向相反，(15.4) 给其差恰当。对仿射三角形 $A(s,t)=A_0+sa+tb$，取顶点顺序 $(0,0),(1,0),(0,1)$，则 $\gamma=-2\kappa\operatorname{tr}(a\wedge b)$ 恒定，参数面积为 $1/2$，从 (15.4) 便得到 (15.3)。

三条联络同时换同一个酉标架，或经同一个丛自同构变换时，式 (15.1) 的被积项只被共轭，因而这份相对形式本身不变；若只变换一个端点，就不能使用这个结论。关于这种传递过程，可对照 [Chern 与 Simons 的原始论文](https://annals.math.princeton.edu/1974/99-1/p03)。

## 15.3 边界上固定一份平坦联络

设 $X$ 有光滑边界 $i:\partial X\hookrightarrow X$。相对 de Rham 复形的一种写法在 $k$ 次记录一对 $(u,v)$，其中 $u\in\Omega^k(X)$、$v\in\Omega^{k-1}(\partial X)$，微分为
$$
D(u,v)=(du,\ i^*u-dv).
\tag{15.5}
$$
因为限制与外微分交换，$D^2=0$；在此取闭对模去恰当对所得的上同调记为相对 de Rham 上同调。

**命题 15.2（固定边界参考的相对类）。** 固定 $E|_{\partial X}$ 上一条平坦酉联络 $\nabla_\partial$。对任一全局酉联络 $\nabla$，令
$$
u=C(\nabla),\qquad v=T(\nabla_\partial,\nabla|_{\partial X}),
$$
其中 $T$ 取直线路径。则 $(u,v)$ 是相对闭对；相对类不依赖全局联络的选择，也不依赖边界传递使用的路径。若 $X$ 是紧定向四维流形，则因此有不依赖全局联络的数
$$
\int_X C(\nabla)-\int_{\partial X}T(\nabla_\partial,\nabla|_{\partial X}).
\tag{15.6}
$$

**证明。** 平坦性给 $C(\nabla_\partial)=0$，所以由 (15.2) 有 $dv=i^*u$，而 $du=0$，故 $D(u,v)=0$。令 $\nabla'$ 为另一全局联络，$U=T(\nabla,\nabla')$。应用三角形公式于边界上的 $\nabla_\partial,\nabla|,\nabla'|$，可写 $v'-v=i^*U-dV$，其中 $V$ 是参数三角形给出的二形式。所以 $(u',v')-(u,v)=D(U,V)$。若只更换边界路径，$v$ 的改变量恰当，同样是一个相对微分的边界分量。最后 Stokes 公式给 $\int_XdU=\int_{\partial X}i^*U$，并且 $\int_{\partial X}dV=0$，所以 (15.6) 不变。这里固定的是边界参考联络，不是只固定它的曲率；更换这个参考要另外检查。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 在 $\mathbb R^4$ 的平凡复线丛上取三条连接形式 $A_0=0,\ A_1=i x\,dy,\ A_2=i z\,dw$。直接积分求 $T_{01},T_{02},T_{12}$，对照 (15.3) 核对非零项的符号。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 令 $\nabla_2=\nabla_0+2(\nabla_1-\nabla_0)$。证明此时 (15.3) 右边在形式层面就是零。若联络差是矩阵一形式，为什么不能仅说“同一个一形式和自身外积为零”了事？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 在标准定向单位四维球的平凡线丛上取 $A=i\alpha$、$\alpha=x_1dx_2+x_3dx_4$，边界以平凡联络作参考。算出 $\int_X C(\nabla)$，再算边界传递积分，直接核对 (15.6)。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 固定全局联络，若把平坦边界参考从 $\nabla_\partial^0$ 改成 $\nabla_\partial^1$，以相对闭对表示新旧相对类的差。为什么“参考曲率均为零”只说明某个传递形式闭，而不自动说明两相对类相同？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 设两端点之间的路径是 $\nabla_t=\nabla_0+\chi(t)(\nabla_1-\nabla_0)$，其中 $\chi(0)=0,\chi(1)=1$，但 $\chi$ 不要求单调，也可以暂时越过 $[0,1]$。证明该路径与直线路径给出的传递三形式完全相同，而不仅是模去一个恰当形式后相同。

</div>

[查看本章题解](SOLUTIONS.md#第十五章)
