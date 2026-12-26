# 第一章　标量电焓与两种切线刚度

对一个能把形变与电场联系起来的标量模型，同一个给定应变可以对应不同应力。区别在于电学变量是否允许随形变调整。若固定电场，电场在应变改变时保持原值。若固定电位移，则电场需要跟着变化，才能满足另一条本构关系。

本章从一个二次电焓出发，推导两条相容的本构方程，再换用固定电位移时方便的内能变量。从这个换元可以同时读出正定性、短路与开路下的切线刚度，以及耦合系数的符号怎样进入测量。

## 1.1 电焓与应力–电荷关系

记 $\varepsilon$ 为标量应变，$E$ 为沿同一轴取符号的电场，$T$ 为相应应力，$D$ 为电位移，即此一维模型中的有符号电通量密度。取固定电场弹性系数 $c>0$、介电系数 $\kappa>0$ 和耦合系数 $e\in\mathbb R$。所有例题用抽象无量纲量。所取电焓密度为
$$
\mathcal H(\varepsilon,E)
=\tfrac12 c\varepsilon^2-e\varepsilon E-\tfrac12\kappa E^2 .
$$
用微分约定 $d\mathcal H=T\,d\varepsilon-D\,dE$，就有
$$
T=c\varepsilon-eE,\qquad
D=e\varepsilon+\kappa E .
$$
应力中的系数是 $-e$，电位移中的系数是 $e$。这两个符号来自同一势函数的混合项及 $D=-\partial_E\mathcal H$ 的约定。

## 1.2 换成电位移后的能量

**命题 1.1（部分 Legendre 变换）。** 对固定 $\varepsilon$，由电焓换到以 $D$ 为独立变量的内能为
$$
U(\varepsilon,D)=\sup_{E\in\mathbb R}\{\mathcal H(\varepsilon,E)+ED\}
=\tfrac12c\varepsilon^2+\frac{(D-e\varepsilon)^2}{2\kappa}.
$$
达到上确界的电场是 $E=(D-e\varepsilon)/\kappa$，且 $dU=T\,d\varepsilon+E\,dD$。作为 $(\varepsilon,D)$ 的二次型，$U$ 正定。

**证明。** 将被最大化的式子对 $E$ 配方，
$$
\mathcal H(\varepsilon,E)+ED
=\tfrac12c\varepsilon^2+\frac{(D-e\varepsilon)^2}{2\kappa}
-\frac{\kappa}{2}\left(E-\frac{D-e\varepsilon}{\kappa}\right)^2 .
$$
$\kappa>0$ 给唯一最大点与公式。在此点，$D=-\partial_E\mathcal H$，故微分 $\mathcal H+ED$ 时含 $dE$ 的两项相消，只留 $T\,d\varepsilon+E\,dD$。对于正定性，两个平方项均非负，且若同时取零，则 $\varepsilon=0$ 和 $D=e\varepsilon=0$。因此对非零状态 $U>0$。$\square$

等价地，$U$ 的 Hessian 矩阵为
$$
\begin{pmatrix}c+e^2/\kappa&-e/\kappa\\-e/\kappa&1/\kappa\end{pmatrix},
$$
其行列式为 $c/\kappa>0$。电焓在固定 $\varepsilon$ 下关于 $E$ 严格凹。例如 $\mathcal H(0,E)=-\kappa E^2/2$。检验能量正性时，必须使用与所选共轭变量一致的势函数。

## 1.3 短路与开路条件下的斜率

把电场固定为 $E_0$，则应力响应是 $T=c\varepsilon-eE_0$。把电位移固定为 $D_0$，则消去电场得到
$$
T=\left(c+\frac{e^2}{\kappa}\right)\varepsilon-\frac{e}{\kappa}D_0 .
$$
因此两种切线刚度分别为
$$
c^E=\left.\frac{\partial T}{\partial\varepsilon}\right|_E=c,\qquad
c^D=\left.\frac{\partial T}{\partial\varepsilon}\right|_D=c+\frac{e^2}{\kappa}.
$$
在均匀场的一维段中，两端电势相同的短路条件给 $E=0$。理想开路条件固定端部自由电荷，故取给定的 $D$，在无预置自由电荷的情形下为 $D=0$。预置的 $D_0$ 会改变应力的截距，但不改变切线。下一章遇到分层常系数时，短路只给沿段的电压积分为零。

例如取 $c=2,\kappa=1,e=1$ 并令 $\varepsilon=1$。短路给 $E=0,D=1,T=2$，此时 $U(1,1)=1$。开路取 $D=0$，则 $E=-1,T=3$，且 $U(1,0)=3/2$。相同的应变因电约束不同而给不同应力。两种刚度的差只含 $e^2$，所以这项差异无法单独给出 $e$ 的符号。

## 练习

<div data-mb-exercise="piezo-enthalpy-and-energy-values">

**练习 1.1.** 取 $c=3,e=2,\kappa=2$，且 $\varepsilon=1/2,E=1$。求 $T,D,\mathcal H$，分别用内能公式及 $U=\mathcal H+ED$ 求 $U$。

</div>

<div data-mb-exercise="piezo-energy-conjugate-derivatives">

**练习 1.2.** 取 $c=2,e=-2,\kappa=4$，且 $\varepsilon=1,D=1$。求 $U$，再对 $U$ 取两个偏导求 $T,E$，并与本构式核对。

</div>

<div data-mb-exercise="piezo-positive-definite-necessity">

**练习 1.3.** 在 $\kappa\ne0$ 时，直接从 $U=\tfrac12c\varepsilon^2+(D-e\varepsilon)^2/(2\kappa)$ 证明正定性还要求 $c>0$ 与 $\kappa>0$。用 $c=-1,\kappa=1,e=2$ 举出固定 $D$ 刚度为正、二变量内能却不正定的反例。

</div>

<div data-mb-exercise="piezo-stiffness-sign-identification">

**练习 1.4.** 给定 $c^E=3,c^D=5,\kappa=2$。求与这组数据相容的 $e$。若另知在 $E=0,\varepsilon=1$ 时测得 $D=-2$，确定其符号。

</div>

<div data-mb-exercise="piezo-fixed-displacement-field-offset">

**练习 1.5.** 取 $c=2,e=1,\kappa=2$。写出固定 $D=2$ 时 $E,T$ 随 $\varepsilon$ 的线性关系，并与固定 $E=0$ 时的应力直线比较斜率与截距。

</div>
