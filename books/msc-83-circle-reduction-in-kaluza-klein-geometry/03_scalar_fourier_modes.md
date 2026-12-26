# 第三章　一个额外圆周怎样改变标量的谱

假想在总空间上给每个点写下一个数值，用它表示一个标量场。先固定底空间的位置，沿附着的圆读数，就能把这圈数据分解成整数频率。随后沿底空间移动，同一频率的相位会受到圆纤维联络的影响。回到第一章的两个圆，可以直接比较相同曲率下哪些频率仍需要额外的底空间变化。

## 3.1 从总空间梯度到一个模态

用 $\Delta=\operatorname{div}\nabla$ 约定拉普拉斯算子的符号。沿用[第一章](01_circle_metrics_and_holonomy.md)的常半径度量与 $X_i=\partial_{x^i}-A_i\partial_\theta$。给定光滑复标量 $f$，令 $G=\det(g_{ij})$。它的第 $n$ 个 Fourier 模态是 $f_n(x,\theta)=u_n(x)e^{in\theta}$，其中
$$
u_n(x)=\frac{1}{2\pi}\int_0^{2\pi}f(x,\theta)e^{-in\theta}\,\mathrm d\theta,\qquad n\in\mathbb Z .
$$
对实值 $f$，$u_{-n}=\overline{u_n}$。在底空间定义作用于第 $n$ 个系数的导数
$$
D_i^{(n)}u=\partial_{x^i}u-inA_i u.
$$

**定理 3.1（单模态约化）。** 对任意光滑 $u$ 和 $n\in\mathbb Z$，有
$$
\Delta_{\widetilde g}(u e^{in\theta})=e^{in\theta}L_n u,\qquad
L_n u=\frac1{\sqrt G}D_i^{(n)}\!\left(\sqrt G\,g^{ij}D_j^{(n)}u\right)
-\frac{n^2}{a^2}u .
$$
式中 $i,j$ 在底空间坐标范围内求和，$g^{ij}$ 是 $g_{ij}$ 的逆矩阵元。

**证明。** 水平基底与竖直方向正交，且水平度量逆矩阵是 $g^{ij}$。因此对任意光滑 $f$，
$$
\nabla_{\widetilde g} f=g^{ij}(X_j f)X_i+a^{-2}(\partial_\theta f)\partial_\theta,
$$
复值情形按线性延拓。由体积密度 $a\sqrt G$，一个写成 $V^iX_i+V^\theta\partial_\theta$ 的向量场的散度为
$$
\frac{1}{\sqrt G}X_i(\sqrt G V^i)+\partial_\theta V^\theta .
$$
确实，它在坐标基底的纤维分量是 $V^\theta-A_i V^i$；因为 $a,\sqrt G,A_i$ 与 $\theta$ 无关，通常的坐标散度公式化为上式。将梯度代入再取 $f=ue^{in\theta}$。此时 $X_i(ue^{in\theta})=e^{in\theta}D_i^{(n)}u$，而 $\partial_\theta^2(ue^{in\theta})=-n^2ue^{in\theta}$，故得到所求式。$\square$

这说明每个单模态在拉普拉斯作用下留在原频率上。$n=0$ 时，$L_0$ 正是底空间的拉普拉斯。非零频率既增加了 $n^2/a^2$ 的竖直能量，也使底空间导数带上 $A$。

## 3.2 能量下界与规范协变

在 $\theta'=\theta+\chi(x)$、$A'=A-d\chi$ 下，同一个标量写成 $u'e^{in\theta'}$，其中 $u'=e^{-in\chi}u$。直接求导得到 $D^{(n)\prime}u'=e^{-in\chi}D^{(n)}u$，故 $L_n'u'=e^{-in\chi}L_nu$。对角值 $\chi$ 选局部实提升即可核对，整数 $n$ 使相位变换在全局有定义。

**命题 3.2（模态能量）。** 设 $M$ 是无边界的紧黎曼流形，或 $u$ 在无边界的 $M$ 上具有紧支撑。记 $|D^{(n)}u|_g^2=g^{ij}\overline{D_i^{(n)}u}D_j^{(n)}u$。则
$$
\int_M\overline u(-L_nu)\,\mathrm d\operatorname{vol}_g
=\int_M|D^{(n)}u|_g^2\,\mathrm d\operatorname{vol}_g
+\frac{n^2}{a^2}\int_M|u|^2\,\mathrm d\operatorname{vol}_g .
$$
特别地，在紧底空间上，$-L_n$ 的非零光滑本征函数对应的本征值至少为 $n^2/a^2$。取到下界当且仅当该函数满足 $D^{(n)}u=0$。

**证明。** 将 $f=ue^{in\theta}$ 代入总空间分部积分公式 $\int_E \bar f(-\Delta_{\widetilde g}f)=\int_E|\nabla_{\widetilde g}f|^2$，边界通量因无边界或紧支撑为零。水平、竖直部分的贡献分别是 $|D^{(n)}u|_g^2$ 与 $n^2|u|^2/a^2$。左侧由定理 3.1 化为 $\bar u(-L_nu)$。两边的圆周积分同乘 $2\pi a$，约去便得等式。本征函数非零，除以其 $L^2$ 范数的平方得到本征值下界。一阶项非负且连续，积分为零等价于处处为零。反过来，若 $D^{(n)}u=0$，约化算子公式直接给出 $-L_nu=(n^2/a^2)u$。$\square$

沿底空间曲线，方程 $D^{(n)}u=0$ 给出 $u(x(t))=u(x(0))\exp(in\int_0^t A(\dot x(s))\,\mathrm ds)$。因此在连通底空间上，非零解的模处处相同，沿每一条闭合曲线还必须满足 $e^{in\oint A}=1$。这个必要条件会排除某些平坦联络下的精确竖直能量本征值。

## 3.3 两个圆构成的完整算例

取 $M=S^1$、$g=dx^2$、$A=\alpha\,dx$。总空间是两个周期都为 $2\pi$ 的环面。对双整数模态 $e^{i(mx+n\theta)}$，$m,n\in\mathbb Z$，公式给出
$$
-\Delta_{\widetilde g}e^{i(mx+n\theta)}
=\left[(m-n\alpha)^2+\frac{n^2}{a^2}\right]e^{i(mx+n\theta)} .
$$
这些模态在密度为常数 $a$ 的环面上正交，并由环面的 Fourier 级数给出完备系。因此在固定 $n$ 下，最小值是 $n^2/a^2+\operatorname{dist}(n\alpha,\mathbb Z)^2$。这里 $\operatorname{dist}(t,\mathbb Z)$ 是 $t$ 到最近整数的距离。

例如 $\alpha=1/3$、$a=1/2$ 时，$n=1$ 的最小值为 $4+1/9$，但 $n=3$ 可以取 $m=1$，此时的最小值恰为 $36$。若把 $\alpha$ 改为 $0$，两种模型的曲率仍都为零，而 $n=1$ 的最小值变为 $4$。这个差别由底空间一圈的回转决定。把 $\alpha$ 加上整数 $k$ 时，重新标记 $m\mapsto m+nk$ 会保留整个本征值列表，与第一章的全局角度变换吻合。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 在两个圆模型中取 $\alpha=1/2$、$a=2$。求 $n=1$ 与 $n=2$ 两个模态子空间各自的最小本征值，并列出达到最小值的全部底空间整数 $m$。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 取 $\chi=kx\bmod2\pi$，$k\in\mathbb Z$。对同一个标量 $e^{i(mx+n\theta)}$ 写出采用 $\theta'$ 的新标号，并逐项核对本征值。比较这一坐标变换与正文中把参数加上 $k$ 时的标号方式。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 在欧氏平面取 $A=Bx\,dy$。把 $L_n$ 写成 $\partial_x,\partial_y$ 的显式表达，再应用到 $u(x,y)=v(x)e^{i\ell y}$，其中 $\ell\in\mathbb R$。只需求出算子的作用表达，不要求解本征值。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 设底空间连通，$n\ne0$。证明若 $F=dA$ 在某一点非零，就没有非零的全局光滑解 $D^{(n)}u=0$。在紧底空间上这对命题 3.2 的本征值下界意味着什么？

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 在两个圆的模型中令 $f(x,\theta)=\cos(mx+n\theta)$，其中 $m,n$ 为整数且 $(m,n)\ne(0,0)$。用复 Fourier 模态计算 $-\Delta_{\widetilde g}f$，并求 $\int_E|\nabla_{\widetilde g} f|^2\,\mathrm d\operatorname{vol}_{\widetilde g}$。

</div>

[本章习题解答](SOLUTIONS.md#第三章)
