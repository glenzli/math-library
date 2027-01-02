# 第二十四章　黎曼度量的共形变换与曲率

黎曼度量乘以正的光滑函数后，切向量之间的夹角保持不变，而长度随基点发生缩放。非常数共形因子改变联络和曲率，所产生的修正项包括其二阶导数及梯度平方。本章由两 Levi-Civita 联络之差推导截面、Ricci 和标量曲率的共形变换律，并用上半空间模型验证公式的符号与系数。

## 24.1　共形变换下 Levi-Civita 联络的差

设 $(M^n,g)$ 是光滑黎曼流形，$n\ge2$，令 $\widetilde g=e^{2\omega}g$，其中 $\omega$ 是光滑实函数。旧度量的 Levi-Civita 联络记为 $\nabla$；除非明确加波浪号，梯度、范数、Hessian 都用 $g$。取 $\Delta_g\omega=\operatorname{tr}_g\nabla^2\omega$，它在欧氏空间是二阶偏导之和。曲率符号沿用[第十章](10_curvature_and_sectional_curvature.md)，使欧氏单位球面内在曲率为正。

**命题 24.1（两联络之差）。** 令 $W=\nabla\omega$，则
$$
\widetilde\nabla_XY=\nabla_XY+B(X,Y),\qquad
B(X,Y)=d\omega(X)Y+d\omega(Y)X-g(X,Y)W .
\tag{24.1}
$$
**证明。** 式（24.1）中的 $B$ 是光滑逐点双线性型，故 $\nabla+B$ 仍满足联络的函数线性与 Leibniz 法则。对 $X,Y,Z$，有
$$
g(B(X,Y),Z)+g(Y,B(X,Z))=2d\omega(X)g(Y,Z),
$$
其余四项成对抵消。因此联络 $\nabla+B$ 对度量 $e^{2\omega}g(Y,Z)$ 满足相容性，附加项恰为共形因子的方向导数贡献。由于 $B$ 对 $X,Y$ 对称，新联络亦无挠；由 Levi-Civita 联络的唯一性得式（24.1）。共形变换保角，但一般不保持联络，联络之差由 $B$ 给出。

## 24.2　截面、Ricci 与标量曲率变换律

**定理 24.2（共形曲率公式）。** 在一点用 $g$-正交单位向量 $X,Y$ 张成平面 $\Pi$，记 $H=\nabla^2\omega$。有
$$
\begin{aligned}
e^{2\omega}\widetilde K(\Pi)
  &=K(\Pi)-H(X,X)-H(Y,Y)\\
  &\quad +(d\omega(X))^2+(d\omega(Y))^2-|W|_g^2.
\end{aligned}
\tag{24.2}
$$
因而
$$
\begin{aligned}
\widetilde{\operatorname{Ric}}
 &=\operatorname{Ric}-(n-2)(H-d\omega\otimes d\omega)
       -(\Delta_g\omega+(n-2)|W|_g^2)g,\\
\widetilde{\operatorname{Scal}}
 &=e^{-2\omega}\bigl(\operatorname{Scal}-2(n-1)\Delta_g\omega
                  -(n-1)(n-2)|W|_g^2\bigr).
\end{aligned}
\tag{24.3}
$$
这里比较的 Ricci 曲率是同一切空间上的两个双线性形式，而非分别使用旧、新度量升指标后的线性算子。

**证明。** 代入 $\widetilde\nabla=\nabla+B$，将二次求导展开，含延拓向量场导数的项由协变导数与 Lie 括号约去：
$$
(\widetilde R-R)(X,Y)Y
=(\nabla_XB)(Y,Y)-(\nabla_YB)(X,Y)
  +B(X,B(Y,Y))-B(Y,B(X,Y)).
$$
为计算它沿 $X$ 的分量，记 $a=d\omega(X), b=d\omega(Y), w^2=|W|_g^2$。$\nabla g=0$，代入式（24.1）后两个导数项沿 $X$ 的分量依次是 $-H(X,X)$ 和 $H(Y,Y)$。例如 $(\nabla_X B)(Y,Y)=2H(X,Y)Y-\nabla_X W$ 在点上给第一项。另一方面，
$$
B(Y,Y)=2bY-W,\qquad B(X,Y)=aY+bX.
$$
因此 $B(X,B(Y,Y))$ 沿 $X$ 的分量是 $2b^2-w^2$，$B(Y,B(X,Y))$ 沿 $X$ 的分量为 $b^2-a^2$。相减便给 $a^2+b^2-w^2$。把结果代回截面曲率时，分子换用 $\widetilde g$ 会乘 $e^{2\omega}$，分母的 Gram 行列式乘 $e^{4\omega}$；于是得到式（24.2）。

固定旧单位向量 $X$，补成 $g$-正交基 $(X,E_2,\ldots,E_n)$。在同一个 $X$ 上评估新 Ricci，等于 $\sum_{i=2}^n e^{2\omega}\widetilde K(\operatorname{span}(X,E_i))$。二阶项的和是 $-(n-2)H(X,X)-\Delta_g\omega$；梯度平方项的和是 $(n-2)((d\omega(X))^2-|W|^2)$。由齐次性和极化即得 Ricci 公式。再用 $\widetilde g^{-1}=e^{-2\omega}g^{-1}$ 取迹：两处 Laplace 项的系数相加是 $-2(n-1)$，两处平方项的系数相加是 $-(n-1)(n-2)$，得到标量曲率式。

## 24.3　上半空间模型与二维共形变化

在欧氏上半空间 $x_n>0$ 取 $\omega=-\log x_n$。记旧度量里的单位竖直方向为 $e_n$，则 $H=x_n^{-2}\,dx_n^2=d\omega\otimes d\omega$，且 $|W|^2=x_n^{-2}$。无论截面怎样倾斜，式（24.2）中的两项 $-H$ 与两项方向导数平方都逐项相消。因此
$$
\widetilde K=-e^{-2\omega}|W|^2=-1.
$$
因此模型的每个截面曲率均为同一负常数，而不限于水平或竖直坐标平面。该结果与第十章的二维上半平面模型一致。

在二维，张成 $\Pi$ 的两个单位方向已经穷尽梯度，式（24.2）的三项梯度平方完全相消，只剩
$$
\widetilde K=e^{-2\omega}(K-\Delta_g\omega),\qquad
\widetilde K\,dA_{\widetilde g}=(K-\Delta_g\omega)dA_g .
\tag{24.4}
$$
对闭曲面，第二项的积分由散度定理为零，故总 Gauss 曲率在共形类中保持不变。若曲面为具有光滑或分段光滑普通角点边界的紧区域，且共形函数光滑延至边界，则由标准散度定理，该项积分为旧度量下的外单位法向导数边界积分的相反数，不能沿用闭曲面的不变性结论。高维的标量曲率变换式包含 $\Delta_g\omega$ 和梯度平方项；下一章将通过改变共形因子的表示，将梯度平方项合并到未知函数的线性微分算子中。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 令 $\omega=c$ 为常数。说明两联络、截面曲率、作为双线性型的 Ricci、升指标后的 Ricci 算子以及标量曲率分别怎样变化。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 在开平面取 $\omega(x,y)=ax+by$。用式（24.4）求曲率；若 $(a,b)\ne(0,0)$，再构造一个复变量局部等距映射到欧氏平面，并解释为何不能据此断言它全局单射。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 对正文上半空间模型，直接代入 Ricci 和标量曲率式，再独立从每个截面曲率为 $-1$ 求一遍，核对二者一致。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 在欧氏三维空间上取 $\omega(x)=f(x_1)$。求坐标平面 $(e_1,e_2)$、$(e_2,e_3)$ 的新截面曲率以及标量曲率，解释当 $f'$ 非零、$f''=0$ 时哪一类坐标截面受到影响。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 欧氏平面单位圆盘上取 $\omega(x,y)=a(x^2+y^2)$。直接由变换式求新度量的总高斯曲率，再用圆周的外法向导数复核。哪一步说明不该直接套用闭曲面上的不变结论？

</div>
