# 第五十章　平面布朗路绕过多少有向面积：从随机积分到双曲余弦

记录一条平面路径时，两个坐标的起点和终点只能告诉我们走到了哪里，不能告诉我们途中绕过多少面积；第四十三章正是用细环说明这一缺失的量会影响二阶积分。在布朗模型里，面积本身不是高斯变量，但它与终点的联合变换可以精确算出。本章不先求一个三维偏微分方程的通解，而是利用旋转对称挑选一族径向的终端函数，把计算关在一个标量微分方程里。

## 50.1 确定面积的因子与共同波动

设 $B_s=(X_s,Y_s)$ 是从零出发的标准平面布朗运动，两坐标独立，各自的方差为 $s$。记
$$
A_t=\frac12\int_0^t(X_s\,dY_s-Y_s\,dX_s).
$$
这采用有向几何面积的规范，即正向绕单位方形一圈给一，不是两倍面积。将路径末点沿直线接回原点时，该直线段的 $x\,dy-y\,dx$ 为零，因此不用另外修正。因 $[X,Y]=0$，在这两个交叉积分上，Stratonovich 和 Itô 取同一数值。旋转保持 $A_t$，镜像反射反转其符号。

从协变差直接得到
$$
d[A]_s=\tfrac14|B_s|^2\,ds,\qquad
d[X,A]_s=-\tfrac12Y_s\,ds,\qquad
d[Y,A]_s=\tfrac12X_s\,ds.
$$
这些交叉项不为零，所以不能把 $A$ 当作附加的独立一维扩散。令 $z=(x,y)$，对 $e^{i\lambda a}f(z)$ 应用 Itô 公式，提出 $e^{i\lambda a}$ 后的漂移算子为
$$
\mathcal L_\lambda f=\tfrac12\Delta f
 +\tfrac{i\lambda}{2}(x\partial_y-y\partial_x)f
 -\tfrac{\lambda^2}{8}|z|^2f.
$$
其中中间项来自 $B$ 与 $A$ 的协变差，最后一项来自 $[A]$。对径向函数，中间项为零。

## 50.2 径向高斯乘子闭合

**定理 50.1（面积和平方终点的联合变换）。** 对 $t>0,a\ge0,\lambda\in\mathbb R$，令 $k=|\lambda|/2$。则
$$
\mathbb E[e^{i\lambda A_t-a|B_t|^2/2}]
=\left(\cosh(kt)+\frac{a}{k}\sinh(kt)\right)^{-1},
$$
在 $k=0$ 时右式按连续延拓取 $(1+at)^{-1}$。特别地，$A_t$ 的特征函数为 $1/\cosh(\lambda t/2)$。

**证明。** 找满足 $\partial_u f=\mathcal L_\lambda f$ 的径向函数 $f(u,z)=g(u)e^{-b(u)|z|^2/2}$，初值为 $g(0)=1,b(0)=a$。二维有 $\Delta f=(-2b+b^2|z|^2)f$，逐项比较给
$$
b'=k^2-b^2,\qquad g'=-bg.
$$
令 $D(u)=\cosh(ku)+(a/k)\sinh(ku)$（$k=0$ 时为 $1+au$），则 $D''=k^2D$，$b=D'/D$、$g=1/D$ 满足以上方程。在 $u\ge0$ 有 $D\ge1,D'\ge0$，所以 $0<f\le1$。用 Itô 公式核对 $e^{i\lambda A_s}f(t-s,B_s)$ 的漂移为零，故它是有界局部鞅，也是真鞅。比较 $s=0$ 和 $s=t$ 的期望即得结论。

$\lambda=0$ 时是二维正态平方半径的 Laplace 变换。反过来 $a=0$ 时是 Lévy 面积公式，见 [Lévy 的 Berkeley 论文](https://doi.org/10.1525/9780520411586-015)。小 $\lambda$ 展开给 $\operatorname{Var}A_t=t^2/4$；也可直接由 Itô 等距和 $\mathbb E|B_s|^2=2s$ 得此值。这说明面积的自然尺度是时间 $t$，而单个布朗坐标的自然尺度是 $\sqrt t$。

## 50.3 用径向变换还原终点核

**推论 50.2（Fourier 加权的终点密度）。** 对固定 $\lambda$，复测度 $\mathbb E[e^{i\lambda A_t}\mathbf1_{\{B_t\in dz\}}]$ 的密度为
$$
K_\lambda(t,z)=\frac{k}{2\pi\sinh(kt)}
              \exp\!\left[-\frac{k\coth(kt)}2|z|^2\right],
$$
其中 $k=0$ 时为标准平面热核 $(2\pi t)^{-1}e^{-|z|^2/(2t)}$。

**证明。** 联合规律对平面旋转不变，所以这个复测度为径向。径向有限复测度由其平方半径的 Laplace 变换确定：对任一连续有界函数，可先对旋转平均变成径向函数；平方半径上的 Laplace 唯一性可分解到实、虚有限符号测度，只需用 $u=e^{-|z|^2/2}$ 后的多项式稠密性。定理 50.1 的右式等于
$$
\frac1{\cosh(kt)}\cdot\frac1{1+a\,\tanh(kt)/k},
$$
是质量为 $1/\cosh(kt)$、每坐标方差为 $\tanh(kt)/k$ 的径向高斯测度的平方半径变换。展开它的密度即得。对 $k\to0$ 取极限得到未加权核。

这个加权密度不是新的一般概率密度，其总质量小于一（除非 $\lambda=0$）；用它要保留 Fourier 权重。下一章把这个密度除以原终点热核，得到给定终点的面积律，并把条件模拟化成带明确截断误差的独立随机级数。

## 习题

<div data-mb-exercise="ch50-ex01">

逐项推导 $d[X,A],d[Y,A],d[A]$，并说明算子 $\mathcal L_\lambda$ 中的旋转一阶项来自哪两项。

</div>

<div data-mb-exercise="ch50-ex02">

不用特征函数，由 Itô 等距算出 $A_t$ 的方差；再用 $1/\cosh(\lambda t/2)$ 在零点的展开复核。

</div>

<div data-mb-exercise="ch50-ex03">

若平面路径的两个布朗坐标都乘 $\sigma>0$，并只观测到时间 $t$，写出面积的尺度律和特征函数。为什么该缩放不同于端点的空间缩放？

</div>

<div data-mb-exercise="ch50-ex04">

用平面反射证明对任意实数 $\lambda$ 和 $a\ge0$，$\mathbb E[e^{i\lambda A_t-a|B_t|^2/2}]$ 为实数。对同一个 $\lambda$，求 $K_\lambda(t,z)$ 的总质量。

</div>

<div data-mb-exercise="ch50-ex05">

给定 $a\ge0$，将定理 50.1 的右式在 $\lambda=0$ 展开至二阶，求 $\mathbb E[A_t^2e^{-a|B_t|^2/2}]$。

</div>
