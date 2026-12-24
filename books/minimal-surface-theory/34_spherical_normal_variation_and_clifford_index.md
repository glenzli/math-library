# 第三十四章　球面中的法向变分，为什么 Clifford 环面有五个不稳定方向

把一张膜沿法向推开，在平面空间里可直接加一个法向向量；在圆球面里，这样做会立刻离开球面，只能沿大圆推。这个改动很小，却让面积的二次项多出一份恒定的负贡献。先把这个贡献从面积元里展开，再到一个可用双 Fourier 级数计算的环面上，看它究竟增加了哪些会使面积降低的形变，并与仅仅转动整个球的方向作比较。

## 34.1 法向大圆怎样改变面积

设 $X:\Sigma\to S^3\subset\mathbb R^4$ 是闭曲面的双侧浸入，$S^3$ 的半径为一。选单位法向 $N$，它既垂直于 $X$，也垂直于曲面切平面。形算子 $S$ 的约定与[欧氏法向变分](08_normal_second_variation_and_catenoid_index.md)相同，即 $dN=-dX\circ S$；这里 $N$ 的导数也确实没有径向分量，因为 $\langle N,X\rangle=0$。沿法向速度 $fN$ 作
$$
X_\tau=\cos(\tau f) X+\sin(\tau f)N.
\tag{34.1}
$$
在某点选正交单位主方向 $e_1,e_2$，主曲率为 $k_1,k_2$，写 $f_i=e_i f$。令 $a_i=\cos(\tau f)-k_i\sin(\tau f)$。变分的两个切向向量相对各自的主方向有系数 $a_i$，并且各再加上 $\tau f_i(-\sin(\tau f)X+\cos(\tau f)N)$；后一个共同方向垂直于原切平面。因此新旧面积元之比的平方为
$$
(a_1a_2)^2+\tau^2(a_2^2f_1^2+a_1^2f_2^2).
$$
对 $\tau$ 展开，$a_1a_2=1-(k_1+k_2)\tau f+(k_1k_2-1)\tau^2f^2+O(\tau^3)$。一阶面积变分仍为 $-2\int_\Sigma Hf\,dA$。在极小情形 $k_1+k_2=0$，且 $2k_1k_2=-|S|^2$，从二次项读出
$$
Q(f)=\left.\frac{d^2}{d\tau^2}\operatorname{Area}(X_\tau)\right|_{\tau=0}
=\int_\Sigma\big(|\nabla f|^2-(|S|^2+2)f^2\big)\,dA.
\tag{34.2}
$$
多出来的 $2$ 来自球面沿法向大圆的二阶缩放。采用 $\Delta=\operatorname{div}\nabla$，相应的二次型算子为 $-\Delta-(|S|^2+2)$。指标是负谱的实维数；零度是算子核的维数，不是所有满足 $Q(f)=0$ 的函数集合的维数。

## 34.2 在 Clifford 环面上数 Fourier 模式

把 $\mathbb R^4$ 写成 $\mathbb C^2$。两个圆的乘积
$$
X_\alpha(u,v)=(\cos\alpha\,e^{iu},\sin\alpha\,e^{iv}),\qquad
N_\alpha=(-\sin\alpha\,e^{iu},\cos\alpha\,e^{iv}),
\quad 0<\alpha<\pi/2
$$
有主曲率 $\tan\alpha,-\cot\alpha$。这是对 $N_\alpha$ 沿 $u,v$ 求导，再除以 $X_\alpha$ 对应的切向导数得到的。于是 $\alpha=\pi/4$ 时极小，称 Clifford 环面，满足
$$
g=\tfrac12(du^2+dv^2),\quad |S|^2=2,\quad
-\Delta e^{i(mu+nv)}=2(m^2+n^2)e^{i(mu+nv)},\qquad m,n\in\mathbb Z.
$$
式 (34.2) 的谱由 $2(m^2+n^2)-4$ 给出。严格为负的整数频率是 $(0,0),(\pm1,0),(0,\pm1)$，对应实函数 $1,\cos u,\sin u,\cos v,\sin v$，指标为五。零特征值对应的格点是 $(\pm1,\pm1)$，即用两对正弦和余弦可写成四个实方向，故零度为四。其余频率给出正二次型。这里先把环面看作每个变量各走一圈的嵌入，再数它的模式；换成参数覆盖时同一个局部度量并不能自动给出同样的谱。

## 34.3 为什么正好有四个旋转零方向

将点写成实向量 $(x,y)\in\mathbb R^2\oplus\mathbb R^2$。对任一实 $2\times2$ 矩阵 $A$，
$$
K_A(x,y)=(Ay,-A^{\mathsf T}x)
$$
是环境旋转的无穷小向量场。沿 Clifford 环面 $N=(-x,y)$，它的法向分量为 $-2x^{\mathsf T}Ay$。当 $A$ 遍历四个矩阵单位时，恰得到四个独立模式 $\cos u\cos v,\cos u\sin v,\sin u\cos v,\sin u\sin v$ 的负值，张成零空间。分别在两个因子内部作旋转只有切向分量，并不会多出两个法向零方向。

这算式区分了两个看起来都不花一阶面积的动作：转动环境当然保持面积，法向改两个圆的相对半径却有严格负的二阶项。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 直接求 $\operatorname{Area}(X_\alpha)$ 并在 $\alpha=\pi/4$ 求二阶导数，与 (34.2) 对 $f=1$ 的结果比较。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 对赤道 $S^2\subset S^3$，利用单位球面球谐谱 $\ell(\ell+1)$ 求指标和零度，指出对应的几何形变。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 在 Clifford 环面上分别求 $f=\cos u,\cos(u+v),\cos(2u)$ 的 $Q(f)$。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 取 $A=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，写出 $K_A$ 的法向分量，直接检查它满足零模方程。若把 $A$ 改成单位矩阵，又得到哪个零模？

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 若只要求 $f$ 的面积平均为零，Clifford 环面二次型是否非负？若再要求它与所有 $m^2+n^2=1$ 的实模式正交，求二次型的符号及等号空间。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
