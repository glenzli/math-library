# 第二十三章　站心东、北、天与椭球的弓高

在参考椭球上标出两个同高点，用第一个点的切平面作为水平基准。对着第二点量一条直线，仪器为什么会读到一点向下的分量？等高说的是到椭球表面的法线高相同，并不是三维弦保持在同一个切平面。这个差别一阶看不出来，却会随距离的平方增长；在扁椭球上，正东和正北的下沉量还不相同。本章先统一两个坐标基准，再用一个局部二次式反映两个主方向的曲率。

## 23.1　把全局坐标差转到站心坐标

沿用[第二十二章](22_cartesian_ellipsoid_normal_height_and_inverse.md)的坐标 $R(\lambda,\varphi,h)$。固定基准点 $R_0=R(\lambda_0,\varphi_0,h_0)$，其中 $h_0\ge0$、$-\pi/2<\varphi_0<\pi/2$。令
$$
\begin{aligned}
e_E&=(-\sin\lambda_0,\cos\lambda_0,0),\\
e_N&=(-\sin\varphi_0\cos\lambda_0,-\sin\varphi_0\sin\lambda_0,\cos\varphi_0),\\
e_U&=(\cos\varphi_0\cos\lambda_0,\cos\varphi_0\sin\lambda_0,\sin\varphi_0).
\end{aligned}
\tag{23.1}
$$
这些向量分别沿纬圈正向、经线正向与椭球法线向外。对任意第二点 $R_1$，依次记
$$
(E_{\rm loc},N_{\rm loc},U_{\rm loc})
=\big(e_E\cdot(R_1-R_0),e_N\cdot(R_1-R_0),e_U\cdot(R_1-R_0)\big).
\tag{23.2}
$$
这就是局部东、北、天坐标（ENU）。要先减去起点，再旋转向量；把全局位置直接乘以旋转矩阵并不会把起点移到原点。

**命题 23.1（正交变换及三个一阶尺度）。** 式 (23.1) 给出一个正交的右手标架。在基准点，$R$ 对经度、纬度和高度的三个偏导数是
$$
R_\lambda=(N_0+h_0)\cos\varphi_0\,e_E,\qquad
R_\varphi=(M_0+h_0)e_N,\qquad R_h=e_U,
\tag{23.3}
$$
其中 $N_0=N(\varphi_0)$、$M_0=M(\varphi_0)$ 是[第九章](09_ellipsoid_metric_and_cylindrical_projections.md)的两个长度因子。角度在微分中一律用弧度。

**证明。** 三个向量的平方长度都为 $1$，两两内积为零，直接叉乘给出 $e_E\times e_N=e_U$，所以逆变换用三向量按坐标作线性组合。第九章已经求出表面点的 $p_\lambda=N\cos\varphi\,e_E$、$p_\varphi=M e_N$；在一般 $(\lambda,\varphi)$ 处，$\partial_\lambda u=\cos\varphi\,e_E$、$\partial_\varphi u=e_N$。对 $R=p+h u$ 求偏导得到式 (23.3)。因此近处的一阶经向、纬向位移分别读成北向和东向长度，但有限差值仍须使用式 (23.2)。

## 23.2　等高面为什么在切平面下方

在此处只比较 $h=h_0$ 的点。用 $R_1=R(\lambda_0+\delta_\lambda,\varphi_0+\delta_\varphi,h_0)$，令 $\|\delta\|=(\delta_\lambda^2+\delta_\varphi^2)^{1/2}$。

**定理 23.2（切平面中的二阶弓高）。** 对固定非极基准点，$\delta\to0$ 时，
$$
 U_{\rm loc}=-\frac12\Big[(N_0+h_0)\cos^2\varphi_0\,\delta_\lambda^2+
                   (M_0+h_0)\delta_\varphi^2\Big]+O(\|\delta\|^3).
\tag{23.4}
$$
也可以用实际读到的水平坐标表示。令 $d=\sqrt{E_{\rm loc}^2+N_{\rm loc}^2}$，则
$$
 U_{\rm loc}=-\frac12\left(\frac{E_{\rm loc}^2}{N_0+h_0}
                 +\frac{N_{\rm loc}^2}{M_0+h_0}\right)+O(d^3).
\tag{23.5}
$$
余项常数依赖固定的椭球和基准点；这不是在跨越极点或图幅切缝时统一有效的角度估计。

**证明。** 在式 (23.2) 中固定起点的 $e_U$，对目标坐标作二阶 Taylor 展开。式 (23.3) 说明一阶部分全为零。求 $R_{\lambda\lambda}$ 时，$e_E$ 对 $\lambda$ 的导数是 $(-\cos\lambda,-\sin\lambda,0)$，与基准 $e_U$ 的内积是 $-\cos\varphi_0$；于是该二阶项为 $-(N_0+h_0)\cos^2\varphi_0$。同样，$\partial_\varphi e_N=-e_U$，并且长度因子的导数只贡献沿 $e_N$ 的分量，故 $e_U\cdot R_{\varphi\varphi}=-(M_0+h_0)$。混合导数 $\partial_\varphi R_\lambda$ 仍沿 $e_E$，与 $e_U$ 正交。这三个结果给出式 (23.4)。

由式 (23.3)，$E_{\rm loc}=(N_0+h_0)\cos\varphi_0\,\delta_\lambda+O(\|\delta\|^2)$，$N_{\rm loc}=(M_0+h_0)\delta_\varphi+O(\|\delta\|^2)$。两个一次系数均正，因此小邻域内 $d$ 与 $\|\delta\|$ 同阶。将两个关系分别平方，误差为 $O(\|\delta\|^3)$，代入式 (23.4) 即得式 (23.5)。

**命题 23.3（下沉方向不只是局部结论）。** 对任意与 $R_0$ 同法线高的点 $R_1$，都有 $U_{\rm loc}\le0$，且 $R_1\ne R_0$ 时严格小于零。

**证明。** 写 $R_i=p_i+h_0 u_i$，其中 $u_0=e_U$。由第二十二章内积论证，$u_0\cdot(p_1-p_0)\le0$。若 $p_1\ne p_0$，因椭球正定且两个表面点都有 $A$-范数一，内积等号只在 $p_1=p_0$ 时达到。并且 $h_0u_0\cdot(u_1-u_0)=h_0(u_0\cdot u_1-1)\le0$。相加给出结论；若两个足点相同，法线和高度也相同，不能对应不同的 $R_i$。

## 23.3　球面的精确检查与曲率差

**例 23.4（球面弓高）。** 当 $a=b$ 时，等高面是半径 $r=a+h_0$ 的球，且地心的局部坐标为 $(0,0,-r)$。因此
$$
 E_{\rm loc}^2+N_{\rm loc}^2+(U_{\rm loc}+r)^2=r^2.
$$
对靠近原点的分支，
$$
 U_{\rm loc}=-r+\sqrt{r^2-d^2}
      =-\frac{d^2}{r+\sqrt{r^2-d^2}}
      =-\frac{d^2}{2r}+O(d^4).
$$
分母式避免了计算小弓高时相减两个近似相等的数。它也显示球面任意水平朝向的一阶曲率效应相同。扁椭球的 $M_0$ 一般小于 $N_0$，因此同样短的切平面水平长度，在北向通常有更大的弓高。这里谈的是弦的站心读数，不是沿地面走过的测地距离。

## 习题

<div data-mb-exercise="ch23-ex01">

**练习 23.1（标架与保长）。** 取 $\cos\lambda_0=3/5,\sin\lambda_0=4/5,\cos\varphi_0=4/5,\sin\varphi_0=3/5$。计算直角坐标差 $(5,5,5)$ 的 ENU 分量，并用长度误差检查旋转。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2（赤道的精确弓高）。** 以赤道点为基准，与下一点保持相同纬度、高度，仅增经度 $\delta$。精确求 $(E_{\rm loc},N_{\rm loc},U_{\rm loc})$，并用其中的 $\delta^2$ 项核对式 (23.4)。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3（东、北两种曲率）。** 取 $a=5,b=4,h_0=1$ 的赤道基准点。沿纬圈或经线分别选邻近等高点，使两个方向读到的水平长度都是 $d>0$。求两种弓高绝对值之比在 $d\to0$ 时的极限（北向除以东向）。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4（球面上的二次误差）。** 球面等高半径为 $10$，近分支上局部水平坐标分别为 $3,4$。算出精确 $U_{\rm loc}$ 及其二次近似，求二者之差。只用平方根的代数性质证明二次近似系统性低估下沉量的绝对值。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5（法线高差不等于站心读数）。** 先让目标点和起点同经纬，仅将法线高改为 $h_1\ge0$，求站心坐标。再让目标点改变经纬且保持 $h_1=h_0$。判断站心天坐标能否直接替代两点的椭球高度差，并给一个精确反例。

</div>

[习题解答](SOLUTIONS.md#第二十三章) · [返回目录](README.md)
