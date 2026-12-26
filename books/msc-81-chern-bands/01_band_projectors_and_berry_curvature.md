# 第一章　怎样用谱投影计算 Berry 曲率

在二维参数平面上逐点求 Hermite 矩阵的本征向量时，每次求解都可以给向量乘一个复相位。相邻两点的向量可能有明显不同，仅仅因为使用了不同相位。若要测量某个能带的本征态随参数的弯曲程度，先要找到一个只依赖该本征空间的量。本章从可直接写出的投影出发，然后把它同在局部所选向量联系起来。

## 1.1　从两能级矩阵取出下能带

给定二维参数 $k=(k_x,k_y)$，令

$$
H(k)=d_0(k)I+\mathbf d(k)\cdot\boldsymbol{\sigma},
\qquad \mathbf d=(d_x,d_y,d_z)\in\mathbb R^3,
$$

其中 $d_0$ 为实值函数，Pauli 矩阵为

$$
\sigma_x=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
\sigma_y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\qquad
\sigma_z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

对实三维向量 $a,b$，矩阵乘法给出

$$
(a\cdot\boldsymbol{\sigma})(b\cdot\boldsymbol{\sigma})
=(a\cdot b)I+i(a\times b)\cdot\boldsymbol{\sigma}.
$$

取 $a=b=\mathbf d$，得 $(H-d_0I)^2=|\mathbf d|^2I$。对 $\mathbf d\ne0$，上、下本征值是 $E_\pm=d_0\pm|\mathbf d|$。令 $n=\mathbf d/|\mathbf d|$，则下能带的正交投影为

$$
P(k)=\frac{I-n(k)\cdot\boldsymbol{\sigma}}2.
$$

确实，$(n\cdot\boldsymbol{\sigma})^2=I$ 给出 $P^2=P$，且矩阵自伴、迹为 $1$。同时 $HP=E_-P$。只要在某个区域内 $\mathbf d$ 不为零，那里就可以用这个公式平滑地追踪 $P$。

## 1.2　曲率可以脱离选取的相位计算

从此假设矩阵至少二次连续可微。若在某个邻域内 $Pe_j\ne0$，可以令 $u=Pe_j/\|Pe_j\|$ 选一个光滑的下能带单位向量，其中 $e_j$ 是一个固定的标准基向量。取复内积为 $u^\dagger v$。局部 Berry 联络的分量为 $A_\ell=i u^\dagger\partial_\ell u$，$\ell=x,y$，曲率为 $\mathcal F_{xy}=\partial_x A_y-\partial_y A_x$。

若换成 $u'=e^{i\chi}u$，则 $A'_\ell=A_\ell-\partial_\ell\chi$。所以光滑局部相位改变后，混合偏导相消，曲率保持不变。更直接的方式是跳过选择本征向量。

**定理 1.1（投影曲率公式）。** 以 $dk_x\wedge dk_y$ 为正定向，下能带的 Berry 曲率满足

$$
\mathcal F_{xy}
=i\operatorname{tr}\bigl(P[\partial_xP,\partial_yP]\bigr)
=\frac12 n\cdot(\partial_x n\times\partial_y n)
=\frac{\mathbf d\cdot(\partial_x\mathbf d\times\partial_y\mathbf d)}{2|\mathbf d|^3}. \tag{1.1}
$$

**证明。** 从 $P=uu^\dagger$ 与 $u^\dagger u=1$ 得到 $(\partial_\ell P)u=(I-P)\partial_\ell u$。因而迹的第一项为 $(\partial_xu)^\dagger(I-P)\partial_y u$，第二项交换 $x,y$。两项的 $P$ 分量相减为零，因为它等于
$-(u^\dagger\partial_xu)(u^\dagger\partial_yu)+(u^\dagger\partial_yu)(u^\dagger\partial_xu)$。留下的差乘 $i$ 就是局部 $\partial_x A_y-\partial_y A_x$。

再把 $\partial_\ell P=-(\partial_\ell n)\cdot\boldsymbol{\sigma}/2$ 代入，可得交换子为 $i(\partial_x n\times\partial_y n)\cdot\boldsymbol{\sigma}/2$。对任何 $v\in\mathbb R^3$，有 $\operatorname{tr}\bigl(P(v\cdot\boldsymbol{\sigma})\bigr)=-n\cdot v$。这证明第二个表达式。最后用 $n=\mathbf d/|\mathbf d|$ 展开偏导；三重积中凡出现两个共线于 $\mathbf d$ 的因子都为零，恰剩下式 (1.1) 的最后一项。$\square$

## 1.3　一个局部算例与它的边界

取 $\mathbf d(x,y)=(x,y,m)$，其中 $m$ 为非零常数。在整个平面上，下能带与上能带分开，带间距是 $2\sqrt{x^2+y^2+m^2}$。把 $\partial_x\mathbf d=(1,0,0)$、$\partial_y\mathbf d=(0,1,0)$ 代入 (1.1)，得到

$$
\mathcal F_{xy}(x,y)=\frac{m}{2(x^2+y^2+m^2)^{3/2}}.
$$

当 $m=2$ 时，$(x,y)=(1,2)$ 的曲率为 $1/27$。若改为 $m=-2$，带间距逐点相同，而曲率在每一点反号。这个比较说明能量谱本身不足以确定曲率。习题 1.5 会算出这个平面模型在圆盘上的曲率积分；到了闭合的动量环面，下一章将解释为何归一化后的积分受到更强的约束。

## 习题

<div data-mb-exercise="scalar-shift-and-projector">

**1.1　共同能量偏移。** 取 $\mathbf d=(0,0,2)$，先取 $d_0=0$，再取 $d_0=3$。求两次的本征值、下能带投影和带间距。

</div>

<div data-mb-exercise="projected-chart-sections">

**1.2　投影在哪个标准基向量上非零。** 由 $P=(I-n\cdot\boldsymbol{\sigma})/2$ 求 $\|Pe_1\|^2$ 和 $\|Pe_2\|^2$。在 $n$ 为北极、南极和赤道时分别选择可用的向量。

</div>

<div data-mb-exercise="connection-from-angle-vector">

**1.3　用一个显式向量计算曲率。** 取局部坐标 $(x,\beta)$ 和单位向量 $u=(\cos(\beta/2),e^{ix}\sin(\beta/2))^{\mathsf T}$。计算 $A_x,A_\beta$ 与 $\mathcal F_{x\beta}$。

</div>

<div data-mb-exercise="phase-shift-curvature">

**1.4　人为加入变化的相位。** 在习题 1.3 的向量上乘 $e^{ix\beta}$。求新联络的两个分量，验证得到的曲率与原来相同。

</div>

<div data-mb-exercise="disk-integrated-curvature">

**1.5　圆盘上的曲率积分。** 对 §1.3 的平面模型取 $m>0$，求半径 $R$ 的圆盘上的曲率积分。让 $R\to\infty$ 后除以 $2\pi$，求所得的极限。

</div>
