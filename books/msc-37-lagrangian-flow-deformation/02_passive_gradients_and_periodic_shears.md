# 第二章　被动标量的梯度与周期剪切

把一条正弦条纹画在流体上，再让流体沿剪切方向运动。每个质点携带的标量读数保持原值，但两个相邻位置的读数差会随条纹方向重新分配。要计算新的梯度，必须把流映射的作用倒过来，再转置到梯度的方向上。若轮流做两种剪切，这个变形会逐周期相乘。第二章用具体矩阵区分一次剪切的暂时伸长和多次循环后的指数伸长。

## 2.1 读数随质点走，梯度怎样改变

沿用[第一章](01_flow_variation_and_finite_time_stretching.md)的速度 $v$、流映射 $\Phi_{t,s}$ 与变形梯度 $F(t,s,a)$。给定初始标量 $f_0:\mathbb R^2\to\mathbb R$ 为 $C^1$ 函数，令

$$
f(t,x)=f_0(\Phi_{s,t}(x))\qquad(t\ge s).
$$

<a id="lagrangian-passive-gradient-transport"></a>

**定理 2.1（被动标量及梯度公式）。** 上式给出满足 $\partial_t f+v\cdot\nabla f=0$、$f(s,\cdot)=f_0$ 的唯一 $C^1$ 解，并且

$$
\nabla f(t,\Phi_{t,s}(a))=F(t,s,a)^{-\mathsf T}\nabla f_0(a).
\tag{2.1}
$$

若速度不可压，对每个 $1\le p\le\infty$ 且 $f_0\in L^p$，该解有 $\|f(t)\|_{L^p(\mathbb R^2)}=\|f_0\|_{L^p(\mathbb R^2)}$。

**证明。** 由逆流关系，$f(t,\Phi_{t,s}(a))=f_0(a)$。先对标签 $a$ 求导，得到 $F^{\mathsf T}\nabla f(t,\Phi_{t,s}(a))=\nabla f_0(a)$，即 (2.1)。为验证固定位置时的时间导数，写

$$
\Phi_{s,t+h}(x)=\Phi_{s,t}(\Phi_{t,t+h}(x)).
$$

由轨道方程与速度连续性，$\Phi_{t,t+h}(x)=x-hv(t,x)+o(|h|)$。对 $\Phi_{s,t}$ 作一阶空间展开，得 $\partial_t\Phi_{s,t}(x)=-D_x\Phi_{s,t}(x)v(t,x)$。这给出连续的时间导数，并由链式法则推出运输方程。若另一条 $C^1$ 解满足同一方程，沿每条轨道求导可知它在轨道上恒等于初值，所以它等于上述 $f$。

当速度不可压时，由 (1.2) 的面积保持，对 $p<\infty$ 在 $\int |f(t,x)|^p\,dx$ 中用 $x=\Phi_{t,s}(a)$ 换元即得等式。对 $p=\infty$，同一换元保持零测集和超水平集的测度，故保持本性上确界。$\square$

这里若 $F$ 的奇异值为 $\sigma_1\ge\sigma_2>0$，$F^{-\mathsf T}$ 的奇异值为 $\sigma_2^{-1}\ge\sigma_1^{-1}$。二维不可压时 $\sigma_1\sigma_2=1$，所以对初始梯度

$$
|\nabla f(t,\Phi_{t,s}(a))|
\le \sigma_1|\nabla f_0(a)|.
$$

是否达到上界取决于 $\nabla f_0(a)$ 的方向。例如对第一章的剪切 $v=(\gamma y,0)$，若 $f_0(x,y)=\sin x$，则 $f(t,x,y)=\sin(x-g y)$，$g=\gamma(t-s)$，梯度的最大长度为 $\sqrt{1+g^2}$。若改用 $f_0(x,y)=\sin y$，这个标量与梯度都保持原样。两种初值面对的是同一个流映射。

## 2.2 交替剪切怎样积累

取时间周期为 $2$ 的速度，规定每个周期的前半段用 $v(t,x,y)=(\alpha(t)y,0)$，后半段用 $v(t,x,y)=(0,\beta(t)x)$。在一周期内，连续函数 $\alpha,\beta$ 分别支撑在 $(0,1)$ 与 $(1,2)$ 内，从而周期拼接连续。令

$$
a=\int_0^1\alpha(t)\,dt,\qquad b=\int_1^2\beta(t)\,dt .
$$

两段的变形矩阵按先后为

$$
H(a)=\begin{pmatrix}1&a\\0&1\end{pmatrix},\qquad
V(b)=\begin{pmatrix}1&0\\b&1\end{pmatrix}.
$$

两种剪切的散度都为零。因后一段左乘，单周期从时刻零开始的矩阵为

$$
M=V(b)H(a)
=\begin{pmatrix}1&a\\ b&1+ab\end{pmatrix}.
\tag{2.2}
$$

<a id="lagrangian-periodic-shear-growth-rates"></a>

**命题 2.2（周期剪切的长期率）。** 对从时刻 $0$ 出发的上述周期流，$\Lambda(t,0,x)$ 与初始点 $x$ 无关。若 $ab>0$，令

$$
\lambda_+=\frac{2+ab+\sqrt{(2+ab)^2-4}}{2}>1.
$$

则 $\lim_{t\to\infty}\Lambda(t,0,x)=\tfrac12\log\lambda_+$。若 $-4<ab<0$，变形梯度随 $t\ge0$ 一致有界，且长期率为零。

**证明。** 各段流在空间中是线性的，所以梯度与标签无关。若 $t=2k+u$，$k$ 为非负整数，$0\le u<2$，则由周期性，$F(t,0,x)=R(u)M^k$，其中 $R(u)$ 是首个周期中从零到相位 $u$ 的矩阵。$R(u)$ 与 $R(u)^{-1}$ 在闭周期上连续，范数因而都存在与 $k$ 无关的上界 $C\ge1$。因此

$$
C^{-1}\|M^k\|\le\|F(t,0,x)\|\le C\|M^k\|.
$$

由 (2.2)，$M$ 的行列式为一、迹为 $2+ab$。若 $ab>0$，特征根是 $\lambda_+,\lambda_+^{-1}$，互异而为正。沿增长特征向量有 $\|M^k\|\ge\lambda_+^k$。用特征向量基把 $M$ 对角化，又有 $\|M^k\|\le C'\lambda_+^k$，其中 $C'$ 与 $k$ 无关。取对数、除以 $t=2k+u$ 并取极限，得到第一条长期率。若 $-4<ab<0$，迹在 $(-2,2)$ 中，特征根为互异的共轭单位复数。复对角化给出 $\|M^k\|$ 一致有界，并可将界限制到实向量。由 $F$ 的行列式恒为一，它的范数至少为一，所以 $t^{-1}\log\|F(t,0,x)\|$ 趋于零。$\square$

例如 $a=b=1$ 时，最大的实特征根为 $(3+\sqrt5)/2$，长期指数为正。若 $a=1,b=-1$，仍然每周期执行两次非零剪切，但单周期矩阵的迹变为一，长期指数降为零。这个比较使用从同一相位反复迭代的乘积，因此和第一章单段剪切的有限时间伸长是两种可分别核算的量。

## 习题

<div data-mb-exercise="lfd-02-passive-shear">

**2.1** 取 $v(t,x,y)=(\gamma y,0)$、初态 $f_0(x,y)=\sin(x+y)$。求 $f(t,x,y)$，计算梯度最大长度，并核对它在质点轨道上的读数。

</div>

<div data-mb-exercise="lfd-02-passive-singular-directions">

**2.2** 对二维不可压流，固定一个标签和一个时段。证明存在两个正交的初始单位梯度方向，在式 (2.1) 中分别达到最大梯度长度 $\sigma_1$ 与最小长度 $1/\sigma_1$。用线性初始标量实现这两个方向。

</div>

<div data-mb-exercise="lfd-02-two-positive-shears">

**2.3** 取 $a=b=1$。计算单周期矩阵、其两个特征值和对应的长期指数，并找出一个每周期恰按最大特征值伸长的初始方向。

</div>

<div data-mb-exercise="lfd-02-elliptic-shear-cycle">

**2.4** 取 $a=1,b=-1$。证明 $M^3=-I$ 和 $M^6=I$。说明六个周期的变形矩阵以及相应有限时间 Lyapunov 指数。

</div>

<div data-mb-exercise="lfd-02-gradient-norm-while-l2-fixed">

**2.5** 取 $v(t,x,y)=(\alpha x,-\alpha y)$，$\alpha>0$，从时刻零开始令 $f_0(x,y)=\psi(x)\psi(y)$，其中 $\psi\in C_c^1(\mathbb R)$ 非零。证明 $f$ 的 $L^2$ 范数恒定，但 $\|\partial_y f(t)\|_2=e^{\alpha t}\|\partial_y f_0\|_2$。

</div>
