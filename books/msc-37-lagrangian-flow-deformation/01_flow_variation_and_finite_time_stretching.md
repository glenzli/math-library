# 第一章　流映射的变分与有限时间伸长

在一张平面图上标出两个相邻的质点，让它们各自随速度场移动。两点距离的变化既依赖所在位置，也依赖初始间隔的方向。把间隔取得足够短，这种变化可以用一个矩阵来描述。矩阵作用到两个相互独立的方向上时，行列式记录面积的变化，最大奇异值则记录最容易拉长的方向。本章从轨道方程直接得到这个矩阵，再用单剪切手算它在不同时间长度上的表现。

## 1.1 从邻近轨道得到变分方程

固定 $L>0$，考察速度 $v:[0,L]\times\mathbb R^2\to\mathbb R^2$。假定 $v$ 连续，对空间变量可连续微分，且 $D_x v$ 联合连续并满足 $\|D_x v(t,x)\|\le K$ 对所有 $(t,x)$ 成立。向量范数取欧氏范数，矩阵范数取对应的算子范数。记 $\Phi_{t,s}(a)$ 为从时刻 $s$ 的位置 $a\in\mathbb R^2$ 出发，在时刻 $t$ 的位置。它解方程

$$
\frac{d}{dt}\Phi_{t,s}(a)=v(t,\Phi_{t,s}(a)),\qquad
\Phi_{s,s}(a)=a .
$$

由空间导数有界，$v(t,\cdot)$ 的 Lipschitz 常数不超过 $K$。在短时间区间的连续函数空间上，积分方程的迭代映射是压缩，范数缩小因子至多为区间长度乘 $K$。因此可逐段拼接得到整个有限区间上的唯一轨道，反向时间取负速度同样成立。所以 $\Phi_{s,t}$ 是 $\Phi_{t,s}$ 的逆，且 $\Phi_{t,r}\circ\Phi_{r,s}=\Phi_{t,s}$。

<a id="lagrangian-flow-variation-matrix"></a>

**定理 1.1（流映射的空间微分）。** 对上述速度，每个固定 $s,t$ 的 $\Phi_{t,s}$ 是 $C^1$ 微分同胚。对 $t\ge s$，令 $F(t,s,a)=D_a\Phi_{t,s}(a)$，则

$$
\partial_t F(t,s,a)=D_x v(t,\Phi_{t,s}(a))F(t,s,a),\qquad
F(s,s,a)=I.
\tag{1.1}
$$

**证明。** 两条相邻轨道的差 $d_h(t)=\Phi_{t,s}(a+h)-\Phi_{t,s}(a)$ 满足

$$
|d_h(t)|\le |h|+K\int_s^t |d_h(r)|\,dr
\le e^{K(t-s)}|h|.
$$

第二个不等式由对右端乘积分因子得到。先将式 (1.1) 当作有限维线性初值问题，得到唯一矩阵解 $F(t,s,a)$。当 $h\to0$ 时，各条相邻轨道留在原轨道附近一个固定紧集内。空间导数在这一紧集与时间区间的乘积上均匀连续，因此

$$
v(r,\Phi_{r,s}(a+h))-v(r,\Phi_{r,s}(a))
=D_xv(r,\Phi_{r,s}(a))\,d_h(r)+\rho_h(r),
\qquad
\sup_{r\in[s,L]}|\rho_h(r)|=o(|h|).
$$

这里用线段上的积分型 Taylor 公式，余项由空间导数的连续模量乘 $|d_h(r)|$ 控制。将两条轨道的差减去 $F(t,s,a)h$，由两者的积分式，得到一个初值为零、系数范数不超过 $K$ 的线性方程，其右端误差为 $\rho_h$。同一积分估计给出误差在 $[s,L]$ 上为 $o(|h|)$，故 $F=D_a\Phi_{t,s}(a)$。

对初值 $a$ 的小变化，轨道一致接近，$D_xv$ 沿轨道的值也一致接近。两条矩阵方程相减并用同一积分估计，就知 $F$ 连续依赖于初值，其中各矩阵解的范数有共同界 $e^{K(t-s)}$。对反向时间方程应用相同论证，得到逆流也是 $C^1$，故正向流为 $C^1$ 微分同胚。$\square$

## 1.2 面积保持时，方向仍可拉长

定义 $\operatorname{div}v=\partial_{x_1}v_1+\partial_{x_2}v_2$。若它处处为零，则称这个速度场不可压。在固定 $a,s,t$ 下，记右 Cauchy–Green 矩阵为 $C=F(t,s,a)^{\mathsf T}F(t,s,a)$。它是正定对称矩阵。

<a id="lagrangian-area-and-maximal-stretch"></a>

**命题 1.2（面积变化和最大伸长）。** 在定理 1.1 的假设下，

$$
\det F(t,s,a)=\exp\left(\int_s^t
               \operatorname{div}v(r,\Phi_{r,s}(a))\,dr\right).
\tag{1.2}
$$

当速度不可压时，$\Phi_{t,s}$ 保持平面面积。对任意单位向量 $e$，其线性化伸长率为 $|Fe|$，最大值为 $\sqrt{\lambda_{\max}(C)}$。此时最小伸长率是最大伸长率的倒数。

**证明。** 由定理 1.1，$F$ 可逆。对 $\det F$ 求导得到 $\partial_t\det F=(\det F)\operatorname{tr}(F^{-1}\partial_t F)$。将式 (1.1) 代入，由迹对相似变换不变，右端的迹恰是沿轨道计算的 $\operatorname{div}v$，初始行列式为一，遂得 (1.2)。当散度为零，由变量换元得面积保持。

对单位向量 $e$，$|Fe|^2=e^{\mathsf T}Ce$，沿 $C$ 的正交特征向量展开便得最大、最小值为相应特征值的平方根。不可压时 $\det C=(\det F)^2=1$，两个特征值之积为一，所以两种伸长率互为倒数。$\square$

**定义 1.3（最大有限时间 Lyapunov 指数）。** 对 $t>s$，记

$$
\Lambda(t,s,a)=\frac{\log\|F(t,s,a)\|}{t-s}
=\frac{\log\lambda_{\max}(C)}{2(t-s)}.
$$

这就是最大有限时间 Lyapunov 指数。其值对应指定的初始点和观测时段。[Haller 对有限时间 Lyapunov 指数的定义](https://georgehaller.com/reprints/variLCS.pdf#page=4)

## 1.3 一个简单剪切能拉长多少

令 $v(t,x,y)=(\gamma y,0)$，$\gamma\in\mathbb R$。它在每个有限区间都满足上述假设，因此可讨论任意长的演化。记 $\tau=t-s$、$g=\gamma\tau$，则

$$
\Phi_{t,s}(a_1,a_2)=(a_1+g a_2,a_2),\qquad
F=\begin{pmatrix}1&g\\0&1\end{pmatrix},\qquad
C=\begin{pmatrix}1&g\\g&1+g^2\end{pmatrix}.
$$

由迹 $2+g^2$ 与行列式 $1$，$C$ 的最大特征值为 $\tfrac12(2+g^2+|g|\sqrt{g^2+4})$，故

$$
\|F\|=\frac{|g|+\sqrt{g^2+4}}2.
$$

若 $g\ne0$，这个数大于一。另一方面，$\|F\|\le1+|g|$，所以固定 $\gamma$ 后，$\lim_{\tau\to\infty}\tau^{-1}\log\|F\|=0$。有限时间可观的伸长在这个例子中只累积为线性尺度。

## 习题

<div data-mb-exercise="lfd-01-diagonal-area">

**1.1** 取 $v(t,x,y)=(\alpha x,\beta y)$，其中 $\alpha,\beta\in\mathbb R$ 为常数。求 $F$、$\det F$ 和最大伸长率，验证面积何时保持。

</div>

<div data-mb-exercise="lfd-01-rigid-rotation">

**1.2** 令 $v(t,x,y)=b(t)(-y,x)$，其中 $b$ 连续。求流映射及 $C$，解释旋转角与有限时间伸长的关系。

</div>

<div data-mb-exercise="lfd-01-vertical-shear">

**1.3** 将正文剪切改成 $v(t,x,y)=(0,\gamma x)$。求 $F$ 和 $C$，检验其最大伸长率是否与正文相同，并分别计算水平、竖直单位向量的伸长率。

</div>

<div data-mb-exercise="lfd-01-signed-strain">

**1.4** 对 $v(t,x,y)=(b(t)x,-b(t)y)$，用 $I=\int_s^t b(r)\,dr$ 表示 $\Lambda(t,s,a)$。取 $b(t)=\cos(2\pi t)$，比较 $[0,1/4]$ 与 $[0,1]$ 两个时段的结果。

</div>

<div data-mb-exercise="lfd-01-material-segment">

**1.5** 对定理 1.1 的流，若初始曲线为 $C^1$ 参数化 $a:[0,1]\to\mathbb R^2$，写出它在时间 $t$ 的长度公式。用该式求正文水平剪切下线段 $a(\xi)=(0,\xi)$ 的长度。

</div>
