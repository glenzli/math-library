# 第三章　裂纹向前移一点，重新平衡后少了多少能量

沿一条弧测得的 $J$ 看起来只由原来的位移决定。裂纹一旦延长，整个试样的位移都要重新平衡。先把两个裂纹构形拉回同一平面区域，再比较两个最小化问题，可以看清原位移为何已足以计算能量的一阶变化。我们只移动裂尖附近的一小块材料坐标，外边界的位置和位移都固定。这样，移动带来的几何变化和重新求平衡带来的位移变化可以各自估计。

## 3.1 用坐标变换延长直缝

设 $D\subset\mathbb R^2$ 是有界试样截面，原缝为 $[\ell,0]\times\{0\}$，$\ell<0$。允许左端在外边界上，右端原点在内部。记 $\Omega=D\setminus([\ell,0]\times\{0\})$。在围绕原点的小盘内选光滑径向函数 $\eta$。它在半径 $r_0$ 内为 $1$，在半径 $r_1$ 外为 $0$，其中 $0<r_0<r_1<-\ell$，且 $\overline B_{r_1}(0)\subset D$。把它延拓为整个平面上的光滑函数。令
$$
V(x,y)=\eta(x,y)e_x,\qquad
F_\epsilon(x,y)=(x+\epsilon\eta(x,y),y).
$$
对足够小的实数 $\epsilon$，要求 $|\epsilon|\|\partial_x\eta\|_\infty<1$ 且 $\ell<\epsilon$。在每一条水平线上，$x\mapsto x+\epsilon\eta(x,y)$ 的导数为正，且在两个远端等于恒等映射，所以是实线到自身的双射。其 Jacobian 行列式为 $1+\epsilon\partial_x\eta>0$，逆函数定理给出光滑逆。因为 $F_\epsilon$ 固定 $D$ 外的点并且为双射，它把 $D$ 映到自身。在 $y=0$ 上，两裂纹端点从 $\ell,0$ 映到 $\ell,\epsilon$，中间的整段因严格单调性而恰好相应。故 $F_\epsilon(\Omega)=D\setminus([\ell,\epsilon]\times\{0\})$。

原位移 $w$ 被搬运成 $w\circ F_\epsilon^{-1}$，外边界数据保持固定。若 $p$ 是原坐标中的列梯度，则新梯度在 $F_\epsilon(x,y)$ 处为 $DF_\epsilon^{-T}p$。代入能量并换回原坐标，得到对搬运后场的精确表达
$$
E_\epsilon(p)=\frac{\mu}{2}\int_{\Omega}p^TB_\epsilon p\,\mathrm dA,\qquad
B_\epsilon=\det(DF_\epsilon)\,DF_\epsilon^{-1}DF_\epsilon^{-T}.
$$
在 $|\epsilon|$ 足够小时，$B_\epsilon$ 对称且一致正定。由 $DF_\epsilon=I+\epsilon DV$ 得
$$
B_\epsilon=I+\epsilon B'_0+O(\epsilon^2),\qquad
B'_0=(\operatorname{div}V)I-DV-DV^T.
$$
这里的余项指矩阵算子范数在 $\Omega$ 上的一致上界。确实，若 $|\epsilon|\|DV\|_\infty\le1/2$，逆矩阵展开至一阶的尾项模至多 $2\epsilon^2\|DV\|_\infty^2$。二维行列式为 $1+\epsilon\operatorname{tr}DV+\epsilon^2\det DV$。相乘给出所写的统一展开。

## 3.2 把再平衡的代价控制到二阶

使用梯度能量模型。令 $\mathcal H$ 是 $L^2(\Omega;\mathbb R^2)$ 中允许位移增量的梯度闭包。这些增量在外边界附近为零，可以在裂缝两面分别取迹。固定边界数据由一个梯度 $p_b\in L^2$ 给定，容许类为闭仿射集 $\mathcal A=p_b+\mathcal H$。在搬运后的截面上取对应的增量类，也就是先搬运光滑位移增量，再用梯度范数取闭包。搬运的梯度变换有有界逆，故该闭包拉回原坐标后仍给出同一个 $\mathcal A$。本章的最小值在这个梯度能量空间中取。

**定理 3.1（再平衡与一阶能量）。** 对上面的闭仿射集，令 $m(\epsilon)=\min_{p\in\mathcal A}E_\epsilon(p)$。足够小的 $|\epsilon|$ 下最小梯度 $p_\epsilon$ 唯一，并且
$$
m'(0)=\frac{\mu}{2}\int_{\Omega}p_0^TB'_0p_0\,\mathrm dA .
$$

**证明。** 令 $a_\epsilon(p,q)=\mu\int_\Omega p^TB_\epsilon q\,\mathrm dA$。存在与小 $\epsilon$ 无关的 $c>0$ 与 $C$，使
$$
a_\epsilon(h,h)\ge c\|h\|_2^2,\qquad
|(a_\epsilon-a_0)(h,k)|\le C|\epsilon|\|h\|_2\|k\|_2.
$$
它们分别来自 $B_\epsilon$ 的一致正定性与一致矩阵展开。由于 $E_\epsilon\ge0$ 且 $\mathcal A$ 非空，$m(\epsilon)$ 的下确界有限。令 $(p_n)$ 是取该下确界的极小序列。恒等式
$$
E_\epsilon(p_n)+E_\epsilon(p_m)-2E_\epsilon\bigl((p_n+p_m)/2\bigr)
=\tfrac14a_\epsilon(p_n-p_m,p_n-p_m)
$$
利用了 $\mathcal A$ 对中点封闭。左边非负且至多 $E_\epsilon(p_n)+E_\epsilon(p_m)-2\inf_{\mathcal A}E_\epsilon$，趋于零。因此序列在 $L^2$ 中 Cauchy。由闭性，极限在 $\mathcal A$ 中，并由 $E_\epsilon$ 的连续性达到下确界。同一中点恒等式排除两个不同的极小梯度。

在 $p_\epsilon$ 处沿任意 $h\in\mathcal H$ 做标量变分，得到 $a_\epsilon(p_\epsilon,h)=0$。令 $d=p_\epsilon-p_0\in\mathcal H$，用两次驻定条件可写为
$$
a_\epsilon(d,d)=-(a_\epsilon-a_0)(p_0,d).
$$
若 $d=0$，修正为零。否则由上下界相除得到 $\|d\|_2\le (C/c)|\epsilon|\|p_0\|_2$。再用 $p_0=p_\epsilon-d$ 与驻定条件简化，
$$
E_\epsilon(p_0)-m(\epsilon)=\tfrac12 a_\epsilon(d,d)=O(\epsilon^2)\|p_0\|_2^2 .
$$
因此求 $m'(0)$ 时可以在 $E_\epsilon$ 里代入原极小梯度 $p_0$。将 $B_\epsilon$ 展开并积分，剩余项由其一致界和 $p_0\in L^2$ 控制，给出所求导数。$\square$

在一个两自由度算例中，令容许向量为 $(1,t)$，能量矩阵为 $\begin{pmatrix}1&\epsilon\\\epsilon&1\end{pmatrix}$，其中 $|\epsilon|<1$。极小点是 $(1,-\epsilon)$，能量为 $(1-\epsilon^2)/2$；原向量 $(1,0)$ 给出的搬运能量是 $1/2$。两者的一阶导数相同，实际极小值的二阶项来自重新平衡。

## 3.3 能量释放率等于路径积分

**推论 3.2（直缝延长的释放率）。** 假设原极小梯度 $p_0$ 在尖端的去尖小盘内等于一个场 $w$ 的梯度，其中 $w$ 满足[第二章](02_path_independent_crack_integral.md)的调和、单侧正则与自由面条件。对固定外边界位移的直缝变换，令 $G=-m'(0)$。则 $G=J_{\Gamma_{r_0}}(w)$。

**证明。** 将 $DV$ 的唯一非零行 $\nabla\eta$ 代入定理 3.1 的积分，得到
$$
m'(0)=\int_{\Omega}\left(W(w)\partial_x\eta-\mu w_x\,\nabla w\cdot\nabla\eta\right)\,\mathrm dA
=\int_{\Omega}\mathcal P(w)\cdot\nabla\eta\,\mathrm dA.
$$
积分只涉及 $r_0<r<r_1$。该处 $\operatorname{div}\mathcal P=0$，所以最后一项等于 $\operatorname{div}(\eta\mathcal P)$ 的积分。外圆上 $\eta=0$，两缝面上 $\mathcal P\cdot n=0$，内圆上 $\eta=1$ 且环带的法向为 $-e_r$。边界总量是 $-J_{\Gamma_{r_0}}(w)$，这给出等式。$\square$

例如取圆盘 $D=B_R(0)$，裂缝从左边界走到原点，外圆位移取第一章半幂场的迹。以该场为 $p_b$ 的位移，允许的光滑增量有界，在外圆附近为零。将增量的梯度与半幂梯度内积，分部积分后缝面无项；半径 $\delta$ 内圈上的剩余项至多是常数乘 $\delta^{1/2}$，因为法向导数模至多 $|A|/(2\sqrt\delta)$、增量有界而圈长是 $2\pi\delta$。令 $\delta$ 趋零并按 $L^2$ 连续性传到闭包，得到半幂梯度对所有 $\mathcal H$ 增量驻定。二次能量故在它处取得最小值，释放率为 $\pi\mu A^2/4$。这里的环带定义了实际移动的直缝，符号也由环带的内圈法向固定。

若允许类另随参数改变，定理 3.1 里的共同仿射集必须重新核对。比如一维能量 $E(p)=p^2/2$ 在只能取 $p=1+\epsilon$ 的容许集上，极小值在零处的导数为 $1$。在原值 $p=1$ 处冻结能量只能得到导数零。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 对 $F_\epsilon(x,y)=(x+\epsilon\eta(x,y),y)$ 写出 $DF_\epsilon$。用严格单调性验证直缝区间 $[\ell,0]$ 的像恰是 $[\ell,\epsilon]$，并核对 $\epsilon<0$ 时的方向。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 某个区域内 $V(x,y)=(0,kx)$，其中 $k$ 是常数。写出该区域中 $B'_0$ 以及对给定列梯度 $p$ 的一阶能量密度。说明哪个分量乘积控制它的符号。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 在二维能量例的矩阵中把两个非对角项改成 $\epsilon k$，且 $|\epsilon k|<1$。求极小向量、极小值、与搬运旧场的能量差及该差关于 $\epsilon$ 的阶。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 设 $\eta_1,\eta_2$ 是两个截断函数，都在同一个内圆内为 $1$，在同一个外圆外为 $0$，在环带内可以依赖角度。直接证明 $\int\mathcal P\cdot\nabla\eta_1\,\mathrm dA=\int\mathcal P\cdot\nabla\eta_2\,\mathrm dA$，且不要求二者在缝面上的中间值相同。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 用圆盘例的半幂场取 $A=2/\sqrt\pi$、$\mu=3$，在同一单位制的数值记法下求 $m'(0)$ 与 $G$。写出 $m(\epsilon)$ 的一阶展开。

</div>

[本章习题解答](SOLUTIONS.md#第三章)
