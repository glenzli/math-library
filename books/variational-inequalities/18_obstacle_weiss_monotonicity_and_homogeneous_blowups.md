# 第十八章　放大障碍边界时，怎样知道极限真的只剩二次形状

第九章已经解释了为什么要按半径的平方放大间隙：只除以半径，形状会被压成零；若在正确尺度看，接触处会留下非平凡的轮廓。但有了合适的尺度，并不表示不同的观察距离会给出同一种形状。本章量一份经过边界校正的能量。它随半径的变化，恰好量出当前轮廓偏离二次齐次的程度；因此在足够小的半径抽取到的极限，必须把这个偏差全部丢掉。

## 18.1 一份对二次缩放合适的能量

沿用[第八章](08_contact_density_and_pointwise_reaction.md)的间隙方程。在本章中，将自由边界点移到原点，只讨论常数右端已经归一化的模型：
$$
 u\ge0,\qquad \Delta u=\mathbf1_{\{u>0\}}
 \quad\text{在 } B_R \text{ 内几乎处处},\qquad
 0\in\partial\{u>0\}.
 \tag{18.1}
$$
假设 $u\in C^{1,1}_{\mathrm{loc}}(B_R)$，即一阶导数局部 Lipschitz。本章把这项正则性作为前提，不把仅有有界载荷的连续性估计当作其证明。若右端是一个正常数，可先将间隙除以该常数；若右端在空间中变化，下面的精确单调恒等式一般要添误差项。

定义二次缩放 $u_r(y)=u(ry)/r^2$，定义域为 $B_{R/r}$。令 $S=\partial B_1$，并定义
$$
 \begin{aligned}
 W(r,u)&=\int_{B_1}(|\nabla u_r|^2+2u_r)\,dy-2\int_S u_r^2\,dS\\
 &=r^{-d-2}\int_{B_r}(|\nabla u|^2+2u)\,dx
        -2r^{-d-3}\int_{\partial B_r}u^2\,dS .
 \end{aligned}
 \tag{18.2}
$$
三项在二次缩放下都没有剩余长度因子。边界项不只是为了能写成无量纲：它会在求导时把法向导数校正为 $\partial_\nu u_r-2u_r$。

## 18.2 半径的导数测的是什么

**定理 18.1（Weiss 单调公式）。** 在 (18.1) 的条件下，函数 $r\mapsto W(r,u)$ 在 $(0,R)$ 局部绝对连续，且对几乎处处的 $r$，
$$
 \frac{d}{dr}W(r,u)
 =\frac{2}{r}\int_S(\partial_\nu u_r-2u_r)^2\,dS
 =2r^{-d-2}\int_{\partial B_r}
                     \left(\partial_\nu u-\frac{2u}{r}\right)^2\,dS .
 \tag{18.3}
$$
因而 $W$ 沿半径增大不减。若 $W$ 在一段半径区间上恒定，则 $u(\rho\theta)/\rho^2$ 在那段区间不依赖于 $\rho$，对每个单位方向 $\theta$ 都成立。

**证明。** 在任一紧半径区间内，$u_r$ 与 $\nabla u_r$ 对 $r$ 局部一致 Lipschitz。设
$$
 v_r(y)=\frac{d}{dr}u_r(y)=\frac{y\cdot\nabla u_r(y)-2u_r(y)}{r}.
$$
可以对固定球上的积分作几乎处处的求导：对梯度项，沿 $r$ 的差商在该区间一致有界；$u$ 的二阶弱导数局部有界，链式法则与 Fubini 给 $\partial_r\nabla u_r=\nabla v_r$ 几乎处处。于是
$$
 W'(r,u)=
 2\int_{B_1}(\nabla u_r\cdot\nabla v_r+v_r)\,dy
        -4\int_Su_rv_r\,dS .
$$
分部积分后，球内只剩 $2\int_{B_1}(1-\Delta u_r)v_r$。在正集内，第一因子为零；在零集上，非负的可微函数 $u_r$ 取最小值，有 $u_r=\nabla u_r=0$，所以 $v_r=0$。球面上 $y=\nu$，剩下的边界项为
$$
 2\int_S(\partial_\nu u_r-2u_r)v_r\,dS
       =\frac{2}{r}\int_S(\partial_\nu u_r-2u_r)^2\,dS.
$$
用 $\nabla u_r(y)=r^{-1}\nabla u(ry)$ 和球面换元得到第二式。若 $W$ 恒定，平方积分几乎处处为零。它对 $r$ 连续，所以处处为零；再利用被积函数在球面连续，逐点得到径向方程 $\partial_\rho u=2u/\rho$。除以 $\rho^2$ 就得到所需结论。$\square$

## 18.3 放大极限为何不再依赖观察半径

**定理 18.2（二次齐次的放大极限）。** 对任何 $r_j\downarrow0$，都能取子列，使 $u_{r_j}$ 在每个固定紧集上以 $C^1$ 范数收敛到 $U$。任一这样的极限在全空间满足 (18.1) 的方程，非零，并满足
$$
 U(t y)=t^2 U(y)\quad (t>0).
 \tag{18.4}
$$
所有放大极限的 $W(1,U)$ 都等于同一个数 $W_0=\lim_{r\downarrow0}W(r,u)$。

**证明。** $u(0)=0$ 且 $\nabla u(0)=0$。从一个固定小球内 $\nabla u$ 的 Lipschitz 常数 $K$，得到每个有界 $y$ 窗口上最终有 $|u_r(y)|\le K|y|^2/2$、$|\nabla u_r(y)|\le K|y|$，且 $\nabla u_r$ 仍有同一个 Lipschitz 常数。由 Arzelà–Ascoli 和递增球上的对角取子列得到局部 $C^1$ 极限，$U$ 的梯度仍局部 Lipschitz。任何紧支撑在 $\{U>0\}$ 内的测试函数，其支撑最终都在 $\{u_{r_j}>0\}$ 内，因此传递分布方程得该区 $\Delta U=1$。另一方面，[第八章的零集引理](08_contact_density_and_pointwise_reaction.md)适用于局部二阶弱可微的 $U$，在 $\{U=0\}$ 上有 $\Delta U=0$ 几乎处处。这样不必先假定正集的指示函数逐点收敛。由[第九章的二次非退化](09_quadratic_growth_and_nondegeneracy.md)，$\sup_{B_1}u_{r_j}\ge1/(2d)$，故 $U$ 非零。

刚才的上下界还保证 $W(r,u)$ 在 $r\downarrow0$ 时有界。由单调性有有限极限 $W_0$。对任意固定 $\rho>0$，在 $B_\rho$ 上的 $C^1$ 收敛可传递 (18.2)，且换尺度有
$$
 W(\rho,U)=\lim_j W(\rho,u_{r_j})
          =\lim_j W(\rho r_j,u)=W_0 .
$$
公式 (18.3) 应用于 $U$，表明所有正半径的能量都恒定，所以得到 (18.4)。结合 $U(0)=0$ 与 $U$ 非零，齐次性也保证原点是 $U$ 的自由边界点。注意这里没有证明不同子列的形状一定相同，证明的是它们的齐次阶数和能量刻度相同。$\square$

## 18.4 两种同为二次的轮廓，能量相差一倍

设 $U$ 非负、二次齐次并满足方程。由于 $\partial_\nu U=2U$ 在 $S$ 上成立，分部积分给
$$
 \int_{B_1}|\nabla U|^2=2\int_S U^2-\int_{B_1}U,\qquad
 W(1,U)=\int_{B_1}U .
 \tag{18.5}
$$
对半空间模型 $Q_\nu(y)=\tfrac12(y\cdot\nu)_+^2$（$\nu$ 是单位向量），积分是相应二次函数在一个半球里的积分。对任一多项式模型 $P_A(y)=\tfrac12 y^{\mathsf T}Ay$，其中 $A$ 对称半正定且 $\operatorname{tr}A=1$，正集之外只少了一个零测度的线性子空间，故也满足方程。利用旋转对称性，得到
$$
 W(1,Q_\nu)=\frac{|B_1|}{4(d+2)},\qquad
 W(1,P_A)=\frac{|B_1|}{2(d+2)} .
 \tag{18.6}
$$
这能排除两种模型同时出现在同一个点的不同放大子列里；并不自动说明所有二次轮廓都属于这两类，或能从同一种能量读出方向。下一章在二维用角方程做分类，再讨论已出现一个多项式模型时的唯一性。式 (18.2) 的能量是 [Fernández-Real 与 Ros-Oton 障碍问题一章](https://sma.epfl.ch/~xafernan/Documents/Fernandez-Real_Ros-Oton_Book.pdf#page=158)所用归一化的两倍。

## 习题

<div data-mb-exercise="ch18-ex01">

**18.1　把球内与球面分开换元。** 由 $u_r(y)=u(ry)/r^2$ 分别推导三项在 (18.2) 中的 $r$ 因子。若再以 $\rho$ 缩放 $u_r$，证明得到的函数等于 $u_{\rho r}$。

</div>

<div data-mb-exercise="ch18-ex02">

**18.2　为什么一次缩放太小。** 用 $u(0)=\nabla u(0)=0$ 和 $\nabla u$ 的局部 Lipschitz 性，证明 $r^{-1}u(ry)$ 在每个固定紧集上趋于零于 $C^1$。解释为何换成二次尺度后不能有零放大极限。

</div>

<div data-mb-exercise="ch18-ex03">

**18.3　体积矩与两份能量。** 从极坐标和坐标对称性推导 $\int_{B_1}y_i^2\,dy=|B_1|/(d+2)$，并用 (18.5) 计算 (18.6)。为什么 $P_A$ 的矩阵秩不会改变能量数值？

</div>

<div data-mb-exercise="ch18-ex04">

**18.4　一个真的随半径变化的例子。** 在二维取 $P(y)=|y|^2/4$、$H(y)=y_1^3-3y_1y_2^2$，令 $u=P+\epsilon H$，其中 $\epsilon\ne0$。证明在足够小的球内 $u$ 满足 (18.1)，并求 $W(r,u)-W(1,P)$ 的精确表达式。

</div>

<div data-mb-exercise="ch18-ex05">

**18.5　对数尺度上的平均形变。** 用 (18.3) 证明
$$
 \int_r^{2r}\int_S(\partial_\nu u_t-2u_t)^2\,dS\,\frac{dt}{t}\longrightarrow0 .
$$
再给出一个不收敛的光滑标量函数 $b(t)$，$t\downarrow0$，但 $\int_r^{2r}|t b'(t)|^2\,dt/t\to0$。后者不要求来自障碍问题，只用来说明平均变化小本身不是唯一极限的证明。

</div>
