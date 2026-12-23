# 第二十二章　模长怎样看见扩散，却看不见绕行的相位

复值振型既有大小，也有角度。磁联络只在导数里加了一项与角度相关的速度；若抛掉相位只看模长，梯度反而不可能变大。这既能解释什么时候还保得住零能量基态，也能比较两种扩散：带联络的温度可以相互干涉，但任一时刻的模长不会超过把同一初始模长交给普通热方程后的值。证明用一条局部的微分恒等式，同时要小心模长在零点不一定光滑。

## 22.1　相位可以增加能量，但不能替代振幅梯度

设 $M$ 是紧连通无边界 Riemann 流形，$A$ 为全局光滑实一形式。本章只处理平凡复线丛上的联络 $\nabla^A=d-iA$；不假定 $A$ 闭。记非负普通 Laplace 算子为 $\Delta=d^*d$，磁算子为 $\Delta_A=(\nabla^A)^*\nabla^A$，二次型
$$
\mathcal Q_A(u)=\int_M|\nabla^A u|^2\,dV .
$$

**命题 22.1（模长能量界）。** 对 $u\in H^1(M;\mathbb C)$，有 $|u|\in H^1(M;\mathbb R)$ 且
$$
\int_M |d|u||^2\,dV\le \mathcal Q_A(u).
\tag{22.1}
$$

**证明。** 先取光滑 $u$，定义 $\rho_\epsilon=(|u|^2+\epsilon^2)^{1/2}$，其中 $\epsilon>0$。因为 $\operatorname{Re}(\overline u\, iAu)=0$，
$$
d\rho_\epsilon=\frac{\operatorname{Re}(\overline u\,\nabla^A u)}{\rho_\epsilon},
\qquad
|d\rho_\epsilon|\le|\nabla^A u|.
$$
让 $\epsilon\downarrow0$，$\rho_\epsilon$ 在 $L^2$ 趋于 $|u|$，且在 $H^1$ 有界。弱收敛子列的极限必为 $|u|$，梯度的弱下半连续性给（22.1）。对一般 $u$，在 $H^1$ 中取光滑逼近；$A$ 有界使联络导数一同在 $L^2$ 收敛，而绝对值不放大 $L^2$ 误差，再用同一弱极限论证。$\square$

在 $u$ 不为零处，还能逐点分开能量。写 $u=\rho g$，其中 $\rho=|u|>0$、$|g|=1$；令 $\eta_g=-i g^{-1}dg$ 为实一形式，则
$$
|\nabla^A u|^2=|d\rho|^2+\rho^2|\eta_g-A|^2 .
\tag{22.2}
$$
因为除掉模为一的 $g$ 后，$d\rho$ 是实项，$i\rho(\eta_g-A)$ 是纯虚项，二者的实内积为零。相位如果能抵消 $A$，这才回到纯振幅的能量。

## 22.2　零基态恰好需要全局平行相位

**定理 22.2（零本征值判据）。** $\Delta_A$ 的最低本征值 $\lambda_0(A)$ 存在且非负。以下条件等价：
1. $\lambda_0(A)=0$；
2. 存在全局光滑 $g:M\to S^1$ 满足 $A=-i g^{-1}dg$；
3. $dA=0$，且对每条分段光滑闭曲线 $c$，$\int_c A\in2\pi\mathbb Z$。

有零本征值时，其复重数为一。

**证明。** 因 $A$ 有界，$\|u\|_2^2+\mathcal Q_A(u)$ 与 $H^1$ 范数平方等价：用 $\|du\|_2\le\|\nabla^A u\|_2+\|A\|_\infty\|u\|_2$，反向同理。于 $\|u\|_2=1$ 上极小化二次型，极小列有 $H^1$ 弱收敛子列及 $L^2$ 强收敛子列（紧致用第十一章的 Rellich 论证），极限仍规范化，且弱下半连续性达到最小值。第一变分给弱本征方程，光滑系数的椭圆正则性使本征函数光滑。变分式表明本征值非负，且这个值是最低的。

若最低值为零，相应非零的光滑 $u$ 满足 $\nabla^A u=0$。于是 $d|u|^2=2\operatorname{Re}(\overline u\,\nabla^A u)=0$。由连通性 $|u|$ 是正的常数，标准化为 $g=u/|u|$ 即得第二项。反过来，第二项使 $\nabla^A g=0$，并给零值。若另有一个平行函数 $v$，$d(v/g)=0$，故它是 $g$ 的常数倍。

若 $A=-i g^{-1}dg$，局部写 $g=e^{i\phi}$ 即 $A=d\phi$，所以闭。沿闭路将相位提升到实轴，终点与起点相差 $2\pi$ 的整数倍，正是 $A$ 的周期。反向给定第三项，固定 $p_0$ 并定义 $g(p)=\exp(i\int_{p_0}^p A)$。换路得到闭路，周期假设使指数不变；闭性给局部原函数，使 $g$ 光滑并满足第二项。$\square$

这个判据只关心零能量是否出现，并不把所有正谱排成固定的逐项顺序。它的全局版本可与 [Shigekawa 的论文](https://doi.org/10.1016/0022-1236(87)90108-X) 对照。第 21 章的环面上，周期正是 $\langle\alpha,\ell\rangle$；在一般流形上，即使所有很小的闭路都看不出绕行相位，也仍需检查非可缩闭路。

## 22.3　让模长满足一个普通热不等式

**定理 22.3（抗磁热比较）。** 对光滑初值 $u_0$ 和 $t>0$，
$$
|e^{-t\Delta_A}u_0|(x)\le (e^{-t\Delta}|u_0|)(x)
\quad\text{对所有 }x\in M.
\tag{22.3}
$$
特别地，相应热核满足 $|K_A(t;x,y)|\le K_0(t;x,y)$，而磁热迹不超过普通热迹。

**证明。** 取 $u(t)=e^{-t\Delta_A}u_0$。光滑磁算子的主部与普通 Laplace 算子相同，只多光滑的低阶项；紧流形上的自伴型谱构造和椭圆正则性给光滑的正时热核与热解，使用第十一至十三章的同一论证。具体说，型范数等价保证紧预解，最小最大原理使 $\lambda_j(A)+1$ 与 $\lambda_j(0)+1$ 双边可比；椭圆估计对本征函数仍给关于 $\lambda_j(A)+1$ 的多项式导数控制。因此第十三章的热谱系数求和同样适用；光滑初值可反复作用算子，系数衰减足以在初时刻延拓到所需的微分恒等式。

在一点选正交测地标架，并用联络保持 Hermitian 内积来求导，得
$$
(\partial_t+\Delta)|u|^2=-2|\nabla^A u|^2.
\tag{22.4}
$$
其中一阶导数 $d|u|^2=2\operatorname{Re}(\overline u\,\nabla^A u)$；再求散度会有二阶联络项和正的平方项，二阶项由 $\partial_t u=-\Delta_A u$ 抵消，余项因 $\Delta$ 的非负号约定而带负号。令 $\rho_\epsilon=(|u|^2+\epsilon^2)^{1/2}$，由 $\Delta=-\operatorname{div}\nabla$ 的链式法则，
$$
(\partial_t+\Delta)\rho_\epsilon
=-\frac{|\nabla^A u|^2}{\rho_\epsilon}
+\frac{|d(|u|^2)|^2}{4\rho_\epsilon^3}
\le -\frac{\epsilon^2|\nabla^A u|^2}{\rho_\epsilon^3}\le0 .
$$
对光滑函数 $\rho_\epsilon$ 用抛物最大值原理，与初值相同的普通热解比较；再令 $\epsilon\downarrow0$。初值的误差一致不超过 $\epsilon$，普通热半群保持常数且不放大最大值范数，所以极限给（22.3）。

固定 $y$，用质量为一的非负光滑函数逼近 $\delta_y$，在（22.3）两端经光滑核取极限，得核的模长比较。磁核的对角值为 $\sum_j e^{-t\lambda_j(A)}|\varphi_j(x)|^2\ge0$，故对角比较可积分成热迹比较。$\square$

这个证明不要求先定义随机路径的相位；它直接比较模长的上解。更一般的生成元与半群比较可参阅 [Hess、Schrader 与 Uhlenbrock](https://www.sciencedirect.com/science/article/pii/002212367990079X)。

## 22.4　习题

<div data-mb-exercise="ch22-ex01">

**1.** 在单位圆令 $A=2\pi\,dx$。证明它不是实恰当形式，却与零联络等价；写出零基态和磁热核同普通热核的关系。为什么两热迹完全相同？

</div>

<div data-mb-exercise="ch22-ex02">

**2.** 在单位球面上取由 $\mathbb R^3$ 中 $x\,dy-y\,dx$ 拉回的一形式 $A$。验证它在一处有非零曲率，判断 $\lambda_0(A)$ 是否为零，并说明为何单连通性不能独自给零基态。

</div>

<div data-mb-exercise="ch22-ex03">

**3.** 用常数作试验函数给 $\lambda_0(A)$ 一个上界。若 $d^*A=0$，证明加上任意实函数的微分不会改善这个上界；为何这不排除用圆值相位来改善它？

</div>

<div data-mb-exercise="ch22-ex04">

**4.** 设 $u$ 光滑且处处非零。证明（22.1）取等当且仅当 $A=-ig^{-1}dg$，其中 $g=u/|u|$。若 $u$ 是一个非常数的正实函数并且 $A=0$，它是否取等，是否是零基态？

</div>

<div data-mb-exercise="ch22-ex05">

**5.** 由（22.3）证明对 $1\le p\le\infty$ 有 $\|e^{-t\Delta_A}u_0\|_p\le\|u_0\|_p$。若 $\lambda_0(A)>0$，再证明对充分大的 $t$，磁热迹严格小于普通热迹。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
