# 第五十六章　正热方程解的对数梯度，怎样记录初始质量的条件方差

前面从能量和局部迭代建立了椭圆与抛物方程的局部估计，也由显式的基本解理解了热流的扩散机制。在整个欧氏空间里，如果初始数据是非负质量，热核的积分表示还隐藏着更精确的微分不等式。将每一个观测点的热核权重重新归一化，初始质量就成为一个随时空点变化的概率测度；正是这个测度的均值和方差控制了解的对数梯度及 Hessian。本章以此直接证明欧氏热流的矩阵下界、Li–Yau 微分 Harnack 不等式和两时空点比较，并说明哪些输入能够真正达到等号。

## 56.1 从非负测度构造正热流

令 $\mu$ 为 $\mathbb R^d$ 上非零有限非负 Borel 测度，不要求它存在密度。定义
$$
 G_t(z)=(4\pi t)^{-d/2}\exp(-|z|^2/(4t)),\qquad
 u(t,x)=\int_{\mathbb R^d}G_t(x-y)\,d\mu(y).
$$
对任意 $t>0$，严格正的核和非零质量保证 $u(t,x)>0$。在 $t$ 的紧正区间、$x$ 的紧集中，热核各有限阶导数被多项式乘高斯函数控制，关于 $y$ 一致有界；由于 $\mu$ 有限，可逐次在积分下求导。因此 $u$ 光滑且 $\partial_tu=\Delta u$。

在给定 $(t,x)$ 时，引入归一化的概率测度
$$
 d\nu_{t,x}(y)=\frac{G_t(x-y)}{u(t,x)}\,d\mu(y).
$$
定义其均值 $m=\int y\,d\nu_{t,x}$ 及协方差矩阵
$$
 \Sigma=\int(y-m)(y-m)^\top\,d\nu_{t,x}(y).
$$
尽管初始测度可能没有有限的一阶或二阶矩，高斯权重仍保证上述矩在任意正时间及固定观测点有限。协方差是实对称半正定矩阵，因为对于任意 $v\in\mathbb R^d$，
$$
 v^\top\Sigma v=\int |v^\top(y-m)|^2\,d\nu_{t,x}(y)\ge0.
$$

## 56.2 均值和协方差的精确微分恒等式

**定理 56.1（对数热核混合恒等式）。** 在上述条件下，
$$
 \nabla_x\log u=\frac{m-x}{2t},\qquad
 D_x^2\log u=-\frac{I_d}{2t}+\frac{\Sigma}{4t^2}. \tag{56.1}
$$
时间导数为
$$
 \partial_t\log u=-\frac d{2t}+
 \frac{|x-m|^2+\operatorname{tr}\Sigma}{4t^2}. \tag{56.2}
$$

**证明。** 对空间坐标求导，利用 $\partial_{x_i}G_t(x-y)=-(x_i-y_i)G_t(x-y)/(2t)$，得到
$$
 \partial_{x_i}\log u=\frac1u\int\partial_{x_i}G_t(x-y)\,d\mu(y)
 =\frac{m_i-x_i}{2t}.
$$
为求其导数，直接对归一化均值的分子与分母求导：
$$
 \begin{aligned}
 \partial_{x_j}m_i
 &=\frac1{2t}\left(\int y_i(y_j-x_j)\,d\nu_{t,x}
 -m_i(m_j-x_j)\right)\\
 &=\frac{\Sigma_{ij}}{2t}.
 \end{aligned}
$$
把它代回梯度的导数即得 Hessian 公式。时间方向上，$\partial_tG_t(z)=G_t(z)(-d/(2t)+|z|^2/(4t^2))$，所以 $\partial_t\log u$ 等于该括号的归一化平均。利用
$$
 \int|x-y|^2\,d\nu_{t,x}=|x-m|^2+\int|y-m|^2\,d\nu_{t,x},
$$
第二式即为 (56.2)。全部求导已由 56.1 节的高斯可微性控制。证毕。

例如初始质量是单点 $\mu=c\delta_a$，则 $\nu_{t,x}=\delta_a$，因而 $m=a,\Sigma=0$。若初始质量分布在两个不同点，归一概率权由各点到观测点的高斯因子决定；当观测位置改变时，权重相应改变，Hessian 不再是处处纯粹的负标量矩阵。

## 56.3 矩阵与标量 Li–Yau 下界

**定理 56.2（欧氏热流的矩阵和标量微分 Harnack）。** 对任意上述非负热核混合，
$$
 D_x^2\log u+\frac{I_d}{2t}\succeq0,
 \qquad |\nabla\log u|^2-\partial_t\log u\le\frac d{2t}. \tag{56.3}
$$
标量等号在某个正时间、某个点成立，当且仅当初始测度是单点正质量；此时标量与矩阵的全部等式处处成立。

**证明。** 矩阵不等式由 (56.1) 和协方差半正定直接得到。由 (56.1) 的梯度与 (56.2)，
$$
 |\nabla\log u|^2-\partial_t\log u=\frac d{2t}-\frac{\operatorname{tr}\Sigma}{4t^2}.
$$
即得标量界。当等号成立时 $\operatorname{tr}\Sigma=0$，即 $\int|y-m|^2\,d\nu_{t,x}=0$，故归一测度集中在单点 $m$。热核权重对所有 $y$ 严格为正，所以 $\nu_{t,x}$ 与 $\mu$ 具有完全相同的零测集；由此 $\mu$ 也集中在该单点。反向已在上节例子计算。证毕。

同一结果可写成 $\Delta\log u\ge-d/(2t)$，因为对正热方程解有 $\partial_t\log u=\Delta\log u+|\nabla\log u|^2$。矩阵下界则更强：函数 $x\mapsto\log u(t,x)+|x|^2/(4t)$ 是凸函数，而不仅仅是次调和函数。“凸”控制每一个方向的二次型，“次调和”只控制 Hessian 的迹。

## 56.4 比较两时空点的值

**推论 56.3（积分 Harnack 不等式）。** 若 $0<s<t$，$x,y\in\mathbb R^d$，则
$$
 u(s,x)\le u(t,y)\left(\frac ts\right)^{d/2}
 \exp\left(\frac{|x-y|^2}{4(t-s)}\right). \tag{56.4}
$$
常数在上述热核混合类中是锐的。

**证明。** 令 $\gamma(r)=x+(r-s)(y-x)/(t-s)$ 为直线，从 $s$ 时刻的 $x$ 到 $t$ 时刻的 $y$。由标量微分不等式及配方，
$$
 \begin{aligned}
 \frac d{dr}\log u(r,\gamma(r))
 &=\partial_r\log u+\nabla\log u\cdot\gamma'\\
 &\ge|\nabla\log u|^2+\nabla\log u\cdot\gamma'-\frac d{2r}\\
 &\ge-\frac{|\gamma'|^2}{4}-\frac d{2r}.
 \end{aligned}
$$
在 $r\in[s,t]$ 积分，即得
$$
 \log u(t,y)-\log u(s,x)
 \ge-\frac{|x-y|^2}{4(t-s)}-\frac d2\log(t/s).
$$
指数化得到 (56.4)。为核对锐性，选初始单点质量位于 $a=(tx-sy)/(t-s)$。对核 $G_r(\gamma(r)-a)$，梯度满足 $\nabla\log G_r(\gamma(r)-a)=-\gamma'/2$，且标量微分不等式为等号。因此沿路两个估计都恰达到等号。证毕。

选择直线并非任意：若使用任意绝对连续有限能量路径，其代价是 $\frac14\int_s^t|\gamma'|^2\,dr$，由 Cauchy–Schwarz 不小于 $|x-y|^2/(4(t-s))$，直线恰最小。所以时间衰减因子和空间移动代价都直接在这个推导中出现。

## 习题

<div data-mb-exercise="ch56-ex01">

**56.1** 对 $\mu=c\delta_a$，直接求 $\nabla\log u,D^2\log u,\partial_t\log u$，并核对标量 Li–Yau 界等号。

</div>

<div data-mb-exercise="ch56-ex02">

**56.2** 在一维，取 $\mu=\tfrac12(\delta_{-a}+\delta_a)$，其中 $a>0$。计算 $x=0$ 时的均值、方差和 $(\log u)_{xx}$。在何时 $(\log u)_{xx}$ 为正？

</div>

<div data-mb-exercise="ch56-ex03">

**56.3** 在任意维数，若初始测度全部位于某个仿射超平面，单位法向为 $v$，证明 $v^\top D^2\log u\,v=-1/(2t)$。标量 Li–Yau 界是否也必然达到等号？

</div>

<div data-mb-exercise="ch56-ex04">

**56.4** 在二维取 $s=1,t=3$、$|x-y|=2$，写出 (56.4) 的常数。给定两个具体点 $x=(0,0),y=(2,0)$，求使比较恰为等号的初始单点位置。

</div>

<div data-mb-exercise="ch56-ex05">

**56.5** 若初始测度支撑于半径 $R$ 的原点闭球，证明 $\|D^2\log u+I_d/(2t)\|\le R^2/(4t^2)$（矩阵范数为欧氏算子范数），并解释该估计如何比单纯的半正定结论更精细。

</div>

[本章习题解答](SOLUTIONS.md#第五十六章)
