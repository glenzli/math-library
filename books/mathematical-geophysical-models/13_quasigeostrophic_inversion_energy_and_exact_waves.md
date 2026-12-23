# 第十三章　从位涡反推速度，哪些 Rossby 波还能精确传播

第六章从线性浅水方程分离出缓慢的 Rossby 波。若不想同时追踪快的重力波与慢的涡旋，可以直接把流函数保留下来，让它反过来由位涡确定。本章把一个单层准地转模型作为起点，不给浅水近似的误差界。我们先从反演确定速度，再看为何非线性虽然不断重新分配波数，却严格保留两个积分；最后找一类振幅不限于无穷小的精确行波。

## 13.1 从一个标量求速度

把时空量无量纲化，取 $2\pi$ 周期的双向平面 $\mathbb T^2$，位置为 $(x,y)$。令 $\psi$ 为扰动流函数，$\lambda\ge0$ 为无量纲逆形变半径的平方，$\beta\in\mathbb R$ 为行星位涡的常梯度。速度和扰动位涡是
$$
\mathbf v=(-\psi_y,\psi_x),\qquad
q=(\Delta-\lambda)\psi .
$$
$\lambda=0$ 时只剩旋涡度 $\Delta\psi$。对流方程为
$$
q_t+J(\psi,q)+\beta\psi_x=0,\qquad
J(\psi,q)=\psi_xq_y-\psi_yq_x=\mathbf v\cdot\nabla q .
\tag{13.1}
$$
在平面的局部坐标上，可以把最后一项看成 $\mathbf v\cdot\nabla(\beta y)$。$\beta y$ 本身不是双周期函数；双周期模型演化的是 $q$，其中 $\beta\psi_x$ 是周期的。本文约定 $q,\psi$ 空间均值为零；从 (13.1) 积分可见初始零均值会保留，因为 $\nabla\cdot\mathbf v=0$ 且周期导数的积分为零。

**反演。** 对光滑零均值 $q$，有唯一光滑零均值 $\psi$，且对非零波向量 $\mathbf m=(m_x,m_y)\in\mathbb Z^2$，
$$
\widehat\psi(\mathbf m)=-\frac{\widehat q(\mathbf m)}{|\mathbf m|^2+\lambda}.
$$

**证明。** 把 $\Delta-\lambda$ 作用在 Fourier 模式 $e^{i\mathbf m\cdot(x,y)}$ 上，乘子为 $-(|\mathbf m|^2+\lambda)$，在非零模式上不消失。按上式计算后，系数的快速衰减仍然成立，所以反演出的 Fourier 级数可逐阶微分并满足方程。差的各个非零系数必须为零，零系数由均值固定。由速度还要取一个导数，波数很高的 $q$ 对速度的贡献比它在位涡场中的幅度低约一个波数阶。

## 13.2 两个积分不随时间迁移

以 $\langle f\rangle$ 表示周期面积归一化的积分；对实值、光滑且仍然存在的解，定义
$$
\mathcal E=\frac12\left\langle|\nabla\psi|^2+\lambda\psi^2\right\rangle
=-\frac12\langle\psi q\rangle,\qquad
\mathcal Z=\frac12\langle q^2\rangle .
$$
$\mathcal E$ 是流动与层形变的二次能量，$\mathcal Z$ 是扰动位涡的方差的一半。

**守恒与比较。** 在 (13.1) 的光滑演化中，$\mathcal E,\mathcal Z$ 都守恒，且 $\mathcal Z\ge(1+\lambda)\mathcal E$；非零场取等当且仅当 $\widehat q$ 只含 $|\mathbf m|=1$ 的模式。

**证明。** 周期分部积分给 $\Delta-\lambda$ 的自伴性，故
$\mathcal E'=-\langle\psi q_t\rangle$。在 (13.1) 中，$\langle\psi J(\psi,q)\rangle=-\langle q\,\mathbf v\cdot\nabla\psi\rangle=0$，因为 $\mathbf v\cdot\nabla\psi=0$；$\langle\psi\psi_x\rangle=0$。另一方面 $\mathcal Z'=\langle q q_t\rangle$。非线性积分变成 $\langle\mathbf v\cdot\nabla(q^2/2)\rangle=0$；剩下的项含
$$
\langle q\psi_x\rangle
=-\left\langle\partial_x\bigl(|\nabla\psi|^2+\lambda\psi^2\bigr)/2\right\rangle=0 .
$$
因此两个导数都为零。最后由反演公式和 Parseval 恒等式，
$\mathcal E=\tfrac12\sum_{\mathbf m\ne0}|\widehat q(\mathbf m)|^2/(|\mathbf m|^2+\lambda)$，而 $\mathcal Z$ 是不带分母的同一和。比较每项即得结论与等号条件。

守恒并不意味着单个波数的能量不变；它只约束所有波数的加权总和。例如具有不同 Laplace 本征值的两个初始模式，通常会在刚开始演化时产生新波数。

## 13.3 同一波数半径上的有限振幅波

**精确传播。** 若初始零均值流函数 $\psi_0$ 仅由同一半径 $|\mathbf m|=r>0$ 的模式组成，那么
$$
\psi(x,y,t)=\psi_0\left(x+\frac{\beta t}{r^2+\lambda},y\right)
\tag{13.2}
$$
在任意振幅下是 (13.1) 的解。对单一相位 $m_xx+m_yy-\omega t$，频率为 $\omega=-\beta m_x/(r^2+\lambda)$。

**证明。** 在这个 Fourier 子空间中 $q=-(r^2+\lambda)\psi$，所以 $J(\psi,q)=0$，不是仅在线性化时被忽略。代回后只剩方程 $-(r^2+\lambda)\psi_t+\beta\psi_x=0$，而 (13.2) 是它的平移解并一直留在原 Fourier 子空间。读取平移后的相位便得 $\omega$。

当 $\beta>0$ 时，等半径图案整体向西移。不同半径的模式既有不同速度，一般也不会消掉 $J$；把太多单波叠起来不能凭线性频散式断言它还是精确解。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 若 $\lambda=2$、$q=3\cos(2x-y)$，反演 $\psi$ 和速度。检验速度散度与 $q$ 的均值。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 对零均值光滑周期实函数 $\psi$，仅用分部积分证明 $\langle(\Delta-\lambda)\psi\,\psi_x\rangle=0$。这一恒等式保护的是哪个积分的行星梯度项？

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 初始流函数为 $\cos(x+2y)+2\sin(2x-y)$，取 $\lambda=1,\beta=3$。写出完整的时变解与这两个相位的频率。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 取 $\beta=0$ 及初始流函数 $\cos x+\cos(2y)$。算出初始 $q_t$ 和 $\psi_t$，解释为何两支单独的稳态不能直接叠加成另一个稳态。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 对初值 $q=a\cos x+b\cos(2y)$ 求 $\mathcal E,\mathcal Z$，并找出在什么情况下 $\mathcal Z=(1+\lambda)\mathcal E$。

</div>

[本章习题解答](SOLUTIONS.md#第十三章)
