# 第四章　从刚体的余切丛约化到动量球面

把自由刚体在空间中整体转一下，会得到一条新的姿态轨迹，却不必重算随体轴读出的角动量。第三章用平面旋转少算了一个角度；这里的旋转不再由一个角度组成，所以先要找对动量，再看哪些姿态差别可以消掉。答案是一个球面，但球面上的辛形式不是随意选的面积形式，连符号也由原先的余切配对决定。

## 4.1 用同一套体轴表示所有余切空间

继续用第一章的约定：$R\in SO(3)$ 把体分量变为空间分量，$\widehat\eta\,v=\eta\times v$。在 $R$ 处每个切向量可唯一写成 $R\widehat\eta$；这是沿 $R^{\mathsf T}R=\mathbf 1_3$ 求导得到的反对称条件，反过来由曲线 $R\exp(t\widehat\eta)$ 实现。

对余切向量 $p_R\in T_R^*SO(3)$，用唯一的列向量 $m\in\mathbb R^3$ 表示它在体轴中的读数：
$$
p_R(R\widehat\eta)=m\cdot\eta\qquad(\eta\in\mathbb R^3).
\tag{4.1}
$$
这称为余切丛的**左平凡化**，因为把切向量左乘 $R^{-1}$ 就能回到单位阵。由（4.1）得到坐标 $(R,m)$；相空间切向量记作 $(\eta,\xi)$，分别表示姿态方向 $R\widehat\eta$ 与体动量方向 $\xi$。沿用第二章的符号约定，令 $\vartheta_{(R,m)}(\eta,\xi)=m\cdot\eta$，$\Omega=-d\vartheta$。

**命题 4.1（标准辛形式在体轴中的写法）。** 对任意两条相空间切向量，
$$
\Omega_{(R,m)}\big((\eta,\xi),(\zeta,\nu)\big)
=\eta\cdot\nu-\zeta\cdot\xi+m\cdot(\eta\times\zeta).
\tag{4.2}
$$
与固定坐标中的 $dq\wedge dp$ 相比，最后多出一项；它来自随姿态变动的体轴。

**证明。** 将两组分量延拓成在左平凡化下常分量的局部向量场。姿态部分的向量场分别为 $R\widehat\eta$、$R\widehat\zeta$，其 Lie 括号是 $R[\widehat\eta,\widehat\zeta]=R\widehat{\eta\times\zeta}$；直接求导得第一个等号，叉乘的三重积恒等式给出第二个。动量分量为常量，且姿态部分不依赖 $m$，故括号的动量分量为零。由一形式的外微分公式，
$$
d\vartheta\big((\eta,\xi),(\zeta,\nu)\big)
=\xi\cdot\zeta-\nu\cdot\eta-m\cdot(\eta\times\zeta).
$$
取负即得（4.2）。形式是闭的；若左侧对任意 $(\zeta,\nu)$ 为零，先令 $\zeta=0$ 得 $\eta=0$，再令 $\nu=0$ 得 $\xi=0$，故不退化。

## 4.2 Hamilton 方程为什么在体动量上闭合

**定理 4.2（只依赖体动量的能量）。** 设 $H(R,m)=h(m)$，以 $\Omega(X_H,Y)=dH(Y)$ 定义流。则
$$
\dot R=R\widehat{\nabla h(m)},\qquad
\dot m=m\times\nabla h(m).
\tag{4.3}
$$
特别地，自由刚体的 $h(m)=\tfrac12m\cdot I^{-1}m$ 给出第一章的 Euler 方程；它的体角速度就是 $\nabla h(m)=I^{-1}m$。

**证明。** 把待求 Hamilton 向量场写成 $(\eta,\xi)$，将任意测试向量写为 $(\zeta,\nu)$。式（4.2）右侧应等于 $\nabla h\cdot\nu$。比较任意 $\nu$ 的系数得 $\eta=\nabla h$；其余项因 $m\cdot(\eta\times\zeta)=(m\times\eta)\cdot\zeta$，比较任意 $\zeta$ 得 $\xi=m\times\eta$。这就是（4.3）。对自由刚体，转动动能对体角速度求导给出 $m=I\omega$；沿用第二章的 Legendre 变换，$m\cdot\omega-\tfrac12\omega\cdot I\omega=\tfrac12m\cdot I^{-1}m$，与所取的 $h$ 一致。

**命题 4.3（空间角动量生成空间旋转）。** 固定空间方向 $a\in\mathbb R^3$。将刚体在空间中绕它整体旋转，即作用 $(R,m)\mapsto(\exp(t\widehat a)R,m)$。这个作用的生成函数是
$$
J_a(R,m)=a\cdot J(R,m),\qquad J(R,m)=Rm .
\tag{4.4}
$$
因此任何 $H=h(m)$ 都守恒 $J$。

**证明。** 速度 $\,\widehat a R$ 写成体分量为 $R\widehat{R^{\mathsf T}a}$，因为旋转矩阵保持叉乘。生成向量在左平凡化下是 $(R^{\mathsf T}a,0)$。而沿任意 $(\zeta,\nu)$，
$$
dJ_a(\zeta,\nu)=a\cdot R(\zeta\times m+\nu)
=(R^{\mathsf T}a)\cdot\nu+m\cdot\big((R^{\mathsf T}a)\times\zeta\big).
$$
它正是（4.2）与该生成向量的配对，因此该生成向量是 $X_{J_a}$。作用不改变 $m$，$H=h(m)$ 对其不变。沿 $X_H$ 流，$dJ_a(X_H)=-dH(X_{J_a})=0$；$a$ 任意，故 $J$ 守恒。也可用（4.3）核对：$\frac{d}{dt}(Rm)=R(\nabla h\times m+m\times\nabla h)=0$。

## 4.3 只看体动量时，有什么结构留下来

若 $f$ 只依赖 $m$，由（4.3）得到
$$
\frac{d}{dt}f(m(t))=\{f,h\}_-(m(t)),\qquad
\{f,h\}_-(m)=-m\cdot(\nabla f(m)\times\nabla h(m)).
\tag{4.5}
$$
负号对应本章的左平凡化、空间作用从左侧乘，以及第二章的辛形式约定。换用另一种记法时不能只抄一个符号。

**命题 4.4（体动量的 Lie–Poisson 括号与球面）。** （4.5）定义一个 Poisson 括号，即满足反对称、乘积法则和 Jacobi 恒等式。$C(m)=|m|^2/2$ 与所有函数的括号为零。$m=0$ 是零维叶；对 $r>0$，$S_r^2=\{m:|m|=r\}$ 是二维辛叶，其辛形式为
$$
\Omega_{r,m}(v,w)=-\frac{m\cdot(v\times w)}{r^2},
\qquad v,w\in T_m S_r^2.
\tag{4.6}
$$
在它上面由 $h|_{S_r^2}$ 生成的向量场仍为 $m\times\nabla h(m)$。

**证明。** 反对称与乘积法则来自叉乘与梯度。为查 Jacobi 恒等式，记 $\mathcal J(f,g,h)$ 为三项 $\{f,\{g,h\}\}+\{g,\{h,f\}\}+\{h,\{f,g\}\}$。逐项用乘积法则把任一槽中的乘积展开，如在第一个槽代入 $f_1f_2$，交叉项 $\{h,f_1\}\{g,f_2\}$ 与 $\{h,f_1\}\{f_2,g\}$ 正负相消，另外一对同理，故 $\mathcal J$ 对每个槽仍是导子。它在一点只依赖每个函数的一阶导数：在邻域把 $f-f(m)$ 写成 $\sum_i(x_i-m_i)f_i(x)$，其中 $f_i(m)=\partial_i f(m)$（沿线段积分一阶导数），用乘积法则求此点的值。因而只需检验坐标函数。由（4.5），$\{m_1,m_2\}_-=-m_3$，其余循环置换同理；三个指标互异时，每一项都是一个坐标与其自身的括号，所以为零；有重复指标时，项因反对称相消。Jacobi 恒等式成立。

$\nabla C=m$，故 $\{C,h\}_-=0$。对于 $m\ne0$，线性映射 $a\mapsto m\times a$ 的像恰是 $m^\perp=T_m S_r^2$；这些向量来自线性 Hamilton 函数，且任何 Hamilton 向量场都与球面相切。它们的流在同一球面按空间旋转运动、能把任一点转到球面上任意点，所以球面是整个连通叶。$m=0$ 时所有这些向量都为零。式（4.6）是向外面积形式乘 $-1/r$，在二维自动闭且不退化。对 $w\perp m$，三重积恒等式给出
$$
\Omega_{r,m}(m\times\nabla h,w)=\nabla h\cdot w,
$$
于是球面的 Hamilton 方程与（4.3）的体动量方程一致。它只读出 $h$ 沿球面的变化，$\nabla h$ 的径向部分被叉乘消掉。

## 4.4 固定空间角动量后，为什么也得到同一个球面

**定理 4.5（直接作辛约化）。** 固定 $\mu\ne0$，令 $r=|\mu|$，记 $G_\mu=\{Q\in SO(3):Q\mu=\mu\}$。把水平集 $J^{-1}(\mu)$ 内只相差左乘 $Q\in G_\mu$ 的状态识别，则约化空间是由 $m$ 标记的 $S_r^2$，其辛形式为（4.6）。当 $\mu=0$ 时，相应商空间是一个点。

**证明。** 在水平集上 $m=R^{\mathsf T}\mu$，所以 $|m|=r$。任意长度为 $r$ 的 $m$ 都有一个旋转 $R$ 满足 $Rm=\mu$，可通过将两条方向各扩成右手正交标架构造。若 $R_1m=R_2m=\mu$，则 $R_2R_1^{-1}$ 固定 $\mu$；反过来左乘这样的旋转不改变 $m$。故投影 $\pi_m:(R,m)\mapsto m$ 的纤维恰是 $G_\mu$ 的轨道。对水平集求导得 $\xi=m\times\eta$，而对每个 $\xi\perp m$ 可取 $\eta=-m\times\xi/r^2$，所以微分取遍球面切空间。于是 $\pi_m$ 是满射的下沉，局部可用球面坐标和纤维坐标描述，给商空间同一个光滑球面结构。

在（4.2）中代入水平集的切向量 $\xi=m\times\eta,\ \nu=m\times\zeta$，得到
$$
\left.\Omega\right|_{J^{-1}(\mu)}
  \big((\eta,\xi),(\zeta,\nu)\big)
=-m\cdot(\eta\times\zeta).
$$
另一方面 $(m\times\eta)\times(m\times\zeta)=m\big(m\cdot(\eta\times\zeta)\big)$，可在 $m$ 沿第三轴的正交标架逐分量检查。因此右侧恰是 $\Omega_r(\xi,\nu)$，也就是说限制形式等于 $\pi_m^*\Omega_r$。这给出了所称约化辛形式，而不需把整个 $J^{-1}(\mu)$ 误认成辛流形。若 $\mu=0$，则 $m=0$ 而 $R$ 任意，所有姿态都由整个 $SO(3)$ 的左作用连到一起，商为一个点。

这里，哪怕选择两个长度相等、方向不同的空间角动量，它们得到的约化球面也相同；回到姿态曲线时才需恢复所选方向与初始姿态。一般框架可参看 [Marsden 与 Ratiu, *Introduction to Mechanics and Symmetry*](https://authors.library.caltech.edu/records/j9zf6-n7a11) 中的刚体与 Lie–Poisson 结构。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（能量也依赖姿态时）。** 对任意光滑 $H(R,m)$，以 $D_R^{\mathrm b}H$ 表示沿 $R\widehat\zeta$ 的姿态导数的体分量列向量，即 $d_RH(R\widehat\zeta)=D_R^{\mathrm b}H\cdot\zeta$，求完整的 Hamilton 方程。若 $H=h(m)+\lambda\,a\cdot Rb$，其中 $a,b$ 分别是固定的空间向量和体向量，$\lambda$ 为常数，求 $\dot J$，并说明为何此处不保证空间角动量守恒。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（在球面环带上找一对正则坐标）。** 在 $S_r^2$ 去掉两极并局部选定方位角 $\varphi$，令 $z=m_3$。证明 $\Omega_r=dz\wedge d\varphi$，写出以 $\varphi$ 为位置坐标的共轭动量。对 $h(m)=k m_3$，比较球面 Hamilton 方程与叉乘方程的方位角速度。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（空间与体分量的括号）。** 在整个余切丛约定 $\{f,g\}=df(X_g)$。对固定空间向量 $a,b$，证明 $\{a\cdot J,b\cdot J\}=(a\times b)\cdot J$，并证明每个只依赖 $m$ 的函数与 $b\cdot J$ 的括号为零。与（4.5）比较两个符号的区别。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（面积形式的倍率不能随意选）。** 用球面的向外定向计算球冠 $\{m\in S_r^2:m_3\ge c\}$ 在 $\Omega_r$ 下的积分，其中 $-r\le c\le r$。据整球面的无符号辛面积，证明半径不同的两个正半径约化球面不存在辛微分同胚。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（给定体动量轨迹，姿态还差哪一项）。** 已知自由刚体体动量轨迹 $m(t)$ 及其初值 $m_0\ne0$，再指定空间角动量 $\mu$ 且 $|\mu|=|m_0|$。证明每个满足 $R_0m_0=\mu$ 的初始姿态都给出唯一重建，且所有重建彼此相差一个固定的 $Q\in G_\mu$。再求 $m_0$ 为惯量矩阵特征向量时的姿态和最小正周期。

</div>
