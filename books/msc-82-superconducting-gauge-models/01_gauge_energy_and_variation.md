# 第一章　改变相位后，怎样得到同一能量

设想在平面上把相位读数画成若干等值线。换一套位置相关的相位参考，等值线本身就会改变。若同时改变磁势的表示，应该仍能算出原来那一份能量。先把这两个读数合成一个导数，再分别改变复序参量和磁势，就可以检验这个要求怎样限制静态方程。一个原本处处同相的场会提供第一个算例，便于核对两项的符号。

## 1.1 一个对规范选择不敏感的导数

设 $\Omega\subset\mathbb R^2$ 是有界区域。用 $\psi:\Omega\to\mathbb C$ 表示复序参量，用 $A=(A_x,A_y):\Omega\to\mathbb R^2$ 表示磁势，令
$$
D_A\psi=\nabla\psi-iA\psi,\qquad B=\partial_x A_y-\partial_y A_x .
$$
场、长度及耦合常数采用无量纲约定。取正参数 $\kappa$ 和给定外场函数 $h:\Omega\to\mathbb R$，本册的模型能量为
$$
\mathcal E(\psi,A)=\int_\Omega
\left[\frac12|D_A\psi|^2+\frac{\kappa}{4}(|\psi|^2-1)^2
+\frac12(B-h)^2\right]\mathrm dx\,\mathrm dy .
$$
第一项度量序参量的空间变化，第二项在模长为 $1$ 时为零，第三项度量磁场与给定外场之间的差。

**命题 1.1（规范不变性）。** 对实光滑函数 $\chi$，令 $\psi'=e^{i\chi}\psi$、$A'=A+\nabla\chi$。则 $D_{A'}\psi'=e^{i\chi}D_A\psi$，而 $B'=B$。因此能量密度与电流向量
$$
J=\operatorname{Im}(\overline\psi D_A\psi)
$$
均保持不变。

**证明。** 求导给出 $\nabla\psi'=e^{i\chi}(\nabla\psi+i\psi\nabla\chi)$，减去 $iA'\psi'$ 时，两个含 $\nabla\chi$ 的项抵消。混合偏导交换使 $\operatorname{curl}(\nabla\chi)=0$。乘 $e^{i\chi}$ 保持模，在 $\overline{\psi'}D_{A'}\psi'$ 中两相位因子抵消，故 $J$ 不变。$\square$

例如在一个矩形中，取 $\psi=1,A=0,h=0$，三项能量都为零。若改用 $\chi(x,y)=3x$，新序参量 $e^{3ix}$ 的普通梯度模长为 $3$，而新的协变导数仍为零。这个例子说明普通梯度的平方会把相位参考的变化也计入能量。

## 1.2 两种紧支变分给出两条方程

对平面的向量场 $a=(a_x,a_y)$ 写 $\operatorname{curl}a=\partial_x a_y-\partial_y a_x$。对标量 $q$ 定义
$$
C^*q=(\partial_y q,-\partial_xq).
$$
若 $a$ 在区域内部紧支，逐项分部积分给出 $\int_\Omega q\,\operatorname{curl}a=\int_\Omega C^*q\cdot a$。这是下面变分中选择旋转梯度符号的依据。

**定理 1.2（光滑驻定方程）。** 假设 $\psi,A$ 光滑至所需阶数、$h\in C^1(\Omega)$，且 $\mathcal E$ 有限。能量对任意光滑紧支的复变分 $\varphi$ 和实磁势变分 $a$ 驻定，当且仅当在 $\Omega$ 内有
$$
-\sum_{j=1}^2 D_{A,j}^2\psi+\kappa(|\psi|^2-1)\psi=0,\qquad
C^*(B-h)=J .
$$

**证明。** 先固定 $A$，用 $\psi+\epsilon\varphi$ 变分。第一项的导数为 $\operatorname{Re}\int_\Omega\overline{D_A\psi}\cdot D_A\varphi$。对每个 $j$，紧支积分中的形式伴随为 $D_{A,j}^*=-D_{A,j}$，因分部积分把 $\partial_j$ 变号，取共轭也把纯虚乘子 $-iA_j$ 变号。因此导数成为 $\operatorname{Re}\int_\Omega\overline{-\sum_j D_{A,j}^2\psi}\,\varphi$。势能的导数为 $\operatorname{Re}\int_\Omega\overline{\kappa(|\psi|^2-1)\psi}\,\varphi$。取任意实和任意纯虚测试函数，分别得到第一条复方程的两个分量。

再固定 $\psi$，令 $A$ 变为 $A+\epsilon a$。则 $D_{A+\epsilon a}\psi=D_A\psi-i\epsilon a\psi$，所以第一项的导数为 $-\int_\Omega J\cdot a$。磁能项的导数是 $\int_\Omega(B-h)\operatorname{curl}a$，按上面的公式等于 $\int_\Omega C^*(B-h)\cdot a$。因 $a$ 任意，得到第二条方程。反过来，两式分别使两类一阶变分为零，合起来也使联合变分为零。$\square$

取第二条方程的散度可得 $\nabla\cdot J=0$，因为 $C^*$ 的两个求导项抵消。这里紧支变分只确定内部场方程。若边界上的场值也允许改变，应把对应的变分边界项一起检查。

## 1.3 模长与相位各贡献什么

在 $\psi$ 不为零的局部区域，可写 $\psi=\rho e^{i\theta}$，其中 $\rho=|\psi|>0$。直接求导给出
$$
D_A\psi=e^{i\theta}[\nabla\rho+i\rho(\nabla\theta-A)],\qquad
|D_A\psi|^2=|\nabla\rho|^2+\rho^2|\nabla\theta-A|^2,\qquad
J=\rho^2(\nabla\theta-A).
$$
因此电流取决于相位与磁势的组合。若 $A=0,h=0$ 且 $\psi$ 是常数，那么 $\psi=0$ 同样满足驻定方程，但它的势能密度为 $\kappa/4$；模长为 $1$ 的常数能量为零。驻定与最小化要用各自的条件。下一章将固定 $\rho=1$，保留相位与磁势的耦合，求一个可直接检验的边界剖面。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 取 $\psi=2e^{ix}$、$A=(0,a)$、$h=0$，其中 $a$ 是常数。计算 $D_A\psi$、$J$ 和能量密度的三项。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 从 $\psi=1,A=0$ 出发，取 $\chi(x,y)=m x$。写出变换后的场，并直接核对 $D_{A'}\psi'=0$。若 $x$ 是周期 $2\pi$ 的坐标，什么条件保证相位因子全局单值？

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 在有限面积的区域中限制为 $A=h=0$、$\psi=u$ 是实常数。求这个一参数能量的所有驻点及最小点，比较三处的能量。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 仅用定理 1.2 的第一条方程，证明 $\nabla\cdot J=0$。提示可以先对 $\overline\psi D_{A,j}\psi$ 求普通导数。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 在矩形中取 $\psi=0$、$h(x,y)=x$，设 $A=(0,x^2/2+bx)$，其中 $b$ 是实常数。算出 $B-h$ 和 $J$，核对是否满足两个内部驻定方程。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
