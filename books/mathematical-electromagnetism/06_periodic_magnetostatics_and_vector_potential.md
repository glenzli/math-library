# 第六章　周期空间里的稳恒电流与磁矢势

给定一组稳定不变的电流，能不能反过来算出磁场？在无限空间，这个问题还要说明远处的条件。这里先换一个容易算清楚的模型：把立方盒子的相对面接在一起，要求所有场重复出现。局部方程仍然熟悉，但盒子接起来以后，一股处处同向的稳恒电流并不能产生周期磁场，和“一点没有电荷堆积”不是一回事。要找出差别，除了旋度和散度，还得看整个空间的平均。

## 6.1 什么样的电流有周期解

令 $\mathbb T_L^3=(\mathbb R/L\mathbb Z)^3$，$L>0$。在其上使用欧氏局部坐标，所有场均为光滑实值周期向量场。记 $\langle F\rangle=L^{-3}\int_{\mathbb T_L^3}F\,d^3x$，$\mathbf J$ 是体电流密度、$\mathbf B$ 是磁感应强度、$\mu_0>0$ 是真空磁导率。采用真空稳恒磁场方程
$$
\nabla\times\mathbf B=\mu_0\mathbf J,\qquad
\nabla\cdot\mathbf B=0. \tag{6.1}
$$
这是给定稳恒电流的模型方程，不在本章求电流是怎样建立的。[David Tong 的 Electromagnetism 讲义 §3.2](https://www.damtp.cam.ac.uk/user/tong/em/em2.pdf#page=6) 可作磁矢势和 Coulomb 规范的背景阅读。这里的周期空间不是无限空间，尤其要单独处理常量场。

**定理 6.1（周期静磁解）。** (6.1) 有光滑周期解，当且仅当 $\nabla\cdot\mathbf J=0$ 与 $\langle\mathbf J\rangle=0$。一旦规定 $\langle\mathbf B\rangle$，解唯一。零均值的解 $\mathbf B_0$ 可唯一写为 $\nabla\times\mathbf A$，其中 $\mathbf A$ 无散度且零均值，并满足
$$
-\Delta\mathbf A=\mu_0\mathbf J. \tag{6.2}
$$

**证明。** 对第一条磁场方程取散度得到第一个条件。周期盒内，每个周期偏导积分为零，所以旋度的平均也为零，得到第二个条件。用 $\mathbf k\in(2\pi/L)\mathbb Z^3$ 表示 Fourier 波矢。零均值的约定让 $\widehat{\mathbf J}(0)=0$；无散度要求 $\mathbf k\cdot \widehat{\mathbf J}(\mathbf k)=0$。定义非零模上的
$$
\widehat{\mathbf A}(\mathbf k)=\frac{\mu_0}{|\mathbf k|^2}\widehat{\mathbf J}(\mathbf k),\qquad
\widehat{\mathbf B_0}(\mathbf k)=i\mathbf k\times\widehat{\mathbf A}(\mathbf k),
$$
把两个零模都设为零。因 $\mathbf J$ 光滑，其 Fourier 系数对任意整数 $N$ 都以 $O((1+|\mathbf k|)^{-N})$ 衰减，可对 $\mathbf J$ 的高阶 Laplace 导数分部积分得到。故每有限阶的导数级数也一致绝对收敛，允许逐项核对方程。共轭对称性保证两场为实。显然 $\nabla\cdot\mathbf A=0$，且 (6.2) 成立。用 $\nabla\times(\nabla\times\mathbf A)=\nabla(\nabla\cdot\mathbf A)-\Delta\mathbf A$ 就得 $\mathbf B_0$ 解 (6.1)。

两个磁场之差同时无旋和无散度。它的非零系数既与 $\mathbf k$ 平行又与之正交，只能为零，于是两场至多相差一个常向量。两个同规范的矢势若生成同一磁场，它们之差也是无旋、无散度且零均值，由同一论证必为零。证毕。

事实上，对任意周期无散度场 $\mathbf B$，只要均值为零，就能用公式 $\widehat{\mathbf A}(\mathbf k)=i\,\mathbf k\times\widehat{\mathbf B}(\mathbf k)/|\mathbf k|^2$（$\mathbf k\ne0$）生成零均值、无散度的矢势。代入 $i\mathbf k\times\widehat{\mathbf A}$，用 $\mathbf k\times(\mathbf k\times v)=\mathbf k(\mathbf k\cdot v)-|\mathbf k|^2v$ 即得 $\widehat{\mathbf B}$。反过来，周期旋度没有常量模，所以非零的常磁场不能由周期矢势产生。这并不是说常磁场不满足方程；无源时它恰好是留下的自由度。

## 6.2 规范选择与能量

矢势 $\mathbf A+\nabla\chi$ 和 $\mathbf A$ 给出同一个磁场，因为梯度的旋度为零。加常向量也不改变磁场，但在周期空间里，非零常向量不是周期标量的梯度，所以这两种自由度要分别处理。条件 $\nabla\cdot\mathbf A=0$ 称为 Coulomb 规范；再固定 $\langle\mathbf A\rangle=0$，才获得上一节的唯一性。

在该规范下，用上一章类似的分部积分，但把梯度换成旋度。周期性与恒等式 $\nabla\cdot(F\times G)=G\cdot(\nabla\times F)-F\cdot(\nabla\times G)$ 给出
$$
\int(\nabla\times F)\cdot G\,d^3x=\int F\cdot(\nabla\times G)\,d^3x.
$$
因此
$$
\frac1{2\mu_0}\int|\mathbf B_0|^2\,d^3x
=\frac12\int\mathbf A\cdot\mathbf J\,d^3x. \tag{6.3}
$$
若指定的是非零平均磁场 $\mathbf b$，实际场为 $\mathbf B_0+\mathbf b$，左端的总磁场能还应加 $L^3|\mathbf b|^2/(2\mu_0)$；交叉项因 $\langle\mathbf B_0\rangle=0$ 而消失。

能量等式也解释了规范内的一个最小化问题。令
$$
\mathcal F(C)=\frac1{2\mu_0}\int|\nabla\times C|^2\,d^3x-\int C\cdot\mathbf J\,d^3x.
$$
把任意试探矢势写成 $C=\mathbf A+W$，展开平方后，交叉项用旋度分部积分变成 $\int W\cdot\mathbf J$，正好与线性项抵消。因此 $\mathcal F(C)-\mathcal F(\mathbf A)=(2\mu_0)^{-1}\int|\nabla\times W|^2$。在零均值、无散度的空间内，等号要求 $W=0$，因为此前已经证明三个条件使每个 Fourier 系数都为零。这给出唯一最小点，不是说含源的泛函 $\mathcal F$ 就等于正的场能。

## 6.3 两个波纹的磁场直接相加

取 $k=2\pi/L$，令 $\mathbf e_j$ 为坐标单位向量。对
$$
\mathbf J=J_1\cos(kx_1)\mathbf e_2+J_2\cos(2kx_2)\mathbf e_3
$$
每项都沿与自身变化方向垂直的方向，所以总电流无散度；两项又分别平均为零。(6.2) 对第一项除以 $k^2$，对第二项除以 $(2k)^2$ 并统一乘 $\mu_0$。取旋度，得到
$$
\mathbf B_0=-\frac{\mu_0 J_1}{k}\sin(kx_1)\mathbf e_3
-\frac{\mu_0 J_2}{2k}\sin(2kx_2)\mathbf e_1.
$$
两个方向正交，且正弦平方在盒上平均为 $1/2$。于是场能是 $\mu_0 L^3[J_1^2/k^2+J_2^2/(2k)^2]/4$。高一些的空间频率对应更小的场响应，这里说的是固定电流振幅的稳恒问题。下一章加入时间，看看磁场与电场怎样互相演化。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 取 $k=2\pi n/L$、整数 $n\ge1$，令 $\mathbf J=J_*\cos(kx_1)\mathbf e_2$。求 Coulomb 规范矢势和零均值磁场，直接验证 (6.1)，并求总磁场能。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 分别检验两种非零电流 $\mathbf J=J_*\mathbf e_1$ 与 $\mathbf J=J_*\sin(2\pi x_1/L)\mathbf e_1$ 为什么不能产生周期磁场。找出它们各自已经满足和尚未满足的相容条件。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 令 $\mathbf B=\mathbf b+\beta\sin(2\pi x_1/L)\mathbf e_3$，其中 $\mathbf b$ 是常向量。用全盒平均和坐标截面通量各解释一遍周期矢势的存在条件；在可解时写出一个矢势。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 给定任意光滑周期矢势 $A_0$，说明如何加周期标量的梯度并再减去一个常向量，使新矢势满足 Coulomb 规范和零均值。证明所得规范矢势不依赖原来选的矢势，只依赖其旋度。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 两个符合相容条件的电流 $\mathbf J_1,\mathbf J_2$ 各对应 $\mathbf A_1,\mathbf A_2$ 和零均值磁场 $\mathbf B_1,\mathbf B_2$。证明 $\int \mathbf A_1\cdot\mathbf J_2=\int\mathbf A_2\cdot\mathbf J_1$；用各自的场能 $U_1,U_2$ 给交叉积分的绝对值一个上界，并说明何时取等号。

</div>
