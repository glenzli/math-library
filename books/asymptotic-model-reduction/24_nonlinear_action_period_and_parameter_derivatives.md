# 第二十四章　非线性振子的作用量，怎样同时读出周期和参数响应

谐振子的能量除以频率给出作用量。对非线性振子，频率本身通常随振幅变化，直接用“能量除以频率”就未必正确。更通用的量是固定能量的相轨道围成的面积，除以 $2\pi$。这一面积随能量增加的速度正好给出周期；固定能量去调势阱形状，又能读出沿轨道的一个时间平均。转向点处看起来有奇异的根式，下文会先把两个转向点固定到同一坐标区间，再说明这些求导为什么合法。

## 24.1　先固定参数，再取一整圈面积

取光滑势能 $V(q,\lambda)$，其中 $\lambda$ 属于一个参数区间。设 $V(0,\lambda)=0$，$V$ 向左右两端都趋于无穷，且 $\partial_q V$ 在 $q>0$ 时为正，在 $q<0$ 时为负。对任意 $E>0$，记 $a(E,\lambda)<0<b(E,\lambda)$ 为两个转向点，满足 $V(a,\lambda)=V(b,\lambda)=E$。粒子质量取一，$H_\lambda(q,p)=p^2/2+V(q,\lambda)$。Hamilton 方程给 $\dot q=p$，从 $a$ 到 $b$ 用时半个周期。写
$$
 I(E,\lambda)=\frac{1}{\pi}\int_a^b \sqrt{2(E-V(q,\lambda))}\,dq,\qquad
 T(E,\lambda)=2\int_a^b\frac{dq}{\sqrt{2(E-V(q,\lambda))}}.
\tag{24.1}
$$
$2\pi I$ 是整个相平面闭合曲线包围的面积；两个分支各贡献绝对值相同的半面积。按实际轨道正向积分 $\oint p\,dq$ 也正好为 $2\pi I$。

## 24.2　先固定积分区间，再处理端点

**定理 24.1（作用量的两个偏导）。** 在上述每个 $E>0$ 的闭轨道上，$I,T$ 是关于 $E,\lambda$ 的光滑函数，并且
$$
 I_E=\frac{T}{2\pi}>0,\qquad
 I_\lambda=-\frac{T}{2\pi}\left\langle\partial_\lambda V\right\rangle_{E,\lambda}.
\tag{24.2}
$$
尖括号表示在冻结 $\lambda$ 的一周期上对实际时间取平均。

**证明。** 两转向点的 $\partial_q V$ 不为零，故 $a,b$ 局部光滑。令 $q=a+(b-a)u$，$0\le u\le1$。函数 $G(u)=E-V(q,\lambda)$ 在两端有简单零点，在内部为正。把 $G$ 先除以 $u$ 再除以 $1-u$，每个商在对应端点都有光滑延拓，例如用 $\big(G(u)-G(0)\big)/u=\int_0^1G'(tu)\,dt$ 即可直接看出。于是 $G=u(1-u)W(u,E,\lambda)$，$W$ 对 $u$ 全段严格正并光滑。两积分在这个坐标里分别是固定权函数 $\sqrt{u(1-u)}$ 和 $1/\sqrt{u(1-u)}$ 乘一族光滑系数，故可局部逐次求导。

为了看清偏导的数值，写 $F(q,E,\lambda)=\sqrt{2(E-V)}$。对参数 $\eta=E$ 或 $\lambda$ 求导时，固定 $q$ 的部分之外，坐标本身产生的两项恰合成 $\partial_u(F\,\partial_\eta q)$。其积分等于零，因为 $\partial_\eta q$ 有界而 $F$ 在两端为零。各项在端点最多有逆平方根奇性，积分合法。因此 $I_E=(1/\pi)\int_a^b dq/F$、$I_\lambda=-(1/\pi)\int_a^b(\partial_\lambda V)dq/F$。第一式是 $T/(2\pi)$；第二式中的分母和往返两程正好给冻结轨道的时间平均，得到 (24.2)。$\square$

所以沿固定作用量的一族闭轨道，能量对参数的导数并非在某个位置取势能的偏导，而是实际走一圈的平均值：
$$
 \left.\frac{dE}{d\lambda}\right|_I
 =-\frac{I_\lambda}{I_E}
 =\left\langle\partial_\lambda V\right\rangle_{E,\lambda}.
\tag{24.3}
$$
由于 $I_E>0$，这条局部定值曲线可由隐函数定理找到。

## 24.3　幂律势阱中，作用量的尺度不等于能量的尺度

对 $V(q,\lambda)=\lambda q^{2m}/(2m)$，$m$ 为正整数、$\lambda>0$，转向幅度为 $A=(2mE/\lambda)^{1/(2m)}$。用 $q=Au$ 换元可得
$$
 I=C_m E^{(m+1)/(2m)}\lambda^{-1/(2m)},\qquad
 C_m=\frac{2\sqrt2(2m)^{1/(2m)}}{\pi}\int_0^1\sqrt{1-u^{2m}}\,du .
\tag{24.4}
$$
由 (24.2)，周期是 $T=2\pi[(m+1)/(2m)]I/E$。当 $m=1$，$C_1=1$，这个式子返回 $I=E/\sqrt\lambda$；当 $m=2$，则 $I\propto E^{3/4}$。定义冻结角频率 $\omega=2\pi/T$ 后，一般有 $E/\omega=[(m+1)/(2m)]I$，不应在非线性情形直接用谐振子的等式。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1　与谐振子原式对照。** 直接计算 $C_1$，然后核对 $I$ 和 $T$。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2　四次阱的两种加倍。** 在 $m=2$ 时，分别求固定 $\lambda$ 把 $E$ 加倍，以及固定 $E$ 把 $\lambda$ 加倍时 $I,T$ 的倍率。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3　不用积分也能算平均势能。** 对幂律势阱，求 $(qp)'$ 的冻结轨道表达式，并据此证明 $\langle V\rangle=E/(m+1)$。再与 (24.2) 对 $I_\lambda$ 的计算核对。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4　微小四次项怎样移动定作用量的能量。** 对 $V=q^2/2+\lambda q^4$，$\lambda\ge0$，在 $\lambda=0$ 处按右导数求固定 $I>0$ 的 $dE/d\lambda$。可用 $\langle\cos^4 t\rangle=3/8$。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5　把阱变宽而不变深。** 设 $V(q,\lambda)=W(q/\lambda)$、$\lambda>0$，$W$ 满足本章的单阱条件。证明固定 $E$ 时 $I,T$ 都与 $\lambda$ 成正比，并以 (24.2) 求 $\langle\partial_\lambda V\rangle$。

</div>

[查看本章题解](SOLUTIONS.md#第二十四章)
