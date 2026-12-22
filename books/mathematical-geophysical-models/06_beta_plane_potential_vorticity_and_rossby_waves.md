# 第六章　旋转随纬度变时：位涡怎样跑成 Rossby 波

上一章的平衡形状不会自己移动，因为旋转系数处处相同。现在让它向北缓慢增大：同一团水只要南北挪一点，就处在不同的背景旋转里。即使水深不动，这个变化也能使局部产生新的相对涡量，平衡形状不再只是留下来不动。本章先从旋转浅水方程找出这个新项，再研究一个只保留慢变化的模型。它有一个乍听矛盾的结果：条纹向西走时，条纹组成的一小团波却可能向东走。

## 6.1　为什么位涡方程里多了一个南北速度

把 $x$ 取为向东坐标，$y$ 取为向北坐标。先在一个有限的纬向区间内设 $f(y)=f_0+\beta y$，$f_0\ne0$，$\beta\in\mathbb R$，继续使用式 (5.1) 的线性动量和连续方程，但把常数 $f$ 换为 $f(y)$。令 $U=(u,v)$、$\zeta=\partial_x v-\partial_y u$。直接计算
$$
\operatorname{curl}(f(y)JU)
=\partial_x(f(y)u)+\partial_y(f(y)v)
=f(y)\operatorname{div}U+\beta v .
$$
所以在这个变系数浅水模型里，下面是精确等式：
$$
\partial_t\left(\zeta-\frac{f(y)}H\eta\right)+\beta v=0 .
\tag{6.1}
$$
此处 $v$ 是速度的向北分量，不是波的速度。在常数旋转的情形 $\beta=0$，就回到上一章的位涡不动。变系数造成的是搬动一点水所带来的背景涡量差。

为了只看接近地转平衡的慢运动，引入一个流函数 $\psi$，按常数 $f_0$ 的平衡关系近似诊断速度与高度：
$$
U=J\nabla\psi,\qquad \eta=\frac{f_0}{g}\psi ,
\qquad a=\frac{f_0^2}{gH}>0 .
$$
在 (6.1) 的括号内用 $f_0$ 代替 $f(y)$，但在变化项里保留背景梯度 $\beta$，得到线性准地转位涡模型
$$
q=(\Delta-a)\psi,\qquad \partial_t q+\beta\partial_x\psi=0.
\tag{6.2}
$$
从 (6.1) 到 (6.2) 是**模型约化**：在近似地转的小扰动区域使用常值背景诊断，同时保留纬向变化引起的慢演化。我们没有证明所有 (6.1) 的解都收敛到 (6.2)，也不声称把诊断关系直接代回原始动量和连续方程就能得到它们的精确解。代表性的 Rossby 数展开可对照 [MIT 12.950 讲义 11，§7.3](https://ocw.mit.edu/courses/12-950-atmospheric-and-oceanic-modeling-spring-2004/5984acf0371512ee3950dcc972da536f_lec11.pdf#page=8)。以下定理则是对 (6.2) 本身的严格计算。由于其系数已为常数，可以独立地把该约化模型放在双周期域 $\mathbb T_L^2$ 上；这并不要求原来的 $f(y)$ 在那个周期域上连续。

## 6.2　色散关系和两条不同的守恒量

对三角多项式初值，用 $\xi=(k,\ell)\in(2\pi/L)\mathbb Z^2$ 记波数，对应空间指数 $e^{i(kx+\ell y)}$。乘子 $-(k^2+\ell^2+a)$ 处处非零，所以给定 $q$ 总能唯一复原 $\psi$（包括常数模）。将时间指数取 $e^{-i\omega t}$，得
$$
\omega(k,\ell)=-\frac{\beta k}{k^2+\ell^2+a}.
\tag{6.3}
$$
因此唯一的三角多项式解由每个初始系数乘 $e^{-it\omega}$ 得到，波数之间不交换系数。若初值实值，正负波数的系数互为共轭，而 $\omega(-k,-\ell)=-\omega(k,\ell)$，所以演化仍实。对 $k=0$ 的波数没有振荡；若 $\beta=0$，所有波数都静止。

**命题 6.1（位涡平方和与平衡能量）。** 对光滑实周期解，
$$
E_{\mathrm{bal}}=\frac12\int_{\mathbb T_L^2}(|\nabla\psi|^2+a\psi^2),\qquad
Z=\frac12\int_{\mathbb T_L^2}q^2
\tag{6.4}
$$
均与时间无关。这里 $Z$ 是位涡平方的积分；$E_{\mathrm{bal}}$ 是把上一章能量 (5.2) 代入诊断关系后除以 $H$ 得到的量。

**证明。** 自伴的周期算子 $\Delta-a$ 给 $\int\psi\,q_t=-dE_{\mathrm{bal}}/dt$。由 (6.2)，$\int\psi\,q_t=-\beta\int\psi\,\partial_x\psi=0$，得到第一条守恒律。再把 $q_t=-\beta\partial_x\psi$ 乘 $q$ 并积分。因为
$$
\int q\,\partial_x\psi
=-\int\nabla\psi\cdot\nabla\partial_x\psi-a\int\psi\,\partial_x\psi
=-\tfrac12\int\partial_x(|\nabla\psi|^2+a\psi^2)=0,
$$
得到第二条守恒律。证毕。

两条量都不变，并不表示它们对不同波数赋予同样权重。对单个模式，$Z/E_{\mathrm{bal}}=k^2+\ell^2+a$；较细的波纹在位涡平方里更重。这里的线性模型每个波数的模都不变，不能只由这两条守恒律推断存在把能量从一个波数输送到另一个的过程。

## 6.3　条纹到达的方向，不等于波包走的方向

对 $k\ne0$，在固定 $y$ 的一条线上追踪等相位点，横向相速为 $c_x=\omega/k=-\beta/(k^2+\ell^2+a)$。若 $\beta>0$，它指向西。波包的速度则由频率随波数的变化决定。写 $D=k^2+\ell^2+a$，对 (6.3) 求导得
$$
v_{\mathrm g}=\nabla_{(k,\ell)}\omega=
\left(\frac{\beta(k^2-\ell^2-a)}{D^2},
      \frac{2\beta k\ell}{D^2}\right).
\tag{6.5}
$$
所以 $\beta>0$ 且 $k^2>\ell^2+a$ 时，横向群速度可以向东，同时相速仍向西。

**定理 6.2（窄波包的包络平移误差）。** 取一个允许的中心波数 $\xi_0$，以及只在 $|\xi-\xi_0|\le\delta$（$\delta>0$）有系数的复值三角多项式初值。写 $\psi_0(X)=e^{i\xi_0\cdot X}A_0(X)$，其中 $X=(x,y)$。若 $M$ 是实波数球 $|\xi-\xi_0|\le\delta$ 内 $\nabla^2\omega$ 的二范数上界，则 (6.2) 的解满足
$$
\left\|\psi(t,X)-e^{i(\xi_0\cdot X-\omega(\xi_0)t)}
 A_0\bigl(X-t\nabla\omega(\xi_0)\bigr)\right\|_2
\le\tfrac12 |t|M\delta^2\,\|\psi_0\|_2 .
\tag{6.6}
$$
这里将 (6.3) 看成定义在实波数上的光滑函数；$a>0$ 保证没有分母为零的点。

**证明。** 逐个 Fourier 系数比较，右侧近似式使用的频率为 $\omega(\xi_0)+(\xi-\xi_0)\cdot\nabla\omega(\xi_0)$。泰勒公式沿线段给它与真实频率的误差不超过 $M|\xi-\xi_0|^2/2$。对复指数用 $|e^{is}-e^{iu}|\le|s-u|$，每个系数之差至多是相应初始系数的模乘 $|t|M\delta^2/2$。周期指数的正交性使范数平方等于按共同常数归一的系数平方和，逐项求和再开平方得 (6.6)。证毕。

这解释了“群速度”何时可以实际指向一个波包：仅当频率的一阶线性化在这段时间和波数带上够好。若时间长到 $|t|M\delta^2$ 不小、或初值包含相隔很远的波数，就不该把整个包络当成原形平移。这个模型也没有包含海岸反射、分层或非线性；它只隔离了背景旋转梯度如何在平衡流里产生传播。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（东走的波包，西走的条纹）。** 取 $L=2\pi$、$a=1$、$\beta>0$，计算 $(k,\ell)=(2,1)$ 的频率、固定 $y$ 时的横向相速及两个群速度分量。在哪些 $k,\ell$ 处横向群速度为零？

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（任意纬向旋转的那一项）。** 对任意可微的 $f=f(y)$，从变系数旋转浅水模型直接推出 (6.1) 的对应版本。再取 $f(y)=f_0+\beta y$，说明把 $\zeta-f(y)\eta/H$ 换成 $\zeta-f_0\eta/H$ 时，时间导数在代数上丢掉了哪项。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（只沿南北变化不传播）。** 令 $\psi_0(x,y)=A\cos(kx)+B\cos(\ell y)$，$k,\ell$ 均为非零允许波数。写出 $\psi(t,x,y)$ 与 $q(t,x,y)$，指出哪支纹路不随时间变化。若 $\beta>0$，另一支纹路沿 $x$ 向哪一边传播？

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（用守恒量读出平均波数）。** 设非零实初值所有 Fourier 系数只出现在 $m\le|\xi|\le M$，其中 $0\le m\le M<\infty$。证明 $a+m^2\le Z/E_{\mathrm{bal}}\le a+M^2$，并说明取等要求 Fourier 支撑满足什么条件。为什么这个比值一般不是某一个单独模式的波数平方？

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（两根邻近波数的拍频）。** 取 $\ell=0$、$a=1$、$\beta>0$。叠加单位振幅的两个复波，横向波数取 $k=2$ 与 $k+\delta$（$\delta>0$，假定两者都与周期兼容）。通过因式分解写出拍频因子及其传播速度，核验速度为正，求 $\delta\downarrow0$ 时的形式极限。这个极限可以在越来越长的周期域中取。

</div>
