# 第二章　Elsässer 变量与 Alfvén 模

在均匀背景磁场上，速度扰动与磁场扰动可以有相同的横向形状，也可以方向相反。将二者加起来和减开，就能区分两种传播方向。在理想方程中，这个变换还有一个好处：每一支只受到另一支的非线性输运。

先弄清两种变量怎样共享压力和扩散，再把它们放到均匀背景场上。这样，沿磁场传播的波和没有传播频率的退化模可以由同一组公式读出。

## 2.1 把耦合写成两支无散场

沿用第一章的无量纲周期系统和总压力 $P$。定义 Elsässer 变量
$$
z^+=u+b,\qquad z^-=u-b,\qquad
u=\tfrac12(z^++z^-),\quad b=\tfrac12(z^+-z^-).
$$
这是一对互逆的线性换元，$u,b$ 无散等价于 $z^+,z^-$ 都无散。令 $\mu=(\nu+\eta)/2$、$\delta=(\nu-\eta)/2$。对动量方程与感应方程分别取和与差，得到
$$
\partial_t z^\pm+(z^\mp\cdot\nabla)z^\pm
=-\nabla P+\mu\Delta z^\pm+\delta\Delta z^\mp .
$$
例如和式中，从右端移到左端的磁项为 $-(b\cdot\nabla)(u+b)$，与原有的 $u$ 输运合起来是 $(z^-\cdot\nabla)z^+$。差式中则是 $(z^+\cdot\nabla)z^-$。扩散项使用逆变换，因而带有系数 $\mu,\delta$。在这两式上取和与差可还原原方程，故变换保持了全部动力学。

**命题 2.1（等扩散时的两支能量）。** 若 $\nu=\eta=\mu\ge0$，定义 $E^\pm=(1/4)\int_{\mathbb T^3}|z^\pm|^2\,\mathrm dx$，则
$$
\frac{\mathrm dE^\pm}{\mathrm dt}
=-\frac\mu2\int_{\mathbb T^3}|\nabla z^\pm|^2\,\mathrm dx.
$$
其和是总能量 $\mathcal K+\mathcal M$，其差是交叉螺度 $\int_{\mathbb T^3}u\cdot b\,\mathrm dx$。

**证明。** 因 $\delta=0$，乘各方程以 $z^\pm/2$ 后积分。输运部分是 $z^\mp\cdot\nabla(|z^\pm|^2/4)$，由 $\nabla\cdot z^\mp=0$ 和周期性得积分为零。压力部分用 $\nabla\cdot z^\pm=0$ 得零。剩余的各向扩散分部积分给出所述式。展开 $|u\pm b|^2$ 即得两个恒等式。$\square$

## 2.2 均匀背景上的线性方程

取任意常向量 $B_0$ 作为背景磁场，平衡流速为零。令 $u=\varepsilon v$、$b=B_0+\varepsilon h$、$P=P_0(t)+\varepsilon q$，其中 $P_0$ 空间均匀。以下保留一阶扰动并取等扩散 $\nu=\eta=\mu$。原方程的一阶项为
$$
\begin{aligned}
\partial_t v&=(B_0\cdot\nabla)h-\nabla q+\mu\Delta v,\\
\partial_t h&=(B_0\cdot\nabla)v+\mu\Delta h,\qquad
\nabla\cdot v=\nabla\cdot h=0.
\end{aligned}
$$
由于 $B_0$ 常量，对第一式取散度给出 $\Delta q=0$。周期内的调和函数必为空间常量，因为对 $q\Delta q$ 周期积分分部得到 $\int|\nabla q|^2=0$。所以这一线性系统的压力梯度为零。令扰动变量 $w^\pm=v\pm h$，得到
$$
\partial_t w^\pm\mp(B_0\cdot\nabla)w^\pm=\mu\Delta w^\pm.
$$
因此 $w^+$ 随背景场的反向平移，$w^-$ 随正向平移。在固定 Fourier 模上，等扩散给两者同样的衰减率。

## 2.3 频率、偏振与零模

**定理 2.2（线性 Alfvén 模）。** 设 $k\in\mathbb Z^3\setminus\{0\}$，采用相位 $\exp(\mathrm i(k\cdot x-\omega t))$，物理量取其实部。上述线性系统两支的频率为
$$
\omega_+=-B_0\cdot k-\mathrm i\mu|k|^2,\qquad
\omega_-= B_0\cdot k-\mathrm i\mu|k|^2.
$$
若 $B_0\cdot k\ne0$，单支 $w^+$ 的振幅满足 $v=h$，单支 $w^-$ 的振幅满足 $v=-h$。两者的振幅均垂直于 $k$。当 $k$ 与非零背景 $B_0$ 平行时，偏振也垂直于背景场。若 $k\ne0$ 但 $B_0\cdot k=0$，两支均只承受扩散，没有非零的传播频率。若 $k=0$，则空间常量扰动保持原值。

**证明。** 将相位代入 $w^\pm$ 的方程，得到 $-\mathrm i\omega\mp\mathrm i B_0\cdot k=-\mu|k|^2$，整理即得两支的频率。$B_0\cdot k\ne0$ 时，两频率不同。若一个非零模只具有其中一个频率，另一支的方程迫使其振幅为零。用 $w^\pm=v\pm h$ 得相应的相等或相反关系。对平面模取散度，得到 $k\cdot\widehat v=k\cdot\widehat h=0$，故振幅在 $k$ 的正交平面内。当两个频率重合时，每支的 Fourier 系数都满足 $\partial_t\widehat w^\pm=-\mu|k|^2\widehat w^\pm$，因此可独立取初态并以相同的指数因子演化。$k=0$ 时，输运和扩散乘子同时为零，故两个常量模保持原值，散度条件也不施加偏振限制。$\square$

取 $B_0=B\mathbf e_3$，$B>0$，选 $k=2\mathbf e_3$。一个实的单支解是
$$
w^+(t,x)=a\mathrm e^{-4\mu t}\cos(2(x_3+Bt))\,\mathbf e_1,\qquad
w^-(t,x)=0,
$$
其中 $a\in\mathbb R$。故速度扰动和磁场扰动皆为 $w^+/2$。固定相位的平面沿 $-\mathbf e_3$ 移动，始终偏振于 $\mathbf e_1$。两种扰动的总平方积分随时间乘上 $\mathrm e^{-8\mu t}$。当 $\mu=0$ 时，它们只平移，平方积分保持原值。

## 练习

<div data-mb-exercise="mhd-elsasser-unequal-diffusion">

**练习 2.1.** 令 $\nu\ne\eta$。给定初态 $z^+(0,x)=\cos x_3\,\mathbf e_1$、$z^-(0,x)=0$。用 Elsässer 方程说明 $z^-$ 能否在一个包含零时刻的区间内始终为零。可检查初始时的交叉扩散项能否被周期压力梯度抵消。

</div>

<div data-mb-exercise="mhd-cross-helicity-balance">

**练习 2.2.** 对任意 $\nu,\eta\ge0$，用两支 Elsässer 方程推导交叉螺度 $H=\int u\cdot b\,\mathrm dx$ 的变化率。若某一时刻 $b=-u$ 且 $u$ 不是常量场，判断 $\nu+\eta>0$ 时该变化率的符号。

</div>

<div data-mb-exercise="mhd-alfven-standing-wave">

**练习 2.3.** 在线性理想模型中取 $B_0=B\mathbf e_3$，$B>0$，初值为 $v(0,x)=a\cos x_3\,\mathbf e_1$、$h(0,x)=0$。由两支平移解求出 $v,h$，并说明初始动能在 $t=\pi/(2B)$ 时转移到了哪里。

</div>

<div data-mb-exercise="mhd-perpendicular-and-constant-modes">

**练习 2.4.** 在线性等扩散模型中取 $B_0=\mathbf e_3$，初值 $v(0,x)=\cos x_1\,\mathbf e_2$、$h(0,x)=\sin x_1\,\mathbf e_3$。求解并说明这个模有没有传播频率。若向 $h(0,x)$ 再加一个常向量 $a_0\in\mathbb R^3$，这部分怎样演化？

</div>

<div data-mb-exercise="mhd-alfven-circular-polarization">

**练习 2.5.** 在理想模型的线性方程中取 $B_0=B\mathbf e_3$，$B>0$，只取 $w^+$ 支。令波矢 $k=\mathbf e_3$、复振幅为 $\mathbf e_1+\mathrm i\mathbf e_2$。求实的 $v,h$，核对偏振与 $B_0$ 的关系，并求固定位置处 $|v(t,x)|$ 是否随时间改变。

</div>
