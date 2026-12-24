# 第二十章　涡量一个单位也没少，速度扰动为何会逐渐安静

把一块有条纹的颜色带进剪切流，上下层会以不同速度横着滑，条纹越来越斜。颜色本身没减少，但从远处看已经不容易辨认原来的大条纹。在线性化的 Couette 流中，涡量就是这样被搬运的量；速度要从涡量解一个椭圆方程才能找回，因此它对越来越细的条纹反应更弱，而且两个速度分量的衰减阶不同。

## 20.1 剪切不消灭涡量，只移动 Fourier 频率

取圆柱 $\mathbb T_{2\pi}\times\mathbb R$，横坐标 $x$ 周期为 $2\pi$，纵坐标 $y$ 无壁。背景速度为 $U=(y,0)$，它的涡量 $\partial_xU_2-\partial_yU_1=-1$ 是常数。在无黏涡量方程中线性化时，扰动速度乘背景涡量梯度的一项因此为零。记扰动涡量为 $\omega$：
$$
 \partial_t\omega+y\partial_x\omega=0,\qquad
 \omega(t,x,y)=\omega_{\mathrm{in}}(x-ty,y).
 \tag{20.1}
$$
保持的是扰动的面积积分范数，背景本身在无穷圆柱上无需有有限动能。沿用[第四章](04_periodic_velocity_and_pressure_reconstruction.md)的符号 $u=(\partial_y\psi,-\partial_x\psi)$、$-\Delta\psi=\omega$。本章研究 $x$ 平均为零的部分；它在 (20.1) 下保持零平均，并使下文的反 Laplace 乘子没有 $k=0$ 的问题。

取 $x$ 的 Fourier 指标 $k\in\mathbb Z$，$y$ 的酉 Fourier 变量 $\eta\in\mathbb R$，混合 Plancherel 约定为
$$
 \|f\|_2^2=\sum_k\int_{\mathbb R}|\widehat f(k,\eta)|^2\,\mathrm d\eta,
$$
物理范数使用 $\mathrm dx/(2\pi)$ 乘 $\mathrm dy$。在 (20.1) 中，原来的一条波 $e^{i(kx+\zeta y)}$ 移到 $e^{i(kx+(\zeta-kt)y)}$，即
$$
 \widehat\omega(t,k,\eta)=\widehat\omega_{\mathrm{in}}(k,\eta+kt),\qquad
 \widehat u(t,k,\eta)=\frac{i(\eta,-k)}{k^2+\eta^2}\widehat\omega(t,k,\eta).
 \tag{20.2}
$$
因此 $\|\omega(t)\|_2=\|\omega_{\mathrm{in}}\|_2$；会下降的量不是这份涡量的平方范数，而是其中被椭圆反演读出来的粗尺度速度。

## 20.2 两个速度分量分别按一阶与二阶衰减

记 $\langle t\rangle=(1+t^2)^{1/2}$，并定义只在 $y$ 方向计导数的范数
$$
 \|f\|_{H_y^s}^2=\sum_k\int_{\mathbb R}
      (1+\zeta^2)^s|\widehat f(k,\zeta)|^2\,\mathrm d\zeta .
$$

**定理 20.1（线性无黏阻尼）。** 设 $k=0$ 模态为零。线性重建速度满足
$$
 \|u_1(t)\|_2\le\frac{\sqrt2}{\langle t\rangle}\|\omega_{\mathrm{in}}\|_{H_y^1},
 \qquad
 \|u_2(t)\|_2\le\frac{2}{\langle t\rangle^2}\|\omega_{\mathrm{in}}\|_{H_y^2}.
 \tag{20.3}
$$

**证明。** 代入 $\eta=\zeta-kt$，对于 $k\ne0$，由 $t=\zeta/k-\eta/k$ 得
$$
 1+t^2\le2(1+(\zeta/k)^2)(1+(\eta/k)^2).
$$
横向分量的乘子大小不超过 $(k^2+\eta^2)^{-1/2}$，所以
$$
 \frac{|\eta|}{k^2+\eta^2}
      \le \frac{\sqrt2\sqrt{1+(\zeta/k)^2}}{|k|\langle t\rangle}
      \le \frac{\sqrt2\sqrt{1+\zeta^2}}{\langle t\rangle}.
$$
纵向分量多一个小因子，由同一个不等式直接得 $|k|/(k^2+\eta^2)\le 2(1+\zeta^2)/\langle t\rangle^2$。平方后对 $k,\zeta$ 作 Plancherel 即得。$\square$

这两阶并不只是上界算得松。对非零、零横向平均且属于 $H_y^2$ 的初涡量，由 $\eta=\zeta-kt$ 后的乘子极限，
$$
 \lim_{t\to\infty}t^2\|u_1(t)\|_2^2
 =\lim_{t\to\infty}t^4\|u_2(t)\|_2^2
 =\sum_{k\ne0}\int_{\mathbb R}
                \frac{|\widehat\omega_{\mathrm{in}}(k,\zeta)|^2}{k^2}
                       \,\mathrm d\zeta>0 .
 \tag{20.4}
$$
具体地，$t\eta/(k^2+\eta^2)\to-1/k$、$t^2 k/(k^2+\eta^2)\to1/k$，而 (20.3) 的逐频上界给出所需的可积主导，因此可以在积分内取极限。

## 20.3 同一个剪切，也能先把速度放大

如果初始频谱集中在 $\zeta\approx kt_*$，它到 $t_*$ 时会先走向低纵向频率，而不是立刻走远。由 (20.2)，动能对应的平方乘子为 $(k^2+(\zeta-kt)^2)^{-1}$；这个分母在 $t=t_*$ 附近可能比初始小得多。于是速度扰动可以先增大，再进入 (20.3) 的长时间衰减段。这就是这一线性模型里可直接核验的 Orr 瞬态，两件事并不矛盾。

也不应把这个长时间结果看成黏性能量损失：无黏模型的涡量范数一直守恒，$\partial_y\omega$ 还可以随时间增长。真正的耗散需要在方程中加入 $\nu\Delta$，[下一章](21_couette_enhanced_dissipation_and_exact_semigroup.md)将直接比较这种剪切怎样改变黏性时间尺度。关于非线性 Couette 近稳态中何时也能证明类似现象，可参阅 [Bedrossian、Masmoudi 与 Vicol](https://arxiv.org/abs/1408.4754)；本章结论仅是显式线性化模型。

## 习题

<div data-mb-exercise="ch20-ex01">

**20.1　沿特征搬运以后，梯度为何会长。** 对光滑初值从 (20.1) 求 $\partial_y\omega(t)$，并证明若 $\partial_x\omega_{\mathrm{in}},\partial_y\omega_{\mathrm{in}}\in L^2$，则 $t^{-1}\|\partial_y\omega(t)\|_2\to\|\partial_x\omega_{\mathrm{in}}\|_2$。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2　为什么一定要去掉横向平均。** 取任意非零紧支光滑 $v(y)$，用 $u=(v(y),0)$ 构造线性无黏问题中不衰减的速度扰动。写出涡量并检查它的 Fourier 指数 $k$。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3　从动量方程核对短时间动能账。** 用线性动量方程
$$
 \partial_t u+y\partial_xu+(u_2,0)=-\nabla p,\qquad \operatorname{div}u=0
$$
对足够衰减的光滑扰动推导 $\frac{\mathrm d}{\mathrm dt}\frac12\|u\|_2^2=-\int u_1u_2$，并说明这不是一个符号固定的耗散项。

</div>

<div data-mb-exercise="ch20-ex04">

**20.4　让速度在指定时间先变大。** 取 $t_*>2$。设 $k=1$ 的初值频谱在 $|\zeta-t_*|\le1$，另加维持实值的共轭 $k=-1$ 模态。证明 $\|u(t_*)\|_2^2/\|u(0)\|_2^2$ 至少为 $(1+(t_*-1)^2)/2$。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5　两个速度分量谁更快。** 若初值只有 $k=\pm2$ 两个非零模态，并满足 (20.4) 的正则性，使用该式求 $t\|u_1(t)\|_2$ 与 $t^2\|u_2(t)\|_2$ 的极限。

</div>
