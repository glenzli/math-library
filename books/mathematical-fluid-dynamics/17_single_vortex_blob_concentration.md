# 第十七章　自己转得很快的涡团，为什么仍能跟着一条中心轨道走

纸上一个小圆可以画成一个点，流体里却不能只说涡团半径很小：当同一份环量压进更小的面积，自身诱发速度未必小。要证明涡团仍集中在一条轨道附近，可以不估它内部每个粒子的速度，转而计算整个涡团到那条轨道的平均平方距离。真正使强自旋从计算中消失的，是核的反对称性和切向性，不是低速近似。

## 17.1　单个同号涡团与一个外场轨道

沿用[上一章](16_planar_point_vortices_and_conserved_quantities.md)的平面 Biot–Savart 核 $K$。在固定时窗 $[0,T]$ 内，设涡量 $\omega$ 是光滑、空间紧支撑的解，所有时刻的支撑包含在一个固定有界集。令 $F(t,x)$ 是给定的光滑无散外场，空间 Lipschitz 常数不超过 $L$，并假定
$$
 \partial_t\omega+\nabla\cdot[(F+K*\omega)\omega]=0 .
$$
积分给出总环量 $\Gamma=\int_{\mathbb R^2}\omega\,dx$ 不变。设初值同号且不为零；输运保符号，所以 $\mu_t(dx)=\omega(t,x)\,dx/\Gamma$ 是概率测度，不论 $\Gamma$ 是正是负。以下只假定这样的解已给出，并不补证它的存在。给定 $z_0$，令 $z$ 由 $\dot z=F(t,z)$、$z(0)=z_0$ 决定，只让外场驱动这个比较点。

**定理 17.1（单个涡团的均方集中）。** 设
$$
 I_z(t)=\int |x-z(t)|^2\,d\mu_t(x).
$$
则 $I_z(t)\le e^{2Lt}I_z(0)$。对任意 Lipschitz 测试函数 $\varphi$ 及 $r>0$，
$$
 \left|\int\varphi\,d\mu_t-\varphi(z(t))\right|
 \le \operatorname{Lip}(\varphi)e^{Lt}\sqrt{I_z(0)},\qquad
 \mu_t\{|x-z(t)|\ge r\}\le \frac{e^{2Lt}I_z(0)}{r^2}.
\tag{17.1}
$$

**证明。** 用连续性方程对 $I_z$ 求导，应用空间分部积分，得到
$$
 \dot I_z
 =2\int(x-z)\cdot(F(t,x)-F(t,z))\,d\mu_t(x)
   +2\Gamma\iint(x-z)\cdot K(x-y)\,d\mu_t(x)d\mu_t(y).
$$
可先把二次测试函数乘以在整份支撑上恒等于一的截断。由于密度有界且支撑紧，$|x-y|^{-1}$ 在双积分里可积。交换 $x,y$，第二项等于 $\Gamma\iint(x-y)\cdot K(x-y)\,d\mu_t(x)d\mu_t(y)=0$。第一项至多为 $2LI_z$，故用积分因子得所求均方界。第一次应用 Cauchy–Schwarz 估计距离的一阶矩，第二次用 $r^2$ 乘以远区质量不超过 $I_z$，得到两个 (17.1) 界。

特别地，初始支撑若在 $z_0$ 的 $\epsilon$ 邻域中，那么在整个固定时窗上，归一化涡量对 Lipschitz 测试的误差至多为 $\operatorname{Lip}(\varphi)e^{LT}\epsilon$。没有使用随 $\epsilon$ 一致的涡量密度上界；也没有证明支撑中每个粒子都留在小球内。把几个涡团同时代入不能自动获得多点涡极限，因为其余涡团所产生的“外场”未必有一个与尺度无关的全局 Lipschitz 常数。

## 17.2　涡团质心也没有自身速度项

定义 $b(t)=\int x\,d\mu_t(x)$，并记中心矩 $I_b(t)=\int|x-b(t)|^2\,d\mu_t(x)$。

**命题 17.2（质心与外场平均）。** 有 $\dot b(t)=\int F(t,x)\,d\mu_t(x)$ 及 $I_b(t)\le e^{2Lt}I_b(0)$。相对于点评价，质心速度误差满足
$$
 |\dot b-F(t,b)|\le L\sqrt{I_b(t)} .
\tag{17.2}
$$
若 $F(t,x)=A(t)x+c(t)$，误差恰为零。

**证明。** 对 $b$ 求导，自诱发速度的平均为 $\Gamma\iint K(x-y)\,d\mu_t(x)d\mu_t(y)=0$，因为交换变量会翻转符号。对 $I_b$ 求导，含 $\dot b$ 的项积分为零，因为 $\int(x-b)\,d\mu_t(x)=0$；也可在剩余外场项中扣掉常向量 $F(t,b)$。自诱发项再按定理 17.1 的计算抵消，得到同一个微分不等式。最后把 $F(t,b)$ 送入平均，并用 Lipschitz 界及 Cauchy–Schwarz，得 (17.2)。仿射场与取平均可交换，因此给出精确质心方程。平行轴恒等式 $I_z=I_b+|b-z|^2$ 则表明这两个均方量分别记录了涡团的展宽与中心偏移。

**例 17.3（大角速度不一定带来展宽）。** 对没有外场的同号圆对称涡量 $\omega=\Gamma f(|x|)$，自诱发速度只有切向分量。绕任一半径 $r$ 的圆做环量积分，得到切向速率
$$
 u_\theta(r)=\frac{\Gamma}{2\pi r}\int_{|x|\le r} f(|x|)\,dx .
$$
方向随 $\Gamma$ 的符号。这里每个 $K(x-y)$ 在该圆上的线积分为 $1$ 或 $0$，取决于 $y$ 在圆内还是圆外；积分后得到上式。核的旋转对称和对反射的反变性排除径向速度，所以这些涡量密度本身保持静止。将同一圆对称轮廓的长度缩到 $\epsilon$，同时密度乘上 $\epsilon^{-2}$ 保持环量，在相同比例的半径处，线速度放大到原有的 $\epsilon^{-1}$ 倍，角速度放大到 $\epsilon^{-2}$ 倍，中心矩却仍不漂移。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 对任意光滑紧支撑的同号密度，证明它的自诱发流对 $\frac d{dt}\int\varphi\,d\mu_t$ 的贡献可以写成系数 $\Gamma/2$ 乘以含梯度差的双积分。用二阶导数界估计整个自诱发项（不要用 $\|K*\mu_t\|_\infty$）。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 若 $F(t,x)=c(t)+a(t)Jx$ 且 $z$ 沿该外场解常微分方程，证明 $I_z$ 和 $I_b$ 不只受指数界约束，而是精确不变。质心如何演化？

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 若 $I_z(0)\le\epsilon^2$、$0<\epsilon<1$，在固定时窗上估计距离 $z(t)$ 至少 $\sqrt{\epsilon}$ 的质量。还能得到支撑完全落在该半径内吗？用一个无外场的同号初始密度构造反例。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 令 $f_\epsilon(r)=3(1-r^2/\epsilon^2)^2/(\pi\epsilon^2)$（$r\le\epsilon$），球外为零。检验总质量，求半径 $r$ 内的质量、中心矩和 $r=\epsilon$ 处的切向速度。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 证明不能仅凭带符号的“总质量为一，关于原点的二阶矩趋零”就推出弱集中。提示：把质量 $1,1,-4,-4,7$ 分别放在 $2e_1,-2e_1,e_1,-e_1,0$ 附近的同形窄圆形隆起上。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
