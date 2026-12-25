# 第五十一章　固定一个中心只量别人到它的距离，什么时候仍得到平方可积的距离密度

第四十九章讨论将任意两点的差向量只记其长度，所得距离测度何时有平方可积密度。现在固定一个中心（称为 pin），只让源点变化。这个问题不能仅由两点平均距离密度的有限性自动推出。本章使用上一章 Fourier 局部化的想法，先给频带受限函数在 Frostman 测度上的迹估计，再由球面 Fourier 衰减和逐层积分推出固定中心距离的平方可积判据及例外中心的维数界。

## 51.1 固定中心距离测度

设 $d\ge2$，$\mu$ 与 $\nu$ 为 $\mathbb R^d$ 上紧支撑非零有限正测度，分别满足 $s$ 阶和 $t$ 阶 Frostman 上界（均在半径不超过一时，$0<s,t\le d$）。对每个 $x$，定义距离测度

$$
 \mathcal D_x=(y\mapsto |x-y|)_*\mu .
$$

若源测度 $\mu$ 支撑于紧集 $E$，则 $\mathcal D_x$ 支撑于固定中心的距离集 $\{|x-y|:y\in E\}$。其总质量为 $\mu(\mathbb R^d)$，若 $\mu$ 具有正的 Frostman 指数就没有原子，所以 $\mathcal D_x(\{0\})=\mu(\{x\})=0$。目标是证明对 $\nu$ 几乎每个中心，$\mathcal D_x$ 在正半轴局部具有 $L^2$ 密度。

## 51.2 频带受限函数的 Frostman 迹不等式

**引理 51.1。** 若 $R\ge1$，函数 $f\in L^2(\mathbb R^d)$ 的 Fourier 变换支撑于 $|\xi|\le C_0R$，则取其连续频带受限代表时，

$$
 \boxed{\int |f(x)|^2\,d\nu(x)
                      \le C R^{d-t}\|f\|_{L^2(dx)}^2.}
 \tag{51.1}
$$

**证明。** 选 Schwartz 函数 $\psi$，其 Fourier 变换是光滑紧支撑函数且在 $|\xi|\le C_0$ 处恒为一，令 $\psi_R(x)=R^d\psi(Rx)$。则 $f=f*\psi_R$ 在 $L^2$ 中成立，右侧也给连续代表（Cauchy 不等式及核平移的 $L^2$ 连续性）。对卷积用加权 Cauchy，

$$
 |f(x)|^2\le\|\psi\|_{L^1(dx)}
             \int|f(y)|^2|\psi_R(x-y)|\,dy.
$$

固定 $y$，按 $|x-y|\le R^{-1}$ 与二进环分解，使用 $\psi_R$ 快速衰减及 $\nu$ 的 Frostman 球质量，得

$$
 \int|\psi_R(x-y)|\,d\nu(x)
      \le C R^{d-t}\sum_{j\ge0}2^{jt}(1+2^j)^{-N}
      \le C'R^{d-t}
$$

（选择 $N>t$ 并把内球项并入常数；半径大于一时同样由总质量给统一 Frostman 形式上界）。再对 $y$ 积分即得 (51.1)。证毕。

这是一个带尺度损失的迹估计。它并不主张一般 $L^2$ 函数在任意零 Lebesgue 体积的支撑上都有自然代表；关键在于频带限制与卷积再现公式。

## 51.3 球面平均的高频衰减

令 $\sigma_r$ 为半径 $r>0$ 的球面归一面积概率测度。对任意固定 $0<\varepsilon<M<\infty$，有

$$
 |\widehat{\sigma_r}(\xi)|\le C_{\varepsilon,M}(1+|\xi|)^{-(d-1)/2},
                                 \qquad r\in[\varepsilon,M].
 \tag{51.2}
$$

这里采用光滑振荡积分的标准非退化驻相估计。具体地，$\widehat{\sigma_r}(\xi)$ 可写为单位球面上 $e^{-2\pi i r|\xi|\theta\cdot e}$ 的积分，$e=\xi/|\xi|$。相位在 $\theta=\pm e$ 各有一个驻点，切方向 Hessian 是正或负单位矩阵，在其它部分梯度非零。用球面旋转消掉 $e$ 的方向，一致的光滑分割使驻点邻域由 $(d-1)$ 维非退化驻相上界 $C(r|\xi|)^{-(d-1)/2}$ 控制，而其它部分由重复分部积分任意快衰减；$r\in[\varepsilon,M]$ 保证常数一致。小频率用概率测度总质量界一即可。

对源测度取 Fourier 二进分解。选择 $\widehat\phi$ 光滑紧支撑、在单位球上为一，令 $P_{\le j}\mu=\phi_j*\mu,\ \phi_j(x)=2^{jd}\phi(2^jx)$，$j\ge0$。低频 $\mu_0=P_{\le0}\mu$，高频 $\mu_j=P_{\le j}\mu-P_{\le j-1}\mu$（$j\ge1$）。高频 Fourier 变换支撑于 $2^{j-1}\le|\xi|\le C_0 2^j$，由 Plancherel 及 (50.2)，

$$
 \|\mu_j\|_{L^2(dx)}^2\le C 2^{j(d-s)}.
 \tag{51.3}
$$

每个分量是光滑函数（紧支撑测度卷积 Schwartz 核）。球面卷积不改变频率支撑。于是对 $j\ge1$，由 (51.2)、(51.3) 和 Plancherel，

$$
 \|\sigma_r*\mu_j\|_{L^2(dx)}
       \le C_{\varepsilon,M} 2^{-j(d-1)/2} 2^{j(d-s)/2}.
$$

把 (51.1) 应用于 $f=\sigma_r*\mu_j$，得到

$$
 \boxed{\|\sigma_r*\mu_j\|_{L^2(d\nu)}
             \le C_{\varepsilon,M}2^{j(d+1-s-t)/2}.}
 \tag{51.4}
$$

指数中的 $d+1-s-t$ 正是三份尺度的和：球面 Fourier 衰减、源测度频域积分以及固定中心迹损失。

## 51.4 从逐频估计得到真正的距离密度

**定理 51.1（固定中心距离局部 L² 判据）。** 若 $s+t>d+1$，则对 $\nu$ 几乎每个 $x$，距离测度 $\mathcal D_x$ 绝对连续，在每个紧区间 $[\varepsilon,M]\subset(0,\infty)$ 上具有 $L^2$ 密度。

**证明。** 对一个固定正半轴紧区间，根据 (51.4) 的几何级数可和性，加上低频项的有限 $L^2$ 界，级数

$$
 \kappa(x,r)=|S^{d-1}|\,r^{d-1}
                     \sum_{j\ge0}(\sigma_r*\mu_j)(x)
 \tag{51.5}
$$

在 $L^2(d\nu(x)\,dr)$ 上收敛，因为 $r$ 有界、区间长度有限且各项的 $L^2$ 范数可和。其中 $|S^{d-1}|$ 是单位球面面积。

还须验证所得极限确为距离测度的密度，不能只把频域级数形式称作密度。对任意 $N$，有限部分和 $\sum_{j=0}^N\mu_j=P_{\le N}\mu$，为光滑的、可能带符号的 Lebesgue 密度。以 $x$ 为中心使用极坐标积分，它的距离推前测度在 $r>0$ 上的密度正好是 (51.5) 的有限部分和。具体对任意连续 $\zeta(x)$（只需在 $\operatorname{supp}\nu$ 上有界）及连续 $\alpha(r)$ 具有支撑于 $(\varepsilon,M)$ 内，极坐标公式给

$$
 \begin{aligned}
 &\int \zeta(x)\int\alpha(r)
         |S^{d-1}|r^{d-1}(\sigma_r*P_{\le N}\mu)(x)\,dr\,d\nu(x)\\
 &=\int \int \zeta(x)\alpha(|x-y|)\,d\nu(x)
                              (P_{\le N}\mu)(y)\,dy .
 \end{aligned}
$$

右侧关于 $y$ 的整块测试函数连续且紧支撑，这是因为 $\alpha$ 与 $\nu$ 的支撑紧。$P_{\le N}\mu$ 是归一 Schwartz 近似恒等元卷积，故以连续紧支撑函数测试时弱趋 $\mu$（不要求核为正，绝对可积并积分一即可）。左侧由已证 $L^2$ 收敛趋 $\int\zeta(x)\int\alpha(r)\kappa(x,r)dr\,d\nu$。所以

$$
 \int \zeta(x)\left(\int\alpha(r)\kappa(x,r)dr
                       -\int\alpha(r)\,d\mathcal D_x(r)\right)d\nu=0 .
$$

对每个 $\alpha$，因连续 $\zeta$ 在紧支撑测度的测试中分离 $L^1$ 函数，括号对 $\nu$ 几乎处处为零。再取 $(\varepsilon,M)$ 的可数连续紧支撑测试稠密族；由 $\kappa(x,\cdot)$ 几乎处处 L² 从而在该有限区间 L¹，及 $\mathcal D_x$ 有限，可以同时验证所有测试函数，得 $d\mathcal D_x=\kappa(x,r)\,dr$ 在该开区间内成立。选择可数区间穷尽正半轴，并用 $\mathcal D_x(\{0\})=0$，得全半轴的绝对连续性和各远离零区间的局部 L² 性。证毕。

这里只获得局部 L² 控制，因为 (51.2) 的常数依赖远离零的半径界；我们没有从它直接推断整个半轴（包括零）上的 L² 范数统一有界。

## 51.5 例外中心的维数及同集固定中心结论

设 $E\subset\mathbb R^d$ 为紧集，$D=\dim_H E>1$，记坏中心集合

$$
 B_E=\{x:\mathcal L^1(\{|x-y|:y\in E\})=0\}.
$$

对任意 $1<s<D$，Frostman 引理给支撑于 $E$ 的非零 $s$ 阶测度 $\mu$。若 $B_E$ 的维数大于 $d+1-s$，从其中取一个紧支撑的非零 $t$ 阶 Frostman 测度 $\nu$，其中 $t>d+1-s$。这里可用 Frostman 引理的 Borel 版：距离集随中心变化在 Hausdorff 距离下至多按中心距离改变，紧实数集长度作为 Hausdorff 拓扑下的函数上半连续（可用开集外近似证明），所以零长度条件为 Borel；若坏集合无界，先在某个有界球内得到同样的维数超越，再取紧支撑版本。由定理 51.1 对 $\nu$ 几乎处处固定中心有非零绝对连续距离测度，不能支撑于零长度集，矛盾。因此令 $s\uparrow D$，

$$
 \boxed{\dim_H B_E\le d+1-D.}
 \tag{51.6}
$$

特别地若 $D>(d+1)/2$，该上界小于 $D$，因此同一个 $E$ 内有固定中心距离集正长度；更强地，对任意支撑在 $E$ 的 Frostman 源和中心测度，若可选指数 $s,t$ 均大于 $(d+1)/2$，就满足定理 51.1。这里没有达到 Falconer 距离问题的一般猜想阈值 $d/2$；它是由基础球面衰减和 Frostman 迹估计得到的严格充分条件，也不包括 $s+t=d+1$ 的临界端点。

## 习题

<div data-mb-exercise="ch51-ex01">

**练习 51.1。** 在二维，若源和中心测度的 Frostman 指数均为 $8/5$，求 (51.4) 的二进指数并判断级数是否可和。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2。** 三维紧集 $E$ 的 Hausdorff 维数为 $9/4$，求 (51.6) 的坏中心维数上界。说明为何同一个 $E$ 中可找到好中心。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3。** 当中心测度 $\nu$ 为有界区域上的 Lebesgue 测度时取 $t=d$，证明本章方法对源指数 $s>1$ 已能给出几乎每个该区域中心的距离密度结论。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4。** 在 $d=2$ 且 $s=t=3/2$ 时逐频界为何不够求和？又为什么不能只用第四十九章的两点距离平均密度有限性断言一般固定中心的密度也有限？

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5。** 设 $\mu$ 有正 Frostman 指数，证明 $\mathcal D_x(\{0\})=0$；解释为何局部于正半轴的绝对连续性于是推出整个距离测度绝对连续，但不自动推出全半轴的 L² 密度。

</div>

[查看本章题解](SOLUTIONS.md#第五十一章)
