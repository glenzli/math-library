# 第三十五章　支撑函数几乎相同，生成方向测度能差多大：余弦变换的弱反演稳定性与二阶频率损失

上一章在二维得到了偶生成测度的精确反演公式 $\nu=\frac14(R_{-\pi/2})_\#(h''+h)$。但反演含二阶导数，直接对带误差的支撑函数求导可能严重放大高频差异。本章建立适合连续测度的稳定性概念：支撑函数一致收敛等价于对径偶生成测度的弱收敛，并在概率测度归一化下给出带 Lipschitz 测试的平方根误差界。最后通过明确的正测度高频扰动说明这个指数一般不能改善。

## 35.1　支撑函数一致收敛与弱测度收敛

依旧令 $\mathbb T$ 为角度模 $2\pi$ 的圆周，$k(\theta)=|\cos\theta|$，对有限正对径偶测度 $\nu$ 记

$$
 h_\nu(\theta)=\int k(\theta-\varphi)\,d\nu(\varphi).
$$

因 $k$ 为一 Lipschitz 函数（取圆周最短角距离），$h_\nu$ 的 Lipschitz 常数不超过 $\nu(\mathbb T)$。其总质量还有精确的支撑函数积分表达：

$$
 \int_0^{2\pi}h_\nu(\theta)\,d\theta=4\nu(\mathbb T).
 \tag{35.1}
$$

由 Tonelli 交换积分及 $k$ 的全圈积分为四即得。因此在支撑函数一致收敛时，生成测度的总质量也必收敛；这对从光滑测试推广至连续测试至关重要。

**定理 35.1（正偶测度的弱反演连续性）。** 设 $\nu_j,\nu$ 为有限正对径偶测度，$h_j=h_{\nu_j},h=h_\nu$。以下两条等价：

1. $h_j\to h$ 在圆周上一致收敛；
2. $\nu_j\to\nu$ 弱收敛，即 $\int f\,d\nu_j\to\int f\,d\nu$ 对每个连续实函数 $f$ 成立。

**证明。** 先假定一。由 (35.1) 知 $\nu_j(\mathbb T)$ 有一致上界。对任意光滑周期函数 $\phi$，令 $\psi(\theta)=\phi(\theta-\pi/2)$。由反演 (34.6)，

$$
 \int \phi(\varphi)\,d(\nu_j-\nu)(\varphi)
       =\frac14\int_0^{2\pi}(h_j-h)(\theta)
                   (\psi''(\theta)+\psi(\theta))\,d\theta .
 \tag{35.2}
$$

有

$$
 \left|\int\phi\,d(\nu_j-\nu)\right|
 \le\frac{\|h_j-h\|_\infty}{4}
                    \int_0^{2\pi}|\phi''+\phi|\,d\theta
 \longrightarrow0 .
 \tag{35.3}
$$

给定任意连续 $f$，可在圆周上一致地以光滑函数 $\phi$ 逼近。由于两测度总质量有统一上界，$\int(f-\phi)\,d(\nu_j-\nu)$ 的绝对值被统一控制为常数乘 $\|f-\phi\|_\infty$。先固定逼近函数并令 $j\to\infty$，再缩小逼近误差，得弱收敛。

反过来假定二。取测试函数一得 $\nu_j(\mathbb T)\to\nu(\mathbb T)$，故总质量有界。对每个固定 $\theta$，$\varphi\mapsto k(\theta-\varphi)$ 连续，弱收敛给 $h_j(\theta)\to h(\theta)$。这些函数的 Lipschitz 常数又有一致上界，所以对任意小的 $\eta>0$，选择有限个圆周网格点使每个角度距某网格点至多 $\eta$。在有限点上收敛一致，其他点的误差最多增加 $(\sup_j\nu_j(\mathbb T)+\nu(\mathbb T))\eta$。令 $j$ 增大并让 $\eta\downarrow0$ 得一致收敛。证毕。

这里的反演连续性发生在弱测度拓扑，而不是测度密度的某个强范数。若不把生成测度偶化，支撑函数无法区分正向与反向的质量分配，就不可能得到同样的反向唯一性和连续性结论。

## 35.2　频率分解准确显示反演损失两个导数

定义函数及测度的 Fourier 系数分别为

$$
 \widehat f(m)=\frac1{2\pi}\int_0^{2\pi}f(\theta)e^{-im\theta}\,d\theta,
 \qquad
 \widehat\nu(m)=\int e^{-im\varphi}\,d\nu(\varphi),
              \quad m\in\mathbb Z.
$$

测度系数这里不另除 $2\pi$。因为 $\nu$ 对径偶，它的奇数频率系数全为零：推前平移 $\pi$ 后系数乘 $(-1)^m$，而测度不变。同理 $h_\nu$ 的奇数频率系数也全零。

从 (34.5)（对径偶时 $h''+h=4(R_{\pi/2})_\#\nu$）取第 $m$ 个分布 Fourier 系数，得到

$$
 (1-m^2)\widehat h(m)
             =\frac2\pi e^{-im\pi/2}\widehat\nu(m).
 \tag{35.4}
$$

对偶频率 $m=2\ell$，其中 $1-4\ell^2$ 均不为零，所以

$$
 \widehat h(2\ell)=c_{2\ell}\widehat\nu(2\ell),
 \qquad c_{2\ell}=\frac2\pi\frac{(-1)^\ell}{1-4\ell^2}.
 \tag{35.5}
$$

这也可由卷积直接处理：$c_{2\ell}$ 正是 $|\cos|$ 的该 Fourier 系数，只需将积分交换并平移变量。特别常数频率 $c_0=2/\pi$，与 (35.1) 一致。高频时 $|c_{2\ell}|=2/[\pi(4\ell^2-1)]$，所以支撑函数中的高频振幅比生成测度相应频率缩小到二阶倒数的量级，反演需要乘上二次增长因子。

**推论 35.2（有限频率的恢复误差）。** 对两个有限正对径偶测度 $\mu,\nu$，若 $\|h_\mu-h_\nu\|_\infty\le\delta$，则对任何整数 $\ell$，

$$
 |\widehat\mu(2\ell)-\widehat\nu(2\ell)|
       \le\frac{\pi}{2}|1-4\ell^2|\delta.
 \tag{35.6}
$$

**证明。** 由函数 Fourier 系数的规范化定义，每个频率的支撑函数系数差绝对值至多 $\|h_\mu-h_\nu\|_\infty\le\delta$，对式 (35.5) 两侧取差并除以非零 $c_{2\ell}$ 即得。证毕。

因此当只需要固定的有限个频率时，可以根据噪声精度确定恢复误差上界。然而随着 $\ell$ 增大，以上误差界二次放大，不能把所有频率的恢复都当作同一个稳定问题。

## 35.3　Lipschitz 测试下的定量弱反演

在本节起，假设 $\mu,\nu$ 是对径偶概率测度（总质量均为一），并记

$$
 \delta=\|h_\mu-h_\nu\|_\infty\in[0,1],
$$

因为两者的支撑函数均介于零和一。定义有界 Lipschitz 测试距离

$$
 d_{\rm BL}(\mu,\nu)
 =\sup_{\|f\|_\infty\le1,\ \operatorname{Lip}(f)\le1}
                      \left|\int f\,d(\mu-\nu)\right|,
 \tag{35.7}
$$

其中 $f$ 为实函数，Lipschitz 常数使用圆周最短角距离。这个量测量有限分辨率意义下的方向测度差异；它不是全变差范数。

选取一个光滑非负实线函数 $\rho$，支撑在 $[-1,1]$ 中且 $\int_{\mathbb R}\rho(s)ds=1$。记 $C_\rho=\int|\rho'(s)|ds<\infty$。对于 $0<\eta\le1<\pi$，将 $\rho_\eta(s)=\eta^{-1}\rho(s/\eta)$ 以周期方式扩成圆周卷积核。对满足 (35.7) 约束的 $f$，定义 $f_\eta=f*\rho_\eta$（角长度积分）。

**引理 35.3（光滑近似的两个导数估计）。** 有

$$
 \|f_\eta-f\|_\infty\le\eta,\qquad
 \|f_\eta\|_\infty\le1,\qquad
 \|f_\eta''\|_\infty\le C_\rho/\eta.
 \tag{35.8}
$$

**证明。** 核非负、积分一，且只在最短角距离不超过 $\eta$ 的小弧上取值，Lipschitz 条件给 $|f(\theta-s)-f(\theta)|\le\eta$，积分得第一式；非负平均给第二式。周期 Lipschitz 函数在实线周期延拓后绝对连续于每个有界区间，弱导数存在且逐点几乎处处的绝对值至多一。因此可将卷积的其中一个导数放到 $f$ 上，得到 $f_\eta''=f'*\rho_\eta'$；这里可先在弱导数意义积分分部，再由右端的光滑性把它解释为普通导数。由 $\|f'\|_\infty\le1$ 及 $\|\rho_\eta'\|_1=C_\rho/\eta$，得到第三式。证毕。

**定理 35.4（平方根型反演稳定性）。** 上述概率归一化下，

$$
 d_{\rm BL}(\mu,\nu)
 \le \left(2+\frac{\pi}{2}(C_\rho+1)\right)\sqrt\delta.
 \tag{35.9}
$$

**证明。** 若 $\delta=0$，由定理34.2 唯一性 $\mu=\nu$，结论显然。设 $0<\delta\le1$。对于任何 (35.7) 中的测试函数，

$$
 \begin{aligned}
 \left|\int f\,d(\mu-\nu)\right|
 &\le \left|\int(f-f_\eta)\,d(\mu-\nu)\right|
         +\left|\int f_\eta\,d(\mu-\nu)\right|\\
 &\le 2\eta + \frac\delta4\int_0^{2\pi}
                                 |f_\eta''+f_\eta|\,d\theta\\
 &\le 2\eta+\frac\pi2\delta(1+C_\rho/\eta).
 \end{aligned}
$$

这里第一项用了两测度各质量一和 (35.8)，第二项用了 (35.3) 的定量表达（它对任意两偶测度均成立；角平移不改变 $L^1$ 范数），最后用了两项的统一范数界。取 $\eta=\sqrt\delta\le1$，再用 $\delta\le\sqrt\delta$，得到 (35.9)。右端不依赖测试函数，故对它们取上确界即证。证毕。

这是通过平衡两项误差得到的指数：平滑尺度过大，测试函数被改变过多（$2\eta$）；尺度过小，反演中的二阶微分会造成过大的高频误差（$\delta/\eta$）。对于概率归一化之外的测度，可在第一项保留总质量的和；本章采用概率形式以明确常数及误差无量纲化。

## 35.4　高频正测度说明平方根指数不可改进

取固定 $0<\epsilon<1$，对正整数 $\ell$ 定义两种圆周概率测度

$$
 d\mu_\ell(\varphi)=\frac{1+\epsilon\cos(2\ell\varphi)}{2\pi}\,d\varphi,
 \qquad
 d\nu_\ell(\varphi)=\frac{1-\epsilon\cos(2\ell\varphi)}{2\pi}\,d\varphi .
 \tag{35.10}
$$

它们的密度均严格正，因为 $1-\epsilon>0$；积分一，且对径偶。其差的非零 Fourier 系数只在 $\pm2\ell$ 两个频率，每个系数等于 $\epsilon$。由 (35.5) 及连续函数 Fourier 系数的唯一性，

$$
 h_{\mu_\ell}(\theta)-h_{\nu_\ell}(\theta)
       =2\epsilon c_{2\ell}\cos(2\ell\theta),\qquad
 \delta_\ell=\frac{4\epsilon}{\pi(4\ell^2-1)} .
 \tag{35.11}
$$

这两个凸体的支撑函数一致差趋零，但测度密度的 $L^1$ 差却为

$$
 \int_0^{2\pi}\left|
     \frac{2\epsilon\cos(2\ell\varphi)}{2\pi}\right|\,d\varphi
             =\frac{4\epsilon}{\pi},
 \tag{35.12}
$$

与 $\ell$ 无关，因为任何正整数频率的 $|\cos|$ 在全圈长度积分为四。若使用概率测度全变差距离的 $\sup_E|\mu(E)-\nu(E)|$ 约定，则它是这里 $L^1$ 密度差的一半，也同样不趋零。

更重要的是，令测试函数

$$
 f_\ell(\varphi)=\frac1{2\ell}\cos(2\ell\varphi).
$$

其绝对值不超过一、导数绝对值不超过一，故符合 (35.7)。与差测度直接积分，

$$
 d_{\rm BL}(\mu_\ell,\nu_\ell)
 \ge\left|\int f_\ell\,d(\mu_\ell-\nu_\ell)\right|
 =\frac{\epsilon}{2\ell},
 \tag{35.13}
$$

使用 $\int_0^{2\pi}\cos^2(2\ell\varphi)d\varphi=\pi$。

**推论 35.5（指数的最优性）。** 在全部对径偶概率测度上，不存在只依赖固定指数 $\beta>1/2$ 的有限统一常数 $C$，使

$$
 d_{\rm BL}(\mu,\nu)\le C\|h_\mu-h_\nu\|_\infty^\beta
$$

对所有 $\mu,\nu$ 成立。

**证明。** 若有此常数，应用于 (35.10)，由 (35.11)、(35.13) 得

$$
 \frac{\epsilon}{2\ell}
      \le C\left(\frac{4\epsilon}{\pi(4\ell^2-1)}\right)^\beta .
$$

因为 $\epsilon$ 固定严格正，将左端除以右侧不含 $C$ 的幂次项，比例随 $\ell\to\infty$ 按 $\ell^{2\beta-1}$ 的量级增长并趋无穷（$2\beta-1>0$），与统一有限常数 $C$ 矛盾。因此指数 $1/2$ 一般不可改善。证毕。

这也展示了弱测度连续性与强密度反演的不连续性完全相容：在越来越细的尺度上，正负振荡能相互消去，使任意固定连续测试的积分差趋零；支撑函数中的这种相互消去进一步受到二阶平滑，高频信息被压得更小。因而可以稳定得到弱方向分布，却不应据支撑函数只有微小误差便断言两份生成方向密度在细尺度上已经接近。

**小结。** 二维生成测度的精确反演含两个导数，导致高频振幅衰减如频率平方的倒数。支撑函数一致收敛对应正偶测度弱收敛；概率情形的 Lipschitz 测试误差有平方根上界，而且正测度高频对比证明这一指数在一般情形最优。

## 习题

<div data-mb-exercise="ch35-ex01">

若 $\nu$ 为任意有限正对径偶测度，且支撑函数均值 $(2\pi)^{-1}\int_0^{2\pi}h_\nu(\theta)\,d\theta$ 等于一，求 $\nu$ 的总质量。

</div>

<div data-mb-exercise="ch35-ex02">

用 (35.5) 分别计算 $c_0,c_2,c_4,c_6$。若支撑函数一致观测误差至多 $\delta=10^{-3}$，由 (35.6) 给偶生成测度的第六频率系数误差上界。

</div>

<div data-mb-exercise="ch35-ex03">

对 $\epsilon=1/2,\ell=2$ 的测度对 (35.10)，求 $\delta_\ell$、密度 $L^1$ 差与测试函数 (35.13) 所给的有界 Lipschitz 距离下界。

</div>

<div data-mb-exercise="ch35-ex04">

假设 $\mu,\nu$ 是对径偶概率测度，$\delta=1/100$。在定理35.4的证明中选平滑尺度 $\eta=1/10$，写出对任意允许测试函数的误差上界（保留 $C_\rho$）。与选择 $\eta=\delta$ 的同一估计对比，指出哪一项变大。

</div>

<div data-mb-exercise="ch35-ex05">

对测试函数 $f(\varphi)=\cos(2m\varphi)$，$m\ge1$，直接从 (35.3) 获得一个含 $m$ 的定量积分误差上界。解释这一结果为何与 Fourier 频率恢复的二阶损失一致。

</div>
