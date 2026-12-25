# 第八十七章　连续多重次调和势的 Monge–Ampère 测度

对于连续但不可微的函数，直接把分布意义的复 Hessian 作多次外积并不是合法运算：分布通常不能任意相乘。可行的替代办法是先在小尺度上平滑每个势，计算普通外积，然后证明所得测度的极限不依赖平滑过程。上一章估计出的局部质量上界提供紧性，而本章再用不同势之间的小函数值误差来控制测度的差。这两件事结合起来，就可以在连续多重次调和函数范围内严谨地扩张非线性算子。

## 87.1　一致误差控制测试积分

设 $u_j,v_j$（$1\le j\le n$）均为同一个域 $D\subset\mathbb C^n$ 上的光滑 psh 函数，$\varphi\in C_c^\infty(D)$。记
$$
   M(u_1,\ldots,u_n)=\bigwedge_{j=1}^n\mathcal D u_j.
$$
两个外积之差可逐一换去不同因子写为
$$
 M(u_1,\ldots,u_n)-M(v_1,\ldots,v_n)
            =\sum_{j=1}^n\mathcal D(u_j-v_j)\wedge S_j,
\tag{87.1}
$$
其中 $S_j=\bigwedge_{\ell<j}\mathcal D v_\ell\wedge\bigwedge_{\ell>j}\mathcal D u_\ell$。这是望远镜展开，因为所有因子的总次数为偶数，可以交换。

取紧集 $K=\operatorname{supp}\varphi\subset\operatorname{int}L\Subset D$，令 $B\ge1$ 同时控制所有 $u_j,v_j$ 在 $L$ 上的绝对值。对实测试函数，(86.3) 将第 $j$ 项的积分改写为 $\int_D(u_j-v_j)\mathcal D\varphi\wedge S_j$。由 (86.2) 与 (86.5)，
$$
 \begin{aligned}
 \left|\int_D (u_j-v_j)\mathcal D\varphi\wedge S_j\right|
 &\le C_\varphi\sup_L|u_j-v_j|\int_K\beta\wedge S_j\\
 &\le C_{\varphi,L} B^{n-1}\sup_L|u_j-v_j|.
 \end{aligned}
$$
若 $n=1$，此处 $\int_K\beta$ 就是普通体积型积分，不需要使用 (86.5)。求和得
$$
 \left|\int_D\varphi\,[M(u_1,\ldots,u_n)-M(v_1,\ldots,v_n)]\right|
 \le C_{\varphi,L} B^{n-1}\sum_{j=1}^n\sup_L|u_j-v_j|.
\tag{87.2}
$$
复测试函数分别处理实部与虚部即可，重新合并常数。常数可以依赖 $\varphi$ 的二阶导数，却不需要依赖任何一个势的二阶导数。

## 87.2　局部平滑和测度的定义

**定理 87.1。** 设 $u_1,\ldots,u_n$ 是 $D$ 上有限且连续的 psh 函数。任意一组光滑 psh 逼近若在每个紧集上最终定义且一致收敛于相应的 $u_j$，则混合 Monge–Ampère 测度对紧支撑连续函数的积分存在极限，且不依赖所选逼近。该极限是局部有限的非负 Radon 测度。

**证明。** 第一件事是确认逼近存在。选 $\rho\in C_c^\infty(\mathbb R^{2n})$ 非负，支撑于单位球且积分为 $1$，令 $\rho_\epsilon(w)=\epsilon^{-2n}\rho(w/\epsilon)$。在 $D_\epsilon=\{z:\operatorname{dist}(z,\mathbb C^n\setminus D)>\epsilon\}$ 上定义 $u_j^\epsilon=u_j*\rho_\epsilon$（全空间时取 $D_\epsilon=D$）。卷积为光滑函数。一旦一个解析圆盘连同其闭像包含在 $D_\epsilon$，沿任何平移后的这个圆盘对 $u_j$ 使用次平均不等式，再以非负核积分，即得 $u_j^\epsilon$ 的次平均不等式。因此 $u_j^\epsilon$ 是 psh。局部一致收敛由 $u_j$ 在稍大紧邻域内的一致连续性得到；任意紧集也最终包含在 $D_\epsilon$ 内。

对任意紧支撑光滑测试函数 $\varphi$，固定包含其支撑内部邻域的紧集 $L\Subset D$。当两套逼近的参数都足够小（或序列下标都足够大），$L$ 连同某个固定邻域均位于它们共同定义的域内。局部一致收敛保证统一的 $B$，并且 (87.2) 右侧趋于零。故相应测试积分满足 Cauchy 条件，得到极限 $F(\varphi)$；将两套不同逼近放入同一个估计，又证明极限相同。

$F$ 对光滑实测试函数线性且正。由 (86.5) 对每个紧集上的统一质量界，存在相应常数 $C_K$，使支撑在 $K$ 中的测试函数满足 $|F(\varphi)|\le C_K\|\varphi\|_\infty$。一般紧支撑连续函数可以被支撑在固定稍大紧邻域内的光滑函数一致逼近；利用该邻域的质量上界，$F$ 唯一连续扩张到 $C_c(D)$，仍然线性正。Riesz 表示定理给唯一局部有限非负 Radon 测度代表这个正线性泛函。相同密度逼近与统一质量界又说明原混合测度确实对每个连续紧支撑测试函数弱收敛到此测度。证毕。

定义这个测度为 $M(u_1,\ldots,u_n)$，单个势重复 $n$ 次时简写为 $\mathrm{MA}(u)$。若原势已经光滑，可选常值逼近序列，故与 (84.1) 一致。连续势的混合算子对各因子的加法与非负实数伸缩保持线性，且对因子置换对称；将相同的这些光滑恒等式通过定理取极限便得。

## 87.3　连续势的一致稳定性与边界

(87.2) 同样适用于连续 psh 势：用上述卷积同时平滑两组函数，在略包含 $K$ 的固定 $L$ 内一致收敛，使两端通过极限。具体来说，可选择足够大的共同上界 $B\ge1$，例如比全部原势在 $L$ 上的最大绝对值大 $1$；则充分小的卷积参数都不超过它，右端的误差也收敛到原势在 $L$ 上的统一差。因此若连续 psh 序列 $u_{j,k}$ 局部一致收敛到连续 psh 函数 $u_j$，混合测度先对光滑测试函数收敛，再借统一局部质量界对任意连续紧支撑函数收敛。

要区分三件事：这不是二阶导数逐点或一致收敛的断言，不保证总质量在非紧域或触及域边界的集合上收敛，也没有包含一般不连续的局部有界 psh 函数。上一章的局部估计及本章的一致稳定性仍依赖局部一致有界或一致收敛，不能用于未经额外论证的奇异对数正则化的任意逼近。例如第八十五章在极点给出的 Dirac 质量来自一个明确的径向正则化，不是定理 87.1 的直接推论。

## 习题

<div data-mb-exercise="ch87-ex01">

**练习 87.1。** 对 $n=2$ 直接写出 (87.1) 的两个外积之差，并通过 (86.3) 推导测试积分估计。

</div>

<div data-mb-exercise="ch87-ex02">

**练习 87.2。** 证明若 $h$ 光滑实 pluriharmonic，$u$ 连续 psh，则 $\mathrm{MA}(u+h)=\mathrm{MA}(u)$。注意 $h$ 的符号不受限制。

</div>

<div data-mb-exercise="ch87-ex03">

**练习 87.3。** 在 $\mathbb C^n$ 中设 $u(z)=|z_1|$。用光滑逼近 $u_\epsilon=(|z_1|^2+\epsilon)^{1/2}$ 证明 $u$ 的 Monge–Ampère 测度在 $n\ge2$ 时恒为零。须验证逼近的多重次调和性和局部一致收敛。

</div>

<div data-mb-exercise="ch87-ex04">

**练习 87.4。** 对连续 psh 势 $u,v$，证明
$$
 \mathrm{MA}(u+v)=\sum_{j=0}^n\binom{n}{j}
                         M(\underbrace{u,\ldots,u}_{j},
                              \underbrace{v,\ldots,v}_{n-j}).
$$
从中推出测度序 $\mathrm{MA}(u+v)\ge\mathrm{MA}(u)+\mathrm{MA}(v)$。

</div>

<div data-mb-exercise="ch87-ex05">

**练习 87.5。** 设 $D=\Delta$，$u_k(z)=|z|^{2k}/k$，$k\ge1$。证明 $u_k$ 光滑 psh、在 $\overline\Delta$ 上一致收敛到零，且 $\int_\Delta\mathrm{MA}(u_k)=1$，从而解释本章弱收敛为何不保证全域质量收敛。

</div>

[本章习题解答](SOLUTIONS.md#第八十七章)
