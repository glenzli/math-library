# 第一百一十章　AL 空间的 Dunford–Pettis 性质与非紧弱紧算子

第109章证明 $C(K)$ 的 DP 性质，所用方法是弱零测度列的一致积分估计。对于有限测度的 $L^1$，则可利用 $L^\infty$ 的 AM 空间表示，将对偶弱零序列的收敛转化为连续函数上的逐点收敛。结合弱零原序列的一致可积性，可建立双弱零配对判据。通过第104章的直和表示，该结论可以推广至任意 AL 空间，并考察弱紧与紧算子的严格区别。

## 110.1 有限测度 L∞ 的弱零对偶测试

设 $(\Omega,\mathcal A,\mu)$ 为有限测度空间，$\mu(\Omega)>0$。对实 $L^\infty(\mu)$，恒一函数为序单位，序单位范数恰是本质上确界范数。它是 AM 空间，因为对非负 $u,v$，$\|u\vee v\|_\infty=\max(\|u\|_\infty,\|v\|_\infty)$。由第102章 Kakutani 序单位表示，存在非空紧 Hausdorff 空间 $K$ 和等距格同构

$$
J:L^\infty(\mu)\longrightarrow C(K;\mathbb R),\qquad J\mathbf1=\mathbf1.
$$

所得 $K$ 与原测度空间应予区分，一般不能把其中的点评价直接识别成对原函数代表取值。可将积分泛函 $\Lambda(g)=\int g\,d\mu$ 经同构转移至 $C(K)$：$\Lambda J^{-1}$ 连续、非负函数上非负。由 Riesz 表示定理，存在有限正则正 Borel 测度 $\sigma$，使

$$
\int_\Omega g\,d\mu=\int_K Jg\,d\sigma .
$$

其中 $\sigma(K)=\mu(\Omega)$。由于 $J$ 保持格模，得到

$$
\int_\Omega |g|d\mu=\int_K |Jg|d\sigma .
$$

若 $g_n\rightharpoonup0$ 在 $L^\infty(\mu)$ 的**弱拓扑**下，$Jg_n\rightharpoonup0$ 在 $C(K)$，故其在每个固定点的取值趋于零；一致有界原理保证范数一致有界。支配收敛定理给出

$$
\|g_n\|_{L^1(\mu)}=\int_K|Jg_n|d\sigma\longrightarrow0.
$$

上述论证不需要假定原空间上 $g_n$ 的某组代表函数逐点趋于零，而通过 AM 表示把弱收敛转换成新的紧空间中逐点评价的收敛。

## 110.2 有限测度 L¹ 的 DP 性质

设 $f_n\rightharpoonup0$ 在 $L^1(\mu)$，$g_n\rightharpoonup0$ 在其对偶 $L^\infty(\mu)$。有限测度上的 Dunford–Pettis 紧性定理（测度与积分第23章）给弱零序列 $(f_n)$ 一致可积，即

$$
\lim_{R\to\infty}\sup_n\int_{\{|f_n|>R\}}|f_n|d\mu=0.
$$

又有 $\sup_n\|g_n\|_\infty=M<\infty$，且由 110.1，$\int|g_n|d\mu\to0$。从而

$$
\left|\int f_ng_n\,d\mu\right|
\le R\int|g_n|d\mu+M\int_{\{|f_n|>R\}}|f_n|d\mu .
$$

固定 $R$ 后令 $n\to\infty$，再令 $R\to\infty$，即得配对趋零。由第109章的双弱零配对判据，$L^1(\mu)$ 有 DP 性质。若 $\mu(\Omega)=0$，空间为零，结论直接成立。

此处 $L^\infty$ 的弱零假设不能替换成弱星零。以下为无原子有限测度的例子：第108章的归一化 Rademacher 型函数 $r_n$ 在 $[0,1]$ 上取值 $\pm1$，满足 $\int r_n\varphi\to0$ 对每个 $\varphi\in L^\infty$（由 $L^2$ 正交性）。进一步对任意 $\varphi\in L^1$，用其有界截断在 $L^1$ 中逼近，并利用 $\|r_n\|_\infty=1$，得 $\int r_n\varphi\to0$。所以 $r_n$ 在 $L^1$ 中弱收敛于零，在 $L^\infty$ 中弱星零，但 $\int r_nr_n=1$ 恒定。该序列不可能在 $L^\infty$ 中弱零，否则将违反已经证明的 110.1。

## 110.3 一般抽象 AL 空间的 DP 性质

由第104章的表示，每个实 AL 空间 $X$ 等距格同构于有限测度积分空间的 $\ell^1$ 直和

$$
X\cong\left(\bigoplus_{i\in I} L^1(\mu_i)\right)_{\ell^1}.
$$

任取 $x_n\rightharpoonup0$ 于该直和及 $\varphi_n\rightharpoonup0$ 于 $X^*$，每个 $x_n$ 只有至多可数个非零分量（绝对可和下每个正阈值以上的项数有限）。全部 $x_n$ 的支撑并集至多可数，记为 $J\subset I$。记只在这些指标上非零的闭子空间为 $Y$。$x_n$ 在 $Y$ 中仍弱零，因为 $Y^*$ 的任一泛函可由 Hahn–Banach 延拓到 $X$；而 $\psi_n=\varphi_n|_Y$ 在 $Y^*$ 中弱零，因为限制映射 $X^*\to Y^*$ 有界线性。

$Y$ 为可数个有限测度积分空间的直和。下面将其表示为**单个有限测度**的 $L^1$。枚举相应指标集 $J=\{j_1,j_2,\ldots\}$（有限时只需有限和），在每个分量的测度空间上令 $\lambda_k=2^{-k}\mu_{j_k}/(1+\mu_{j_k}(\Omega_{j_k}))$，并取不交并上的测度 $\lambda$。它总质量至多一。记缩放系数为 $c_k=2^{-k}/(1+\mu_{j_k}(\Omega_{j_k}))>0$，则分量映射

$$
(x_{j_k})_k\longmapsto g,\qquad g|_{\Omega_{j_k}}=x_{j_k}/c_k
$$

保持线性、格模与 $L^1$ 范数，因为 $\sum_k\int |x_{j_k}/c_k|d\lambda_k=\sum_k\|x_{j_k}\|_1$。逆映射是各分片上乘 $c_k$，故等距满射。因此 $Y$ 等距同构于有限测度上的 $L^1$，由 110.2 具有 DP 性质，因此 $\psi_n(x_n)\to0$。因为 $x_n\in Y$，这就是 $\varphi_n(x_n)\to0$。支撑为空时结论直接成立。由第109章的配对判据说明任意实 AL 空间都有 DP 性质。

结合第108章可知，不是所有 AL 空间都具有 Schur 性质，但它们都有 DP 性质，因而 Schur 性质和 DP 性质不同。

## 110.4 弱紧完全连续算子仍可能不紧

考虑有界线性嵌入 $T:C([0,1])\to L^1([0,1])$，$Tf=f$，此处后一空间取 Lebesgue 测度。连续函数的上确界单位球的像由绝对值不超过一的函数构成，在有限测度空间上一致可积，由 Dunford–Pettis 紧性定理，$T$ 为弱紧算子。又因定义域有 DP 性质，它完全连续（也可由弱零连续函数逐点趋零且一致有界直接支配收敛得到）。

下面证明 $T$ 不紧：取 $f_n(t)=\sin(2\pi nt)$，$\|f_n\|_\infty=1$，对 $n\ne m$，由三角正交性有

$$
\|f_n-f_m\|_2^2=1,\qquad\|f_n-f_m\|_\infty\le2.
$$

故 $1=\int|f_n-f_m|^2\le2\int|f_n-f_m|$，从而 $\|Tf_n-Tf_m\|_1\ge1/2$。该单位球像中的序列不含范数收敛子列，证明 $T$ 不紧。

这提供了一个可以直接计算的区分例子：弱紧只要求像在弱拓扑中的紧性；完全连续只控制弱收敛序列在范数中的像；而紧算子控制所有有界序列的范数子列。三者不能互相混淆。

## 110.5 习题

<div data-mb-exercise="ch110-ex01">

利用序单位 AM 表示和 Riesz 测度证明有限测度空间中 $L^\infty$ 的弱零序列在 $L^1$ 范数下趋零，说明弱收敛与弱星收敛假设在证明中的差别。

</div>

<div data-mb-exercise="ch110-ex02">

对 $f_n$ 在 $L^1$ 中弱零、$g_n$ 在 $L^\infty$ 中弱零，使用一致可积性证明 $\int f_ng_n\to0$；由此导出有限测度 $L^1$ 的 DP 性质。

</div>

<div data-mb-exercise="ch110-ex03">

在 $[0,1]$ 上构造 Rademacher 型序列，证明它同时在 $L^1$ 弱零、在 $L^\infty$ 弱星零，但自身配对恒为一。

</div>

<div data-mb-exercise="ch110-ex04">

证明任意 AL 空间的 DP 性质。明确给定序列的可数支持化、对偶限制、有限测度缩放与等距同构。

</div>

<div data-mb-exercise="ch110-ex05">

证明连续函数空间到 $L^1([0,1])$ 的自然嵌入弱紧且完全连续但不紧；用正弦函数序列给出严格的范数分离下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)
