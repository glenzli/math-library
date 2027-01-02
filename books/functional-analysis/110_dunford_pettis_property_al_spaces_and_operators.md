# 第一百一十章　AL 空间的 Dunford–Pettis 性质与非紧弱紧算子

第109章证明 $C(K)$ 的 DP 性质，所用方法是弱零测度列的一致积分估计。对于有限测度的 $L^1$，则可利用 $L^\infty$ 的 AM 空间表示，将对偶弱零序列的收敛转化为连续函数上的逐点收敛。结合弱零原序列的一致可积性，可建立双弱零配对判据。通过第104章的直和表示，该结论可以推广至任意 AL 空间，并考察弱紧与紧算子的严格区别。

## 110.1 有限测度 L∞ 弱零序列的 L¹ 范数收敛

设 $(\Omega,\mathcal A,\mu)$ 为有限测度空间，$\mu(\Omega)>0$。对实 $L^\infty(\mu)$，恒一函数为序单位，序单位范数恰是本质上确界范数。它是 AM 空间，因为对非负 $u,v$，$\|u\vee v\|_\infty=\max(\|u\|_\infty,\|v\|_\infty)$。由第102章 Kakutani 序单位表示，存在非空紧 Hausdorff 空间 $K$ 和等距格同构

$$
J:L^\infty(\mu)\longrightarrow C(K;\mathbb R),\qquad J\mathbf1=\mathbf1.
$$

这里 $K$ 一般不是原测度空间：它由 $L^\infty(\mu;\mathbb R)$ 的极端态构成，其点评价不能简单视为对原等价类某个代表函数的取值。令 $\Lambda(g)=\int_\Omega g\,d\mu$，因 $\mu(\Omega)<\infty$，有 $|\Lambda(g)|\le\mu(\Omega)\|g\|_\infty$；又 $\Lambda$ 为正泛函，而格同构及其逆均保持正性，故 $\Lambda\circ J^{-1}$ 是 $C(K;\mathbb R)$ 上的正连续线性泛函，由 Riesz 表示定理得有限正正则 Borel 测度 $\sigma$，使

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

因此无需选取原测度空间中逐点收敛的代表函数。对于复 $L^\infty(\mu;\mathbb C)$，若 $g_n\rightharpoonup0$，则其实部及虚部在实 $L^\infty$ 中分别弱收敛于零：任给实空间上的连续实线性泛函 $F$，定义 $\widetilde F(g)=F(\operatorname{Re}g)+iF(\operatorname{Im}g)$，它是复空间上的有界复线性泛函。因此两实部评价均趋于零。将上述实情形应用于 $\operatorname{Re}g_n,\operatorname{Im}g_n$，再由 $\|g_n\|_1\le\|\operatorname{Re}g_n\|_1+\|\operatorname{Im}g_n\|_1$，可得复情形同一结论。

## 110.2 有限测度 L¹ 的 DP 性质

设 $f_n\rightharpoonup0$ 在 $L^1(\mu)$，$g_n\rightharpoonup0$ 在其对偶 $L^\infty(\mu)$。有限测度上的 Dunford–Pettis 紧性定理（外部输入：相对弱紧集一致可积）给弱零序列 $(f_n)$ 一致可积，即

$$
\lim_{R\to\infty}\sup_n\int_{\{|f_n|>R\}}|f_n|d\mu=0.
$$

又有 $\sup_n\|g_n\|_\infty=M<\infty$，且由 110.1，$\int|g_n|d\mu\to0$。从而

$$
\left|\int f_ng_n\,d\mu\right|
\le R\int|g_n|d\mu+M\int_{\{|f_n|>R\}}|f_n|d\mu .
$$

任给 $\eta>0$，由一致可积性先选充分大的 $R>0$ 使 $M\sup_n\int_{\{|f_n|>R\}}|f_n|d\mu<\eta/2$（若 $M=0$ 则配对恒为零），再令 $n$ 足够大使 $R\|g_n\|_1<\eta/2$。故 $\int f_ng_n\,d\mu\to0$。复情形同样适用有限测度上的 Dunford–Pettis 紧性定理、上式绝对值估计及110.1的复版本。由109.1的双弱零配对判据，有限测度的实或复 $L^1(\mu)$ 具有 DP 性质。零测度空间对应零 Banach 空间，结论亦成立。

弱星零不足以替换对偶的弱零条件。例如取 $[0,1]$ 的 Lebesgue 测度及第108章的 Rademacher 型函数 $r_n$，其在几乎处处取值 $\pm1$ 且在 $L^2$ 中为标准正交序列。对任意 $g\in L^\infty([0,1])\subset L^2([0,1])$，Bessel 不等式给出 $\int r_ng\to0$（复情形取共轭测试亦成立），所以 $r_n\rightharpoonup0$ 于 $L^1$。另一方面，对任意 $h\in L^1$，令 $h_R=h\mathbf1_{\{|h|\le R\}}\in L^\infty$，由 $\|h-h_R\|_1\to0$ 及 $\|r_n\|_\infty=1$ 得 $|\int hr_n|\le|\int h_Rr_n|+\|h-h_R\|_1\to0$（先控制第二项，再令 $n$ 趋于无穷）。故 $r_n\rightharpoonup^*0$ 于 $(L^1)^*=L^\infty$，但 $\int r_n^2=1$。而 $\|r_n\|_1=1$，由110.1知其不可能在 $L^\infty$ 的弱拓扑下收敛于零。

## 110.3 一般抽象 AL 空间的 DP 性质

由第104章的表示，每个实 AL 空间 $X$ 等距格同构于有限测度积分空间的 $\ell^1$ 直和

$$
X\cong\left(\bigoplus_{i\in I} L^1(\mu_i)\right)_{\ell^1}.
$$

将 $X$ 识别为该实 $\ell^1$ 直和。取 $x_n\rightharpoonup0$ 于 $X$、$\varphi_n\rightharpoonup0$ 于 $X^*$。每个 $x_n$ 的非零分量指标至多可数，因为范数和有限意味着每个正阈值以上的分量仅有有限个。令 $J$ 为全部 $x_n$ 的非零分量指标的并集，仍至多可数，$Y$ 为仅在 $J$ 上有非零分量的闭子空间。坐标截断 $P_J:X\to Y$ 是有界线性算子，且 $P_Jx_n=x_n$，因而 $x_n$ 在 $Y$ 中弱零。包含映射 $i:Y\to X$ 有界线性，故限制映射 $i^*:X^*\to Y^*$ 有界线性，保持弱收敛，遂有 $\psi_n=\varphi_n|_Y\rightharpoonup0$ 于 $Y^*$。

$Y$ 为可数个有限测度积分空间的直和。下面将其表示为**单个有限测度**的 $L^1$。枚举相应指标集 $J=\{j_1,j_2,\ldots\}$（有限时只需有限和），在每个分量的测度空间上令 $\lambda_k=2^{-k}\mu_{j_k}/(1+\mu_{j_k}(\Omega_{j_k}))$，并取不交并上的测度 $\lambda$。它总质量至多一。记缩放系数为 $c_k=2^{-k}/(1+\mu_{j_k}(\Omega_{j_k}))>0$，则分量映射

$$
(x_{j_k})_k\longmapsto g,\qquad g|_{\Omega_{j_k}}=x_{j_k}/c_k
$$

各 $c_k>0$，故缩放不改变分量测度的零测集及可测性。将向量的分量代表函数分别除以 $c_k$ 后拼接，得良定义的线性格映射 $U:Y\to L^1(\lambda)$，且 $\|Ux\|_1=\sum_k\int_{\Omega_{j_k}}|x_{j_k}/c_k|\,d\lambda_k=\sum_k\|x_{j_k}\|_1=\|x\|_Y$。对任意 $g\in L^1(\lambda)$，令 $x_{j_k}=c_kg|_{\Omega_{j_k}}$，则 $\sum_k\|x_{j_k}\|_1=\|g\|_1<\infty$，所得向量满足 $Ux=g$。故 $U$ 为等距格同构，$Y$ 具有 DP 性质：由同构和伴随逆同构保持弱收敛及配对，将110.2的判据传回即可。因此 $\psi_n(x_n)\to0$，又 $\psi_n(x_n)=\varphi_n(x_n)$。有限指标集采用有限和，若 $J=\varnothing$ 则所有 $x_n=0$。由109.1，任意实 AL 空间具有 DP 性质。

结合第108章可知，不是所有 AL 空间都具有 Schur 性质，但它们都有 DP 性质，因而 Schur 性质和 DP 性质不同。

## 110.4 非紧弱紧完全连续算子的实例

考虑有界线性嵌入 $T:C([0,1])\to L^1([0,1])$，$Tf=f$，此处后一空间取 Lebesgue 测度。连续函数的上确界单位球的像由绝对值不超过一的函数构成，在有限测度空间上一致可积，由 Dunford–Pettis 紧性定理，$T$ 为弱紧算子。又因定义域有 DP 性质，它完全连续（也可由弱零连续函数逐点趋零且一致有界直接支配收敛得到）。

下面证明 $T$ 不紧：取 $f_n(t)=\sin(2\pi nt)$，$\|f_n\|_\infty=1$，对 $n\ne m$，由三角正交性有

$$
\|f_n-f_m\|_2^2=1,\qquad\|f_n-f_m\|_\infty\le2.
$$

故 $1=\int|f_n-f_m|^2\le2\int|f_n-f_m|$，从而 $\|Tf_n-Tf_m\|_1\ge1/2$。该单位球像中的序列不含范数收敛子列，证明 $T$ 不紧。

这提供了一个可以直接计算的区分例子：弱紧只要求单位球像在弱拓扑中的相对紧性；完全连续只控制弱收敛序列在范数中的像；而紧算子控制所有有界序列的范数子列。三者不能互相混淆。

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
