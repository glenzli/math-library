# 第七十八章　Airy 变换与半线压缩：为什么边缘 Fredholm 行列式处处为正

上一章已经通过离散 Bessel 核的极限严格得到 Tracy–Widom 的 $F_2$ 分布函数，并验证了它的连续性与两端概率边界。若想进一步从这个分布函数导出微分方程，需要计算 $\log F_2(s)$ 与 Airy 核的预解算子。然而这必须解决一个未自动建立的问题：对每个有限实数 $s$，Airy 核在半线上的算子是否都没有特征值一？若有，逆算子便不存在。为此本章构造全实轴上的酉 Airy 变换，把半线 Airy 核识别为一个正交投影的压缩，再用一个单侧支撑函数的解析性论证排除特征值一。这也为后续求导提供了严格的迹类算子框架。

## 78.1 Airy 函数的竖直线积分与 Fourier 变换

沿用[转折点积分定义](76_bessel_turning_point_airy_kernel_and_uniform_envelope.md)，对实数 $x$ 写
$$
 \operatorname{Ai}(x)=\frac1{2\pi i}
   \int_{1-i\infty}^{1+i\infty}e^{w^3/3-xw}\,dw.
$$
该积分可将垂直线实部一换成任意固定 $\alpha>0$。证明是对整个被积函数作矩形轮廓移动，两条水平边实部位于两个正数之间，在虚部趋于正负无穷时，其指数实部含有统一的负二次项，故边积分趋于零。具体代入 $w=\alpha+iv$ 得
$$
 \operatorname{Ai}(x)=\frac{e^{\alpha^3/3-\alpha x}}{2\pi}
     \int_{\mathbb R}e^{-\alpha v^2}
        e^{i(\alpha^2v-v^3/3-xv)}\,dv .
$$
由此还得
$|\operatorname{Ai}(x)|\le e^{\alpha^3/3-\alpha x}/(2\sqrt{\pi\alpha})$，
固定 $\alpha>0$ 时对正半轴指数衰减；对 $x<0$ 取 $\alpha=(1+|x|)^{-1}$，则至多按 $(1+|x|)^{1/2}$ 增长。因此 Airy 函数定义了一个温和分布，即作用在 Schwartz 快速下降函数上的连续线性泛函。

取 Fourier 变换约定 $\widehat f(\xi)=\int e^{-i\xi x}f(x)dx$，逆变换的因子为 $1/(2\pi)$。在上式改变量 $\xi=-v$，然后令 $\alpha\downarrow0$，就得到分布意义的 Fourier 表示
$$
 \widehat{\operatorname{Ai}}(\xi)=e^{i\xi^3/3}.
$$
为严谨说明极限，可先对任意光滑紧支撑测试函数 $\psi(x)$ 作积分：内层关于 $x$ 的 Fourier 变换来自 $e^{-\alpha x}\psi(x)$，当 $0<\alpha\le1$ 时它们的各阶导数均有统一紧支撑和有界性，因而其 Fourier 变换具有统一的任意阶多项式衰减。此时 $e^{-\alpha \xi^2}$ 和其余相位因子模至多一，足以支撑逐项极限。于是该表示在光滑紧支撑测试函数上成立；两侧都是温和分布，可延伸至 Schwartz 测试函数。

定义全实轴上的 Airy 变换 $\mathcal A$，由 Fourier 侧为
$$
 \widehat{\mathcal A f}(\xi)=e^{i\xi^3/3}\widehat f(-\xi).
$$
由 Plancherel Fourier 定理，反射与模长一的乘子均保持 $L^2$ 范数，所以 $\mathcal A$ 为酉算子。连续作用两次时两相位相消，得到 $\mathcal A^2=I$，故亦自伴随。对于光滑紧支撑函数，上项 Fourier 公式等价于
$$
 (\mathcal A f)(x)=\int_{\mathbb R}\operatorname{Ai}(x+y)f(y)\,dy,
$$
因为它是 Airy 函数与 $f$ 的反射函数的卷积。

## 78.2 半线核是全轴投影的压缩

令 $P_s$ 表示将全轴函数乘上区间 $[s,\infty)$ 指示函数的正交投影。全轴算子
$$
 \mathcal K=\mathcal A P_0\mathcal A
$$
是正交投影，因为 $\mathcal A$ 是自伴随酉算子。它压缩到半线 $[s,\infty)$ 后为
$$
 K_s=P_s\mathcal A P_0\mathcal A P_s
 \quad\text{在 }L^2([s,\infty))\text{ 上}.
$$
用上节积分公式复合，得到其核恰为
$$
 K_{\mathrm{Ai}}(x,y)=\int_0^\infty
             \operatorname{Ai}(x+v)\operatorname{Ai}(y+v)\,dv .
$$
这是[边缘 Fredholm 极限中的核](77_airy_fredholm_edge_limit_and_depoissonization.md)。复合积分在光滑紧支撑输入上由正方向 Airy 指数衰减保证其合法，所得算子再通过有界延拓相符。

更具体地，将坐标平移至 $[0,\infty)$，定义 $a_s(x)=\operatorname{Ai}(s+x)$，并记秩一算子 $a\otimes b$ 作用为 $f\mapsto a\langle b,f\rangle$（以下实核全部可在实 Hilbert 空间中计算）。核的平移版本仍记为 $K_s$，可以写成
$$
 K_s=\int_s^\infty a_v\otimes a_v\,dv.
$$
这里 $a_v(x)=\operatorname{Ai}(v+x)$。正方向指数界给
$\int_s^\infty\|a_v\|_2^2\,dv<\infty$。而秩一正算子的迹范数恰为向量平方范数，所以该积分在迹范数中收敛，$K_s$ 为正迹类算子。其迹为
$$
 \operatorname{Tr}K_s=\int_s^\infty\|a_v\|_2^2\,dv
       =\int_0^\infty K_s(x,x)\,dx <\infty .
$$
从全轴投影压缩的构造也知 $0\le K_s\le I$，故所有特征值在 $[0,1]$。

## 78.3 排除特征值一与 Fredholm 行列式正性

仅有 $0\le K_s\le I$ 尚不能确保 $I-K_s$ 可逆。若存在非零的 $f\in L^2([s,\infty))$ 使 $K_s f=f$，将其以零延拓到全实轴，则有
$$
 \|f\|^2=\langle f,K_sf\rangle
   =\|P_0\mathcal A f\|^2 .
$$
酉性给 $\|\mathcal A f\|^2=\|f\|^2$，故 $\mathcal A f$ 必在负半轴上几乎处处为零。

然而，对任何支撑于 $[s,\infty)$ 的 $L^2$ 函数，
$$
 z\longmapsto \int_s^\infty\operatorname{Ai}(z+y)f(y)\,dy
$$
是复变量 $z$ 的整函数。理由来自竖直线积分：固定 $\alpha>0$，在任意紧复区域内，$\operatorname{Ai}(z+y)$ 及其每个固定阶导数均被常数乘 $e^{-\alpha y}$ 控制。因为 $y\ge s$ 且 $f\in L^2$，由 Cauchy–Schwarz 得一个可积主控，所以可逐项对复变量求导。这个积分在实轴上是 $\mathcal A f$ 的连续代表：先以支撑于半线的光滑紧支撑函数在 $L^2$ 中逼近 $f$，积分在实紧区间上一致收敛，而 Airy 变换又以 $L^2$ 范数收敛，故极限一致。

因此 $\mathcal A f$ 的解析代表在负实轴几乎处处为零。由连续性，它在那里处处为零，再由解析函数的恒等定理全复平面恒为零。酉性于是推出 $f=0$，矛盾。故 $K_s$ 没有特征值一。由于它为紧的正算子，这也给
$$
 \|K_s\|<1.
$$
因此 $I-K_s$ 在每个有限实数 $s$ 上有有界逆。

还需核对 Fredholm 积分级数与算子特征值乘积的一致性。记 $B_s$ 为从 $L^2([0,\infty))$ 到自身的积分算子，核为 $\operatorname{Ai}(s+x+v)$，则 $K_s=B_sB_s^*$，且 $B_s$ 是 Hilbert–Schmidt 算子。用其奇异值分解，可将核 $K_s(x,y)$（含对角值）表示为 $B_s$ 两个行向量的内积，并在相应的右奇异向量正交基中展开，得到几乎处处
$$
 K_s(x,y)=\sum_j\kappa_j\phi_j(x)\overline{\phi_j(y)}.
$$
其中 $\phi_j$ 正交单位，$\kappa_j$ 为 $K_s$ 的正特征值。零奇异空间的系数为零（在可数正交基上逐一检查并取共同满测集）。对有限列截断，Cauchy–Binet 将每个 $r$ 阶主子行列式写成若干平方行列式乘 $\kappa$ 的非负和。增加截断列时这些项单调增加，极限为完整核的主子行列式。再对 $x_1,\ldots,x_r$ 积分，每组不同正交函数组成的平方行列式积分为 $r!$，直接展开两个置换并用正交性即可。因此
$$
 \frac1{r!}\int_{[0,\infty)^r}\det(K_s(x_i,x_j))\,dx
 =\sum_{j_1<\cdots<j_r}\kappa_{j_1}\cdots\kappa_{j_r}.
$$
上一章的绝对收敛允许按 $r$ 取交错和，右侧正是特征值乘积 $\prod_j(1-\kappa_j)$ 的展开。因此 $F_2(s)=\det(I-K_s)=\prod_j(1-\kappa_j(s))$，这里 $0\le\kappa_j<1$ 且 $\sum_j\kappa_j<\infty$。由于所有因子为正，且 $\sum_j|\log(1-\kappa_j)|<\infty$（由 $\sup_j\kappa_j<1$ 和迹有限可得），故
$$
 F_2(s)>0\qquad(s\in\mathbb R).
$$
这给出了对数和预解算子在整个实轴上合法的理由，不只是当 $s$ 足够大时的右尾结论。

## 习题

<div data-mb-exercise="ch78-ex01">

从 Airy 函数竖直线积分的任一实部 $\alpha>0$ 的表达式，计算指数实部，给出 $|\operatorname{Ai}(x)|$ 的相应上界，并说明如何选择 $\alpha$ 证明 $x\to-\infty$ 时不超过多项式增长。

</div>

<div data-mb-exercise="ch78-ex02">

利用 $\widehat{\mathcal A f}(\xi)=e^{i\xi^3/3}\widehat f(-\xi)$ 证明 Airy 变换既酉又满足 $\mathcal A^2=I$，从而推出 $\mathcal A P_0\mathcal A$ 是正交投影。

</div>

<div data-mb-exercise="ch78-ex03">

从 $K_s=\int_s^\infty a_v\otimes a_v\,dv$ 证明它的迹等于 $\int_s^\infty\|a_v\|_2^2dv$，并推导其迹有限。

</div>

<div data-mb-exercise="ch78-ex04">

说明如果半线压缩 $K_s$ 存在特征值一，则其特征函数的 Airy 变换必支撑在非负实轴。为什么结合输入也有下界支撑时，这会与解析性发生矛盾？

</div>

<div data-mb-exercise="ch78-ex05">

设一个正迹类算子的特征值满足 $\sum_j\kappa_j<\infty$ 与 $0\le\kappa_j\le q<1$。证明 $\prod_j(1-\kappa_j)$ 严格为正，并指出若存在一个特征值为一，则这一步如何失效。

</div>
