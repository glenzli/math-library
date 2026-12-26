# 第四十一章　圆周旋转中的累积误差何时能写成一个端点差：Fourier 上同调方程与小除数界

第三十七至四十章研究无理旋转的编码、均匀频率、连分数块误差和有界余项区间。上一章已经看到，一些函数的长时间求和之所以保持有界，是因为每步的增量能够写成同一个函数在相邻两个旋转点的差。本章将这个结构推广到一般平方可积或光滑的圆周函数，通过 Fourier 展开得到上同调方程的精确可解条件，并解释为什么即使原函数很光滑，求解过程中仍可能遇到由旋转角算术性质导致的小除数障碍。

## 41.1　上同调方程与旋转的 Fourier 谱

令 $\mathbb T=\mathbb R/\mathbb Z$，采用规范化长度测度。固定无理数 $\alpha$，圆周旋转为 $R_\alpha x=x+\alpha\pmod1$。记 $f:\mathbb T\to\mathbb C$ 为平方可积函数，沿轨道的 Birkhoff 和为

$$
 S_N f(x)=\sum_{j=0}^{N-1}f(x+j\alpha),\qquad N\ge1 .
$$

若存在 $u$ 满足

$$
 u(x+\alpha)-u(x)=f(x)
 \tag{41.1}
$$

（此处先在 $L^2$ 中讨论，即几乎处处成立），则称 $f$ 在这个函数空间中为一个余边界。因为沿旋转求和可消去所有中间项，

$$
 S_N f(x)=u(x+N\alpha)-u(x).
 \tag{41.2}
$$

若 $u$ 有界，则全部 Birkhoff 和有一致点态上界；若仅 $u\in L^2$，则至少有 $\|S_N f\|_2\le2\|u\|_2$，因为旋转保持测度。方程必要条件是 $\int f=0$，由对 (41.1) 积分立即得出。

取 Fourier 基 $e_k(x)=e^{2\pi i kx}$，$k\in\mathbb Z$，并记 $\widehat f(k)=\int_{\mathbb T}f(x)e^{-2\pi ikx}\,dx$。由于 $e_k(x+\alpha)=e^{2\pi ik\alpha}e_k(x)$，方程的 Fourier 系数满足

$$
 (e^{2\pi ik\alpha}-1)\widehat u(k)=\widehat f(k).
 \tag{41.3}
$$

若 $k=0$，左边为零，正好给零均值条件；若 $k\ne0$，无理性保证 $e^{2\pi ik\alpha}\ne1$，所以对应系数被唯一确定。但这些逐个非零的分母可能趋于零，从而放大高频系数。

## 41.2　平方可积解的充要条件

**定理 41.1（圆周上同调方程的 $L^2$ 判别）。** 对无理旋转及 $f\in L^2(\mathbb T)$，(41.1) 有 $L^2$ 解，当且仅当

$$
 \widehat f(0)=0,\qquad
 \sum_{k\ne0}\frac{|\widehat f(k)|^2}{|e^{2\pi ik\alpha}-1|^2}
                                                    <\infty .
 \tag{41.4}
$$

在令 $\widehat u(0)=0$ 的归一化下解唯一；所有其他解仅相差常数。

**证明。** 若 $u$ 是解，由 (41.3) 及 Parseval 恒等式得到必要条件。反之，若 (41.4) 成立，定义

$$
 \widehat u(0)=0,\qquad
 \widehat u(k)=\widehat f(k)/(e^{2\pi ik\alpha}-1)
                 \quad(k\ne0).
$$

由平方可和条件及 Fourier 基完备性，存在 $u\in L^2$ 具有这些系数。旋转在 $L^2$ 上为等距映射，因此 $u(\,\cdot+\alpha)-u$ 也属于 $L^2$，所有 Fourier 系数与 $f$ 相同，故二者在 $L^2$ 意义下相等。若有两个解，相减后非零频率系数均必须为零，只可能相差常数。证毕。

对实值 $f$，归一化解也是实值。因为 Fourier 系数满足 $\widehat f(-k)=\overline{\widehat f(k)}$，而分母对应地互为共轭，所以解满足同样的共轭对称性。此定理的重点在于可解性不只是逐个频率的形式除法，必须证明所得全部系数确实平方可和。

## 41.3　有界平方平均的轨道累积与可解性等价

**定理 41.2（均方有界的轨道和充要条件）。** 对无理旋转与 $f\in L^2(\mathbb T)$，方程 (41.1) 有 $L^2$ 解当且仅当

$$
 \sup_{N\ge1}\|S_N f\|_2<\infty .
 \tag{41.5}
$$

**证明。** 若有解，(41.2) 立即给充分的统一上界。反之设所有 $\|S_N f\|_2\le M$。由于 $\int S_N f=N\widehat f(0)$ 且概率空间上 $|\int g|\le\|g\|_2$，故令 $N\to\infty$ 得 $\widehat f(0)=0$。

对 $k\ne0$，有限几何和给

$$
 \widehat{S_N f}(k)=
   \widehat f(k)\frac{e^{2\pi ikN\alpha}-1}{e^{2\pi ik\alpha}-1}.
 \tag{41.6}
$$

固定任意有限非零频率集合 $F$。由 Parseval，对每个 $N$ 有

$$
 \sum_{k\in F}\frac{|\widehat f(k)|^2}{|e^{2\pi ik\alpha}-1|^2}
                   |e^{2\pi ikN\alpha}-1|^2\le M^2.
$$

对 $N=1,\ldots,L$ 取平均，注意对固定 $k\ne0$，

$$
 \frac1L\sum_{N=1}^L|e^{2\pi ikN\alpha}-1|^2
   =2-2\operatorname{Re}\left(\frac1L
                               \sum_{N=1}^L e^{2\pi ikN\alpha}\right)
 \longrightarrow2
$$

（括号内由有限几何和除以 $L$ 趋零）。由于 $F$ 有限，可以直接令 $L\to\infty$，得到

$$
 2\sum_{k\in F}\frac{|\widehat f(k)|^2}{|e^{2\pi ik\alpha}-1|^2}
         \le M^2.
$$

取逐渐扩大的有限集合 $F$，正项求和给 (41.4)，再由定理41.1 得 $L^2$ 解。证毕。

实际上，归一化解满足 $\|u\|_2\le M/\sqrt2$。这将时间方向所有有限累积的均方有界性变成一个静态 Fourier 可解证书。它不等价于所有轨道点态统一有界，因为 $L^2$ 解未必有界。

## 41.4　算术分母与 Sobolev 正则性的损失

记 $\|\theta\|_{\mathbb Z}=\inf_{\ell\in\mathbb Z}|\theta-\ell|$。对任意实 $\theta$，

$$
 4\|\theta\|_{\mathbb Z}\le |e^{2\pi i\theta}-1|
                         \le 2\pi\|\theta\|_{\mathbb Z}.
 \tag{41.7}
$$

因为中间项正好 $2|\sin(\pi\theta)|$，对 $0\le d=\|\theta\|_{\mathbb Z}\le1/2$，有 $2d\le\sin(\pi d)\le\pi d$；下界来自正弦曲线在 $[0,\pi/2]$ 的凹性，上界来自 $\sin x\le x$。

对正数 $\nu,c$，若

$$
 \|k\alpha\|_{\mathbb Z}\ge c|k|^{-\nu}
                \quad(k\in\mathbb Z\setminus\{0\}),
 \tag{41.8}
$$

则称旋转角满足这里指数 $\nu$ 的 Diophantine 下界。它量化了无理数在有理分数网格上的最接近程度：固定指数时不允许某些整数倍比一切幂律都更靠近整数。

定义 Sobolev 空间的 Fourier 范数：

$$
 \|f\|_{H^r}^2=\sum_{k\in\mathbb Z}(1+k^2)^r|\widehat f(k)|^2
                 \qquad(r\ge0).
$$

**定理 41.3（Diophantine 条件下的正则性传递）。** 若 (41.8) 成立，$r\ge0$，且 $f\in H^{r+\nu}(\mathbb T)$、$\widehat f(0)=0$，则归一化解 $u$ 属于 $H^r$ 并满足

$$
 \|u\|_{H^r}\le\frac1{4c}\|f\|_{H^{r+\nu}} .
 \tag{41.9}
$$

**证明。** 由 (41.7)、(41.8)，每个非零频率有

$$
 |\widehat u(k)|\le\frac{|k|^\nu}{4c}|\widehat f(k)|.
$$

因而 $(1+k^2)^r|\widehat u(k)|^2\le
(4c)^{-2}(1+k^2)^{r+\nu}|\widehat f(k)|^2$；求和并使用归一化 $\widehat u(0)=0$，得 (41.9)，并且平方可和给符合定理41.1 的解。证毕。

这表明求解在 Sobolev 阶数上至多损失 $\nu$ 阶；它并不意味着每个具体函数的解恰好损失这么多。对于光滑零均值 $f$，各阶 Sobolev 范数均有限（反复分部积分给任意多项式衰减），所以解各阶 Sobolev 范数亦有限。若要由此实际得到 $C^\infty$ 代表，可对任意整数 $m\ge0$ 取 $r>m+1/2$，由 Cauchy–Schwarz 有

$$
 \sum_{k\in\mathbb Z}|k|^m|\widehat u(k)|
 \le \|u\|_{H^r}
       \left(\sum_k |k|^{2m}(1+k^2)^{-r}\right)^{1/2}<\infty
$$

（$m=0,k=0$ 的权按一理解）。因此 Fourier 级数及各固定阶导数绝对一致收敛，给光滑解。对连续的两边，几乎处处等式改为处处等式。因此光滑零均值函数在这样的旋转下有一致有界的 Birkhoff 和。

## 41.5　黄金比例共轭的显式算术下界

取 $\alpha=(\sqrt5-1)/2$。它满足 $\alpha^2+\alpha-1=0$，另一根为 $\alpha'=-1-\alpha$。对正整数 $k$ 与最接近 $k\alpha$ 的整数 $p$，有

$$
 (k\alpha-p)(k\alpha'-p)=p^2+kp-k^2 .
$$

这是非零整数（若零则 $\alpha$ 或 $\alpha'$ 有理），所以乘积绝对值至少一。又 $|p|\le k\alpha+1/2$，得

$$
 |k\alpha'-p|\le k(1+2\alpha)+1/2
                =k\sqrt5+1/2<3k .
$$

因此 $\|k\alpha\|_{\mathbb Z}=|k\alpha-p|\ge 1/(3k)$。对负 $k$ 同样成立，因为距离不变。于是可取 $\nu=1,c=1/3$，由 (41.9) 得 $\|u\|_{H^r}\le(3/4)\|f\|_{H^{r+1}}$。这用一个代数整数关系直接证明旋转角不具有过强的有理逼近，且对全部非零频率提供统一的显式下界。

**小结。** 圆周上同调方程在 Fourier 基上成为逐频率的除法，但平方可和性是额外必要且充分的整体条件。轨道和均方有界与此条件精确等价。Diophantine 下界则控制除数的多项式衰减，从而将函数的高阶正则性传给解；下一章将展示缺少这种下界时的光滑反例。

## 习题

<div data-mb-exercise="ch41-ex01">

对任意无理 $\alpha$，设 $f(x)=e^{2\pi i x}$。求归一化解 $u$ 及 $S_N f$，并写出其上确界范数的统一上界。

</div>

<div data-mb-exercise="ch41-ex02">

设 $f(x)=\cos(2\pi x)$。求归一化实值解的 Fourier 系数及平方 $L^2$ 范数，用 $\delta_1=|e^{2\pi i\alpha}-1|$ 表示。

</div>

<div data-mb-exercise="ch41-ex03">

若 $\alpha$ 满足 (41.8)，取 $\nu=2,c=1/5$，且 $f$ 零均值并属于 $H^3$。定理41.3 保证解至少属于哪个 Sobolev 空间？给出相应范数上界。

</div>

<div data-mb-exercise="ch41-ex04">

证明无理旋转中若 $\|S_N f\|_2\le7$ 对所有 $N\ge1$ 成立，则存在唯一零均值 $L^2$ 解，且范数不超过 $7/\sqrt2$。

</div>

<div data-mb-exercise="ch41-ex05">

对第41.5节的 $\alpha$，直接用代数整数论证核查 $\|2\alpha\|_{\mathbb Z}\ge1/6$，再写出任意零均值 $f\in H^2$ 的 $H^1$ 解范数界。

</div>
