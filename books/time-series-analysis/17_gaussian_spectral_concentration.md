# 第十七章　频谱点很多，怎样给每个峰同一张误差账

看一张振动频谱时，通常是先浏览几十个频率，再挑峰值最高的地方检查。前一章给的是事先指定一个频率时的误差条，不能直接用来保证挑出来的那处峰值也在误差条里：即使每一处单独都不容易出错，多看几处仍然会变得容易撞见极端读数。本章先把一条高斯记录的谱估计写成加权平方和，由有限样本的尾界给整张频率清单分配误差概率；下一章再处理网格点之间没有直接测量的位置。

## 17.1　同一条记录上的一组二次型

承接[第十章](10_bartlett_spectral_estimation_and_consistency.md)的记号。令 $(X_t)$ 是实值、已知均值零的平稳高斯过程，$\gamma(h)=\mathbb E X_tX_{t+h}$。对 $0\le h<n$，令 $G_n(h)=n^{-1}\sum_{t=1}^{n-h}X_t X_{t+h}$。频率使用圆周 $\mathbb T$ 和归一测度 $m(d\omega)=d\omega/(2\pi)$；谱密度满足 $\gamma(h)=\int e^{ih\omega}f(\omega)\,dm(\omega)$。给出已知上界 $G>0$，假设 $\|f\|_\infty\le G$（本质上确界即可）。用整数 $0\le M<n$ 和 Bartlett 权重 $w_M(h)=(1-|h|/(M+1))_+$ 定义
$$
\widehat f_{n,M}(\omega)=G_n(0)+2\sum_{h=1}^M w_M(h)G_n(h)\cos(h\omega)
=X^{\mathsf T} A_\omega X,\qquad
(A_\omega)_{ij}=\frac{w_M(i-j)\cos((i-j)\omega)}{n}.
$$
其中 $X=(X_1,\ldots,X_n)^{\mathsf T}$。$\|A_\omega\|_F^2$ 是全部矩阵项平方和：每行至多 $2M+1$ 个非零项，各项绝对值至多 $1/n$，因此 $\|A_\omega\|_F^2\le (2M+1)/n$。对实对称矩阵，谱范数不超过最大绝对行和；由完整三角权重之和为 $M+1$，得 $\|A_\omega\|_{\rm op}\le (M+1)/n$。

记样本协方差为 $\Gamma_{ij}=\gamma(i-j)$。对任意向量 $v$，谱表示给 $v^{\mathsf T}\Gamma v=\int f(\lambda)|\sum_j v_j e^{ij\lambda}|^2\,dm(\lambda)\le G\|v\|_2^2$。于是 $\|\Gamma\|_{\rm op}\le G$。写 $X\overset d=\Gamma^{1/2}Z$，$Z$ 为标准高斯向量；这个写法也适用于奇异的 $\Gamma$。令 $B_\omega=\Gamma^{1/2}A_\omega\Gamma^{1/2}$，则 $\|B_\omega\|_F\le G\|A_\omega\|_F$、$\|B_\omega\|_{\rm op}\le G\|A_\omega\|_{\rm op}$。这两条分别从左右矩阵乘法的 Frobenius 范数不等式和谱范数不等式得到。

## 17.2　高斯二次型的双尾界

设 $B$ 为任一实对称矩阵，$Z$ 的分量是独立标准正态。设 $V=\|B\|_F^2$，$H=\|B\|_{\rm op}$。对任意 $x>0$，
$$
\Pr\!\left(\left|Z^{\mathsf T}BZ-\operatorname{tr}B\right|>
 2\sqrt{Vx}+2Hx\right)\le 2e^{-x}.
\tag{17.1}
$$
这是加权 $\chi^2$ 集中界的一种双尾形式；非负权重的原型见 [Laurent 与 Massart，Lemma 1](https://doi.org/10.1214/aos/1015957395)（2000）。下面的推导也处理正负权重同时存在的情形。

正交对角化 $B$ 得特征值 $b_j$，旋转后的 $Z$ 仍是标准高斯向量。令 $Y=\sum_j b_j(Z_j^2-1)$。若 $V=0$，则 $Y=0$，结论显然。否则对 $0<t<1/(2H)$，利用单变量正态积分，
$$
\log\mathbb E e^{tY}=\frac12\sum_j[-\log(1-2tb_j)-2tb_j].
$$
对 $|u|<1$，展开并用 $1/k\le 1/2$（$k\ge2$），得到 $-\log(1-u)-u\le u^2/[2(1-|u|)]$。所以 $\log\mathbb E e^{tY}\le t^2 V/(1-2Ht)$。指数 Markov 不等式中取 $t=\sqrt{x}/(\sqrt V+2H\sqrt{x})$；代入可见
$$
t(2\sqrt{Vx}+2Hx)-\frac{t^2V}{1-2Ht}=x,
$$
因而正尾概率至多 $e^{-x}$。以 $-B$ 代替 $B$ 得同样的负尾上界，合并即得 (17.1)。

## 17.3　固定一组频率，一次覆盖全组

给定预先确定的频率 $\omega_1,\ldots,\omega_K$，$K\ge1$，设 $0<\alpha<1$。取 $x=\log(2K/\alpha)$。把前一节谱范数和 Frobenius 范数的界代入 (17.1)，再对 $K$ 个事件取并集，得到至少 $1-\alpha$ 的概率使得
$$
\max_{1\le k\le K}
\big|\widehat f_{n,M}(\omega_k)-\mathbb E\widehat f_{n,M}(\omega_k)\big|
\le 2G\left[
 \sqrt{\frac{(2M+1)\log(2K/\alpha)}{n}}+
 \frac{(M+1)\log(2K/\alpha)}{n}
\right].
\tag{17.2}
$$
它既不假设各点上的估计量独立，也不估计它们的联合分布。只要频率清单是预先确定的，就可在看到整组数值后再从中挑峰；右侧保证同时为每个表内频率成立。这个概率陈述仅比较估计量与其自身均值，平滑造成的系统偏差还没列进去。

## 习题

<div data-mb-exercise="ch17-ex01">

**17.1** 对数据 $(2,-1,0)$ 取 $n=3,M=1$，直接算谱估计在 $0,\pi/2,\pi$ 的值，并用二次型表示复核。

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 对 $n=3,M=1$，在 $\omega=0$ 与 $\omega=\pi/2$ 求 $A_\omega$ 的 Frobenius 范数平方和谱范数；比较正文只用带宽与权重给出的上界。

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 若记录是方差 $\sigma^2>0$ 的独立零均值正态白噪声，取 $M=0$。写出估计量的精确分布和 (17.1) 给出的双尾阈值。不同频率的读数是否独立？

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 令 $B=\operatorname{diag}(2,-1)$。直接写出中心化二次型的指数矩及其有限的参数区间，再写出 (17.1) 的阈值。

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 记录长度 $n=120$，用 $M=4$ 在 $20$ 个预先确定的频率上检查峰值，要求总体失败概率至多 $.05$。把 (17.2) 写成只含 $G$ 的阈值；说明为何不能照搬单点的 $x$。

</div>
