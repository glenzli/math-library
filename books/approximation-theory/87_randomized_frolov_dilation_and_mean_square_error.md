# 第八十七章 随机 Frolov 格膨胀、平移和均方求积误差

确定性 Frolov 格在混合光滑性空间上给出误差上界 $N^{-r}(1+\log N)^{(d-1)/2}$。随机平移能够消去不同对偶频率之间的交叉项，但仅凭平移不足以控制固定频率集上的集中现象。本章同时对格的每个坐标独立随机膨胀，通过频率密度估计将离散频率和转成连续 Fourier 积分，得到额外的 $N^{-1/2}$ 收益。

## 87.1 两种独立随机化

固定第85章的容许矩阵 $A$，有

$$
\prod_{i=1}^d|(Am)_i|\ge1,\qquad m\in\mathbb Z^d\setminus\{0\}.
$$

令 $N\ge1$，$T=N^{1/d}A$，取相互独立的随机向量 $U=(U_1,\ldots,U_d)$ 与 $V$，其中 $U_i$ 独立均匀于 $[1,2]$，$V$ 均匀于 $[0,1]^d$。定义

$$
S(U)=\operatorname{diag}(U_1,\ldots,U_d)T,\qquad B(U)=S(U)^{-\mathsf T}.
$$

使用随机规则

$$
Q_{N,U,V}(f)=|\det B(U)|\sum_{z\in\mathbb Z^d} f(B(U)(z+V)).
$$

最初对 $f\in C_c^\infty((0,1)^d)$ 的零延拓定义。所有可能有贡献的节点对应 $z+V\in B(U)^{-1}[0,1]^d=S(U)^{\mathsf T}[0,1]^d$。由于所有膨胀因子至多2，这一集合包含于边长 $C_A N^{1/d}$ 的盒中；无论 $U,V$ 取何值，整数点数均至多 $C'_A N$。因此这是一个具有确定性节点数上界的随机算法，而不只是平均节点数为 $O(N)$。

## 87.2 随机平移的无偏性与精确条件方差

固定 $U$，对 $V$ 积分。单位立方的整数平移覆盖 $\mathbb R^d$（除去体积零的重叠边界），令 $x=B(U)(z+V)$，得

$$
\mathbb E_V Q_{N,U,V}(f)=I(f):=\int_{\mathbb R^d} f(x)\,dx.
$$

第85章周期化推导给出具有平移相位的 Fourier 级数

$$
Q_{N,U,V}(f)-I(f)=
\sum_{m\ne0}\widehat f(S(U)m)e^{2\pi i m\cdot V}.
$$

不同整数频率在 $[0,1]^d$ 上正交，所以由 Parseval 得精确关系

$$
\mathbb E_V|Q_{N,U,V}(f)-I(f)|^2
=\sum_{m\ne0}|\widehat f(S(U)m)|^2.
$$

此时方差仍是离散频率和。特别地不能把右边的格点采样直接等同于 Fourier 积分。下一步利用独立的随机膨胀来证明合适的不等式。

## 87.3 膨胀对频率测度的控制

定义双曲区域 $D_N=\{x\in\mathbb R^d:\prod_i|x_i|\ge N\}$。

**引理（随机格频率的密度上界）。** 对任何非负可测函数 $h:\mathbb R^d\to[0,\infty]$，

$$
\mathbb E_U\sum_{m\ne0}h(S(U)m)\le\frac{2^d+1}{N}\int_{D_N}h(x)\,dx.
$$

**证明。** 对固定非零 $m$，记 $y=Tm$，每个 $y_i$ 非零，且 $\prod_i|y_i|\ge N$。随机点 $(U_iy_i)_{i=1}^d$ 在轴平行盒 $R_y=\prod_i[\min(y_i,2y_i),\max(y_i,2y_i)]$ 内有常密度 $1/\prod_i|y_i|$。盒中所有点的坐标乘积绝对值至少 $N$。Tonelli 定理给出

$$
\mathbb E_U\sum_{m\ne0}h(S(U)m)=\int h(x)\,\lambda_N(x)\,dx,\qquad
\lambda_N(x)=\sum_{m\ne0}\frac{\mathbf 1_{R_{Tm}}(x)}{\prod_i|(Tm)_i|}.
$$

在 $D_N$ 外密度为零。固定 $x\in D_N$，设 $p_x=\prod_i|x_i|$。如果 $x\in R_y$，则 $y_i$ 与 $x_i$ 同号，且 $|x_i|/2\le|y_i|\le|x_i|$。符合条件的 $y$ 位于体积 $p_x/2^d$ 的轴平行盒中。利用第85.2节的格点计数，候选数不超过 $1+p_x/(2^dN)$。而每个密度项不超过 $2^d/p_x$，因此

$$
\lambda_N(x)\le\frac{2^d}{p_x}\left(1+\frac{p_x}{2^dN}\right)
\le \frac{2^d+1}{N}.
$$

这就证明了结论。证明中真正关键的是：即使某些坐标非常小、另一些很大，只需坐标乘积的下界即可控制这些极度狭长的盒。

## 87.4 随机均方最坏误差上界

沿用第86章的混合 Sobolev 范数与 Fourier 权重

$$
w_r(x)=\prod_{i=1}^d(1+|2\pi x_i|^{2r}),\qquad
\|f\|_{H_{\rm mix}^r}^2=\int_{\mathbb R^d}w_r(x)|\widehat f(x)|^2dx .
$$

**定理（随机 Frolov 均方误差）。** 对整数 $r\ge1$，在 $H_{\rm mix,0}^r([0,1]^d)$ 上，规则无偏，且

$$
\left(\mathbb E_{U,V}|Q_{N,U,V}(f)-I(f)|^2\right)^{1/2}
\le C_{r,d}N^{-r-1/2}\|f\|_{H_{\rm mix}^r}.
$$

**证明。** 先对紧支撑光滑函数，由条件方差公式和密度引理，

$$
\mathbb E_{U,V}|Q-I|^2\le\frac{2^d+1}{N}\int_{D_N}|\widehat f(x)|^2dx .
$$

在 $D_N$ 上有 $w_r(x)\ge(2\pi)^{2rd}N^{2r}$（直接取乘积中的最高次项）。于是

$$
\int_{D_N}|\widehat f(x)|^2dx
\le(2\pi)^{-2rd}N^{-2r}\|f\|_{H_{\rm mix}^r}^2.
$$

开平方即得结论。由第86章的连续代表估计，光滑零延拓近似在 $\mathbb R^d$ 上一致收敛。而规则的节点数乘单点权重统一有界（$\#\le C_A N$，$|\det B(U)|\le C_A'/N$），故求积和积分也一致于所有随机参数收敛。取极限得到所述空间的无偏性和均方界。

若给定严格节点预算 $n$，选 $N$ 与 $n$ 固定比例，即可把上界写成 $C_{r,d}n^{-r-1/2}$。与第86章的确定性规则相比，这个随机均方估计不仅额外获得半阶，也没有原来的对数因子。它是对每个输入先求随机误差再取函数类最坏情形的估计，不是说每个随机格同时对所有函数都满足同样的确定性误差。

作为简单后果，对固定 $f$，由 Markov 不等式，

$$
\mathbb P(|Q-I|>t)\le \min\left(1,\frac{C_{r,d}^2N^{-2r-1}\|f\|_{H_{\rm mix}^r}^2}{t^2}\right),\qquad t>0.
$$

下一章用平滑变量替换去除边界零条件，并证明随机点取样算法在这类光滑性空间中无法普遍超过上述指数。

## 习题

<div data-mb-exercise="ch87-ex01">

写出 $d=2$、$y=(-2,5)$ 时随机点 $\operatorname{diag}(U)y$ 的密度盒与密度常数，核对积分总质量为一。

</div>
<div data-mb-exercise="ch87-ex02">

直接从盒计数证明密度引理还可推广到 $U_i$ 独立均匀于 $[1,b]$（$b>1$）。给出关于 $b,d$ 的显式密度常数。

</div>
<div data-mb-exercise="ch87-ex03">

设 $\widehat f$ 是零延拓连续函数的 Fourier 变换。假定紧支撑光滑起步并使用稠密性，证明固定膨胀后的条件均方公式仍适用于 $H_{\rm mix,0}^r$；说明均匀平移与膨胀独立在证明中分别起什么作用。

</div>
<div data-mb-exercise="ch87-ex04">

若只使用一个公共膨胀随机变量 $U_1=\cdots=U_d$，说明第87.3节中的绝对连续密度论证在 $d\ge2$ 时无法成立。构造一个非负可测 $h$ 使相应积分上界失败。

</div>
<div data-mb-exercise="ch87-ex05">

取 $k$ 个完全独立的规则平均为 $\overline Q$，证明它仍无偏、方差减为原来的 $1/k$；若总节点预算为 $n$ 且每个规则规模为 $N\asymp n/k\ge1$，求由本章得到的误差上界关于 $k,n$ 的依赖。

</div>

[本章习题解答](SOLUTIONS.md#第八十七章)
