# 第一百六十八章 Lattès 轨道的中心极限定理：逆向鞅分解与精确方差

第167章建立了 Lattès 轨道平均的集中不等式。下面利用转移算子的 Lipschitz 收缩，构造条件均值为零的逆向鞅差分解，通过条件方差的收敛及特征函数方法证明中心极限定理。相应的渐近方差可由鞅差的平方积分及观测的时间相关级数表示。

## 168.1 转移算子、复合算子和规范化

沿用前面的 Lattès 模型，设 $X=\mathbb P^1$ 带平坦商距离 $d_Q$，直径 $D_Q$，$T=R_c$，复乘倍率 $|c|>1$，记 $\rho=1/|c|$。$\mu$ 是环面 Haar 概率经符号商推前的平衡概率。记 $Uf=f\circ T$，$P$ 为计重逆像平均。第165章的对偶关系及第167章的配对证明给

$$
PU=I,\qquad
\int Pg\,h\,d\mu=\int g\,Uh\,d\mu,\qquad
\operatorname{Lip}(P^kg)\le\rho^k\operatorname{Lip}(g).
$$

其中积分对偶适用于有界 Borel 测试，可由对连续函数的对偶通过有限测度唯一性和有界单调类定理扩展。尤其 $\int Pg\,d\mu=\int Ug\,d\mu=\int g\,d\mu$。由于 $T$ 在商距离下 Lipschitz 常数至多 $|c|$（直接提升至环面，乘法扩大 $|c|$ 倍后取最短商距离），$U$ 也保持 Lipschitz 性。

设 $f:X\to\mathbb R$ 为 Lipschitz 函数，且已中心化，即 $\mu(f)=0$；一般情形先减去均值。记 $L=\operatorname{Lip}(f)$。由第167章的一致衰减估计，有 $\|P^kf\|_\infty\le D_Q L\rho^k$。故级数

$$
h=\sum_{k=1}^{\infty}P^kf
$$

在一致范数绝对收敛，且 $\operatorname{Lip}(h)\le L\rho/(1-\rho)$。由 $P$ 在一致范数的连续性，$h=Pf+Ph$。定义

$$
m=f+h-Uh,\qquad Pm=Pf+Ph-h=0 .
$$

所得 $m$ 为实值 Lipschitz 函数。原和式分解为

$$
S_nf=\sum_{j=0}^{n-1}U^jf
=\sum_{j=0}^{n-1}U^jm+U^nh-h .
$$

余项的一致范数至多为 $2\|h\|_\infty$，与轨道长度无关。因此除以 $\sqrt n$ 后该余项趋于零，渐近分布由 $m$ 的鞅差和决定。

积分保持性与一致收敛还给 $\mu(h)=0$ 及 $\mu(m)=0$。若 $f$ 未中心化，以下中心极限定理须对 $\sum_{j=0}^{n-1}(f\circ T^j-\mu(f))$ 而非对未减均值的和式应用。

## 168.2 逆向条件均值和精确方差

在概率空间 $(X,\mu)$ 上令 $\mathcal G_j=T^{-j}\mathcal B(X)$，构成递减的 σ-代数序列。对任意有界 Borel 函数 $g$，有

$$
\mathbb E_\mu[U^jg\mid\mathcal G_{j+1}]=U^{j+1}Pg .
$$

验证该式时，取 $U^{j+1}\psi$ 为测试函数。由不变性及对偶关系，

$$
\int U^jg\, U^{j+1}\psi\,d\mu
=\int g\,U\psi\,d\mu
=\int Pg\,\psi\,d\mu
=\int U^{j+1}(Pg\,\psi)\,d\mu .
$$

而右端函数 $U^{j+1}Pg$ 可测于 $\mathcal G_{j+1}$；取指标测试 $\psi$ 即验证条件期望。特别地，$Pm=0$ 蕴含 $U^jm$ 在未来 σ-代数 $\mathcal G_{j+1}$ 下条件均值为零。所以对 $i<j$，$U^jm$ 可测于 $\mathcal G_{i+1}$，有 $\int U^im\,U^jm\,d\mu=0$。同时每项平方期望相同，令

$$
\sigma^2=\int m^2\,d\mu,\qquad
\left\|\sum_{j=0}^{n-1}U^jm\right\|_2^2=n\sigma^2 .
$$

由原和式和有界余项的分解，三角不等式给

$$
\left|\frac{\|S_nf\|_2}{\sqrt n}-\sigma\right|
\le\frac{2\|h\|_\infty}{\sqrt n}.
$$

因此 $\operatorname{Var}_\mu(S_nf)/n\to\sigma^2$；其中 $\int S_nf=0$，因为 $f$ 已中心化。

## 168.3 相关级数的另一种方差表达

记 $\gamma_k=\int f\,U^kf\,d\mu$。对 $k\ge1$，对偶和衰减给

$$
|\gamma_k|=|\int P^kf\,f\,d\mu|
\le D_Q L\rho^k\|f\|_1 .
$$

故相关绝对可和。利用不变性展开平方，

$$
\frac1n\int(S_nf)^2\,d\mu
=\gamma_0+2\sum_{k=1}^{n-1}(1-k/n)\gamma_k .
$$

由支配收敛及第2节方差极限，

$$
\boxed{\sigma^2=\int f^2\,d\mu+2\sum_{k\ge1}\int f\,(f\circ T^k)\,d\mu .}
$$

这一等式称为相关级数（Green–Kubo 型）表达式。各相关项不必具有相同符号，方差的非负性由 $\sigma^2=\int m^2$ 保证。又由于 $\sum k|\gamma_k|<\infty$，有限样本方差具有一致误差界：

$$
\left|\int(S_nf)^2\,d\mu-n\sigma^2\right|
\le 2\sum_{k\ge1}k|\gamma_k| .
$$

事实上，两式之差为 $-2\sum_{k<n}k\gamma_k-2n\sum_{k\ge n}\gamma_k$，而尾部的 $n$ 可由 $k$ 控制。该误差界利用了指数相关衰减。

在取相关级数极限时，可将权系数定义为 $(1-k/n)_+$，其中下标 $+$ 表示正部。该系数对每个 $k$ 趋于一且介于零和一之间，故绝对可和的相关序列给出支配项，保证极限与求和可交换。

## 168.4 条件方差的自平均

对固定 $n$，反转顺序，定义

$$
X_{n,j}=\frac{U^{n-j}m}{\sqrt n},\quad
\mathcal F_{n,j}=\mathcal G_{n-j},\qquad j=1,\ldots,n,
$$

并令 $\mathcal F_{n,0}=\mathcal G_n$。这给每行递增的过滤，且 $X_{n,j}$ 条件均值为零，$|X_{n,j}|\le K/\sqrt n$，其中 $K=\|m\|_\infty$。其条件方差 $v_{n,j}$ 由第2节对 $m^2$ 的公式得到

$$
v_{n,j}=\mathbb E[X_{n,j}^2\mid\mathcal F_{n,j-1}]
=\frac1n U^{n-j+1}P(m^2),\qquad
V_n=\sum_{j=1}^nv_{n,j}
=\frac1n\sum_{k=1}^nU^kP(m^2).
$$

定义 $a=P(m^2)-\sigma^2$。因为 $m$ Lipschitz 有界，所以 $a$ 亦 Lipschitz 有界，且 $\mu(a)=0$。用第3节展开平方及指数相关界，有

$$
\left\|V_n-\sigma^2\right\|_2^2
=\frac1{n^2}\left\|\sum_{k=1}^nU^ka\right\|_2^2
\le\frac{1}{n}\left(\|a\|_2^2+
2D_Q\operatorname{Lip}(a)\|a\|_1\frac{\rho}{1-\rho}\right).
$$

因此 $V_n\to\sigma^2$ 于 $L^2$ 中成立，从而亦依概率收敛。另有 $V_n\le K^2$。上述结论直接由转移算子的收缩和相关估计得到，无需独立性假设。

具体地，$|m(x)^2-m(y)^2|\le2K\operatorname{Lip}(m)d_Q(x,y)$，故 $\operatorname{Lip}(a)\le2\rho K\operatorname{Lip}(m)$。这保证条件方差观测函数满足第3节相关界所需的正则性；其积分为零则由积分保持性得到。

## 168.5 用条件特征函数证明中心极限定理

固定实数 $\theta$，记行内和 $A_j=\sum_{i=1}^j X_{n,i}$，以及部分条件方差 $V_{n,j}=\sum_{i=1}^jv_{n,i}$。对实 $x$ 使用 $e^{i\theta x}$ 在零点的 Taylor 余项估计，$|e^{i\theta x}-1-i\theta x+\theta^2x^2/2|\le|\theta x|^3/6$。于是

$$
\mathbb E[e^{i\theta X_{n,j}}\mid\mathcal F_{n,j-1}]
=1-\frac{\theta^2}{2}v_{n,j}+O_\theta(K^3n^{-3/2}),
$$

其中余项的确定上界对全部 $j$ 一致。设

$$
Z_j=\exp(i\theta A_j+\tfrac{\theta^2}{2}V_{n,j}),\qquad Z_0=1 .
$$

由条件方差的可预测性，乘以 $e^{\theta^2v_{n,j}/2}$ 后，上述条件特征函数等于 $1+O_{\theta,K}(n^{-3/2})$（因为 $v_{n,j}\le K^2/n$，额外的二次误差为 $O(n^{-2})$）。于是

$$
\mathbb E[Z_j\mid\mathcal F_{n,j-1}]
=Z_{j-1}(1+\varepsilon_{n,j}),\qquad
|\varepsilon_{n,j}|\le C_{\theta,K}n^{-3/2}.
$$

并且 $|Z_j|\le e^{\theta^2K^2/2}$，所以求期望后逐步相减求和得到 $|\mathbb E Z_n-1|\le C'_{\theta,K}/\sqrt n\to0$。由于 $V_n$ 有界并依概率趋于 $\sigma^2$，连续函数 $e^{-\theta^2V_n/2}$ 在 $L^1$ 中趋于 $e^{-\theta^2\sigma^2/2}$。用 $Z_n$ 的统一模界，

$$
\mathbb E e^{i\theta A_n}
=\mathbb E[Z_ne^{-\theta^2 V_n/2}]
=e^{-\theta^2\sigma^2/2}\mathbb E Z_n+o(1)
\longrightarrow e^{-\theta^2\sigma^2/2}.
$$

第1节有界余项使 $S_nf/\sqrt n$ 与 $A_n$ 的特征函数差不超过 $2|\theta|\|h\|_\infty/\sqrt n$。最后由 Lévy 特征函数连续性定理（标准概率论输入：点态收敛到在零连续的概率特征函数蕴含弱收敛）得到

$$
\boxed{\frac{1}{\sqrt n}\sum_{j=0}^{n-1}f(T^jZ)
\ \xrightarrow{\ d\ }\ \mathcal N(0,\sigma^2),\qquad Z\sim\mu.}
$$

若 $\sigma^2=0$，极限正态分布理解为退化的点质量 $\delta_0$。这里的概率分布由按 $\mu$ 选取的随机初点诱导，并非每个固定初点上都有这样的分布结论。下一章讨论 $\sigma^2=0$ 的判别，包括 Fourier 展开与周期轨道条件。

## 习题

<div data-mb-exercise="ch168-ex01">

证明规范化级数 $h$ 的一致收敛和 Lipschitz 界，构造满足 $Pm=0$ 的 $m$，并给出原和式的有界余项。

</div>

<div data-mb-exercise="ch168-ex02">

证明递减 σ-代数上的条件期望公式及不同时间鞅差的正交性，导出渐近方差的非负表示。

</div>

<div data-mb-exercise="ch168-ex03">

由相关衰减导出 Green–Kubo 型方差公式，并证明有限样本方差与 $n\sigma^2$ 的差有一致常数上界。

</div>

<div data-mb-exercise="ch168-ex04">

构造反序鞅差和可预测条件方差，证明 $V_n$ 的均方误差为 $O(n^{-1})$。

</div>

<div data-mb-exercise="ch168-ex05">

详细证明 Taylor 指数补偿过程的期望趋于一，再利用条件方差自平均及有界余项得到中心极限定理。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十八章)
