# 第四百三十七章　Cayley 图游走与有限交换群 Fourier 分解：怎样由一步增量读出整个混合过程？

在任意有限图上，求随机游走的所有特征函数可能非常困难；然而，一张图若由群的平移结构生成，那么不同顶点的局部转移方式完全相同，可以将一步增量与当前顶点分离。此时反复游走就对应于对一步增量分布进行卷积。对于有限交换群，群上的字符恰好把卷积化为逐个标量相乘，于是我们能够直接由增量分布算出长时间的概率分布。这个方法不要求增量选择具有对称性，也能解释为何某些周期性或偏向性使游走难以混合。本章从有限群上的卷积出发，严格推导 Fourier 谱公式，并以惰性环图为例得到正确的平方级混合尺度。

## 437.1 群上的平移随机游走

设有限群 $\Gamma$ 按乘法记号表示，单位元为 $e$，取概率分布 $\mu$ 于 $\Gamma$。从固定 $x$ 出发，每步独立选增量 $S_t$ 服从 $\mu$，定义

$$
 X_0=x,\qquad X_t=X_{t-1}S_t=xS_1\cdots S_t.
$$

转移概率为 $P(x,y)=\mu(x^{-1}y)$。这也可视为加权有向 Cayley 图上的随机游走；若 $\mu(g)=\mu(g^{-1})$，则转移矩阵对称，对应可逆游走。允许 $\mu(e)>0$，这一项对应保持原处。

平稳概率为均匀分布 $\pi(x)=1/|\Gamma|$，因为每一行转移概率和一，每一列也有

$$
 \sum_xP(x,y)=\sum_x\mu(x^{-1}y)=1
$$

（映射 $x\mapsto x^{-1}y$ 为双射）。当增量支撑生成整个群时，链不可约：任意群元素可写成支撑元素及其逆的有限乘积，而有限群中任一元素的逆都是它自身的某个非负整数次幂，所以只使用正向支撑也能到达任何群元素。反之若支撑生成真子群，则游走永远留在出发点的相应左陪集中，故不不可约。

两个独立的群取值随机变量 $U,V$ 的乘积分布由卷积给出：

$$
 (\alpha*\beta)(g)=\sum_{h\in\Gamma}\alpha(h)\beta(h^{-1}g).
$$

于是从单位元出发的时刻 $t$ 分布是 $\mu^{*t}$（约定 $\mu^{*0}=\delta_e$）；从其他 $x$ 出发的分布是左平移后的同一分布。左平移保持均匀概率，因此

$$
 d(t)=\|\mu^{*t}-\pi\|_{\mathrm{TV}}
$$

与初始顶点无关，不需再对所有顶点计算总变差最大值。

## 437.2 有限交换群上的字符

以下限制 $\Gamma$ 是有限交换群，使用加法记号，单位元为 0。最常见的坐标形式为

$$
 \Gamma=\mathbb Z_{n_1}\times\cdots\times\mathbb Z_{n_d},
 \qquad N=\prod_{j=1}^d n_j.
$$

有限交换群结构定理保证任意有限交换群可写成这样的循环群直积（此处只需要已给定的坐标表示）。对每个下标 $k=(k_1,\ldots,k_d)$，$k_j\in\mathbb Z_{n_j}$，定义字符

$$
 \chi_k(x)=\exp\!\left(2\pi i\sum_{j=1}^d\frac{k_jx_j}{n_j}\right).
$$

它满足 $\chi_k(x+y)=\chi_k(x)\chi_k(y)$，且模恒为一。设复函数内积为 $\langle f,h\rangle=N^{-1}\sum_x f(x)\overline{h(x)}$。通过各坐标的有限几何级数，

$$
 \langle\chi_k,\chi_\ell\rangle
 =\prod_{j=1}^d\frac1{n_j}
 \sum_{x_j=0}^{n_j-1}\exp(2\pi i(k_j-\ell_j)x_j/n_j)
 =\mathbf1_{\{k=\ell\}}.
$$

共有 $N$ 个字符，所以它们构成全体复函数空间的正交归一基。对每个字符，定义增量的 Fourier 系数

$$
 \widehat\mu(k)=\sum_s\mu(s)\chi_k(s).
$$

这里特意采用正指数定义。由字符的乘法性质，

$$
 (P\chi_k)(x)=\sum_s\mu(s)\chi_k(x+s)
 =\widehat\mu(k)\chi_k(x).
 \tag{437.1}
$$

因此每个字符都是转移算子的特征函数。若增量分布对称，$\widehat\mu(k)$ 为实数；若不对称，特征值可以为复数，但正交基仍然成立，因为交换群上的平移算子可同时由字符对角化。

## 437.3 Fourier 反演与混合的谱表达

给群上的概率分布 $\alpha$ 定义 $\widehat\alpha(k)=\sum_x\alpha(x)\chi_k(x)$。由字符正交关系，傅里叶反演为

$$
 \alpha(y)=\frac1N\sum_k\widehat\alpha(k)\overline{\chi_k(y)}.
$$

确实，交换两重有限和后，内层 $\sum_k\chi_k(x)\overline{\chi_k(y)}$ 等于 $N\mathbf1_{\{x=y\}}$。另外，独立性与字符乘法给

$$
 \widehat{\alpha*\beta}(k)=\widehat\alpha(k)\widehat\beta(k),
 \qquad
 \widehat{\mu^{*t}}(k)=\widehat\mu(k)^t.
$$

从单位元出发，反演式为

$$
 N\mu^{*t}(y)-1=\sum_{k\ne0}\widehat\mu(k)^t\overline{\chi_k(y)},
$$

其中常数字符的系数恒为一。取平稳内积中的平方范数，并利用共轭字符同样构成正交归一基，

$$
 \chi^2(\mu^{*t}\Vert\pi)
 =\frac1N\sum_y|N\mu^{*t}(y)-1|^2
 =\sum_{k\ne0}|\widehat\mu(k)|^{2t}.
 \tag{437.2}
$$

在 $t=0$ 时每个幂取一。由 Cauchy–Schwarz，

$$
 d(t)\le\frac12\sqrt{\sum_{k\ne0}|\widehat\mu(k)|^{2t}}.
 \tag{437.3}
$$

反过来利用任一个非零下标字符的模恒为一及其均匀均值零，

$$
 |\widehat\mu(k)|^t
 =\left|\sum_y(\mu^{*t}(y)-\pi(y))\chi_k(y)\right|
 \le 2d(t).
 \tag{437.4}
$$

于是只要 $\Gamma$ 至少有两点，定义 $\rho=\max_{k\ne0}|\widehat\mu(k)|$，得到

$$
 \tfrac12\rho^t\le d(t)\le\tfrac12\sqrt{N-1}\rho^t.
$$

如果 $\rho<1$ 则总变差趋零；若 $\rho=1$ 则总变差始终至少一半。更精确的式 (437.3) 尤其重要，因为大群上可以有大量特征值远小于 $\rho$，使用单一最差值会产生多余的规模因子。

## 437.4 周期性的字符证据

对每个 $k$，$\widehat\mu(k)$ 是复单位圆上各字符值的概率加权平均，故 $|\widehat\mu(k)|\le1$。等号成立当且仅当在增量支撑上的所有字符值彼此相同。为证明等号条件，令 $Z=\chi_k(S)$、$|Z|=1$，若 $|\mathbb EZ|=1$，则

$$
 \mathbb E|Z-\mathbb EZ|^2=1-|\mathbb EZ|^2=0,
$$

所以 $Z$ 几乎必然恒定；反之显然。如果支撑包含 0，所有这些相同字符值必为 $\chi_k(0)=1$；若支撑还生成全群，则由字符乘法性知 $\chi_k$ 在整个群上为一，只可能是 $k=0$。因此含 0 且支撑生成的增量分布满足 $\rho<1$。

若不包含 0，支撑生成也可能存在非恒定字符在支撑上恒定为其他单位复数。举例：偶数长度的环上，取增量 $\pm1$ 各一半，对字符 $\chi_{n/2}(x)=(-1)^x$，两个增量字符值都为 $-1$，故该特征值是 $-1$。每个时刻的当前位置只能落在一个奇偶类，无法趋于全环均匀分布。该障碍在 Fourier 系数里直接表现为一个没有模衰减的方向。

## 437.5 惰性环的平方级混合时间

令群为 $\mathbb Z_n$，$n\ge3$，一步以概率 $1/2$ 保持原处，以概率各 $1/4$ 向两个邻居移动。第 $k$ 个字符的特征值为

$$
 \lambda_k=\tfrac12+\tfrac14 e^{2\pi ik/n}+\tfrac14 e^{-2\pi ik/n}
 =\tfrac12(1+\cos(2\pi k/n))
 =\cos^2(\pi k/n).
$$

对 $1\le k<n$ 定义 $j=\min(k,n-k)$。在区间 $[0,\pi/2]$，正弦函数凹性给 $\sin u\ge2u/\pi$，故

$$
 1-\lambda_k=\sin^2(\pi j/n)\ge4j^2/n^2,\qquad
 \lambda_k^{2t}\le e^{-8tj^2/n^2}.
$$

每个 $j$ 至多对应两个 $k$。对 $t>0$，令 $a=e^{-8t/n^2}$，由 $j^2\ge j$ 和式 (437.3)，

$$
 d(t)\le\frac12\sqrt{2\sum_{j=1}^{\lfloor n/2\rfloor}e^{-8tj^2/n^2}}
 \le\frac12\sqrt{\frac{2a}{1-a}}.
$$

若 $a\le2\eta^2/(1+2\eta^2)$（$0<\eta<1$），右端不超过 $\eta$。所以

$$
 t_{\mathrm{mix}}(\eta)\le
 \left\lceil\frac{n^2}{8}\log\frac{1+2\eta^2}{2\eta^2}\right\rceil.
 \tag{437.5}
$$

另一方面 $\lambda_1=\cos^2(\pi/n)\in(0,1)$。由式 (437.4)，对于 $0<\eta<1/2$，

$$
 t_{\mathrm{mix}}(\eta)
 \ge \frac{\log(1/(2\eta))}{-\log(\cos^2(\pi/n))}.
 \tag{437.6}
$$

当 $n\to\infty$，Taylor 展开给 $-\log(\cos^2(\pi/n))=\pi^2/n^2+O(n^{-4})$，故固定任何 $\eta\in(0,1/2)$，精确混合阶为

$$
 t_{\mathrm{mix}}(\eta)=\Theta_\eta(n^2).
$$

如果只使用最大非平凡特征值和通用系数 $\sqrt{n-1}$，则一般上界是 $O(n^2\log n)$；这里利用完整 Fourier 谱的衰减结构去掉了不必要的 $\log n$。

## 437.6 独立坐标的乘积增量

当 $\mu$ 是循环直积各坐标分布 $\mu_j$ 的乘积时，各坐标增量相互独立，故 $\widehat\mu(k)=\prod_j\widehat{\mu_j}(k_j)$。于是把全部字符按坐标分解，

$$
 1+\chi^2(\mu^{*t}\Vert\pi)
 =\prod_{j=1}^d\left(\sum_{k_j}|\widehat{\mu_j}(k_j)|^{2t}\right).
 \tag{437.7}
$$

此处每步全部坐标独立更新，与第 430.5 节每步只随机更新一个坐标的过程不同。若每一步均匀选择一个坐标并按该坐标的分布更新，则一步 Fourier 系数反而是 $d^{-1}\sum_j\widehat{\mu_j}(k_j)$，因为它是坐标更新核的平均。譬如在 $\mathbb Z_2^d$ 上，全部坐标每步都重采均匀符号时一步即平稳，而单坐标更新的系数为 $1-|S|/d$，需要约 $(d/2)\log d$ 步。这反映了更新次数的规定不同，而不是 Fourier 方法发生了改变。

## 习题

<div data-mb-exercise="ch437-ex01">

在 $\mathbb Z_3$ 上取增量分布 $\mu(0)=1/2,\mu(1)=\mu(2)=1/4$。计算三个 Fourier 系数并给从 0 出发的 $t$ 步概率与总变差准确值。

</div>

<div data-mb-exercise="ch437-ex02">

在 $\mathbb Z_4$ 上取增量 1 和 3 各以概率 $1/2$，其他增量概率零。求 Fourier 系数，证明游走不会趋于均匀分布。改成一半概率保持、另一半概率按原核移动，求新 Fourier 系数及 $\rho$。

</div>

<div data-mb-exercise="ch437-ex03">

给 $\mathbb Z_n$ 的纯确定性增量 $a$（每步加 $a$）。求 $\widehat\mu(k)$ 的模，判断是否会混合，并求从确定初态出发时总变差的准确值（$n\ge2$）。

</div>

<div data-mb-exercise="ch437-ex04">

使用式 (437.5) 给 $n=20$ 的惰性环混合至 $\eta=1/4$ 的步数上界；用式 (437.6) 给整数步数下界。无需计算真实混合时刻。

</div>

<div data-mb-exercise="ch437-ex05">

给 $\Gamma=\mathbb Z_2\times\mathbb Z_2$，两个坐标每步分别以概率 $1/4$ 与 $1/2$ 翻转，并且二者独立。求全部四个一步 Fourier 系数、从 0 出发时 $t\ge1$ 的准确概率分布与总变差，并核对乘积公式 (437.7)。

</div>
