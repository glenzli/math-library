# 第三十三章　很大的 Gaussian 链回转半径主要来自第一模式

小回转半径要求许多模式同时压缩。反过来，当平方回转半径异常大时，最大的协方差特征值允许某一个低频模式以较小的 Gaussian 指数代价获得同样的平方幅度。本章严格计算开链和环链的大值概率尾，包括指数率、多项式因子和首常数。第一模式决定指数率和幂次，但高模式仍改变首常数，因此不能把尾概率简单等同于第一模式的尾概率。

## 33.1　抽取最大的特征值及其重数

沿用 $Q=qL$，统一把 (32.1) 写成
$$
 X=\gamma\sum_{n\ge1}\frac{W_n}{n^2}
 =G+Y,\quad
 G=\gamma W_1,\quad Y=\gamma\sum_{n\ge2}\frac{W_n}{n^2},
 \tag{33.1}
$$
其中 $W_n$ 独立且同为 $\chi^2_\nu$ 分布。对开链 $\gamma=Q/\pi^2,\nu=d$；对环链 $\gamma=Q/(4\pi^2),\nu=2d$。令 $k=\nu/2>0$，$\rho=1/(2\gamma)>0$。独立变量 $G,Y$ 均非负，$G$ 为形状参数 $k$、率参数 $\rho$ 的 Gamma 随机变量，其密度
$$
 f_G(t)=\frac{\rho^k}{\Gamma(k)}t^{k-1}e^{-\rho t},
 \quad t>0 .
 \tag{33.2}
$$
$Y$ 不含最大特征值，故其指数矩的存在区间比 $G$ 的更大。

**引理 33.1（剩余模式的指数矩）。** 对 $0\le h<4\rho$，
$$
 \mathbb E e^{hY}=\prod_{n\ge2}
 \left(1-\frac{h}{\rho n^2}\right)^{-k}<\infty,
 \qquad
 \mathbb E e^{\rho Y}=2^k.
 \tag{33.3}
$$

**证明。** 对有限和由独立性及正态积分，$\mathbb E e^{sW_n}=(1-2s)^{-\nu/2}$（$s<1/2$）。对于 $h<4\rho$，$2h\gamma/n^2=h/(\rho n^2)<1$ 对所有 $n\ge2$ 成立。乘积对数为 $-k\sum_{n\ge2}\log(1-h/(\rho n^2))$，其尾项为 $O(n^{-2})$，因此收敛为有限数。由于 $h\ge0$，有限和指数单调增加，可用单调收敛得到期望等于此乘积。在 $h=\rho$ 的情况下，
$$
 \prod_{n=2}^N\left(1-\frac1{n^2}\right)
 =\prod_{n=2}^N\frac{(n-1)(n+1)}{n^2}
 =\frac{N+1}{2N}\longrightarrow\frac12 .
$$
取 $-k$ 次幂得到 $2^k$。证毕。

## 33.2　Gamma 尾的基本渐近

**引理 33.2（任意正形状参数的 Gamma 尾）。** 若 $G$ 具有 (33.2) 的密度，则
$$
 T_G(x)=\mathbb P(G>x)
 \sim D x^{k-1}e^{-\rho x},
 \qquad D=\frac{\rho^{k-1}}{\Gamma(k)}
 \quad(x\to\infty).
 \tag{33.4}
$$
并且存在 $M>0$，对 $u\ge0$，
$$
 T_G(u)\le M(1+u^p)e^{-\rho u},
 \quad p=\max(k-1,0).
 \tag{33.5}
$$
在 $p=0$ 的情形将 $1+u^p$ 理解为常数二，包括 $u=0$。

**证明。** 将密度在 $[x,\infty)$ 积分，令 $t=x+w$，
$$
 \frac{T_G(x)}{x^{k-1}e^{-\rho x}}
 =\frac{\rho^k}{\Gamma(k)}
 \int_0^\infty (1+w/x)^{k-1}e^{-\rho w}dw.
$$
对 $x\ge1$，当 $k<1$ 时幂因子不超过一，当 $k\ge1$ 时不超过 $(1+w)^{k-1}$。两者乘指数函数皆可积，故支配收敛给积分极限 $1/\rho$，证明 (33.4)。由该渐近式，$u\ge1$ 有 $T_G(u)\le M_1 u^{k-1}e^{-\rho u}$，选足够大的 $M_1$ 还能覆盖有限区间。又在 $0\le u\le1$ 上 $T_G(u)\le1\le e^\rho e^{-\rho u}$，合并并令 $p=\max(k-1,0)$ 即得 (33.5)。证毕。

## 33.3　高模式校正首常数的卷积定理

**定理 33.3（带额外指数矩的 Gamma 卷积尾）。** 设 $G$ 为 (33.2) 的 Gamma 变量，$Y\ge0$ 独立于 $G$，并存在 $\eta>0$ 使 $\mathbb E e^{(\rho+\eta)Y}<\infty$。则
$$
 \mathbb P(G+Y>x)\sim
 \frac{\rho^{k-1}}{\Gamma(k)}\mathbb E e^{\rho Y}\,
 x^{k-1}e^{-\rho x}.
 \tag{33.6}
$$

**证明。** 令 $T_G(u)=1$ 对 $u<0$，则由独立性
$\mathbb P(G+Y>x)=\mathbb E T_G(x-Y)$。定义归一化尺度 $h(x)=x^{k-1}e^{-\rho x}$，把期望分为 $Y\le x/2$、$x/2<Y\le x$、$Y>x$。

在第一部分，对任意固定 $y\ge0$，当 $x\to\infty$ 时由 (33.4)
$$
 \frac{T_G(x-y)}{h(x)}
 =
 \frac{T_G(x-y)}{(x-y)^{k-1}e^{-\rho(x-y)}}
 (1-y/x)^{k-1}e^{\rho y}
 \longrightarrow De^{\rho y}.
$$
若 $0\le y\le x/2$、$x\ge2$，第一项一致有界，第二个幂因子由 $\max(1,2^{1-k})$ 控制，因此归一化的积分被 $M_2 e^{\rho Y}$ 控制。支配收敛给第一部分极限 $D\mathbb E e^{\rho Y}$。

第二部分应用 (33.5)，$0\le x-Y<x/2$。其归一化期望至多为
$$
 \begin{aligned}
 &M x^{1-k}(1+x^p)
 \mathbb E[e^{\rho Y}\mathbf1_{\{Y>x/2\}}]\\
 &\qquad\le M x^{1-k}(1+x^p)e^{-\eta x/2}
                  \mathbb E e^{(\rho+\eta)Y},
 \end{aligned}
$$
趋于零。第三部分至多为
$$
 \frac{\mathbb P(Y>x)}{h(x)}
 \le x^{1-k}e^{-\eta x}\mathbb E e^{(\rho+\eta)Y}
 \longrightarrow0.
$$
此分段处理还覆盖 $0<k<1$；若直接对 $(1-y/x)^{k-1}$ 使用全区间一致有界假设，就会在 $y$ 接近 $x$ 时出错。因此三个部分合并确立 (33.6)。证毕。

## 33.4　开链与环链的完整大值渐近

**定理 33.4（Gaussian 链平方回转半径的大偏差尾）。** 对 (33.1) 的任一模型，
$$
 \mathbb P(X>x)\sim
 \frac{2^k\rho^{k-1}}{\Gamma(k)}
 x^{k-1}e^{-\rho x} .
 \tag{33.7}
$$
在两种模型中显式为
$$
 \begin{aligned}
 \mathbb P(A>x)&\sim
 \frac{2^{d/2}}{\Gamma(d/2)}
 \left(\frac{\pi^2 x}{2Q}\right)^{d/2-1}
 e^{-\pi^2 x/(2Q)},\\
 \mathbb P(C>x)&\sim
 \frac{2^d}{\Gamma(d)}
 \left(\frac{2\pi^2 x}{Q}\right)^{d-1}
 e^{-2\pi^2 x/Q}.
 \end{aligned}
 \tag{33.8}
$$

**证明。** 引理33.1允许选取 $\eta=\rho$，因为 $2\rho<4\rho$，且 $\mathbb E e^{\rho Y}=2^k$。代入定理33.3即可得 (33.7)。再代入各模型的 $\gamma,\nu$ 和 $\rho=1/(2\gamma),k=\nu/2$ 得 (33.8)。证毕。

特别地，
$$
 \lim_{x\to\infty}\frac1x\log\mathbb P(A>x)
 =-\frac{\pi^2}{2Q},\qquad
 \lim_{x\to\infty}\frac1x\log\mathbb P(C>x)
 =-\frac{2\pi^2}{Q}.
 \tag{33.9}
$$
两种尾的指数率相差四倍。在原点的主对数率却相同，这是第三十二章与本章的互补结论：极端压缩取决于所有高频模式的谱渐近，而极端扩展由最大的特征值控制。闭环的最大特征值是开链的四分之一，其重数则为两倍。

现在比较仅取 $G$ 的截断。由 (33.4)、(33.7)，
$$
 \lim_{x\to\infty}\frac{\mathbb P(X>x)}{\mathbb P(G>x)}=2^k>1 .
 \tag{33.10}
$$
所以第一模式已经给出正确的指数率以及幂次，但略去高模式会漏掉显式因子 $2^k$。这与第三十二章有限截断连指数率也不保留的现象不同。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　有限模式尾常数。** 在 (33.1) 中只保留 $1\le n\le N$，求 $\mathbb P(X_N>x)$ 的首常数，并验证 $N=1$ 给 Gamma 原本的常数。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　大值尾的二维情形。** 取 $d=2,Q=1$。分别写出开链与环链大值概率的精确渐近等价式。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　比较归一化形状。** 对 $Y_A=A/\mathbb EA$、$Y_C=C/\mathbb EC$ 分别求 $\lim_{x\to\infty}x^{-1}\log\mathbb P(Y>x)$，比较指数率绝对值的比例。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　加入一个独立确定下界。** 设 $Y=y_0\ge0$ 为常数，直接由 Gamma 尾证明 (33.6)，并验证首常数中的 $e^{\rho y_0}$。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　最大模式的矩母函数边界。** 对 (33.1) 的完整变量 $X$ 与尾项 $Y$，求 $\mathbb E e^{hX}$、$\mathbb E e^{hY}$ 分别在哪些非负 $h$ 有限，说明为何在边界点也发散。

</div>

[查看本章题解](SOLUTIONS.md#第三十三章)
