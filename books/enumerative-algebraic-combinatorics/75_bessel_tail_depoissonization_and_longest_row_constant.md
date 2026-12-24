# 第七十五章　从离散 Bessel 核控制最右粒子：最长行的精确常数二

此前的形状定理已经把最长行归一化长度从下方推到二，却不能排除图边缘存在细长的一条尾巴。上一章的离散 Bessel 核恰好记录了这一尾巴是否存在，因为第一行长度减一就是最右粒子的位置。只要证明在 $(2+\varepsilon)t$ 以右的粒子期望数很小，就可以不必分析整个点过程而控制最长行。Bessel 系数的 Laurent 生成函数提供了一个简单但关键的圆周估计，在超过二倍参数的位置产生指数小的尾界。最后通过单调增长耦合去除 Poisson 化，这个上界与先前下界相合，严格证明最长行的 $\sqrt n$ 归一化极限确为二。

## 75.1 正方向 Bessel 系数的圆周界

回顾[离散 Bessel 核](74_infinite_plancherel_projection_discrete_bessel_kernel.md)中的生成函数
$$
 J_m(2t)=[z^m]e^{t(z-z^{-1})}.
$$
对任一半径 $r>1$ 的圆周，Laurent 系数的 Cauchy 积分公式给
$$
 |J_m(2t)|\le r^{-m}\max_{|z|=r}|e^{t(z-z^{-1})}|.
$$
在圆周上写 $z=re^{i\varphi}$，其实部为
$\operatorname{Re}(z-z^{-1})=(r-r^{-1})\cos\varphi$，最大值为 $r-r^{-1}$。故
$$
 |J_m(2t)|\le r^{-m}\exp(t(r-r^{-1})).
$$
写 $r=e^s$，$s>0$，得到
$$
 |J_m(2t)|\le \exp(2t\sinh s-ms).
$$
给定 $\delta>0$，由于 $\lim_{s\downarrow0}2\sinh s/s=2$，可选一个固定 $s>0$ 使 $2\sinh s<(2+\delta)s$。记
$$
 c=(2+\delta)s-2\sinh s>0.
$$
则当整数 $L\ge(2+\delta)t$ 且 $j\ge1$ 时，
$$
 |J_{L+j}(2t)|\le e^{-ct}e^{-sj}.
$$
此界对固定的 $\delta,s$ 一致适用。它刻画的是线性参数尺度外侧的指数衰减，不是临界位置附近的精细波动估计。

## 75.2 用一点相关函数控制最右粒子

Poisson 化 Plancherel 分布的粒子集合为 $X(\lambda)=\{\lambda_i-i:i\ge1\}$，其最右粒子为 $\lambda_1-1$。给定整数 $L$，记
$$
 N_L(\lambda)=\#\{x\in X(\lambda):x\ge L\}.
$$
对正方向半直线，这个数量在每个有限杨图样本中都有限。将占用指示变量逐点求和，由单调收敛和一点相关公式，
$$
 \mathbb E_t N_L
 =\sum_{x=L}^\infty K_t(x,x)
 =\sum_{x=L}^\infty\sum_{j=1}^\infty J_{x+j}(2t)^2.
$$
所有求和项非负，故交换顺序合法。令 $m=x+j$，对每个 $m\ge L+1$，存在 $m-L$ 种 $(x,j)$，于是
$$
 \mathbb E_t N_L=\sum_{m=L+1}^\infty (m-L)J_m(2t)^2.
$$
应用上一节估计，若 $L\ge(2+\delta)t$，
$$
 \mathbb E_t N_L
 \le e^{-2ct}\sum_{j=1}^\infty j e^{-2sj}
 =e^{-2ct}\frac{e^{-2s}}{(1-e^{-2s})^2}.
$$
由 Markov 不等式，
$$
 \mathbb P_t(\lambda_1-1\ge L)
 =\mathbb P_t(N_L\ge1)
 \le C_s e^{-2ct},
 \qquad C_s=\frac{e^{-2s}}{(1-e^{-2s})^2}.
$$
因此给定任意固定 $\varepsilon>0$，取 $L=\lceil(2+\varepsilon)t\rceil-1$，对充分大的 $t$ 有 $L\ge(2+\varepsilon/2)t$。将 $\delta$ 取为 $\varepsilon/2$，便得到某些只依赖 $\varepsilon$ 的正常数 $C,c'$，使
$$
 \mathbb P_t(\lambda_1\ge(2+\varepsilon)t)
 \le C e^{-c't}.
$$
这里仅使用了核的一点信息。无需估计无穷 Fredholm 行列式即可得到充分强的上侧尾界。

## 75.3 通过单调增长去 Poisson 化

令 $\lambda^{(n)}$ 为从空图开始的 Plancherel 增长过程。由增长定义，杨图随 $n$ 按包含单调增大，因而第一行长度 $\lambda_1^{(n)}$ 非减。前章的 Poisson 化测度可以通过取一个与增长过程独立的 Poisson 随机时刻 $N$ 实现：若 $N$ 的均值为 $t^2$，则 $\lambda^{(N)}$ 在条件 $N=k$ 时服从 $\pi_k$，所以其分布就是 $\mathbb P_t$。

固定 $\varepsilon>0$。取 $\delta>0$ 充分小，使
$$
 (2+\varepsilon)/\sqrt{1+\delta}>2+\varepsilon'
$$
对某个 $\varepsilon'>0$ 成立。让 $N$ 独立于增长过程，且 $N\sim\operatorname{Poisson}((1+\delta)n)$，所以 $t=\sqrt{(1+\delta)n}$。如果 $N\ge n$，则 $\lambda_1^{(N)}\ge\lambda_1^{(n)}$。因此
$$
\begin{aligned}
 \Pr(\lambda_1^{(n)}\ge(2+\varepsilon)\sqrt n)
 &\le \Pr(N<n)
 +\Pr(\lambda_1^{(N)}\ge(2+\varepsilon)\sqrt n)\\
 &\le \Pr(N<n)
 +\mathbb P_t(\lambda_1\ge(2+\varepsilon')t).
\end{aligned}
$$
第二项由上一节为 $O(e^{-c'\sqrt n})$。对第一项，可用 Poisson 负方向的指数矩：
$$
 \Pr(N<n)\le e^{sn}\mathbb E e^{-sN}
  =\exp\bigl(sn+(1+\delta)n(e^{-s}-1)\bigr).
$$
取 $s=\log(1+\delta)>0$，指数变成
$n(\log(1+\delta)-\delta)<0$。故两项均趋于零，且得到固定 $\varepsilon$ 上的指数上尾界。

结合[第七十一章宏观形状给出的下侧界](71_young_shape_area_bulk_row_limits_and_edge_boundary.md)，
$$
 \Pr\left(\left|\lambda_1^{(n)}/\sqrt n-2\right|
                                      >\varepsilon\right)\longrightarrow0.
$$
所以 Plancherel 分布下最长行的精确归一化极限终于得到：
$$
 \boxed{\displaystyle\lambda_1^{(n)}/\sqrt n\xrightarrow{\mathrm P}2.}
$$
由图形转置保持 Plancherel 权重，最长列也有同样极限。通过排列 RSK，均匀随机排列的最长递增子序列长度除以 $\sqrt n$ 也在概率中趋于二。

证明中，上侧界来自离散 Bessel 系数在 $m>(2+\varepsilon)t$ 区域的指数估计，下侧界来自内部宏观形状，去 Poisson 化仅使用增长单调性。因此这里严格证明的是极限常数，不是更细的 $n^{1/6}$ 边缘波动极限；后者需分析临界位置附近的核及相应行列式收敛。

## 习题

<div data-mb-exercise="ch75-ex01">

对 $J_m(2t)=[z^m]e^{t(z-z^{-1})}$，从 Laurent 系数的 Cauchy 积分公式推导 $|J_m(2t)|\le\exp(2t\sinh s-ms)$（$s>0$）。

</div>

<div data-mb-exercise="ch75-ex02">

给定 $\delta=1$，说明为何存在 $s>0$ 使 $2\sinh s<3s$。对选定的任意这样 $s$，写出所有 $m\ge3t+j$（$j\ge1$）的指数上界。

</div>

<div data-mb-exercise="ch75-ex03">

从一点相关公式出发，证明 $\mathbb E_t N_L=\sum_{m>L}(m-L)J_m(2t)^2$。然后将上一题式的系数界代入，计算几何级数加权和。

</div>

<div data-mb-exercise="ch75-ex04">

令 $N\sim\operatorname{Poisson}((1+\delta)n)$，用指数矩推导
$\Pr(N<n)\le\exp(n(\log(1+\delta)-\delta))$。说明指数为何严格为负。

</div>

<div data-mb-exercise="ch75-ex05">

固定 $\varepsilon>0$，给出一个具体的 $\delta>0$ 使 $(2+\varepsilon)/\sqrt{1+\delta}>2$，再说明如何利用增长的单调性和 Poisson 化尾界得到固定秩最长行的上侧界，并与下侧界共同给出概率收敛。

</div>
