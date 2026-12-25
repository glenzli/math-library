# 第二十六章　样本协方差的对数行列式，为什么在快成方阵时更不稳定

样本协方差的行列式把各方向的伸缩连乘在一起。一个很小的方向就能拉低整体，取对数后，这些影响会相加。Bartlett 分解恰好提供另一组互相独立的正数因子，所以不必逐一跟踪相关特征值，也能算出对数行列式的方差。本章比较两个维数制度：行数仍明显多于列数，和行、列几乎一样多。

## 26.1 把对数行列式写成独立和

沿用[第二十四章](24_gaussian_gram_bartlett_factorization_and_determinant_moments.md)的尺度：$X$ 是 $m\times n$ 标准高斯矩阵，$m\ge n$；实、复情形分别记 $\kappa=1/2,1$，复标准正态的模平方均值为一。令 $W=X^*X$，$a_j=\kappa(m-j+1)$。由 Bartlett 分解，可在分布上写
$$
 L_{m,n}=\log\det(W/m)
      =\sum_{j=1}^n\left[\log G_j-\log(\kappa m)\right],
 \qquad  G_j\sim \operatorname{Gamma}(a_j,1)\text{ 独立}.
 \tag{26.1}
$$
这里的 Gamma 第二参数为尺度。在 $t>-a_j$ 时，直接对密度积分给 $\mathbb Ee^{t\log G_j}=\Gamma(a_j+t)/\Gamma(a_j)$，所以对数矩母函数是两项 $\log\Gamma$ 的差。

记 $\psi(a)=(\log\Gamma)'(a)$，$\psi_r(a)=\psi^{(r)}(a)$。逐项求导得精确均值、方差
$$
 \mu_{m,n}=\sum_{j=1}^n [\psi(a_j)-\log(\kappa m)],
 \qquad v_{m,n}=\sum_{j=1}^n \psi_1(a_j).
 \tag{26.2}
$$
若 $U_j=\log G_j-\psi(a_j)$，则它的四阶中心矩为
$$
 \mathbb E U_j^4=\psi_3(a_j)+3\psi_1(a_j)^2 .
 \tag{26.3}
$$
这来自将中心化对数矩母函数指数化：四阶项由原来的四阶累积量与两份二阶累积量产生，不能把后者漏掉。

## 26.2 每份因子的方差随自由度怎样缩小

由 Gamma 的 Euler 乘积
$1/\Gamma(a)=a e^{\gamma a}\prod_{\ell\ge1}(1+a/\ell)e^{-a/\ell}$，
对数化后两次、四次求导，可得
$$
 \psi_1(a)=\sum_{\ell\ge0}\frac1{(a+\ell)^2},\qquad
 \psi_3(a)=6\sum_{\ell\ge0}\frac1{(a+\ell)^4}.
 \tag{26.4}
$$
相关导数级数在 $a>0$ 的紧区间上一致收敛。将单调正项与从零到无穷的积分比较，得到
$$
 \frac1a\le\psi_1(a)\le\frac1a+\frac1{a^2},
 \qquad
 0<\psi_3(a)\le6\left(\frac1{3a^3}+\frac1{a^4}\right).
 \tag{26.5}
$$
因此对 $a\ge1/2$，有 $\mathbb EU_j^4\le C/a_j^2$，其中 $C$ 为某个与维数无关的常数。

## 26.3 两种维数制度，同一种标准化但不同大小

**定理 26.1（对数行列式的正态波动）。** 令 $m\to\infty$。在下述任一制度下，
$$
 \frac{L_{m,n}-\mu_{m,n}}{\sqrt{v_{m,n}}}
 \ \Longrightarrow\ N(0,1).
 \tag{26.6}
$$
若 $n/m\to c\in(0,1)$，则 $v_{m,n}\to-\kappa^{-1}\log(1-c)$。若 $m-n$ 是固定非负整数，则 $v_{m,n}=\kappa^{-1}\log m+O(1)$。

**证明。** 将 $a_j$ 重排为 $\kappa r$，$r=m-n+1,\ldots,m$。由（26.5），$v_{m,n}$ 与 $\kappa^{-1}\sum_r r^{-1}$ 相差 $O(\sum_r r^{-2})$。在第一种制度，小端与 $m$ 同量级，后一个和为 $O(1/m)$，前一个调和和通过积分夹逼趋 $-\log(1-c)$。在第二种制度，小端固定，调和和为 $\log m+O(1)$，而平方倒数的和有界。

由（26.3）、（26.5），四阶中心矩之和也至多为常数乘 $\sum_r r^{-2}$。在第一种制度它趋零，方差总和却趋正数；在第二种制度它有界，方差总和却趋无穷。故两种情况下，四阶矩之和除以 $v_{m,n}^2$ 都趋零，独立三角数组的 Lyapunov 中心极限定理适用，给（26.6）。

例如列数约为行数的一半时，实矩阵的对数行列式方差趋于 $2\log2$，复矩阵趋于 $\log2$。靠近方阵时，末尾正交残差的维数越来越低，方差不再有固定上限。这里始终按（26.2）的精确均值中心化，不把仅给出主数量级的近似误当成足够准确的中心。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 在 $m=n=2$ 的复情形，写出（26.2）的均值与方差。可用 $\Gamma(x+1)=x\Gamma(x)$、$\psi(1)=-\gamma$ 及 $\psi_1(1)=\pi^2/6$。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 当 $n/m\to 3/4$ 时，分别给出实、复情形的方差极限。为什么两者不能用同一个方差作标准化？

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 若一个中心随机变量的对数矩母函数在零附近展开为 $\kappa_2t^2/2+\kappa_3t^3/6+\kappa_4t^4/24+o(t^4)$，推出其四阶矩为 $\kappa_4+3\kappa_2^2$，核对（26.3）。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 对 $m=n$ 的实情形，用（26.5）直接证明 $v_{m,m}/\log m\to2$，并说明为什么四阶 Lyapunov 比值仍趋零。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 若列数 $n$ 固定而 $m\to\infty$，用（26.5）求方差的首阶，并证明不标准化的 $L_{m,n}-\mu_{m,n}$ 在均方意义下趋零。

</div>
