# 第二十一章　圆盘边缘还有点，怎么区分溢出和最外一颗

上一章的圆律说，大部分谱点落在单位圆盘里，但它没说圆盘外必定是空的。原始尺度上的圆周半径为 $\sqrt n$；在它外侧再量一段固定的径向距离，单点密度依然不为零。我们先把角度积分出去，发现打乱标签后，半径平方可用一组彼此独立但形状不同的 Gamma 变量代替。它们让边缘点数的均值和波动都能直接算出，还解释了为什么单点密度的过渡位置不能直接当成最大特征值的涨落尺度。

## 21.1 径向观测为何突然得到独立变量

沿用[上一章](20_complex_ginibre_schur_and_circular_law.md)的未缩放谱点 $z_1,\ldots,z_n$。令 $Y_k$（$1\le k\le n$）相互独立，$Y_k$ 的密度为 $u^{k-1}e^{-u}/(k-1)!$（$u>0$），记作 $\operatorname{Gamma}(k,1)$，第二个参数是率。每个 $Y_k$ 也可写成 $k$ 个独立率一指数变量之和。

**定理 21.1（Kostlan 径向分解）。** 无序多重集 $\{|z_j|^2:1\le j\le n\}$ 与 $\{Y_k:1\le k\le n\}$ 同分布。特别地，令 $D_n(s)$ 是 $|z_j|^2\le s$ 的点数，$\mathcal R_n=\max_j |z_j|$。对 $s\ge0$ 有
$$
 \begin{split}
 D_n(s)&\ \stackrel{d}{=}\sum_{k=1}^n1_{\{Y_k\le s\}},\\
 \Pr(D_n(s)=0)&=\prod_{k=1}^n\left(e^{-s}\sum_{\ell=0}^{k-1}s^\ell/\ell!\right),\\
 \Pr(\mathcal R_n\le\sqrt s)&=\prod_{k=1}^n \Pr(Y_k\le s).
 \end{split}
 \tag{21.1}
$$

**证明。** 在（20.3）令 $h(z)=f(|z|^2)$。由于角积分，矩阵为对角，其第 $k-1$ 项正是 $\int_0^\infty f(u)u^{k-1}e^{-u}\,du/(k-1)!$。因此所有这些径向乘积期望等于 $E\prod_k f(Y_k)$。具体取非负 $f$ 在任意有限可测分区上分别等于不同的形式参数，便得到分区内点数向量的同一个概率生成多项式；这确定径向点测度的分布。对中心圆盘与其余区域作两块分区得第一式。用分部积分 $k-1$ 次，或把 $Y_k$ 看成 Poisson 过程的第 $k$ 次到达时间，得 $\Pr(Y_k>s)=e^{-s}\sum_{\ell=0}^{k-1}s^\ell/\ell!$。其余两式由独立性相乘。这里的独立性只在给径向多重集另作表示时使用；把旧谱点随意编号，并不会使不同编号的半径平方独立。径向分解可参见 [Kostlan 的原文](https://doi.org/10.1016/0024-3795(92)90386-O)。

## 21.2 一条薄环带的平均曲线

设 $\Phi,\varphi$ 为标准正态的分布函数、密度。固定 $t\in\mathbb R$，看未缩放圆周半径 $\sqrt n+t$；当 $n$ 足够大它为正。写 $a_n(t)=(\sqrt n+t)^2$，外侧点数为 $O_n(t)=n-D_n(a_n(t))$。

**命题 21.2（边缘密度和外侧均值）。** 固定任意角度 $\vartheta$。有
$$
 \begin{split}
 K_n\big((\sqrt n+t)e^{i\vartheta},(\sqrt n+t)e^{i\vartheta}\big)&\longrightarrow
     \pi^{-1}\Phi(-2t),\\
 \frac{E O_n(t)}{\sqrt n}&\longrightarrow
     \varphi(2t)-2t\Phi(-2t).
 \end{split}
 \tag{21.2}
$$
特别地，$E O_n(0)=n\Pr\{\operatorname{Pois}(n)=n\}\sim\sqrt{n/(2\pi)}$。

**证明。** 令 $P_n$ 为均值 $a_n(t)$ 的 Poisson 变量。Poisson 中心极限给 $(P_n-a_n(t))/\sqrt n\Rightarrow N(0,1)$，因为 $a_n(t)/n\to1$；可先将 Poisson 拆为整数个率一项和一个有界均值余项。式（20.5）的标准化门槛 $(n-1-a_n(t))/\sqrt n$ 趋向 $-2t$，由正态的连续性得第一式。对第二式，从（21.1）的每项存活概率知
$$
 E O_n(t)=\sum_{k=1}^n\Pr(P_n\le k-1)=E(n-P_n)_+ .
$$
点态等式是：若整数读数为 $j<n$，则有 $n-j$ 个门槛 $k-1$ 不小于 $j$。变量 $(n-P_n)/\sqrt n$ 的均值有界且方差趋于一，故正部的一阶矩一致可积。用中心极限取期望，得到 $E(-2t-Z)_+=\varphi(2t)-2t\Phi(-2t)$，其中 $Z$ 标准正态，最后一步为一项分部积分。当 $t=0$，记 $p_j=\Pr(P_n=j)$，从 $j p_j=n p_{j-1}$ 得 $\sum_{j=0}^{n-1}(n-j)p_j=n p_{n-1}=n p_n$；Stirling 公式给写出的渐近式。

## 21.3 外侧点数的标准差不是平方根阶

**定理 21.3（在圆周外计数的波动）。** 在 $t=0$ 时，
$$
 \frac{\operatorname{Var}(O_n(0))}{\sqrt n}\longrightarrow\frac1{2\sqrt\pi},\qquad
 \frac{O_n(0)-E O_n(0)}{n^{1/4}}\Rightarrow
      N\left(0,\frac1{2\sqrt\pi}\right).
 \tag{21.3}
$$

**证明。** 设 $P_n\sim\operatorname{Pois}(n)$，$p_{k,n}=\Pr(P_n\le k-1)$。按（21.1），方差是 $\sum_{k=1}^n p_{k,n}(1-p_{k,n})$。用 $x_k=(n-k+1)/\sqrt n$ 作等距网格。Poisson 中心极限的分布函数在紧区间一致趋于连续的 $\Phi$（用有限网格与单调性即可推出）。因此在 $0\le x_k\le R$ 时，除以 $\sqrt n$ 的和趋于 $\int_0^R \Phi(-x)\Phi(x)\,dx$。超出 $R$ 的部分由 $p_{k,n}\le n/(n-k+1)^2$（Chebyshev）估计，求和再除以 $\sqrt n$ 至多为 $O(1/R)$。故极限为整个半轴的积分。

积分的常数可只用两个独立标准正态 $U,V$ 核对：由 Fubini，
$$
 \int_{\mathbb R}\Phi(x)(1-\Phi(x))\,dx
  = E(V-U)_+=\frac1{\sqrt\pi}.
$$
被积函数关于零对称，取半得方差系数。故总标准差增长为 $n^{1/4}$ 量级。独立 Bernoulli 和的各中心化项绝对值至多一，除以发散的总标准差后满足 Lindeberg 条件；先过标准化的中心极限，再用上式换尺度，得到（21.3）。这并不等同于说外侧点数本身有 Poisson 方差：它的方差首项比其均值首项小。

## 21.4 最大半径和边缘点数是两个读数

**命题 21.4（最大半径的一阶尺度）。** 对每个 $0<\delta<1$，有常数 $c_\delta>0$ 使
$$
 \Pr\left(\left|\mathcal R_n/\sqrt n-1\right|>\delta\right)\le(n+1)e^{-c_\delta n}.
 \tag{21.4}
$$
但是对每个固定 $t\in\mathbb R$，$\Pr(\mathcal R_n>\sqrt n+t)\to1$。

**证明。** 将 $Y_k$ 与同一分布的 $Y_n$ 作随机序比较（可用和的共同指数项表示，所以 $Y_k$ 随机不大于 $Y_n$），再用并界，最大值越过 $n(1+\delta)^2$ 的平方门槛的概率至多为 $n$ 倍 $Y_n$ 超过该处的概率。最大值低于 $n(1-\delta)^2$ 时 $Y_n$ 本身也低于该值。由 $E e^{sY_n}=(1-s)^{-n}$，分别在 $x=(1+\delta)^2>1$、$x=(1-\delta)^2<1$ 取 $s=1-1/x$ 的正、负倾斜，得到 $e^{-n(x-1-\log x)}$ 的各自尾界。两个正指数取小即得（21.4）。

另对固定 $t$，式（21.2）的均值系数为 $E(-2t-Z)_+>0$。按独立 Bernoulli 表示，外侧方差至多为外侧均值，故 $P(O_n(t)=0)\le1/E O_n(t)\to0$。两条结论合起来只说明最大半径相对于 $\sqrt n$ 的差超出任何固定常数，同时相对比例仍收敛为一。要得到最大值的精细极限，还得研究 $t$ 随 $n$ 增长时的均匀尾估计；不能直接把固定 $t$ 的单点极限外推到这种尺度。

**例题 21.5（两个窗口的读数不是一回事）。** 当 $t=0$ 时，外侧平均点数约为 $0.399\sqrt n$，标准差约为 $0.531n^{1/4}$，而存在至少一个外侧点的概率趋一。这里三种量是计数均值、计数的标准差和一个最大值事件概率，不能交换它们的标度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $n=2$，用形状为一和二的 Gamma 变量写出 $\Pr(\mathcal R_2\le R)$ 与中心半径 $R$ 的空洞概率，核对两个式子在 $R=0$ 的极限。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 求边缘平均曲线 $C(t)=\varphi(2t)-2t\Phi(-2t)$ 的导数，解释它与式（21.2）的局部密度之间的关系。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 固定未缩放半径平方 $s>0$，让 $n\to\infty$。证明中心圆盘的空洞概率有严格正的极限，即使该处的系综平均点密度没有趋于零。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 设 $0<a<b<\infty$。对中心盘 $|z|^2\le a$ 与相邻环带 $a<|z|^2\le b$ 的点数求交叉协方差，并判定它的符号。为何不能把「给每个形状一个独立 Gamma 变量」读作各环带计数独立？

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 从（21.4）推出对任意把不同 $n$ 放在同一概率空间的耦合，$\mathcal R_n/\sqrt n\to1$ 几乎处处。再给 $\mathcal R_n-\sqrt n$ 在任意固定右门槛处的依概率结论，说明它不抵触前一条。

</div>
