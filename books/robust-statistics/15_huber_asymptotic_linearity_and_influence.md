# 第十五章　截平拉力以后，中心估计还有多大波动

一台仪表偶尔会读出远大于平常的数。把每次读数对中心的拉力截在固定上限，可以控制这样的单点；可是阈值截得越紧，参与平衡处的斜率也可能变小。如果把相同的总拉力除以更小的斜率，中心反而会抖得更厉害。本章把这个直观变成一个渐近展开：先在线性尺度上找需要抵消的样本得分，再用总体斜率折算回中心。影响函数说明一个低比例异常值的代价，正态近似则说明重复测量的抽样代价。

## 15.1 总体根、样本根和局部斜率

沿用[第三章](03_bounded_location_score.md)的截平函数 $\psi_c(u)=\max\{-c,\min(u,c)\}$，阈值 $c>0$ 固定，残差符号约定为 $t-X$。记
$$
G_F(t)=\mathbb E_F\psi_c(t-X),\qquad
G_n(t)=\frac1n\sum_{\ell=1}^n\psi_c(t-X_\ell).
$$
$G_F$ 连续非减，左右极限为 $-c$ 和 $c$，所以有根；即使 $X$ 没有均值，得分仍有定义。假定某个根 $\theta$ 满足
$$
\mathbb P_F(|X-\theta|=c)=0,\qquad A=\mathbb P_F(|X-\theta|<c)>0.
$$
截平函数是 $1$-Lipschitz；差商被 $1$ 控制，并几乎处处趋向线性段的指示函数。因此 $G_F'(\theta)=A$。这给出 $\theta$ 附近严格的左右符号，加上全局单调性，也证明总体根唯一。注意 $A$ 只数阈值内的观测，得分的方差却还包括阈值外的观测。

令 $B=\mathbb E_F\psi_c(\theta-X)^2$，因为总体根使得均值为零，$B$ 就是得分方差。对独立同分布样本取任一可测样本根 $\hat\theta_n$，如零点区间中点。

**定理 15.1（渐近线性）。** 在上述条件下，
$$
\sqrt n(\hat\theta_n-\theta)
=-\frac{\sqrt n G_n(\theta)}{A}+o_{\mathbb P}(1)
\ \Longrightarrow\ N(0,B/A^2).
$$

**证明。** 固定一个足够小的 $\delta>0$，在 $\theta-\delta,\theta+\delta$ 处的样本得分按大数定律趋向各自总体得分，故以趋于一的概率具有异号。由单调性，所有样本根都在二者之间，这就给出一致性。记 $P_n$ 为经验分布，$A_n=P_n\{|X-\theta|<c\}$。对 $|h|\le\delta$，把得分在 $\theta$ 和 $\theta+h$ 之间的变化写成线性段指示函数沿路积分。只有距两处截断点不超过 $\delta$ 的观测才可能切换线性段，因此
$$
|G_n(\theta+h)-G_n(\theta)-Ah|
\le |h|\left(
|A_n-A|+P_n\{c-\delta\le |X-\theta|\le c+\delta\}\right).
$$
两个经验比例各有大数定律，而后一个总体比例可随 $\delta\downarrow0$ 压到任意小。代入一致的 $h=\hat\theta_n-\theta$，可将右侧写成 $|h|o_{\mathbb P}(1)$。样本根处左侧得分为零，故 $h=-G_n(\theta)/(A+o_{\mathbb P}(1))$；$h=0$ 时可直接用等式 $G_n(\theta)=0$。最后对有界得分用中心极限定理并代入。$\square$

方差可以用同一组观测估计：把 $\theta$ 换成样本根，计算 $\widehat A=P_n\{|X-\hat\theta_n|<c\}$、$\widehat B=P_n\psi_c(\hat\theta_n-X)^2$。第一项的变动受上面的截断点邻域比例控制，第二项受平方得分的 $2c$-Lipschitz 性控制。因此 $\widehat A\to A,\widehat B\to B$（依概率），标准误可取 $\sqrt{\widehat B}/(\sqrt n\,\widehat A)$，使用时应检查分母不为零。截断点若有概率质量，就不能不加检查地使用这个斜率近似；练习 15.3 给出一个不同左右斜率的反例。

## 15.2 把少量概率质量移到某一点

令 $F_{\epsilon,x}=(1-\epsilon)F+\epsilon\delta_x$，其中 $\delta_x$ 是在 $x$ 处的点质量。记 $T(F)=\theta$，定义影响函数为把少量质量加到点 $x$ 时的根的右导数。该值在这里可直接算出：
$$
\operatorname{IF}(x;T,F)=
\lim_{\epsilon\downarrow0}\frac{T(F_{\epsilon,x})-\theta}{\epsilon}
=\frac{\psi_c(x-\theta)}{A}.
$$
证明时先用 $\theta$ 两侧的异号及混合得分的均匀小变动，把新根限制在 $\theta$ 附近。令 $h=T(F_{\epsilon,x})-\theta$，写混合方程为
$$
(1-\epsilon)(Ah+o(|h|))+\epsilon(\psi_c(\theta-x)+O(|h|))=0.
$$
因 $A>0$ 且得分有界，先推出 $h=O(\epsilon)$，再除以 $\epsilon$ 取极限。由同样的式子，远处的污染点不会继续放大一级偏移：影响函数绝对值最多为 $c/A$，在 $|x-\theta|\ge c$ 达到。若比较不同的 $c$，必须记得分母 $A$ 也跟着改变。

在干净的标准正态模型中，$B/A^2$ 随 $c\to\infty$ 趋于 $1$；当 $c\downarrow0$ 时，$A/c\to2\phi(0)$，而 $B/c^2\to1$，所以方差趋于 $\pi/2$。紧截平不免费：它换来的是影响上限，不是更低的干净方差。原始稳健位置估计的背景可见 [Huber 的论文](https://doi.org/10.1214/aoms/1177703732)。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 若 $F$ 在 $-2,0,2$ 上的权重依次为 $1/4,1/2,1/4$，取 $c=1$。求总体根、渐近方差 $B/A^2$，并计算远在两侧的影响函数值。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 若 $X$ 在 $[-2,2]$ 上均匀分布，取 $c=1$。求渐近方差，并比较向 $x=1/2$ 与 $x=3$ 加入少量质量时中心的一阶偏移。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 若 $X=-1$ 的概率是 $1/3$、$X=1/2$ 的概率是 $2/3$，取 $c=1$。核对 $0$ 为总体根，求总体得分的左右导数，并给出 $\sqrt n\hat\theta_n$ 的分段极限。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 对练习 15.2 的干净分布，在 $x=10$ 处加入比例 $\epsilon$ 的点污染。对 $0<\epsilon<1/3$ 求混合中心的精确值，并与影响函数结果比较。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 若干净读数以 $0$ 为中心，密度为 $\frac12e^{-|x|}$，计算任意 $c>0$ 的 $A,B$，再求 $c\downarrow0$ 和 $c\to\infty$ 时的渐近方差极限。

</div>

[查看本章题解](SOLUTIONS.md#第十五章)
