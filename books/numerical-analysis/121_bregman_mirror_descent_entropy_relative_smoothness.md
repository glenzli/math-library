# 第一百二十一章 Bregman 镜像下降、熵乘法权重与相对光滑性

前两章用 Frank–Wolfe 线性子问题处理约束优化，避免某些昂贵的欧氏投影。另一种思路是改变度量几何：以与可行集匹配的凸函数定义距离型量，在这个几何中进行近端线性化。例如概率单纯形的负熵给乘法权重更新，其收敛界自然只含维数的对数。本章建立镜像下降的单步恒等式、凸优化误差界和相对光滑情形的更快收敛。

## 121.1 距离生成函数与镜像子问题

设 $Q$ 为有限维实向量空间中的非空闭凸集，采用范数 $\|\cdot\|$ 及对偶范数 $\|\cdot\|_* $，配对记 $\langle g,x\rangle$。设距离生成函数 $\omega:Q\to\mathbb R$ 连续且相对于 $\|\cdot\|$ 一强凸，在相对内部可微。对基点 $z$ 可微的情形，定义 Bregman 散度

$$
D(u,z)=\omega(u)-\omega(z)-\langle\nabla\omega(z),u-z\rangle
\ge\tfrac12\|u-z\|^2 .
$$

它通常不对称，也未必满足三角不等式。强凸性给出的这个二次下界才是后续证明所需的几何性质。

定义镜像映射（对线性方向 $g$ 及步长 $\eta>0$）

$$
P_z(\eta g)=\arg\min_{u\in Q}\{\eta\langle g,u\rangle+D(u,z)\}.
$$

当 $\omega$ 有上述性质时，目标严格凸、有二次增长下界，因此极小点存在且唯一（若 $Q$ 无界，该下界保证强制性）。以下假设所有实际基点与所需的镜像极小点处均可微；这对平方欧氏函数自动成立，对第3节从正坐标出发的单纯形熵更新也成立。比较点 $u$ 可位于边界，只需要 $\omega(u)$ 有限。对仿射约束的相对梯度，添加法向分量不会改变任何差分配对。

设 $x^+=P_x(\eta g)$。一阶最优性给 $\langle\eta g+\nabla\omega(x^+)-\nabla\omega(x),u-x^+\rangle\ge0$。展开 Bregman 定义可得三点恒等式

$$
\langle\nabla\omega(x^+)-\nabla\omega(x),u-x^+\rangle
=D(u,x)-D(u,x^+)-D(x^+,x).
$$

于是

$$
\eta\langle g,x^+-u\rangle
\le D(u,x)-D(u,x^+)-D(x^+,x).
$$

这是镜像方法的基本一步关系。

## 121.2 镜像下降的加权平均误差

凸函数 $f$ 在 $x_k$ 有次梯度 $g_k$，算法更新 $x_{k+1}=P_{x_k}(\eta_k g_k)$。上面三点不等式加上 $\eta_k\langle g_k,x_k-x_{k+1}\rangle$ 后，用对偶 Cauchy 不等式及 Young 不等式，

$$
\begin{aligned}
\eta_k\langle g_k,x_k-u\rangle
&\le D(u,x_k)-D(u,x_{k+1})-D(x_{k+1},x_k)
+\eta_k\langle g_k,x_k-x_{k+1}\rangle\\
&\le D(u,x_k)-D(u,x_{k+1})+\tfrac{\eta_k^2}2\|g_k\|_*^2.
\end{aligned}
$$

最后一步使用 $D(x_{k+1},x_k)\ge\tfrac12\|x_{k+1}-x_k\|^2$，与 Young 的另一项抵消。凸性给 $f(x_k)-f(u)\le\langle g_k,x_k-u\rangle$。对 $k=0,\ldots,K-1$ 求和，再用 $D\ge0$，得

$$
\sum_{k=0}^{K-1}\eta_k[f(x_k)-f(u)]
\le D(u,x_0)+\tfrac12\sum_{k=0}^{K-1}\eta_k^2\|g_k\|_*^2 .
$$

故加权平均 $\bar x_K=(\sum_k\eta_k x_k)/(\sum_k\eta_k)$ 由凸运算给

$$
f(\bar x_K)-f(u)
\le
\frac{D(u,x_0)+\frac12\sum_k\eta_k^2\|g_k\|_*^2}
{\sum_k\eta_k}.
$$

如果 $\|g_k\|_*\le M>0$、$D(u,x_0)\le R^2$ 且 $R>0$，选择统一 $\eta=\sqrt2R/(M\sqrt K)$，得到误差上界 $\sqrt2RM/\sqrt K$。若比较点就是 $x_0$，原始不等式仍适用，不强制使用 $R=0$ 得出的零步长。

相同分析也直接适用于随时间变化的线性损失 $\langle g_k,x_k\rangle$；不需要这些损失均为同一个函数的次梯度。此时左端为相对固定比较点的加权累计遗憾。

## 121.3 概率单纯形的负熵几何

令 $Q=\Delta_d=\{p\in\mathbb R^d:p_i\ge0,\sum_i p_i=1\}$，$d\ge2$，取负熵

$$
\omega(p)=\sum_i p_i\log p_i,\qquad 0\log0=0 .
$$

在严格正坐标点可微。对 $z_i>0$，

$$
D(p,z)=\sum_i p_i\log(p_i/z_i)=\operatorname{KL}(p\|z).
$$

沿正坐标线段 $p(\theta)=z+\theta h$，二阶导数为 $\sum_i h_i^2/p_i(\theta)$，由 Cauchy–Schwarz，

$$
\sum_i\frac{h_i^2}{p_i(\theta)}
\ge\frac{(\sum_i |h_i|)^2}{\sum_i p_i(\theta)}
=\|h\|_1^2.
$$

对线段参数作二次积分给 $D(p,z)\ge\tfrac12\|p-z\|_1^2$，允许边界比较点通过连续性取极限。这就验证了负熵关于 $\ell^1$ 范数的一强凸性。

对有限实向量 $g$，定义

$$
p_i^+=\frac{z_i e^{-\eta g_i}}{\sum_j z_j e^{-\eta g_j}} .
$$

该向量严格正、总和一。由 $\log(p_i^+/z_i)=-\eta g_i-\log\sum_j z_j e^{-\eta g_j}$，将镜像目标改写成 $D(p,p^+)-\log\sum_j z_j e^{-\eta g_j}$，故其唯一极小点正是 $p^+$。这就是指数形式的乘法权重更新，也证明了从正坐标出发，后续步骤不遇到负熵不可微的边界。对偶范数是 $\ell^\infty$，从均匀初值 $p_0=(1/d,\ldots,1/d)$ 出发，

$$
D(p,p_0)=\log d+\sum_i p_i\log p_i\le\log d .
$$

若所有损失向量满足 $\|g_k\|_\infty\le M$，对任意固定概率比较点 $p$，选择 $\eta=\sqrt{2\log d}/(M\sqrt K)$ 可得

$$
\frac1K\sum_{k=0}^{K-1}\langle g_k,p_k-p\rangle
\le M\sqrt{\frac{2\log d}{K}} .
$$

特别可与任意一个纯选择 $p=e_i$ 比较。这里出现 $\log d$ 而不是 $d$，正是匹配单纯形几何的作用。

## 121.4 相对光滑性下的进一步收敛

若可微凸函数 $f$ 与 $\omega$ 满足相对光滑性，即存在 $L>0$ 对可微基点 $x$ 与任意 $y\in Q$ 有

$$
f(y)\le f(x)+\langle\nabla f(x),y-x\rangle+L D(y,x),
$$

则不必假设整个梯度在某个固定范数中 Lipschitz。取恒步长 $\eta=1/L$。对比较点 $u$ 用凸性，有

$$
f(x^+)-f(u)\le\langle\nabla f(x),x^+-u\rangle+LD(x^+,x)
\le L[D(u,x)-D(u,x^+)].
$$

最后一步由三点不等式恰好抵消 $LD(x^+,x)$。取 $u=x$，得 $f(x^+)\le f(x)$；对最优解 $u=x_*$（假设存在）求和并用单调性，有

$$
f(x_K)-f(x_*)\le\frac{L D(x_*,x_0)}K.
$$

注意这里使用最后一步的单调性，因此给的是末迭代而非仅平均迭代界。

若还满足相对强凸性

$$
f(u)\ge f(x)+\langle\nabla f(x),u-x\rangle+\mu D(u,x),\qquad 0<\mu\le L,
$$

上述估计多出 $-\mu D(u,x)$，于是令 $u=x_*$ 并由 $f(x^+)-f(x_*)\ge0$ 得

$$
D(x_*,x^+)\le(1-\mu/L)D(x_*,x).
$$

递推即 $D(x_*,x_K)\le(1-\mu/L)^K D(x_*,x_0)$，从强凸生成函数还得对应的范数距离界。当 $\omega(x)=\|x\|_2^2/2$ 时，散度退化为平方欧氏距离的一半，相对光滑和强凸退化为常见的梯度光滑与强凸二次不等式。镜像方法的分析因此包含普通梯度下降，但不强行把概率单纯形或其他非欧氏几何改写成同一种投影。

## 习题

<div data-mb-exercise="ch121-ex01">

直接展开 Bregman 散度证明三点恒等式，并由镜像子问题最优性推导单步不等式。

</div>

<div data-mb-exercise="ch121-ex02">

推导镜像下降的累计不等式与加权平均误差，对一致有界次梯度优化统一步长。

</div>

<div data-mb-exercise="ch121-ex03">

用负熵沿线段的 Hessian 推导 $\ell^1$ 强凸性，并从镜像子问题证明乘法权重公式。

</div>

<div data-mb-exercise="ch121-ex04">

证明均匀初值到任意比较概率的 KL 散度不超过 $\log d$，并给出对任意有界线性损失序列的平均遗憾界。

</div>

<div data-mb-exercise="ch121-ex05">

在相对光滑性下证明末迭代 $O(1/K)$ 界；若同时相对强凸，推导以 $D(x_*,x_K)$ 为量的线性收敛率。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十一章)
