# 第十二章　在二维方格里，一颗略轻的质量也能留住振动吗

第五章在一条链上把缺陷两侧的衰减尾巴直接接起来。在方格里，振动可以同时向许多方向展开，已经没有一条递推尾巴可用。不过带外的均匀格仍能对单点激发作出唯一响应。把这种响应送回缺陷，问题再次只剩一个数。本章会看到一个二维特征：缺陷再弱也能在带顶外留下一个模态，但它离谱带的距离可以比任何固定幂次还小。

## 12.1 把带顶的交错符号移走

所有弹簧取相同劲度 $\kappa$，背景质量 $m$。像第五章一样写无量纲平方频率 $\lambda=\omega^2/(\kappa/m)$。在 $\ell^2(\mathbb Z^2)$ 上定义正格点 Laplacian
$$
(Tu)(x)=4u(x)-\sum_{|e|_1=1}u(x+e).
$$
均匀谱的符号为 $t(q)=4-2\cos q_1-2\cos q_2\in[0,8]$，$q\in[-\pi,\pi]^2$。令原点质量为 $(1-\epsilon)m$，$0<\epsilon<1$，记 $P_0 u=u(0)\delta_0$，则本征方程是 $Tu=\lambda(I-\epsilon P_0)u$。本章只判定 $\lambda>8$ 的平方可和模态，即在二维格上 $\sum_x |u(x)|^2<\infty$；并不分析带内可能的缺陷散射。

将 $u$ 改为 $v(x)=(-1)^{x_1+x_2}u(x)$。由于近邻符号反过来，$T$ 在这个变换下变为 $8I-T$。取 $\delta=\lambda-8>0$，方程等价于
$$
(\delta+T)v=\lambda\epsilon\,v(0)\delta_0.
\tag{12.1}
$$
记 $d\bar q=(2\pi)^{-2}\,dq_1\,dq_2$，并设
$$
G_\delta(x)=((\delta+T)^{-1}\delta_0)(x)
=\int_{[-\pi,\pi]^2}\frac{e^{iq\cdot x}}{\delta+t(q)}\,d\bar q .
$$
逆算子由 Fourier 乘子定义，在 $\ell^2$ 上有界；这就是均匀方格对单点激发的带外响应。

## 12.2 一个标量方程决定所有带外模态

**定理 12.1（一个轻点的唯一带上局域模）。** 对每个 $0<\epsilon<1$，恰有一个 $\lambda_\epsilon>8$ 的本征值，模态空间一维。它由
$$
1=\epsilon\lambda G_{\lambda-8}(0)
\tag{12.2}
$$
确定，原坐标中的模态与 $(-1)^{x_1+x_2}G_{\lambda_\epsilon-8}(x)$ 成比例。

**证明。** 从 (12.1) 解得 $v=\lambda\epsilon\,v(0)G_\delta$。若 $v(0)=0$ 这已是零解；若不为零，在原点取值并约去它得到 (12.2)。反过来，(12.2) 使所写的 $G_\delta$ 本身成为非零 $\ell^2$ 解，比例唯一。定义
$$
J(\lambda)=\lambda G_{\lambda-8}(0)
=\int\frac{\lambda}{\lambda-(8-t(q))}\,d\bar q.
$$
对几乎所有 $q$，$8-t(q)>0$，所以积分核关于 $\lambda>8$ 严格递减；它在任意紧的带外区间连续有界，积分也连续，且 $J(\lambda)\to1$ 随 $\lambda\to\infty$。原点附近 $t(q)\le |q|^2$，故 $G_\delta(0)$ 至少有一块半径固定的小圆盘的 $\int d\bar q/(\delta+|q|^2)$，随 $\delta\downarrow0$ 发散。于是 $J$ 连续严格减过恰一个 $1/\epsilon>1$，证明存在与唯一。

响应不只平方可和，还可以用简单的离散走步看出指数尾。设 $S=4I-T$ 为近邻求和算子，$\|S\|\le4$，故
$$
G_\delta(x)=\frac{1}{4+\delta}\sum_{k\ge0}
\frac{(S^k\delta_0)(x)}{(4+\delta)^k}.
$$
分子数的是从原点走 $k$ 步抵达 $x$ 的路径数，小于等于 $4^k$，且 $k<|x|_1$ 时为零。对任何 $x$ 至少有一条路径，因此 $G_\delta(x)>0$，并有
$$
G_\delta(x)\le \frac1\delta\left(\frac4{4+\delta}\right)^{|x|_1}.
\tag{12.3}
$$
这是一个方便的上界，不是最锐利的远场长度定律。真实位移的交错符号来自前一节的变换，不是数值误差。

## 12.3 弱缺陷离带顶有多近

**定理 12.2（二维带边的指数尺度）。** 单点缺陷趋于消失时，
$$
G_\delta(0)=\frac1{4\pi}\log\frac1\delta+O(1),\qquad
\epsilon\log\frac1{\lambda_\epsilon-8}\ \longrightarrow\ \frac{\pi}{2}.
\tag{12.4}
$$

**证明。** 在固定的小圆盘内，$t(q)=|q|^2+O(|q|^4)$，且 $t(q)\ge c|q|^2$。将逆分母换成 $(\delta+|q|^2)^{-1}$ 的误差绝对值至多常数乘 $|q|^4/(\delta+|q|^2)^2$，积分一致有界；圆盘之外 $t(q)$ 有正下界，也只给有界项。在圆盘半径 $r$ 内，主积分为
$$
\frac1{2\pi}\int_0^r\frac{s\,ds}{\delta+s^2}
=\frac1{4\pi}\log\frac{\delta+r^2}{\delta}.
$$
这给第一条。由 $J$ 在任何固定 $\lambda>8$ 处有限，(12.2) 的根随 $\epsilon\downarrow0$ 趋于 $8$。于是
$$
\frac1\epsilon=(8+\delta)G_\delta(0)
=\frac2\pi\log\frac1\delta+O(1)
$$
（$\delta\log(1/\delta)$ 有界），乘 $\epsilon$ 便得所述极限。

一维的单点质量缺陷在第五章给出的是带边差的二次幂律；这里是 $\log(1/(\lambda_\epsilon-8))$ 和 $1/\epsilon$ 同阶，不能靠照抄两条一维尾巴的接法得到。这个结论只量到频率差的指数尺度，不给出其前因子的精确值。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 若原点反而加重，即质量比至少为一，用能量上界排除 $\lambda>8$ 的平方可和模态。不用带外核。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 若已知一个单缺陷的带外值 $\lambda$，写出反求质量比的公式，并判断较轻的质量对应较大还是较小的 $\lambda$。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 若 $e_1=(1,0)$，利用方格对称性及 $(\delta+T)G_\delta=\delta_0$，直接写出 $G_\delta(e_1)$ 与 $G_\delta(0)$ 的关系。原位移中此点与原点的符号如何比较？

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 将第十一章的密度在带底的极限换成无量纲变量，以密度积分独立求 $G_\delta(0)/\log(1/\delta)$ 的极限。这次不需要控制 $O(1)$ 余项。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 取 $\delta=1$。用步数估计界定 $|x|_1=10$ 的幅值 $G_1(x)$，并说明为什么这个界不等于实际的传播路径数或精确衰减率。

</div>

[习题解答](SOLUTIONS.md#第十二章)
