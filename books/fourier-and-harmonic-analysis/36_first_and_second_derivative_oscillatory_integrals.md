# 第三十六章　振荡积分：单调斜率与曲率怎样保证抵消

一个函数处处有模长 $1$，积分却可能非常小：沿着区间走，复指数的相位不停转动，各段的贡献可以互相抵消。关键不是只看相位走得快不快，还要控制它在快与慢处如何分配积分的长度。本章先证明一阶的单调斜率检验，再处理一阶斜率可能穿过零、但二阶导数远离零的情形。这里所谓曲率指相位的二阶导数，不是相位图像的几何曲率。

## 36.1 斜率远离零且单调时的一阶界

考虑
$$
 I_\lambda(\phi,A)=\int_a^b e^{i\lambda\phi(x)}A(x)\,dx,\qquad \lambda>0,
$$
其中 $\phi$ 为实值相位，$A$ 为可取复值的振幅。先取 $A=1$。

**定理 36.1（一阶 van der Corput 界）。** 若 $\phi\in C^2([a,b])$，$\phi'$ 单调，且 $|\phi'|\ge\sigma>0$，则
$$
 \left|\int_a^b e^{i\lambda\phi(x)}\,dx\right|\le\frac{2}{\lambda\sigma}.
 \tag{36.1}
$$
同一个常数也适用于任意子区间。若 $A$ 绝对连续，则
$$
 |I_\lambda(\phi,A)|\le
 \frac{2}{\lambda\sigma}\left(|A(b)|+\int_a^b|A'(x)|\,dx\right).
 \tag{36.2}
$$

**证明。** 由于 $\phi'$ 连续且非零，它在整段同号。写 $w=1/\phi'$；$w$ 同号且单调。用 $(e^{i\lambda\phi})'=i\lambda\phi'e^{i\lambda\phi}$ 分部积分得到
$$
 \int_a^b e^{i\lambda\phi(x)}\,dx
 =\left[\frac{e^{i\lambda\phi(x)}w(x)}{i\lambda}\right]_a^b
  -\frac1{i\lambda}\int_a^b e^{i\lambda\phi(x)}w'(x)\,dx .
$$
因为 $w$ 单调，$\int|w'|=|w(b)-w(a)|$。边界项与积分上界的分子之和为 $|w(b)|+|w(a)|+|w(b)-w(a)|=2\max(|w(b)|,|w(a)|)$，其中最后等式使用了同号性。由 $|w|\le1/\sigma$ 得式（36.1）；任意子区间仍满足同样条件。

对带振幅的情形，记 $F(t)=\int_a^t e^{i\lambda\phi(x)}dx$。分部积分写成 $A(b)F(b)-\int_a^b A'F$；因为 $\|F\|_\infty\le2/(\lambda\sigma)$，得到式（36.2）。

最后一段推理不限于一阶界：只要常振幅的积分在所有子区间都受某个 $B$ 控制，就能把绝对连续振幅的积分控制在 $B(|A(b)|+\int|A'|)$ 内。这使我们可以先研究相位，再加入振幅。

## 36.2 为何不能只看最小斜率

**例 36.2（斜率总是大，但位置权重能抵消振荡）。** 对正整数 $\lambda$，令
$$
 \psi_\lambda(y)=\frac{y}{2}+\frac{\sin(\lambda y)}{4\lambda},
   \qquad 0\le y\le2\pi.
$$
其导数介于 $1/4$ 与 $3/4$，而范围是 $[0,\pi]$。令 $\phi_\lambda=\psi_\lambda^{-1}$，则 $\phi_\lambda$ 光滑、严格递增，满足 $\phi_\lambda'\ge4/3$，但这一阶导数不保持单调。用 $x=\psi_\lambda(y)$ 换元，
$$
 \int_0^\pi e^{i\lambda\phi_\lambda(x)}\,dx
 =\int_0^{2\pi} e^{i\lambda y}
       \left(\tfrac12+\tfrac14\cos(\lambda y)\right)\,dy
 =\frac{\pi}{4}.
$$
第一项积分为零，余弦项与指数相乘后产生常量 $1/2$ 和另一个整周期振荡项。因此一个只依赖斜率下界和区间长度、并对所有这类相位都随 $\lambda$ 衰减的估计并不存在。

这并不否定对任一固定的光滑相位可做非驻相估计。若 $\phi'$ 不单调但一直非零，分部积分仍给出两个端点的 $1/|\phi'|$ 和积分 $\int|\phi''|/|\phi'|^2$；例子展示的是这一额外的变化量不能简单丢掉。

## 36.3 曲率远离零：弱斜率区间短，外面可以分部积分

**定理 36.3（二阶 van der Corput 界）。** 若 $\phi\in C^2([a,b])$ 且 $|\phi''|\ge\sigma>0$，则
$$
 \left|\int_a^b e^{i\lambda\phi(x)}\,dx\right|
 \le \min\left\{b-a,\frac{4\sqrt2}{\sqrt{\lambda\sigma}}\right\}.
 \tag{36.3}
$$
对绝对连续振幅，式（36.3）的右端可再乘 $|A(b)|+\int_a^b|A'|$。

**证明。** 由于 $\phi''$ 同号，$\phi'$ 严格单调。给定 $\delta>0$，集合 $E=\{x:|\phi'(x)|\le\delta\}$ 是一个区间或空集。若该集合有两个不同点 $u<v$，中值定理给 $|\phi'(v)-\phi'(u)|\ge\sigma(v-u)$，而左边至多为 $2\delta$。故 $|E|\le2\delta/\sigma$。取绝对值直接估计 $E$ 上的积分；其补集至多分成两个区间，在每段上将式（36.1）以 $\delta$ 为斜率下界，边界处用连续性。于是
$$
 \left|\int_a^b e^{i\lambda\phi(x)}\,dx\right|
 \le \frac{2\delta}{\sigma}+\frac{4}{\lambda\delta}.
$$
取 $\delta=\sqrt{2\sigma/\lambda}$，两项相等，得到式（36.3）的第二个界；第一个来自被积函数模长为 $1$。任意子区间都满足同样的曲率下界，且它的长度不超过原区间，故可用前一节的原函数方法加入振幅。

这套分解不要求已知驻点在哪里，甚至不要求驻点一定存在。若 $\phi'(x)=0$，它落在被直接估计的小区间中。在下一章，困难变成在高阶曲率约束下测量低斜率区域的总长度，而不只分析一个小区间。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1** 取 $\phi(x)=x$，直接计算 $[0,L]$ 上的常振幅积分。对固定 $L>0$，给出一列正的 $\lambda$，使式（36.1）的上界恰取到。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2** 在 $[-1,2]$ 上，取 $\phi(x)=(x-c)^2/2$，其中 $c\in\mathbb R$。求一个不依赖 $c$ 的积分上界，并说明 $c$ 在区间内外改变的是哪一步，而不是哪一个假设。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3** 将例 36.2 改为 $\psi_\lambda(y)=a y+(b/\lambda)\sin(\lambda y)$，其中 $a>|b|>0$、$\lambda$ 为正整数。求逆相位的定义域与斜率下界，再求相应的振荡积分。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4** 在 $[0,1]$ 上取相位 $\phi(x)=x$、振幅 $A(x)=1-x$。用分部积分写出精确表达式，给出 $\lambda^{-1}+2\lambda^{-2}$ 上界，并用式（36.2）验证另一个适用于所有 $\lambda>0$ 的界。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5** 假设常振幅的相位积分在每个子区间的绝对值都至多为 $B$。令 $A$ 在分割 $a=x_0<\cdots<x_n=b$ 的第 $j$ 段上等于常数 $A_j$。不用对跳跃点求导，证明积分的模长至多为
$$
 B\left(|A_n|+\sum_{j=1}^{n-1}|A_{j+1}-A_j|\right).
$$

</div>

[本章习题解答](SOLUTIONS.md#第三十六章)
