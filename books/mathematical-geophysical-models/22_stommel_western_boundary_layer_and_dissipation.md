# 第二十二章　底摩擦几乎为零，回流为什么反而挤到西岸

上一章的内区解沿整条纬线都可能向北输水，而闭海盆又不允许这样的净流量。将弱底摩擦保留后，方程多出一个很快衰减的指数解，可以在很窄的范围内把额外的回流塞回去。本章先把有限海盆的解完整写出来，再分别观察流函数、流速和耗散。三个量的极限不同：海岸附近的宽度趋零，速度变大，积分耗散却可以保留一个正数。

## 22.1　一个风型带来两种衰减尺度

在同一个矩形上取 $F(x,y)=F_0\sin(ky)$，其中 $k=m\pi/B$，$m$ 是正整数，$F_0\ne0$。求单模态解
$$
\psi_r(x,y)=X_r(x)\sin(ky),\qquad
rX_r''+\beta X_r'-rk^2X_r=F_0,\qquad X_r(0)=X_r(L)=0 .
\tag{22.1}
$$
它若存在就是第二十一章唯一弱解，因为它满足方程和完整边界。齐次根为
$$
\lambda_\pm=\frac{-\beta\pm\sqrt{\beta^2+4r^2k^2}}{2r},\qquad
\lambda_+=\frac{2rk^2}{\beta+\sqrt{\beta^2+4r^2k^2}},\qquad
\lambda_-=-\beta/r-\lambda_+.
$$
$\lambda_+$ 为正且是 $O(r)$，而 $\lambda_-$ 为负、量级为 $-\beta/r$。后一个根决定西向东迅速衰减的修正。为了分清两部分，写
$$
\begin{aligned}
X_E(x)&=\frac{F_0}{rk^2}\bigl(e^{\lambda_+(x-L)}-1\bigr),\\
Z_r(x)&=e^{\lambda_-x}-e^{\lambda_- L}e^{\lambda_+(x-L)},\\
X_r(x)&=X_E(x)-\frac{X_E(0)}{Z_r(0)}Z_r(x).
\end{aligned}
\tag{22.2}
$$
$X_E$ 满足有源方程并在东端取零，$Z_r$ 解齐次方程且在东端也取零；$Z_r(0)=1-e^{(\lambda_- -\lambda_+)L}>0$，所以最后一步恰好补齐西端边值。

## 22.2　远离岸边和贴着岸边，要用不同的坐标

定义 $\delta=r/\beta$，令 $r$ 趋零而保持 $\beta,k,L,B$ 不变。由 $\lambda_+/r\to k^2/\beta$，$e^{\lambda_+(x-L)}$ 的一阶展开给出 $X_E(x)\to(F_0/\beta)(x-L)$，在 $0\le x\le L$ 上一致。$Z_r(0)\to1$，因此修正的系数 $-X_E(0)/Z_r(0)$ 趋于 $A=F_0 L/\beta$。

**定理 22.1（海盆内区与西岸内层的两个极限）。** 对任意固定的 $x_0>0$，在 $x_0\le x\le L$ 上有
$$
X_r(x)\longrightarrow \frac{F_0}{\beta}(x-L),\qquad
X_r'(x)\longrightarrow\frac{F_0}{\beta}
$$
且收敛一致。另一方面，对任何有界的西岸坐标 $\xi=x/\delta\ge0$，
$$
X_r(\delta\xi)\longrightarrow A(e^{-\xi}-1),\qquad
\delta X_r'(\delta\xi)\longrightarrow -A e^{-\xi}.
\tag{22.3}
$$

**证明。** 在距西岸至少 $x_0$ 的地方，$Z_r$ 及其导数中的快变项都因 $e^{\lambda_-x_0}$ 趋于零，即使导数含一个 $|\lambda_-|$ 因子。同时 $X_E'=(F_0\lambda_+/(rk^2))e^{\lambda_+(x-L)}$ 一致趋于 $F_0/\beta$。在 $x=\delta\xi$ 的坐标里，有 $\lambda_-\delta\to-1$、$\lambda_+\delta\to0$，从而 $Z_r(\delta\xi)\to e^{-\xi}$，$\delta Z_r'(\delta\xi)\to-e^{-\xi}$；这里 $X_E\to-A$，而 $\delta X_E'\to0$。代入 (22.2) 即得。证毕。

当 $F_0\sin(ky)>0$ 时，内区的 $v=\psi_x$ 向北，而西岸的尖峰向南。很窄的一带可以承担有限的输运，因为其速度量级是 $1/\delta$。对每个正的 $r$，该解始终有 $\int_0^L v(x,y)\,dx=0$；直接拿内区极限去积分会漏掉这股回流。

## 22.3　耗散没有消失，而是聚集到边界

用第二十一章的恒等式 (21.5) 和 $\int_0^B\sin^2(ky)\,dy=B/2$，得
$$
r\int_\Omega|\nabla\psi_r|^2
=-\frac{F_0B}{2}\int_0^L X_r(x)\,dx
\longrightarrow \frac{F_0^2L^2B}{4\beta}.
\tag{22.4}
$$
这里 $X_r$ 一致有界，且对 $x>0$ 逐点趋于内区剖面，所以右边可用支配收敛计算。尽管 $r$ 变小，梯度变大的速度恰好让耗散保留了有限极限。

还能找出极限耗散所在的位置。在闭矩形上定义耗散测度，密度为 $r|\nabla\psi_r|^2$。由 (22.2)，$X_r'$ 等于
$$
-\frac{X_E(0)}{Z_r(0)}\lambda_-e^{\lambda_-x}
$$
加一个一致有界的余项。把平方乘 $r$ 后，这个余项的积分趋零，交叉项由 Cauchy–Schwarz 也趋零；$\partial_y\psi_r$ 的平方乘 $r$ 同样趋零。在快项的积分中令 $t=-\lambda_-x$，有 $r(-\lambda_-)\to\beta$，指数权重 $e^{-2t}$ 的总积分为 $1/2$。对任何在闭矩形上连续的测试函数 $\varphi$，于是
$$
\int_\Omega \varphi(x,y)r|\nabla\psi_r|^2\,dx\,dy
\longrightarrow
\frac{\beta A^2}{2}\int_0^B \varphi(0,y)\sin^2(ky)\,dy .
\tag{22.5}
$$
取 $\varphi=1$ 即核对 (22.4)，而插入不接触西岸的函数就读到零。这里的西岸集中是底摩擦线性模型的结果；增加另一种黏性、改变海盆边界条件或保留非线性，都构成新的边值问题。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1（反转 $\beta$，边层挪到哪里）。** 在相同的只依赖 $y$ 的风型下，把 $\beta>0$ 改成 $\beta<0$。用变换 $x'=L-x$ 推出快变层的位置和厚度。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2（离岸多远已经完成一半回流）。** 对某条满足 $F_0\sin(ky)\ne0$ 的纬线，计算 $\int_0^{c\delta}v(x,y)\,dx$ 在 $r\downarrow0$ 时的极限。用它求西岸回流量完成一半时的 $\xi=c$。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3（只保留内区会漏下多少耗散）。** 用能量恒等式和内区极限直接计算 (22.4)。若反而把 $\psi_{\rm in}=(F_0/\beta)(x-L)\sin(ky)$ 直接代入 $r\int|\nabla\psi|^2$，结果怎样？两者为什么不同？

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4（只统计远离西岸的耗散）。** 令 $0<a_0<L$ 固定，求 $x\ge a_0$ 子区的总耗散极限；再用 (22.5) 求 $\varphi(x,y)=x/L$ 的加权耗散极限。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5（两个极限能换顺序吗）。** 取 $\sin(ky)\ne0$ 的纬线，分别算 $\lim_{r\downarrow0}\lim_{x\downarrow0}\psi_r(x,y)$ 与 $\lim_{x\downarrow0}\lim_{r\downarrow0}\psi_r(x,y)$，并说明两者的差别对应了哪一道边界条件。

</div>
