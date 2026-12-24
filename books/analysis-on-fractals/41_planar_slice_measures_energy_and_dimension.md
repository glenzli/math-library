# 第四十一章　影子中选定一个坐标，它背后的分形切片还能剩多少维

把平面分形投影到一条直线之后，只知道哪些光线有机会穿到集合。若沿着光线再看，绝大多数交点可能只是一个点，也可能是另一块正维数的分形。本章不直接数切片中的点，而在每条光线周围取一条很窄的带，把原来的概率测度按带的宽度重新归一，再让带宽趋于零。带内的点对不仅要在平面上离得近，还必须有相近的投影坐标，因此上一章的方向概率估计恰好多贡献一个逆距离因子，并从平面能量中扣掉一维。

## 41.1 窄带测度的弱极限

沿用[上一章](40_planar_projection_energy_and_l2_densities.md)的 $K,\mu,\pi_\theta,\eta$。设 $\mu$ 为非零有限正测度并且 $I_1(\mu)<\infty$。固定一个使 $\nu_\theta=f_\theta\,dt$ 的方向（这种方向占满方向测度）。令

$$
\mu_{\theta,t,\delta}
=\frac{\mathbf1_{\lvert\pi_\theta(x)-t\rvert<\delta}}{2\delta}\,\mu
\qquad (\delta>0).
\tag{41.1}
$$

其总质量是 $f_{\theta,\delta}(t)$，通常既不等于一，也不必对每个 $t$ 都为正。

对任何连续实值函数 $g\in C(K)$，其加权推前 $\nu_\theta^g=(\pi_\theta)_*(g\mu)$ 满足变差测度 $|\nu_\theta^g|\le\|g\|_\infty\nu_\theta$，故有可积密度 $f_\theta^g$。Lebesgue 微分定理给

$$
\int g\,d\mu_{\theta,t,\delta}
=\frac1{2\delta}\int_{t-\delta}^{t+\delta} f_\theta^g(u)\,du
\longrightarrow f_\theta^g(t)
$$

对几乎所有 $t$ 成立。但异常集可能随 $g$ 而变，不能直接对不可数个 $g$ 取交。

为解决这个问题，选 $C(K)$ 中可数一致稠密的函数集，并把常数一加入。对这些测试函数取全长度测度集合的交。对每个属于该交的 $t$，带测度总质量趋向有限的 $f_\theta(t)$，从而小带宽下总质量有统一上界。对任意 $g$，使用稠密集一致逼近，再乘这一质量上界，可以证明 $\int g\,d\mu_{\theta,t,\delta}$ 有极限。所得极限是正的有界线性泛函。Riesz 表示定理将它表示成紧集 $K$ 上唯一有限正测度 $\mu_{\theta,t}$。于是

$$
\mu_{\theta,t,\delta}\rightharpoonup\mu_{\theta,t},\qquad
\mu_{\theta,t}(K)=f_\theta(t)
\quad\text{对几乎所有 }t.
\tag{41.2}
$$

取 $g(x)=\lvert\pi_\theta(x)-t\rvert$，带内此函数小于 $\delta$，故极限积分为零。由它非负且只在 $\pi_\theta(x)=t$ 时为零，得到 $\mu_{\theta,t}$ 支撑于切片 $K_{\theta,t}=K\cap\pi_\theta^{-1}(\{t\})$。若 $f_\theta(t)>0$，这份切片测度非零。

## 41.2 在所有角度和所有截距中平均切片能量

设 $0<s<1$，并进一步要求 $I_{s+1}(\mu)<\infty$。因 $\lvert x-y\rvert\le1$ 时一阶核不大于 $s+1$ 阶核，而距离大于一的贡献有界，故上一节的 $I_1$ 前提自动成立。

直接把 (41.1) 代入 $s$ 能量，并先对 $t$ 积分。对固定的点 $x,y$，这两个点同时落于宽 $2\delta$ 带中的可选截距形成两区间的交，长度为 $(2\delta-\lvert\pi_\theta(x-y)\rvert)_+$。于是

$$
\begin{aligned}
\int_{\mathbb R} I_s(\mu_{\theta,t,\delta})\,dt
&=\iint \lvert x-y\rvert^{-s}\frac{(2\delta-\lvert\pi_\theta(x-y)\rvert)_+}{4\delta^2}\,d\mu(x)d\mu(y).
\end{aligned}
\tag{41.3}
$$

由 Tonelli 定理和 (40.1)，再对 $\theta$ 积分可得

$$
\int\!\int I_s(\mu_{\theta,t,\delta})\,dt\,d\eta(\theta)
\le I_{s+1}(\mu).
\tag{41.4}
$$

这一步的关键是带内一份测度除以宽度，点对带来宽度的平方；截距积分还原一份宽度，方向概率再把余下的逆宽度换成逆距离。估计因此正好损失一维。

对任意 $M>0$，将核截断为 $\min(M,\lvert x-y\rvert^{-s})$，并在对角线赋值 $M$。它在 $K\times K$ 连续有界。若 $\lambda_j\rightharpoonup\lambda$ 为 $K$ 上有限正测度弱收敛，由总质量受界且连续函数有限和张量积在 $C(K\times K)$ 稠密，可知 $\lambda_j\otimes\lambda_j\rightharpoonup\lambda\otimes\lambda$。对截断核取积分极限，再令 $M\to\infty$，便得到 $I_s(\lambda)\le\liminf_j I_s(\lambda_j)$。

为避免参数可测性的隐患，取 $\delta_j=2^{-j}$。带测度对每个连续测试函数的积分在 $(\theta,t)$ 上可测（Borel 指示函数与有界函数相乘后对固定测度积分）。上一节的可数测试函数法在几乎处处方向下给出几乎处处截距的弱收敛：可数读数收敛且常数一读数受界等条件都可测，故由 Fubini 定理得到联合满测度集合。在其余参数处令极限测度为零。截断能量由弱极限逼近，因而极限能量也是联合可测。Fatou 引理和 (41.4) 给出

$$
\boxed{\int\!\int I_s(\mu_{\theta,t})\,dt\,d\eta(\theta)\le I_{s+1}(\mu).}
\tag{41.5}
$$

因此对几乎每个方向，几乎每个 $t$ 都有有限切片 $s$ 能量；在其中 $f_\theta(t)>0$ 的截距上，切片测度非零。上一章的有限能量维数下界随即给 $\dim_H K_{\theta,t}\ge s$。由于 $\int f_\theta=\mu(K)>0$，这份正质量截距集具有正 Lebesgue 测度。

## 41.3 切片的维数上界无须方向平均

设 $d=\dim_H K>1$。任意固定方向下都能证明切片在几乎每个截距上的维数不超过 $d-1$。取理想指数 $u>d$，于是 $\mathcal H^u(K)=0$。对每个正整数 $j$，取可数开球覆盖 $K$，使其直径 $r_{j,i}<2^{-j}$，且 $\sum_i r_{j,i}^u<2^{-j}$。在截距 $t$ 上，仅保留投影包含 $t$ 的覆盖球。这些球与切线的交覆盖 $K_{\theta,t}$，直径不超过原球的直径。令

$$
G_j(t)=\sum_i r_{j,i}^{u-1}\mathbf1_{\pi_\theta(B_{j,i})}(t).
$$

每个球的投影长度恰为直径，因此

$$
\int_{\mathbb R} G_j(t)\,dt=\sum_i r_{j,i}^u<2^{-j}.
\tag{41.6}
$$

由非负级数的 Tonelli 定理，$\sum_jG_j(t)<\infty$ 对几乎所有 $t$ 成立，故 $G_j(t)\to0$。这说明切片的 $u-1$ 维 Hausdorff 测度为零。对可数列 $u\downarrow d$ 取交，得所需上界。若切片为空，当然不能由这一上界反推切片非空。

若 $K$ 有一份非零有限正测度，其 $I_r(\mu)$ 对所有 $0<r<d$ 都有限，则 (41.5) 可对可数的 $s\uparrow d-1$ 同时应用；注意每次切片测度由同一个弱极限构成，不随 $s$ 改变。结合上界就得

$$
\boxed{\dim_H K_{\theta,t}=d-1}
\quad
\text{对几乎所有 }\theta,\ \text{几乎所有满足 }f_\theta(t)>0\text{ 的 }t .
\tag{41.7}
$$

上式不声称所有落入投影的截距均有此维数。密度零集上的切片仍可能非空。若只有对单个 $s+1<d$ 的能量有限性，(41.5) 仅给相应的单个下界 $s$；不应在没有同一测度的各阶控制时直接写成 (41.7)。

## 41.4 四角 Cantor 集与异常的对角切片

取上一章的 $K=C\times C$，$d=\log4/\log3$。球质量的统一界给 $I_r(\sigma\otimes\sigma)<\infty$ 对全部 $r<d$，所以一般方向存在正长度的一批截距，其切片维数恰为

$$
d-1=\frac{\log(4/3)}{\log3}.
$$

而水平坐标投影的任意截距 $t\in C$，对应切片 $\{t\}\times C$ 的维数为 $\log2/\log3$，比上式大整整 $1-\log2/\log3$。这些截距组成的投影本身长度为零，因而与固定方向上几乎每个截距的上界没有矛盾。

此外，沿对角坐标 $\pi_{\pi/4}(x,y)=(x+y)/\sqrt2$，截距 $t=1/\sqrt2$ 的切片为 $\{(x,1-x):x\in C\}$（Cantor 集关于 $1/2$ 对称）。映射 $x\mapsto(x,1-x)$ 将距离统一放大 $\sqrt2$，故该切片仍具有 $\log2/\log3$ 的维数。单个特殊截距可能远高于典型结果。这些例子也说明“在所有方向和截距中平均”不能换成逐条光线的结论。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 对均匀概率测度在单位正方形上的例子，取 $\theta=0$、$t\in(0,1)$。实际计算窄带测度对连续函数 $g$ 的极限及其总质量；对于 $t<0$ 又怎样？

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 对 $\delta>0$ 及投影差 $a\ge0$，计算两个宽 $2\delta$ 窗口的截距平均权重。用 (40.1) 估计它的方向平均，解释为什么将宽度归一化误写为 $(2\delta)^{-2}$（每份带测度）会破坏 (41.4)。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 令 $\lambda$ 为单位区间上的均匀概率测度。验证 $I_s(\lambda)=2/[(1-s)(2-s)]$ 对 $0<s<1$；当 $s\ge1$ 时发生什么？这对练习 41.1 的切片指数有何意义？

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 当第 $j$ 组球覆盖只满足 $\sum_i r_{j,i}^u\le 1/j$ 时，能否直接由 (41.6) 的思路断言 $\sum_jG_j$ 几乎处处有限？给出仍能推出几乎处处维数上界的办法。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 中三分 Cantor 集的四角积沿 $\theta=\pi/4$ 的坐标投影为何有整个区间长度？计算截距 $0,\sqrt2,1/\sqrt2$ 的三份切片维数。结合上一章解释为什么正长度投影并不足以保证全部切片满足 (41.7)。

</div>
