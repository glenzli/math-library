# 第五十章　坏投影不仅角平均很少，它们还能有多大的 Hausdorff 维数

第四十章通过对所有方向均匀平均，证明足够高维的平面分形几乎每个方向都有平方可积的投影密度。但均匀平均零测的例外方向仍可能存在很大的分形集合。本章把角度测度也换成 Frostman 测度，并利用紧支撑 Fourier 变换的频域局部化，证明例外方向的 Hausdorff 维数受到明确上界。该论证适用于任意环境维数的直线投影。

## 50.1 两种 Frostman 尺度

设 $d\ge2$，$\mu$ 为 $\mathbb R^d$ 上紧支撑非零有限正测度，满足 $s$ 阶 Frostman 上界

$$
 \mu(B(x,r))\le C_\mu r^s,\qquad 0<r\le1,\quad 0<s\le d .
$$

设 $\eta$ 是单位球面 $S^{d-1}$ 上的有限正测度，满足球面欧氏距离下的 $t$ 阶上界 $\eta(B(\theta,r))\le C_\eta r^t$，$0<t\le d-1$。它们分别描述源测度的局部质量与方向集合的拥挤程度，不需要两个测度本身具有 Fourier 衰减。

令 $p_\theta(x)=x\cdot\theta$ 为向直线的投影，$\mu_\theta=(p_\theta)_*\mu$。采用 $\widehat\mu(\xi)=\int e^{-2\pi i x\cdot\xi}\,d\mu(x)$，则

$$
 \widehat{\mu_\theta}(r)=\widehat\mu(r\theta).
 \tag{50.1}
$$

因此希望控制 $\int_\theta\int_{\mathbb R}|\widehat\mu(r\theta)|^2\,dr\,d\eta(\theta)$，以一维 Plancherel 得投影 L² 密度。困难在于 $\eta$ 可以奇异，不能直接用普通球面面积极坐标将它代入 Euclidean Fourier 能量。

## 50.2 源测度的球频域积分

**引理 50.1。** 对 $R\ge1$，有

$$
 \boxed{\int_{|\xi|\le R}|\widehat\mu(\xi)|^2\,d\xi
                \le C R^{d-s}.}
 \tag{50.2}
$$

**证明。** 因在球内 Gaussian 权 $e^{-\pi|\xi|^2/R^2}\ge e^{-\pi}$，用 Fourier Gaussian 恒等式（有限测度，积分绝对可交换）得

$$
 \int_{|\xi|\le R}|\widehat\mu|^2
 \le e^\pi R^d\iint e^{-\pi R^2|x-y|^2}\,d\mu(x)d\mu(y).
$$

固定 $x$，半径 $R^{-1}$ 的球质量至多 $CR^{-s}$；对外面的二进环 $2^j/R<|x-y|\le2^{j+1}/R$，Gaussian 衰减不超过 $e^{-\pi 2^{2j}}$，质量上界可取 $C(2^{j+1}/R)^s$（半径超过一时加大常数，由总质量有限仍成立）。求和得到内积分至多 $CR^{-s}$，乘总质量和 $R^d$ 即得。证毕。

注意这只是频域积分上界，不声称每个频率的 $\widehat\mu$ 都点态衰减。

## 50.3 将角度测度拉成频域的放射层

对 $R\ge1$，定义频域测度 $\lambda_R$ 为 $dr\,d\eta(\theta)$ 在 $R\le r\le2R$ 下经 $(r,\theta)\mapsto r\theta$ 的推前。其质量为 $R\eta(S^{d-1})$，支撑在对应频域环带。对于任意频域球 $B(z,L)$，$L\ge1$，有

$$
 \boxed{\lambda_R(B(z,L))\le C R^{-t} L^{t+1}.}
 \tag{50.3}
$$

确实若球与该环带相交且 $L$ 小于 $R/4$，取交集中一个点 $r_0\theta_0$。所有交集点的径向坐标都落在长度不超过 $2L$ 的区间（由 $||\xi|-|z||\le L$）。且由两点距离不超过 $2L$，有
$r|\theta-\theta_0|\le|r\theta-r_0\theta_0|+|r-r_0|\le4L$，所以方向落在半径 $4L/R$ 的球面邻域。由 $\eta$ 的 Frostman 控制及径向长度，可得 (50.3)。若 $L\ge R/4$ 或方向半径已经达到一，则直接用总质量上界也给同量级结论。对半径不足一的球，使用包含它的单位球即可。

与普通 Euclidean 环带体积相比，(50.3) 揭示角度测度贡献 $R^{-t}$，但仍需把对 $\lambda_R$ 的积分转为普通 Lebesgue 积分。

## 50.4 紧支撑带来的频域局部化

取光滑紧支撑函数 $\varphi$ 在 $\operatorname{supp}\mu$ 的一个邻域恒等于一，于是 $\varphi\mu=\mu$。Fourier 乘积公式得 $\widehat\mu=\widehat\varphi*\widehat\mu$。由于 $\widehat\varphi$ 快速衰减且可积，用 Cauchy 不等式，

$$
 |\widehat\mu(\xi)|^2
 \le \|\widehat\varphi\|_1\int |\widehat\varphi(\xi-\zeta)|
                                   |\widehat\mu(\zeta)|^2\,d\zeta .
 \tag{50.4}
$$

对 $\lambda_R$ 积分，使用 Tonelli 定理，得

$$
 \int|\widehat\mu|^2\,d\lambda_R
 \le C\int |\widehat\mu(\zeta)|^2 W_R(\zeta)\,d\zeta,\qquad
 W_R(\zeta)=\int|\widehat\varphi(\xi-\zeta)|\,d\lambda_R(\xi).
$$

由 (50.3) 对以 $\zeta$ 为中心的频域单位球与二进环求和，利用 Schwartz 衰减，得到对所有 $\zeta$ 一致的 $W_R(\zeta)\le C R^{-t}$。于是对 $R/2\le|\zeta|\le3R$ 部分，(50.2) 给上界 $C R^{d-s-t}$。

在其余区域，$\zeta$ 与 $\lambda_R$ 的每个支撑点 $\xi$ 距离至少 $R/2$，又因 $|\widehat\mu|\le\mu(\mathbb R^d)$，由 Fubini 后的 Schwartz 函数尾积分，对任意固定 $N>0$ 有

$$
 \int_{\{|\zeta|<R/2\}\cup\{|\zeta|>3R\}}
     |\widehat\mu(\zeta)|^2 W_R(\zeta)\,d\zeta
  \le C_N R\,R^{-N-1}=C_N R^{-N}.
$$

其中取足够大的 Schwartz 衰减阶即可。在 $R\ge1$ 上选择 $N$ 足以使尾项小于主界。因此

$$
 \boxed{\int_{S^{d-1}}\int_R^{2R}|\widehat\mu(r\theta)|^2\,dr\,d\eta(\theta)
          \le C R^{d-s-t}.}
 \tag{50.5}
$$

源测度的空间球质量与方向测度的球质量现在相遇于同一个指数。这一步本质上是由紧支撑带来的频域“厚化”估计，不是将奇异方向测度粗略替换成均匀球面面积。

## 50.5 Hausdorff 例外集的界

**定理 50.1。** 若 $s+t>d$，则对 $\eta$ 几乎每个 $\theta$，投影 $\mu_\theta$ 具有平方可积密度。

**证明。** 在 (50.5) 取 $R=2^j$，因 $d-s-t<0$ 可求和；$|r|\le1$ 的积分由总质量控制，而负半轴与正半轴的模长相同（$\mu$ 为实正测度）。故 $\int_\theta\int_\mathbb R|\widehat\mu(r\theta)|^2dr\,d\eta(\theta)<\infty$。Tonelli 给几乎每个方向的内积分有限，由 (50.1) 与 Plancherel，有限测度的 Fourier 变换在 $L^2$ 时该测度具有 $L^2$ 密度。证毕。

设紧集 $E\subset\mathbb R^d$，$D=\dim_H E>1$，定义坏投影方向为使 $\mathcal L^1(p_\theta E)=0$ 的 $\theta$。那么

$$
 \boxed{\dim_H\{\theta:\mathcal L^1(p_\theta E)=0\}\le d-D.}
 \tag{50.6}
$$

为证明，先取任意 $1<s<D$，由 Frostman 引理选取支撑在 $E$ 的非零 $s$ 阶测度 $\mu$。若坏集合维数大于 $d-s$，则可在其中取一个 $t>d-s$ 阶非零 Frostman 测度 $\eta$。更严谨地，可先考察包含坏集合的 Borel 集
$\{\theta:\int_\mathbb R|\widehat\mu(r\theta)|^2dr=\infty\}$：积分在紧 $r$ 区间上连续，截断递增所以该集合 Borel，坏投影必属于其中（非零绝对连续投影不能支撑于零长度集）。若该 Borel 集维数超过 $d-s$，Frostman 引理的 Borel 版本给支撑于该集合意义下的概率测度（取紧子集也可），选 $t>d-s$。定理 50.1 将迫使几乎每个方向内积分有限，与支撑性质矛盾。因此其维数至多 $d-s$，再令 $s\uparrow D$ 得 (50.6)。

这个结论加强了均匀角平均的叙述：例如 $d=2,D>1$ 时坏方向集合维数至多 $2-D<1$。它在端点 $s+t=d$ 时不作有限性保证，因为 (50.5) 的二进和不再收敛。

## 习题

<div data-mb-exercise="ch50-ex01">

**练习 50.1。** 若 $\mu$ 的 Frostman 指数为 $s=7/4$，环境维数二、$\eta$ 的方向 Frostman 指数为 $t=1/2$，求 (50.5) 的二进衰减指数，并说明投影结论。

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2。** 对三维紧集 $E$ 的 Hausdorff 维数 $D=9/4$，使用 (50.6) 求坏直线投影方向集合的维数上界；与方向球面的维数比较。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3。** 若一个频域球半径 $L$ 满足 $L\ge R/4$，直接用 $\lambda_R$ 的总质量证明 (50.3)，说明常数可依 $t$ 但不依 $R,L$。

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4。** 若二维源 $s=3/2$ 与方向 $t=1/2$，逐层估计 (50.5) 在端点给什么上界？解释为何此论证不能推出投影密度有限而也不能断言必发散。

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5。** 对三维中满维紧集 $E$（$D=3$，不假设其体积正），由 (50.6) 给坏方向维数。若另有一个维数正的方向紧集，是否所有方向必坏？

</div>

[查看本章题解](SOLUTIONS.md#第五十章)
