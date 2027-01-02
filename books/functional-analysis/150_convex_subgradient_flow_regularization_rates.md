# 第一百五十章 凸次微分流的即时正则化与能量收敛率

即使初点只有有限范数而没有有限能量，凸次微分流也会立即进入次微分定义域。本章证明这一正则化性质，并对存在极小点的情形导出距离、能量与速度界。证明不依赖有限维紧致性。通过较早的比较点得到能量控制，再传到任意正时间，可以把初值的范数逼近与轨道的强解性质联系起来。

## 150.1 从一般初值逼近

设 $H$ 为实 Hilbert 空间，$\phi$ 为正常下半连续凸函数，$A=\partial\phi$ 极大单调，其收缩半群 $S(t)$ 由第147章构造于 $X=\overline{D(A)}$。给定 $x\in X$，取 $x_n\in D(A)$ 且 $x_n\to x$，记 $u_n(t)=S(t)x_n$、$u(t)=S(t)x$。由收缩性得 $u_n\to u$ 在每个 $[0,T]$ 上于范数一致收敛。

取固定的 $v\in D(A)$ 和 $q\in Av$。对强解 $u_n$，演化变分不等式与上一章的能量等式分别给出

$$
\frac12\frac d{dt}\|u_n(t)-v\|^2+\phi(u_n(t))\le\phi(v),
\qquad
\phi(u_n(t))+\int_s^t\|u_n'\|^2=\phi(u_n(s)).
$$

特别地，能量非增。对 EVI 从 $0$ 积分到 $t>0$，利用 $\phi(u_n(r))\ge\phi(u_n(t))$，得

$$
\phi(u_n(t))\le\phi(v)+\frac{\|x_n-v\|^2}{2t}.
$$

取下极限：

$$
\phi(u(t))\le\phi(v)+\frac{\|x-v\|^2}{2t}\qquad(t>0).
$$

由于原 EVI 对任意有限能量比较点成立，此处 $v$ 可取任意有限能量点。选取固定的图点 $(v,q)$ 可进一步建立整个轨道能量的一致下界

$$
\phi(u_n(t))\ge\phi(v)+\langle q,u_n(t)-v\rangle.
$$

在任一有界闭时间区间上，$u_n$ 为一致有界函数族，故右侧有一个与 $n$ 无关的有限下界。

## 150.2 正时间强解与定义域恢复

**定理（即时强正则化）。** 对每个 $x\in X$ 和任意 $0<a<b$，$u=S(\cdot)x$ 在 $[a,b]$ 上 Lipschitz 连续，属于 $W^{1,2}(a,b;H)$，且 $-u'(t)\in Au(t)$ 几乎处处；进一步， $u(t)\in D(A)$ 对所有 $t>0$ 成立。

**证明。** 在 $[a/2,b]$，由150.1节的能量上下界及强解的能量等式，存在与 $n$ 无关的常数 $C$，使

$$
\int_{a/2}^b\|u_n'\|^2\le C.
$$

对强解，由收缩性与半群律，对任意固定 $h>0$，

$$
\|u_n(t+h)-u_n(t)\|\le\|u_n(s+h)-u_n(s)\|\qquad(t\ge s\ge0).
$$

令 $h\downarrow0$，在导数存在的满测度时刻上可知速度范数单调非增。因此对于几乎所有 $t\in[a,b]$，有

$$
\frac a2\|u_n'(t)\|^2\le\int_{a/2}^a\|u_n'(s)\|^2ds\le C.
$$

由此得到 $[a,b]$ 上统一 Lipschitz 常数 $\sqrt{2C/a}$，故极限也 Lipschitz 连续。令 $p_n=-u_n'$，在 $L^2(a,b;H)$ 中抽取弱收敛子列 $p_n\rightharpoonup p$。由轨道一致收敛及分布导数的唯一性知 $p=-u'$。

为证明极限图归属，取随时间变化的可测测试图点，从而无须构造不可数个固定图点的公共满测度集

$$
y(t)=J_1(u(t)+p(t)),\qquad q(t)=u(t)+p(t)-y(t)\in Ay(t).
$$

预解为 Lipschitz 映射，故 $y,q$ 均平方可积。单调性在几乎处处的时刻给出 $\langle p_n-q,u_n-y\rangle\ge0$。积分并由强弱配对连续性取极限，得

$$
0\le\int_a^b\langle p-q,u-y\rangle=-\int_a^b\|u-y\|^2.
$$

因此 $u=y$ 几乎处处，且 $p=q\in Au$。故极限轨道在正时间上为强解。

再固定任意 $t>0$，在包含 $t$ 的正时间闭区间内，极限轨道 Lipschitz，故可选择具有相应图归属关系的时刻 $t_j\to t$ 使 $p(t_j)\in Au(t_j)$ 且其范数一致有界。在 Hilbert 空间中提取弱收敛子列 $p(t_j)\rightharpoonup p_*$，同时 $u(t_j)\to u(t)$ 强收敛。对于每个 $(z,w)\in\operatorname{Graph}A$，单调性与取极限给出 $\langle p_*-w,u(t)-z\rangle\ge0$。由极大单调性得 $p_*\in Au(t)$。于是 $u(t)\in D(A)$。定理得证。

在任意正时间区间应用第149章链式法则，得能量等式和连续非增性。若初始能量有限，可取 $x_n=J_{1/n}x$，由近端极小性 $\phi(x_n)\le\phi(x)$。预解在参数趋零时在 $X$ 中逐点范数收敛于恒等映射：对图点 $z\in D(A)$，取 $w\in Az$，则 $\|J_{1/n}z-z\|\le\|w\|/n$，由收缩性与稠密性推广至 $X$。由一致能量下界及耗散等式得 $\int_0^T\|u_n'\|^2$ 的一致界。取弱收敛子列并重复上述积分图测试（无需统一 Lipschitz），得到在整个 $[0,T]$ 上具有平方可积速度的强解及

$$
\phi(u(t))+\int_0^t\|u'\|^2=\phi(x).
$$

若 $\phi(x)=+\infty$，下半连续性和 $u(t)\to x$ 则说明 $\phi(u(t))\to+\infty$ 当 $t\downarrow0$；故从初始时刻开始不一定具有有限的能量与耗散积分。

## 150.3 极小点存在时的定量界

若 $\bar x$ 是极小点，令 $R=\|x-\bar x\|$、$E(t)=\phi(u(t))-\phi(\bar x)$。由150.1节得

$$
0\le E(t)\le\frac{R^2}{2t}.
$$

固定 $t>0$，由能量等式和速度非增，对于几乎所有 $r\ge t$，

$$
\frac t2\|u'(r)\|^2
\le\int_{t/2}^t\|u'(s)\|^2ds
=E(t/2)-E(t)\le R^2/t.
$$

沿有效时刻 $r\downarrow t$ 应用150.2节的强弱图闭性论证，得到 $Au(t)$ 中存在一个范数不超过 $\sqrt2 R/t$ 的元素。所以其唯一最小范数元 $A^0u(t)$ 满足

$$
\|A^0u(t)\|\le\frac{\sqrt2R}{t}.
$$

最小范数元由非空次微分值集的闭凸性唯一确定。

若进一步 $\phi$ 具有强凸常数 $\mu>0$，即 $\phi(z)-\mu\|z\|^2/2$ 凸，则对每个 $p\in\partial\phi(z)$ 有

$$
\phi(v)\ge\phi(z)+\langle p,v-z\rangle+\frac\mu2\|v-z\|^2.
$$

证明：将强凸不等式用于 $(1-\theta)z+\theta v$，与普通次梯度不等式结合，除以 $\theta>0$ 后令 $\theta\downarrow0$。取 $v=\bar x$，以 $D(t)=\|u(t)-\bar x\|^2/2$，强凸 EVI 为 $D'+\mu D+E\le0$。乘以积分因子 $e^{\mu t}$，后积分，并用能量单调性，

$$
\frac{e^{\mu t}-1}{\mu}E(t)\le D(0)-e^{\mu t}D(t)\le R^2/2 .
$$

对一般初值先在正时间区间积分，再令起始时刻趋零，对非负的 $E$ 应用单调收敛定理。因此

$$
E(t)\le\frac{\mu R^2}{2(e^{\mu t}-1)} .
$$

另一方面，由强凸支撑不等式及对 $\langle p,z-v\rangle-\mu\|v-z\|^2/2$ 的配方估计，任何 $p\in\partial\phi(z)$ 均满足 $\phi(z)-\phi(\bar x)\le\|p\|^2/(2\mu)$。由能量等式得 $E'\le-2\mu E$，故

$$
E(t)\le E(s)e^{-2\mu(t-s)}\qquad(t\ge s>0).
$$

若初始能量有限，亦可取 $s=0$。强凸支撑不等式还给出 $E(t)\ge\mu D(t)$，故 $D'+2\mu D\le0$，推出 $\|u(t)-\bar x\|\le e^{-\mu t}R$。上述估计分别给出能量差、速度范数及距离的控制。

## 150.4 无穷初始能量例子

在 $\ell^2$ 上定义 $\phi(x)=\frac12\sum_{n\ge1}n^2|x_n|^2$，允许发散时取 $+\infty$。取 $x_n=1/n$，则 $x\in\ell^2$ 而 $\phi(x)=+\infty$。次微分为对角算子 $Az=(n^2z_n)_n$，其定义域为 $\sum n^4|z_n|^2<\infty$（由有限支集方向必要性与展开平方充分性得到）。有限支集逼近及上一章线性坐标公式给出

$$
u_n(t)=e^{-n^2t}/n,\qquad
\phi(u(t))=\frac12\sum_{n\ge1}e^{-2n^2t}.
$$

对 $t>0$，能量与速度平方级数均收敛，且 $u(t)\in D(A)$。当 $t\downarrow0$，能量趋于正无穷。此例说明正时间的即时正则化并不要求初始能量有限。

## 习题

<div data-mb-exercise="ch150-ex01">

由积分形式的 EVI 与能量单调性证明强解的 $R^2/(2t)$ 能量界；说明如何推广至定义域闭包初值。

</div>

<div data-mb-exercise="ch150-ex02">

设 $\phi$ 为凸函数且有极小点。用正时间能量等式证明速度上界 $\sqrt2R/t$，说明该估计为何对每个正时间的最小范数次梯度成立。

</div>

<div data-mb-exercise="ch150-ex03">

若 $x\in X$ 具有有限能量，证明 $x_n=J_{1/n}x$ 的能量收敛到 $\phi(x)$，并说明无限初始能量时不能由此获得一致初始能量上界。

</div>

<div data-mb-exercise="ch150-ex04">

对 $\phi(z)=\mu\|z\|^2/2$（$\mu>0$），直接求解半群，验证距离与能量的指数收敛率恰取等号，以及本章依赖初值距离的能量上界。

</div>

<div data-mb-exercise="ch150-ex05">

在本章的 $\ell^2$ 对角例子中，直接计算 $\int_s^t\|u'(r)\|_{\ell^2}^2\,dr$（$0<s<t$），证明能量等式；再证明从 $0$ 开始的耗散积分发散。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十章)
