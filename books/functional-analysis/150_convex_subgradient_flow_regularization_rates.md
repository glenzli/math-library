# 第一百五十章 凸次微分流的即时正则化与能量收敛率

即使初点只属于次微分定义域的闭包而没有有限能量，凸次微分流也会立即进入次微分定义域。本章证明这一正则化性质，并对存在极小点的情形导出距离、能量与速度界。证明不依赖有限维紧致性。通过较早的比较点得到能量控制，再传到任意正时间，可以把初值的范数逼近与轨道的强解性质联系起来。

## 150.1 定义域闭包初值的近似与能量估计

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

上述 EVI 对任意有限能量比较点均成立，因此能量上界适用于任意 $v\in\operatorname{dom}\phi$。此外，因 $A$ 极大单调，其图非空（Minty 满射定理），可固定图点 $(v,q)\in\operatorname{gra}A$，则 $\phi(v)$ 为有限值，由对应次梯度不等式得到统一能量下界

$$
\phi(u_n(t))\ge\phi(v)+\langle q,u_n(t)-v\rangle.
$$

在任一有界闭时间区间上，$u_n$ 为一致有界函数族，故右侧有一个与 $n$ 无关的有限下界。

## 150.2 正时间即时正则化及强解性质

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

由上述速度界知每个 $u_n$ 在 $[a,b]$ 上均具有 Lipschitz 常数 $\sqrt{2C/a}$（利用强解的绝对连续性积分），故其一致范数极限 $u$ 亦为 Lipschitz 函数。令 $p_n=-u_n'$，由有界性可在 $L^2(a,b;H)$ 中抽取弱收敛子列 $p_n\rightharpoonup p$。对固定 $t\in[a,b]$，有 $u_n(t)=u_n(a)-\int_a^t p_n(s)ds$；由积分算子的有界线性性，取弱极限并与一致范数极限比较，得 $u(t)=u(a)-\int_a^t p(s)ds$，故 $u\in W^{1,2}(a,b;H)$、$p=-u'$ 几乎处处。

为证明极限图归属，取随时间变化的可测测试图点，从而无须构造不可数个固定图点的公共满测度集

$$
y(t)=J_1(u(t)+p(t)),\qquad q(t)=u(t)+p(t)-y(t)\in Ay(t).
$$

由于 $u,p$ 强可测且平方可积，$J_1$ 为 Lipschitz 映射且 $\|J_1 z\|\le\|z\|+\|J_1 0\|$，故 $y,q$ 均为 Bochner 平方可积函数。对每个 $n$，在几乎处处的时刻将图点 $(u_n,p_n)$ 与 $(y,q)$ 作单调比较，得 $\langle p_n-q,u_n-y\rangle\ge0$。两因子平方可积，积分后由 $u_n\to u$ 于 $L^2$ 强收敛、$p_n\rightharpoonup p$ 于 $L^2$ 弱收敛及强弱内积配对连续性，得

$$
0\le\int_a^b\langle p-q,u-y\rangle=-\int_a^b\|u-y\|^2.
$$

因此 $u=y$ 几乎处处，且 $p=q\in Au$。故极限轨道在正时间上为强解。

再固定任意 $t>0$，取 $0<a<t<b$，轨道在该闭区间 Lipschitz 连续，且 $p=-u'$ 几乎处处有界并满足 $p(r)\in Au(r)$。从具有这两个性质的满测度集合中选取 $t_j\to t$，则 $p(t_j)$ 有统一范数上界。由 Hilbert 空间有界序列的弱子列紧性，提取子列使 $p(t_j)\rightharpoonup p_*$，且由连续性 $u(t_j)\to u(t)$ 于范数。利用第140章的强弱序列图闭性，得 $p_*\in Au(t)$。故 $u(t)\in D(A)$ 对所有正时间成立。证毕。

在任意正时间闭区间应用第149章凸链式法则，得能量耗散等式与能量连续非增性。若初始能量有限且 $x\in X$，令 $x_n=J_{1/n}x$，则 $x_n\in D(A)$ 且由近端极小性 $\phi(x_n)\le\phi(x)$。对任一 $z\in D(A)$ 及 $w\in Az$，有 $J_{1/n}(z+w/n)=z$，由非扩张性得 $\|J_{1/n}z-z\|\le\|w\|/n$，再得 $\|J_{1/n}x-x\|\le2\|x-z\|+\|w\|/n$。用 $D(A)$ 在 $X$ 中稠密性知 $x_n\to x$。收缩性保证相应强解 $u_n$ 一致范数收敛于 $u$；由统一能量下界与 $\int_0^T\|u_n'\|^2=\phi(x_n)-\phi(u_n(T))$、$\phi(x_n)\le\phi(x)$ 得全区间速度的平方可积一致界。取 $-u_n'$ 的弱收敛子列，利用积分算子从 $L^2(0,T;H)$ 到 $H$ 的有界线性性和轨道一致极限，得到 $u\in W^{1,2}(0,T;H)$；重复上述时间依赖的图测试即可识别 $-u'\in Au$ 几乎处处。应用第149章链式法则（包括端点）得

$$
\phi(u(t))+\int_0^t\|u'\|^2=\phi(x).
$$

若 $\phi(x)=+\infty$，由下半连续性及 $u(t)\to x$ 知 $\phi(u(t))\to+\infty$ 当 $t\downarrow0$。对任意固定 $T>0$，已经证明 $\phi(u(T))<+\infty$，且正时间能量等式给 $\int_s^T\|u'\|^2=\phi(u(s))-\phi(u(T))$（$0<s<T$）。令 $s\downarrow0$，右侧趋于正无穷，由非负积分的单调收敛定理得 $\int_0^T\|u'\|^2=+\infty$。因此一般初始能量无限时不能期待包含初始时刻的有限平方耗散。

## 150.3 极小点存在时的定量界

若 $\bar x$ 是极小点，令 $R=\|x-\bar x\|$、$E(t)=\phi(u(t))-\phi(\bar x)$。由150.1节得

$$
0\le E(t)\le\frac{R^2}{2t}.
$$

由半群的收缩性和半群律，第2节的同一前向差商比较也直接适用于极限轨道 $u$；结合正时间的 Lipschitz 正则性，在导数存在的时刻，其速度范数非增。固定 $t>0$，由能量等式和速度非增，对于几乎所有 $r\ge t$，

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

证明：取 $z$ 有次梯度 $p$ 及任意有限能量点 $v$。对 $0<\theta<1$，强凸性给 $\phi((1-\theta)z+\theta v)\le (1-\theta)\phi(z)+\theta\phi(v)-(\mu/2)\theta(1-\theta)\|v-z\|^2$，而次梯度不等式给左端至少 $\phi(z)+\theta\langle p,v-z\rangle$。合并、除以 $\theta$ 再令 $\theta\downarrow0$ 即得，若 $\phi(v)=+\infty$ 则结论平凡成立。令 $v=\bar x$、$z=u(t)$、$p=-u'(t)$，记 $D(t)=\|u(t)-\bar x\|^2/2$，得强凸 EVI：$D'(t)+\mu D(t)+E(t)\le0$ 几乎处处于正时间。乘以积分因子 $e^{\mu t}$ 后从 $s>0$ 积分至 $t>s$，由 $E$ 非增性得 $e^{\mu t}D(t)-e^{\mu s}D(s)+[(e^{\mu t}-e^{\mu s})/\mu]E(t)\le0$。令 $s\downarrow0$，利用 $u(s)\to x$ 即得

$$
\frac{e^{\mu t}-1}{\mu}E(t)\le D(0)-e^{\mu t}D(t)\le R^2/2 .
$$

该推导直接从正时间积分后令起始时刻趋于零，因此不要求初始能量有穷。也可由 $E\ge0$ 对积分项使用单调收敛定理。由此得到

$$
E(t)\le\frac{\mu R^2}{2(e^{\mu t}-1)} .
$$

另一方面，由强凸支撑不等式及对 $\langle p,z-v\rangle-\mu\|v-z\|^2/2$ 的配方估计，任何 $p\in\partial\phi(z)$ 均满足 $\phi(z)-\phi(\bar x)\le\|p\|^2/(2\mu)$。由能量等式得 $E'\le-2\mu E$，故

$$
E(t)\le E(s)e^{-2\mu(t-s)}\qquad(t\ge s>0).
$$

若初始能量有限，亦可取 $s=0$。强凸支撑不等式还给出 $E(t)\ge\mu D(t)$，故 $D'+2\mu D\le0$，推出 $\|u(t)-\bar x\|\le e^{-\mu t}R$。上述估计分别给出能量差、速度范数及距离的控制。

## 150.4 初始无限能量的对角演化例

在 $\ell^2$ 上定义 $\phi(x)=\frac12\sum_{n\ge1}n^2|x_n|^2$，允许发散时取 $+\infty$。取 $x_n=1/n$，则 $x\in\ell^2$ 而 $\phi(x)=+\infty$。次微分为对角算子 $Az=(n^2z_n)_n$，其定义域为 $\sum n^4|z_n|^2<\infty$（由有限支集方向必要性与展开平方充分性得到）。对只保留前 $N$ 个坐标的初值，逐坐标解 $u_n^\prime=-n^2u_n$（其余坐标恒零），得到属于 $D(A)$ 的强解。由半群收缩性对这些初值取 $N\to\infty$，得到

$$
u_n(t)=e^{-n^2t}/n,\qquad
\phi(u(t))=\frac12\sum_{n\ge1}e^{-2n^2t}.
$$

对每个 $t>0$，$\sum_{n\ge1} n^4|u_n(t)|^2=\sum_{n\ge1}n^2 e^{-2n^2t}<\infty$（呈高斯衰减，且对任意 $t\ge a>0$ 一致可和），故 $u(t)\in D(A)$；从坐标公式可知在正时间区间 $u_n'(t)=-n e^{-n^2t}$，其平方和一致可和，因而逐坐标微分给出 $\ell^2$ 中的导数。能量亦有限。但当 $t\downarrow0$，各能量项单调增至 $1/2$，由非负级数的单调收敛定理，$\phi(u(t))\to+\infty$。并且由习题150.5对应的非负项积分，$\int_0^T\|u'\|^2=+\infty$ 对任意 $T>0$ 成立。此例表明正时间的即时正则化与有限初始能量是不同的性质。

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
