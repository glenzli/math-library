# 第一百二十九章 球面对径距离的严格负型与四次延拓锐常数

上一章把球面四次延拓上界化成非负偶函数的距离能量。本章直接证明 Euclidean 距离对零质量实测度是严格负定的二次型，并由球面的旋转对称性确定能量的唯一极大分布。这样不用猜测极值函数，也不用求解 Euler–Lagrange 方程，即得到三维球面延拓的锐常数。

## 129.1 距离的 Fourier 表示

对 $z\in\mathbb R^3$ 定义

$$
I(z)=\int_{\mathbb R^3}\frac{1-\cos(\xi\cdot z)}{|\xi|^4}\,d\xi.
$$

当 $z$ 固定时，近原点用 $1-\cos t\le t^2/2$，被积函数至多为 $|z|^2/(2|\xi|^2)$，三维体积元 $r^2dr\,d\sigma$ 使其局部可积；远离原点用 $1-\cos t\le2$，尾积分由 $\int_1^\infty r^{-2}dr$ 控制。旋转变量给 $I(z)=I(|z|e_1)$，而当 $z\ne0$ 时以 $\eta=|z|\xi$ 换元，有 $d\xi=|z|^{-3}d\eta$，因此 $I(z)=|z|I(e_1)$。$I(e_1)$ 是严格正有限数，因为被积函数非负且在某个开集上严格正。

令 $c_0=1/I(e_1)$，取得

$$
\boxed{|z|=c_0\int_{\mathbb R^3}
\frac{1-\cos(\xi\cdot z)}{|\xi|^4}\,d\xi.}
$$

$z=0$ 时两边也都是零。这里不需计算 $c_0$ 的数值，只要其严格正即可。

## 129.2 零质量测度的严格负型

对紧支撑的有限实符号 Borel 测度 $\nu$ 定义

$$
\mathcal E(\nu)=\iint |x-y|\,d\nu(x)d\nu(y),\qquad
\widehat{\nu}(\xi)=\int e^{-i\xi\cdot x}d\nu(x).
$$

若 $\nu(\mathbb R^3)=0$，则

$$
\boxed{\mathcal E(\nu)
=-c_0\int_{\mathbb R^3}\frac{|\widehat{\nu}(\xi)|^2}{|\xi|^4}\,d\xi\le0.}
$$

证明：第1节的积分表示可以对 $x-y$ 使用。绝对 Fubini 的依据是

$$
\int_{\mathbb R^3}\iint
\frac{1-\cos(\xi\cdot(x-y))}{|\xi|^4}
\,d|\nu|(x)d|\nu|(y)d\xi
=c_0^{-1}\iint |x-y|\,d|\nu|(x)d|\nu|(y)<\infty,
$$

其中左边非负，Tonelli 合法，最后依赖紧支撑与有限质量。于是交换积分后，常数项给零质量的平方 $0$，而余弦项给

$$
\iint \cos(\xi\cdot(x-y))d\nu(x)d\nu(y)
=\operatorname{Re}(\widehat{\nu}(\xi)\overline{\widehat{\nu}(\xi)})
=|\widehat{\nu}(\xi)|^2.
$$

这证明了公式。

等号当且仅当 $\nu=0$。若等号成立，非负 Fourier 积分为零，推出 $\widehat{\nu}=0$ 几乎处处，再由有限测度 Fourier 变换连续得到处处为零。为验证其唯一性，任取 $\varphi\in C_c^\infty(\mathbb R^3)$，Fourier 反演和 $\widehat\varphi$ 的快速衰减允许交换积分，得到 $\int\varphi\,d\nu=0$。此类函数在紧支撑连续函数中可作一致逼近（允许支撑在固定紧集稍大的邻域内），因此 $\nu$ 对所有紧支撑连续测试积分为零。有限 Borel 测度的唯一性给 $\nu=0$。反向显然。

这里“严格负型”意味着对任意非零实符号零质量测度，距离二次型严格负。它与逐点距离非负并不矛盾，因为二次型的权可以带正负号。

## 129.3 球面的唯一距离能量极大分布

设 $\mu$ 为支撑在 $S^2$ 上的有限非负测度，总质量 $M$。令 $\mu_0=M\sigma/(4\pi)$。旋转不变性说明其距离势与取点无关，并可固定 $\omega=e_3$ 求值：

$$
\begin{aligned}
\int_{S^2}|\omega-\eta|\,d\sigma(\eta)
&=2\pi\int_{-1}^{1}\sqrt{2-2t}\,dt\\
&=\frac{16\pi}{3}.
\end{aligned}
$$

因此 $\mu_0$ 的势恒为 $4M/3$。设 $\nu=\mu-\mu_0$，它是零质量实测度。用双线性展开，

$$
\begin{aligned}
\mathcal E(\mu)
&=\mathcal E(\mu_0)+2\iint|\omega-\eta|\,d\nu(\omega)d\mu_0(\eta)
+\mathcal E(\nu)\\
&=\frac{4M^2}{3}+\mathcal E(\nu)
\le\frac{4M^2}{3}.
\end{aligned}
$$

交叉项为零，仅需 $\nu$ 的总质量为零和 $\mu_0$ 的常势性质。第2节的严格性还给出

$$
\frac{4M^2}{3}-\mathcal E(\mu)
=c_0\int_{\mathbb R^3}\frac{|\widehat{\mu-\mu_0}(\xi)|^2}{|\xi|^4}d\xi,
$$

故等号当且仅当 $\mu=\mu_0$。这也包括 $M=0$，此时非负测度 $\mu$ 必为零。

## 129.4 三维球面 L4 延拓的精确最优常数

继续使用第128章规范 $Ef(x)=\int_{S^2}e^{ix\cdot\omega}f(\omega)d\sigma$，$J(f)=(2\pi)^{-3}\|Ef\|_4^4$。任意复 $f\in L^2(\sigma)$，定义

$$
g(\omega)=\sqrt{\frac{|f(\omega)|^2+|f(-\omega)|^2}{2}},
\qquad M=\|f\|_2^2=\|g\|_2^2 .
$$

第128章三角不等式、反极点对称化和带权估计依次给

$$
J(f)\le J(|f|)\le J(g)
\le \frac{3\pi}{2}\mathcal E(g^2\sigma)
\le 2\pi M^2.
$$

乘上 $(2\pi)^3$ 并取四次方根，得到

$$
\boxed{\|Ef\|_{L^4(\mathbb R^3)}
\le 2\pi\|f\|_{L^2(S^2,\sigma)}.}
$$

常数确为最优：取 $f=1$，第128章卷积密度 $C(\zeta)=2\pi/|\zeta|$ 于 $0<|\zeta|<2$，给

$$
J(1)=\int C(\zeta)^2d\zeta=32\pi^3,
\quad
2\pi\|1\|_2^4=2\pi(4\pi)^2=32\pi^3 .
$$

等号实际达到，因而任何更小常数都不成立。这个数值依赖明确的面积测度和无 $(2\pi)$ 前置因子的延拓约定，换另一规范必须同时换算。

## 129.5 等号的模分类、相位例子与可测亏损

若非零复 $f$ 达到锐常数，则第4节全部非负差额都必须为零。特别 $\mathcal E(g^2\sigma)=4M^2/3$，第3节严格性推出 $g^2=M/(4\pi)$ 几乎处处。于是 $|f|$ 本身本质有界，且每个反极点的平方和恒为正。对第128章的反极点等号结论，现可直接应用其有界情形的四点碰撞证明：它推出 $|f(\omega)|=|f(-\omega)|$ 几乎处处。所以

$$
\boxed{|f(\omega)|=\sqrt{M/(4\pi)}\quad
\sigma\text{-几乎处处}.}
$$

特别非负实输入的非零极值函数恰为正的常数。对复输入，所有 $f(\omega)=c e^{ix_0\cdot\omega}$（$c$ 非零复数、$x_0\in\mathbb R^3$）达到等号，因为 $Ef(x)=cE1(x+x_0)$，平移保持 $L^4$ 范数。上述模刚性没有单独证明复相位的完整分类，不应把已构造的一族自动视为所有可能相位。

还可直接从所有上界中保存一个非负亏损项。令

$$
\Delta(f)=16\pi^4 M^2-\|Ef\|_4^4,\qquad
\nu=g^2\sigma-\frac{M}{4\pi}\sigma.
$$

则

$$
\boxed{\Delta(f)\ge (2\pi)^3\frac{3\pi c_0}{2}
\int_{\mathbb R^3}\frac{|\widehat{\nu}(\xi)|^2}{|\xi|^4}d\xi.}
$$

因为先用第128章的估计控制 $J(f)$，再将第3节精确能量差代入即可。这是对反极点平均后的平方模质量分布的一个定量限制；不是对 $f$ 原有相位的 $L^2$ 距离控制。例如所有平面波相位的平方模都相同，而相位本身可以快速振荡。

## 习题

<div data-mb-exercise="ch129-ex01">

验证距离 Fourier 表示的绝对收敛及尺度齐次性，并说明常数严格正。

</div>

<div data-mb-exercise="ch129-ex02">

完整证明紧支撑零质量实符号测度的距离能量严格负型，包括绝对 Fubini 和等号刚性。

</div>

<div data-mb-exercise="ch129-ex03">

计算球面均匀测度的距离势，证明质量固定的非负球面测度之能量唯一极大分布。

</div>

<div data-mb-exercise="ch129-ex04">

由第128章的上界求延拓锐常数，并用常数输入验证达到等号；另直接计算 $E1(x)$ 的径向表达式。

</div>

<div data-mb-exercise="ch129-ex05">

证明非负输入极值函数的分类、复输入的模刚性及给定平面波相位族达到等号，并推导平方模分布的 Fourier 亏损估计。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十九章)
