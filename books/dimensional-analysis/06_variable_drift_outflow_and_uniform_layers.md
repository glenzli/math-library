# 第六章　流速不均匀时，哪个速度决定出口层

上一章的管内流速处处相同，因此量纲分析给出的出口尺度是扩散系数除以流速。如果流速途中有快有慢，拿入口、出口还是沿程平均值来除，单位都没有问题，得到的厚度却并不相同。要分清它们，不能再靠量纲，只能看承接右端边界值的那部分解，究竟在多窄的一段里积累起来。本章先写一个适合局部放大的积分式，再证明：流速只要在出口仍严格为正，首先决定厚度的就是出口处的局部值，而不是一整段的平均值。

## 6.1 不靠常系数也能写出层函数

在无量纲区间 $0\le x\le1$ 考虑
$$
\mathcal L_\varepsilon u=-\varepsilon u''+\alpha(x)u'=g(x),\qquad
u(0)=u_L,\quad u(1)=u_R,\qquad \varepsilon>0.
\tag{6.1}
$$
这里研究上式这种输运项为 $\alpha u'$ 的模型，不把它与 $(\alpha u)'$ 的守恒模型混同；后者还有额外的 $\alpha' u$。在本章假设 $\alpha\in C^1[0,1]$ 且 $a_*=\min_{[0,1]}\alpha>0$。记
$$
\Phi(t)=\int_t^1\alpha(r)\,dr,\qquad
H_\varepsilon(x)=
\frac{\int_0^x e^{-\Phi(t)/\varepsilon}\,dt}{\int_0^1 e^{-\Phi(t)/\varepsilon}\,dt}.
\tag{6.2}
$$

**命题 6.1（层函数与有源近似）。** 对连续 $g$，式 (6.1) 有唯一经典解。无源时解为 $u_L+(u_R-u_L)H_\varepsilon$。若 $g\in C^1$，令
$$
v(x)=u_L+\int_0^x g(t)/\alpha(t)\,dt,\quad
d=u_R-v(1),\quad u_{\mathrm{app}}=v+dH_\varepsilon .
$$
则
$$
|u-u_{\mathrm{app}}|
\le \frac{\varepsilon\|v''\|_\infty}{a_*}(x-H_\varepsilon(x))
\le \frac{\varepsilon\|v''\|_\infty}{a_*}.
\tag{6.3}
$$

**证明。** 对齐次方程，将 $u'$ 看作未知量，则 $(u')'=\alpha u'/\varepsilon$，故 $u'$ 是 $e^{-\Phi/\varepsilon}$ 的常数倍。用两个端点积分定出该常数，得到齐次层函数。对有源问题，同样对 $u'$ 用积分因子解一阶线性方程；初斜率的改动使右端函数值改变一个严格正的倍数，故恰有一个初斜率满足两个端点值。

为控制误差，先看 $\mathcal L_\varepsilon w\ge0$ 且两端点非负。令 $w_\eta=w+\eta x$，$\eta>0$，则 $\mathcal L_\varepsilon w_\eta>0$。若有内部负最小值，那里 $w_\eta'=0$、$w_\eta''\ge0$，矛盾；令 $\eta\downarrow0$ 即有 $w\ge0$。由式 (6.2)，$H_\varepsilon'>0$ 且 $H_\varepsilon''=\alpha H_\varepsilon'/\varepsilon>0$；凸性给 $0\le x-H_\varepsilon(x)\le1$。再注意
$$
\mathcal L_\varepsilon(x-H_\varepsilon)=\alpha(x),\qquad
\mathcal L_\varepsilon(u-u_{\mathrm{app}})=\varepsilon v''.
$$
误差两端为零，给误差的正负两侧套上式 (6.3) 的候选上界，分别用比较原理，结果随之得到。

## 6.2 出口取值控制放大的轮廓

设 $\beta=\alpha(1)$、$\ell=\varepsilon/\beta$、$K=\|\alpha'\|_\infty$、$\eta=a_*/\beta$。写 $x=1-\ell s$，$0\le s\le1/\ell$。式 (6.2) 变成一个尾积分：
$$
H_\varepsilon(1-\ell s)=\frac{\int_s^\infty F_\varepsilon(z)\,dz}{Z_\varepsilon},
\quad Z_\varepsilon=\int_0^\infty F_\varepsilon(z)\,dz,\quad
F_\varepsilon(z)=
\begin{cases}
e^{-\Phi(1-\ell z)/\varepsilon},&0\le z\le1/\ell,\\
0,&z>1/\ell .
\end{cases}
\tag{6.4}
$$
上端在原来变量的出口，换元后成了 $s=0$。把尾积分除以总积分，确保右端值仍是 $1$。

**定理 6.2（全出口变量中的统一近似）。** 对整个 $0\le s\le1/\ell$，
$$
\bigl|H_\varepsilon(1-\ell s)-e^{-s}\bigr|
\le 2\left(\frac{K\varepsilon}{\beta^2\eta^3}+e^{-\beta/\varepsilon}\right).
\tag{6.5}
$$
并且 $\ell H_\varepsilon'(1)\to1$。若物理扩散系数为 $D$、基准速度为 $U_0$、管长为 $L$，那么 $\varepsilon=D/(U_0L)$，$\beta$ 为出口速度相对于 $U_0$ 的比值，物理层厚 $L\ell$ 恰由 $D/(U_0\beta)$ 给出。

**证明。** 对 $z\le1/\ell$，$\Phi(1-\ell z)/\varepsilon\ge\eta z$；并由 $\alpha$ 的 Lipschitz 界，
$$
\left|\Phi(1-\ell z)/\varepsilon-z\right|\le K\ell^2 z^2/(2\varepsilon).
$$
由于 $\eta\le1$，指数函数在两个非负指数之间的导数绝对值不超过 $e^{-\eta z}$。故
$$
\|F_\varepsilon-e^{-z}\|_{L^1(0,\infty)}
\le \frac{K\varepsilon}{2\beta^2}\int_0^\infty z^2 e^{-\eta z}\,dz+e^{-\beta/\varepsilon}
=\frac{K\varepsilon}{\beta^2\eta^3}+e^{-\beta/\varepsilon}.
$$
归一化有 $\|F_\varepsilon/Z_\varepsilon-F_\varepsilon\|_1=|1-Z_\varepsilon|\le\|F_\varepsilon-e^{-z}\|_1$，因此尾积分差至多上述误差的两倍，给出式 (6.5)。分母 $Z_\varepsilon\to1$，且在原坐标下 $H_\varepsilon'(1)=1/(\ell Z_\varepsilon)$，得到斜率结论。单位的恢复只需把无量纲长度乘 $L$。

特别地，对任意固定 $0<\theta<1$，设 $x_\theta$ 由 $H_\varepsilon(x_\theta)=\theta$ 唯一定义，则
$$
\frac{1-x_\theta}{\ell}\longrightarrow \log(1/\theta).
\tag{6.6}
$$
确实，极限曲线在该值的左右严格分别大于、小于 $\theta$；统一近似和 $H_\varepsilon$ 随原坐标严格递增，给出对应出口变量的夹逼。若右端速度消失，则 $\beta=0$，这一步的刻度无从定义；下一章将改用速度消失的阶数。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 取无源问题，$\alpha(x)=1+x$、$u_L=0,u_R=1$。写出式 (6.4) 中放大后的精确 $F_\varepsilon$。沿用定理 6.2 的误差证明，说明它和 $e^{-z}$ 的差除以 $\varepsilon$ 后在 $L^1$ 中有什么极限，并求归一化尾积分作为 $s$ 的函数的统一一阶修正。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 对 $u_L=u_R=0$，取 $g(x)=\alpha(x)(1+2x)$，求外解、组合近似及全区间误差界。若 $\alpha=2$ 为常数，求精确误差函数。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 取无源问题，$u_L\ne u_R$。证明在 $0<\theta_1<\theta_2<1$ 两个相对层高之间的距离除以 $\ell$，极限是 $\log(\theta_2/\theta_1)$。求实际解在出口的 $\varepsilon u_\varepsilon'(1)$ 的极限。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 若 $\alpha(x)<0$ 在全区间成立，令 $\widetilde u(z)=u(1-z)$，推导变换后的方程和边值。在无源问题中给出内区极限、层的位置与长度尺度，并说明应取哪一端的速度大小。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 取定理 6.2 的一般 $\alpha$，并设 $\alpha'(1)$ 为左导数。证明
$$
Z_\varepsilon=1+\frac{\alpha'(1)}{\beta^2}\varepsilon+o(\varepsilon).
$$
为什么当 $\alpha'(1)<0$ 时，同样的放大尺度下出口梯度的第一修正为正？

</div>
