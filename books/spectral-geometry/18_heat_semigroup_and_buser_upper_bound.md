# 第十八章　一段热扩散怎样把切口变成谱上界

先让切口的一边温度为一，另一边温度为零。过了一小段时间，初温与新温的差可以由穿过边界的热量度量。另一方面，若低频谱隙很大，任何偏离平均值的温度都应该很快消失。这两种对同一变化的估计方向相反：一个由切口面积给上界，一个由谱隙给下界。本章从 Bochner 公式得到热流的梯度平滑量，把它们拼起来，并指出曲率下界只进入了哪一步。

## 18.1 热流的方差控制平滑后的梯度

仍取闭连通 $M$ 和 $\Delta=\operatorname{div}\nabla$，写 $H_t=e^{t\Delta}$。用第十三章的保常数、保积分、自伴正热半群，及第十四章的 Bochner 公式。现假设 $\operatorname{Ric}\ge-Kg$，$K\ge0$。设
$$
A_K(t)=2\int_0^t e^{-2Ks}ds
=\begin{cases}
  2t,&K=0,\\
  (1-e^{-2Kt})/K,&K>0 .
\end{cases}
$$

**命题 18.1（点态反向 Poincaré 估计）。** 对实光滑 $f$ 和 $t>0$，
$$
A_K(t)|\nabla H_t f|^2
    \le H_t(f^2)-(H_t f)^2,\qquad
\|\nabla H_t f\|_\infty\le\|f\|_\infty/\sqrt{A_K(t)} .
\tag{18.1}
$$

**证明。** 写 $u(t)=H_tf$。Bochner 公式给
$(\partial_t-\Delta)|\nabla u|^2=-2|\nabla^2 u|^2-2\operatorname{Ric}(\nabla u,\nabla u)\le2K|\nabla u|^2$。
所以 $e^{-2Kt}|\nabla u|^2$ 是热方程的次解。与初值为 $|\nabla f|^2$ 的热解比较，由最大值原理得
$$
|\nabla H_s f|^2\le e^{2Ks}H_s|\nabla f|^2.
$$
另一方面，对 $0\le s\le t$ 求导 $H_s[(H_{t-s}f)^2]$，得到 $2H_s|\nabla H_{t-s}f|^2$。在两端代入并积分，得到
$$
H_t(f^2)-(H_t f)^2=2\int_0^t H_s|\nabla H_{t-s} f|^2ds.
$$
上述梯度比较用在初值 $H_{t-s}f$ 上，给被积项至少 $e^{-2Ks}|\nabla H_t f|^2$；积分得第一式。又由保正性与保常数，$H_t(f^2)\le\|f\|_\infty^2$，于是有第二式。

## 18.2 从梯度界读一段面积代价

记 $B_K(t)=\int_0^t A_K(s)^{-1/2}ds$。它在 $s=0$ 附近的被积函数与 $s^{-1/2}$ 同阶，故有限。

**命题 18.2（热流的 $L^1$ 变化）。** 对光滑 $u$，
$$
\|u-H_t u\|_1\le B_K(t)\int_M|\nabla u|\,dV_g.
\tag{18.2}
$$
对光滑边界的区域 $\Omega$，亦有
$\|\mathbf1_\Omega-H_t\mathbf1_\Omega\|_1\le B_K(t) A(\partial\Omega)$。

**证明。** 取光滑 $w$，$\|w\|_\infty\le1$。借自伴性将 $H_t$ 移到 $w$，在时间上积分并分部，得到
$$
\int_M w(u-H_t u)\,dV_g
 =-\int_0^t\int_M u\,\Delta H_s w\,dV_g\,ds
 =\int_0^t\int_M \langle\nabla u,\nabla H_s w\rangle\,dV_g\,ds .
$$
由（18.1），右侧绝对值最多为 $B_K(t)\int|\nabla u|$。令 $w=(u-H_tu)/\sqrt{(u-H_tu)^2+\epsilon^2}$，再令 $\epsilon\downarrow0$，得所需的 $L^1$ 范数。对区域指标函数，使用第十七章管领内的光滑逼近。热半群保正且保积分，所以 $\|H_t v\|_1\le\|v\|_1$（由 $|H_t v|\le H_t|v|$ 后积分），能在（18.2）左侧取 $L^1$ 极限；右侧的梯度积分趋于面积。

## 18.3 用同一份温差约束谱隙

定义 $V=\operatorname{vol}(M)$、$\lambda_1>0$ 为第一正特征值，$h=h(M)$ 为第十七章的 Cheeger 常数。

**定理 18.3（Buser 型上界）。** 设 $a_0=1-e^{-1}$。在 $\operatorname{Ric}\ge-Kg$ 条件下，
$$
\lambda_1\le \frac{2}{a_0^2}h^2+\frac{2}{a_0}\sqrt K\,h .
\tag{18.3}
$$
这里给出一个明确而非最优的常数。它与第十七章的 Cheeger 下界合起来，从两端控制 $\lambda_1$。

**证明。** 令 $f=\mathbf1_\Omega$，$v=\operatorname{vol}(\Omega)\le V/2$。正性、保常数给 $0\le H_t f\le1$，保积分给 $\int H_t f=\int f$。因此 $|f-H_t f|$ 在切口的两侧积分相等，而且
$$
\|f-H_t f\|_1=2\langle f,(I-H_t)f\rangle
            =2\langle f-v/V,(I-H_t)(f-v/V)\rangle .
$$
展开在 Laplace 特征函数系中，平均为零的部分只含 $\lambda\ge\lambda_1$，从而
$$
\|f-H_t f\|_1\ge 2(1-e^{-\lambda_1 t})v(1-v/V)
                 \ge (1-e^{-\lambda_1 t})v .
$$
与（18.2）相比较，除以 $v>0$ 并对允许的区域取下确界，得到
$1-e^{-\lambda_1 t}\le h B_K(t)$。

若 $K>0$，由 $e^x\ge1+x$ 有 $1-e^{-x}\ge x/(1+x)$，因而 $A_K(s)\ge 2s/(1+2Ks)$。$K=0$ 时同一式是等号。故
$$
 B_K(t)\le\int_0^t\big((2s)^{-1/2}+\sqrt K\big)\,ds
         =\sqrt{2t}+\sqrt K\,t .
$$
取 $t=\lambda_1^{-1}$，移项得 $a_0\lambda_1\le\sqrt2 h\sqrt{\lambda_1}+h\sqrt K$。用 $\sqrt2 h\sqrt{\lambda_1}\le(a_0/2)\lambda_1+h^2/a_0$，得到（18.3）。在 $K=0$ 时，也可直接用 $a_0\le h\sqrt{2/\lambda_1}$ 取平方。

整条论证只从一次给定区域的冷暖变化出发，不要求 Cheeger 下确界由某个光滑区域取到。曲率下界出现在热梯度比较而非把指标函数分解成特征函数的步骤。关于几何上界及半群方法，可对照 [Buser 的原始论文](https://doi.org/10.24033/asens.1426) 与 [Ledoux 的分析证明](https://doi.org/10.1090/S0002-9939-1994-1186991-X)。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**18.1** 直接从 $A_K(t)$ 求 $t\downarrow0$ 时 $B_K(t)/\sqrt t$ 的极限。若 $K>0$，再求 $t\to\infty$ 时 $B_K(t)/t$ 的极限。说明哪一段反映了短时的平方根扩散尺度。

</div>

<div data-mb-exercise="ch18-ex02">

**18.2** 对任意非平凡区域，在证明中的谱下界 $2(1-e^{-\lambda_1 t})v(1-v/V)$ 何时取等？对闭连通流形的非平凡光滑区域说明为何不可能取等（$t>0$）。

</div>

<div data-mb-exercise="ch18-ex03">

**18.3** 在长度 $L$ 的圆周上，同时写出 Cheeger 下界、（18.3）的上界和真实的 $\lambda_1$。计算上下界各为真实值多少倍。

</div>

<div data-mb-exercise="ch18-ex04">

**18.4** 假设 $K=0$，取一个正特征值 $\lambda$ 的实本征函数 $f$。对（18.1）第一式作空间积分，证明所得标量不等式正是 $2\lambda t\le e^{2\lambda t}-1$。

</div>

<div data-mb-exercise="ch18-ex05">

**18.5** 对圆周半弧的指标函数 $f=\mathbf1_{[0,L/2]}$，令
$\Xi(t)=\|f-H_t f\|_1/[2v(1-v/V)]$。
求它的 Fourier 级数表达，并证明 $-t^{-1}\log(1-\Xi(t))$ 随 $t\to\infty$ 趋向真实的第一正特征值。

</div>
