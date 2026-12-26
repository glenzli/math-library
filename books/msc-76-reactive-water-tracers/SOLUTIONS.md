# 习题解答

## 第一章

<div data-mb-solution="reactive-tracer-01-uniform-answer" data-mb-for="reactive-tracer-01-uniform">

**1.1** 总浓度为 $4$，$\lambda=4$，平衡 $a_*=1,b_*=3$，所以 $a(t)=1+3e^{-4t}$、$b(t)=3-3e^{-4t}$。在指定时刻 $e^{-4t}=1/2$，得 $a=5/2$、$b=3/2$。

</div>

<div data-mb-solution="reactive-tracer-01-transport-answer" data-mb-for="reactive-tracer-01-transport">

**1.2** $\lambda=2$，令 $s_0(y)=2+\cos y$。由于 $d_0=s_0$，定理 1.1 给出
$$
a(x,t)=\frac{1+e^{-2t}}2(2+\cos(x-t)),\qquad
b(x,t)=\frac{1-e^{-2t}}2(2+\cos(x-t)).
$$
总浓度在 $x=0,t=\pi$ 的取值为 $2+\cos(-\pi)=1$。

</div>

<div data-mb-solution="reactive-tracer-01-balance-answer" data-mb-for="reactive-tracer-01-balance">

**1.3** 记 $I=\int_0^L d_0(x)\,dx$、$S=\int_0^L s_0(x)\,dx$。由周期平移不变与定理 1.1，
$$
\int a=\frac{\beta S+e^{-\lambda t}I}{\lambda},\qquad
\int b=\frac{\alpha S-e^{-\lambda t}I}{\lambda}.
$$
因 $\lambda>0$，两个积分各自恒定当且仅当 $I=0$。此条件只要求 $\alpha\int a_0=\beta\int b_0$，并不要求局部平衡。例如 $\alpha=\beta=1$、$a_0=2+\cos(2\pi x/L)$、$b_0=2$ 满足积分条件，但初反应失衡量并非恒零。

</div>

<div data-mb-solution="reactive-tracer-01-zero-answer" data-mb-for="reactive-tracer-01-zero">

**1.4** 若 $s_0(y)=0$ 且 $a_0(y),b_0(y)\ge0$，两者只能都为零，于是 $d_0(y)=0$。沿该轨迹由定理 1.1 得 $s=d=0$，逆变换使两浓度始终为零。若允许有符号初值，取常函数 $a_0=1,b_0=-1$，则 $s_0=0$、$d_0=\lambda$，沿轨迹 $a=e^{-\lambda t},b=-e^{-\lambda t}$，在有限时刻并不全为零。正是两初浓度非负的假设排除了这种抵消。

</div>

<div data-mb-solution="reactive-tracer-01-energy-answer" data-mb-for="reactive-tracer-01-energy">

**1.5** 命题 1.2 中长期极限为 $E_\infty=\alpha\beta\int s_0^2/(2\lambda)$。因为连续 $d_0$ 不恒零，初始超出部分严格正。其比值
$$
\frac{E(t)-E_\infty}{E(0)-E_\infty}=e^{-2\lambda t}
$$
等于 $1/4$ 时得到 $t=(\log 4)/(2\lambda)=(\log 2)/\lambda$。初始失衡量的平方积分在比值中消去；平流平移不改变周期积分，$U$ 也不进入衰减因子。

</div>

## 第二章

<div data-mb-solution="reactive-tracer-02-common-answer" data-mb-for="reactive-tracer-02-common">

**2.1** 相加两个浓度方程得 $s_t+Us_x=D s_{xx}$；作加权差得到 $d_t+Ud_x=D d_{xx}-\lambda d$。给定算例 $s_0=2,\ d_0=2\cos x$。常值解 $s=2$，利用 $\partial_{xx}\cos x=-\cos x$，取 $d=2e^{-3t}\cos x$，它满足第二方程及初值。还原为 $a=1+e^{-3t}\cos x,b=1-e^{-3t}\cos x$，由光滑解唯一性这是所求解；两浓度非负。

</div>

<div data-mb-solution="reactive-tracer-02-mean-answer" data-mb-for="reactive-tracer-02-mean">

**2.2** 对两个方程积分并除以 $L$，边界全导数项皆为零，故平均值满足 $\dot a^{\rm av}=-\alpha a^{\rm av}+\beta b^{\rm av}$、$\dot b^{\rm av}=\alpha a^{\rm av}-\beta b^{\rm av}$。此系统与第一章沿单条轨迹的反应方程相同。给定参数，$a^{\rm av}=1+3e^{-4t}$、$b^{\rm av}=3-3e^{-4t}$；极限为 $(1,3)$。不同扩散率可以改变图案，但不能改变平均值方程。

</div>

<div data-mb-solution="reactive-tracer-02-mode-answer" data-mb-for="reactive-tracer-02-mode">

**2.3** $\kappa_1=1$，
$$
M_1=\begin{pmatrix}-2&1\\1&-3\end{pmatrix},\qquad
\det(\mu I_2-M_1)=\mu^2+5\mu+5.
$$
两个特征值为 $(-5+\sqrt5)/2$ 与 $(-5-\sqrt5)/2$。定理 2.3 给 $\eta=\min\{1,2\}=1$，振幅（平方能量的平方根）界以 $e^{-t}$ 衰减。较慢的真实模态振幅按 $e^{-(5-\sqrt5)t/2}$ 衰减，$(5-\sqrt5)/2>1$，故统一能量界并非这一频率的精确衰减率。

</div>

<div data-mb-solution="reactive-tracer-02-initial-energy-answer" data-mb-for="reactive-tracer-02-initial-energy">

**2.4** 总平均浓度 $3$；$\lambda=3$，故 $a_*=1,b_*=2$。初偏差为 $A=\cos x,B=0$，于是 $\mathcal E(0)=\int_0^{2\pi}\cos^2x\,dx=\pi$。命题 2.2 给出
$$
\mathcal E'(0)=-\int_0^{2\pi}(2\sin^2x+4\cos^2x)\,dx=-6\pi.
$$
这里 $q_1=1$、$D_{\min}=1$、$\lambda=3$，故 $\eta=1$。初始实际下降率的绝对值 $6\pi$ 超过估计要求的 $2\pi$。

</div>

<div data-mb-solution="reactive-tracer-02-moving-frame-answer" data-mb-for="reactive-tracer-02-moving-frame">

**2.5** 写 $y=x-Ut$；链式求导使 $a_t+Ua_x=\tilde a_t(y,t)$，$a_{xx}=\tilde a_{yy}(y,t)$，$b$ 同样。因此代入有流速的方程恰好得到无流速的两方程；初始时 $y=x$，所以初值一致。光滑解唯一性由命题 2.2 的差能量论证给出。周期积分、均值与平方积分都在此平移下保持，故常值 $U$ 不会改变耗散和能量估计。

</div>
