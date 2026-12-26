# 习题解答

## 第一章　弱奇异核怎样累积 Picard 迭代

<div data-mb-solution="weakly-singular-01-01-answer" data-mb-for="weakly-singular-01-01">

**1.1** 由 $\Gamma(1/2)=\sqrt\pi$，直接积分得 $I^{1/2}1=2\sqrt t/\sqrt\pi$。阶数相加给 $I^{1/2}I^{1/2}1=I^1 1=t$。也可直接将第一个结果代入第二次积分：

$$
\frac2\pi\int_0^t(t-s)^{-1/2}s^{1/2}\,ds
=\frac{2t}{\pi}\mathrm B(3/2,1/2)=t,
$$

因为 $\Gamma(3/2)=\sqrt\pi/2$、$\Gamma(2)=1$。

</div>

<div data-mb-solution="weakly-singular-01-02-answer" data-mb-for="weakly-singular-01-02">

**1.2** 每次代入添加下一项 $\lambda^j I^{j/2}1$，因此

$$
u_3(t)=1+\frac{2\lambda}{\sqrt\pi}\sqrt t+\lambda^2t
+\frac{4\lambda^3}{3\sqrt\pi}t^{3/2}.
$$

唯一解由这些项的整个级数给出。记 $x=|\lambda|^2T$ 与 $c=2|\lambda|\sqrt T/\sqrt\pi$。偶数指标 $j=2k$ 的项范数为 $x^k/k!$。奇数指标 $j=2k+1$ 的分母满足

$$
\Gamma(k+3/2)=\Gamma(3/2)\prod_{i=1}^k(i+1/2)\ge\Gamma(3/2)k!,
$$

故奇数项范数至多为 $c x^k/k!$。从 $j=4$ 起，两类都对应 $k\ge2$，得 $\|u-u_3\|_\infty\le(1+c)\sum_{k\ge2}x^k/k!$。以 $k!\ge 2(k-2)!$ 控制此尾和，得到 $(1+c)x^2 e^x/2$。

</div>

<div data-mb-solution="weakly-singular-01-03-answer" data-mb-for="weakly-singular-01-03">

**1.3** 把 $I^\alpha h$ 并进有效右端 $g=f+I^\alpha h$，非线性只剩 $\sin u$，其 Lipschitz 常数为一。有效右端的变化满足

$$
\|g-\widetilde g\|_\infty\le
\|f-\widetilde f\|_\infty+\frac{T^\alpha}{\Gamma(\alpha+1)}\|h-\widetilde h\|_\infty .
$$

定理 1.2 将这个上界乘以 $A(T)=\sum_{n\ge0}T^{n\alpha}/\Gamma(1+n\alpha)$，即得两解的距离界。

</div>

<div data-mb-solution="weakly-singular-01-04-answer" data-mb-for="weakly-singular-01-04">

**1.4** 由 $f\ge0$ 及 $F(t,\cdot)$ 非降，有 $F(t,u_0(t))\ge F(t,0)\ge0$。积分核非负，所以 $u_1=f+I^\alpha F(\cdot,u_0)\ge f=u_0$。若 $u_n\ge u_{n-1}$，则 $F(t,u_n(t))\ge F(t,u_{n-1}(t))$，施加正核后给 $u_{n+1}\ge u_n$。归纳说明全列逐点非降且都非负。定理 1.2 的极限保留这一界，所以 $u\ge0$。

</div>

<div data-mb-solution="weakly-singular-01-05-answer" data-mb-for="weakly-singular-01-05">

**1.5** 残差定义等价于 $v=(f+r)+I^\alpha F(\cdot,v)$，其中 $r$ 连续。故候选正好是右端 $f+r$ 的方程的唯一解。定理 1.2 的右端扰动估计给出 $\|u-v\|_\infty\le A(T)\|r\|_\infty$。应用时只需代入一个可计算的候选，验证右端误差即可。

</div>

## 第二章　局部轨道何时延续，何时会分叉

<div data-mb-solution="weakly-singular-02-01-answer" data-mb-for="weakly-singular-02-01">

**2.1** 对截断输入，$\sin t$ 在差值中消去，且

$$
|c_R(x)^2-c_R(y)^2|
=|c_R(x)+c_R(y)|\,|c_R(x)-c_R(y)|\le 2R|x-y|.
$$

这给全局 Lipschitz 常数 $2R$。截断解连续，且其零时刻取值为 $1<R$，故在足够短的初始区间内模长严格小于 $R$，所以首次碰到盒边的 $\tau_R$ 严格正，或始终未碰到而取无穷。

</div>

<div data-mb-solution="weakly-singular-02-02-answer" data-mb-for="weakly-singular-02-02">

**2.2** 关于 $x$ 的导数为 $\sin(x^2)+2x^2\cos(x^2)$，在有界区间内有界，故局部 Lipschitz 假设成立。又 $|x\sin(x^2)|\le |x|$，可在推论 2.2 中取 $A_T=0$、$B_T=1$，所以唯一最大解为整体解。该证明还给出

$$
\|u\|_{C[0,T]}\le\|f\|_{C[0,T]}
\sum_{n\ge0}\frac{T^{n\alpha}}{\Gamma(1+n\alpha)}.
$$

</div>

<div data-mb-solution="weakly-singular-02-03-answer" data-mb-for="weakly-singular-02-03">

**2.3** 因 $\beta=(1/2)/(1-1/2)=1$，有 $C=(\Gamma(3/2)/\Gamma(2))^2=\pi/4$。若 $t>a$，

$$
\frac{1}{\sqrt\pi}\int_a^t (t-s)^{-1/2}\sqrt{\frac\pi4(s-a)}\,ds
=\frac{t-a}{2}\mathrm B(3/2,1/2)
=\frac\pi4(t-a).
$$

当 $t\le a$ 时积分为零。故 $u_a(t)=(\pi/4)(t-a)_+$ 在任意给定的等待时刻后启动，并满足原方程。

</div>

<div data-mb-solution="weakly-singular-02-04-answer" data-mb-for="weakly-singular-02-04">

**2.4** 将 $C t^\beta$ 代入，右侧是一个正的常数乘 $t^{p\beta+\alpha}$。要在一个正长度区间上的所有正时刻相等，必须 $\beta=p\beta+\alpha$，即 $(1-p)\beta=\alpha>0$。因 $\beta>0$，推出 $p<1$。当 $p\ge1$ 时，$x\mapsto(x_+)^p$ 在每个有界区间 Lipschitz，对 $p=1$ 直接用正部函数的 Lipschitz 性，对 $p>1$ 则可用有界的导数。定理 2.1 的局部唯一性因此适用，而零函数是整体解，所以任意连续解都在其定义区间等于零。

</div>

<div data-mb-solution="weakly-singular-02-05-answer" data-mb-for="weakly-singular-02-05">

**2.5** 此时 $2\Gamma(\alpha+1)=2\Gamma(3/2)=\sqrt\pi$，并且 $(p-1)/\alpha=2$。正文的传播估计给出，从达到 $2^k$ 起，最多再经过

$$
\bigl(\sqrt\pi\bigr)^2 2^{-2k}=\pi 4^{-k}
$$

便达到 $2^{k+1}$，只要解存在到这一时刻。如果更早到达最大时间，有限时间上界已经成立。从 $u(0)=1$ 开始相加，得到 $T_*\le\sum_{k\ge0}\pi4^{-k}=4\pi/3$。

</div>
