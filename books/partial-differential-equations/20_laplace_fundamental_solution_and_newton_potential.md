# 第二十章　一个点源的总量，怎样由小球上的外流决定

把同样多的热量均匀放在一个越来越小的球里，球外的稳态场不会随球缩小而消失。离开源点，方程的右端明明为零；点源的信息在哪里？围住它的小球给出了可检验的答案：场可以在每个非零点都调和，但跨球面的总外流可以始终等于一。这决定了基本解的系数，也防止把「原点外的计算」误当成全空间的方程。

## 20.1　先让单点放出单位通量

以下用方程 $-\Delta u=f$；记 $\omega_{n-1}=|\mathbb S^{n-1}|$，即单位球面的面积（不是单位球的体积）。对 $n\ge2$，定义
$$
\Phi(x)=
\begin{cases}
\dfrac{|x|^{2-n}}{(n-2)\omega_{n-1}},&n\ge3,\\[4pt]
-\dfrac{\log|x|}{2\pi},&n=2.
\end{cases}
\tag{20.1}
$$
若 $v(x)=V(r)$、$r=|x|>0$，则 $\Delta v=V''(r)+(n-1)V'(r)/r=r^{1-n}(r^{n-1}V'(r))'$。因此原点外调和径向函数满足 $r^{n-1}V'(r)$ 恒定。选 $\Phi'(r)=-1/(\omega_{n-1}r^{n-1})$，球面上的 $-\partial_r\Phi$ 积分就等于一；在二维须积分出对数，在高维则是幂函数。加常数不改变源，(20.1) 固定了所用的归一化。

**定理 20.1（基本解的分布等式）。** $\Phi$ 局部可积，且 $-\Delta\Phi=\delta_0$；也就是对每个 $\psi\in C_c^\infty(\mathbb R^n)$，
$$
\int_{\mathbb R^n}\Phi(x)(-\Delta\psi(x))\,dx=\psi(0).
\tag{20.2}
$$

**证明。** 在原点附近，极坐标下 $\int_0^\rho r^{2-n}r^{n-1}\,dr$ 可积，二维则是 $\int_0^\rho r|\log r|\,dr$ 可积。取一个大球装下 $\psi$ 的支撑，在扣去半径 $\rho$ 小球的区域内用 Green 公式；大球边界项为零，内部 $-\Delta\Phi=0$。小球边界的区域外法向指向球心，故 $\partial_\nu\Phi=1/(\omega_{n-1}\rho^{n-1})$，得到
$$
\int_{|x|>\rho}\Phi(-\Delta\psi)
=\frac{1}{\omega_{n-1}\rho^{n-1}}\int_{|x|=\rho}\psi\,dS
-\int_{|x|=\rho}\Phi\,\partial_\nu\psi\,dS .
$$
第一项是球平均，趋于 $\psi(0)$。末项的绝对值不超过常数乘 $\rho^{n-1}|\Phi(\rho)|$，在高维是 $O(\rho)$，在二维是 $O(\rho|\log\rho|)$。左端由局部可积性趋于全空间积分，故 (20.2) 成立。小球内没有留下普通函数，却留下了 Dirac 质量。

## 20.2　把许多点源叠加为一个势

**定理 20.2（全空间 Newton 势）。** 对 $f\in C_c^\infty(\mathbb R^n)$，定义
$$
u(x)=(\Phi*f)(x)=\int_{\mathbb R^n}\Phi(x-y)f(y)\,dy.
\tag{20.3}
$$
则 $u$ 光滑且 $-\Delta u=f$。令 $M=\int f$，当 $|x|\to\infty$ 时，
$$
u(x)=M\Phi(x)+
\begin{cases}
O(|x|^{1-n}),&n\ge3,\\
O(|x|^{-1}),&n=2.
\end{cases}
\tag{20.4}
$$

**证明。** 在 (20.3) 中置 $z=x-y$，得到 $\int\Phi(z)f(x-z)\,dz$。限制 $x$ 到任一紧集后，所有出现的 $z$ 都在一个较大的固定紧集内；微分落到 $f$ 上，所得各积分由该紧集内局部可积的 $|\Phi(z)|$ 乘有界导数控制。于是逐次微分合法。对固定 $x$ 将 $\psi(z)=f(x-z)$ 代入 (20.2)，直接得到 $-\Delta u(x)=f(x)$。这避开了在奇点上直接对核微分两次：那样会遗漏 Dirac 质量。若 $\operatorname{supp}f\subset B_R$ 且 $|x|>2R$，则连接 $x,x-y$ 的线段距原点至少 $|x|/2$，而 $|\nabla\Phi(z)|=1/(\omega_{n-1}|z|^{n-1})$。因此
$$
|u(x)-M\Phi(x)|\le C_n |x|^{1-n}\int |y|\,|f(y)|\,dy.
$$
$n=2$ 时指数 $1-n=-1$，分别写出即得 (20.4)。

## 20.3　无穷远的条件会受维数限制

**命题 20.3（衰减解与二维总质量障碍）。** 若 $n\ge3$，(20.3) 是唯一趋于零的全空间经典解。在 $n=2$，若 $M=0$，它仍是唯一趋于零的解；若 $M\ne0$，不存在全空间有界的经典解。

**证明。** 可衰减情形的存在性由 (20.4) 给出。两个趋于零的解之差 $w$ 整体调和；对固定点，取越来越大的球，用球内最大值原理分别控制 $w$ 与 $-w$，球边界上的绝对值趋零。这里的最大值原理可直接由 $w+\eta |x|^2$ 的 Laplace 算子严格为正、因而无内点最大值推出，令 $\eta\downarrow0$ 即可。故差为零。对于二维的任一经典解 $v$，取 $r$ 超过源项的支撑半径，令圆平均为 $m(r)=\frac1{2\pi}\int_0^{2\pi}v(r\cos t,r\sin t)\,dt$。由散度定理，
$$
-2\pi r\,m'(r)=-\int_{\partial B_r}\partial_\nu v\,dS=\int_{B_r}f=M .
$$
积分得 $m(r)=m(r_0)-(M/(2\pi))\log(r/r_0)$。$M\ne0$ 时它无界，故 $v$ 不可能有界。这是方程强制的现象，不是 (20.3) 选错了常数。下一章要解的有界球问题则由边界指定归一化，使用不同的 Green 核。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 在 $\mathbb R^3$，不用现成公式，仅用球面通量计算 $-\Delta(c/|x|)$ 的分布，并说明何值 $c$ 给单位点源。

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 令 $n=3$、$f=\mathbf1_{\{|x|<1\}}$。求在无穷远趋零的径向解，要求在球心有界、界面处 $u$ 与径向导数连续。解释为什么分布方程没有额外的球面源。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 在 $\mathbb R^2$，设 $\operatorname{supp}f\subset B_2$、$\int f=6\pi$。若一个经典解在半径 $3$ 的圆上平均为 $5$，求半径 $3e^2$ 的圆平均。解上改加任意全空间调和函数能改变对数项吗？

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 固定 $p\ne0$，令 $u(x)=\Phi(x-p)-\Phi(x+p)$。给出其分布源，并将远场展开到第一个非零方向项，估计余项，说明消去总质量并不意味着每个方向的场都消失。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 令 $\rho\in C_c^\infty(B_1)$ 非负、积分为一，$\rho_\epsilon(x)=\epsilon^{-n}\rho(x/\epsilon)$。证明 $\Phi*\rho_\epsilon$ 在远离原点的紧集上一致趋于 $\Phi$，并证明源 $-\Delta(\Phi*\rho_\epsilon)$ 在分布意义趋于 $\delta_0$。

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
