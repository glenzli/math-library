# 第三十八章　Riesz 位势与 Lorentz 空间端点估计

上一章证明了卷积最大平均值的重排不等式，它把前段平均和尾段积分分离开来。若卷积核的重排具有精确的幂律，就可以将这两项化为沿尺度变量移动的积分，并在 Lorentz 范数中分别估计。典型例子是 Riesz 位势，它用具有可积奇性但缓慢远场衰减的径向函数进行卷积。本章不调用分数积分定理作为黑箱，而是从重排公式直接证明内部指数估计，随后确定低端弱型估计和高端有界性，构造具体反例说明这些端点为什么不能任意加强。

## 38.1 从弱幂律卷积核得到 Lorentz 估计

沿用第三十一章约定，对 $1\le p<\infty$、$1\le q\le\infty$，设
$$
 \|f\|_{p,q}=
 \left(\int_0^\infty(t^{1/p}f^*(t))^q\frac{dt}{t}\right)^{1/q}
$$
其中 $q=\infty$ 时用本质上确界代替积分幂。此处使用由 $f^*$ 定义的 Lorentz 准范数，不把它假定为严格的三角范数。记 $p'=p/(p-1)$ 对 $p>1$。

**定理 38.1（弱幂律核的卷积改善）。** 设 $g^*(t)\le M t^{-1/r}$，其中 $1<r<\infty$。若 $1<p<r'=r/(r-1)$，且 $s$ 由
$$
 \frac1s=\frac1p+\frac1r-1>0
$$
确定，则对任意 $1\le q\le\infty$，
$$
 \||f|*|g|\|_{s,q}\le M(r'p'+s)\,\|f\|_{p,q}. \tag{38.1}
$$

**证明。** 由 $g^{**}(t)\le Mr't^{-1/r}$，O'Neil 公式给
$$
 t^{1/s}(|f|*|g|)^*(t)
 \le M r't^{1/p} f^{**}(t)
 +M t^{1/s}\int_t^\infty f^*(v)v^{-1/r}\,dv.
$$
令 $F(t)=t^{1/p}f^*(t)$。由于 $1/s+1-1/r=1/p$，第一项中的尺度函数可写成
$$
 t^{1/p}f^{**}(t)=\int_0^1 u^{-1/p}F(tu)\,du.
$$
第二项使用 $v=tu$ 得
$$
 t^{1/s}\int_t^\infty f^*(v)v^{-1/r}\,dv
 =\int_1^\infty u^{-1-1/s}F(tu)\,du.
$$
对每个 $u>0$，$t\mapsto tu$ 保持测度 $dt/t$，所以 $\|F(tu)\|_{L^q(dt/t)}=\|F\|_{L^q(dt/t)}$。用 Minkowski 积分不等式（$q=\infty$ 时用本质上确界三角界），两项分别至多为
$$
 \|F\|_{L^q(dt/t)}\int_0^1 u^{-1/p}\,du=p'\|F\|_{L^q(dt/t)}
$$
与
$$
 \|F\|_{L^q(dt/t)}\int_1^\infty u^{-1-1/s}\,du=s\|F\|_{L^q(dt/t)}.
$$
由此得 (38.1)。若 $\|f\|_{p,q}<\infty$，右侧有限，非负卷积几乎处处有限；对于复值函数原卷积因而绝对收敛。证毕。

两个尺度积分解释了指数限制：$p\downarrow1$ 时前段核不再可积，$p\uparrow r'$ 时后段核不再可积。端点不是只需把公式中的参数直接代入即可。

## 38.2 Riesz 位势与普通强型估计

令 $0<\alpha<d$，定义不含额外归一化常数的 Riesz 位势
$$
 I_\alpha f(x)=\int_{\mathbb R^d}|x-y|^{\alpha-d}f(y)\,dy.
$$
其核为 $k_\alpha(x)=|x|^{\alpha-d}$，记 $\omega_d$ 为单位球体积。由于
$$
 |\{k_\alpha>u\}|=\omega_d u^{-d/(d-\alpha)},
$$
非增重排为
$$
 k_\alpha^*(t)=\left(\frac{\omega_d}{t}\right)^{(d-\alpha)/d}.
$$
因此定理 38.1 应用于 $r=d/(d-\alpha)$，有 $r'=d/\alpha$。得到：

**推论 38.2（分数积分的 Lorentz 改善）。** 若 $1<p<d/\alpha$ 且 $1/s=1/p-\alpha/d$，则
$$
 \|I_\alpha f\|_{s,q}\le C_{d,\alpha,p}\|f\|_{p,q},
 \qquad 1\le q\le\infty,
$$
其中可取 $C_{d,\alpha,p}=\omega_d^{(d-\alpha)/d}(r'p'+s)$。

**证明。** 直接代入核的精确重排式，复值情形由 $|I_\alpha f|\le I_\alpha|f|$ 得到。证毕。

特别地取 $q=p$，输入 Lorentz 范数等于 $L^p$ 范数；由于 $s>p$，固定第一指数的嵌入 $L^{s,p}\subset L^{s,s}=L^s$（第三十二章）给出通常的 Hardy–Littlewood–Sobolev 强型估计。这还保留了较精细的输出尺度累加指数，并不只是输出一个普通的 $L^s$ 范数。

## 38.3 低端 $p=1$ 的弱型界是锐的

**命题 38.3（低端估计及其限制）。** 设 $r=d/(d-\alpha)$。对 $f\in L^1$，
$$
 \|I_\alpha f\|_{r,\infty}
 \le r'\omega_d^{1/r}\|f\|_1.
$$
但不能把目标统一替换为任意有限 $q$ 的 $L^{r,q}$。

**证明。** 使用推论 37.3，
$$
 (I_\alpha|f|)^{**}(t)\le\|f\|_1 k_\alpha^{**}(t)
 =r'\omega_d^{1/r}\|f\|_1 t^{-1/r}.
$$
第一条结论成立。反向取 $f=1_{B(0,1)}$。当 $|x|\ge2$ 且 $|y|\le1$ 时有 $|x-y|\le(3/2)|x|$，而指数 $\alpha-d<0$，故
$$
 I_\alpha f(x)\ge \omega_d(3/2)^{\alpha-d}|x|^{\alpha-d}.
$$
取充分大的 $L$，整个环域 $2\le|x|\le L$ 上的值至少为常数乘 $L^{\alpha-d}$，其测度为常数乘 $L^d$ 的量级。因此存在正数 $c,T$ 使
$$
 (I_\alpha f)^*(t)\ge c t^{-1/r}\quad(t>T).
$$
例如对给定大 $t$ 选择 $L$ 使环域测度为 $2t$，可直接推出此式。因此对任何有限 $q$，Lorentz 准范数的尾积分包含 $c^q\int_T^\infty dt/t$，发散。证毕。

这个反例的输入有界且紧支撑。失败并不来自输入在某个点有奇性，而来自位势在远处不能衰减得更快。

## 38.4 高端 $p=d/\alpha$ 的有界性与精确尺度指数

**定理 38.4（高端 Lorentz 估计）。** 设 $p=d/\alpha$。则
$$
 \|I_\alpha f\|_\infty\le\omega_d^{1-1/p}\|f\|_{p,1}.
 \tag{38.2}
$$
对每个 $q>1$（包括 $q=\infty$），存在 $f\in L^{p,q}$ 使 $I_\alpha f$ 本质无界。

**证明。** 对任意固定 $x$，利用非负函数的 Hardy–Littlewood 重排乘积不等式，
$$
 \int |f(y)|k_\alpha(x-y)\,dy
 \le\int_0^\infty f^*(t)k_\alpha^*(t)\,dt.
$$
该不等式可直接由两个层蛋糕积分下集合交集测度不超过较小者的测度得到；平移和反射不改变核的重排。将核的幂律代入，因 $d-\alpha=d(1-1/p)$，右侧正是
$$
 \omega_d^{1-1/p}\int_0^\infty t^{1/p}f^*(t)\frac{dt}{t}
 =\omega_d^{1-1/p}\|f\|_{p,1}.
$$
这对每个 $x$ 成立，故得 (38.2)。

再设有限 $q>1$，选择 $1/q<\beta\le1$；当 $q=\infty$，选择 $\beta=1$。取充分小 $r_0\in(0,1)$，使 $r^{-\alpha}(\log(e/r))^{-\beta}$ 在 $0<r<r_0$ 单调随 $r$ 减小而增大。令
$$
 f(y)=|y|^{-\alpha}(\log(e/|y|))^{-\beta}1_{\{|y|<r_0\}}.
$$
它是径向非增函数，值在原点可任意规定。对 $0<t<\omega_dr_0^d$，以 $r_t=(t/\omega_d)^{1/d}$ 代入得
$$
 t^{1/p}f^*(t)=\omega_d^{1/p}
 \left(\log\frac{e}{r_t}\right)^{-\beta}.
$$
故有限 $q$ 时，近零的 Lorentz 积分经 $u=\log(e/r_t)$ 换元等价于常数乘 $\int^\infty u^{-\beta q}\,du$，因为 $\beta q>1$ 而有限；$q=\infty$ 时同一表达式有界。于是 $f\in L^{p,q}$。

但对 $0<|x|<r_0/2$，将位势积分限制到 $2|x|<|y|<r_0$，此处 $|x-y|\le(3/2)|y|$，从而
$$
 I_\alpha f(x)\ge c_{d,\alpha}
 \int_{2|x|}^{r_0}\frac{dr}{r(\log(e/r))^\beta}.
$$
当 $x\to0$ 时，由 $\beta\le1$ 该积分趋于无穷；所以任意大的阈值都被一个正测度小球内几乎所有点超过，位势本质无界。这不是单点取值造成的假反例。证毕。

两个端点在不同位置发生问题：低端紧支撑输入的远场幂律导致尾部积分失败，高端的近原点对数积累导致无界。Lorentz 第二个指标正好能区分高端的这种临界累加效应。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1** 在 $d=3,\alpha=1,p=3/2$ 时求输出指数 $s$ 和核指数 $r$，写出推论 38.2 对 $q=2$ 的结论。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2** 若某核满足 $g^*(t)\le5t^{-1/3}$，输入指数 $p=6/5$。求 $s$、$p'$、$r'$ 及 (38.1) 中可取的常数。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3** 在 $d=2,\alpha=1$ 时，取 $f=1_{B(0,1)}$。根据远场界直接证明 $I_1 f\notin L^2(\mathbb R^2)$，并指出命题 38.3 仍保证何种估计。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4** 取 $d=3,\alpha=1$。对于定理 38.4 的反例族，选择 $\beta=3/4$ 并取充分小的 $r_0$。判断它是否属于 $L^{3,2}$、$L^{3,1}$，并说明位势本质无界的原因。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5** 对非负 $f\in L^{d/\alpha,1}$，证明将 Riesz 位势核的奇性部分裁掉后得到的积分有一致的有界性，并且裁掉半径趋零时，对每个 $x$ 单调趋于 $I_\alpha f(x)$。能否由此直接宣称对所有 $f$ 有统一于单位球的裁剪误差趋零？

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
