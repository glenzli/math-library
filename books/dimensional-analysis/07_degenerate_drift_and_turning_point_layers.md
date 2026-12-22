# 第七章　出口减速到零，薄层会变多厚

如果一个出口附近的流速降到零，上一章的「扩散系数除以出口速度」就无法给出长度。但只要离出口稍远，速度又开始推着物质向外，层并没有因此摊到整个区间。在这种情形下，扩散系数并没有换单位；换掉的是速度本身在局部的大小，必须把速度随距离的变化也放进平衡。还有一种情况：速度在区间内部改变符号。那里可能出现被两边夹出的过渡层，也可能把主要变化赶到两个端点。下面只讨论无源的稳态方程，这样可以用同一个精确积分，区分这些不同的尺度和轮廓。

## 7.1 速度的一阶零点对应平方根尺度

仍考虑 $-\varepsilon u''+\alpha(x)u'=0$、$u(0)=u_L$、$u(1)=u_R$。即使 $\alpha$ 变号，解仍为 $u_L+(u_R-u_L)H_\varepsilon$，其中 $H_\varepsilon$ 的公式仍可用式 (6.2)。更自由地，也可选任意 $\Psi$ 满足 $\Psi'=\alpha$，在分子分母中使用 $e^{\Psi(t)/\varepsilon}$；不同积分常数只同时乘上一个会约掉的因子。

**定理 7.1（退化出口的尺度和轮廓）。** 设 $\alpha$ 连续，在 $[0,1)$ 上严格正，且当 $z\downarrow0$ 时
$$
\alpha(1-z)=c z^m(1+o(1)),\qquad c>0,\quad m>0.
$$
取 $p=m+1$、$\ell=(p\varepsilon/c)^{1/p}$，以及 $C_p=\int_0^\infty e^{-s^p}\,ds$。则
$$
\sup_{0\le s\le1/\ell}
\left|H_\varepsilon(1-\ell s)-
\frac{\int_s^\infty e^{-z^p}\,dz}{C_p}\right|\to0,
\qquad
\ell H_\varepsilon'(1)\to C_p^{-1}.
\tag{7.1}
$$
因而 $m=1$ 时层厚与 $\sqrt\varepsilon$ 同阶，不是 $\varepsilon$；其截取的是 Gaussian 半轴的尾积分，而非一个普通指数。

**证明。** 设 $\Phi$ 如式 (6.2)。由给定的局部行为积分得 $\Phi(1-z)=c z^p(1+o(1))/p$。对固定 $s\ge0$，代入 $z=\ell s$ 后，$\Phi(1-\ell s)/\varepsilon\to s^p$。此外 $\alpha(1-z)/z^m$ 在 $(0,1]$ 连续且严格正，靠近零时趋于 $c$，所以它在整个区间有正下界 $c_0$。由此 $\Phi(1-\ell s)/\varepsilon\ge(c_0/c)s^p$。把 $[0,1/\ell]$ 上的指数权延拓为右边的零，便可用可积的 $e^{-(c_0/c)s^p}$ 支配，得放大权以 $L^1$ 收敛到 $e^{-s^p}$，归一化分母趋于 $C_p>0$。取任意尾积分，误差都不超过归一化权的 $L^1$ 误差，于是第一条成立。由式 (6.2)，$H_\varepsilon'(1)$ 恰是原积分分母的倒数；该分母等于 $\ell$ 乘放大后的分母，故得到第二条。

在 $m=1$ 的例子中，离出口 $\ell$ 远时局部速度本身只有 $O(\ell)$，在方程中 $\alpha u'$ 的量级于是为常阶；要与 $\varepsilon u''$ 对抗，后者也要常阶，故有 $\ell=O(\sqrt{\varepsilon})$。一般 $m$ 时，平衡式为 $\varepsilon/\ell^2$ 与 $\ell^{m-1}$ 同阶，给出 $\ell^{m+1}$ 与 $\varepsilon$ 同阶。整体积分决定了这里选用的常数 $p/c$。

## 7.2 流向在内部改变：入向漂移的层

**命题 7.2（向同一点输运）。** 取 $\alpha(x)=-\kappa(x-c)$，其中 $\kappa>0$、$0<c<1$，并令 $\ell=\sqrt{2\varepsilon/\kappa}$。则对 $-c/\ell\le s\le(1-c)/\ell$，
$$
H_\varepsilon(c+\ell s)=
\frac{\int_{-c/\ell}^{s} e^{-z^2}\,dz}
     {\int_{-c/\ell}^{(1-c)/\ell}e^{-z^2}\,dz}.
\tag{7.2}
$$
这在整个放大的变量区间上一致趋近 $s\mapsto \pi^{-1/2}\int_{-\infty}^{s}e^{-z^2}\,dz$。原坐标中在 $c$ 的左、右任意远离 $c$ 的闭区间上，$H_\varepsilon$ 分别一致趋于 $0,1$。

**证明。** 可取 $\Psi(x)=-\kappa(x-c)^2/2$。在分子分母同时换元即得式 (7.2)。延拓区间截断后的 Gaussian 权为区间外零，两个截断点分别趋负、正无穷，故其 $L^1$ 误差趋零，归一化后仍趋零，任意下尾积分的误差一并趋零。对固定 $\delta>0$，$x\le c-\delta$ 的放大变量至多 $-\delta/\ell\to-\infty$，极限下尾趋零；右边同理。由于左右速度向同一点汇聚，这次最大权出现在内部，该点才承载从左边到右边的变化。

## 7.3 反向漂移时，两头能否同时留下层

将符号反过来，令 $\alpha(x)=\kappa(x-c)$，则 $\Psi(x)=\kappa(x-c)^2/2$ 在 $c$ 取最小值，最大值只能在端点。记
$$
I_L=\int_0^c e^{\Psi(t)/\varepsilon}\,dt,\qquad
I_R=\int_c^1 e^{\Psi(t)/\varepsilon}\,dt .
$$

**命题 7.3（分开的两个端点贡献）。** 当 $\varepsilon\downarrow0$ 时，
$$
I_L\sim\frac{\varepsilon}{\kappa c}\,e^{\Psi(0)/\varepsilon},\qquad
I_R\sim\frac{\varepsilon}{\kappa(1-c)}\,e^{\Psi(1)/\varepsilon}.
\tag{7.3}
$$
$H_\varepsilon$ 在每个 $(0,1)$ 的闭子区间上，一致接近 $I_L/(I_L+I_R)$。因而若 $c<1/2$，内区极限为 $0$；若 $c>1/2$，内区极限为 $1$；若 $c=1/2$，内区极限为 $1/2$，两个端点都保留层。

**证明。** 左边换 $t=(\varepsilon/\kappa c)s$。将 $e^{\Psi(0)/\varepsilon}$ 提出后，积分里的指数为 $-s+\varepsilon s^2/(2\kappa c^2)$。在积分范围 $0\le t\le c$ 内，正的二次项不超过 $s/2$，故有可积支配 $e^{-s/2}$；对固定 $s$ 指数趋于 $-s$，由此得到第一个等价式。右边换 $1-t=(\varepsilon/\kappa(1-c))s$，得到另一边的同一估计。

对内区的任意闭子区间 $J$，分子 $\int_0^x e^{\Psi/\varepsilon}$ 与 $I_L$ 之差至多为夹在 $c$ 和 $J$ 之间的某个紧子区间上的积分。该区间与两端点均有正距离，$\Psi$ 的最大值严格小于 $\max\{\Psi(0),\Psi(1)\}$。除以由式 (7.3) 给出的总积分主阶，便得到一致误差趋零。若 $c<1/2$，$\Psi(1)>\Psi(0)$，右项指数主导，内区极限为 $0$；若 $c>1/2$ 则相反；若 $c=1/2$ 两项完全对称，内区极限为 $1/2$。这是无源模型的比较，不能在有源且 $\alpha$ 有零点时直接以 $g/\alpha$ 构造外解。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 取 $\alpha(x)=c(1-x)^m$，$m>0$。写出放大后有限 $\varepsilon$ 的精确尾积分比。用 Gamma 积分表示定理 7.1 的 $C_p$，并在 $m=1$ 时求归一化的出口斜率极限。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 在练习 7.1 中，令 $x_\theta$ 由 $H_\varepsilon(x_\theta)=\theta$ 定义，$0<\theta<1$。证明 $(1-x_\theta)/\ell$ 收敛到一个唯一的 $s_\theta>0$，给出确定它的方程，并在 $m=1$ 时用 Gaussian 的尾积分解释 $s_\theta$ 的含义。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 用式 (7.2) 求 $\ell H_\varepsilon'(c)$ 的极限；若 $c=1/2$，求有限 $\varepsilon$ 时的 $H_\varepsilon(c)$。给出当 $u_L\ne u_R$ 时内部层中心的真实浓度导数主项。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 对 $\alpha(x)=\kappa(x-1/2)$，证明 $H_\varepsilon(1-x)=1-H_\varepsilon(x)$。求 $\varepsilon H_\varepsilon'(1)$ 的极限，并在右端长度尺度 $2\varepsilon/\kappa$ 下求 $H_\varepsilon(1-2\varepsilon s/\kappa)$ 对每个固定 $s\ge0$ 的极限。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 对 $\alpha(x)=\kappa(x-c)$ 取任意固定 $0<c<1/2$。用式 (7.3) 求 $I_L/I_R$ 的等价量，明确指数衰减速率。再求 $\varepsilon H_\varepsilon'(1)$ 和 $\varepsilon H_\varepsilon'(0)$ 的极限，说明为何只有一侧保留了主要变化。

</div>
