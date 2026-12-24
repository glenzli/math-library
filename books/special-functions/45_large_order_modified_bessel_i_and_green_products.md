# 第四十五章　修正 Bessel 函数 I 的大阶展开与径向乘积

正则解 $I_\nu$ 和衰减解 $K_\nu$ 往往在同一径向问题里成对出现。前一章的 $K_\nu$ 在整条实线上有一个鞍点；这里的 $I_\nu$ 来自有限区间上的 Beta 积分，抽出的振幅在两端带奇性。两种积分的内在几何不一样，最后却给出相反的指数和相反的一阶相对修正。这个结构使同点乘积能比单个解近似得更准。

## 45.1 有限区间上的内部峰

对 $\nu>-\tfrac12$、$x>0$，正则解可写成

$$
I_\nu(x)=\frac{(x/2)^\nu}{\sqrt\pi\,\Gamma(\nu+\tfrac12)}
\int_{-1}^1e^{xt}(1-t^2)^{\nu-1/2}\,dt.
$$

这由展开指数并用 Beta 积分逐项计算给出；对称性使奇次项消失。取 $x=\nu z$、$z>0$，令

$$
\phi(t)=zt+\log(1-t^2),\qquad a(t)=(1-t^2)^{-1/2}.
$$

$\phi$ 的最大点为 $v=z/(1+s)$，其中沿用 [上一章](44_large_order_modified_bessel_k_debye_saddle.md) 的 $s=\sqrt{1+z^2}$、$p=1/s$。验证用 $z=2v/(1-v^2)$ 和全区间严格负的 $\phi''$。在正 $z$ 的紧区间上，$v$ 与端点保持正距离，且在鞍点邻域外相位有一致的严格间隙。虽然振幅在端点发散，$a$ 本身在 $[-1,1]$ 可积，故尾部仍给出指数小相对贡献。

设 $r=v^2$、$d=1-r$、$e=1+r$，则 $s=e/d$。在 $v$，
$\phi(v)=s-1+\log(2/(1+s))$，曲率 $A=-\phi''(v)=2e/d^2$。因此 $a(v)/\sqrt A=1/\sqrt{2s}$。结合 $\Gamma(\nu+\tfrac12)\sim\sqrt{2\pi}\nu^\nu e^{-\nu}$，主项就是

$$
I_\nu(\nu z)\sim\frac{e^{\nu\eta(z)}}{\sqrt{2\pi\nu}\sqrt s},
\qquad \eta(z)=s+\log(z/(1+s)).
$$

## 45.2 保留修正，要同时追踪振幅和 Gamma 因子

带最大相位的 Laplace 展开在积分内部给出相对修正

$$
L=\frac{a''(v)}{2A a(v)}
+\frac{\phi'''(v)a'(v)}{2A^2 a(v)}
+\frac{\phi''''(v)}{8A^2}
+\frac{5\phi'''(v)^2}{24A^3}.
$$

代入 $a'(v)/a(v)=v/d$、$a''(v)/a(v)=(1+2r)/d^2$、$\phi'''(v)=-4v(3+r)/d^3$ 和 $\phi''''(v)=-12(1+6r+r^2)/d^4$，得到

$$
L=\frac{1+2r}{4e}-\frac{r(3+r)}{2e^2}
-\frac{3(1+6r+r^2)}{8e^2}+\frac{5r(3+r)^2}{12e^3}.
$$

Stirling 展开给 $\Gamma(\nu+\tfrac12)=\sqrt{2\pi}\nu^\nu e^{-\nu}(1-1/(24\nu)+O(\nu^{-2}))$，所以取倒数后还要加 $1/24$。用 $p=d/e$ 合并分式，恰有 $L+1/24=(3p-5p^3)/24=u_1(p)$。因此在任意正实紧区间上，

$$
I_\nu(\nu z)=\frac{e^{\nu\eta(z)}}{\sqrt{2\pi\nu}\sqrt s}
\left(1+\frac{u_1(p)}{\nu}+O(\nu^{-2})\right).
$$

O 项来自正则鞍点坐标的局部余项及关于 $z$ 一致的相位间隙。只用展开的领先项来猜 $u_1$ 会漏掉振幅导数和 Gamma 归一化两个来源。

## 45.3 同点乘积比单独函数更准

相乘时指数互消，两份 $1/\nu$ 修正也互消，得到

$$
I_\nu(\nu z)K_\nu(\nu z)=\frac{1}{2\nu s}\bigl(1+O(\nu^{-2})\bigr).
$$

这说的是乘积相对于 $1/(2\nu s)$ 的误差为 $O(\nu^{-2})$，所以绝对误差是 $O(\nu^{-3})$。反之做商时两项相加：$K_\nu(\nu z)/I_\nu(\nu z)=\pi e^{-2\nu\eta(z)}(1-2u_1(p)/\nu+O(\nu^{-2}))$。于径向 Green 函数常见的异点乘积 $I_\nu(\nu z_-)K_\nu(\nu z_+)$（$z_-\le z_+$），指数给 $e^{-\nu(\eta(z_+)-\eta(z_-))}$，不再无条件相消。因 $\eta'(z)=s/z>1$，正实紧区间上两点若有固定间隔，就有指数衰减。

## 45.4 对数导数用换振幅求

对自变量 $x$ 求导时，$I_\nu$ 积分外的 $x^\nu$ 贡献 $\nu/x=1/z$；积分内求导把振幅乘以 $t$。用两个 Laplace 展开做商，

$$
\frac{I_\nu'(\nu z)}{I_\nu(\nu z)}
=\frac1z+v+O(\nu^{-1})=\frac{s}{z}+O(\nu^{-1}).
$$

这与 $K_\nu'/K_\nu$ 的负号形成对照。数值上若只需要同点乘积或对数导数，不用先形成一对很大和很小的函数值，再期待最后一次乘除挽回中间溢出或下溢。可以直接计算无指数的乘积近似，或对缩放过的积分做商。

## 45.5 习题

<div data-mb-exercise="ch45-ex01">

用 Beta 积分从 45.1 的有限区间式推出

$$
I_\nu(x)=\sum_{m=0}^\infty\frac{(x/2)^{2m+\nu}}{m!\,\Gamma(m+\nu+1)}.
$$

指出为什么可以逐项积分。

</div>

<div data-mb-exercise="ch45-ex02">

逐项推导 45.2 的四个局部导数，整理 $L+1/24$ 为 $u_1(p)$。在 $r=0$ 的代数极限下核对常数项；这一步是否等于把 $z=0$ 代入大阶渐近定理？

</div>

<div data-mb-exercise="ch45-ex03">

由两项展开算同点的 $I_\nu K_\nu$ 和 $K_\nu/I_\nu$，说明为什么乘积没有首个相对修正而商有。不要把乘积相对误差与绝对误差混在一起。

</div>

<div data-mb-exercise="ch45-ex04">

用振幅 $a(t)$ 与 $ta(t)$ 的首项修正求积内的加权平均，证明

$$
\frac{I_\nu'(\nu z)}{I_\nu(\nu z)}
=\frac{s}{z}-\frac{z}{2\nu s^2}+O(\nu^{-2})
$$

在正实紧区间上成立。

</div>

<div data-mb-exercise="ch45-ex05">

固定 $z>0$ 与 $h\ge0$，令 $z_-=z$，$z_+=z+h/\nu$。求 $\lim_{\nu\to\infty}2\nu s\,I_\nu(\nu z_-)K_\nu(\nu z_+)$。解释为何当参数差固定为正数时不应得到这个有限非零极限。

</div>

[本章习题解答](SOLUTIONS.md#第四十五章)
