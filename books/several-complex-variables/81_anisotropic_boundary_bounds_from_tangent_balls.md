# 第八十一章　边界附近的各向异性：切球给出两个尺度

靠近球面时，沿着复法线往边界移动一点，会比在复切方向移动同样的 Euclidean 长度贵得多。这种不对称在球的显式公式中已经出现。对于边界具有一致二次弯曲的凸域，即使找不到它的自同构，也可以从内外两枚切球夹住度量：两枚球的半径不同，但它们给出的边界发散次数一样。

## 81.1　明确什么样的边界能够使用切球

设 $D\subset\mathbb C^n$ 是有界凸域，$n\ge2$，边界光滑并有连续单位内法向量 $\nu_p$。本章对弯曲作如下具体假设：存在 $r_0,c,C>0$，其中 $c\le C$，对每个边界点 $p$ 用实正交坐标 $(s,y)$，
$s=\operatorname{Re}\langle z-p,\nu_p\rangle$，$y$ 为实切超平面的坐标。在同一个尺寸的局部圆柱 $|s|<r_0,\ |y|<r_0$ 中，域由
$$
                     s>g_p(y),\qquad
                     c|y|^2\le g_p(y)\le C|y|^2
\tag{81.1}
$$
给出。这样的假设刻画我们当前讨论的一致实强凸弯曲。它强调所有实切方向的二次下界，不能仅用复切方向的 Levi 正性替代。以下推导只使用明确写出的条件，不额外假定一般强拟凸域也能用整体外切球夹住。

**命题 81.1。** 存在与 $p$ 无关的 $0<R_{\rm in}\le R_{\rm out}<\infty$，使每个 $p$ 都有内切与外切的 Euclidean 球
$$
       B(p+R_{\rm in}\nu_p,R_{\rm in})
                 \subset D \subset B(p+R_{\rm out}\nu_p,R_{\rm out}).
\tag{81.2}
$$

**证明。** 内切球取小半径 $R$，使整个球处于 (81.1) 的圆柱内且 $1/(2R)>C$。在球内 $|y|<R$，并有
$s>R-\sqrt{R^2-|y|^2}=|y|^2/(R+\sqrt{R^2-|y|^2})\ge |y|^2/(2R)$。因而 $s>g_p(y)$，球包含于 $D$，半径选择不依赖 $p$。

外切球需要将局部弯曲和远处点一同控制。记 $d_0=\operatorname{diam}\overline D$。内法向所给的平面是支撑平面：若某 $z\in\overline D$ 有 $s<0$，凸性使线段 $[p,z]$ 也在闭包中，而靠近 $p$ 的这段违反 (81.1)。故 $s\ge0$ 对 $z\in\overline D$ 成立。若 $|z-p|$ 足够小（取小于 $r_0$ 的一个固定阈值），由 (81.1) 有 $s\ge c|y|^2$，且 $s^2\le d_0 s$。故
$$
                            |z-p|^2\le (d_0+1/c)s.
$$
若 $z\ne p$，还必有 $s>0$：如果 $s=0$，凸性使从 $p$ 到 $z$ 的整条线段都在支撑平面里、属于 $\overline D$，靠近 $p$ 的非零点将违反 (81.1) 的下界。现在对远处点，紧集 $\{(p,z):p\in\partial D,\ z\in\overline D,\ |z-p|\ge a\}$（固定足够小的 $a>0$）上 $s$ 连续且严格正，故有统一正下界（如集合为空只用局部估计）。于是对所有 $z\ne p$ 有 $|z-p|^2\le M s$，其中 $M$ 不依赖 $p,z$。取 $2R_{\rm out}>M$，得到 $|z-(p+R_{\rm out}\nu_p)|^2=|z-p|^2-2R_{\rm out}s+R_{\rm out}^2<R_{\rm out}^2$ 对 $z\in D$ 成立，证得外包含。

## 81.2　半径为任意常数的切球公式

对 $z=p+\delta\nu_p$，其中 $0<\delta<R_{\rm in}$，内切球和 $p$ 到 $z$ 的距离同时说明 $\operatorname{dist}(z,\partial D)=\delta$。记 $v_N=\langle v,\nu_p\rangle\nu_p$、$v_T=v-v_N$：这里的法向是**复法线** $\mathbb C\nu_p$，而复切方向是 Hermitian 正交补，不能误把 $i\nu_p$ 当作复切方向。

在切球 $B(p+R\nu_p,R)$ 内，平移及除以 $R$ 将其双全纯映到单位球。新点的模长是 $1-\delta/R$，新切向量是 $v/R$。代入第七十七章的球公式，得到两个无穷小量的同一平方：
$$
        \kappa_{B_R}(z;v)^2=\gamma_{B_R}(z;v)^2
          =\frac{R^2\|v_N\|^2}{(2R\delta-\delta^2)^2}
                    +\frac{\|v_T\|^2}{2R\delta-\delta^2}.
\tag{81.3}
$$
当 $0<\delta<R$，有 $R\delta\le2R\delta-\delta^2\le2R\delta$。应用 (81.2) 的两个包含映射及全纯不增性，内球的度量给上界，外球给下界，于是
$$
 \begin{aligned}
    \frac{\|v_N\|^2}{4\delta^2}+\frac{\|v_T\|^2}{2R_{\rm out}\delta}
       &\le\gamma_D(z;v)^2\le\kappa_D(z;v)^2\\
       &\le\frac{\|v_N\|^2}{\delta^2}
                         +\frac{\|v_T\|^2}{R_{\rm in}\delta}.
 \end{aligned}
\tag{81.4}
$$
不等式的常数对所有边界点统一。因此两种无穷小量都以 $\delta^{-1}$ 衡量法向单位向量，以 $\delta^{-1/2}$ 衡量复切单位向量。

## 81.3　只有支撑平面时，还能保留哪一半估计

即使不满足二次弯曲假设，对于凸域的光滑边界点 $p$ 仍有支撑半平面。用内法向量写 $F(w)=\langle w-p,\nu_p\rangle$，则 $F:D\to H$ 且 $F(p+\delta\nu_p)=\delta$（假设该点在域内）。由 (80.2)，右半平面的无穷小量在正实点 $\delta$ 的值为 $|v|/(2\delta)$：直接对 $T_\delta$ 求导得到 $|T_\delta'(\delta)|=1/(2\delta)$，而圆盘中心的无穷小量是模长。因此仅使用半平面测试函数就有
$$
                          \gamma_D(z;v)\ge
                            \frac{|\langle v,\nu_p\rangle|}{2\delta}.
\tag{81.5}
$$
但该映射会把复切向量送成零，支撑平面本身不能给复切方向的 $\delta^{-1/2}$ 下界。正是外切球所提供的二次弯曲让这个遗漏方向也能被内蕴度量看到。

## 习题

<div data-mb-exercise="ch81-ex01">

**练习 81.1。** 对半径 $R$ 的 Euclidean 球，在距离球面 $\delta$ 的内法线上取点，分别计算法向与复切向单位向量的 Kobayashi–Royden 量，并求 $\delta\kappa_N$ 和 $\sqrt\delta\kappa_T$ 当 $\delta\downarrow0$ 的极限。

</div>

<div data-mb-exercise="ch81-ex02">

**练习 81.2。** 在复维数二的椭球 $\{|z_1|^2/a^2+|z_2|^2/b^2<1\}$（$a,b>0$）中，取 $z_1=a-\delta,z_2=0$。通过线性同构到单位球直接求两个单位坐标向量的无穷小量，核对其发散次数。

</div>

<div data-mb-exercise="ch81-ex03">

**练习 81.3。** 用 (81.1) 和内切球的初等方程重新证明，当 $R$ 足够小，内切球包含于 $D$。说明为什么恰在球面法线上的 $p+\delta\nu_p$ 距离 $D$ 边界确为 $\delta$，而不仅是至多 $\delta$。

</div>

<div data-mb-exercise="ch81-ex04">

**练习 81.4。** 对光滑凸边界点的支撑半平面测试函数 $F$，计算它的导数，并从圆盘中心的无穷小量推导 (81.5)。说明这个测试为何在非零的复切方向上也可能给零。

</div>

<div data-mb-exercise="ch81-ex05">

**练习 81.5。** 在 (81.4) 的条件下，固定 $A\in\mathbb C\nu_p$、$B\perp\nu_p$ 不全为零，令 $v_\delta=\delta A+\sqrt\delta B$。给出两个无穷小量随 $\delta\downarrow0$ 的统一正下界和有限上界，解释这两个不同缩放的作用。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)
