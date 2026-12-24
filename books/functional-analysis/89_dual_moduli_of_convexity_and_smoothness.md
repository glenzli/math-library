# 第八十九章　凸模量与光滑模量的对偶公式

一致凸性控制单位球内两个彼此分离的点的中点离边界多远；一致光滑性则控制从某个边界点沿正反方向作小扰动时，范数的平均值增大多少。这两种条件乍看区别很大，但交换空间与对偶空间后，它们由一个精确的变分公式连起来。我们将从范数的对偶表示直接推得该公式，并量化两个模量之间的幂次关系。

## 89.1 两个模量的定义

设 $X$ 为非零实或复 Banach 空间，单位球记为 $B_X$。沿用 [第三十章](30_uniform_convexity_and_metric_projections.md) 的球版本凸模量

$$
\delta_X(\varepsilon)=\inf_{\substack{x,y\in B_X\\\|x-y\|\ge\varepsilon}}
\left(1-\left\|\frac{x+y}{2}\right\|\right),\quad 0\le\varepsilon\le2.
$$

在 $\varepsilon=0$ 取同一单位向量便得 $\delta_X(0)=0$；模量非负且随 $\varepsilon$ 不降。一致凸性指任何 $0<\varepsilon\le2$ 都有 $\delta_X(\varepsilon)>0$。

定义光滑模量

$$
\rho_X(t)=\sup_{x,y\in B_X}\left(\frac{\|x+ty\|+\|x-ty\|}{2}-1\right),\qquad t\ge0.
$$

这里也可把两个球都改为单位球面：每个球内点都是两个相反单位向量的凸组合，目标函数又分别在两个变量上凸，故上确界不变。取相同单位向量和零扰动方向知 $\rho_X(t)\ge0$，三角不等式给 $\rho_X(t)\le t$。若 $\rho_X(t)/t\to0$ 当 $t\downarrow0$，称 $X$ 一致光滑。

## 89.2 交换两个独立上确界

由 Hahn–Banach 范数表示，对 $f,g\in B_{X^*}$，

$$
\begin{aligned}
\frac{\|f+tg\|+\|f-tg\|}{2}
&=\sup_{x,y\in B_X}\operatorname{Re}
\left[f\left(\frac{x+y}{2}\right)+t g\left(\frac{x-y}{2}\right)\right].
\end{aligned}
$$

在复空间中取实部是为了维持实数上确界；相位旋转保证它仍给范数。对 $f,g$ 取上确界，四个变量彼此独立地在各自的球中取值，故可以改换取上确界的顺序。再次由范数表示得到

$$
1+\rho_{X^*}(t)=\sup_{x,y\in B_X}
\left(\left\|\frac{x+y}{2}\right\|+t\left\|\frac{x-y}{2}\right\|\right).
$$

对任意给定的 $x,y$，令 $\varepsilon=\|x-y\|$，则中点亏量不小于 $\delta_X(\varepsilon)$。反过来，固定 $\varepsilon$，取一列满足距离至少 $\varepsilon$ 且中点亏量逼近该下确界的向量对，所得表达式至少趋近 $1-\delta_X(\varepsilon)+t\varepsilon/2$。故精确公式为

$$
\rho_{X^*}(t)=\sup_{0\le\varepsilon\le2}
\left(\frac{t\varepsilon}{2}-\delta_X(\varepsilon)\right).
$$

完全对称地，从 $\|x\pm ty\|$ 的对偶表示开始，先对 $f,g\in B_{X^*}$ 取上确界，再交换顺序，得到

$$
\rho_X(t)=\sup_{0\le\varepsilon\le2}
\left(\frac{t\varepsilon}{2}-\delta_{X^*}(\varepsilon)\right).
$$

第二条不需要先假定 $X$ 反身，因为 $f+g$ 与 $f-g$ 的范数本就等于它们在 $B_X$ 上的上确界。

## 89.3 一致凸性与对偶的一致光滑性

若 $X$ 一致凸，任给 $\eta>0$ 且 $\eta<2$。在 $\varepsilon\le\eta$ 时恒有 $t\varepsilon/2-\delta_X(\varepsilon)\le t\eta/2$；当 $\varepsilon\ge\eta$ 时，该量至多为 $t-\delta_X(\eta)$，对充分小的 $t$ 为负。因此

$$
0\le\frac{\rho_{X^*}(t)}t\le\eta/2
$$

对充分小的 $t>0$ 成立。使 $\eta\downarrow0$，得 $X^*$ 一致光滑。

反过来若某个 $\varepsilon_0>0$ 使 $\delta_X(\varepsilon_0)=0$，对偶公式直接给 $\rho_{X^*}(t)\ge t\varepsilon_0/2$，不可能一致光滑。于是 $X$ 一致凸当且仅当 $X^*$ 一致光滑；另一个方向的公式则给 $X$ 一致光滑当且仅当 $X^*$ 一致凸。这两个结论使用的是对应模量的精确公式，并没有将逐点严格凸性误当成一致凸性。

## 89.4 幂次之间的转换

假定 $\delta_X(\varepsilon)\ge c\varepsilon^p$，$p>1,c>0$，整个区间 $[0,2]$ 成立。将目标的上确界扩大到 $\varepsilon\ge0$，通过一元求极值得

$$
\rho_{X^*}(t)\le
\frac{p-1}{p}\frac t2\left(\frac{t}{2cp}\right)^{1/(p-1)}.
$$

故凸模量的幂 $p$ 给出对偶光滑模量的幂 $q=p/(p-1)$。反过来若 $\rho_X(t)\le C t^q$ 对 $t\ge0$ 成立，$C>0,q>1$，由对偶公式可得对任意 $t\ge0$，

$$
\delta_{X^*}(\varepsilon)\ge t\varepsilon/2-Ct^q.
$$

取 $t=(\varepsilon/(2Cq))^{1/(q-1)}$，故

$$
\delta_{X^*}(\varepsilon)\ge (q-1)C
\left(\frac{\varepsilon}{2Cq}\right)^{q/(q-1)}.
$$

这里的反向估计只利用逐点下界，不需要声称凸模量本身一定是凸函数。若光滑幂界仅在某个小邻域成立，应检查所选择的 $t$ 位于该邻域内，再使用相应的局部结论。下一章将这些幂次关系用于范数导数和对偶映射的正则性。

## 89.5 习题

<div data-mb-exercise="ch89-ex01">

说明为什么光滑模量的上确界取球或球面均相同，并验证 $0\le\rho_X(t)\le t$。

</div>

<div data-mb-exercise="ch89-ex02">

从 $\|x+ty\|+\|x-ty\|$ 的对偶表示独立导出 $\rho_X(t)$ 关于 $\delta_{X^*}$ 的公式。指出哪一步不要求反身性。

</div>

<div data-mb-exercise="ch89-ex03">

若 Hilbert 空间的实维数至少为二，使用平行四边形恒等式及合适的单位向量，证明 $\delta_H(\varepsilon)=1-\sqrt{1-\varepsilon^2/4}$ 与 $\rho_H(t)=\sqrt{1+t^2}-1$。

</div>

<div data-mb-exercise="ch89-ex04">

若 $\delta_X(\varepsilon)\ge c\varepsilon^2$，求 $\rho_{X^*}(t)$ 的显式二次上界。若反而已知 $\rho_X(t)\le Ct^2$，推出 $\delta_{X^*}$ 的二次下界。

</div>

<div data-mb-exercise="ch89-ex05">

在实 $\ell^1_2$ 与 $\ell^\infty_2$ 中分别证明凸模量对 $0<\varepsilon\le2$ 都为零，并利用对偶公式求二者的光滑模量。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
