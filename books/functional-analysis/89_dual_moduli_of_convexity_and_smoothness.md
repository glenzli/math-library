# 第八十九章　一致凸性与一致光滑性的对偶模量公式

一致凸性与一致光滑性可分别通过凸模量与光滑模量定量描述。本章利用 Hahn–Banach 定理导出的范数表示，建立原空间与对偶空间的两种模量之间的精确变分关系，并推导相应的一致几何性质及幂次估计。

## 89.1 凸模量与光滑模量的定义

设 $X$ 为非零实或复 Banach 空间，单位球记为 $B_X$。沿用 [第三十章](30_uniform_convexity_and_metric_projections.md) 的球版本凸模量

$$
\delta_X(\varepsilon)=\inf_{\substack{x,y\in B_X\\\|x-y\|\ge\varepsilon}}
\left(1-\left\|\frac{x+y}{2}\right\|\right),\quad 0\le\varepsilon\le2.
$$

在 $\varepsilon=0$ 取两个相同的单位向量即得 $\delta_X(0)=0$；模量非负且随 $\varepsilon$ 不降。称空间一致凸，若任给 $0<\varepsilon\le2$ 都有 $\delta_X(\varepsilon)>0$。

定义光滑模量

$$
\rho_X(t)=\sup_{x,y\in B_X}\left(\frac{\|x+ty\|+\|x-ty\|}{2}-1\right),\qquad t\ge0.
$$

闭单位球与单位球面给出同一上确界。事实上，对任意非零 $x\in B_X$，令 $u=x/\|x\|$，则 $x=\frac{1+\|x\|}{2}u+\frac{1-\|x\|}{2}(-u)$；当 $x=0$ 时任取单位向量 $u$ 并取等权平均即可。值域中被取上确界的实函数关于 $x,y$ 分别凸，因而依次应用这一分解可将上确界限制至两个单位球面；反向由包含关系得到。取 $\|x\|=1,y=0$ 可得 $0\le\rho_X(t)$，三角不等式给 $\rho_X(t)\le t$；在 $t=0$ 时两边均为零。若 $\lim_{t\downarrow0}\rho_X(t)/t=0$，称 $X$ 一致光滑。

## 89.2 对偶模量的精确变分公式

由 Hahn–Banach 范数表示，对 $f,g\in B_{X^*}$，

$$
\begin{aligned}
\frac{\|f+tg\|+\|f-tg\|}{2}
&=\sup_{x,y\in B_X}\operatorname{Re}
\left[f\left(\frac{x+y}{2}\right)+t g\left(\frac{x-y}{2}\right)\right].
\end{aligned}
$$

在复空间中取实部是使上确界为实数；由相位旋转不改变范数可知该表示仍给出精确范数。对 $f,g$ 取上确界，四个变量的取值范围构成笛卡尔积，故可交换各上确界的次序。再次由范数表示得到

$$
1+\rho_{X^*}(t)=\sup_{x,y\in B_X}
\left(\left\|\frac{x+y}{2}\right\|+t\left\|\frac{x-y}{2}\right\|\right).
$$

对于式中的任意 $x,y\in B_X$，令 $\varepsilon=\|x-y\|$，则 $1-\|(x+y)/2\|\ge\delta_X(\varepsilon)$。因此取上确界得 $\rho_{X^*}(t)\le\sup_{0\le\varepsilon\le2}(t\varepsilon/2-\delta_X(\varepsilon))$。反之固定任意 $\varepsilon\in[0,2]$ 及 $\eta>0$，由非零空间中存在一对反向单位向量知凸模量定义中的集合非空。由下确界定义可选 $x,y\in B_X$ 使 $\|x-y\|\ge\varepsilon$、$1-\|(x+y)/2\|<\delta_X(\varepsilon)+\eta$。因 $t\ge0$，上述变分表达式中的相应取值大于 $1-\delta_X(\varepsilon)-\eta+t\varepsilon/2$。令 $\eta\downarrow0$ 并对 $\varepsilon$ 取上确界得反向不等式。因此

$$
\rho_{X^*}(t)=\sup_{0\le\varepsilon\le2}
\left(\frac{t\varepsilon}{2}-\delta_X(\varepsilon)\right).
$$

欲获得另一个对偶公式，从范数的对偶表示出发，写 $1+\rho_X(t)=\sup_{x,y\in B_X,\ f,g\in B_{X^*}}\operatorname{Re}[(f+g)(x)/2+t(f-g)(y)/2]$。固定 $f,g$ 后，关于 $x$ 和 $y$ 的上确界可独立取得，故得到 $\sup_{f,g\in B_{X^*}}(\|(f+g)/2\|+t\|(f-g)/2\|)$。再对泛函对应用与前述相同的固定距离上界及下确界逼近论证，得

$$
\rho_X(t)=\sup_{0\le\varepsilon\le2}
\left(\frac{t\varepsilon}{2}-\delta_{X^*}(\varepsilon)\right).
$$

该公式无需假定 $X$ 反身，因为 $f+g$ 与 $f-g$ 的范数等于它们在 $B_X$ 上的上确界。

## 89.3 一致凸性与对偶的一致光滑性

若 $X$ 一致凸，固定 $\eta>0$ 且 $\eta<2$。在 $\varepsilon\le\eta$ 时有 $t\varepsilon/2-\delta_X(\varepsilon)\le t\eta/2$；当 $\varepsilon\ge\eta$ 时，相应表达式至多为 $t-\delta_X(\eta)$，对充分小的 $t$ 为负。因此

$$
0\le\frac{\rho_{X^*}(t)}t\le\eta/2
$$

对充分小的 $t>0$ 成立。令 $\eta\downarrow0$，得 $X^*$ 一致光滑。

反之，若某个 $\varepsilon_0>0$ 使 $\delta_X(\varepsilon_0)=0$，由对偶公式得 $\rho_{X^*}(t)\ge t\varepsilon_0/2$，故对偶空间不一致光滑。于是 $X$ 一致凸当且仅当 $X^*$ 一致光滑；另一个对偶公式给出 $X$ 一致光滑当且仅当 $X^*$ 一致凸。这里的一致几何性质由相应模量的精确变分关系确定，不可将一致凸性替换为严格凸性。

## 89.4 模量的幂次估计及对偶关系

假定存在常数 $p>1,c>0$，使 $\delta_X(\varepsilon)\ge c\varepsilon^p$ 对 $0\le\varepsilon\le2$ 成立。若 $t>0$，由对偶公式可将 $\rho_{X^*}(t)$ 上界为 $\sup_{\varepsilon\ge0}(t\varepsilon/2-c\varepsilon^p)$。该一元函数在 $\varepsilon_*=(t/(2cp))^{1/(p-1)}$ 达到最大，因为导数在该点由正变负。扩大到非负实轴意味着不用要求 $\varepsilon_*\le2$，所得仍是上界。$t=0$ 时模量为零，因而对所有 $t\ge0$ 有

$$
\rho_{X^*}(t)\le
\frac{p-1}{p}\frac t2\left(\frac{t}{2cp}\right)^{1/(p-1)}.
$$

因此凸模量的幂次下界 $p$ 对应于对偶光滑模量的幂次上界 $q=p/(p-1)$。反之，若 $\rho_X(t)\le C t^q$ 对 $t\ge0$ 成立，$C>0,q>1$，由对偶公式可得对任意 $t\ge0$，

$$
\delta_{X^*}(\varepsilon)\ge t\varepsilon/2-Ct^q.
$$

对固定 $0<\varepsilon\le2$，在 $t\ge0$ 上选择极大点 $t_*=(\varepsilon/(2Cq))^{1/(q-1)}$，由 $t_*\varepsilon/2=Cq t_*^q$，得到下式；对于 $\varepsilon=0$，两端为零，故结论亦成立：

$$
\delta_{X^*}(\varepsilon)\ge (q-1)C
\left(\frac{\varepsilon}{2Cq}\right)^{q/(q-1)}.
$$

上述反向估计只利用对偶公式导出的逐点下界，并不要求凸模量自身为凸函数。若光滑幂界仅在零点附近成立，须确认所选 $t$ 位于该邻域，方可采用相应局部估计。下一章将这些幂次关系用于范数导数和对偶映射的正则性。

## 89.5 习题

<div data-mb-exercise="ch89-ex01">

证明光滑模量在闭单位球上和在单位球面上取上确界所得的值相同，并验证 $0\le\rho_X(t)\le t$。

</div>

<div data-mb-exercise="ch89-ex02">

从 $\|x+ty\|+\|x-ty\|$ 的对偶表示独立导出 $\rho_X(t)$ 关于 $\delta_{X^*}$ 的公式。说明证明为何不依赖反身性。

</div>

<div data-mb-exercise="ch89-ex03">

若 Hilbert 空间的实维数至少为二，使用平行四边形恒等式及合适的单位向量，证明 $\delta_H(\varepsilon)=1-\sqrt{1-\varepsilon^2/4}$ 与 $\rho_H(t)=\sqrt{1+t^2}-1$。

</div>

<div data-mb-exercise="ch89-ex04">

若 $\delta_X(\varepsilon)\ge c\varepsilon^2$（$c>0$）对 $0\le\varepsilon\le2$ 成立，求 $\rho_{X^*}(t)$ 的显式二次上界。反之，若 $\rho_X(t)\le Ct^2$（$C>0$）对所有 $t\ge0$ 成立，推出 $\delta_{X^*}$ 的二次下界。

</div>

<div data-mb-exercise="ch89-ex05">

在实 $\ell^1_2$ 与 $\ell^\infty_2$ 中分别证明凸模量对 $0<\varepsilon\le2$ 都为零，并利用对偶公式求二者的光滑模量。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
