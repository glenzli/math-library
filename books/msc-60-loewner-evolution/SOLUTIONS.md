# 习题解答

## 第一章

<div data-mb-solution="loewner-01-shortest-lifetime-answer" data-mb-for="loewner-01-shortest-lifetime">

**练习 1.1 解。** 记 $g_s(z)=X_s+iY_s$。由虚部方程，
$$
Y_t^2
=y^2-4t+
4\int_0^t\frac{(X_s-U_s)^2}{(X_s-U_s)^2+Y_s^2}\,ds.
$$
若 $\tau(z)=y^2/4$，当 $t\uparrow\tau(z)$ 时 $Y_t\to0$。于是上式的积分极限为零。被积函数非负，且在 $[0,\tau(z))$ 连续，只能在每个 $s<\tau(z)$ 上等于零。这使 $X_s=U_s$。式（1.1）的实部导数随之为零，故 $X_s=x$，$U_s=x$。驱动的连续性还给出终点的值 $U_{\tau(z)}=x$。

反过来，若驱动在 $[0,y^2/4]$ 上恒为 $x$，则 $x+i\sqrt{y^2-4t}$ 在 $0\le t<y^2/4$ 满足方程。由唯一性，它就是这段时间的解。它在时间 $y^2/4$ 到达实轴，无法延拓为保持在 $\mathbb H$ 内的解，所以最大时间取到下界。

</div>

<div data-mb-solution="loewner-01-shifted-slit-values-answer" data-mb-for="loewner-01-shifted-slit-values">

**练习 1.2 解。** $t=1$ 时裂缝为 $\{1+iy:0<y\le2\}$。于是 $1+i$ 和 $1+2i$ 均不属于解域，$1+3i$ 和 $2+i$ 属于解域。由竖直线上的解，
$$
g_1(1+3i)=1+i\sqrt{9-4}=1+i\sqrt5.
$$
对 $2+i$，式（1.7）给出 $(g_1(2+i)-1)^2=(1+i)^2+4=4+2i$。其虚部为正的平方根，实部也为正，分别为 $\sqrt{\sqrt5+2}$ 和 $\sqrt{\sqrt5-2}$。平方的实部是两个根式内之差 $4$，虚部是两倍乘积 $2$，所以
$$
g_1(2+i)=1+\sqrt{\sqrt5+2}+i\sqrt{\sqrt5-2}.
$$

</div>

<div data-mb-solution="loewner-01-slit-derivative-answer" data-mb-for="loewner-01-slit-derivative">

**练习 1.3 解。** 对 $g_t(z)^2=z^2+4t$ 取关于 $z$ 的复导数，得到 $2g_t(z)g_t'(z)=2z$。因为 $g_t(z)\in\mathbb H$，所以 $g_t'(z)=z/g_t(z)$。在 $t=1$ 时，$g_1(3i)=i\sqrt5$，故 $g_1'(3i)=3/\sqrt5$。对 $y>2$，
$$
g_1'(iy)=\frac{y}{\sqrt{y^2-4}},
$$
所以当 $y\downarrow2$ 时导数的值沿正实轴趋于 $+\infty$。

</div>

<div data-mb-solution="loewner-01-reflected-drive-answer" data-mb-for="loewner-01-reflected-drive">

**练习 1.4 解。** 变换 $J$ 保留上半平面，而且 $J(Jz)=z$。对原解作变换，
$$
\frac{d}{dt}Jg_t(z)=-\frac2{\overline{g_t(z)}-U_t}
=\frac2{Jg_t(z)+U_t}.
$$
初始值为 $Jz$。由方程的唯一性，这恰是以 $-U_t$ 为驱动、以 $Jz$ 为初值的解。对新解再应用 $J$ 可还原原解，故两个最大时间相同。于是 $\widetilde D_t=\{Jz:z\in D_t\}$，并且在这一对应下 $\widetilde g_t(Jz)=Jg_t(z)$。

</div>

<div data-mb-solution="loewner-01-next-coefficient-answer" data-mb-for="loewner-01-next-coefficient">

**练习 1.5 解。** 用无穷远处接近 1 的平方根分支展开，得到
$$
g_t(z)=z+\frac{2t}{z-c}+O(|z|^{-3}).
$$
而 $1/(z-c)=1/z+c/z^2+O(|z|^{-3})$。因此
$$
g_t(z)=z+\frac{2t}{z}+\frac{2tc}{z^2}+O(|z|^{-3}).
$$
若 $1/z,1/z^2$ 的系数分别为 $\alpha,\beta$，则 $t=\alpha/2$。由于 $t>0$，$\alpha>0$，故 $c=\beta/\alpha$。

</div>

## 第二章

<div data-mb-solution="loewner-02-scaled-future-answer" data-mb-for="loewner-02-scaled-future">

**练习 2.1 解。** 由布朗独立增量，$\widetilde U_1$ 和 $\widetilde U_2-\widetilde U_1$ 是独立的中心正态变量，各有方差 $2\cdot9/3^2=2$。所以 $\widetilde U_1,\widetilde U_2$ 的两个方差为 $2,4$，协方差为 $2$。这两个增量都在确定时刻 1 之后，联合独立于 $\mathcal F_1$。

先按式（2.1）把时间 1 的驱动移至原点，再把空间除以 3、时间加速 9 倍。新流为
$$
\widetilde g_s(z)=\frac{g_{1+9s}\bigl(g_1^{-1}(3z+U_1)\bigr)-U_1}{3},
$$
定义在满足 $3z+U_1\in g_1(D_{1+9s})$ 的点上。它的时间导数为 $2/(\widetilde g_s(z)-(U_{1+9s}-U_1)/3)$，初值为 $z$，验证了变换后的驱动。

</div>

<div data-mb-solution="loewner-02-logarithmic-scale-answer" data-mb-for="loewner-02-logarithmic-scale">

**练习 2.2 解。** $\kappa=4$ 时 $s_\kappa(r)=\log r$。对 $a=1,x=2,b=8$，式（2.3）给出
$$
\mathbb P(\tau_1<\tau_8)=\frac{\log8-\log2}{\log8-\log1}=\frac23,\qquad
\mathbb E(\tau_1\wedge\tau_8)\le\frac{64-4}{4+4}=\frac{15}{2}.
$$
将低端改为 $2^{-n}$，对整数 $n\ge0$ 得
$$
\mathbb P(\tau_{2^{-n}}<\tau_8)=\frac{2\log 2}{(n+3)\log 2}=\frac{2}{n+3}.
$$
这个概率随着低端下降而趋于零。

</div>

<div data-mb-solution="loewner-02-square-root-scale-answer" data-mb-for="loewner-02-square-root-scale">

**练习 2.3 解。** 此时 $\nu=1-4/8=1/2$，所以 $s_\kappa(r)=2(\sqrt r-1)$。先达低端的概率为
$$
\frac{s_\kappa(9)-s_\kappa(4)}{s_\kappa(9)-s_\kappa(1)}
=\frac{\sqrt9-\sqrt4}{\sqrt9-\sqrt1}=\frac12.
$$
低端降至零时，按定理 2.4 得 $\mathbb P(\zeta<\tau_9)=1-(4/9)^{1/2}=1/3$。

</div>

<div data-mb-solution="loewner-02-exit-time-exact-answer" data-mb-for="loewner-02-exit-time-exact">

**练习 2.4 解。** 记 $\tau=\tau_a\wedge\tau_b$。命题 2.3 的停止公式给出
$$
(\kappa+4)\mathbb E(t\wedge\tau)
=b^2-x^2-\mathbb E[b^2-R_{t\wedge\tau}^2]
=\mathbb E R_{t\wedge\tau}^2-x^2.
$$
当 $t\to\infty$，左侧按单调收敛取极限，右侧由 $a\le R_{t\wedge\tau}\le b$ 和 $\tau$ 几乎必然有限用有界收敛。记 $p=\mathbb P(\tau_a<\tau_b)$，则 $R_\tau$ 以概率 $p$ 为 $a$，以概率 $1-p$ 为 $b$，得
$$
\mathbb E\tau=\frac{a^2p+b^2(1-p)-x^2}{\kappa+4}.
$$
当 $\kappa=4,a=1,x=2,b=4$，低端概率为 $(\log4-\log2)/(\log4-\log1)=1/2$。所以 $\mathbb E\tau=((1+16)/2-4)/8=9/16$。

</div>

<div data-mb-solution="loewner-02-boundary-time-scaling-answer" data-mb-for="loewner-02-boundary-time-scaling">

**练习 2.5 解。** 令 $\widetilde R_s=R_{x^2s}/x$，定义到 $s<\zeta_x/x^2$。将式（2.2）的积分变量换为 $v=x^2u$，得到
$$
\widetilde R_s=1+\sqrt\kappa\,\frac{W_{x^2s}}x+
\int_0^s\frac2{\widetilde R_u}\,du.
$$
布朗缩放说明 $W_{x^2s}/x$ 是标准布朗运动。给定驱动时正解唯一，且把这个变换反过来便得到原方程的解。因此缩放后的最大正寿命正是 $\zeta_x/x^2$，它与初值 1 的正寿命 $\zeta_1$ 同分布。等价地，$\zeta_x$ 与 $x^2\zeta_1$ 同分布，乘以正数时保留 $+\infty$。

</div>
