# 第三章　返回射线的慢度怎样反推出转向深度

如果速度不在某一条界面突然变快，而是随深度连续增加，一条射线可以在某个深度变成水平，再平滑地转回表面。其水平慢度决定它转向的深度。同一个地表偏移却可能对应不同的慢度和走时。下面先算每条已辨认的射线，再按慢度重排这些数据，证明一个可以逐步检验的 Abel 反演公式。

## 3.1　用水平慢度标记返回射线

沿用[第一章](01_layered_fermat_and_snell_slowness.md)的平面坐标。设 $s=1/v$ 在 $[0,H]$ 上二次连续可微，且 $s(z)>0,\ s'(z)<0$。写 $s_0=s(0)$、$s_H=s(H)$。研究以 $x$ 增加的方向传播、从表面下行再返回表面且只有一个转向点的射线。以 $x$ 为参数，走时积分的被积式是 $s(z)\sqrt{1+(dz/dx)^2}$。因为它不显含 $x$，Euler–Lagrange 方程给出常数

$$
p=\frac{s(z)}{\sqrt{1+(dz/dx)^2}}.
\tag{3.1}
$$

这就是 (1.2) 在连续介质中的水平慢度：下行时射线与向下法向的夹角满足 $\sin\theta=p/s(z)$。对于 $s_H<p<s_0$，有唯一深度 $z_p\in(0,H)$ 满足 $s(z_p)=p$。沿下行半段，

$$
\frac{dx}{dz}=\frac{p}{\sqrt{s(z)^2-p^2}},\qquad
\frac{dt}{dz}=\frac{s(z)^2}{\sqrt{s(z)^2-p^2}},
$$

这里 $t$ 表示累积走时。因为 $s'(z_p)<0$，分母在转向点按 $\sqrt{z_p-z}$ 消失，所以两项积分都有限。

在转向点也可以检查路径的延拓。记 $z_x=dz/dx$，Euler–Lagrange 方程为

$$
\frac{d}{dx}\!\left(\frac{s(z)z_x}{\sqrt{1+z_x^2}}\right)
=s'(z)\sqrt{1+z_x^2}.
$$

用 (3.1) 化简成 $z_{xx}=s(z)s'(z)/p^2$。当 $z=z_p,z_x=0$ 时，右边有限且为负。二阶方程从这个初值给出平滑的局部转向，且在转向横坐标左右由反射对称给出两半支。由此可用下行半支积分的两倍表示偏移与走时：

$$
X(p)=2p\int_0^{z_p}\frac{dz}{\sqrt{s(z)^2-p^2}},
\qquad
T(p)=2\int_0^{z_p}\frac{s(z)^2\,dz}{\sqrt{s(z)^2-p^2}}.
\tag{3.2}
$$

## 3.2　Abel 核叠加两次恰好给深度

**定理 3.1（平面层状 Herglotz–Wiechert 反演）。** 若返回射线的偏移按水平慢度给成 $X(q)$，则对任意 $p\in(s_H,s_0)$，

$$
z_p=\frac1\pi\int_p^{s_0}\frac{X(q)}{\sqrt{q^2-p^2}}\,dq .
\tag{3.3}
$$

因此，知道需要的整段 $p\le q<s_0$ 的返回分支数据，就确定了该 $p$ 的转向深度。逐点用 $v(z_p)=1/p$ 可恢复相应深度内的速度。

**证明。** 设 $Z(u)=s^{-1}(u)$，$g(u)=-Z'(u)>0$，并令 $b=s_0^2$、$y=p^2$。对 (3.2) 先以 $u=s(z)$ 换元，再令 $w=u^2$，得到

$$
\mathcal A(y)=\frac{X(\sqrt y)}{2\sqrt y}
=\int_y^b\frac{\eta(w)}{\sqrt{w-y}}\,dw,\qquad
\eta(w)=\frac{g(\sqrt w)}{2\sqrt w}.
\tag{3.4}
$$

对 $\mathcal A$ 再作用一次相同的积分核，交换非负积分的次序，

$$
\int_y^b\frac{\mathcal A(a)}{\sqrt{a-y}}\,da
=\int_y^b\eta(w)
\left(\int_y^w\frac{da}{\sqrt{(w-a)(a-y)}}\right)dw .
$$

内层令 $a=y+(w-y)\sin^2\beta$，即得 $2\int_0^{\pi/2}d\beta=\pi$。所以二次积分等于 $\pi\int_y^b\eta(w)\,dw=\pi Z(\sqrt y)$，后者用到 $Z(s_0)=0$。回到 $a=q^2$，分子里的 $2q$ 正好与 $\mathcal A$ 的分母抵消，得到 (3.3)。$\square$ [Nishida，层状介质走时反演](https://www.eri.u-tokyo.ac.jp/people/knishida/Lecture/Notes/Hadoron260325_Eng.pdf#page=208)

## 3.3　从走时分支读慢度，以及它的限度

定义约化走时 $\tau(p)=T(p)-pX(p)$。两项 (3.2) 相减得

$$
\tau(p)=2\int_0^{z_p}\sqrt{s(z)^2-p^2}\,dz
=2\int_y^b \sqrt{w-y}\,\eta(w)\,dw.
$$

用 $2\sqrt{w-y}=\int_y^w da/\sqrt{w-a}$，再交换积分，得到 $\tau(p)=\int_{p^2}^b\mathcal A(a)\,da$。于是 $\tau'(p)=-2p\,\mathcal A(p^2)=-X(p)$，不需要对转向点的奇异积分直接求导。式 (3.4) 还可以用 $w=y+l^2$ 写成 $2\int_0^{\sqrt{b-y}}\eta(y+l^2)\,dl$，因此在 $s_H<p<s_0$ 中 $X$ 可微。对 $T=\tau+pX$ 求导得 $T'(p)=pX'(p)$，从而在 $X'(p)\ne0$ 的局部分支上，

$$
\frac{dT}{dX}=p.
\tag{3.5}
$$

速度随深度严格递增保证 $p$ 对应唯一转向深度，但没有保证 $X(p)$ 全局一一对应。例如 $s(z)=\sqrt{1-z}$，$0\le z\le3/4$ 时，$\eta(w)=1$，因此 $\mathcal A(y)=2\sqrt{1-y}$，$X(p)=4p\sqrt{1-p^2}$。它在 $p=1/\sqrt2$ 处折回；$p=3/5$ 与 $4/5$ 给同一偏移 $48/25$，但两条射线的走时斜率不同。式 (3.3) 使用标记过的 $X(q)$ 数据。若数据只保留地表曲线的初至部分，缺失的分支或缺失的慢度区间不能用 (3.5) 从这一段初至自动补齐。

## 习题

<div data-mb-exercise="square-root-turning-point-regularity">

**3.1　转向点附近的两个导数。** 证明 $s(z)^2-p^2\sim-2p s'(z_p)(z_p-z)$，由此判断 $dx/dz$ 的奇异阶数。再算 $z_{xx}$ 在转向点上的值。

</div>

<div data-mb-exercise="linear-velocity-return-travel-time">

**3.2　线性速度的返回射线。** 取 $v(z)=1+z$（$0\le z\le2$）。对 $1/3<p<1$，用 $u=p(1+z)$ 换元求 $X(p),T(p)$，并在 $p=1/2$ 处求转向深度、偏移和走时。

</div>

<div data-mb-exercise="ray-branch-slope-from-explicit-travel-times">

**3.3　直接求一支走时斜率。** 用练习 3.2 的 $X(p),T(p)$ 求 $dT/dX$，并计算 $p=1/2$ 处的约化走时 $T-pX$。

</div>

<div data-mb-exercise="abel-reconstruction-of-linear-speed-depth">

**3.4　用 Abel 公式恢复一条已知剖面。** 给定 $X(q)=2\sqrt{1-q^2}/q$，$p\le q<1$。用 $q^2=p^2+(1-p^2)\sin^2\beta$ 代入 (3.3)，求 $z_p$，再恢复 $v(z)$。

</div>

<div data-mb-exercise="folded-offset-branch-under-increasing-speed">

**3.5　速度严格递增仍可有两个返回分支。** 对 §3.3 的 $s(z)=\sqrt{1-z}$，由约化走时求 $T(p)$。在相同偏移 $48/25$ 上比较 $p=3/5$ 和 $p=4/5$ 的走时，并写出两支各自的斜率。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
