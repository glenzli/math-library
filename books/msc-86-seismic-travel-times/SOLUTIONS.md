# 习题解答

下文的角度从界面法线量起，速度倒数为慢度。参数 $p$ 表示沿水平方向的有号慢度，$X$ 表示两个端点的水平位移。

## 第一章

<div data-mb-solution="one-layer-straight-travel-time-answer" data-mb-for="one-layer-straight-travel-time">

**1.1** 直线段长度为 $\sqrt{3^2+4^2}=5$，所以最短走时为 $5/2$。这一段的角度满足 $\sin\theta=4/5$，乘慢度 $1/2$ 得 $p=2/5$。

</div>

<div data-mb-solution="matched-slowness-in-two-slabs-answer" data-mb-for="matched-slowness-in-two-slabs">

**1.2** 用 $p=3$，第 1、2 层的法向慢度分别是 $\sqrt{25-9}=4$ 和 $\sqrt{10-9}=1$。两段水平位移为 $3\cdot3/4=9/4$ 与 $4\cdot3=12$，合为 $57/4$；所以界面交点为 $(9/4,3)$。由 (1.4)，两段走时为 $3\cdot25/4=75/4$ 与 $4\cdot10=40$，总走时 $235/4$。

</div>

<div data-mb-solution="travel-time-slope-and-convexity-answer" data-mb-for="travel-time-slope-and-convexity">

**1.3** 每项分别求导给

$$
X'(p)=\sum_j\frac{h_j s_j^2}{(s_j^2-p^2)^{3/2}},
\qquad
T'(p)=\sum_j\frac{p h_j s_j^2}{(s_j^2-p^2)^{3/2}}=pX'(p).
$$

由于 $X'(p)>0$，$p$ 可以写成 $X$ 的可微函数。链式法则给 $dT/dX=p$ 和 $d^2T/dX^2=1/X'(p)>0$，因此全局最短走时曲线严格凸。

</div>

<div data-mb-solution="no-transmission-above-critical-slowness-answer" data-mb-for="no-transmission-above-critical-slowness">

**1.4** 该入射方向的 $p=1\cdot(3/4)=3/4$，Snell 式要求 $\sin\theta_2=p/s_2=3/2$，超过 $1$。所以没有实数透射角。当 $\theta_2=\pi/2$，$p=s_2=1/2$，此时 $\sin\theta_1=1/2$，即 $\theta_1=\pi/6$。

</div>

<div data-mb-solution="layer-order-invariance-for-through-times-answer" data-mb-for="layer-order-invariance-for-through-times">

**1.5** (1.3) 的和由各对 $(h_j,s_j)$ 决定，交换整层只是交换求和次序。因此唯一的 $p$ 不变，(1.4) 的和也不变。§1.3 的例子中 $p=3$，交换后先穿厚度为 $2$、慢度为 $\sqrt{13}$ 的一层，其水平位移仍为 $2\cdot3/2=3$。新交点变为 $(3,2)$，总走时保持 $38$。

</div>

## 第二章

<div data-mb-solution="compute-feasible-and-first-arrival-offsets-answer" data-mb-for="compute-feasible-and-first-arrival-offsets">

**2.1** $D=\sqrt{25-16}=3$，所以 $X_{\mathrm g}=2\cdot3\cdot4/3=8$、$X_{\mathrm c}=2\cdot3\cdot3/(5-4)=18$。在 $X=6$ 头波不可行，直达最早，走时 $30$。在 $X=12$，头波可行，走时 $4\cdot12+18=66$，直达的 $60$ 更早。在 $X=20$，头波走时 $98$，比直达的 $100$ 早。

</div>

<div data-mb-solution="two-distinct-kinks-in-travel-time-answer" data-mb-for="two-distinct-kinks-in-travel-time">

**2.2** $X<X_{\mathrm g}$ 时，最优触界走时为 $2s_1\sqrt{h^2+(X/2)^2}$，导数为 $s_1(X/2)/\sqrt{h^2+(X/2)^2}$。当 $X$ 从左趋向 $X_{\mathrm g}=2u_c$，该值变成 $s_1u_c/\sqrt{h^2+u_c^2}=s_2$；右侧头波支的导数正是 $s_2$。而初至在 $X_{\mathrm c}$ 左侧取直达的斜率 $s_1$，右侧取头波的斜率 $s_2<s_1$。前一个位置是触界最优路径开始有界面段的地方，后一个位置才在初至曲线上形成折点。

</div>

<div data-mb-solution="recover-layer-depth-from-two-lines-answer" data-mb-for="recover-layer-depth-from-two-lines">

**2.3** 两段斜率给 $s_1=5,s_2=3$，故 $v_1=1/5,v_2=1/3$。长距截距为 $16$，而 $D=\sqrt{25-9}=4$，故 $h=16/(2\cdot4)=2$。两条直线相等时 $5X=3X+16$，所以切换距离为 $8$。

</div>

<div data-mb-solution="slow-lower-layer-counterexample-answer" data-mb-for="slow-lower-layer-counterexample">

**2.4** 任何路径的慢度都至少为 $2$，长度至少为两点的水平间隔 $X$，所以 $\mathcal T\ge2X$。直达路径取等。若下层段要平行界面，需 $p=s_2=3$，但上层的所有方向都满足 $|p|=|s_1\sin\theta_1|\le2$，故这样的下行接入段不存在。

</div>

<div data-mb-solution="short-offset-data-depth-nonuniqueness-answer" data-mb-for="short-offset-data-depth-nonuniqueness">

**2.5** $D=4$，所以 $X_{\mathrm c}=2hD/(5-3)=4h$。两个厚度分别给 $X_{\mathrm c}=8,12$，因此在 $0\le X\le6$ 上的初至都是 $5X$。直到 $X=8$ 两者仍相同；当 $8<X\le12$，薄层模型的初至为 $3X+16$，厚层模型仍为 $5X$（在 $X=12$ 两支恰好相等）。$X>12$ 后两者的初至都是头波，截距相差 $8$。

</div>

## 第三章

<div data-mb-solution="square-root-turning-point-regularity-answer" data-mb-for="square-root-turning-point-regularity">

**3.1** $s(z_p)=p$，由 Taylor 展开，

$$
s(z)^2-p^2
=(s(z)+p)(s(z)-p)\sim -2p s'(z_p)(z_p-z).
$$

因为 $-2p s'(z_p)>0$，$dx/dz$ 在下行半支受一个常数乘 $(z_p-z)^{-1/2}$ 描述。这个奇异阶数可积。由 $z_{xx}=s(z)s'(z)/p^2$，转向点的 $z_{xx}=s'(z_p)/p<0$，所以深度在那里取局部最大值。

</div>

<div data-mb-solution="linear-velocity-return-travel-time-answer" data-mb-for="linear-velocity-return-travel-time">

**3.2** $s(z)=1/(1+z)$，于是 $z_p=1/p-1$。用 $u=p(1+z)$ 将两项 (3.2) 化为

$$
X(p)=\frac2p\int_p^1\frac{u\,du}{\sqrt{1-u^2}}
=\frac{2\sqrt{1-p^2}}p,\qquad
T(p)=2\int_p^1\frac{du}{u\sqrt{1-u^2}}.
$$

后一个积分令 $u=1/\cosh y$，其无量纲被积式变成 $-dy$，故 $T(p)=2\operatorname{arcosh}(1/p)=2\log[(1+\sqrt{1-p^2})/p]$。当 $p=1/2$，转向深度为 $1$，$X=2\sqrt3$，$T=2\log(2+\sqrt3)$。

</div>

<div data-mb-solution="ray-branch-slope-from-explicit-travel-times-answer" data-mb-for="ray-branch-slope-from-explicit-travel-times">

**3.3** 对给定公式求导，

$$
X'(p)=-\frac{2}{p^2\sqrt{1-p^2}},\qquad
T'(p)=-\frac{2}{p\sqrt{1-p^2}}.
$$

所以 $dT/dX=T'(p)/X'(p)=p$。用练习 3.2 的 $X,T$，在 $p=1/2$ 得 $\tau=2\log(2+\sqrt3)-\sqrt3$。

</div>

<div data-mb-solution="abel-reconstruction-of-linear-speed-depth-answer" data-mb-for="abel-reconstruction-of-linear-speed-depth">

**3.4** 换元后，$\sqrt{1-q^2}=\sqrt{1-p^2}\cos\beta$，$\sqrt{q^2-p^2}=\sqrt{1-p^2}\sin\beta$，而 $dq=(1-p^2)\sin\beta\cos\beta\,d\beta/q$。所以

$$
z_p=\frac{2}{\pi}\int_0^{\pi/2}
\frac{(1-p^2)\cos^2\beta}{p^2+(1-p^2)\sin^2\beta}\,d\beta
=\frac{2}{\pi}\int_0^{\pi/2}
\left(\frac1{p^2+(1-p^2)\sin^2\beta}-1\right)d\beta .
$$

第一项以 $l=\tan\beta$ 代入，得到 $\int_0^\infty dl/(p^2+l^2)=\pi/(2p)$；第二项积分是 $\pi/2$。因此 $z_p=1/p-1$，即 $v(z)=1+z$。

</div>

<div data-mb-solution="folded-offset-branch-under-increasing-speed-answer" data-mb-for="folded-offset-branch-under-increasing-speed">

**3.5** 这里 $\eta(w)=1$，$b=1$，所以 $\tau(p)=2\int_{p^2}^1\sqrt{w-p^2}\,dw=\frac43(1-p^2)^{3/2}$。加上 $pX(p)$ 得

$$
T(p)=\frac43\sqrt{1-p^2}\,(1+2p^2).
$$

在 $p=3/5$ 和 $p=4/5$ 处，$\sqrt{1-p^2}$ 分别是 $4/5$ 和 $3/5$，两者的 $X$ 都是 $48/25$。走时依次为 $688/375$ 和 $684/375$，后者较早。两支都避开 $p=1/\sqrt2$ 的折返点，故 (3.5) 分别给斜率 $3/5$ 和 $4/5$。

</div>
