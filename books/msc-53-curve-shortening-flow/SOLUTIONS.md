# 习题解答

## 第一章

<div data-mb-solution="ch01-reparametrization-solution" data-mb-for="ch01-reparametrization">

**1.1　重排时钟。** 微分同胚的局部提升有处处非零的导数，各个提升相差 $2\pi$ 的整数倍，所以其导数相容。令 $\epsilon=\operatorname{sgn}(\phi_u)$，它在连通的参数圆周上恒定。链式法则给出

$$
\begin{aligned}
\widetilde\gamma_u&=(\gamma_u\circ\phi)\phi_u,\\
\widetilde\gamma_{uu}&=(\gamma_{uu}\circ\phi)\phi_u^2+(\gamma_u\circ\phi)\phi_{uu}.
\end{aligned}
$$

因此 $\widetilde v=(v\circ\phi)|\phi_u|$，$\widetilde T=\epsilon(T\circ\phi)$，$\widetilde N=\epsilon(N\circ\phi)$。曲率分子乘以 $\phi_u^3$，因为第二行的最后一项与第一行平行。除以速度立方后，$\widetilde\kappa=\epsilon(\kappa\circ\phi)$，从而 $\widetilde\kappa\widetilde N=(\kappa N)\circ\phi$。积分 $\int_0^{2\pi}(v\circ\phi)|\phi_u|\,du$ 等于 $L$，因为微分同胚的提升严格单调，跨越恰好一个周期，绝对值在反向时抵消积分限的反转。

在给定圆的例子中，$\phi_u=-1-\tfrac12\cos u$ 处处为负，故 $\widetilde v=R(1+\tfrac12\cos u)$，$\widetilde\kappa=-1/R$。

</div>

<div data-mb-solution="ch01-zero-mean-stationarity-solution" data-mb-for="ch01-zero-mean-stationarity">

**1.2　限制平均法向速度。** 若 $\kappa=k$ 为常数，周长变分为 $-k\int\beta\,ds=0$。反过来，令 $\bar\kappa=L^{-1}\int\kappa\,ds$，选 $\beta=\kappa-\bar\kappa$。这是具有零积分的光滑速度，可用命题 1.2 后给出的法向变形实现。代入变分得到

$$
0=-\int\kappa(\kappa-\bar\kappa)\,ds=-\int(\kappa-\bar\kappa)^2\,ds.
$$

连续性推出 $\kappa=\bar\kappa$ 处处成立。

常曲率 $k$ 必非零。否则单位切向量恒定，走过整圈弧长后位移是 $LT$，无法闭合。令 $C=\gamma+N/k$，则 $\partial_s C=T-kT/k=0$，故 $C$ 是固定点且 $|\gamma-C|=1/|k|$。方程 $\partial_sT=kJT$ 给出 $T(s)$ 由 $T(0)$ 旋转 $ks$ 得到，所以 $N(s)$ 也旋转 $ks$。周期性要求 $kL=2\pi m$，其中 $m$ 是非零整数。半径向量 $\gamma-C=-N/k$ 因此扫过整个圆周，共遍历 $|m|$ 次。若 $\gamma$ 是嵌入，单射性迫使 $|m|=1$。

</div>

<div data-mb-solution="ch01-open-endpoint-terms-solution" data-mb-for="ch01-open-endpoint-terms">

**1.3　没有闭合的弧。** 局部等式 $v_t/v=\partial_s\alpha-\kappa\beta$ 仍成立。使用固定区间 $0\le u\le1$ 求导，再对第一项积分得到

$$
L'(t)=\alpha(1,t)-\alpha(0,t)-\int_{\Gamma(\cdot,t)}\kappa\beta\,ds.
$$

给定的直线弧有 $T=(1,0)$，$\kappa=0$，而 $\Gamma_t=(u,0)$，所以 $\alpha=u$，结果为 $L'(t)=1$。直接计算也给出 $|\Gamma_u|=1+t>0$、$L(t)=1+t$。长度变化全部来自终点的切向移动。

</div>

<div data-mb-solution="ch01-ellipse-stretch-solution" data-mb-for="ch01-ellipse-stretch">

**1.4　沿长轴拉伸椭圆。** 记 $t=0$ 的速度为 $v=(a^2\sin^2u+b^2\cos^2u)^{1/2}$。在 $t=0$ 对速度求导并在固定紧区间积分给出

$$
L'(0)=\int_0^{2\pi}\frac{a\sin^2u}{v}\,du.
$$

与此同时，$N=(-b\cos u,-a\sin u)/v$，所以 $\beta=(\cos u,0)\cdot N=-b\cos^2u/v$。由 $\kappa=ab/v^3$ 和 $ds=v\,du$ 得到另一表达式

$$
L'(0)=\int_0^{2\pi}\frac{ab^2\cos^2u}{v^3}\,du.
$$

第二种表达式的被积函数减去第一种，等于 $a(b^2\cos^4u-a^2\sin^4u)/v^3$。用 $v_u=(a^2-b^2)\sin u\cos u/v$ 求导，可得

$$
\partial_u\left(\frac{a\sin u\cos u}{v}\right)
=\frac{a(b^2\cos^4u-a^2\sin^4u)}{v^3}.
$$

周期函数的导数积分为零，两个计算因而一致。

</div>

<div data-mb-solution="ch01-polar-inflections-solution" data-mb-for="ch01-polar-inflections">

**1.5　第一次反弯在哪里出现。** 由 $r\ge1-\varepsilon>0$，曲线正则且嵌入。将 $x=\cos(2u)$ 代入曲率分子，利用 $r_u=-2\varepsilon\sin(2u)$ 和 $r_{uu}=-4\varepsilon x$ 得到

$$
r^2+2r_u^2-r r_{uu}=1+8\varepsilon^2+6\varepsilon x-3\varepsilon^2x^2.
$$

若 $\varepsilon>0$，右端关于 $x\in[-1,1]$ 的导数为 $6\varepsilon(1-\varepsilon x)>0$。最小值在 $x=-1$ 取得，等于 $(1-\varepsilon)(1-5\varepsilon)$。最大值在 $x=1$ 取得，等于 $(1+\varepsilon)(1+5\varepsilon)>0$。曲率的分母始终为正，故对 $0\le\varepsilon<1/5$ 曲率处处为正，其中 $\varepsilon=0$ 是单位圆。首次出现零点是在 $\varepsilon=1/5$，此时恰在 $u=\pi/2,3\pi/2$ 取零且其余处为正。对 $1/5<\varepsilon<1$，最小值为负、最大值为正，曲率既取正值又取负值。

</div>

## 第二章

<div data-mb-solution="ch02-moving-circle-solution" data-mb-for="ch02-moving-circle">

**2.1　旋转标签与移动圆心。** 令 $e=(\cos(u+\theta(t)),\sin(u+\theta(t)))$，则 $T=Je$，$N=-e$ 和 $\kappa=1/R$。速度为 $p'+R'e+R\theta'Je$。缩短流条件为

$$
-(p'\cdot e+R')=1/R\qquad\text{对每个 }u\text{ 成立。}
$$

对相反的 $e$ 分别写此式并相减，得到 $p'\cdot e=0$。$e$ 遍历单位圆，故 $p'=0$，再代入得 $R'=-1/R$。反过来这两条条件保证法向速度等于曲率，任意光滑 $\theta(t)$ 都允许。此时切向分量为 $\alpha=R\theta'$，即标签可以沿圆任意转动，圆心保持固定。

</div>

<div data-mb-solution="ch02-figure-eight-solution" data-mb-for="ch02-figure-eight">

**2.2　有向面积抵消。** 导数为 $(\cos u,2\cos 2u)$。若第一分量为零，第二分量是 $-2$，所以导数从不消失。在 $u=0$ 和 $u=\pi$ 都经过原点，两个速度分别为 $(1,2)$ 和 $(-1,2)$，行列式等于 $4$，由此给出横截自交。

记 $S(x,y)=(-x,y)$。有 $\gamma(u+\pi)=S\gamma(u)$，且两阶参数导数也按 $S$ 变换。因 $S$ 保持范数且 $\det S=-1$，$\det(\gamma,\gamma_u)$ 和 $\kappa v=\det(\gamma_u,\gamma_{uu})/v^2$ 均在移位 $\pi$ 后变号。把积分分为两个半周期，分别得到 $A=0$ 和 $\int\kappa\,ds=0$。因此 $m=0$。若有相应初值的光滑正则流，第二章的有向面积律给出它在整个给定时间区间内始终有 $A(t)=0$。

</div>

<div data-mb-solution="ch02-parabolic-scaling-solution" data-mb-for="ch02-parabolic-scaling">

**2.3　长度放大，时间怎样变。** 若原解定义在 $0\le t<\mathcal T$，新解的区间为 $0\le t<\lambda^2\mathcal T$。令 $\tau=t/\lambda^2$。因为 $\lambda>0$，在对应时间有 $v_\lambda=\lambda v$、$N_\lambda=N$ 和 $\kappa_\lambda=\lambda^{-1}\kappa$。最后一项可由行列式中的缩放因子 $\lambda^2$ 与分母中的 $\lambda^3$ 得到。时间微分给出 $(\Gamma_\lambda)_t=\lambda^{-1}\Gamma_t(u,\tau)$，所以新法向速度也是原来的 $\lambda^{-1}$ 倍，等于 $\kappa_\lambda$。

长度积分乘 $\lambda$，面积行列式乘 $\lambda^2$，而总曲率积分中的两个因子相消。所以

$$
L_\lambda(t)=\lambda L(\tau),\qquad A_\lambda(t)=\lambda^2 A(\tau),\qquad m_\lambda=m.
$$

</div>

<div data-mb-solution="ch02-translating-graph-solution" data-mb-for="ch02-translating-graph">

**2.4　随时间竖直平移的图像。** 图像方程化为 $g''/(1+(g')^2)=c$，即 $(\arctan g')'=c$。由 $g'(0)=0$，在整个含 $0$ 的连通区间上有 $\arctan g'=cx$。若 $c=0$，用 $g(0)=0$ 得 $g=0$，可定义在整个实轴上。若 $c\ne0$，反正切取值在 $(-\pi/2,\pi/2)$，所以必须有 $|cx|<\pi/2$。在此区间上对 $g'=\tan(cx)$ 积分并用 $g(0)=0$，得到

$$
f(x,t)=ct-\frac{1}{c}\log\bigl(\cos(cx)\bigr),\qquad |x|<\frac{\pi}{2|c|}.
$$

代入可验证该式在所示区间满足方程，并给出所有更小含零区间上的解。$\tan(cx)$ 在两端的绝对值都发散。当 $c>0$ 时左端趋于 $-\infty$、右端趋于 $+\infty$，当 $c<0$ 时符号交换。因而没有跨过端点的光滑图像延拓。

</div>

<div data-mb-solution="ch02-periodic-graph-mean-solution" data-mb-for="ch02-periodic-graph-mean">

**2.5　有周期的图像怎样衰减。** 由链式法则，方程可写为 $f_t=\partial_x(\arctan f_x)$。在固定区间 $[0,P]$ 积分，因 $f_x$ 周期，得到 $\bar f'(t)=0$。令 $E(t)=\tfrac12\int_0^P(f-\bar f)^2\,dx$。对时间求导并在同一固定区间分部积分，边界项因周期性相消，因而

$$
E'(t)=\int_0^P(f-\bar f)\partial_x(\arctan f_x)\,dx
=-\int_0^P f_x\arctan(f_x)\,dx\le0.
$$

对实数 $z$，$z\arctan z$ 非负且仅在 $z=0$ 时为零，故由连续性，$E'(t)=0$ 当且仅当该时刻的 $f$ 在空间上恒定。两个时刻的 $E$ 相等当且仅当整个中间时间段上都满足此条件。若某一时刻 $E=0$，非负性与单调性也保证其后每个仍有光滑解的时刻 $E=0$。

</div>
