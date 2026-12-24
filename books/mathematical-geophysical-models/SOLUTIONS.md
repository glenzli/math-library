# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 当 $c=-2$ 时，定理 1.2 给出 $u(x,t)=f(x+2t)$。题设因此等价于 $f(x+2)=x^2-1$ 对所有 $x$ 成立。令 $y=x+2$，它遍历整个实数轴，所以
$$
f(y)=(y-2)^2-1,\qquad u(x,t)=(x+2t-2)^2-1.
$$
所得 $f$ 为 $C^1$，由定理 1.2 确实给出所需的经典解。解不等式 $-1<x+2t-2<1$，得到负值区间 $(1-2t,3-2t)$。

当 $c=0$ 时，定理 1.2 给出 $u(x,t)=f(x)$。于是 $f(y)=y^2-1$，$u(x,t)=x^2-1$，负值区间在每个时刻都是 $(-1,1)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** $f$ 连续、非负，在 $[-1,1]$ 之外为零，因此满足命题 1.4 的条件。平移剖面仍非负，且全线总量为
$$
\int_{-1}^1 (1-|y|)\,dy=2\int_0^1(1-y)\,dy=1.
$$
固定任意 $t\ge0$。当 $-1<h<0$ 时，$u(ct+h,t)=1+h$；当 $0<h<1$ 时，$u(ct+h,t)=1-h$。又 $u(ct,t)=1$，所以在 $x=ct$ 处，左差商是 $1$，右差商是 $-1$。二者的极限不同，故 $u_x(ct,t)$ 不存在。

这个初值也不可能对应另一个具有定义 1.1 所要求的正则性的解。若那样的解存在，限制在 $t=0$ 上的函数 $x\mapsto u(x,0)=f(x)$ 必须在 $x=0$ 可导，但上述左右导数在 $t=0$ 时已经表明它不可导。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 记固定窗内总量为 $M(t)=\int_0^1 f(x-t)\,dx$。由命题 1.5，
$$
M'(t)=f(-t)-f(1-t).
$$
对 $0\le t\le1$，$f(-t)=f(t)$，且 $t$ 与 $1-t$ 都在 $[0,1]$ 内。因为 $f'(y)=-4y(1-y^2)<0$ 对 $0<y<1$ 成立，中值定理表明 $f$ 在 $[0,1]$ 上严格递减。因此 $t<1/2$ 时 $M'(t)>0$，$t=1/2$ 时 $M'(t)=0$，$1/2<t\le1$ 时 $M'(t)<0$。对 $1<t<2$，有 $f(-t)=0$、$f(1-t)>0$，仍有 $M'(t)<0$。当 $t\ge2$，整个窗口内都有 $x-t\le-1$，所以 $M(t)=0$。

由中值定理，$M$ 在 $[0,1/2]$ 上严格增加，在 $[1/2,2]$ 上严格减少，此后恒为零。唯一的最大值时刻为 $t=1/2$，最大值是
$$
M\!\left(\frac12\right)
=\int_{-1/2}^{1/2}(1-y^2)^2\,dy
=2\left[y-\frac{2y^3}{3}+\frac{y^5}{5}\right]_0^{1/2}
=\frac{203}{240}.
$$
随动窗由命题 1.5 保持初始总量 $\int_0^1 f(y)\,dy$。由偶性和例题 1.6 的积分计算，这个值为 $8/15$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 任取 $a\in\mathbb R$。因为这个固定窗的积分是时间的常数，它在 $t=0$ 的右导数为零。命题 1.5 允许连续的初值，并给出这个右导数为
$$
c\,[f(a)-f(a+\ell)]=0.
$$
由 $c\ne0$，得到 $f(a)=f(a+\ell)$。这对每个 $a$ 成立，反复应用就得到 $f(a)=f(a+n\ell)$，其中 $n$ 是任意非负整数。由于 $\ell>0$，可取足够大的 $n$，使 $a+n\ell$ 越过覆盖紧支撑的区间右端。于是 $f(a+n\ell)=0$，从而 $f(a)=0$。由于 $a$ 任意，$f\equiv0$。

若 $c=0$，则 $f(x-ct)=f(x)$ 本来就不随时间变化，任何非零的连续紧支撑初值都能满足各窗积分不变。若保留 $c\ne0$ 而去掉紧支撑，可取 $f(y)=1+\cos(2\pi y/\ell)$。这是非恒定的连续函数，且以 $\ell$ 为周期。每个窗的两端读数相等，命题 1.5 给出每个窗的积分导数为零。由中值定理，这些积分都不随时间变化。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 由 $X'(s)=2s$，函数 $X(s)-s^2$ 的导数为零，故它在 $[0,T]$ 上是常数。用终点条件确定这个常数，得到
$$
X(s)=x-T^2+s^2,\qquad 0\le s\le T.
$$
设 $u$ 是一个 $C^1$ 解。由链式法则 (1.2)，沿路径的读数在 $(0,T)$ 上的导数为 $u_t(X(s),s)+2s\,u_x(X(s),s)=0$。读数在 $[0,T]$ 上连续，因此由中值定理，
$$
u(x,T)=u(X(0),0)=f(x-T^2).
$$
任意终点都满足此式，$T=0$ 时它也与初值一致，所以解至多有一个。

反过来令 $u(x,t)=f(x-t^2)$。因为 $f$ 为 $C^1$，链式法则给出 $u_t=-2t f'(x-t^2)$ 和 $u_x=f'(x-t^2)$，偏导连续到 $t=0$，代入方程恰好抵消。又 $u(x,0)=f(x)$，所以这就是唯一的 $C^1$ 解。

直接替换速度会得到 $f(x-2t^2)$。取 $f(y)=y$ 时，这个候选函数的方程左端等于 $-4t+2t=-2t$，在 $t>0$ 时不为零。真正的位移是 $\int_0^t 2s\,ds=t^2$，不是终点速度乘以时间所得的 $2t^2$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 在正时刻，由定义 2.1 的正则性可用链式法则。在下式右端，所有 $u$ 的偏导均取在 $(y-ct,t)$：
$$
v_t=u_t-cu_x,\qquad v_y=u_x,\qquad v_{yy}=u_{xx}.
$$
因此式 (2.3) 给出 $v_t+2c v_y=\kappa v_{yy}$，并且 $v(y,0)=u(y,0)$。若 $c=0$，这就是热方程。

若 $c\ne 0$ 且 $v$ 也满足热方程，两式相减得 $v_y=0$。在每个正时刻，对任意两个空间位置使用中值定理，知 $v$ 不依赖 $y$。于是 $v_{yy}=0$，再由热方程得到 $v_t=0$，所以 $v$ 在正时刻也不依赖时间。由连续性，同一常数延伸到 $t=0$。代回 $u(x,t)=v(x+ct,t)$，可知 $u$ 在整个定义域上为常数。反之，若 $u$ 为常数，则 $v$ 也是常数，满足热方程。因此 $c\ne 0$ 时，误用的代换恰在 $u$ 为常数解时也给出热解。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 正时刻对周期等式 $u(x+L,t)=u(x,t)$ 关于 $x$ 求导，得到 $u_x(L,t)=u_x(0,t)$。又有 $u(L,t)=u(0,t)$，故式 (2.1) 给出 $J(L,t)=J(0,t)$。对 $[0,L]$ 用命题 2.2，有 $M'(t)=0$。$u$ 在 $[0,L]\times[0,t_0]$ 上连续，其中 $0<t_0<T$，因此一致连续，积分定义的 $M$ 也连续到 $t=0$。所以 $M(t)=M(0)$ 对所有时刻成立。

令 $q(x,t)=u(x,t)-M(t)$。在正时刻，$q_t=u_t$、$q_x=u_x$、$q_{xx}=u_{xx}$。由式 (2.3)、积分号下求导及分部积分，
$$
\begin{aligned}
L E'(t)
&=\int_0^L q(-c q_x+\kappa q_{xx})\,dx\\
&=\left[-\frac c2 q^2+\kappa q q_x\right]_0^L
  -\kappa\int_0^L q_x^2\,dx\\
&=-\kappa\int_0^L u_x(x,t)^2\,dx .
\end{aligned}
$$
边界项消失是因为 $q$ 和 $q_x$ 在两端各自相等。因此 $E'(t)=-\frac{\kappa}{L}\int_0^L u_x^2\,dx$。由于 $\kappa>0$ 且 $u_x$ 连续，积分为零当且仅当 $u_x$ 在整个周期上为零。由中值定理和周期性，这恰好是该时刻的全线剖面为常数的情形，其值等于 $M(0)$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 移动坐标不改变初值，所以 $w(y,0)=e^{-y^2/a}$。比较初值在 $y=0$ 的值以及指数中的 $y^2$ 系数，得到 $A(0)=1$、$B(0)=a$。对正时刻的试探函数求导：
$$
\frac{w_t}{w}=\frac{A'}{A}+\frac{B'}{B^2}y^2,\qquad
\frac{w_{yy}}{w}=-\frac2B+\frac4{B^2}y^2.
$$
由于 $w>0$，热方程等价于这两个表达式在乘上相应系数之后逐项相等，即
$$
B'=4\kappa,\qquad \frac{A'}{A}=-\frac{2\kappa}{B}.
$$
第一式给出 $B(t)=a+4\kappa t$。第二式给出 $(\log(A\sqrt B))'=0$，所以由初值 $A(t)=\sqrt{a/B(t)}$。这些函数为正，连续到初时刻，并满足刚导出的两个等式，故所得 $w$ 是热方程的经典解。由命题 2.3，
$$
u(x,t)=\sqrt{\frac{a}{a+4\kappa t}}\,
\exp\!\left(-\frac{(x-ct)^2}{a+4\kappa t}\right).
$$
指数在 $x=ct$ 时取最大值零，所以峰位为 $ct$，峰高为 $A(t)$。半峰高处满足 $(x-ct)^2=B(t)\log 2$。两点之间的距离是 $2\sqrt{(a+4\kappa t)\log 2}$，随时间增大。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 记 $\ell(t)=a-ct$、$r(t)=b-ct$。由命题 2.5 证明中的链式法则计算，$w_y(y,t)=u_x(y+ct,t)$。正时刻取内部的连续极限，等式在移动端点仍成立。因此零总通量条件是
$$
c w(\ell(t),t)-\kappa w_y(\ell(t),t)=0,\qquad
c w(r(t),t)-\kappa w_y(r(t),t)=0.
$$

设 $N(t)=\int_{\ell(t)}^{r(t)}w(y,t)\,dy$。先以 $y=x-ct$ 把积分写回固定区间，再对 $t$ 求导。题设的连续延拓保证可以在正时刻把导数移入积分。于是
$$
\begin{aligned}
N'(t)
&=\int_a^b (w_t-cw_y)(x-ct,t)\,dx\\
&=\int_{\ell(t)}^{r(t)}(\kappa w_{yy}-c w_y)(y,t)\,dy\\
&=\bigl[\kappa w_y(y,t)-c w(y,t)\bigr]_{\ell(t)}^{r(t)}.
\end{aligned}
$$
第二行用到了移动区域内部的热方程，第三行用到了偏导的连续延拓。零总通量使两端的贡献都为零，所以 $N$ 在正时刻恒定；由固定区间表示及 $u$ 的连续性，$N$ 也连续到初时刻。

如果只令两个移动端点的 $w_y$ 为零，同一个导数公式给出
$$
N'(t)=c\bigl(w(\ell(t),t)-w(r(t),t)\bigr).
$$
斜率为零只消去了扩散的贡献。在给定时刻，要使这个变化率也为零，还须 $c=0$ 或两端的值相同。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 用乘积求导法则展开平流扩散方程的左端：
$$
u_t+c u_x-\kappa u_{xx}
=e^{\alpha x+\beta t}
\left(v_t-\kappa v_{xx}
+(c-2\kappa\alpha)v_x
+(\beta+c\alpha-\kappa\alpha^2)v\right).
$$
要让括号内只剩 $v_t-\kappa v_{xx}$，须同时令 $v_x$ 和 $v$ 的系数为零。由 $\kappa>0$，得到
$$
\alpha=\frac{c}{2\kappa},\qquad \beta=-\frac{c^2}{4\kappa}.
$$
指数因子处处不为零，因此变换后的边值仍是 $v(0,t)=v(L,t)=0$，初值是 $v(x,0)=e^{-cx/(2\kappa)}f(x)$。乘或除以这个光滑因子都保留所需的连续性和内部偏导。

对于给定的 $f$，令 $k=\pi/L$，则 $v(x,0)=\sin(kx)$。取 $v(x,t)=e^{-\kappa k^2t}\sin(kx)$，有 $v_t=-\kappa k^2v=\kappa v_{xx}$，在两端为零，初值也正确。因此
$$
u(x,t)=e^{cx/(2\kappa)}
       e^{-(\kappa k^2+c^2/(4\kappa))t}\sin(kx).
$$
上面的展开式验证了内部方程；正弦因子给出两个零端点值，令 $t=0$ 就得到指定的 $f$。该公式连续到端点和初时刻，内部偏导连续，因而满足经典解的要求。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 解 $X_t'=-2X_t$，得到 $X_t(a)=e^{-2t}a$，故 $J_t=e^{-2t}$。由式 (3.5)，
$$
u(x,t)=f(e^{2t}x),\qquad \rho(x,t)=e^{2t}f(e^{2t}x).
$$
初值在 $(-1,1)$ 内严格为正、在别处为零，且在 $x=0$ 取最大值 $1$；两种解的支撑都是 $[-e^{-2t},e^{-2t}]$，峰值分别为 $1$ 和 $e^{2t}$。初值的积分为
$$
\int_{-1}^1(1-2a^2+a^4)\,da
=2(1-2/3+1/5)=16/15.
$$
换元 $a=e^{2t}x$ 给出 $\int_{\mathbb R}u(x,t)\,dx=16e^{-2t}/15$；对 $\rho$，值乘上的 $e^{2t}$ 与换元的因子抵消，故 $\int_{\mathbb R}\rho(x,t)\,dx=16/15$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 这里 $X_t(a)=(a_1+\gamma ta_2,a_2)$、$J_t=1$，密度恒为 $1$，所以随动区域的总质量是 $1$。以标签 $a$ 积分，质心是
$$
\int_0^1\!\int_0^1 (a_1+\gamma ta_2,a_2)\,da_1\,da_2
=\bigl((1+\gamma t)/2,\ 1/2\bigr).
$$
第一坐标减去其均值后等于 $(a_1-1/2)+\gamma t(a_2-1/2)$。平方展开后，混合项积分等于两个零均值积分的乘积，为零。由于 $\int_0^1(a_j-1/2)^2\,da_j=1/12$ 对两个坐标都成立，方差为 $(1+\gamma^2t^2)/12$。面积守恒并不固定任一坐标的方差。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 积分两条可分离的标量 ODE，得
$$
X_t(a)=(e^{\sin t}a_1,e^{-\sin t}a_2).
$$
代入 $a_1^2+a_2^2\le1$，像为椭圆 $e^{-2\sin t}x_1^2+e^{2\sin t}x_2^2\le1$，半轴长度分别为 $e^{\sin t}$、$e^{-\sin t}$。行列式是两者之积 $1$，故面积始终为 $\pi$。在给定区间内，两个半轴都为 $1$ 当且仅当 $\sin t=0$，即 $t=0,\pi$。在 $t=\pi/2$，两个半轴为 $e,e^{-1}$，比是 $e^2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 式 (3.5) 和 $J_t>0$ 说明 $r$ 保持严格正值。两条连续性方程给出 $D_t\rho=-\rho\operatorname{div}v$、$D_tr=-r\operatorname{div}v$。商法则的两个散度项抵消，所以 $D_t(\rho/r)=0$。因此 $c(X_t(a),t)=c(a,0)$，而 $r(X_t(a),t)J_t(a)=r(a,0)$。换元后，
$$
\int_{X_t(E)}\Phi(c(x,t))r(x,t)\,dx
=\int_E\Phi(c(a,0))r(a,0)\,da.
$$
即使 $\Phi$ 只是连续的，积分也有限，因为有关函数在轨迹落入的紧集上有界；没有对 $\Phi$ 求导。

具体速度下，$J_t=e^t$，$X_t^{-1}(x)=(e^{-2t}x_1,e^tx_2)$。故
$$
r(x,t)=e^{-t},\qquad
\rho(x,t)=e^{-t}\bigl(2+\sin(e^{-2t}x_1)\bigr),\qquad
c(x,t)=2+\sin(e^{-2t}x_1).
$$

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 由 $\int_0^t(1-2s)\,ds=t-t^2$，
$$
X_t(a)=e^{t-t^2}a,\qquad J_t=e^{t-t^2}.
$$
$t=1$ 时 $X_1$ 是恒等映射，每段长度都恢复了；但 $(0,1)$ 内 $J_t>1$，而散度 $1-2t$ 并不恒为零。末时刻的累计散度为零，不等于每个时刻散度都为零。

反过来，设命题 3.2 的全部假设成立，且每个有界开球每次都等体积。固定任意时刻 $t$，对每个这样的开球 $E$ 有 $\int_E(J_t-1)\,da=0$。若连续函数 $J_t-1$ 在一点非零，就可在该点周围取一个小球，使函数同号且离零有正下界，积分不可能为零。故 $J_t(a)=1$ 对所有 $a,t$ 成立。对时间求导，再用散度公式与 $X_t$ 的满射性，得 $\operatorname{div}v=0$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 式 (4.4) 的水平、垂直波数分别为 $2$、$3-2t$，因此 $t=1$ 时是 $(2,1)$。此时
$$
H_{2,3}(1)=(4+9)-6+4/3=25/3,
$$
振幅为 $e^{-5/6}$。垂直波数首次为零的时刻是 $t=3/2$。不剪切时的累计量是 $13t$，剪切时与它之差为
$$
-6t^2+4t^3/3=t^2\bigl(-6+4t/3\bigr).
$$
指数函数单射且 $\kappa>0$，故除 $t=0$ 外的首次相等时刻为 $t=9/2$。在此前的正时刻，剪切的累计量更小、振幅反而更大；在此后的时刻次序反过来。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 记 $B=b+\kappa t$，右侧所给解为 $u=\sqrt{b/B}\,e^{-y^2/(4B)}$。它不依赖 $x$，故平流项和 $u_{xx}$ 都为零。直接求导，
$$
u_t=\kappa u\left(-\frac1{2B}+\frac{y^2}{4B^2}\right),
\qquad
u_{yy}=u\left(-\frac1{2B}+\frac{y^2}{4B^2}\right).
$$
它满足热方程，且 $B(0)=b$ 给出初值。平方范数是
$$
\|u(t)\|_2^2
=\frac{b}{B}\int_{\mathbb R}e^{-y^2/(2B)}\,dy
=\frac{b}{\sqrt B}\int_{\mathbb R}e^{-z^2/2}\,dz .
$$
后一式以 $y=\sqrt B z$ 换元，有限的高斯积分常数在范数比中消去。因此范数比为 $(b/(b+\kappa t))^{1/4}$。固定 $t>0$ 令 $b\to\infty$，比值趋于 $1$；任何统一因子若严格小于 $1$，都会被足够宽的初始高斯热纹超过。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 在 $|k|\ge m$ 上，式 (4.7) 的最小值为
$$
M=m^2 t+\gamma^2 m^2 t^3/12 ,
$$
在 $k=\pm m$、$\ell=\gamma kt/2$ 处取得。由式 (4.6) 和 Plancherel，上界是 $e^{-\kappa M}$。虽然单个 $\ell$ 的集合测度为零，但可把初值集中到它附近。取实的偶函数 $\chi\in C_c^\infty((-1,1))$，满足 $\int|\chi|^2=1$。给定 $\delta>0$，只保留 $k=\pm m$ 两条线，令
$$
\widehat u_{0,\delta}(k,\ell)
=\frac{1}{\sqrt{2\delta}}\,
 \chi\!\left(\frac{\ell-\gamma kt/2}{\delta}\right),\qquad k=\pm m.
$$
其它系数取零。$\widehat u_{0,\delta}(-k,-\ell)=\overline{\widehat u_{0,\delta}(k,\ell)}$，所以逆变换实值。换元可知初始范数正好为 $1$。每个非零系数的支撑内都有 $H_{k,\ell}(t)\le M+t\delta^2$，故时刻 $t$ 的范数介于 $e^{-\kappa(M+t\delta^2)}$ 和 $e^{-\kappa M}$ 之间。令 $\delta\downarrow0$，下界趋于上界，于是该常数已经最佳。这里的近最优初值可以依赖选定的读数时刻。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 固定初始纵坐标 $\eta$，它在整段时间不变，而水平位移为 $\eta\int_0^t(1-2s)\,ds=\eta(t-t^2)$。设 $G(t)=t-t^2$，于是 $X_t(\xi,\eta)=(\xi+G(t)\eta,\eta)$，在 $t=1$ 恢复恒等。在 (4.2)–(4.3) 的链式法则中，$G'(t)=1-2t$ 正好消去平流项，空间导数项用 $\gamma t$ 改为 $G(t)$。移动坐标中的单模态解为
$$
w(\xi,\eta,t)=\exp\!\left(-\kappa\int_0^t(1+G(s)^2)\,ds\right)\cos\xi .
$$
因为 $\int_0^1(s-s^2)^2\,ds=1/3-1/2+1/5=1/30$，变回原坐标得到 $u(x,y,1)=e^{-31\kappa/30}\cos x$。不剪切给出 $e^{-\kappa}\cos x$，两者差了额外的振幅因子 $e^{-\kappa/30}<1$。末时刻位移归零，扩散所累积的损失并不归零。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 式 (4.4) 取 $k=1,\ell=0,\gamma=1$，有 $u=e^{-\kappa(t+t^3/3)}\cos(x-ty)$，所以
$$
\nabla u=e^{-\kappa(t+t^3/3)}\sin(x-ty)(-1,t).
$$
在任意给定的 $y$，沿周期坐标都可以选到 $|\sin(x-ty)|=1$；故最大梯度长度为 $\sqrt{1+t^2}e^{-\kappa(t+t^3/3)}$。初始值为 $1$，时刻 $1$ 为 $\sqrt2 e^{-4\kappa/3}$，严格大于 $1$ 当且仅当 $0<\kappa<(3/8)\log2$。振幅却为 $e^{-4\kappa/3}<1$。振幅度量冷热相差多少，梯度还受条带之间距离的影响。这条无限平面波本身不在柱面 $L^2$ 中，不能直接代入能量等式 (4.8)。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 因 $H$ 是常数，代入并除以 $\epsilon$ 后得到
$$
W_t+fJW+\epsilon(W\cdot\nabla)W=-g\nabla\eta,\qquad
\eta_t+H\operatorname{div}W+\epsilon\operatorname{div}(\eta W)=0.
$$
舍去的是 $\epsilon(W\cdot\nabla)W$ 和 $\epsilon\operatorname{div}(\eta W)$。例如在一个固定时间窗和区域内，若 $\eta,W$ 及其一阶空间导数都由与 $\epsilon$ 无关的常数统一有界，两项便逐点一致为 $O(\epsilon)$，从而给出未知量为 $(W,\eta)$ 的一次模型。这个代数计算确定线性项，不自动给出非线性解与线性解的长时间接近误差。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 空间均匀时所有空间导数均为零，故 $\eta(t)=h_0$，$u'=fv$、$v'=-fu$。解是
$$
u(t)=u_0\cos(ft)+v_0\sin(ft),\qquad
v(t)=v_0\cos(ft)-u_0\sin(ft).
$$
两者平方相加等于 $u_0^2+v_0^2$。$f\ne0$ 时 (5.3) 的静止部分为 $U_{\rm b}=0,\eta_{\rm b}=h_0$，剩下整个旋转的均匀速度是位涡为零的波部分。这里没有水平水面坡度，速度仍因旋转项改变朝向。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 记 $\Omega^2=f^2+c^2k^2$、$b=f^2/\Omega^2$。由 (5.3)，平衡高度为 $b\eta_0$，波高度起于 $(1-b)\eta_0$，且初始高度时间导数为零（总速度初始为零，平衡部分无时间导数）。由 $\eta_{tt}=c^2\Delta\eta-Hf\zeta$ 和波部分的 $\zeta_{\rm w}=f\eta_{\rm w}/H$，可知波高度随单一余弦频率 $\Omega$ 振荡。因此
$$
\eta(t,x,y)=\eta_0(x,y)\bigl[b+(1-b)\cos(\Omega t)\bigr].
$$
平衡高度振幅比例为 $b$。初始能量只有势能 $g\int\eta_0^2/2$。平衡速度 $U_{\rm b}=(g/f)J\nabla(b\eta_0)$，有 $\int|\nabla\eta_0|^2=k^2\int\eta_0^2$，故平衡能量比例是
$$
b^2\left(1+\frac{gH k^2}{f^2}\right)=b.
$$
这次相同的比例来自平衡速度的动能与高度项配合；只看平衡势能，则比例是 $b^2$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 取
$$
U_{\mathrm b}=\frac gf J\nabla\eta_0,\qquad
U_{\mathrm w}=-\frac{f}{H|\xi|^2}J\nabla\eta_0.
$$
两者都只用与 $\eta_0$ 相同的波数，且散度为零。前一个满足 $fJU_{\mathrm b}=-g\nabla\eta_0$，所以为平衡初态；其旋度是 $(g/f)\Delta\eta_0=-(g/f)|\xi|^2\eta_0$。后一个的旋度是 $-f\Delta\eta_0/(H|\xi|^2)=f\eta_0/H$，正好使 $q_{\rm w}=0$，于是高度非零却没有平衡部分。两者共同说明，高度相同并不能单独决定哪个部分会平衡而不动。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** $J\nabla\cos x=(0,-\sin x)$，所以两个初始速度都散度为零，$\eta_t=-H\operatorname{div}U$ 都给初始 $\eta_t=0$。但 $\operatorname{div}(JU)=-\zeta$，从动量方程再求一次导数得到 $\eta_{tt}=gH\Delta\eta-Hf\zeta$。第一个初值的初始 $\zeta=0$，故 $\eta_{tt}(0)=0$；第二个的 $\zeta=\partial_x(-\sin x)=-\cos x$，故 $\eta_{tt}(0)=Hf\cos x$。初始散度看不见后一项旋转速度的涡量；旋转耦合会在后续时间把它送进高度的演化。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 在 $(2,1)$，分母 $D=4+1+1=6$。式 (6.3) 给 $\omega=-\beta/3$，固定 $y$ 的横向相速是 $\omega/k=-\beta/6$；式 (6.5) 给
$$
v_{\mathrm g}=\left(\frac{\beta}{18},\frac{\beta}{9}\right).
$$
因此条纹过固定纬线时沿 $x$ 向西，窄波包沿 $x$ 则向东。一般 $\beta>0$ 时，由式 (6.5) 知横向群速度在 $k^2=\ell^2+a$ 时为零；若要求是该周期域上的波数，还要令 $(k,\ell)\in(2\pi/L)\mathbb Z^2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 对 $f(y)JU=(-fv,fu)$ 取旋度得到 $f(y)(\partial_xu+\partial_yv)+f'(y)v$。故 $\zeta_t+f(y)\operatorname{div}U+f'(y)v=0$。由 $\eta_t=-H\operatorname{div}U$，消去散度得到
$$
\left(\zeta-\frac{f(y)}H\eta\right)_t+f'(y)v=0 .
$$
当 $f(y)=f_0+\beta y$，原括号的时间导数比常值括号的时间导数多了 $-(\beta y/H)\eta_t$。用常值诊断替换就是丢弃这项，并不是它在变系数方程中精确为零。$\beta v$ 却来自旋度中的 $f'$，它在慢模型中作为驱动项保留。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 对 $(k,0)$，令 $\omega_k=-\beta k/(k^2+a)$；对 $(0,\ell)$，频率为零。因此
$$
\begin{aligned}
\psi(t,x,y)&=A\cos(kx-\omega_k t)+B\cos(\ell y),\\
q(t,x,y)&=-(k^2+a)A\cos(kx-\omega_k t)-(\ell^2+a)B\cos(\ell y).
\end{aligned}
$$
第二支只沿南北变化，$\partial_x$ 看不见它，因此不传播。第一支的横向相速为 $\omega_k/k=-\beta/(k^2+a)$，在 $\beta>0$ 时向西，无论波数 $k$ 取正还是取负。若其中一支的振幅为零，当然没有那一支可供观察。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 对波数 $\xi$，记 $D_\xi=|\xi|^2+a$。由周期指数的正交性（两个式子有共同的归一化体积因子）得
$$
\frac{Z}{E_{\mathrm{bal}}}
=\frac{\sum_\xi D_\xi^2|\widehat\psi(\xi)|^2}
       {\sum_\xi D_\xi|\widehat\psi(\xi)|^2}.
$$
因初值非零且 $D_\xi>0$，分母为正。这是以 $D_\xi|\widehat\psi(\xi)|^2$ 为权的 $D_\xi$ 平均，故在 $a+m^2$ 与 $a+M^2$ 之间。要取左端等号，每个非零系数都必须位于 $|\xi|=m$ 的圆上；右端则都须位于 $|\xi|=M$ 的圆上（若对应的圆无允许波数，则这个等号无法达到）。一般多个不同模长的波数都出现，结果减去 $a$ 是多个波数平方的加权平均，不等同于选中了某个单独模式。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 记 $\omega_1=\omega(k,0)$、$\omega_2=\omega(k+\delta,0)$。两式相加得到
$$
2e^{i[(k+\delta/2)x-(\omega_1+\omega_2)t/2]}
\cos\left(\frac{\delta x-(\omega_2-\omega_1)t}{2}\right).
$$
包住快条纹的拍频因子以 $(\omega_2-\omega_1)/\delta$ 的速度移动。由 $\omega(k',0)=-\beta k'/(1+(k')^2)$，差商为
$$
\frac{\beta[k(k+\delta)-1]}{(1+k^2)(1+(k+\delta)^2)}.
$$
在 $k=2,\delta>0,\beta>0$ 时分子为正，故拍频向东。令 $\delta\downarrow0$ 得 $3\beta/25$，正是 (6.5) 在 $(2,0)$ 的横向群速度。每个载波自己的相速仍为负。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** $m=j\pi/H=4$，故 $\omega=2\sqrt{3^2/(3^2+4^2)}=6/5$。记 $\Theta=3x-(6/5)t$，由 (7.6) 得
$$
u=\tfrac{4i}{3}\cos(4z)e^{i\Theta},\qquad
p=\tfrac{8i}{15}\cos(4z)e^{i\Theta},\qquad
b=-\tfrac{10i}{3}\sin(4z)e^{i\Theta}.
$$
在上下边界 $w=0$。再核对竖直动量：$-p_z+b=[(32i/15)-(10i/3)]\sin(4z)e^{i\Theta}=-(6i/5)w=w_t$，所以不仅满足了消元后的方程，也满足原系统。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** $Q=5$，由 (7.7) 得 $\mathbf c_g=(16N/125,-12N/125)$。与 $(3,4)$ 内积为 $(48N-48N)/125=0$。原来 $m>0$，相速度竖直分量 $\omega m/Q^2$ 为正，群速度竖直分量为负；改为 $m<0$，两者竖直分量都反号，水平分量则不变。反号不能靠只看 $\omega$ 判断，因为色散值本身只依赖 $m^2$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 水团自身密度是 $\rho_*-az_0$，新位置背景密度是 $\rho_*-a(z_0+\xi)$，故密度差等于 $a\xi$。浮力加速度 $b=-ga\xi/\rho_*$，与 $\xi$ 反向。因此 $N^2=ga/\rho_*>0$。向上改变位置读到的是较轻的背景水，而不是说水团在移动中自身密度已经变轻了。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 对水平不变的模式，不可压给 $w_z=0$，结合顶底条件即 $w=0$。此时 $p_x=0$ 故 $u_t=0$，且 $b_t=0$；竖直动量变为 $p_z=b$，压强梯度静态平衡浮力。若 $k\ne0$ 且时间不变，先由 $b_t=-N^2w$ 得 $w=0$，再由不可压 $iku+w_z=0$ 得 $u=0$。水平动量给 $ikp=0$，即该模态压强为零；竖直动量随即给 $b=0$。这里直接用原方程，未对零频率除法。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 记 $Q=\sqrt{k^2+m^2}$，不含公共指数的复振幅分别为 $W,\ U=-mW/k,\ P=-\omega mW/k^2,\ B=-iN^2W/\omega$。对两项共频的实波，一周期乘积平均为两复振幅共轭内积实部的一半。故
$$
\overline{\mathcal E}
=\frac{|W|^2}{4}\left(1+\frac{m^2}{k^2}+\frac{N^2}{\omega^2}\right)
=\frac{|W|^2Q^2}{2k^2},
$$
其中用到 $\omega^2=N^2k^2/Q^2$。通量为
$$
\overline{(pu,pw)}
=\frac{|W|^2}{2}\left(\frac{\omega m^2}{k^3},-\frac{\omega m}{k^2}\right)
=\overline{\mathcal E}\,\frac N{Q^3}(m^2,-km).
$$
右端正是 (7.7) 的群速度乘平均能量。这一计算用的是单一行波而非有限层内的竖直站波。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 两层等深时，(8.4) 成为 $c_\pm^2=gH(1\pm\sqrt r)$。取 $r=1/4$，得快波 $c_+^2=3gH/2$，慢波 $c_-^2=gH/2$，并且 $h_2/h_1$ 分别为 $1/2,-1/2$。令 $h_1$ 幅值为 $1$，快波有 $(\eta,\zeta)=(3/2,1/2)$，慢波有 $(\eta,\zeta)=(1/2,-1/2)$。两者的水面虽然都向上，但慢波的界面与水面反相。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** $\gamma=0.02$，故 $g'=0.196$，$H_\Sigma=200$，
$$
c_{\mathrm{lid}}^2=0.196\frac{50\cdot150}{200}=7.35,
\qquad
\epsilon=\frac{4(0.02)(50)(150)}{200^2}=0.015 .
$$
式 (8.6) 给 $7.35\le c_-^2\le 7.35(1+0.015)=7.46025$。若想取更紧的值，也可把该 $\epsilon$ 代进第一个比值式，避免从两个相近的根式数值相减。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 特征向量的第一行给 $h_2=(s-1)h_1$，所以 $\eta=s h_1$ 与 $\zeta=(s-1)h_1$，两者之比为 $s/(s-1)$。当 $0<s<1$ 时此比为负。固定层厚令 $\gamma\to0^+$，由 (8.5)–(8.6) 得 $c_-^2\to0$，故 $s\to0$、$\eta/\zeta\to0$。这说的是相对界面振幅，不能解释成流速或压力扰动都恒为零。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 刚盖使 $(h_1+h_2)_t=0$，故 $H_1(u_1)_x+H_2(u_2)_x=0$ 始终成立。若误令 $q_x=0$，则从 $u_1$ 的初值零得到 $u_1\equiv0$，于是要求 $(u_2)_x=0$；但下层加速度 $-g'\zeta_x$ 在 $\zeta_x$ 非常数时会使 $(u_2)_x$ 改变，矛盾。正确做法是对厚度约束求时间导数，再代动量式：
$$
0=H_1(u_1)_{xt}+H_2(u_2)_{xt}
=-H_\Sigma q_{xx}-H_2g'\zeta_{xx}.
$$
因此 $q_{xx}=-(H_2/H_\Sigma)g'\zeta_{xx}$。上盖压力一般不是空间常数，正是它使两层的水平输运符合固定总厚度的条件。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 直接乘得 $DK=g\begin{pmatrix}r&r\\r&1\end{pmatrix}$，它对称，且对于非零 $(a,b)$ 的二次型是 $g[r(a+b)^2+(1-r)b^2]>0$。由对称性，
$$
c_-^2 v_+^{\mathsf T}D v_-=v_+^{\mathsf T}DKv_-
=(Kv_+)^{\mathsf T}Dv_-=c_+^2 v_+^{\mathsf T}Dv_- .
$$
根不同，故中间的内积只能为零。普通内积下 $K$ 一般不对称，例如 $H_1\ne rH_2$ 时两条非对角项不同；两个线性无关的特征向量不能仅凭根不同就在普通内积下断言正交。矩阵 $D$ 给的是另一个正的内积。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 从 $gH=16$ 得 $c=4$，而 $f>0$ 使传播速度为 $+4$。振幅尺度 $L=4/0.2=20$，故 $y=20$ 时，振幅为岸上的 $e^{-1}$，而能量密度为岸上的 $e^{-2}$。两个比例不同，因为能量是振幅的平方。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 模态方程不变，仍给 $A'/A=-fk/\omega$，$(\omega/k)^2=c^2$。当 $y<0$ 向负无穷走时，指数衰减要求 $A'/A>0$，所以 $fk/\omega<0$，也就是 $\omega/k=-\operatorname{sgn}(f)c$。此时 $A(y)=A(0)e^{y/L}$，$L=c/|f|$。改变的是从岸上往海域去的方向，不是物理旋转参数。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 把 $\omega/k=-c$、$f>0$ 代入 $A'=-(fk/\omega)A$，得到 $A'=fA/c$，故 $A(y)=A(0)e^{fy/c}$。除非 $A(0)=0$，它随 $y\to\infty$ 增长而非衰减；因此不属于所找的陷岸模态。证明一直用了 $v=0$ 的特殊形状，既不分类有横岸速度的波，也不是对整个海域所有扰动的传播方向定理。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 写 $a=A_0 b$，其中 $b\in L^2(\mathbb R)$ 是固定非零形状。由（9.3）积分得 $E=(gc/(2f))A_0^2\|b\|_2^2$。所以固定 $A_0\ne0$ 时总能量为 $f^{-1}$ 阶：旋转越弱，能量铺展得越广。若总能量固定为正数，正好要求 $|A_0|$ 与 $\sqrt f$ 成正比。不能既保持非零岸上振幅又保持有限不变的总能量。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 能量密度是 $gA^2 e^{-2y/L}\cos^2(kx-\omega t)$。沿 $y$ 积分给 $L/2$，沿一个空间周期 $[0,\ell]$ 对余弦平方积分给 $\ell/2$，故 $E=gA^2L\ell/4$。沿岸通量密度等于 $\sigma c$ 倍能量密度；对某个固定 $x$ 沿 $y$ 积分再取时间平均，余弦平方平均为 $1/2$，故截面的平均通量为 $\sigma c\,gA^2L/4$。负号若出现，表示沿 $-x$ 的传输，而非负能量。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**10.1** 当 $H_1=H_2=H$ 时，式（8.4）为 $c_\pm^2=gH(1\pm\sqrt r)$。因此 $c_+^2=3gH/2,\ c_-^2=gH/2$，$L_+/L_-=c_+/c_-=\sqrt3$。厚度比 $h_2/h_1=c_\pm^2/(gH)-1$ 分别为 $+1/2,-1/2$。首层厚度设为 $1$，快波的水面和界面幅值是 $3/2,1/2$，慢波是 $1/2,-1/2$。符号反相发生在不同层，而不是两支沿岸传播方向。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**10.2** 由第八章平方速度的迹和行列式，$c_+^2+c_-^2=g(H_1+H_2)$ 而 $c_+^2c_-^2=g^2H_1H_2(1-r)$。于是
$$
s_+s_-=\frac{H_2}{H_1}(1-r)-\frac{H_1+H_2}{H_1}+1
=-\frac{rH_2}{H_1}.
$$
因此 $e_+^{\mathsf T}We_-=\rho_1/H_1+(\rho_2/H_2)s_+s_-=(\rho_1-r\rho_2)/H_1=0$。这是按物理权重的正交，在欧氏点积中不必为零。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**10.3** 在 $W$-归一的坐标中，若岸上的幅值绝对值同为 $A\ne0$，每支截面能量为 $c_\nu^2 L_\nu A^2/2=c_\nu^3A^2/(2|f|)$。快比慢为 $(c_+/c_-)^3$。该支能量密度相对岸上是 $e^{-2y/L_\nu}$，所以到 $e^{-1}$ 的距离是 $L_\nu/2$，不是振幅的指数距离 $L_\nu$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**10.4** 令 $\gamma=1-r\to0^+$，第八章的慢根等于
$$
c_-^2=\frac{2g\gamma H_1H_2}{H_1+H_2+\sqrt{(H_1+H_2)^2-4\gamma H_1H_2}}
\sim \frac{g\gamma H_1H_2}{H_1+H_2}.
$$
故 $L_-\sim |f|^{-1}\sqrt{g(1-r)H_1H_2/(H_1+H_2)}$。平方速度的和为 $g(H_1+H_2)$，所以 $L_+\to\sqrt{g(H_1+H_2)}/|f|$。若真的取 $r=1$，慢特征值为零，$WB$ 不再正定，不能把 $c_-=0$ 代入（10.3）来得到一个非零速度的慢 Kelvin 波。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**10.5** 两支的水面系数分别为 $1+1/2=3/2$ 与 $1-1/2=1/2$，所以在所取时空截面上
$$
\eta(y)=\tfrac32 e^{-y/L_+}-\tfrac32 e^{-y/L_-}.
$$
岸上两项相抵，但 $y>0$ 时由于 $L_+>L_-$，第一项衰减更慢，水面大于零。即使只看岸上，高度合计为零也不使两个模态幅值变零；在正定能量下，它们各自的平方贡献为正，加起来不抵消。题中两份振型未归一化，若使用（10.4）算具体能量，必须先用各自的 $W$ 范数换算模态坐标。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 在动量方程中 $g\nabla\eta=c\nabla b$，而连续方程乘 $g/c$ 后给 $b_t+(gH/c)(u_x+v_y)=0$；$gH/c=c$，于是三式都是 (11.1) 的系数。把 $y=L_E Y$ 及 $k=K/L_E$ 代入，旋转项系数是 $\beta L_E$，横向重力传播和东向波数项分别有 $c/L_E$、$(c/L_E)K$，而时间项为 $\omega_E\Omega$。由 $L_E^2=c/\beta$ 有 $\beta L_E=c/L_E$，这两量又同为 $\omega_E$，故可同时消掉。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 比例 $e^{-y^2/(2L_E^2)}=1/2$ 给 $|y|=\sqrt{2\log 2}\,L_E$；全半高宽是它的两倍。若 $\beta$ 变为四倍，$L_E=\sqrt{c/\beta}$ 变为一半，两个宽度也都减半。相位速度是 $\omega/k=c$，不随 $\beta$ 改变。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 等相位 $kx-\omega t=\mathrm{const}$ 给 $dx/dt=\omega/k=c>0$，不要求 $k$ 或 $\omega$ 各自为正。实信号 $\cos(k(x-ct))$ 可写成 $e^{ik(x-ct)}$ 与 $e^{-ik(x-ct)}$ 的半和；负波数分量的频率也反号，所以两者都是同一向东信号的共轭部分，不是加了一支向西波。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 高斯满足 $-V''+Y^2V=V$，故 (11.3) 给 $\Omega^3-2\Omega-1=(\Omega+1)(\Omega^2-\Omega-1)=0$。在本题非例外范围内，去掉 $-1$，得到 $\Omega=(1\pm\sqrt5)/2$。因为 $V'=-YV$，(11.4) 给
$$
U=B=\frac{i(\Omega+1)}{\Omega^2-1}YV=\frac{i}{\Omega-1}YV=i\Omega YV,
$$
最后一步用 $\Omega(\Omega-1)=1$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 不论 $\beta$ 正负，$v=0$ 都给 $\omega=\pm ck$。若取 $+ck$，$u=b$，南北平衡要求 $b_y=-(\beta/c)y b$；$\beta<0$ 时这在两侧增长。若取 $-ck$，$u=-b$，方程改为 $b_y=(\beta/c)y b$，所以 $b=A e^{-|\beta|y^2/(2c)}$。于是只有西向速度 $-c$ 留下，按 $e^{-1/2}$ 振幅界定义的一侧宽度为 $\sqrt{c/|\beta|}$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 记 $G=e^{-Y^2/2}$。$A^*(PG)=(-P'+2YP)G$，故 $\phi_1=2YG$，$\phi_2=(4Y^2-2)G$。直接求二阶导后有 $\mathcal H(PG)=(-P''+2YP'+P)G$。代入 $P=2Y$ 得 $6Y G=3\phi_1$；代入 $P=4Y^2-2$ 得 $(20Y^2-10)G=5\phi_2$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 此时 $F(\Omega)=\Omega^3-4\Omega-1$。$F(-2)=-1,F(-1)=2,F(0)=-1$，故前两根各在 $(-2,-1),(-1,0)$。$F(2)=-1,F(3)=14$，第三根在 $(2,3)$。已经有三个不同实根，这三个区间里各恰一个，不需近似其值。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 当 $K^2=1/2$，$\Omega=-K$ 满足 $\Omega^2-K\Omega-1=2K^2-1=0$；二次式另一根为 $2K$，故三次式是 $(\Omega+K)^2(\Omega-2K)$。实际最低 Hermite 两支频率为 $-K$、$2K$，不是三个模态。在 $-K$ 处，$V=a e^{-Y^2/2}$，两个其余轮廓由 $U=B=-iYV/(2K)$ 唯一决定；无可加的衰减齐次解，所以空间只有一维。独立的 Kelvin 模态在 $+K$，并不出现在这个 $n=0$ 三次式的计数里。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 令 $F(\Omega,K)=\Omega^3-(K^2+2n+1)\Omega-K$。在 $(0,0)$，$F_\Omega=-(2n+1)\ne0,F_K=-1$，所以小根的导数是 $-F_K/F_\Omega=-1/(2n+1)$。$F(-\Omega,-K)=-F(\Omega,K)$，而小根由隐函数定理唯一，故 $\Omega(-K)=-\Omega(K)$，偶次系数消失；于是 $\Omega=-K/(2n+1)+O(K^3)$。有量纲 $\omega/k=\omega_E L_E\Omega/K=c\Omega/K$ 限为 $-c/(2n+1)$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 写演化为 $U_t=YV-iK B,\ V_t=-YU-B',\ B_t=-iK U-V'$（这里 $t$ 代表无量纲时间）。求 $\int(|U|^2+|V|^2+|B|^2)$ 的导数，将三式分别乘共轭并取两倍实部。$Y$ 项因 $\operatorname{Re}(V\bar U-U\bar V)=0$ 消失；$-iK$ 乘实的 $B\bar U+U\bar B$ 也没有实部。剩余微分项为 $-2\int\partial_Y\operatorname{Re}(B\bar V)\,dY=0$，由衰减消去端点。因此范数恒定。若非零模态含时间因子 $e^{-i\Omega t}$，其平方范数按 $e^{2\,\operatorname{Im}\Omega t}$ 改变，守恒迫使 $\operatorname{Im}\Omega=0$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 向量 $(2,-1)$ 的平方长度是 $5$，故 $\psi=-3\cos(2x-y)/7$。令 $\theta=2x-y$，则 $\mathbf v=(3\sin\theta/7,6\sin\theta/7)$，其散度是 $(6/7-6/7)\cos\theta=0$。$q$ 对 $x$ 的周期积分为零，所以空间均值为零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 对 $\Delta$ 积分分部得 $\langle\Delta\psi\,\psi_x\rangle=-\langle\nabla\psi\cdot\partial_x\nabla\psi\rangle=-\langle\partial_x|\nabla\psi|^2\rangle/2=0$；零阶项等于 $-\lambda\langle\partial_x\psi^2\rangle/2=0$。所以 $\mathcal Z'=\langle q q_t\rangle$ 中的 $-\beta\langle q\psi_x\rangle$ 恰消失。能量中的 $+\beta\langle\psi\psi_x\rangle$ 则直接是一个总导数，不需位涡反演。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 两个波向量平方长度都是 $5$，故 $q=-6\psi$，非线性正好抵消。把初始场中的 $x$ 换成 $x+t/2$ 得
$$
\psi(x,y,t)=\cos(x+2y+t/2)+2\sin(2x-y+t).
$$
按相位为 $\mathbf m\cdot(x,y)-\omega t$ 的约定，频率分别为 $-1/2$ 和 $-1$，对应同一平移速度 $-1/2$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** $q=-(1+\lambda)\cos x-(4+\lambda)\cos(2y)$，因而
$J(\psi,q)=-2(4+\lambda)\sin x\sin(2y)+2(1+\lambda)\sin x\sin(2y)=-6\sin x\sin(2y)$。由方程 $q_t=6\sin x\sin(2y)$；该乘积是 Laplace 本征值 $-5$ 的函数，故 $\psi_t=-6\sin x\sin(2y)/(5+\lambda)$。每一支单独有 $q$ 正比于 $\psi$，但叠加后比例不同，横向梯度会相互作用。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 两个余弦正交且平方均值均为 $1/2$，于是
$$
\mathcal E=\frac14\left(\frac{a^2}{1+\lambda}+\frac{b^2}{4+\lambda}\right),\qquad
\mathcal Z=\frac14(a^2+b^2).
$$
两边之差 $\mathcal Z-(1+\lambda)\mathcal E=3b^2/[4(4+\lambda)]$，故等号当且仅当 $b=0$，包括零场。两积分都守恒，所以此差不会因模式重新分配而改变。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 对 $\phi_m(y)=\sin(m\pi y/L)$、$m=1,2,\ldots$，有 $\phi_m''-\nu\phi_m=-d_m\phi_m$，其中 $d_m=k^2+\lambda+(m\pi/L)^2>0$。方程因而是 $-(U_b-c)d_m+G_b=0$，即 $c=U_b-G_b/d_m$，全是实数。将任意零壁值形状作正弦展开，每个非零系数都须满足此标量式，所以 $G_b\ne0$ 时已列全。若 $G_b=0$，唯一可能的 $c$ 是 $U_b$，但每个非零的光滑零壁值形状都满足方程，代表纯平移，并非增长。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** $G=\beta+\bigl(\lambda+(\pi/L)^2\bigr)A\cos(\pi y/L)$，取值范围为 $[\beta-h,\beta+h]$，其中 $h=(\lambda+(\pi/L)^2)A>0$。同时存在严格正、负值当且仅当 $|\beta|<h$。等号时只在一端出现零，场在其余处同号，不通过必要条件。通过这一条件不保证真的增长。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 此时 $G=\beta-6y$，在 $y_0=\beta/6$ 由正变负，故第一条件通过。但取 $U_*=1+y_0^3$，有 $(U-U_*)G=-6(y-y_0)^2(y^2+yy_0+y_0^2)\le0$。第二条件不通过，因而存在指数增长模式是不可能的。这不需要解模式方程。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** $G=-b+\lambda y$。当 $\lambda L\le b$ 时，$G$ 不为正，排除增长。若 $\lambda L>b$，$G$ 在 $y_0=b/\lambda$ 左负右正。对任意实 $U_*$，若 $U_*<L$，可取 $y>\max\{y_0,U_*,0\}$ 且 $y<L$ 使两个因子都为正；若 $U_*\ge L$，取 $0<y<y_0$ 使二者都为负。故两道符号必要条件都不排除增长，但不能由此断言有增长。此流还满足 $G=\lambda(U-y_0)$，第 14.3 节的波数限制实际给出 $k^2+\lambda+(\pi/L)^2<\lambda$，因此所有波数仍被排除。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** $-U''=(n\pi/L)^2U$，所以 $G=\gamma U$ 且 $\gamma=\lambda+(n\pi/L)^2$。将它代入 (14.3)，相同的 $\lambda$ 消去，剩 $k^2<(n^2-1)(\pi/L)^2$。在 $n=1$ 时没有正的 $k$ 能满足它；在 $n>1$ 时只有 $0<k<\pi\sqrt{n^2-1}/L$ 的正整数波数仍有可能，等号也排除。该界不给出增长存在性。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 两个背景的 Laplace 算子都为零，但 $F(\psi_j^0-\psi_i^0)=F(U_i-U_j)y$，所以 $Q_1=\beta+F(U_1-U_2)$、$Q_2=\beta-F(U_1-U_2)$。当 $\beta=0$ 且 $U_1>U_2$，它们等量异号。梯度来自两层相对高度变化的耦合，不是同一层速度随 $y$ 改变。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** $U=0,\bar U=U_*$，所以两个相速为 $U_*-\beta/s$ 和 $U_*-\beta/(s+2F)$；各乘 $k$ 即是频率。对 $\beta>0$，相对于基本流二者都向负 $x$ 传播，正压波的逆向速度幅值 $\beta/s$ 更大。相速都实，故在这两个独立通道里没有指数增长；两层没有可供这种模式抽取的纵向速度差。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** $s=1$，色散式给 $C^2=-1/3$，取 $C=i/\sqrt3$。因 $k=1$，增长率为 $1/\sqrt3$。矩阵首行给 $z=Cp/U$，取 $p=1$ 得 $z=i/\sqrt3$，代回第二行也成立。比值纯虚，故两个实物理分量的正弦分量相差四分之一个周期，并非同相或 $180^\circ$ 反相。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 固定 $k$ 时，$s=k^2+\ell^2$ 随 $|\ell|$ 增大，而 $(2F-s)/(s+2F)$ 的导数是 $-4F/(s+2F)^2<0$。故最大值在 $\ell=0$（若 $k^2\ge2F$ 则本来没有增长）。再令 $x=k^2/(2F)$，需最大化 $x(1-x)/(1+x)$；唯一的内部极大在 $x=\sqrt 2-1$，故 $k=\sqrt{2F(\sqrt2-1)}$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 可用的非零纵向波数最小模为 $2\pi/L_x$，横向波数可取 $\ell=0$，所以可用最小的 $s$ 为 $(2\pi/L_x)^2$。若这个数小于 $2F$，直接选对应模态即可；若它不小于 $2F$，所有容许 $s$ 都在增长带外。$k=0$ 时原线性方程的空间耦合项全部消失，并不是可以代替这个纵向波数的增长模式。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 全波数阈值为 $|\beta|/(2F)=1<5/4$。波段根是 $s^2=2\pm\sqrt{4-64/25}=2\pm6/5$，故 $\sqrt{4/5}<s<\sqrt{16/5}$。$s=1$ 落在开区间内，有增长；$s=2$ 位于其上方，无指数增长。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 判别式在这个精确门槛及最佳 $s$ 上为零。第十五章矩阵按首行除以 $s$、次行除以 $s+2F$，可写为 $(CI-H)(p,z)^\mathsf T=0$，其中
$$
H=\begin{pmatrix}-\beta/s & U\\
-(2F-s)U/(s+2F)&-\beta/(s+2F)
\end{pmatrix}.
$$
它有重根 $C_*$，却因 $U\ne0$ 不是标量矩阵。因此 $J=H-C_*I\ne0$ 且 $J^2=0$。在线性时间方程中，对该空间波矢的演化是
$$
e^{-ik(\bar U I+H)t}=e^{-ik(\bar U+C_*)t}(I-ik tJ).
$$
对不在 $\ker J$ 的初始振幅便有线性增长项；没有正的指数增长率，不能直接升级成有界性结论。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 归一化积分 $\langle\cos^2(kx)\rangle=1/2$，所以 $\langle\varphi_1\partial_x\varphi_2\rangle=abk/2$，从而 $\mathcal E'=F(U_1-U_2)abk/2$。以 $-b\sin(kx)$ 代替第二层，能量变化率改为相反的符号。单有速度差不能保证每一份初扰动都吸收能量，它还取决于两层的相对相位。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 逐层以 $r_i/Q_i$ 乘运输方程，$U_i r_i\partial_x r_i$ 项是周期导数，故该量的导数为 $-\sum_i\langle r_i\partial_x\varphi_i\rangle$。由 $r_i=\Delta\varphi_i+F(\varphi_j-\varphi_i)$，同层项积为零，跨层项相加为 $F\langle\partial_x(\varphi_1\varphi_2)\rangle=0$，所以守恒。两个 $Q_i$ 同号且非零，整体乘共同符号后，各层 $\langle r_i^2\rangle$ 的系数都是固定的正数，从而两层平方平均分别有界。这不能在两梯度异号时直接推出。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** $L_x=2\pi$ 时可以取 $k=1$、$\ell=0$，其 $s=1$ 落在习题 16.1 的增长区间。$L_x=\pi$ 时，所有非零纵向波数的模都不小于 $2$，所以 $s\ge4$，没有可增长的纵向模态。两种情况下两层位涡梯度都异号，因为 $|\beta|<2F|U|$；可见这个条件保证连续平面里能找到某个波数，但不保证指定周期域里有那个波数。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** $|m|^2=5,\ \mu=7,\ B=5+2=7$，故 $\omega=1(1-7/7)=0$。用 $k=A=1$ 代入（17.5），得 $\psi^*=-\sin(x+2y)/(7r)$。振幅为 $1/(7r)$，与地形的余弦相差四分之一周；这里的负号等价于正振幅乘 $\cos(x+2y+\pi/2)$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** $k=\ell=1,\ \mu=3,\ B=4,\ \omega=-1/3$。稳态的余弦系数为 $kU/(\mu\omega)=-1$，即 $\psi^*=-\cos(x+y)$。从零开始须加回初值为 $\cos(x+y)$ 的无阻尼齐次波，得
$$
\psi(x,y,t)=-\cos(x+y)+\cos(x+y+t/3).
$$
齐次部分的振幅恒为一，并一直改变相位，所以并不趋于定常解。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 这些地形模态的 $k=0$，因此 $\omega_m=0$ 但 $ikU h_m/\mu_m=0$。对应方程只是 $\dot\psi_m=-r\psi_m$。从零出发保持为零；若初值非零，$r>0$ 时衰减，$r=0$ 时维持初值。发生受迫共振还需要右侧确实有驱动，只有零频不够。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 两方向为 $2\pi$ 周期时，$k,\ell$ 都是整数，且 $k^2+\ell^2=5,k\ne0$。故波矢是 $(\pm1,\pm2)$ 与 $(\pm2,\pm1)$，符号独立选择，共八个。$x$ 周期为 $\pi$ 时，只能取偶数 $k$，剩下 $(\pm2,\pm1)$ 四个。它们只是可共振的波矢；地形 Fourier 系数不为零时才真的受迫。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 两个波矢的平方半径均为五，$\mu=7,\omega=0$，所以 $\psi_t=h_x/7$。写 $\theta_1=x+2y,\theta_2=2x+y$，从零出发为
$$
\psi=-\frac t7(\sin\theta_1+2a\sin\theta_2).
$$
因为两个模态同 $\mu$，$q=-7\psi$，故 $J(\psi,q)=0$。但是 $\psi$ 不是 $h$ 的同一个常数倍；直接求导给 $J(\psi,h)=(3at/7)(2\cos\theta_2\sin\theta_1-\cos\theta_1\sin\theta_2)$，通常不为零。该解因此不能只凭等半径就称为含地形的完整非线性解。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 对（17.5）求 $x$ 导数并乘 $A\cos\theta$，混合项平均为零，$\cos^2\theta$ 的平均为 $1/2$，故
$$
F_{\rm top}^*=-\frac{rk^2UA^2}{2\mu(r^2+\omega^2)}.
$$
另一方面 $q=-\mu\psi$，所以 $\mathcal E_*=(\mu/2)\langle(\psi^*)^2\rangle=k^2U^2A^2/[4\mu(r^2+\omega^2)]$。从而 $-U F_{\rm top}^*=2r\mathcal E_*$，输入与耗散平衡；这里 $U>0$，形阻取非正号。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 对 $\cos x$，$k=1,\mu=1,\omega=0$；对应的两份 Fourier 系数都是 $1/2$，由（18.2）给 $1/(2r)$。对 $\cos(2x)$，$k=2,\mu=4,\omega=2(1-1/4)=3/2$，同样合并两份系数，得到 $r/[2(r^2+9/4)]$。第一项为 $1/r$ 阶，第二项为 $r$ 阶并趋于零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 共振时从零起步的系数是稳态系数乘 $1-e^{-rt}$，故能量比是 $(1-e^{-rt})^2$。振幅到一半要求 $e^{-rt}=1/2$，时间为 $\log 2/r$。固定 $t$ 时，振幅有有限的线性增长极限，能量也有限；阻尼耗散是 $2r\mathcal E(t)$，因此趋零而不是像已经到稳态的 $2r\mathcal E_*$ 那样增长。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 全部积分为 $2\arctan(W/r)\to\pi$。若 $\delta\ge W$，剩余为零；若 $0<\delta<W$，其大小至多为 $2r\int_\delta^W\omega^{-2}\,d\omega=2r(1/\delta-1/W)\le 2r/\delta$。所以固定距离之外的频率不贡献极限面积。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 因 $\omega^2/(r^2+\omega^2)=1-r^2/(r^2+\omega^2)$，积分是 $2r-2r^2\arctan(1/r)=2r+O(r^2)$。核的共振峰正乘上在零处以二次消失的权密度，极限权重 $\pi g(0)$ 为零；剩下的是量级 $r$ 的带外与过渡区共同贡献，不能拿峰高本身来估算。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

$\delta=1$、$m=1+i$，所以 $V(z)=(1-i)e^{(1+i)z}$。在表面是 $V(0)=1-i$；在 $z=-\pi/4$ 处是 $-\sqrt2\,i\,e^{-\pi/4}$。积分为 $M_S=2/(2i)=-i$。在该深度，表面向右四十五度的朝向再旋转四十五度，恰与输运同向；但输运依赖所有深度，量纲还比速度多一因子长度，因而不能把这个深度的读数当成净输运。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

方程、边界条件对旧解取复共轭后，恰为新方程及条件，因为 $T=2$ 是实数，而 $if$ 的共轭是 $-if$。唯一性给 $V_{\rm new}(z)=\overline{V_{\rm old}(z)}$。因此新表面速度为 $1+i$，新输运为 $i$；相对于沿东西的风，横向分量反号，东西分量及衰减深度不变。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

$V'(z)=T e^{mz}/(\rho\nu)$，所以耗散密度与 $e^{2z/\delta}$ 成正比。从 $-\infty$ 到 $-d$ 的积分与从 $-\infty$ 到零的积分之比是 $e^{-2d/\delta}$。取 $d=\delta\log 2$，比例是 $1/4$。练习 19.1 的总耗散为 $(4)\int_{-\infty}^0e^{2z}\,dz=2$，风对表面做功为 $\operatorname{Re}(2(1+i))=2$，两种算法一致。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

由 $\cosh w=1+w^2/2+w^4/24+O(w^6)$ 展开其倒数，得 $1-1/\cosh w=w^2/2-5w^4/24+O(w^6)$。代入 $w=mH$、$m^2=if/\nu$，整理成
$$
M_H=\frac{TH^2}{2\rho\nu}
-\frac{5if\,TH^4}{24\rho\nu^2}+O(H^6).
$$
向东时 $T>0$ 为实数，$H^2$ 项纯实，沿东；第一项向南的分量是负虚部 $-5fTH^4/(24\rho\nu^2)$。浅层不是把半空间输运简单缩短，而是连方向也改了。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

在底面 $V_B(0)=-U_0$，与外流 $U_0$ 相加为零；在 $z>0$ 总速度为 $U_0(1-e^{-mz})$。底面作用在流体上的切应力为 $-\rho\nu U_0(1+i)/\delta$，有向西和向南分量。输运 $M_B=-(\delta/2)U_0+i(\delta/2)U_0$，有向西和向北分量。横向应力与横向输运不在同一侧，这不矛盾：首先底面牵引包含外法向符号，其次深度积分还受科氏力的转向约束。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

$\boldsymbol M_S=(0,-\tau_0\cos(ky)/(\rho f))$，所以 $w_S=(k\tau_0/(\rho f))\sin(ky)$。在 $0<y<\pi/k$ 上升，在 $\pi/k<y<2\pi/k$ 下沉，端点处为零。一个周期中正负面积相抵，也可由 $w_S=\partial_y(M_S)_y$ 及输运在两端相同看出；乘上任意固定纵向长度后，净竖直流量仍为零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

$\boldsymbol M_S=(0,-\tau_0/(\rho f(y)))$，故
$$
w_S=\partial_y\!\left(-\frac{\tau_0}{\rho f(y)}\right)
=\frac{\beta\tau_0}{\rho f(y)^2}>0.
$$
这不是风应力本身的旋度项，而是空间变化的 $f$ 让相同应力驱动的输运不同。只要不跨进推导失效的 $f=0$ 区域，平方分母不会使这个由东风与正 $\beta$ 共同决定的符号翻转。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

由 (20.1)，$w_S=\alpha/(\rho f)$ 为常数，面积积分是 $\alpha LW/(\rho f)$。沿逆时针边界的环量中，水平两边因 $dy=0$ 不贡献，左边因 $x=0$ 不贡献；右边从 $y=0$ 走向 $W$，贡献 $\int_0^W\alpha L/(\rho f)\,dy$，恰为同一值。若走反向，环量符号反转，不能在保持面法向朝上的同时改用反向边界。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

横向散度为零，涡度是 $\zeta_g=\Omega-(-\Omega)=2\Omega$，所以 $w_B=s\delta\Omega$。令这一刚体旋转型局部流动的初始涡度为 $2\Omega_0$，(20.5) 在无风且 $\beta=0$ 时给 $\dot\zeta=-r\zeta$，因此 $\zeta(t)=2\Omega_0e^{-rt}$。南北交换 $f_0$ 的符号时，同一涡度对应的 $w_B$ 反号，但乘到它前面的 $f_0$ 也反号，所以保持同一 $|f_0|$ 时衰减率不变。刚体旋转用作局部例子，不把它当成全平面有限能量解。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

空间因子为 $e^{ikx}$，故 $\widehat\psi=-\widehat\zeta/k^2$，把 (20.5) 写成 $\partial_t\widehat\zeta+(r-i\beta/k)\widehat\zeta=f_0A/H$。当 $(r,\beta)\ne(0,0)$ 时，这个非零波数的定常振幅为
$$
\widehat\zeta=\frac{f_0 A/H}{r-i\beta/k}.
$$
有阻尼且 $\beta=0$ 时振幅为正实数，涡度与外部上升速度同相。若 $r=0$ 而 $\beta\ne0$，定常振幅为纯虚数，余弦风驱动的定常涡度为相差四分之一周期的正弦型；无阻尼时一般初态还可带不衰减的自由波，不能保证向该定常解收敛。若两者同时为零，右端为非零常数，振幅线性增长，不存在定常解。

</div>

## 第二十一章

[返回第二十一章](21_sverdrup_interior_transport_and_basin_compatibility.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 东、西边的外法向分别为 $e_x,-e_x$，法向速度分别为 $-\psi_y,\psi_y$；南、北边的外法向分别为 $-e_y,e_y$，法向速度分别为 $-\psi_x,\psi_x$。各边法向速度为零，就要求 $\psi$ 在该边的切向导数为零，因而在每条边上是常数。角点处连续，使两条相邻边的常数相同；四个角顺次连接，故全边界只有一个常数。将流函数减去此常数不改速度。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 无摩擦时 $\beta\psi_x=F_0\sin(\pi y/B)$，用 $\psi(L,y)=0$ 得
$$
\psi_{\rm in}(x,y)=\frac{F_0}{\beta}(x-L)\sin(\pi y/B).
$$
因此 $\int_0^L v\,dx=(F_0L/\beta)\sin(\pi y/B)>0$ 对所有内纬线成立。要把全盆净输运作成零，还缺少 $-(F_0L/\beta)\sin(\pi y/B)$ 的额外输运；在固定厚度 $H$ 的模型里，两个输运值同时再乘 $H$。无摩擦内区方程本身容不下这份返回量。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** $\cos(2\pi x/L)$ 经过整个 $x$ 区间恰有一周期，积分为零，所以满足 (21.4)。由东边值积分得
$$
\psi_{\rm in}(x,y)=\frac{F_0L}{2\pi\beta}
      \sin(2\pi x/L)\sin(\pi y/B).
$$
第一正弦因子在 $x=0,L$ 为零，第二个在 $y=0,B$ 为零，所以四边全满足。该风型在同一纬线上已有正、负的输运部分互相抵消，不必由西边界额外补齐净输运。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 对几乎每个固定 $x$ 的截面，$\psi(x,\cdot)$ 有零边值，所以 $\|\psi\|_2\le (B/\pi)\|\partial_y\psi\|_2\le (B/\pi)\|\nabla\psi\|_2$。由 (21.5) 与 Cauchy–Schwarz，$r\|\nabla\psi\|_2^2\le (B/\pi)\|F\|_2\|\nabla\psi\|_2$。若后一个梯度范数为零，不等式已成立；否则可除去它，得到题设估计。这个上界随 $r\downarrow0$ 发散，未证明一致有界；不能据此将有摩擦的解直接传到无摩擦的边界条件。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 记 $w=\psi_1-\psi_2$。减去两弱方程后，以 $w$ 作测试函数，得到 $a_r(w,w)=-\int_\Omega(F_1-F_2)w$。偏移项 $\int w_x w$ 为零，因为 $w$ 两侧均取零，故左边正好为 $r\|\nabla w\|_2^2$。若风型相同，右边为零，且 $r>0$，于是 $w$ 梯度为零、边值为零，$w=0$。这直接说明不存在同一风型的两份不同解。

</div>

## 第二十二章

[返回第二十二章](22_stommel_western_boundary_layer_and_dissipation.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 令 $\widetilde X(x')=X(L-x')$，则 $X'=-\widetilde X'$、$X''=\widetilde X''$，变换后参数从 $\beta<0$ 变成 $-\beta>0$。由于风源与 $x$ 无关，右端不变，两端仍取零。因此快变层位于新坐标的 $x'=0$，亦即原坐标的东岸 $x=L$，其厚度尺度为 $r/(-\beta)=r/|\beta|$。这只是给定模型反号后的数学结果，并不附加海洋中 $\beta$ 必须实际反号的假设。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 因 $v=\psi_x$，积分正好是 $\psi_r(c\delta,y)-\psi_r(0,y)=X_r(c\delta)\sin(ky)$。由 (22.3)，其极限为 $-A(1-e^{-c})\sin(ky)$。西岸总的补偿量为 $-A\sin(ky)$，所以达到一半要求 $1-e^{-c}=1/2$，即 $c=\log2$。对应原来坐标的离岸距离是约 $\delta\log2$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 从 (21.5) 出发，因 $X_r$ 一致有界且向 $(F_0/\beta)(x-L)$ 逐点收敛（$x=0$ 除外），
$$
-\int_\Omega F\psi_r
\longrightarrow
-\frac{F_0^2}{\beta}
\left(\int_0^L(x-L)\,dx\right)
\left(\int_0^B\sin^2(ky)\,dy\right)
=\frac{F_0^2L^2B}{4\beta}.
$$
若将 $\psi_{\rm in}$ 直接代入 $r\int|\nabla\psi|^2$，梯度平方有固定的有限积分，乘 $r$ 后趋于零。原模型的极限不是把内区剖面代进二次耗散就能得到：西岸窄层梯度较大，逐点取得的内区极限漏掉了这部分梯度能量。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 对 $x\ge a_0>0$，由定理 22.1，$X_r,X_r'$ 都一致有界，因此该子区内 $r|\nabla\psi_r|^2$ 的总积分趋于零。对连续权重 $\varphi=x/L$，式 (22.5) 右端只读取 $\varphi(0,y)=0$，所以加权耗散极限也为零。总体耗散非零与这两项并不冲突：耗散集中到了两个统计都不给权或不给范围的西岸。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 对任意固定正 $r$，西岸边值为零，故先让 $x$ 趋于零再让 $r$ 趋于零，结果是零。若先固定 $x>0$ 取小摩擦极限，则 $\psi_r\to(F_0/\beta)(x-L)\sin(ky)$；再让 $x$ 向西岸趋零，得到非零的 $-A\sin(ky)$。失掉的是西岸的零流函数条件，内区极限已经保留了东岸条件；补足西岸的那段快变化只有在同时放大 $x/\delta$ 时才留在极限里。

</div>

## 第二十三章

[返回第二十三章](23_munk_lateral_viscosity_and_two_boundary_layers.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 特征式为 $\lambda(\nu_h\lambda^3-\beta)=0$。当 $\beta>0$，非零根为 $1/\delta$ 和 $(-1/2\pm\mathrm i\sqrt3/2)/\delta$。正实根的模式可写成 $e^{(x-L)/\delta}$，从东往西衰减；一对负实部的根给 $e^{-x/(2\delta)}$ 乘正弦、余弦，从西往东衰减。将 $x$ 换成 $L-x$，四阶导数不变、一阶导数反号，相当于把 $\beta$ 反号。因风源与 $x$ 无关，两边的修正角色互换，长度尺度为 $(\nu_h/|\beta|)^{1/3}$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 乘 $X$ 后在 $[0,L]$ 积分。两次分部积分给
$$
\int_0^L X X''''\,dx
 =[X X'''-X'X'']_0^L+\int_0^L (X'')^2\,dx .
$$
漂移项为 $-\beta[X^2]_0^L/2$。边值 $X=0$ 消去漂移项和乘 $X'''$ 的项，边值 $X'=0$ 再消去乘 $X''$ 的项，剩下 $\nu_h\int(X'')^2=0$。因此 $X$ 是仿射函数，零端值迫使它为零。这显示四个条件与四阶问题相容，而不是将四个条件硬塞给上一章的二阶问题。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 为抵消内区在西端的 $-aL$，余弦系数在极限中必须为 $P=aL$。可是只用 $P e^{-\xi/2}\cos(\gamma\xi)$ 时，其在 $\xi=0$ 的缩放导数为 $-P/2$，不等于零（若 $F_0\ne0$）。加入 $Q e^{-\xi/2}\sin(\gamma\xi)$ 后，它并不改变在零点的值，却使导数多出 $\gamma Q$。令 $-P/2+\gamma Q=0$，得到 $Q=P/(2\gamma)=aL/\sqrt3$，正是需要的第二种独立西层修正。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 当 $x=L-\delta\eta$，线性项是 $-a\delta\eta$，东层是 $E_\delta e^{-\eta}$，而西层连同其导数都按 $e^{-L/(2\delta)}$ 消失（在固定 $\eta$ 下）。由 (23.4)，$C_\delta/\delta\to a$、$E_\delta/\delta\to-a$，所以
$$
\frac{X(L-\delta\eta)}{\delta}\to a(1-\eta-e^{-\eta}),\qquad
X'(L-\delta\eta)\to a(1-e^{-\eta}).
$$
速度在岸上仍为零，离开东层后回到 $a$；这里没有一股量级为 $1/\delta$ 的东岸回流。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 周期带的边界由两个不相连的圆周组成。无穿岸只要求两个边界分量上的流函数分别为常数，没有一个角点把它们的常数连起来。若东岸值减西岸值为 $J$，则对每个 $y$，$\int_0^L v(x,y)\,dx=\psi(L,y)-\psi(0,y)=J$，再乘定深厚度便是相应的输运。本章额外选 $J=0$，为了比较没有外加贯通流量的关合风驱回流；它不是由周期条件本身推出的。

</div>

## 第二十四章

[返回第二十四章](24_munk_return_jet_and_viscous_dissipation.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 指数因子永不为零；括号首次为零时，$\gamma\xi$ 在第二象限并满足 $\tan(\gamma\xi)=-\sqrt3$，故 $\gamma\xi=2\pi/3$，即 $\xi=4\pi/(3\sqrt3)$。靠岸累积输运为 $X(\delta\xi)-X(0)$，极限是 $A(f(\xi)-1)$。在 $f$ 从零转负以后，这个累积值在方向不变时具有比 $-A$ 更大的绝对值；后续反向波瓣才把净回流量调回 $-A$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 用 $\sin^2 t=(1-\cos(2t))/2$，有
$$
\int_0^\infty (f')^2\,d\xi
=\frac23\left(1-\frac{1}{1+4\gamma^2}\right)=\frac12,
$$
其中 $\int_0^\infty e^{-\xi}\cos(2\gamma\xi)\,d\xi=1/(1+4\gamma^2)$。这个数恰与 $\int (f'')^2$ 相同，但两份密度不相同，例如 $f'(0)=0$ 而 $f''(0)=-1$。底摩擦作用在一阶导数，水平黏性作用在二阶导数；极限平方积分中的同一个数，不足以把有限尺度的两种域内耗散等同起来。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 东层的二阶导数是 $E_\delta\delta^{-2}e^{(x-L)/\delta}$，故贡献精确为
$$
\nu_h B E_\delta^2\delta^{-4}\,\frac{\delta}{2}(1-e^{-2L/\delta})
=\frac{\beta B E_\delta^2}{2}(1-e^{-2L/\delta}).
$$
因为 $E_\delta=O(\delta)$，这一项是 $O(\delta^2)$。东层能改变有限的速度，是一阶导数带来 $\delta^{-1}$ 的放大；它的流函数幅度本来就小，按黏性权重算二阶耗散时仍不足以保留有限总量。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 底摩擦的缩放速度为 $-Ae^{-\xi}$，岸上已经达到最大模 $|A|$。水平黏性给 $Af'$，岸上为零，最大模为 $|A|e^{-\pi/(3\sqrt3)}$，离岸位置为 $\delta\,2\pi/(3\sqrt3)$。两者采用同一 $\delta$ 后，实际速度的共同换算因子是 $1/\delta$，所以相对峰值和峰位的差别仍在；宽度相同并不意味着流速剖面相同。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 令 $D_0=\beta BA^2/2$。三个权重在西端的值分别为 $1,0,1$，由 (24.4) 得三个极限依次为 $D_0,0,D_0$。总量极限只说明最后留下多少；第二个权重几乎处处为正，却在岸边为零，因而它读到零，表明非零总量没有均匀留在海盆内，而是集中到西端。

</div>

## 第二十五章

[返回第二十五章](25_mixed_western_layers_and_root_transition.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 由导数为零有 $\mu=3k^2$，代入三次式给 $-2k^3=1$，即 $k=-2^{-1/3}$，于是 $\mu=3\cdot 2^{-2/3}$。实系数三次式没有二次项，第三个根是 $-2k=2^{2/3}=p_*$。前两个相等的根从西向东衰减，第三个从东向西衰减；$\mu=3/\sqrt[3]{4}$ 正是 (25.5)。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** $\mu=0$ 时 $p=1$，故 $\alpha=1/2$、$\kappa=\sqrt3/2$。于是
$$
f(t)=e^{-t/2}\left(\cos(\sqrt3 t/2)+\frac1{\sqrt3}\sin(\sqrt3 t/2)\right),
$$
与第二十四章相同。第一瓣的速度在 $t=\pi/\kappa=2\pi/\sqrt3$ 变号，此时 $f=-e^{-\pi/\sqrt3}$，所以累计回流超过最终净量的比例为 $e^{-\pi/\sqrt3}$。前者是以 $\delta$ 为单位的离岸距离，后者是以净输运为单位的无量纲比例；速度反号时累计量恰取首个峰，但峰位并不是峰幅。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 在 $0<t<\pi/\kappa$，$|f'|$ 正比于 $e^{-\alpha t}\sin(\kappa t)$。求导可知极值满足 $\kappa\cos(\kappa t)=\alpha\sin(\kappa t)$，在这一区间恰有一个解
$$
t_{\rm pk}=\frac{\arctan(\kappa/\alpha)}{\kappa}.
$$
其两端速度均为零，故唯一内极值为峰。$p\uparrow p_*$ 时 $\arctan(\kappa/\alpha)\sim\kappa/\alpha$，于是峰位趋于 $1/\alpha_*=2/p_*$。重根剖面的 $|f'|$ 正比于 $t e^{-\alpha_*t}$，该函数恰在 $1/\alpha_*$ 取峰。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 由 $\kappa^2=1/p-p^2/4$ 和 $\mu=p^2-1/p$ 计算
$$
\frac{d\kappa^2}{d\mu}
=\frac{-p^{-2}-p/2}{2p+p^{-2}}
\ \longrightarrow\ -\frac13
$$
（最后一步用 $p_*^3=4$）。因此 $\kappa^2\sim(\mu_*-\mu)/3$，首个反号点满足 $t\sim\pi\sqrt{3/(\mu_*-\mu)}$。超量比例为 $e^{-\alpha\pi/\kappa}$，其对数是 $-(\sqrt3\alpha_*\pi+o(1))/\sqrt{\mu_*-\mu}$；除以任意固定正幂后的对数仍趋于负无穷，因为同一变量的对数发散慢于它的负半次幂。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 从有限盆系统第四式得 $E/\delta\to -a/p$，第三式得 $C/\delta\to a/p$，因为西层及其导数在 $t=R$ 的衰减快于 $\delta$。在 $x=L-\delta\eta_E$ 同样可忽略西层，即
$$
\frac{X(L-\delta\eta_E)}{\delta}\longrightarrow
-a\eta_E+\frac ap(1-e^{-p\eta_E}),\qquad
X'(L-\delta\eta_E)\longrightarrow a(1-e^{-p\eta_E}).
$$
这两个极限在 $\eta_E=0$ 都是零。东层幅度虽只有 $O(\delta)$，求导却带来 $1/\delta$，故它能让切向速度从内区斜率 $a$ 调整到零。

</div>

## 第二十六章

[返回第二十六章](26_mixed_dissipation_and_no_slip_crossover.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 在有非零风源的情形，由 (26.2) 要求 $p^{-3}=1/2$，故 $p=\sqrt[3]2$ 且 $\mu=p^2-1/p=2^{-1/3}$。因 $\beta=\nu_h=1$，$\delta=1$，故 $r=\mu=2^{-1/3}$。此时 $p^3=2<4$，仍为共轭复根，速度有反向波瓣；要到 $p^3=4$、摩擦已占四分之三时才消失。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 代入 $\varphi(x)=x/L$ 得 $\varphi(0)=0$，所以两个仪器各自的极限都是零。取没有衰减的常权重 $\varphi\equiv1$ 时，两量之和却是 $\beta BA^2/2$，若 $A\ne0$ 就为正。区别在于第一个权重刚好在耗散集中到的西边界处不响应，不能用它推断有没有耗散。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 记 $K=bc/(b-c)$，微分 (26.3) 给
$$
\frac{\mu}{b}f''(v/b)=\mu K\left(\frac cb e^{-(c/b)v}-e^{-v}\right).
$$
其中 $\mu K\to1$、$c/b\to0$，第一项在整个 $v\ge0$ 都绝对不超过 $c/b$，故特别在任意有界区间一致趋于 $-e^{-v}$。在 $v=0$，(25.3) 直接给 $f''(0)=-1/p$，乘 $\mu/b$ 得 $-\mu/(bp)\to-1$，与极限相符。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** $p=2$ 时 $\mu=4-1/2=7/2$。由 $b+c=2$、$bc=1/2$ 得 $b=1+1/\sqrt2$、$c=1-1/\sqrt2$，从而
$$
t_{\rm pk}=\frac{\log(3+2\sqrt2)}{\sqrt2}\approx1.24645,\qquad
u_{\rm pk}=\frac27t_{\rm pk}\approx0.35613,\qquad
v_{\rm pk}=(1+1/\sqrt2)t_{\rm pk}\approx2.12782.
$$
三者都是同一个物理位置 $x_{\rm pk}=\delta t_{\rm pk}$ 的不同读数，分别按黏性宽度、纯摩擦宽度及快层宽度换算。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 按 (26.4)，在每个 $u>0$ 有 $d_\mu(u)\to2e^{-2u}$。因为 $b>c$，式 (26.3) 中 $e^{-c\mu u}-e^{-b\mu u}$ 为非负且不超过 $e^{-c\mu u}$。充分大的 $\mu$ 满足 $\mu c\ge1/2$、$\mu bc/(b-c)$ 有界，故有可积控制 $d_\mu(u)\le C e^{-u}$。对差值用支配收敛得 $L^1$ 极限。另一方面，直接换元给 $\int_0^\infty d_\mu(u)\,du=2\mu I_1=\mu/p^2=1-p^{-3}<1$，少掉的一份正是水平黏性耗散，而不是归一化错误。

</div>
