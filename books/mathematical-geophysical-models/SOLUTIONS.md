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

## 第二十七章

[返回第二十七章习题](27_rossby_packet_energy_centroid_and_group_speed_range.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1 解。** 群速度为 $(k^2-1)/(k^2+1)^2$，所以三个值依次为 $-1,0,3/25$。在 $k=1,2$ 的相速分别是 $-1/2,-1/5$。$k=1$ 的包络群速为零，仍有西行载波；$k=2$ 则群速向东而相速向西。$k=0$ 时频率为零，不能按一个非零波峰给它定义相速，但群速仍由频率导数给出。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2 解。** 通分得到
$$
 v(k)-v_-=\frac{\beta k^2(k^2+3b^2)}{b^2(k^2+b^2)^2}.
$$
除去 $k^2$ 后的函数连续且处处严格正（包括 $k=0$ 的延拓），在任意给定紧区间上有正下界。故差值至少为该下界乘 $k^2$，这是低波数处二重驻相的定量来源。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3 解。** 将正权 $(k^2+b^2)|A|^2$ 除以其积分，得到概率权。对其平均的 $v$，与 $v(k_0)$ 的差不超过 $\sup_{|k-k_0|\le\eta}|v(k)-v(k_0)|$，由连续性趋零。整体振幅在归一化时完全相消；只需要每个初谱不为零，以便分母正。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4 解。** 谱支撑不重叠使 $|A|^2=|A_1|^2+|A_2|^2$ 几乎处处。设能量为 $E_1,E_2>0$、各速度为 $c_1,c_2$，分子和分母分别相加，故速度为 $(E_1c_1+E_2c_2)/(E_1+E_2)$。代入给 $(1\cdot(-2)+3\cdot1)/4=1/4>0$，总体能量中心向东。不必知道两束的初相位来作这一速度的分账。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5 解。** 代入 Fourier 指数时，$Q_t+UQ_x$ 的因子是 $-i(\omega-Uk)$。因此新频率为 $Uk+\omega(k)$，对 $k$ 求导使每个群速加 $U$；按 (27.4) 同样使质心速度加 $U$。对 $k\ne0$，相速也加 $U$，所以两者差不变。这也等价于令原波形 $p(x,t)$ 的横坐标变为 $x-Ut$。

</div>

## 第二十八章

[返回第二十八章习题](28_rossby_wavefront_airy_scaling_and_spectral_nodes.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1 解。** 用 $(1+k^2/b^2)^{-1}=1-k^2/b^2+O(k^4)$，得到
$$
 -\frac{\beta k}{k^2+b^2}=-\frac{\beta k}{b^2}+\frac{\beta k^3}{b^4}+O(k^5).
$$
当 $z=\Lambda t^{1/3}k$ 时，相位的三次项变为 $-(\beta/b^4)\,z^3/\Lambda^3$。取 $\Lambda=(3\beta/b^4)^{1/3}$，该项恰为 $-z^3/3$。正号的标准 Airy 三次项由 $z$ 取反得到，线性自变量也随之取反。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2 解。** 在 $|z|\le R$ 上，$t^{1/3}A(z/(\Lambda t^{1/3}))\to A'(0)z/\Lambda$，而相位仍趋原三次相位。尾部如定理 28.1 分部积分；内边界的 $A(k_R)$ 多一个 $O(k_R)$，故界为 $C/(t k_R)$。落在 $A'$ 的积分原本也是这个界；落在相位导数的倒数上时，振幅的额外因子 $O(|k|)$ 使积分变为 $\int_{k_R}^\infty O(1/(t k^2))dk$，同样给 $C/(t k_R)$。所以乘 $t^{2/3}$ 后尾部至多 $C/R$，可以先令时间大、再令 $R$ 大。

令 $w=s/\Lambda$，三次振荡积分随 $w$ 的导数为乘 $iz$ 的积分；这个导数积分的尾部界也是 $O(1/R)$，在有界 $w$ 上一致，可以先在有限区间求导后取极限。既然不带 $z$ 的积分为 $2\pi\operatorname{Ai}(-w)$，带 $z$ 的积分即 $2\pi i\operatorname{Ai}'(-w)$。综上
$$
  t^{2/3}p(v_-t+s t^{1/3},t)
       \longrightarrow
       \frac{i\sqrt{2\pi}}{\Lambda^2} A'(0)\operatorname{Ai}'(-s/\Lambda).
$$
若 $A'(0)=0$，这一项还会消失；本计算只负责当前阶。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3 解。** 在射线 $x=ct$ 上，将相位写成 $t(kc-\omega(k))$。其括号内的导数是 $c-v(k)\le c-v_-<0$，在谱支撑上绝对值有正下界。每次分部积分把一个 $(it)^{-1}$ 提出，把一个关于 $k$ 的导数落到前一次的光滑紧支振幅除以 $c-v(k)$ 上。重复 $N$ 次给 $O_N(t^{-N})$，没有外边界项。快速小量不等于严格为零，原初谱紧支也没有说初态在空间中紧支。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4 解。** 新频率多出 $Uk$，因此群速最小值变成 $U+v_-$，三次系数 $\gamma$ 不动，$\Lambda$ 不动。新窗口是 $x=(U+v_-)t+s t^{1/3}$，在其中除去同样的平移量后得到原来的 Airy 极限。若 $U+v_->0$，整张速度范围可能已被背景推向东，代数最小值仍由同一个波数给出。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5 解。** 固定 $s$ 时，位置差 $s t^{1/3}$ 变成 $s(8t)^{1/3}=2s t^{1/3}$；若 $s=0$ 则两次差都为零，窗宽的尺度仍扩大一倍。Airy 自变量不变，振幅的领先比例是 $(8t)^{-1/3}/t^{-1/3}=1/2$。主项不为零的条件让这个比例也描述实际振幅的极限比。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1　解。** 通解为 $C\cosh(k(z+H))+D\sinh(k(z+H))$。底板条件 $F'(-H)=kD=0$ 留下双曲余弦；运动条件给 $Ck\sinh(kH)=-i\omega A$。因而
$$
 F(z)=\frac{-i\omega A}{k\sinh(kH)}\cosh(k(z+H)),\qquad
 F'(z)=-i\omega A\,\frac{\sinh(k(z+H))}{\sinh(kH)} .
$$
后一式在 $z=-H$ 处为零、在 $z=0$ 处为 $-i\omega A$。非零的 $D_0e^{kz}$ 在有限底板上有导数 $kD_0e^{-kH}\ne0$，破坏不可穿透条件；它可以用于底退至负无穷的模型。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2　解。** 动能的表面边界项为 $\rho\phi_t(0)\phi_z(0)=(-\rho g\eta+\sigma\eta_{xx})\eta_t$。其中重力项被 $\partial_t(\rho g\eta^2/2)$ 消掉；余下的项与表面张力储能的导数相加为
$$
 \sigma\eta_{xx}\eta_t+\sigma\eta_x\eta_{xt}
   =\sigma\partial_x(\eta_x\eta_t).
$$
移入向右通量，得到 $\mathcal J_{\rm surf}=-\sigma\eta_x\eta_t$。单色波满足 $\eta_t=-(\omega/k)\eta_x$，故
$\bar{\mathcal J}_{\rm surf}=\sigma(\omega/k)\,\overline{\eta_x^2}=\sigma k\omega |A|^2/2>0$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3　解。** $\frac d{dz}(\overline F F')=|F'|^2+k^2|F|^2$，并且 $F'(-H)=0$。代入 $F'(0)=-i\omega A$ 和 $F(0)=-i\omega A/[k\tanh(kH)]$，动能积分为 $\omega^2|A|^2/[k\tanh(kH)]$。计入平方的周期平均以及 $\rho/2$，得到
$$
 \bar{\mathcal K}=\frac{\rho\omega^2|A|^2}{4k\tanh(kH)}
   =\frac{\rho g|A|^2}{4}+\frac{\sigma k^2|A|^2}{4}.
$$
右侧第一项才是平均重力势能，第二项是不能省掉的平均毛细势能。对于 $k>0$ 和 $\sigma>0$，只统计第一项会严格少算。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4　解。** 将 (29.4) 除以 $\omega/k$，得
$$
 \frac{c_g}{c_p}=\frac12+\frac{\tau k^2}{g+\tau k^2}
                         +\frac{kH}{\sinh(2kH)} .
$$
最后一项在 $kH\to\infty$ 时趋于零，所以深水的表达式为 $1/2+\tau k^2/(g+\tau k^2)$，其中至少一个恢复力系数为正。纯重力 $\tau=0$ 得 $1/2$，纯毛细 $g=0$ 得 $3/2$。如果两个系数都为正，这个深水表达式本身还会随波数变化；不能把深水和纯毛细混成同一个条件。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5　解。** 直接对 $\omega(k)=k c_p(k)$ 求导，得 $c_g-c_p=k c_p'(k)$。若 $c_p(k_1)=c_p(k_2)$，则
$c_g(k_2)-c_g(k_1)=k_2 c_p'(k_2)-k_1 c_p'(k_1)$，而相等的函数值并不保证这两个加权导数相等。实际的例子见下一章：在 $0<B<1/3$ 的曲线上，可取极小点两侧的同一相速，两处导数异号，故较小波数处群速低于这个共同相速，较大波数处群速高于它。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1　解。** 取对数并利用 $\operatorname{sech}^2 q/\tanh q=2/\sinh(2q)$，得到
$$
 q\frac{f_B'}{f_B}=\frac{2Bq^2}{1+Bq^2}+\frac{2q}{\sinh(2q)}-1 .
$$
令 $S=\sinh(2q)$。乘以正量 $S(1+Bq^2)$ 后，右边化为 $Bq^2(S+2q)-(S-2q)$。所以阈值为 $B_*=(S-2q)/(q^2(S+2q))$，小于、等于、大于阈值时原导数分别为负、零、正。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2　解。** 用 $\tanh q/q=1-q^2/3+2q^4/15+O(q^6)$，可得
$$
 f_B(q)=1+(B-\tfrac13)q^2+(\tfrac{2}{15}-\tfrac{B}{3})q^4+O(q^6).
$$
在 $B=1/3$ 时 $f_B=1+q^4/45+O(q^6)$，故开平方得到 $c_p/\sqrt{gH}=1+q^4/90+O(q^6)$。相速度离开长波极限的首个变化是正四次项，而非通常的二次项。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3　解。** 由正系数知 $D(x)>0$。在 $x>0$ 先写
$$
 D(x)^2(A/D)'(x)=\sum_{i,j\ge0}(i-j)a_i b_j x^{i+j-1}.
$$
略去 $i=j$ 的零项，并合并 $(i,j)$ 与 $(j,i)$，这在双和绝对收敛时合法。对每个 $i>j$，合并系数 $(i-j)(a_i b_j-a_j b_i)<0$，因为 $a_i/b_i<a_j/b_j$。因此商的导数严格为负。此处 $a_0=8/6$、$b_0=4$，首比为 $1/3$；$a_1=32/120$、$b_1=8/6$，次比为 $1/5$。若漏掉分母额外的 $2q$，首比就会被算错。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4　解。** 令 $\delta=1/3-B>0$。$B_*$ 严格下降且在零端趋向 $1/3$，所以 $\delta\to0$ 时相应 $q_*\to0$，并满足 $\delta=(2/45)q_*^2(1+O(q_*^2))$。取正平方根得 $q_*\sim\sqrt{45\delta/2}$。另一端 $B\downarrow0$ 迫使 $q_*\to\infty$，此时 $Bq_*^2=(\sinh(2q_*)-2q_*)/(\sinh(2q_*)+2q_*)\to1$，故 $q_*\sim B^{-1/2}$。还原量纲，$k_*=q_*/H\sim1/(H\sqrt B)=\sqrt{g/\tau}$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5　解。** $f_B$ 在 $q_*$ 左边严格下降、右边严格上升。$q\le q_*/2$ 时 $f_B(2q)-f_B(q)<0$；$q\ge q_*$ 时差为正。在 $(q_*/2,q_*)$ 内，第一项严格增加、第二项严格减少，所以差连续且严格增加，并在两端异号，恰有一个零点。该条件等价于 $\omega(2k)-2\omega(k)=0$，只排除了线性频率失配。要判断二次谐波能否增长，还需给出非线性耦合项，检查其是否产生有效驱动，不能从匹配条件单独得出结论。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1　解。** 内部式代入模态给
$$
 ik(U-c)\left[-k^2\phi+\frac{f_0^2}{N^2}\phi''\right]=0 .
$$
$k>0$，且若 $c$ 非实则 $U-c$ 不可能为零；在这一步才能不考虑实临界层，得 $\phi''=(kN/f_0)^2\phi$。边界式给 $ik[(U(\pm H)-c)\phi'(\pm H)-\Lambda\phi(\pm H)]=0$。消去 $ik$ 只需 $k>0$，不需要 $c$ 非实。真正被置零的是内部扰动位涡，边界导数乘 $f_0$ 所代表的边界浮力并未被置零。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2　解。** 记 $s=\sinh\chi,\ d=\cosh\chi$，顶边的条件为
$[(1-C)\chi s-d]A+[(1-C)\chi d-s]B=0$；底边的条件为
$[(1+C)\chi s-d]A+[-(1+C)\chi d+s]B=0$。两式相加除以二得到 $(\chi s-d)A-C\chi d B=0$；顶减底再除以二得到 $-C\chi s A+(\chi d-s)B=0$。底边 $U$ 和 $\sinh$ 同时换号，都要保留才会得到这个矩阵。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3　解。** $\chi\tanh\chi$ 在正半轴上的导数 $\tanh\chi+\chi\operatorname{sech}^2\chi>0$，且在零、无穷两端分别趋于零和无穷，因此只一次等于一。整深度 $2H$ 下的无量纲临界波数是 $k_c(2H)N/f_0=2\chi_c$。量纲波数 $k_c=\chi_c f_0/(NH)$，对应波长 $\lambda_c=2\pi NH/(\chi_c f_0)$。这里波长小于 $\lambda_c$ 的波不指数增长，正好在 $\lambda_c$ 处是截断。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4　解。** $\coth(2\chi)=1+O(e^{-4\chi})$，所以 $C^2=(1-1/\chi)^2+O(e^{-4\chi}/\chi)$。对大的 $\chi$，$1-1/\chi$ 正且远离零，取两个平方根得到所求。上边界半空间给 $c_+=U_0-\Lambda/\alpha=U_0(1-1/\chi)$；下边界半空间给 $c_-=-U_0+\Lambda/\alpha=-U_0(1-1/\chi)$。它们恰是两支的首项。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5　解。** $\Delta_h$ 的模态值为 $-(k^2+\ell^2)$，因此 $\alpha=(N/f_0)\sqrt{k^2+\ell^2}$。两个界面项都来自 $\partial_x$，仍有同一个 $ik$ 可约掉，所以速度的色散式仍用同一个 $\chi=\alpha H$。若 $\kappa=\sqrt{k^2+\ell^2}$ 固定，$\operatorname{Im}c$ 不因方向改变；时间增长率是 $k\operatorname{Im}c$，在失稳区随 $k/\kappa$ 增大而增大，并在 $\ell=0$ 时最大。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1　解。** 导数条件给
$$
 A=\frac{p_+-p_-}{2\alpha\sinh\chi},\qquad
 B=\frac{p_++p_-}{2\alpha\cosh\chi}.
$$
在顶边，$\psi(H)=\frac1{2\alpha}[\coth\chi(p_+-p_-)+\tanh\chi(p_++p_-)]$；底边仅将第二项减去。利用
$\coth\chi+\tanh\chi=2\coth(2\chi)$ 与 $\coth\chi-\tanh\chi=2\operatorname{csch}(2\chi)$，得到 (32.1)。所以底边中 $p_+$ 的系数是 $+\operatorname{csch}(2\chi)/\alpha$。这个正号与顶边中 $p_-$ 的负号配对。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2　解。** 在给定的展开取 $u=2\chi$，减去 $\chi^2+1$ 后得到
$G(\chi)=\chi^2/3-16\chi^4/45+O(\chi^6)$。所以
$$
 \lim_{k\downarrow0}\frac{\sigma(k)}{k}
 =\lim_{k\downarrow0}\operatorname{Im}c(k)=\frac{\Lambda H}{\sqrt3},
 \qquad
 \lim_{k\downarrow0}\sigma(k)=0.
$$
相速度虚部有非零长波极限，不意味着时间增长率也有同样极限。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3　解。** 令 $x=t^2$，分子、分母都先除 $t^3$，得 $A(x)=\sum_j a_j x^j$、$B(x)=\sum_j b_jx^j$，其中 $a_j=2^{2j+3}/(2j+3)!$、$b_j=2^{2j+2}/(2j+2)!$。商的导数乘 $B(x)^2$ 后，是
$$
 \sum_{i,j\ge0}(i-j)a_i b_j x^{i+j-1}
 =\sum_{i>j}(i-j)(a_i b_j-a_j b_i)x^{i+j-1}.
$$
跳过 $i=j$ 的零项。对 $i>j$，$a_i/b_i<a_j/b_j$，且 $b_i,b_j>0$，故右边每项严格负。幂级数及导数在紧区间内绝对收敛，所以配对合法。$J$ 严格递减，只一次等于 $1/2$，故 $G'(\chi)$ 也只在一处为零。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4　解。** 写矩阵为 $\mathsf A=\begin{pmatrix}d&b\\-b&-d\end{pmatrix}$，$b=\operatorname{csch}(2\chi_c)/\chi_c>0$，且 $d^2=b^2$。所以
$$
 p(t)=\begin{pmatrix}1\\0\end{pmatrix}
       -ikU_0t\begin{pmatrix}d\\-b\end{pmatrix}
$$
确有非零线性项。另一方面 $\mathsf A(b,-d)^{\mathsf T}=0$，直接从核方向出发则保持不变。存在这种线性增长并不等同于有正实部的时间特征值。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5　解。** 最优波数 $k_m=\chi_m f_0/(NH)\simeq1.606\times10^{-6}\,\mathrm{m}^{-1}$，波长 $2\pi/k_m\simeq3.91\times10^6\,\mathrm m$（约 $3910\,\mathrm{km}$）。最大增长率 $\sigma_m\simeq0.30982 f_0\Lambda/N=3.10\times10^{-6}\,\mathrm{s}^{-1}$，倒数约 $3.23\times10^5\,\mathrm s$，即约 $3.74$ 天。$H$ 是半深度，等价用整层厚度时需把峰值无量纲波数也乘二。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

$q$ 是压强，单位 $\mathrm{N\,m^{-2}}$；$w$ 用 $\mathrm m$，因而 $K$ 需为 $\mathrm{N\,m^{-3}}$。$w^{(4)}$ 的单位为 $\mathrm{m^{-3}}$，所以 $D$ 用 $\mathrm{N\,m}$，与 $EH^3$ 一致。故 $\ell=(D/K)^{1/4}$ 是长度。因为全线上的 Dirac 测度密度 $\delta_0$ 量纲为 $\mathrm{m^{-1}}$，$P$ 是沿载荷线单位长度承受的力，单位 $\mathrm{N\,m^{-1}}$；若均匀载荷只沿长度 $L$ 的线段分布，总力才是 $PL$。本章的柱面弯曲假设把沿线方向积分除以了长度。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

由 $D/\ell^4=K$，两波数的响应分母分别为 $2K$、$17K$，所以低波数与高波数的位移振幅之比为 $17/2$。弯曲项在两分量分别承担载荷振幅的 $K/(2K)=1/2$、$16K/(17K)=16/17$，其余为浮力承担。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

记 $[f]=f(0+)-f(0-)$，并假定两侧的所需单侧迹存在。逐次分布求导，四阶导数的集中项为
$$
 [G''']\delta_0+[G'']\delta_0'+[G']\delta_0''+[G]\delta_0'''.
$$
$KG$ 不产生这些集中项，故匹配单位 $\delta_0$ 要求前三个函数迹 $G,G',G''$ 连续，且 $D[G''']=1$。取全线积分，四阶导数的总贡献为零（可以用趋向常数 $1$ 的光滑截断，并用 $G$ 的指数衰减），因而 $K\int G=1$。这限制的是带符号面积：中心正面积可以超过两侧负面积之和，所以不意味着 $G$ 点点非负。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

$a x_0=3\pi/4$，因此 $\ell=4x_0/(3\pi\sqrt2)$，从而
$$
 D=K\left(\frac{2\sqrt2\,x_0}{3\pi}\right)^4 .
$$
固定 $K$，微分给 $dD/D=4\,dx_0/x_0$，因此小的相对距离误差在一阶放大为四倍。若 $K$ 也有误差，其一阶相对变化应另加到右侧。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

令 $M_i=Q_i/W_i$，模型要求 $M_i=D k_i^4+K$。两式相减后，
$$
 D=\frac{M_2-M_1}{k_2^4-k_1^4},\qquad K=M_1-Dk_1^4 .
$$
数据若给出非正的 $D$ 或 $K$，就不符合本章的正刚度模型。单一波数只确定 $D k_1^4+K$ 的组合；即使要求两参数为正，仍有整段可能的参数对。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

$V=(W+Bz)e^{kz}$，$U=iV'/k$，$p=2\eta B e^{kz}$。因此
$$
 \sigma_{xz}(0)=\eta(U'(0)+ikV(0))=2i\eta(B+kW),
 \qquad \sigma_{zz}(0)=2\eta k W.
$$
无切向应力给 $B=-kW$。若无滑动且板无水平运动，$U(0)=i(B+kW)/k=0$，也给相同的 $B$。给定墙上的非零水平速度 $U_0$ 时则为 $B=-kW-ikU_0$。切向牵引会变，但法向应力对 $B$ 无依赖。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

写 $A=Dk^4+K$、$r=A/(2\eta|k|)$。在加载段，以零初值解一阶常系数方程，$\widehat w(t)=Q(1-e^{-rt})/A$。卸载时位移连续，之后
$$
 \widehat w(t)=\frac{Q}{A}(1-e^{-rt_1})e^{-r(t-t_1)}\qquad(t\ge t_1).
$$
$Q/A$ 只是持续加载的稳态；当 $r t_1$ 不是很大，因子 $1-e^{-rt_1}$ 明显小于一，卸载后从较小的初值回弹。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

对一个复幅度 $W=\widehat w(k,t)$，定义 $E_k=(Dk^4+K)|W|^2/2$。分别令 $Dk^4+K=A$、$2\eta|k|=B$。由 $B\dot W+AW=Q$ 乘 $\overline{\dot W}$ 取实部得
$$
 \frac{dE_k}{dt}=\operatorname{Re}(Q\overline{\dot W})-B|\dot W|^2 .
$$
右端第一项是向下的载荷对向下速度做功，第二项由流体牵引担任阻力而总是耗散。自由回弹时失去的能量恰是这一耗散。若合回到实空间，则对全 Fourier 轴积分并乘逆 Fourier 的系数 $1/(2\pi)$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

由 (34.2)，$\Lambda_*=2\pi(3D/K)^{1/4}$，$\tau_*=(3\eta/(2K))(K/(3D))^{1/4}$。固定 $K,\eta$ 时依次为 $D^{1/4},D^{-1/4}$ 倍的幂律；固定 $D,\eta$ 则依次为 $K^{-1/4},K^{-3/4}$。加大波长会减小波数；在足够小波数下 $\tau(k)\sim 2\eta k/K$，反而随波长加大而减小。在这里板的重力恢复系数未变小，而半空间的法向阻尼系数正在变小。恰为匀速整面移动的零波数不属于衰减的 Stokes 模态。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

设 $a=r''(k_*)>0$、$r_*=r(k_*)$。两个极小点附近的 $|\widehat w_0(k)|^2$ 分别以 $|\widehat w_0'(\pm k_*)|^2(k\mp k_*)^2$ 为领先项。换元 $y=\sqrt{t}(k\mp k_*)$ 后这个平方多出 $t^{-1}$，而 $\int_{\mathbb R}y^2 e^{-a y^2}\,dy=\sqrt\pi/(2a^{3/2})$。因此
$$
 \|w(t)\|_2^2\sim
 \frac{e^{-2r_*t}}{2\pi}
 \frac{\sqrt{\pi}}{2(a t)^{3/2}}
       \big(|\widehat w_0'(k_*)|^2+|\widehat w_0'(-k_*)|^2\big).
$$
消失的是原本 $t^{-1/2}$ 项的两个点值系数，不是极小衰减率。局部 Taylor 余项可用 $\widehat w_0$ 的一阶上界和 $r-r_*$ 的正二次下界控制，外部仍指数次要。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$x=\sin\varphi$ 给 $dx=\cos\varphi\,d\varphi$、$\partial_\varphi=\cos\varphi\,\partial_x$。所以
$$
    (\cos\varphi)^{-1}\partial_\varphi
                     (\cos\varphi\,\partial_\varphi T)
                  =\partial_x[(1-x^2)T_x].
$$
按球面平均的权重 $dx/2$ 积分，结果是两端 $(1-x^2)T_x$ 跳跃量的一半。无通量条件使这两端都为零，证明改变纬向输运不等于改变球面总热量。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

均值为 $(12-3)/2=9/2$。$P_2$ 的未归一系数为 $12(-1/2)/(2+6/4)=-12/7$。因为 $P_2(0)-P_2(1)=-3/2$，赤道减极地的温差为 $18/7$。上调 $D$ 会改变这个温差，却不会改变 $9/2$ 的均值。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

均值为零排除 $\ell=0$，最慢剩下 $\ell=1$，衰减率是 $(B+2D)/C$。若差为偶函数，又排除所有奇数 $\ell$，最慢的是 $\ell=2$，速率 $(B+6D)/C$。分别让初始差为 $P_1$ 或 $P_2$，它们只沿自己的模式衰减，恰得到各自的指数率，故对对应整个输入类无法统一取更快指数。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

设 $b_\ell=B+D\ell(\ell+1)>0$，用复记号求 $C\dot T_\ell+b_\ell T_\ell=Ue^{i\omega t}$ 的特解，得 $Ue^{i\omega t}/(b_\ell+iC\omega)$。取实部后振幅为 $U/\sqrt{b_\ell^2+(C\omega)^2}$，温度相对于输入的相位滞后是 $\arctan(C\omega/b_\ell)$。初值造成的附加项会指数衰减。$\ell=0$ 有 $b_0=B$，因此 $D$ 对均值模式的周期振幅和相位均无影响。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

从 (35.3) 对所有 $\ell>N$ 求模平方和，
$$
      \sum_{\ell>N}\frac{|F_\ell|^2}{[B+D\ell(\ell+1)]^2}
        \le \frac{\sum_{\ell>N}|F_\ell|^2}{[B+D(N+1)(N+2)]^2}.
$$
取平方根即得 (35.4)。在 $D>0$ 时，若非零尾部仅有 $\ell=N+1$ 一个模式，求和的不等式处处取等。$\ell\le N$ 的 $F_\ell$ 可以任意，因为两边都只比较高阶尾部。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

积分 $\tfrac12(3x^2-1)$ 得
$$
               I(\eta)=(1+\sigma/2)\eta-\tfrac{\sigma}{2}\eta^3 .
$$
$I(0)=0,I(1)=1$，且 $I'=S\ge1-\sigma>0$。全冰均温是 $(Qa_c-A)/B$，无冰均温是 $(Qa_w-A)/B$，无冰比全冰高 $Q\Delta a/B$。由式 (36.2) 看不到 $D$，因为均值热交换只重排原来的热量。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$a_*=3/5$、$\Delta a=2/5$，$S(x)=5/4-3x^2/4$。代入 $K$ 得
$$
                 K(\eta)=0.95+0.25\eta-0.45\eta^2-0.05\eta^3.
$$
$K(0)=0.95,\ K(0.1)=0.97045,\ K(0.5)=0.95625$。故所述两个开区间各有一根；$K''<0$，整条曲线至多与该水平线相交两次。两根间曲线在水平线上方，第一根处斜率为正，第二根处斜率为负。由线性化，第一根不稳定、第二根局部渐近稳定。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

稳定的是 $\eta_+$。在极大值右边，$|K'(\eta_+)|\sim |K''(\eta_*)|(\eta_+-\eta_*)$，因为 $K'(\eta_*)=0$ 且二阶导不为零。恢复率的绝对值为 $\gamma Q|K'(\eta_+)|/(B+D)$。将 (36.5) 代入并取倒数，线性恢复时间为
$$
      t_{\rm rec}\sim
      \frac{B+D}{\gamma\sqrt{2Q_*K_*|K''(\eta_*)|}}\,(Q-Q_*)^{-1/2}.
$$
它指足够小扰动的线性化衰减时间，并非断言任意远的初值都以这一时标回到平衡。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

在规定的钳位模型中，$QK(0)-\Theta<0$ 使右方附近的冰线向零走，在零处被钳住，从而全冰状态局部吸引。严格不等式的边界是 $Q_{\rm ice}=\Theta/K(0)$；因 $K_* > K(0)>0$，有 $Q_{\rm ice}>Q_*=\Theta/K_*$。故在 $Q_*$ 上方的一段区间，新的稳定内点已出现，但从全冰状态或其足够近的初值出发仍可留在全冰。等号处在本章假设下 $K'(0)>0$，所以稍离开零就会向正方向走；不能再称零对邻域初值有吸引力。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

对常数，两种输运都是零。$P_2$ 的半球均值为零，故均值交换给 $-D P_2$；球面扩散给 $-6D_{\rm diff}P_2$，取 $D=6D_{\rm diff}$ 后两者一致。$P_4$ 的半球均值也为零，交换仍只给 $-6D_{\rm diff}P_4$，而扩散按 $4\cdot5$ 给 $-20D_{\rm diff}P_4$。阶跃反照率会引入超出前两个模式的纬向成分，不应因为前两个模式恰相同，就把两种完整模型的冰线温度视为同一个函数。

</div>

## 第三十七章

[返回第三十七章](37_equatorial_beta_plane_hermite_modes_and_rossby_cubic.md#习题)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$\partial_{t_{\rm ph}}=T_{\rm e}^{-1}\partial_t$、$\partial_{x_{\rm ph}}=L_{\rm e}^{-1}\partial_x$，$g\eta=c\phi$。动量式乘 $T_{\rm e}$ 后，偏转项乘 $\beta L_{\rm e}T_{\rm e}=1$，压力梯度乘 $cT_{\rm e}/L_{\rm e}=1$。质量式乘 $gT_{\rm e}/c$ 后，散度系数为 $gH T_{\rm e}/(cL_{\rm e})=1$。若 $H$ 放大到 $16H$，$c$ 放大为四倍，$L_{\rm e}=\sqrt{c/\beta}$ 放大为两倍，而 $T_{\rm e}=1/\sqrt{\beta c}$ 变为一半。同一个无量纲纬向模态的物理宽度随 $L_{\rm e}$ 变化。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

由 $-i\omega U+ik\Phi=yV$ 和 $ikU-i\omega\Phi=-V'$，解得 $U=i(\omega yV-kV')/D$、$\Phi=i(kyV-\omega V')/D$，$D=\omega^2-k^2$。在 $yU+\Phi'=i\omega V$ 里，$\Phi'$ 的 $(yV)'=V+yV'$ 给出 $kV$；其余 $kyV'$ 恰与 $yU$ 的交叉项消去。于是
$$
 \omega(y^2V-V'')+kV=\omega D V,
$$
除以 $\omega$ 后系数为 $D-k/\omega$。当 $\omega=-k$，求 $U,\Phi$ 的矩阵行列式已为零，不能因为最后写出的标量式表面仍有意义，就用它判断原三行方程。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

用 $h_0'=-y h_0$，$\tfrac{1}{\sqrt2}A^*h_0=\sqrt2y h_0=h_1$。再用 $A^*h_1=2h_2$，得到 $h_2=(2y^2-1)h_0/\sqrt2$。$V=h_1$ 是奇函数，而 $yV,V'$ 都是偶函数，从 (37.2) 可知 $U,\Phi$ 均为偶函数。因此赤道上南北速度振幅 $V(0)=0$，不能由对称性说东西流速 $U(0)$ 也为零。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$n=1$ 时 $F=\omega^3-(k^2+3)\omega-k$。$k=0$ 的根是 $0,\pm\sqrt3$，且每个根处 $F_k=-1$、$F_\omega=3\omega^2-3$。所以三个斜率为 $-1/3,1/6,1/6$，读出
$$
 \omega_{\rm R}=-k/3+O(k^3),\qquad
 \omega_\pm=\pm\sqrt3+k/6+O(k^2).
$$
两支惯性重力波在沿赤道波数很小时仍有有限非零频率；只有中央 Rossby 支的频率随波数本身趋零。这里是对色散支取极限，并不先把 $k=0,\omega=0$ 代进消元式。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

令 $N=2n+1$。隐式求导给
$$
 \omega_{\rm R}'=\frac{2k\omega_{\rm R}+1}{3\omega_{\rm R}^2-k^2-N}.
$$
中央根是简单根，分母为三次式对 $\omega$ 的导数，在三根由小到大排列的中央处严格负。分子为零时 $\omega_{\rm R}=-1/(2k)$；代回三次式得
$$
 k^4-Nk^2+\tfrac14=0,\quad
 k^2=\frac{N\pm\sqrt{N^2-1}}2.
$$
必须再检查 $-k<\omega_{\rm R}<0$，在候选上等价于 $k^2>1/2$，只剩加号。对较小的 $k$，$\omega_{\rm R}\sim-k/N$，分子趋于 $1$，群速为负；对很大的 $k$，$\omega_{\rm R}\sim-1/k$，分子趋于 $-1$，群速为正。因为唯一可行的零点已经找到，中间不会再次反号。

</div>

## 第三十八章

[返回第三十八章](38_equatorial_kelvin_yanai_and_exceptional_dispersion.md#习题)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

令 $V=0$ 后，第一条动量和质量式给 $\omega U=k\Phi$、$\omega\Phi=kU$。若 $k\ne0$，非零模必须有 $\omega^2=k^2$。当 $\omega=k$，$U=\Phi$，南北方程给 $\Phi'+y\Phi=0$，所以 $\Phi$ 正比于 $e^{-y^2/2}$ 并可积。当 $\omega=-k$，$U=-\Phi$，南北方程变为 $\Phi'-y\Phi=0$，形状 $e^{+y^2/2}$ 不在 $L^2$。由此 Kelvin 模的方向只能向东。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$n=1$ 时 $\sqrt{n+1}=\sqrt2,\sqrt n=1$，三维矩阵的特征多项式是
$$
  (\omega-k)\big[\omega(\omega+k)-1\big]-2(\omega+k)
  =\omega^3-(k^2+3)\omega-k .
$$
$n=0$ 时不存在 $Q=q h_{-1}$；若形式上把它保留，就会给本不存在的自由度一个频率 $-k$。合法二维多项式 $\omega^2-k\omega-1$ 在 $\omega=-k$ 处等于 $2k^2-1$，故仅 $k=\pm1/\sqrt2$ 时该值恰落在一条合法支上。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

由 $\omega(\omega-k)=1$，原方程有 $U=\Phi=i\omega\,y h_0$。当 $k=1/\sqrt2,\omega=-1/\sqrt2$，两者都为 $-i y h_0/\sqrt2$，无奇异。用 $h_0'=-y h_0$，
$$
 yU+\Phi'=-\frac{i}{\sqrt2}(y^2h_0+(1-y^2)h_0)
         =-\frac{i}{\sqrt2}h_0=i\omega V ,
$$
正是第二条 Fourier 动量式。在这里 $\omega-k=-\sqrt2$ 本来也不为零；问题只在把虚假的额外根当成新模式。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

二维块只有 $P,W$ 两个分量，$p=\omega w$，故 (38.5) 给速度 $\omega^2/(1+\omega^2)$。直接求导得
$$
 \omega'=\frac{\omega}{2\omega-k}
        =\frac{\omega^2}{1+\omega^2},
$$
后一式用 $k=\omega-1/\omega$。$k>0$ 时负根有 $\omega/k<0$，但是群速严格正，能量向东。又 $\omega_-=-1/k+O(k^{-3})$，故群速为 $k^{-2}+O(k^{-4})$；两个方向可以相反，且不需要有摩擦或背景流。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

在 $k=0$ 的三维块可取
$$
 (p,q,w)=(\sqrt n,-\sqrt{n+1},0).
$$
第三行的两项正好抵消，前两行为零，故这是零模。$V=-iW=0$，但 $U=(P+Q)/\sqrt2$ 与 $\Phi=(P-Q)/\sqrt2$ 有非零的纬向结构。对于 $k\ne0$，三维块的特征多项式在 $\omega=0$ 时值为 $-k$，二维块在此值为 $-1$，Kelvin 频率为 $k$；没有任一块允许零根。Hermite 完备性于是排除其他平方可积零模。曾经除以 $\omega$ 的式子在零频根本不等价于原系统，无法独自证明这点。

</div>

## 第三十九章

[返回第三十九章](39_shallow_water_polarization_and_berry_curvature.md#习题)

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

零频的前两行给 $ifV=-k_x\Phi$ 和 $-ifU=-k_y\Phi$，故
$$
 U=-\frac{i k_y}{f}\Phi,\qquad V=\frac{i k_x}{f}\Phi .
$$
于是 $ik_xU+ik_yV=0$，第三行也成立。令 $\Phi=if$，振幅为 $(k_y,-k_x,if)^T$，恰是 $S^*\boldsymbol d$；除以 $|\boldsymbol d|$ 就是 $S^*n$。若 $\Phi=0$ 则前两行迫使 $U=V=0$，所以非零解恰为这一条线。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$\omega=|f|$ 时 $\Phi=0$ 且 $V=-i\,\operatorname{sgn}f$。取 $e^{-i|f|t}$ 的实场约定，得到
$$
 u(t)=\cos(|f|t),\qquad v(t)=-\operatorname{sgn}(f)\sin(|f|t).
$$
$t=0$ 两者都向东，$\dot v(0)=-f$。在东西向右、南北向上的平面，$f>0$ 的初始转动向南，是顺时针；$f<0$ 的转动向北，是逆时针。两者频率都等于 $|f|$，所以必须比较速度分量间的相位才分得出。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

球坐标标架在圈上给 $\oint\mathcal A_m=2\pi m\cos\theta_0$。球冠曲率积分为
$$
 -2\pi m\int_0^{\theta_0}\sin\theta\,d\theta
 =2\pi m(\cos\theta_0-1).
$$
两者相差 $2\pi m$。球坐标标架没有覆盖球冠的北极，不能直接用它对整块球冠套 Stokes。将单位态乘 $e^{i m\varphi}$，联络改为 $m(\cos\theta-1)d\varphi$，在北极可延伸；用这一标架的圈积分就等于球冠积分。作为模 $2\pi$ 的闭路相位，两种计算一致。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

极坐标径向积分给
$$
 \mathscr C_m(R)=m\int_0^R fr(r^2+f^2)^{-3/2}\,dr
 =m\operatorname{sgn}f-\frac{m f}{\sqrt{R^2+f^2}}.
$$
令它等于 $m\operatorname{sgn}f/2$，得到 $\sqrt{R^2+f^2}=2|f|$，所以 $R=\sqrt3\,|f|$。$f$ 换号使曲率到处换号，带标号 $m$ 与半数半径不变。这不是波数中位数的统计假设，只是径向曲率积分的半值。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

在 $(R,0)$ 射线上 $n\to(0,-1,0)$，而在 $(0,R)$ 上 $n\to(1,0,0)$。因此 $(P_0)_{11}$ 的极限分别是 $0,1$，$(P_m)_{11}$ 的极限分别是 $1/2,0$。这排除三个波带各自在裸平面无穷远的单点延伸，与哪种相位选取无关。

另取参数向量 $p=(k_x,k_y,f)$，令 $p$ 在半径 $\ell>0$ 的外定向球面上。矩阵 $L$ 满足 $\boldsymbol d=Lp$、$L^TL=I$ 和 $\det L=-1$。若 $\omega_{S^2}$ 是单位球面积形式，方向映射 $p\mapsto Lp/\ell$ 将其拉回为 $-\ell^{-2}$ 倍的外定向参数球面积形式。由 (39.6)，$\int\mathcal F_m=(-m)(-\ell^{-2})4\pi\ell^2=4\pi m$，归一化为 $2m$。面积的 $\ell^2$ 与拉回的 $\ell^{-2}$ 抵消；这里不需要加任何无穷远补点。

</div>

## 第四十章

[返回第四十章](40_odd_viscosity_compactification_and_wave_chern_numbers.md#习题)

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

乘三式以 $u,v,\phi$ 后相加，常系数 Coriolis 两项抵消。压力项和质量项合起来给 $-\nabla\cdot(\phi(u,v))$，新项给 $\nu(u\Delta v-v\Delta u)=\nu\nabla\cdot(u\nabla v-v\nabla u)$，因为两组一阶导数的内积也抵消。因此
$$
 \partial_t\frac{u^2+v^2+\phi^2}{2}
 +\nabla\cdot\left(\phi(u,v)-\nu(u\nabla v-v\nabla u)\right)=0.
$$
整平面衰减条件保证无穷远的总边界通量趋零；周期盒子的对应面通量成对抵消。在两种情况下积分能量都守恒，局部通量则可以被新项改变。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

按 $(+,+),(+,-),(-,+),(-,-)$ 排列，(40.4) 给
$$
 (-2,0,2),\qquad (0,0,0),\qquad (0,0,0),\qquad (2,0,-2).
$$
若 $\nu<0$ 固定，$f$ 从负变正时，第一个与第三个分量分别从 $2,-2$ 变为 $0,0$。过渡点 $f=0,\boldsymbol k=0$ 有三重交点；任何 $r>0$ 的频率绝对值至少为 $r$，所以不会在别处闭合。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

令 $x=r^2$，频率平方是凸函数 $\nu^2x^2+(1-2f\nu)x+f^2$。若 $2f\nu\le1$，在 $x\ge0$ 的最小值为 $f^2$，故间隙为 $|f|$。若 $2f\nu>1$，极小点和间隙为
$$
 r_\ast^2=\frac{2f\nu-1}{2\nu^2},\qquad
 \sqrt{f^2-\frac{(2f\nu-1)^2}{4\nu^2}}
 =\frac{\sqrt{4f\nu-1}}{2|\nu|}.
$$
这时 $f,\nu$ 同号，但 $r_\ast^2=f/\nu-1/(2\nu^2)$ 严格小于 $b(r)=0$ 处的 $f/\nu$。在极小点上 $b(r_\ast)=1/(2\nu)$，并没有换号。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

在 $R=\sqrt{f/\nu}$ 处，$b(R)=0$，所以 $\mathscr C_{+1}(R)=1$，与 $\nu$ 大小无关。取 $R=\rho/\nu$ 时，
$$
 \mathscr C_{+1}(\rho/\nu)
 =1-\frac{f\nu-\rho^2}{\sqrt{\rho^2+(f\nu-\rho^2)^2}}
 \longrightarrow 1+\frac{\rho}{\sqrt{1+\rho^2}}.
$$
相对于裸模型的全平面通量 $1$，正奇黏性增加 $1$。在第二种缩放中，等式 $\rho/\sqrt{1+\rho^2}=1/2$ 的唯一正解是 $\rho=1/\sqrt3$。因此达到差额一半的半径按 $\nu^{-1}$ 长大，而不是换号圆的 $\nu^{-1/2}$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

在 $r>0$ 处频率平方至少为 $r^2$，在 $r=0$ 处是 $f^2>0$，故任何 $\tau$ 不会使有限波数闭隙。除以 $r^2$ 后，(40.2) 的第三个未归一化分量变成
$$
 \nu-f|\boldsymbol K|^2-\tau g\frac{|\boldsymbol K|^2}{1+|\boldsymbol K|^2},
$$
前两个仍是 $(K_y,-K_x)$。它在 $\boldsymbol K=0$ 取值 $\nu\neq0$，归一化后光滑。曲率 (40.6) 的全平面积分是两个端点的 $\cos\theta$ 之差乘 $m$，端点仍分别是 $-\operatorname{sgn} f$ 和 $\operatorname{sgn}\nu$，所以不依赖 $\tau$。若改让 $\nu$ 穿过零，有限波数的避免相交仍成立，但在 $\nu=0$ 时 $b_\tau(r)$ 有界，$n$ 在大波数沿不同方向趋于不同的赤道点。紧化球面上的连续变形在这一步失效，Chern 数可以因而改变。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

在 $x\neq0$ 处，$K_D''=K_D/L_D^2$。因为 $K_D$ 连续，分布一阶导数就是分段的一阶导数；它由 $1/(2L_D^2)$ 跳到 $-1/(2L_D^2)$，所以二阶导数额外含有 $-L_D^{-2}\delta_0$。乘以 $-L_D^2$ 后便有 $(1-L_D^2\partial_x^2)K_D=\delta_0$。另一方面
$$
 \widehat K_D(k)=\frac1{L_D}\int_0^\infty e^{-x/L_D}\cos(kx)\,dx
 =\operatorname{Re}\frac{1}{1+ikL_D}=\frac1{1+L_D^2k^2}.
$$
它非零，故能唯一反演平方可积的方程右端。直接积分 $\int K_D=1$，而 $K_D\ge0$，所以非负可积初值经卷积仍非负，且由 Tonelli 定理高度积分保持不变。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

写 $L=L_D$。当 $x\ge0$ 时，将卷积积分按 $y\in(-\infty,0),(0,x),(x,\infty)$ 分段，三项分别是 $(A/4)e^{-x/L}$、$(Ax/(2L))e^{-x/L}$ 和 $(A/4)e^{-x/L}$。利用偶性得到
$$
 \eta_{\mathrm b}(x)=\frac A2\left(1+\frac{|x|}{L}\right)e^{-|x|/L}.
$$
原高度的平方积分是 $A^2L$。平衡能量按 (41.4) 的分子为
$$
 \int h\eta_{\mathrm b}=A^2\int_0^\infty(1+x/L)e^{-2x/L}\,dx
 =A^2( L/2+L/4).
$$
因此 $R[h]=3/4$，而 $\eta_{\mathrm b}(0)/h(0)=1/2$。一个是能量积分比，一个是中心的点态高度比，两者并不相等。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

由 (41.5)，中心比为 $1-e^{-a/(2L_D)}$。两段平台外的总平衡高度积分是
$$
 2A\sinh(a/(2L_D))\int_{a/2}^\infty e^{-x/L_D}\,dx
 =AL_D(1-e^{-a/L_D}).
$$
当 $a=L_D$ 时，中心比约为 $0.39347$，能量比为 $e^{-1}\approx0.36788$。平衡高度的积分仍是 $Aa$，在这个特殊平台例子中，外部积分除以 $Aa$ 恰为 $1-R(a)$，因为 $h$ 在平台内是常数，(41.4) 的分子只积分其内部高度。这种等式不表示波能量就是平台外的平衡高度积分；两个量的量纲就不相同，也不适用于任意初始形状。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

两平台平方积分都为 $A^2a$，它们的支撑至多交于一个端点，所以 $\|h_1\pm h_2\|_2^2=2A^2a$。记 $L=L_D$，用 $y\ge x$ 计算交叉积分：
$$
 \begin{aligned}
 I_{12}&=\langle h_1,K_D*h_2\rangle\\
 &=\frac{A^2}{2L}\left(\int_0^a e^{x/L}\,dx\right)
 \left(\int_{a+D}^{2a+D}e^{-y/L}\,dy\right)\\
 &=\frac{A^2L}{2}e^{-D/L}(1-e^{-a/L})^2.
 \end{aligned}
$$
核对称使另一个交叉项相同，故
$$
 R[h_1\pm h_2]=R(a)\pm\frac{L}{2a}e^{-D/L}(1-e^{-a/L})^2 .
$$
两者之差是 $L e^{-D/L}(1-e^{-a/L})^2/a$，严格正且随 $D$ 指数减小。相隔很远时两者都趋于同一单平台份额，说明平衡投影的交叉影响被指数核抑制；全空间的线性叠加本身并没有失效。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

位涡是 $v_0'-f\eta_0/H$，故选 $\eta_0=Hw'/f$ 即得零位涡。平衡部分中的高度必须满足 $(1-L_D^2\partial_x^2)\eta_{\mathrm b}=0$。Fourier 乘子处处为正，有限能量下仅有零解，平衡速度也是零。全部能量因此位于波部分，且初始能量严格正（因为 $w\neq0$）。

紧支撑的非零光滑 $w$ 不可能导数恒为零，故同一个 $\eta_0$ 也是非零平方可积函数。将初始速度改为零以后，初始位涡变为 $-f\eta_0/H$，平衡高度是 $K_D*\eta_0$，由 (41.4) 知它持有严格正但小于总能量的份额。这显示单独知道高度形状不足以判定是否有平衡残余。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

令 $Q=-M^2/\omega^2$ 与 $S=-iM/\omega$。给定等式推出 $Q^*=Q,S^*=S$、$M^4=-\omega^2M^2$，所以 $Q^2=Q,S^2=Q,QS=SQ=S$。于是
$$
 P_0=I-Q,\qquad P_+=(Q+S)/2,\qquad P_-=(Q-S)/2.
$$
由这些关系，三者各自平方等于自身，每对不同者乘积为零，且自伴并相加为 $I$。$MP_0=0$；又 $MQ=M$、$MS=i\omega Q$ 和 $M=i\omega S$，故 $MP_\pm=\pm i\omega P_\pm$。在 $k=0$，$M^2$ 为对角矩阵 $\operatorname{diag}(-f^2,-f^2,0)$，故 $P_0=\operatorname{diag}(0,0,1)$。均匀高度是平衡，两分量均匀速度构成惯性振荡。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

每一支波可以写成引理 42.1 的积分或其负相位版本。对每个分量，$s=\sqrt{f^2+c^2r^2}-f$ 的支撑远离 $0$，故 $B(s,x)$ 在 $s=0$ 的全部导数为零，也在充分大的 $s$ 处恒零。反复 $N$ 次分部积分得到
$$
 \left|\int_0^\infty e^{\pm its}B(s,x)\,ds\right|
 \le t^{-N}\int_0^\infty|\partial_s^N B(s,x)|\,ds .
$$
该积分在 $|x|\le R$ 一致有界，因为 $r$ 的变化范围是有限且远离原点的。故瞬时波在固定区域内满足任意要求的逆幂时间衰减；但 Fourier 中乘上的相位模长仍为 $1$，且正负投影正交，Plancherel 给全空间波能量恒定。局部常数又依赖 $R$，所以不能把局部估计直接对整个平面积分。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

径向实值 $h$ 的一次矩为零，二次矩阵是 $(m_2/2)I$。从 Fourier 变换在 $k=0$ 的 Taylor 展开，使用零积分和径向偶性得
$$
 \widehat h(r\theta)=-\frac{m_2}4r^2+O(r^4).
$$
在 $x=0$，角平均不含额外相位。由于 $r^2=(2fs+s^2)/c^2$、$f+s-f^2/(f+s)=2s+O(s^2)$，
$$
 B_a(s,0)=-\frac{f m_2}{2\pi c^4}s^2+O(s^3).
$$
因此 $B_a(0,0)=B_a'(0,0)=0$，$B_a''(0,0)=-fm_2/(\pi c^4)$。连续四次分部积分，利用紧支撑与光滑性，得
$$
 \eta_{\mathrm w}(0,t)=\operatorname{Re}\left[e^{ift}
       \left(-\frac{B_a''(0,0)}{(it)^3}+O(t^{-4})\right)\right]
 =-\frac{f m_2}{\pi c^4t^3}\sin(ft)+O(t^{-4}).
$$
若 $m_2$ 也为零，所示首项系数消失，结论依然成立，只是实际衰减可能更快。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

定理 42.2 给 $\int_{|x|\le R}|W_{\mathrm w}(t)|^2\to0$，同时全空间积分恒为 $\|W_{\mathrm w}(0)\|_2^2$。将区域分解成球内与球外即可得到所求极限。对于光滑紧支撑 Fourier 初值，定理证明中还有固定位置的点态衰减，这与球外能量不矛盾，因为整个平面无限大，点态极限不能直接与全空间积分交换。

一般平方可积解不一定有定义良好的逐点值，故这里真正普遍成立的是局部积分结论。定理的量词是先固定 $R$ 再令 $t\to\infty$，并未给随 $R$ 改变的一致估计；对于随时间扩大的球，还必须知道波的空间传播尺度。因此不能直接换成任意的 $R(t)\to\infty$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

逐波数积分 (42.3)，静止项未改变，两个非零投影分别乘以
$$
 \frac{e^{\pm i\omega T}-1}{\pm i\omega T}.
$$
模长由积分平均不超过 $1$，由分子绝对值不超过 $2$ 又知不超过 $2/(\omega T)\le2/(fT)$。两投影正交，平方后积分即得 (42.9)。

周期平面取 $\eta_0=0,\ U_0=(U,0)$，$U\ne0$，空间均匀。解为 $\eta=0$，$u(t)=U\cos(ft),\ v(t)=-U\sin(ft)$。若基本周期域面积为 $A_{\mathrm{dom}}$，则瞬时能量空间范数为 $\sqrt{H A_{\mathrm{dom}}}|U|$，永远不变。平均速度为
$$
 \bar u_T=\frac{U\sin(fT)}{fT},\qquad
 \bar v_T=-\frac{U(1-\cos(fT))}{fT}.
$$
其能量空间范数为 $\sqrt{HA_{\mathrm{dom}}}|U|\,2|\sin(fT/2)|/(fT)$。对 $T>0$，它恰在 $T=2\pi n/f$、$n=1,2,\ldots$ 时为零。这时瞬时范数仍完全非零。

</div>
