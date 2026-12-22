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
