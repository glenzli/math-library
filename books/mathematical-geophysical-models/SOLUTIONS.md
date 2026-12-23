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
