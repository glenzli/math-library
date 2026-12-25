# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1　解。** 在所给时刻，
$$
u_x(x,t_*)=-\frac{4B(x-x_c)^3}{L^4},
\qquad q(x,t_*)=\frac{4kB(x-x_c)^3}{L^4}.
$$
所以左端的热流密度为 $-4kBh^3/L^4$，右端为 $4kBh^3/L^4$，中点为零。式 (1.1) 中的净流入功率按单位面积计，是左端热流密度减右端热流密度，即 $-8kBh^3/L^4$。它为负，说明这小段确实在失热。

但 $u_{xx}(x,t_*)=-12B(x-x_c)^2/L^4$，由命题 1.1 得 $u_t(x_c,t_*)=0$。更具体地，把式 (1.2) 沿小段积分，再用 $q=-ku_x$，可得该段的平均温度变化率为
$$
\frac1{2h}\int_{x_c-h}^{x_c+h}u_t(x,t_*)\,dx
=\frac{-8kBh^3/L^4}{2h\rho c}
=-\frac{4\kappa Bh^2}{L^4}.
$$
对每个允许的 $h$，这个平均值都为负，但当 $h\downarrow0$ 时，它趋于零，与中点的变化率一致。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2　解。** 初温满足 $f(0)=f(L)=0$，但 $f''(x)=-2B/L^2$。若两端温度恒为零，则 $g_0'(0)=g_L'(0)=0$，而 $\kappa f''(0)=\kappa f''(L)=-2\kappa B/L^2\ne0$。这违反命题 1.4，因而没有所要求的经典解。

若两端温度都改为 $\beta t$，命题 1.4 要求 $\beta=-2\kappa B/L^2$。这个值也确实可行：取
$$
u(x,t)=\frac{Bx(L-x)}{L^2}-\frac{2\kappa B}{L^2}t .
$$
它是多项式，具有定义 1.2 的正则性，且 $u_t=-2\kappa B/L^2=\kappa u_{xx}$。取 $t=0$ 得到 $f$，取 $x=0,L$ 均得到 $\beta t$。这就验证了式 (1.3)，唯一性由定理 1.5 保证。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3　解。** 先减去直线温度分布 $\ell(x)=U_0+(U_L-U_0)x/L$。它不随时间变化，且 $\ell''=0$，自身满足热方程。余下的问题两端温度为零，初温为 $B\sin(2\pi x/L)$。按例题 1.6 的计算，把空间因子换成 $\sin(2\pi x/L)$ 后，两次求导产生的因子是 $-(2\pi/L)^2$。因此取
$$
u(x,t)=\ell(x)+B e^{-\kappa(2\pi/L)^2t}\sin(2\pi x/L).
$$
该函数在 $R$ 上有定义 1.2 的正则性，$u_t$ 与 $\kappa u_{xx}$ 都等于 $-\kappa(2\pi/L)^2$ 乘以正弦项。初温正确，正弦项在两个端点为零，所以边界值正确。由定理 1.5，这就是唯一的经典解。

若 $B=0$，各处温度都不变。若 $B\ne0$，因为 $\kappa>0$ 且 $T>0$，指数因子在观察时间内严格下降，所以只有正弦为零的位置温度不变，即 $x=0,L/2,L$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4　解。** 设 $u,v$ 是同初温的两个解，令 $w=u-v$。它满足热方程，并且 $w_x(0,t)=w_x(L,t)=0$。定理 1.5 证明中的式 (1.5) 在代入任何边界条件之前就已成立，故仍可用于 $w$。这次端点项消失是因为两端的 $w_x$ 为零。于是 $E'(t)\le0$，而 $E(0)=0$，故 $E(t)=0$。由 $w$ 的连续性，每个时刻平方积分为零都意味着 $w$ 处处为零，所以解唯一。

对任何这样的解，$u_t$ 在闭矩形上连续，故可以对平均温度移入时间导数。这一步也可像定理 1.5 的证明那样，先沿时间积分再换序。对 $0<t<T$，
$$
\frac{d}{dt}\left(\frac1L\int_0^L u(x,t)\,dx\right)
=\frac{\kappa}{L}\int_0^L u_{xx}(x,t)\,dx
=\frac{\kappa}{L}\bigl(u_x(L,t)-u_x(0,t)\bigr)=0.
$$
平均温度在闭时间区间上连续，故始终等于其初值。

对给定的余弦初温，取
$$
u(x,t)=M+B e^{-\kappa(\pi/L)^2t}\cos(\pi x/L).
$$
它有定义 1.2 的正则性，且 $u_t$ 与 $\kappa u_{xx}$ 都等于 $-\kappa(\pi/L)^2$ 乘以余弦项。初温正确，两端的 $u_x$ 也因正弦为零而为零，因此它是所求的唯一解。余弦项的空间积分为零，平均温度始终为 $M$。但在 $x=L/4$，余弦不为零且 $B\ne0$，温度随指数因子的衰减而改变。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5　解。** 令 $w=u-v$，$E(t)=\frac12\int_0^L w(x,t)^2\,dx$。相同的边界数据给出 $w(0,t)=w(L,t)=0$。由定理 1.5 证明中的式 (1.5)，对 $0<t<T$，有 $E'(t)=-\kappa\int_0^L w_x(x,t)^2\,dx$；这一步不需要初值相同。

对固定的 $t$，用 $w(0,t)=0$ 和牛顿–莱布尼茨公式，再对积分使用 Cauchy–Schwarz 不等式，得到
$$
|w(x,t)|^2
=\left|\int_0^x w_x(y,t)\,dy\right|^2
\le x\int_0^x w_x(y,t)^2\,dy
\le x\int_0^L w_x(y,t)^2\,dy.
$$
对 $x$ 积分，得 $2E(t)\le (L^2/2)\int_0^L w_x(y,t)^2\,dy$。因此 $E'(t)\le -(4\kappa/L^2)E(t)$。令 $\alpha=4\kappa/L^2$，则
$$
\frac{d}{dt}\bigl(e^{\alpha t}E(t)\bigr)
=e^{\alpha t}\bigl(E'(t)+\alpha E(t)\bigr)\le0.
$$
这个乘积在 $[0,T]$ 上连续，故 $E(t)\le e^{-\alpha t}E(0)$ 对整个闭区间成立。代入 $w(x,0)=f(x)-\tilde f(x)$，两边乘以 $2$，即得所求估计。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 按定义 2.1，终止边上只有 $(0,T)$ 和 $(1,T)$ 属于 $\Gamma$。在 $K$ 上，$t\le T$ 且 $-(x-\tfrac12)^2\le0$，两个等号同时成立只可能在 $(\tfrac12,T)$。所以 $\max_K w=T$，最大值点唯一。初始线上的最大值为 $0$；两侧边上 $w=t-\tfrac14$，最大值均为 $T-\tfrac14$。故
$$
\max_\Gamma w=\max\{0,T-\tfrac14\}<T.
$$
在 $(\tfrac12,T)$，对 $0<h<T$，左差商是
$$
\frac{w(\tfrac12,T)-w(\tfrac12,T-h)}{h}
=\frac{T-(T-h)}{h}=1.
$$
所以时间左导数为 $1$，虽然这里是 $K$ 上的最大值点。这不反驳定理 2.2：在 $Q$ 上 $w_t=1$、$w_{xx}=-2$，故 $L_\kappa w=1+2\kappa>0$，不满足上界所需的条件。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 用直线分别连接左端读数 $1$ 和右端读数的下、上限 $2$、$3$，得到
$$
p_-(x,t)=1+x,\qquad p_+(x,t)=1+2x.
$$
两者不依赖时间，且空间二阶导数都是零，所以 $L_\kappa p_-=L_\kappa p_+=0$。在初始线上，因为 $0\le x^2\le x$，有 $1+x\le1+x+x^2\le1+2x$。在左侧边三个值都等于 $1$；在右侧边则有 $p_-=2\le u\le3=p_+$。因此 $p_-\le u\le p_+$ 在 $\Gamma$ 上成立。这三个函数都具有命题 2.4 所要求的正则性，分别比较 $p_-$ 与 $u$、$u$ 与 $p_+$，得到
$$
1+x\le u(x,t)\le1+2x\qquad ((x,t)\in K).
$$
取 $x=\tfrac12$，得 $\tfrac32\le u(\tfrac12,t)\le2$，对所有 $0\le t\le T$ 成立。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 记 $M(t)=\max_{x\in[a,b]}u(x,t)$、$m(t)=\min_{x\in[a,b]}u(x,t)$。任取 $0\le t_1\le t_2\le T$。若 $t_1=t_2$，所要比较的值相等。若 $t_1<t_2$，令 $S=t_2-t_1$，并在 $[a,b]\times[0,S]$ 上令 $v(x,s)=u(x,t_1+s)$。它在闭柱体上连续，在开柱体内满足定理 2.2 的正则性和无源方程，因为 $0<s<S$ 时 $0<t_1+s<T$。

新初始线上的最高值和最低值是 $M(t_1)$ 和 $m(t_1)$。新侧边均为零，而且 $m(t_1)\le0\le M(t_1)$，因为原解在两端点取零。因此新抛物边界上的最大值和最小值仍是 $M(t_1)$ 和 $m(t_1)$。由定理 2.2，整个新柱体上都有 $m(t_1)\le v(x,s)\le M(t_1)$。取 $s=S$，再对 $x$ 取极值，得
$$
M(t_2)\le M(t_1),\qquad m(t_2)\ge m(t_1).
$$
最后，$\max_{x\in[a,b]}|u(x,t)|=\max\{M(t),-m(t)\}$。右边两项都不增，因而这个最大绝对值也不增。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 令 $w=u-v$。它在 $Q$ 上满足 $L_\kappa w=F-G$。取
$$
\phi(t)=At+\tfrac12 Bt^2.
$$
它不依赖 $x$，所以 $L_\kappa\phi=\phi'(t)=A+Bt$，并且在 $[0,T]$ 上有 $\phi\ge0$。两个函数 $w-\phi$ 和 $-w-\phi$ 都具有定理 2.2 的正则性。在 $Q$ 上，
$$
L_\kappa(w-\phi)=(F-G)-(A+Bt)\le0,\qquad
L_\kappa(-w-\phi)=-(F-G)-(A+Bt)\le0.
$$
在 $\Gamma$ 上，由 $|w|\le\delta$ 和 $\phi\ge0$，两个函数都不超过 $\delta$。定理 2.2 于是把这两个上界延伸到 $K$，即 $w\le\delta+\phi$ 且 $-w\le\delta+\phi$。合起来就是所求估计。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 由 $L_\kappa u\ge0$ 和 $u|_\Gamma=0$，命题 2.4 给出 $u\ge0$。又因为 $|L_\kappa u|\le B$ 且 $\max_\Gamma u=0$，命题 2.8 给出 $u(x,t)\le Bt$。

为得到不随时间增长的界，找一个两端为零、满足 $-\kappa p''=B$ 的函数。取
$$
p(x)=\frac{B}{2\kappa}(x-a)(b-x).
$$
它满足 $p(a)=p(b)=0$，且 $p''=-B/\kappa$。把 $p$ 看作与时间无关的函数，则 $L_\kappa p=B\ge L_\kappa u$，并且 $p$ 和 $u$ 都具有命题 2.4 所要求的正则性。在两侧边上 $p=u=0$，在初始线上 $p\ge0=u$，所以比较原理给出 $u\le p$。与 $u\le Bt$ 合并即得所求的较小上界。由于
$$
(x-a)(b-x)=\frac{(b-a)^2}{4}-\left(x-\frac{a+b}{2}\right)^2,
$$
还得到 $\max_K u\le B(b-a)^2/(8\kappa)$，此上界与 $T$ 无关。当 $B=0$ 时，上下界一起给出 $u=0$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 若解为 $f(x-ct)$，则对 $t$ 求导并取 $t=0$，得到 $g(x)=-cf'(x)$。反过来，若 $g=-cf'$，则 $g\in C^1(\mathbb R)$，在定理 3.2 的公式中可用微积分基本定理计算
$$
\frac1{2c}\int_{x-ct}^{x+ct}g(s)\,ds
=-\frac{f(x+ct)-f(x-ct)}2.
$$
与初位移的两项相加，得到 $u(x,t)=f(x-ct)$。对每个固定的 $t$，当 $x$ 遍历实线时，$x-ct$ 也遍历实线，而且恰在 $x=x_0+ct$ 时等于 $x_0$。所以唯一的最高点为 $x_0+ct$，高度是 $f(x_0)$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 在 $s=\pm1$ 处，内侧的函数值及导数 $-4s(1-s^2)$ 都趋于零，与外侧接合，故 $g\in C^1(\mathbb R)$。由定理 3.2，
$$
u(x,t)=\frac1{2c}\int_{x-ct}^{x+ct}g(s)\,ds.
$$
$g$ 只在 $(-1,1)$ 内严格为正。对 $t>0$，积分为正当且仅当积分区间与 $(-1,1)$ 的交集有正长度。这等价于 $x-ct<1$ 且 $x+ct>-1$，所以所求位置是 $-1-ct<x<1+ct$。

当 $t\ge1/c$ 时，积分区间长至少为 $2$，可以覆盖整个 $[-1,1]$。这是积分取最大值的充要条件：覆盖时积到全部非零部分；不覆盖时会漏掉 $(-1,1)$ 内一段正长度的区间，积分严格减小。覆盖条件为 $x-ct\le-1$、$x+ct\ge1$，即
$$
1-ct\le x\le ct-1.
$$
在这些位置，最大值为
$$
\frac1{2c}\int_{-1}^{1}(1-s^2)^2\,ds
=\frac1c\left(1-\frac23+\frac15\right)=\frac{8}{15c}.
$$
当 $t=1/c$ 时，取到最大值的只有 $x=0$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 记 $k=\pi/L$、$\omega=ck>0$。代入 $u(x,t)=h(t)\sin(kx)$，波动方程变成
$$
\bigl(h''(t)+\omega^2h(t)\bigr)\sin(kx)=0.
$$
在 $x=L/2$ 处正弦为 $1$，所以只需解 $h''+\omega^2h=0$，初值为 $h(0)=A$、$h'(0)=B$。取
$$
u(x,t)=\left(A\cos(\omega t)+\frac B\omega\sin(\omega t)\right)\sin(kx).
$$
括号内的函数直接求导便满足上述方程和初值。正弦因子在 $0,L$ 两端为零，且整个表达式光滑，因此它是所求经典解。数据具有命题 3.6 所要求的正则性，该命题保证唯一性。

由半角公式，$\sin^2(kx)$ 和 $\cos^2(kx)$ 在 $[0,L]$ 上的积分都等于 $L/2$。代入定义 3.4 得
$$
E_u(t)=\frac L4\bigl(h'(t)^2+\omega^2h(t)^2\bigr).
$$
解满足命题 3.5 的固定端点条件，故能量恒等于初能量，即 $E_u(t)=\frac L4(B^2+\omega^2 A^2)$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 对 $h=f$ 或 $h=g$，先令 $H(x)=h(x)$ 于 $0\le x\le L$，令 $H(x)=-h(-x)$ 于 $-L\le x<0$，再用 $H(x+2L)=H(x)$ 延拓。由于 $h(0)=h(L)=0$，在 $0$ 处及周期接缝 $L$ 处，左右函数值都是零，延拓没有歧义。

在 $-L<x<0$ 上，$H'(x)=h'(-x)$。因此在 $0$ 处，两侧的一阶导数都接到 $h'(0)$；在 $L$ 处，右侧从 $-L$ 的右侧平移过来，两侧的一阶导数都接到 $h'(L)$。这证明 $g$ 的延拓 $\widetilde g$ 是 $C^1$ 的。对 $h=f$，在 $-L<x<0$ 上还有 $H''(x)=-f''(-x)$。在 $0$ 和 $L$ 处，两侧的二阶导数虽来自相反的符号，但由 $f''(0)=f''(L)=0$ 知它们都接到零。各阶的单侧导数匹配，故 $f$ 的延拓 $\widetilde f$ 是 $C^2$ 的。其余接缝是这些点的周期平移。

对任一个延拓 $H$，奇性和周期性给出
$$
H(-y)=-H(y),\qquad H(L+y)=H(y-L)=-H(L-y)
\qquad(y\in\mathbb R).
$$
也就是说，$\widetilde f,\widetilde g$ 都分别关于 $0$ 和 $L$ 奇对称。用定理 3.2 对它们求实线解，再限制到 $[0,L]\times[0,T]$：
$$
u(x,t)=\frac{\widetilde f(x-ct)+\widetilde f(x+ct)}2
+\frac1{2c}\int_{x-ct}^{x+ct}\widetilde g(s)\,ds.
$$
对 $x=0$ 或 $x=L$，两个初位移取值关于该端点对称，因奇性而抵消；积分区间以该端点为中心，奇对称的被积函数在两半段上的积分也抵消。所以两端始终为零。定理 3.2 已保证方程、正则性和初值，且延拓在 $[0,L]$ 上就是原初值。最后，由命题 3.6，此限制给出的经典解是唯一的。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 对 $h=(h_1,h_2)$ 展开，有
$$
q(a+h)=q(a)+\nabla q(a)\cdot h+Ah_1^2+2Bh_1h_2+Ch_2^2.
$$
代入 $h=r(\cos\theta,\sin\theta)$。在式 (4.1) 的角度平均中，$\cos\theta$、$\sin\theta$ 的平均为零。$\cos\theta\sin\theta=\tfrac12\sin(2\theta)$ 的平均也为零；由 $\cos^2\theta=(1+\cos(2\theta))/2$ 和 $\sin^2\theta=(1-\cos(2\theta))/2$，两者的平方平均均为 $1/2$。所以
$$
M_q(a,r)=q(a)+\frac{A+C}{2}r^2.
$$
多项式在任意闭圆盘上连续，故可以使用式 (4.3)：
$$
A_q(a,r)=q(a)+\frac{2}{r^2}\frac{A+C}{2}\int_0^r\rho^3\,d\rho
=q(a)+\frac{A+C}{4}r^2.
$$
若对某个 $a$ 和 $r>0$ 有 $M_q(a,r)=q(a)$，就有 $A+C=0$。而 $\Delta q=2(A+C)$ 在全平面上为常数，因此 $q$ 在全平面上调和。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。**

（1）因为 $p\ne b$，距离函数 $p\mapsto |p-b|$ 在 $\Omega$ 上光滑，所以 $u$ 在 $\Omega$ 上为 $C^2$。以 $b$ 为极点，$v(\rho,\theta)=f(\rho)$，角向导数为零。命题 4.3 适用于每个 $\rho>0$，故 $u$ 调和当且仅当
$$
f''(\rho)+\frac{1}{\rho}f'(\rho)=0,
\qquad\text{即}\qquad
\bigl(\rho f'(\rho)\bigr)'=0.
$$
在连通区间 $(0,\infty)$ 上积分，得到 $f(\rho)=c\log\rho+d$，其中 $c,d\in\mathbb R$。反过来，这些函数都满足上式，故对应的 $u$ 都调和。$\rho\downarrow0$ 时，只有 $c=0$ 才有有限极限；此时在 $b$ 处填上 $d$ 即可连续延伸。

（2）$a$ 不等于 $b$，而 $|b-a|=1$，所以 $b$ 不在半径为 $2$ 的圆周上。对该圆周上的任意 $p$，反三角不等式给出
$$
|p-b|\ge |p|-|b|=1.
$$
因此 $u(p)=\log|p-b|\ge0$。在 $p=(-2,0)$ 处，$u(p)=\log3>0$；由连续性，邻近的一段圆弧上 $u$ 也有正下界。所以 $M_u(a,2)>0$，而 $u(a)=\log1=0$。此时 $b$ 在圆盘内部，命题 4.4 所需的闭圆盘包含条件不成立。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 对每个 $0<r<R$，都有 $\overline{B(a,r)}\subset B(a,R)$。因此命题 4.4 可在开集 $B(a,R)$ 上使用，给出 $M_u(a,r)=u(a)$。当 $r\uparrow R$ 时，
$$
|(a+r e(\theta))-(a+R e(\theta))|=R-r,
$$
与 $\theta$ 无关。$u$ 在闭圆盘上一致连续，所以 $u(a+r e(\theta))$ 对 $\theta$ 一致趋于 $u(a+R e(\theta))$。在式 (4.1) 中取极限，得到 $M_u(a,R)=u(a)$。

式 (4.3) 只用到闭圆盘上的连续性，故
$$
A_u(a,R)=\frac{2}{R^2}\int_0^R\rho\,u(a)\,d\rho=u(a).
$$
反例 4.7 的函数沿圆盘内部的 $(r,0)$ 趋近 $(1,0)$ 时无界，不能连续延伸到闭圆盘。只在圆周上填上一个有限值，并没有补足本题的连续性条件。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 令 $w=u-v$。它在 $\overline\Omega$ 上连续，在 $\Omega$ 上属于 $C^2$，且 $\Delta w=\Delta u-\Delta v=0$。由于 $\Omega$ 非空、有界、连通且开，推论 4.10 给出对所有 $p\in\overline\Omega$，
$$
w(p)\le\max_{\partial\Omega}w\le0.
$$
这就是 $u\le v$。特别地，如果两个函数的边界值相同，交换 $u,v$ 再比较一次，就得到两个函数相等。

在单位圆周上，$x^2+y^2=1$，故
$$
x^2=\frac{1+x^2-y^2}{2}.
$$
于是取 $U(x,y)=(1+x^2-y^2)/2$。它在闭圆盘上连续，在开圆盘上满足 $\Delta U=(2-2)/2=0$，且具有所求的边界值。单位开圆盘满足上述比较所需的区域条件，故 $U$ 是唯一的解。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 固定 $a\in\Omega$，记 $H=D^2u$。当 $r>0$ 充分小时，从 $a$ 到 $a+r e(\theta)$ 的线段都在 $\Omega$ 内。对线段上的函数 $t\mapsto u(a+t r e(\theta))$ 使用带积分余项的二阶 Taylor 公式，得到
$$
u(a+r e)=u(a)+r\nabla u(a)\cdot e+\frac{r^2}{2}e^{\mathsf T}H(a)e
+r^2\varepsilon(r,\theta),
$$
其中 $e=e(\theta)$，且
$$
\varepsilon(r,\theta)=\int_0^1(1-t)e^{\mathsf T}
\bigl(H(a+t r e)-H(a)\bigr)e\,dt .
$$
因为 $H$ 在 $a$ 处连续、$|t r e|\le r$ 且 $|e|=1$，所以 $\sup_{\theta}|\varepsilon(r,\theta)|\to0$。这保证了沿整圈取平均之后，余项仍是 $o(r^2)$。

在式 (4.1) 中取角度平均。一次项平均为零，二次项中混合项的平均为零，$\cos^2\theta$ 和 $\sin^2\theta$ 的平均各为 $1/2$，与练习 4.1 的计算相同。因此
$$
M_u(a,r)-u(a)=\frac{r^2}{4}\bigl(u_{xx}(a)+u_{yy}(a)\bigr)+o(r^2).
$$
沿题设的 $r_n$，左边恒为零。除以 $r_n^2$ 再取极限，得到 $\Delta u(a)=0$。由于 $a$ 任意，$u$ 在 $\Omega$ 上调和。

只检查一个圆则不够。例如，令 $U(x,y)=(x^2+y^2)^2-(x^2+y^2)$。它在原点和单位圆周上都等于零，所以 $M_U(0,1)=U(0)$。但沿两条坐标轴的限制分别为 $x^4-x^2$ 和 $y^4-y^2$，所以 $U_{xx}(0)=U_{yy}(0)=-2$，从而 $\Delta U(0)=-4$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 由 $p''(x)=-2$ 和 $u_{yy}=0$ 得 $-\Delta u=2$。函数 $u$ 在闭矩形上是 $C^2$ 的，边值按定义就是 $g$，所以命题 5.3 给出唯一性。

先计算 $J_f(u)$。由
$$
\int_0^1 p(s)\,ds=\frac16,\qquad
\int_0^1 p'(s)^2\,ds=\int_0^1(1-2s)^2\,ds=\frac13,
$$
得到
$$
\int_R|\nabla u|^2=\frac13+1=\frac43,\qquad
\int_R fu=2\left(\frac16+\frac12\right)=\frac43.
$$
故 $J_f(u)=-2/3$。令 $\phi(x,y)=p(x)p(y)$，则 $\phi$ 在四条边上为零，$u+\lambda\phi$ 与 $u$ 同边界。又有
$$
\int_0^1 p(s)^2\,ds
=\int_0^1(s^2-2s^3+s^4)\,ds=\frac1{30},
\qquad
\int_R|\nabla\phi|^2=2\cdot\frac13\cdot\frac1{30}=\frac1{45}.
$$
命题 5.5 的能量差公式给出
$$
J_f(u+\lambda\phi)=-\frac23+\frac{\lambda^2}{90}.
$$
它在且仅在 $\lambda=0$ 时取得最小值。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 取 $w(x,y)=\sin x\,\sinh y$，其中 $\sinh y=(e^y-e^{-y})/2$。它满足 $w_{xx}=-w$、$w_{yy}=w$，所以 $-\Delta w=0$。三条指定的边上都有 $w=0$，而在 $y=1$ 上，$w(x,1)=\sin x\,\sinh 1$ 不恒为零。由于 $w$ 在闭矩形上是 $C^2$ 的且不恒为零，实数倍 $\lambda w$ 给出无穷多个不同的解。

在引理 5.2 中取 $p=\phi=w$。面积项因 $-\Delta w=0$ 而消失，三条指定边上的项因 $w=0$ 而消失。只剩
$$
\int_R|\nabla w|^2
=\int_0^\pi w_y(x,1)w(x,1)\,dx
=\frac{\pi}{2}\cosh 1\,\sinh 1,
$$
其中 $\cosh y=(e^y+e^{-y})/2$，并用到了 $\int_0^\pi\sin^2 x\,dx=\pi/2$。这个正的边项正来自没有指定边值的那条边。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 假设存在这样的 $u$。对固定的 $0<s<t<1$，先在高度 $y\in(0,1)$ 处沿横线积分，再令 $y\downarrow0$。由于 $u,u_x,u_{xx}$ 都连续延拓到闭矩形，得到
$$
\begin{aligned}
u(t,0)-u(s,0)&=\int_s^t u_x(\xi,0)\,d\xi,\\
u_x(t,0)-u_x(s,0)&=\int_s^t u_{xx}(\xi,0)\,d\xi.
\end{aligned}
$$
第一式左端恒为零。固定 $s$ 并对 $t$ 求导，再利用 $s$ 可任意选取，得到 $u_x(t,0)=0$ 对 $0<t<1$ 成立。第二式于是也有恒为零的左端，同样由微积分基本定理得到 $u_{xx}(t,0)=0$。

在固定 $x\in(0,1)$ 的竖线上对 $u$ 和 $u_y$ 分别积分，再令 $x\downarrow0$，得到
$$
\begin{aligned}
u(0,t)-u(0,s)&=\int_s^t u_y(0,\xi)\,d\xi,\\
u_y(0,t)-u_y(0,s)&=\int_s^t u_{yy}(0,\xi)\,d\xi.
\end{aligned}
$$
左边上的零边值先给出 $u_y(0,t)=0$，再给出 $u_{yy}(0,t)=0$。由二阶偏导数的延拓值在角点连续，遂有 $u_{xx}(0,0)=u_{yy}(0,0)=0$。但从内部令 $(x,y)\to(0,0)$，方程 $-u_{xx}-u_{yy}=1$ 又要求这两个延拓值的负和为 $1$。矛盾。这一论证排除的是闭矩形上的 $C^2$ 解，并未排除仅在内部为 $C^2$ 的解。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 设 $w=u_1-u_2$。它在边界上为零，且 $-\Delta w=f_1-f_2$。由左边的零值，对固定的 $y\in(0,b)$ 有
$$
w(x,y)=\int_0^x w_x(s,y)\,ds.
$$
一维 Cauchy–Schwarz 不等式给出
$$
|w(x,y)|^2\le x\int_0^x |w_x(s,y)|^2\,ds
\le x\int_0^a |w_x(s,y)|^2\,ds.
$$
先对 $x$ 积分，利用 $\int_0^a x\,dx=a^2/2$，再对 $y$ 积分，得到
$$
\|w\|_2^2\le\frac{a^2}{2}\|w_x\|_2^2
\le\frac{a^2}{2}\|\nabla w\|_2^2.
$$
这一估计只用了一阶连续偏导和左边的零值。现在用方程：引理 5.2 适用于 $p=\phi=w$，且边项全为零。因此
$$
\|\nabla w\|_2^2=\int_R(f_1-f_2)w
\le\|f_1-f_2\|_2\,\|w\|_2
\le\frac{a}{\sqrt2}\|f_1-f_2\|_2\,\|\nabla w\|_2.
$$
若 $\|\nabla w\|_2=0$，所求不等式已经成立；否则除以这一正数即得结论。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 任取 $\phi\in C^2(\overline R)$，使它在 $\partial R$ 上为零。对每个实数 $t$，$z+t\phi$ 仍在 $\mathcal A_2(g)$ 中。作为 $t$ 的二次多项式，$J_f(z+t\phi)$ 在 $t=0$ 处取最小值，故那里的导数为零。展开平方，再应用引理 5.2（取 $p=z$，且 $\phi$ 的边值为零），得到
$$
0=\int_R\nabla z\cdot\nabla\phi-\int_R f\phi
=\int_R(-\Delta z-f)\phi.
$$

令 $r=-\Delta z-f$。若 $r(x_0,y_0)\ne0$，由连续性，可取一个以 $(x_0,y_0)$ 为中心、半径为 $\rho>0$ 的闭圆盘，完全落在 $R$ 内，并使 $r$ 在盘上同号且绝对值有正下界。取
$$
\phi(x,y)=\bigl(\rho^2-(x-x_0)^2-(y-y_0)^2\bigr)_+^3.
$$
函数 $s\mapsto(s_+)^3$ 在 $s=0$ 两侧的一阶、二阶导数都趋于零，因而是 $C^2$ 的。故 $\phi\in C^2(\overline R)$，在盘外为零、盘内为正，并满足零边值。于是 $\int_R r\phi$ 与 $r(x_0,y_0)$ 同号且非零，和上式矛盾。因此 $r$ 在 $R$ 内处处为零。

对练习 5.3 的数据，任取 $v\in\mathcal A_2(0)$，沿用练习 5.4 题解中的水平线估计，因 $a=1$ 且 $v$ 在左边为零，有 $\|v\|_2\le\|\nabla v\|_2/\sqrt2$。单位方形上 $\|1\|_2=1$，所以记 $M=\|\nabla v\|_2$，有
$$
J_1(v)=\frac12M^2-\int_R v
\ge\frac12M^2-\frac{M}{\sqrt2}\ge-\frac14.
$$
因此能量有下界，且试探类非空，因为它包含零函数。但若存在最小元，上面刚证明它必须是属于 $C^2(\overline R)$ 的经典解，这与练习 5.3 矛盾。所以下确界没有在这个试探类中取到。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 设 $g=u'$。由命题 6.4 的表示，对内点 $x$ 有
$$
u(x)=\int_a^x g(t)\,dt=-\int_x^b g(t)\,dt.
$$
在两段上分别使用 Cauchy–Schwarz，得到
$$
\int_a^x|g|^2\,dt\ge\frac{|u(x)|^2}{x-a},
\qquad
\int_x^b|g|^2\,dt\ge\frac{|u(x)|^2}{b-x}.
$$
相加并整理即得点值界。在端点，两边都为零。把点值界对 $x$ 积分，注意
$$
\int_a^b\frac{(x-a)(b-x)}{\ell}\,dx=\frac{\ell^2}{6},
$$
开平方即得所求的 $L^2$ 界。

固定内点 $x$，取 $g$ 在 $(a,x)$ 上等于 $1/(x-a)$，在 $(x,b)$ 上等于 $-1/(b-x)$。它属于 $L^2(I)$，总积分为零，所以由命题 6.4，$u(y)=\int_a^y g(t)\,dt$ 属于 $H_0^1(I)$。此时 $u(x)=1$，且
$$
\|u\|_E^2=\frac{1}{x-a}+\frac{1}{b-x}.
$$
代回点值不等式，两边都等于 $1$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 两个因子都是光滑函数，且乘积在 $x\le1/n$ 或 $x\ge1-1/n$ 时为零，故 $\varphi_n\in C_c^\infty(0,1)$。在 $[2/n,1-2/n]$ 上它等于 $1$，在其余地方 $|1-\varphi_n|\le1$。故
$$
\|1-\varphi_n\|_2^2\le\frac4n\longrightarrow0.
$$
另一方面，$\varphi_n(1/n)=0$，而 $\varphi_n(2/n)=1$。由微积分基本定理和 Cauchy–Schwarz，
$$
1=\left|\int_{1/n}^{2/n}\varphi_n'(x)\,dx\right|
\le\frac{1}{\sqrt n}\,\|\varphi_n'\|_2.
$$
这就得到斜率范数的下界，特别地，这列函数不是能量柯西列。

若常函数 $1$ 的 $L^2$ 类在嵌入的像中，命题 6.4 就给出一个在闭区间上连续、几乎处处等于 $1$ 的代表。连续性迫使它在整个闭区间上等于 $1$，与两个端点值为零矛盾。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 记 $\ell=b-a$。由于 $f\in L^1(I)$，$F$ 在 $[a,b]$ 上连续，且 $F'=f$ 几乎处处。由命题 6.4，候选斜率须具有零积分。因此取
$$
c=\frac1\ell\int_a^b F(t)\,dt,\qquad
u(x)=\int_a^x \bigl(c-F(t)\bigr)\,dt.
$$
斜率 $g=c-F$ 连续且有零积分，故由同一命题，$u\in H_0^1(I)$，且能量导数为 $g$。

任取 $\varphi\in C_c^\infty(I)$。因为 $\varphi'$ 有界且 $f\in L^1(I)$，函数 $1_{s\le t}f(s)\varphi'(t)$ 的绝对积分至多为 $(b-a)\|f\|_1\|\varphi'\|_\infty$。对其正、负部分别使用《测度与积分》定理 7.7（Tonelli），再将两个有限积分相减，可交换下面的积分次序：
$$
\int_a^b F(t)\varphi'(t)\,dt
=\int_a^b f(s)\left(\int_s^b\varphi'(t)\,dt\right)ds
=-\int_a^b f(s)\varphi(s)\,ds.
$$
同时 $c\int_a^b\varphi'=0$，所以 $\int_a^b u'\varphi'=\int_a^b f\varphi$。由定理 6.6，这就是唯一弱解。

因 $g$ 连续，普通微积分基本定理给出 $u'(x)=g(x)$ 对每个内点成立，且导数连续延伸到两端，等于相应的单侧导数。若 $f$ 有连续代表，则以该代表积分可得 $F'=f$ 在每个内点成立，于是 $u\in C^2(I)$，并且是按该代表理解的经典解。反之，若 $u\in C^2(I)$，由公式和 $F'=f$ 几乎处处可知，连续函数 $-u''$ 是 $f$ 的一个代表。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 令 $g=1$ 于 $(0,\frac12)$，$g=-1$ 于 $(\frac12,1)$。它的积分为零，且 $w(x)=\int_0^x g(t)\,dt$。因此由命题 6.4，$w\in H_0^1(0,1)$ 且 $w'=g$ 几乎处处。两段内 $w$ 都是一次函数，所以 $w''=0$ 几乎处处。

但对任意 $\varphi\in C_c^\infty(0,1)$，
$$
\int_0^1w'\varphi'\,dx
=\int_0^{1/2}\varphi'\,dx-\int_{1/2}^1\varphi'\,dx
=2\varphi(1/2).
$$
取 $\eta\in C_c^\infty(-1,1)$ 且 $\eta(0)=1$，对 $n\ge3$ 令 $\varphi_n(x)=\eta(n(x-\tfrac12))$。这些是中点值为 $1$ 的测试函数，换元得
$$
\|\varphi_n\|_2^2=\frac1n\int_{-1}^1|\eta(t)|^2\,dt.
$$
若存在所求的 $f\in L^2(0,1)$，定义 6.5 将给出 $\int_0^1f\varphi_n=2$。但 Cauchy–Schwarz 给出的上界 $\|f\|_2\|\varphi_n\|_2$ 趋于零，矛盾。两段内部几乎处处的二阶导数没有记录中点的斜率跳跃，而弱式记录了它。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 命题 6.4 和 Cauchy–Schwarz 保证 $J$ 中的积分有限。对任意 $v\in H_0^1(I)$，记 $h=v-u$。展开内积得
$$
J(v)-J(u)
=\frac12\|h\|_E^2+\langle u,h\rangle_E-\int_a^b fh\,dx.
$$
在定义 6.5 的弱式中取测试函数 $h$，后两项相消，便得到所求恒等式。因为能量范数只在零元素上为零，$u$ 是唯一的全局极小点。

反过来，若 $w$ 是 $J$ 在整个空间上的极小点，任取 $h\in H_0^1(I)$，考察实参数 $t$：
$$
J(w+th)-J(w)
=t\left(\langle w,h\rangle_E-\int_a^b fh\,dx\right)
+\frac{t^2}{2}\|h\|_E^2.
$$
右边这个多项式在 $t=0$ 处取最小值，因此它在该处的导数为零。于是 $\langle w,h\rangle_E=\int_a^b fh\,dx$ 对每个 $h\in H_0^1(I)$ 成立，即 $w$ 是弱解。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 用倍角公式将初温写成
$$
f(x)=\tfrac12-\tfrac12\cos 2x+\tfrac12\sin 2x.
$$
由命题 7.2 和命题 7.4，唯一经典周期解为
$$
u(x,t)=\tfrac12+\tfrac12e^{-4\kappa t}(\sin 2x-\cos 2x).
$$
正弦和余弦在一圈上的积分均为零，所以均温为 $\bar f=1/2$。两项的平方积分各为 $\pi$，乘积积分为零。因此
$$
\|u(\cdot,t)-\bar f\|_2^2
=\tfrac14 e^{-8\kappa t}(\pi+\pi)
=\tfrac{\pi}{2}e^{-8\kappa t}.
$$
所求范数为 $\sqrt{\pi/2}\,e^{-4\kappa t}$。这里没有第一模态，所以衰减比命题 7.8 的通用估计更快。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 两端的函数值都是 $\pi$，故周期延拓连续。沿用《Fourier 分析与调和分析》例题 2.8 关于 $|x|$ 的计算，按定义 7.6 的归一化，
$$
\bar f=\frac{\pi}{2},\qquad b_n(f)=0,\qquad a_n(f)=\frac{2((-1)^n-1)}{\pi n^2}.
$$
所以偶数频率的系数为零。由命题 7.7，
$$
u(x,t)=\frac{\pi}{2}-\frac4\pi\sum_{j=0}^{\infty}
\frac{e^{-\kappa(2j+1)^2t}}{(2j+1)^2}\cos((2j+1)x),\qquad t>0.
$$
包括 $t=0$ 在内，每项的绝对值都不超过 $4/(\pi(2j+1)^2)$，这些上界可求和，所以级数在 $\mathbb T\times[0,\infty)$ 上一致收敛，和函数连续。由命题 7.7，正时间的和在 $t\downarrow0$ 时一致趋于 $f$，故 $t=0$ 的级数和就是 $f$。

但这不能推出 $t=0$ 时可在整圈上逐项求导。例如 $x=0$ 处，每个余弦项的导数都为零，而 $f$ 的左导数是 $-1$、右导数是 $1$，经典导数并不存在。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 记周期解为 $u$，令 $\widetilde u(x,t)=-u(-x,t)$。反射和取负保持周期性及定义 7.1 的正则性，并且
$$
\widetilde u_t(x,t)=-u_t(-x,t),\qquad
\widetilde u_{xx}(x,t)=-u_{xx}(-x,t).
$$
故 $\widetilde u$ 也满足热方程。其初值为 $-f(-x)=f(x)$，由命题 7.4 的唯一性，$\widetilde u=u$。因此 $u$ 关于 $x$ 是奇函数，$u(0,t)=0$；再由周期性，$u(2\pi,t)=0$。限制到区间后，它在初始时刻连续，在正时间经典，满足内部热方程、给定初值和两个齐次 Dirichlet 条件。

反之，$f(x)=1-\cos x$ 的两个端点值都是零，但命题 7.2 给出的周期解是 $u(x,t)=1-e^{-\kappa t}\cos x$。两个端点在 $t>0$ 的温度均为 $1-e^{-\kappa t}>0$，并不满足齐次 Dirichlet 条件。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 在任意正时间附近，$w,w_t$ 在整圈上联合连续，可以在积分号内求导。又因减去常数不改变热方程，积分分部给出
$$
E'(t)=\int_0^{2\pi}w w_t\,dx
=\kappa[ww_x]_0^{2\pi}-\kappa\int_0^{2\pi}w_x^2\,dx
=-\kappa\int_0^{2\pi}w_x^2\,dx.
$$
边界项为零，是因为 $w$ 和 $w_x$ 各自在两端相等。

由命题 7.7，正时间可对 $w$ 的级数逐项求空间导数。第 $n$ 模态的导数为 $ne^{-\kappa n^2t}(-a_n(f)\sin nx+b_n(f)\cos nx)$。对导数级数的有限和求平方积分，再由一致收敛取极限，有
$$
\int_0^{2\pi}w_x^2\,dx
=\pi\sum_{n=1}^{\infty}n^2e^{-2\kappa n^2t}
\bigl(a_n(f)^2+b_n(f)^2\bigr).
$$
而 $\int_0^{2\pi}w^2\,dx$ 由式 (7.2) 给出，正是上式去掉因子 $n^2$ 后的和。因 $n^2\ge1$，所求积分不等式成立。

于是 $E'(t)\le-2\kappa E(t)$，即 $(e^{2\kappa t}E(t))'\le0$。对 $t\ge s>0$，得到 $E(t)\le e^{-2\kappa(t-s)}E(s)$。命题 7.7 保证 $w(\cdot,s)\to f-\bar f$ 一致，故 $E(s)\to E(0)$。令 $s\downarrow0$ 后开平方，即得所求估计；不需要在 $t=0$ 对能量求导。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 若所有正频率系数都为零，式 (7.1) 给出 $u(\cdot,t)=\bar f$ 对每个 $t>0$ 成立。再由命题 7.7 取回初值，就有 $f=\bar f$，与非恒定假设矛盾。因此首个非零正频率 $m$ 存在。

将式 (7.1) 减去均值并乘以 $e^{\kappa m^2t}$，第 $m$ 项变为 $a_m(f)\cos mx+b_m(f)\sin mx$。对 $t\ge1$，用 $|a_n(f)|+|b_n(f)|\le4\|f\|_\infty$，可将其余各项之和的绝对值一致控制在
$$
4\|f\|_\infty\,e^{-\kappa((m+1)^2-m^2)(t-1)}
\sum_{n=m+1}^{\infty}e^{-\kappa(n^2-m^2)}
$$
之内。这里把每个指数因子拆成时间 $1$ 和时间 $t-1$ 的两部分，再用 $n\ge m+1$ 估计后一部分。末尾的级数收敛，前面的时间因子趋于零，故得到所求的一致极限。

在式 (7.2) 中，非零项都满足 $n\ge m$，故对 $t\ge s>0$，平方范数从 $s$ 到 $t$ 至多乘上 $e^{-2\kappa m^2(t-s)}$。令 $s\downarrow0$ 并开平方，便知 $\gamma=\kappa m^2$ 可行。若 $\gamma>\kappa m^2$ 也可行，则乘上 $e^{\kappa m^2t}$ 后，左端所对应的范数必须趋于零。但已证的一致极限也给出 $L^2$ 极限，其范数为 $\sqrt{\pi(a_m(f)^2+b_m(f)^2)}>0$。所以最大指数为 $\kappa m^2$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 对 $\alpha>0$，$u_\alpha$ 在闭区间上连续且有界，故属于每个有限指数的 $L^p(0,1)$。在开区间内它为 $C^1$，其经典导数为
$$
u_\alpha'(x)=x^{\alpha-1}\bigl(\alpha-(\alpha+1)x\bigr).
$$
由分部积分与测试唯一性，这是它唯一的局部可积弱导数。靠近 $0$ 时括号的绝对值有正的下界和有限的上界，因为它在 $0$ 处等于 $\alpha>0$；离开 $0$ 后导数有界。因此导数属于 $L^p$ 的充要条件是 $p(\alpha-1)>-1$，也就是 $\alpha>1-1/p$。若有等号，积分出现 $x^{-1}$，仍发散。在可行条件下，连续代表在两个端点都为零，由定理 8.8，$u_\alpha\in W^{1,p}_0(I)$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 用极坐标并令 $t=-\log r$，函数本身的 $p$ 次积分为
$$
2\pi\int_0^1|\log r|^p r\,dr
=2\pi\int_0^\infty t^p e^{-2t}\,dt<\infty
\qquad(1\le p<\infty).
$$
在原点之外，经典梯度是 $g(x)=x/|x|^2$，其长度是 $1/|x|$。因 $\int_0^1 r^{-1}r\,dr<\infty$，$g$ 的各分量至少局部可积。任取单位圆盘内的测试函数 $\varphi$。在 $\varepsilon<|x|<1$ 上作分部积分，外圆的边界项为零，内圆的边界项绝对值不超过
$$
2\pi\varepsilon\,|\log\varepsilon|\,\|\varphi\|_\infty\longrightarrow0.
$$
这是因为内圆的周长为 $2\pi\varepsilon$、法向第 $j$ 分量的绝对值至多为 $1$。两边的体积分都可用局部可积性取极限，所以 $\int u\,\partial_j\varphi=-\int g_j\varphi$。这就证明了弱梯度的公式，而不只是原点外的经典计算。

再算 $\int |g|^p=2\pi\int_0^1 r^{1-p}\,dr$，它当且仅当 $p<2$ 时有限。在有限维中，向量长度的 $p$ 次可积等价于各分量的 $p$ 次可积（用 $|g_j|\le|g|\le |g_1|+|g_2|$ 即可）。由弱导数唯一性，不可能换另一组可积函数消掉发散。因此恰有 $1\le p<2$ 时 $u\in W^{1,p}$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 使用 $u$ 的绝对连续代表，在 $[a,b]$ 上分部积分，有
$$
-\int_{\mathbb R}\widetilde u\,\varphi'
=\int_a^b g\,\varphi+u(a)\varphi(a)-u(b)\varphi(b).
$$
若两个端点值都为零，此式表明 $D_1\widetilde u$ 正是 $g$ 的零延拓，因此 $\widetilde u\in W^{1,p}(\mathbb R)$。

反过来，若 $\widetilde u$ 有 $L^p$ 弱导数 $G$，上式给出
$$
\int_{\mathbb R}(G-g\mathbf1_{(a,b)})\varphi
=u(a)\varphi(a)-u(b)\varphi(b),
$$
其中 $g\mathbf1_{(a,b)}$ 表示零延拓。取一列介于 $0$ 和 $1$ 之间的测试函数，在 $a$ 处取 $1$，支撑缩到 $a$ 并避开 $b$。因左边的函数局部可积，左边沿这列测试函数趋零，而右边恒为 $u(a)$，所以 $u(a)=0$。交换两个端点得到 $u(b)=0$。最后由定理 8.8，两个端点值都为零恰等价于 $u\in W^{1,p}_0(I)$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 例 8.2 给出的弱导数在 $x<0$ 取 $-1$、在 $x>0$ 取 $1$，它与 $u$ 都本质有界。因此 $u\in W^{1,\infty}$。设 $v$ 光滑，记 $c=v'(0)$。由于 $v'$ 连续，靠近 $0$ 左侧的开区间上，$|v'-D_1u|$ 可任意接近 $|c+1|$；在右侧同样任意接近 $|c-1|$。这些区间都有正测度，故
$$
\|v'-D_1u\|_{L^\infty}\ge\max\{|c+1|,|c-1|\}\ge1.
$$
所以光滑函数不能在 $W^{1,\infty}$ 范数下逼近 $u$。

但令 $v_\varepsilon(x)=\sqrt{x^2+\varepsilon^2}$，则 $0\le v_\varepsilon(x)-|x|\le\varepsilon$，从而函数本身一致收敛；并且
$$
v_\varepsilon'(x)=\frac{x}{\sqrt{x^2+\varepsilon^2}}
$$
在 $x\ne0$ 时逐点趋向所需的弱导数，绝对值始终不超过 $1$。区间测度有限，由支配收敛，导数在每个有限 $L^p$ 范数中收敛。因此取 $\varepsilon=1/n$ 即给出题目所求的共同光滑逼近列。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 取定理 8.8 给出的绝对连续代表。函数 $s\mapsto\max(s,0)$ 是 $1$-Lipschitz，因此对任意有限列互不相交的子区间，$u_+$ 的各端点变化量之和不大于 $u$ 的对应和。由绝对连续的定义，$u_+$ 仍绝对连续。

在 $u(x)>0$ 或 $u(x)<0$ 的点，连续性确保 $u$ 在一个邻域中同号，因此在 $u$ 可导处，$u_+$ 分别具有导数 $u'$ 或 $0$。若 $u(x)=0$ 且 $u$ 在 $x$ 的导数非零，则 $u(x+h)=u'(x)h+o(|h|)$，在充分小的非零 $h$ 上不为零。这样的 $x$ 是零点集的孤立点；孤立点至多可数，因为每个都可放入一个只含它这一个零点的有理端点区间，不同孤立点不能使用同一区间。因此除去零测集后，零点处若 $u$ 可导，则 $u'(x)=0$；此时 $|u_+(x+h)-u_+(x)|\le |u(x+h)-u(x)|$ 也给出 $u_+'(x)=0$。

综上，$u_+'=\mathbf1_{\{u>0\}}u'$ 几乎处处，所以 $u_+'$ 属于 $L^p$，且 $|u_+|\le|u|$。绝对连续函数是它的几乎处处导数的积分加常数。因此定理 8.8 给出 $u_+\in W^{1,p}$，其弱导数正是所求公式。若 $u(a)=u(b)=0$，取正部不会改变两个零端点，再用定理 8.8 即知 $u_+\in W^{1,p}_0$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 令 $w(t)=t(\ell-t)$。它属于 $W^{1,2}(0,\ell)$ 且两端为零。由定理 8.8，取 $\varphi_n\in C_c^\infty(0,\ell)$ 使 $\varphi_n\to w$ 于 $W^{1,2}(0,\ell)$。令 $u_n(x_1,x')=\varphi_n(x_1)\eta(x')$，则 $u_n$ 是 $\Omega$ 上的测试函数。用 Fubini，$u_n-u=(\varphi_n-w)\eta$ 的 $L^2$ 范数是两个因子的 $L^2$ 范数之积；第一方向导数也一样，只将第一因子改成 $\varphi_n'-w'$，其余方向导数只将第二因子改成 $\eta$ 的相应偏导。所有这些差都趋零，所以 $u_n\to u$ 于 $H^1(\Omega)$，证明 $u\in H_0^1(\Omega)$。

直接积分得
$$
\int_0^\ell t^2(\ell-t)^2\,dt=\frac{\ell^5}{30},
\qquad
\int_0^\ell(\ell-2t)^2\,dt=\frac{\ell^3}{3}.
$$
在 $\|u\|_2/\|D_1u\|_2$ 中约掉公共因子 $\|\eta\|_2$，得到 $\ell/\sqrt{10}$。因此在这族条带上，任何形如 $\|u\|_2\le C(\ell)\|D_1u\|_2$ 的统一估计都必须有 $C(\ell)\ge\ell/\sqrt{10}$。这说明定理 9.2 的线性宽度因子有正确量级，但并不宣称常数 $\ell$ 最优。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 取 $B(a,r)\subseteq\Omega$，并固定非零 $\phi\in C_c^\infty(B(0,1))$。对充分大的 $\lambda$，令
$$
u_\lambda(x)=\lambda^{d/p-1}\,\phi\bigl(\lambda(x-a)\bigr).
$$
支撑包含于 $B(a,1/\lambda)\subseteq B(a,r)$。换元得
$$
\|u_\lambda\|_p=\lambda^{-1}\|\phi\|_p,\qquad
G_p(u_\lambda;\Omega)=G_p(\phi;\mathbb R^d),
$$
所以 $W^{1,p}$ 范数有统一上界。若 $q<\infty$，同样的换元给出 $\|u_\lambda\|_q=\lambda^{d/p-1-d/q}\|\phi\|_q$。因为 $q>p^*$ 且 $d/p-1=d/p^*$，指数严格为正，故此范数趋于无穷。若 $q=\infty$，范数为 $\lambda^{d/p-1}\|\phi\|_\infty$，也趋于无穷。这一构造是把越来越高的峰值放进越来越小的球，而不改变其梯度的 $L^p$ 总量。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 可将 $u$ 在单位球外取零，因为 $\eta$ 的支撑紧含在半径 $1/2$ 的球内。设 $r=|x|$。在 $r$ 足够小时 $\eta=1$，有
$$
|\nabla u(x)|=\frac{1}{r\log(e/r)}.
$$
其他地方的函数和经典梯度均光滑、支撑有界，故只需检查原点附近。令 $t=\log(e/r)$，对某个足够小的 $r_0$ 及其对应的 $t_0$，两个径向积分分别满足
$$
\int_0^{r_0}|\log\log(e/r)|^d r^{d-1}\,dr
=e^d\int_{t_0}^{\infty}(\log t)^d e^{-dt}\,dt<\infty,
\qquad
\int_0^{r_0}\frac{dr}{r\log^d(e/r)}
=\int_{t_0}^{\infty}t^{-d}\,dt<\infty.
$$
第二个积分用到 $d\ge2$。于是函数和原点外算出的梯度各分量均属于 $L^d$。

还需证明这个梯度是全空间的弱梯度。对测试函数，在去掉半径 $\varepsilon$ 的球后分部积分，外端可以取在支撑以外，不留边界项；内球面项的绝对值至多为常数乘 $\varepsilon^{d-1}\log\log(e/\varepsilon)$，因为内球面的面积与 $\varepsilon^{d-1}$ 成正比。此项趋于零。体积分利用函数和梯度在紧集上的可积性取极限，正好得到弱导数的测试式。所以 $u\in W^{1,d}(\mathbb R^d)$。用半径充分小的磨光核，近似函数保留支撑于 $B$ 的性质；由引理 8.3 和推论 8.4，磨光在 $W^{1,d}$ 范数下趋近 $u$。限制到 $B$ 就证明 $u\in W^{1,d}_0(B)$。

然而在 $\eta=1$ 的小球里，$\log\log(e/|x|)$ 在趋近原点时趋于无穷；对任意高的阈值，大于它的点集仍含一个去心小球，测度为正。故 $u$ 不本质有界，原点本身怎样赋值不影响这个结论。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 若 $k>j$，两圆心相距至少 $2^{-j-1}$，而两半径相加至多为 $3\cdot 2^{-j-4}$，故这些球两两不交。记单位球体积为 $\omega_d$，则 $m_j=\omega_d 2^{-d(j+3)}$。于是
$$
\int_\Omega |u|^p=\sum_j m_j^{1-p/p^*}
=\sum_j m_j^{p/d}<\infty,\qquad
\int_\Omega |u|^{p^*}=\sum_j 1=\infty.
$$
因为这些球向 $0\notin\Omega$ 聚集，一个紧含于 $\Omega$ 的支撑只能和有限个 $B_j$ 相交。对测试函数 $\varphi$，在每个相交的球上，它的限制仍在开球内紧支撑，因为球面属于 $\Omega$ 的补集。于是 $\int_{B_j}\partial_i\varphi=0$。乘球内常值 $m_j^{-1/p^*}$ 并作有限求和得到 $\int_\Omega u\,\partial_i\varphi=0$，所以每个 $D_i u=0$。这证明 $u\in W^{1,p}(\Omega)$。

但 $u$ 不在 $W^{1,p}_0(\Omega)$：若在，由于 $\Omega$ 有限宽，定理 9.2 应给出 $\|u\|_p\le \ell\cdot0=0$。本例中 $u$ 非零，故不能套用推论 9.6 的零边界估计。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 记 $2^*=2d/(d-2)$，$q=2d/(d+2)$，两者互为 Hölder 共轭指数。由推论 9.6，
$$
\left|\int_\Omega f v\right|
\le\|f\|_q\,\|v\|_{2^*}
\le C_{d,2}\,\|f\|_q\, G_2(v;\Omega).
$$
因此右端是梯度范数下的有界线性泛函。因 $\Omega$ 有界，它位于某个有限宽度条带中。定理 9.2 使梯度范数与 $H^1$ 范数在 $H_0^1(\Omega)$ 上等价；后者是 Hilbert 空间 $H^1$ 的闭子空间，所以也在梯度内积下完备。这允许在该内积下使用 Riesz 表示定理，得到唯一 $u$，恰满足题目的弱等式。

取 $v=u$，得 $G_2(u;\Omega)^2\le C_{d,2}\|f\|_q G_2(u;\Omega)$。若梯度范数为零，上界直接成立；否则相除。最终
$$
G_2(u;\Omega)\le C_{d,2}\|f\|_q
=\frac{2(d-1)}{(d-2)\sqrt d}\,\|f\|_{2d/(d+2)}.
$$
证明只用了边界的闭包定义，没有假定 $\partial\Omega$ 光滑，也没有声称 $u$ 在每一点都能以经典二阶导数满足方程。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 令 $L=\operatorname{diag}(\ell_1,\ldots,\ell_d)$，用 $x=Lz$ 将单位立方体映到 $B$。若 $u\in H^1(B)$，取 $v(z)=u(Lz)$。在弱导数的积分定义中用这个仿射换元，得 $D_jv(z)=\ell_j(D_j u)(Lz)$：体积因子 $\det L$ 同时出现于两侧，而换元后的测试函数第 $j$ 个导数多出 $\ell_j^{-1}$，整理即得该式。逆换元同理。由于每个 $\ell_j>0$，这些常数给出两个方向的 $H^1$ 范数界。用引理 10.1 逼近 $v$，再把逼近函数推回 $B$，即得 $B$ 上的稠密性。

对光滑 $u$，固定其余坐标，沿长度 $\ell_j$ 的坐标段记 $v(t)=u(x)$。对端点 $b$ 和任意 $s$，有
$$
|v(b)|^2\le |v(s)|^2+2\int_0^{\ell_j}|v(t)|\,|v'(t)|\,dt .
$$
先对 $s\in(0,\ell_j)$ **取平均**，再对其余坐标积分；得第一项为 $\ell_j^{-1}\|u\|_2^2$，第二项由 Cauchy–Schwarz 不超过 $2\|u\|_2\|D_j u\|_2$。由稠密性与 $L^2$ 的完备性，迹连续延拓，且原不等式在极限中保留。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $u$ 已光滑到闭立方体，直接限制可见两条侧面 $x=0,1$ 以及底面 $y=0$ 的迹都为零，顶面 $y=1$ 的迹为 $x(1-x)$。这个顶面函数不为零，故由推论 10.3，$u\notin H_0^1(Q)$。

对 $\phi\in C_c^\infty(\mathbb R^2)$，边项公式给出
$$
\int_{\mathbb R^2}U\,\partial_y\phi
=-\int_Q x(1-x)\phi(x,y)\,dx\,dy+\int_0^1 x(1-x)\phi(x,1)\,dx .
$$
取非负非零的 $\eta\in C_c^\infty((0,1))$，再取 $\rho\in C_c^\infty(\mathbb R)$ 使 $\rho(0)=1$。令 $\phi_n(x,y)=\eta(x)\rho(n(y-1))$，则
$$
\|\phi_n\|_{L^2(\mathbb R^2)}^2
=n^{-1}\|\eta\|_2^2\|\rho\|_2^2\longrightarrow0,
\qquad
\int_0^1 x(1-x)\phi_n(x,1)\,dx=\int_0^1 x(1-x)\eta(x)\,dx>0 .
$$
若边项能写成某个 $L^2$ 函数与测试函数的积分，由 Cauchy–Schwarz 它在这列测试函数上必须趋于零，矛盾。体积分项已由 $L^2$ 函数给出，故 $U$ 的 $y$ 方向弱导数不能是 $L^2$ 函数。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 对任意 $v\in H^1(Q)$，把定理 10.2 的单面不等式对两端和各方向求和，再用有限维 Cauchy–Schwarz，
$$
\|\gamma v\|_{L^2(\partial Q)}^2
\le 2d\|v\|_2^2+4\|v\|_2\sum_{j=1}^d\|D_jv\|_2
\le 2d\|v\|_2^2+4\sqrt d\,\|v\|_2\|\nabla v\|_2.
$$
对 $v=u_n-u_m$，因 $(u_n)$ 在 $H^1$ 中有界，$\|\nabla v\|_2$ 有一个与 $m,n$ 无关的上界。又因 $(u_n)$ 在 $L^2$ 中是 Cauchy 列，$\|v\|_2$ 双指标趋于零，故迹的平方误差也趋零。这比只知道 $\|\gamma v\|\le C\|v\|_{H^1}$ 多用了一个趋零的因子。

从任意 $H^1(Q)$ 有界列出发，定理 10.5 先给出在 $L^2(Q)$ 收敛的子列。把刚证的结论用于该子列，其迹在 $L^2(\partial Q)$ 中是 Cauchy 列，因此由完备性收敛。这就是线性算子 $\gamma$ 的紧性。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 取 $0\ne\psi\in C_c^\infty(\mathbb R^d)$，使其支撑在半径为 $1$ 的球中，令 $u_n(x)=\psi(x-3n e_1)$，其中 $e_1$ 是第一个单位坐标向量。平移保持 $L^2$ 范数，导数也只作同一个平移，所以 $\|u_n\|_{H^1}=\|\psi\|_{H^1}$。不同项的支撑互不相交，故 $m\ne n$ 时
$$
\|u_n-u_m\|_2^2=\|u_n\|_2^2+\|u_m\|_2^2=2\|\psi\|_2^2>0.
$$
于是无 $L^2$ Cauchy 子列，也无 $L^2$ 收敛子列。这里函数和梯度的积分有界，并不能防止支撑整体移向无穷远。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 每个 $u_n$ 都光滑且在每个面上为零，因此由推论 10.3 属于 $H_0^1(Q)$。逐坐标积分，利用 $\int_0^1\sin^2(k\pi t)\,dt=\int_0^1\cos^2(k\pi t)\,dt=1/2$（正整数 $k$），得到
$$
\|u_n\|_2^2=\frac{1}{2^d n^2},\qquad
\|D_1u_n\|_2^2=\frac{\pi^2}{2^d},\qquad
\|D_j u_n\|_2^2=\frac{\pi^2}{2^d n^2}\quad(2\le j\le d).
$$
所以函数在 $L^2$ 中趋零，而整个序列在 $H^1$ 中有界。若 $n\ne m$，$\cos(n\pi t)$ 与 $\cos(m\pi t)$ 在 $(0,1)$ 上正交：将其乘积写为两项非零整数频率的余弦之和，每项积分为零。故 $D_1u_n$ 与 $D_1u_m$ 正交，于是
$$
\|u_n-u_m\|_{H^1}^2\ge\|D_1u_n-D_1u_m\|_2^2=2\pi^2/2^d .
$$
所以没有 $H^1$ 收敛子列。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 由 $1/n\le1$ 与 Cauchy–Schwarz，
$$
|a(u,v)|\le\sum_{n\ge1}|u_nv_n|\le\|u\|_2\|v\|_2 .
$$
又 $(1/n)_{n\ge1}\in\ell^2$，所以 $|F(v)|\le\bigl(\sum_{n\ge1}1/n^2\bigr)^{1/2}\|v\|_2$。若 $u\ne0$，至少一个平方项 $u_n^2/n$ 严格为正，因此 $a(u,u)>0$。然而令 $e_n$ 为第 $n$ 个标准单位向量，$a(e_n,e_n)=1/n$ 而 $\|e_n\|_2=1$，说明没有统一的强制常数 $\alpha>0$。若存在解，分别取 $v=e_n$ 得 $u_n/n=1/n$，故 $u_n=1$ 对所有 $n$ 成立，与 $u\in\ell^2$ 矛盾。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** Poincaré 不等式给出
$$
a(v,v)\ge\alpha\|\nabla v\|_2^2-\|c^-\|_\infty\|v\|_2^2
\ge(\alpha-\ell^2\|c^-\|_\infty)\|\nabla v\|_2^2 .
$$
因给定的括号严格为正，可以用它替代原来的强制常数。连续性与载荷上界仍由同样的证明给出，故解唯一存在，且
$$
\|\nabla u\|_2\le
\frac{\ell\|f\|_2+\|G\|_2}{\alpha-\ell^2\|c^-\|_\infty}.
$$

在 $(0,1)$ 上取 $A=1$、$c=-\pi^2$、$f=G=0$。函数 $u(x)=\sin(\pi x)$ 满足经典方程 $-u''-\pi^2u=0$ 与两端零值；由第八章定理 8.8，它在 $H_0^1(0,1)$。积分分部并用密度延伸，得它也是弱解，而零函数也是弱解。这个例子说明不加控制地允许负的零阶项会破坏唯一性，不说明前面的充分阈值最优。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 令 $e=u-\widetilde u$，并把两套双线性型和泛函记作 $a,\widetilde a$ 及 $F,\widetilde F$。将两套弱方程相减，得到
$$
a(e,v)=(F-\widetilde F)(v)+(\widetilde a-a)(\widetilde u,v),\qquad v\in H_0^1(\Omega).
$$
取 $v=e$，左端至少为 $\alpha\|\nabla e\|_2^2$。第一项的模由
$$
|(F-\widetilde F)(e)|
\le(\ell\|f-\widetilde f\|_2+\|G-\widetilde G\|_2)\|\nabla e\|_2
$$
控制。第二项中矩阵差项的模至多为 $\|A-\widetilde A\|_\infty\|\nabla\widetilde u\|_2\|\nabla e\|_2$；零阶差项至多为 $\|c-\widetilde c\|_\infty\|\widetilde u\|_2\|e\|_2$，再用两次 Poincaré 上界可将后一项改写为 $\ell^2\|c-\widetilde c\|_\infty\|\nabla\widetilde u\|_2\|\nabla e\|_2$。若 $\|\nabla e\|_2=0$，所需估计自动成立；否则约去一个因子 $\|\nabla e\|_2$ 即得结果。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 对 $w(x)=x_1$，有 $A\nabla w=(1+x_1,0,\ldots,0)$，故 $-\operatorname{div}(A\nabla w)=-1$。它有题给迹，且对紧支撑测试函数做分部积分得到 $a(w,v)=-\int_Q v=F(v)$。由连续性，这一等式延伸到所有零迹测试函数。于是由推论 11.4，$u=w$ 是唯一弱解；减去原提升后的解为零。

记 $\eta(x)=\prod_{j=1}^d x_j(1-x_j)$。它光滑且各面为零，故 $\eta\in H_0^1(Q)$，$\widetilde w=w+\eta$ 有相同的迹。减去新提升后的方程为
$$
a(z,v)=F(v)-a(\widetilde w,v)=-a(\eta,v).
$$
由唯一性，$z=-\eta$，所以 $\widetilde w+z=w$，原边值问题的解不变。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 写 $A=I+xJ$，其中 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。由于 $J$ 反对称，$\xi\cdot A\xi=|\xi|^2$；又 $J^{\mathsf T}J=I$，故 $A^{\mathsf T}A=(1+x^2)I$，从而 $\|A\|_{\mathrm{op}}\le\sqrt2$。定理 11.2 的系数条件成立。对任意光滑 $v$，
$$
A\nabla v=(\partial_xv-x\partial_yv,\ x\partial_xv+\partial_yv),\qquad
-\operatorname{div}(A\nabla v)=-\Delta v+\partial_yv
$$
（这里取足以交换混合偏导的光滑性）。后一个等式中，两个乘 $x$ 的混合偏导恰好抵消。$w$ 光滑且各面为零，由推论 10.3 在 $H_0^1(Q)$ 内。根据 $f$ 的定义，$w$ 满足右端方程；对紧支撑测试函数分部积分，再延伸到 $H_0^1(Q)$ 后即可用定理 11.2 的唯一性，故弱解是 $w$。

但 $a(v,v)=\int_Q|\nabla v|^2$，因为反对称部分的二次型恒零。对 $\phi\in C_c^\infty(Q)$，
$$
\left.\frac{d}{ds}J(w+s\phi)\right|_{s=0}
=\int_Q \nabla w\cdot\nabla\phi-\int_Q f\phi
=-\int_Q\partial_y w\,\phi .
$$
取非负非零的 $\phi$，支撑在 $(0,1)\times(0,1/2)$ 内，则 $\partial_y w=\pi\sin(\pi x)\cos(\pi y)$ 在支撑上严格为正。导数为负，沿这个方向作充分小的正变动就使 $J$ 降低，所以 $w$ 不是最小元。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1** 取
$$
u(x)=\frac1{24}-\frac1{2d}\sum_{\ell=1}^d(x_\ell-1/2)^2.
$$
每个坐标方向的二阶导数为 $-1/d$，故 $-\Delta u=1$。在 $x_\ell=1$ 时 $\partial_\ell u=-1/(2d)$，外法向为正；在 $x_\ell=0$ 时 $\partial_\ell u=+1/(2d)$，外法向为负，所以两面都是同一个 $-1/(2d)$。每个 $(x_\ell-1/2)^2$ 的积分为 $1/12$，故常数 $1/24$ 正好使平均为零。光滑核对加分部积分证明它满足弱式，由定理 12.2 即是归一化解。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2** $u=x_1-1/2$ 平均为零，$A\nabla u=(2,0)$ 是常向量，散度为零。在左右两边点乘外单位法向分别给 $-2,+2$；在上下两边为零。于是分部积分得到弱式，这个零均值解唯一。普通法向导数只点乘 $\nabla u$ 而没有乘 $A$，所以在左右边只得 $-1,+1$，不是题设的加权通量。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3** 令 $u=C+x_1$，则 $-\Delta u=0$。在 $x_1=0$ 上有 $\partial_\nu u+u=-1+C$，按数据为零，所以 $C=1$；在 $x_1=1$ 上只有法向导数 $1$，其余面法向导数和边界项均为零。故 $u=1+x_1$ 满足全部数据，且 $\int_{\partial Q}\beta u=1=\int_{\partial Q}g$，两面面积均为一。正权重只在一个面上，仍由定理 12.4 保证唯一。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4** 常数 $u=s/\epsilon$ 梯度为零，Robin 项恰好等于 $s$，因此由唯一性它就是解。单位立方体的体积为一，所以 $\|u\|_{L^2}=|s|/\epsilon\to\infty$。当 $\epsilon=0$ 时，$\int_Q f+\int_{\partial Q}g=2ds\ne0$，故不是一个相容的 Neumann 问题。把 $v=1$ 代入（12.4），左端等于 $1$，右端等于 $C\cdot2d\epsilon$，所以最佳 $C$ 至少为 $1/(2d\epsilon)$，不可能有与 $\epsilon$ 无关的统一估计。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5** 用 $\widetilde u$ 测试 $u$ 的弱式，所求左端即 $a(u,\widetilde u)$；用 $u$ 测试 $\widetilde u$ 的弱式，所求右端即 $a(\widetilde u,u)$。因 $A$ 对称，两体积分相等，边界乘积也对称。若 $A$ 不对称，边界乘积不会出问题，但两体积分之差为 $\int_Q ((A-A^{\mathsf T})\nabla u)\cdot\nabla\widetilde u$，没有理由自动为零。真正缺的步骤是交换测试与解，不是弱解的存在性。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1** 两个函数都是光滑零迹函数，按第十章属于 $H_0^1$。对第一项两次偏导分别给 $-(2\pi)^2$ 和 $-\pi^2$ 倍自身，第二项的次序相反，因此 $-\Delta$ 都给 $5\pi^2$ 倍自身。分部积分即验证弱特征式。它们的内积含 $\int_0^1\sin(\pi x)\sin(2\pi x)\,dx=0$，且各自非零，所以 $5\pi^2$ 的特征空间至少二维。这不能单独排除其他特征函数也有同一特征值。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2** 记 $s(x)=\sin(\pi x)$，令 $z=w/s$（在 $w$ 的紧支撑外取零）。展开 $(sz)'^2=(s')^2z^2+ss'(z^2)'+s^2(z')^2$。对中间项积分分部，有 $(s')^2-(ss')'=-ss''=\pi^2s^2$，故
$$
\int_0^1 |w'|^2-\pi^2\int_0^1|w|^2
=\int_0^1 s^2|z'|^2\ge0.
$$
对立方体中紧支撑光滑的 $v$，固定其余坐标，沿坐标 $x_\ell$ 用这个估计再积分，得 $\int_Q|\partial_\ell v|^2\ge\pi^2\int_Q|v|^2$。求和及 $H_0^1$ 稠密性给 $\lambda_1\ge d\pi^2$。非零函数 $\prod_{\ell=1}^d\sin(\pi x_\ell)$ 零迹，且 $-\Delta$ 给 $d\pi^2$ 倍自身，分部积分验证弱式，故也达到下界。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3** 记 $f_j=(f,\phi_j)_H$。Parseval 给 $\|u-u_M\|_H^2=\sum_{j>M}|f_j|^2/\lambda_j^2\le\|f\|_H^2/\lambda_{M+1}^2$；能量展开则给 $\|u-u_M\|_a^2=\sum_{j>M}|f_j|^2/\lambda_j\le\|f\|_H^2/\lambda_{M+1}$。都取平方根即得。取单位 $f=\phi_{M+1}$，尾部只含第 $M+1$ 项，两个不等式都取等号，重根时这个选择仍有效。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4** 取任一个 $W\subset H_0^1(Q)$ 的 $k$ 维子空间。每个 $w\in W$ 的迹为零，所以 Robin 与 Dirichlet 能量在这上面相同。Robin 的极小极大还允许 $H^1(Q)$ 中有非零迹的子空间，而 $H_0^1(Q)\subset H^1(Q)$，故其最小值不大于 Dirichlet。增大两个 Robin 问题间的 $\beta$ 是在固定候选集合上抬高分子；改到 Dirichlet 则限制了候选集合，不能混作一种变化。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5** $\lambda=0$ 时以特征函数自身测试，得梯度平方积分为零，因此它在连通立方体上为常数；反之各常数都是零特征函数。若 $\lambda>0$，用 $v=1$ 测试得 $0=\lambda\int_Q\phi$，故均值为零。对 $\phi(x)=\cos(\pi x_1)$，$-\Delta\phi=\pi^2\phi$，在 $x_1=0,1$ 的法向导数因正弦为零而消失，在其余面因为与有关坐标无关也为零，故这是弱特征函数。它表明第一正特征值至多为 $\pi^2$；要断言恰好等于 $\pi^2$，还需证明对应零均值 Poincaré 界或完整刻画比它更小的候选模态。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解答 14.1。** 令 $y=x+he_i$，则 $\int u(x+he_i)\phi(x)\,dx=\int u(y)\phi(y-he_i)\,dy$。与未平移项相减再除以 $h$，因 $\delta_{-h}^i\phi(y)=(\phi(y-he_i)-\phi(y))/(-h)$，便得到 (14.1)。一维例中 $\delta_h(x^2)=2x+h$，而错误地不平移只会给 $x+x=2x$。用 $a_h=x+h$ 后所得 $(x+h)\cdot1+1\cdot x$ 恰补上了漏掉的 $h$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解答 14.2。** 对 $0<h<1$，在 $x\le-h$ 差商为 $-1$，在 $-h<x<0$ 为 $1+2x/h$，在 $x\ge0$ 为 $1$。因此与 $\operatorname{sgn}x$ 不同只在 $(-h,0)$ 上，误差平方积分是 $\int_{-h}^0(2+2x/h)^2\,dx=4h/3$，趋于零。另一方面，$\delta_h(\operatorname{sgn}x)$ 在 $(-h,0)$ 等于 $2/h$、其它处几乎处处为零，所以平方范数为 $4/h$。若 $\operatorname{sgn}x$ 在零附近属于 $H^1$，(14.3) 会对足够小步长给一致界，矛盾。因而 $u'= \operatorname{sgn}x$ 不是局部 $H^1$，$u$ 也不是零附近的 $H^2$ 函数。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解答 14.3。** 已经足够。对每个紧支撑光滑 $\phi$，将 $\int\delta_{h_j}^i u\,\phi$ 按 (14.1) 转移，右侧极限是 $-\int u\,\partial_i\phi$。一致范数界将这个泛函限制在 $M\|\phi\|_2$ 内，由 Riesz 表示得到 $L^2$ 弱导数。单个固定步长则不够：以含零的内区上的 $\operatorname{sgn}x$ 为例，对每个固定 $h\ne0$，差商绝对值至多 $2/|h|$，故在有界内区平方可积，但练习 14.2 说明它在零附近不属于 $H^1$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解答 14.4。** 令 $\eta(x)=1$ 于小球，外圈取 $(R-|x-x_0|)/(R-r)$，其外为零，$x_0$ 是共同球心。这个 $\eta$ 是紧支撑的 Lipschitz 函数，$\nabla\eta$ 几乎处处存在且范数至多 $(R-r)^{-1}$。$\eta^2u$ 仍是紧支撑 $H^1$ 函数，可用局部光滑逼近代入弱式。由 $f=0$ 时的能量不等式 $\lambda X^2\le2\Lambda XY$，若 $X=0$ 无须再证，否则除以 $\lambda X$ 得 $X\le 2\Lambda Y/\lambda$。结合 $\eta=1$ 于小球和 $Y\le\|u\|_{L^2(B_R)}/(R-r)$ 即得题式。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解答 14.5。** $\nabla(u-c)=\nabla u$，所以 $v=u-c$ 仍满足同一弱方程、同一右端 $f$。将 (14.4) 用于 $v$，左边完全不变，右侧的两处 $u$ 均可换成 $v$。若 $f=0$，只需最小化 $\int |u-c|^2|\nabla\eta|^2$。当分母非零，完成平方给出最小值点
$$
c_*=\frac{\int u|\nabla\eta|^2}{\int|\nabla\eta|^2}.
$$
若 $|\nabla\eta|^2$ 几乎处处为零，右端的这项对所有 $c$ 都为零，无须选择平均值。

</div>

[返回第十四章习题](14_difference_quotients_and_local_energy_estimates.md#习题)

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解答 15.1。** $u'=-x_+$ 连续，且其弱导数为 $-\mathbf 1_{(0,1)}$。可在零点两侧分部积分检验：第一导数在零点连续，所以第二导数没有附加点质量。于是 $-u''=f$，且 $u,u',u''$ 都在区间的 $L^2$ 中，所以 $u\in H^2$。再求一次弱导，$u'''=-\delta_0$，不能用 $L^2$ 函数表示，因此不在任何含零小区间的 $H^3$ 中。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解答 15.2。** 取任意 $c$，令 $u(x)=c+bx/a_-$ 于 $x\le0$、$u(x)=c+bx/a_+$ 于 $x\ge0$。函数连续有界且分段斜率有界，为 $H^1$，而 $au'=b$ 几乎处处，所以确有恒定通量。$u'$ 的跳跃是 $b(1/a_+-1/a_-)$，故 $u''=b(1/a_+-1/a_-)\delta_0$。当且仅当 $b=0$ 或 $a_+=a_-$，跳跃系数为零，此时 $u''=0$ 属于 $L^2$。其余情况该点质量不能由 $L^2$ 函数表示。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解答 15.3。** 常矩阵满足 $\delta_h A=0$，所以试验式的两项系数差商贡献 $KU X,2KUY$ 全都消失。右边仍保留 $-\int f\,\delta_{-h}w$，并不把差商分给 $f$。将 $w=\eta^2\delta_h u$ 延零后，由 (14.3) 的全空间同一估计以及乘积求导，$\|\delta_{-h}w\|_2\le\|\partial_i w\|_2\le X+2Y$。于是 $|\int f\,\delta_{-h}w|\le\|f\|_2(X+2Y)$，只要求 $f$ 可平方积分。这样得到的界对步长一致。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解答 15.4。** 先对 $u$ 用定理 15.1，得 $u\in H^2_{\mathrm{loc}}$，于是 $\partial_i u$ 已是 $H^1_{\mathrm{loc}}$。分布中对方程求导，常系数保证 $-\Delta(\partial_i u)=\partial_i f$。后一右端由假设属于 $L^2_{\mathrm{loc}}$，故再次用定理得到 $\partial_i u\in H^2_{\mathrm{loc}}$；对每个 $i$ 得 $u\in H^3_{\mathrm{loc}}$。变量系数时乘积求导还产生 $-\operatorname{div}((\partial_i A)\nabla u)$，移到右边是 $+\operatorname{div}((\partial_i A)\nabla u)$。这个项不能省略，在只有一阶系数控制时也不能无条件当作 $L^2$ 数据。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解答 15.5。** 对 $\phi\in C_c^\infty(-1,1)$，由 $\phi(0)=\int_{-1}^0\phi'(x)\,dx$ 得 $|\phi(0)|\le\|\phi'\|_2$。故 $\delta_0$ 通过稠密性延拓为 $H^1_0$ 上连续泛函。取 $u(x)=|x|-1$；它在区间端点为零、属于 $H^1_0$，而 $\int u'\phi'=-2\phi(0)$，故为 $-u''=-2\delta_0$ 的弱解。由于 $u'$ 在零点跳跃，它的导数是 $2\delta_0$，不是 $L^2$ 函数，故 $u$ 不属于零附近的 $H^2$。这并不反驳定理：定理要右端局部属于 $L^2$，不能只换成对 $H^1_0$ 连续的泛函。

</div>

[返回第十五章习题](15_interior_elliptic_h2_and_poisson_bootstrapping.md#习题)

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解答 16.1。** $u$ 在 $x_d=0$ 上为零，这里函数光滑，所以迹就是限制。沿第一个坐标平移，
$$
\delta_h^{(1)}u=x_d,\qquad
\delta_h^{(d)}u=1+x_1.
$$
第一个差商在底面仍为零，第二个对于指向域内的 $h>0$ 虽然在那里可以计算，却一般不为零。因而“平移没有跑出区域”还不足以让法向差商构成零迹试验函数，切向平移则保持平底方向上的零迹。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解答 16.2。** $u|_{x_d=0}=0$，且 $\partial_d u=1/(1+x_d)$，其余方向导数为零。故 $A\nabla u=e_d$ 为常向量，右端 $f=-\operatorname{div}(A\nabla u)=0$。通量 $z=(1+x_d)u_d=1$ 的法向导数为零，由 (16.4) 后的恢复公式，
$$
u_{dd}=\frac1{1+x_d}\partial_d z-\frac1{1+x_d}\partial_d(1+x_d)\,u_d
=-\frac1{(1+x_d)^2}.
$$
通量未变化不表示梯度未变化；变化来自除去系数时产生的第二项。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解答 16.3。** $u_{xx}=2y$、$u_{xy}=2x+2y$，从 $u_y=x^2+2xy$ 可核对 $u_{yy}=2x$，所以实际右端为
$$
f=-2u_{xx}-2u_{xy}-3u_{yy}=-(10x+8y).
$$
反过来，若只知道切向和混合导数，把这两项从方程隔开，
$$
\partial_y(3u_y)=-f-2u_{xx}-2u_{xy}
=(10x+8y)-4y-(4x+4y)=6x.
$$
由于 $A_{22}$ 此处为常数，除以 $3$ 直接得到 $u_{yy}=2x$，与核对结果相符。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解答 16.4。** 取 $g(x)=x_1^2$，它在有界盒中属于 $H^2$，底面迹与原数据相同。$v=u-g$ 有零底面迹，并满足 $-\Delta v=-\Delta u+\Delta g=f+2$，所以新右端是 $f+2$，不是 $f-2$。对 $u=x_1^2+x_d^2$，原右端为 $-4$；去掉 $g$ 后 $v=x_d^2$，其右端正是 $-2=-4+2$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解答 16.5。** $z=au'$ 在 $L^2$，由方程 $z'=-f\in L^2$，故 $z\in H^1(0,R)$。$a^{-1}$ 有界、Lipschitz，弱乘积公式作用于 $u'=a^{-1}z$ 得
$$
u''=\frac{z'}a-\frac{a'}a u' .
$$
因此 $u''$ 属于 $L^2$ 且 $\|u''\|_2\le\lambda^{-1}(\|f\|_2+K\|u'\|_2)$。推导只在区间内部做分布等式，并把已知通量直接反解，不用分部积分到两个端点；是否给零 Dirichlet 迹与这个估计无关。

</div>

[返回第十六章习题](16_flat_dirichlet_boundary_tangential_differences.md#习题)

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解答 17.1。** 记 $q=2\kappa y_1$。有
$$
J=\begin{pmatrix}1&0\\q&1\end{pmatrix},\qquad
J^{-1}=\begin{pmatrix}1&0\\-q&1\end{pmatrix},\qquad
\widetilde A=\begin{pmatrix}1&-q\\-q&1+q^2\end{pmatrix}.
$$
这些分量在 $|y_1|\le R$ 上都是 Lipschitz 的，且 $\|J\|_{\mathrm{op}}^2\le\|J\|_{\mathrm{F}}^2=2+q^2\le2+4\kappa^2R^2$。所以
$$
\xi\cdot\widetilde A\xi=|J^{-T}\xi|^2\ge (2+4\kappa^2R^2)^{-1}|\xi|^2 .
$$
几何的弯曲改变了矩阵条目，但在固定小片上没有损失一致椭圆性。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解答 17.2。** 将 $u$ 零延拓到一个包住有界区域的立方体：$u\in H_0^1(\Omega)$ 可由区域内紧支撑光滑函数逼近，其零延拓也在这个立方体的 $H_0^1$ 中并保持相应范数。故零边界 Poincaré 不等式给 $\|u\|_2\le C\|\nabla u\|_2$。弱式中取 $\phi=u$，得 $\lambda\|\nabla u\|_2^2\le C\|f\|_2\|\nabla u\|_2$；零梯度时结论当然成立，否则除以 $\|\nabla u\|_2$，再合并 Poincaré 界即可。没有一步需要边界可微。二阶估计才使用 $C^{1,1}$ 图形，使 $J$ 与 $J^{-1}$ Lipschitz；这是把原系数变成平边定理允许的 $\widetilde A$，并把二阶导数换回实际坐标的关键。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解答 17.3。** $\alpha=2/3$，且极坐标下
$$
|\nabla u|^2=(\partial_ru)^2+r^{-2}(\partial_\theta u)^2
=\alpha^2r^{2\alpha-2}(\sin^2(\alpha\theta)+\cos^2(\alpha\theta))
=\alpha^2r^{2\alpha-2}.
$$
所以能量是 $\alpha^2\omega\int_0^\varepsilon r^{2\alpha-1}dr
=(\alpha\omega/2)\varepsilon^{2\alpha}=(\pi/2)\varepsilon^{4/3}$。Hessian 的上界是 $Cr^{-4/3}$，且径向二阶导数在一段正角宽内的模有同阶下界。因此正好在 $\int_0^\varepsilon r^{1-4p/3}dr$ 有限时，即 $1\le p<3/2$ 时二阶导数属于 $L^p$；$p=3/2$ 是对数发散。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解答 17.4。** $\omega=\pi/3$ 时指数为 $3$，利用三倍角公式，
$$
r^3\sin(3\theta)=3r^2 y-4y^3=3x^2y-y^3 .
$$
它的二阶导数是一次多项式，在角尖附近有界且平方可积。$\omega=\pi$ 时指数为 $1$，模态就是 $r\sin\theta=y$，在角尖附近二阶导数恒为零。后一例特别提醒：不能只按 $r^{\alpha-2}$ 的形式把所有 $\alpha=1$ 的情形判为对数发散；该模态的二阶系数正好消失。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解答 17.5。** 以 $\Phi(y_1,y_2)=(y_1,y_2-|y_1|)$ 拉平。几乎处处 $\gamma'=-\operatorname{sgn}(y_1)$，所以将第 17.1 题的计算代入得到
$$
\widetilde A=
\begin{pmatrix}
1&\operatorname{sgn}(y_1)\\
\operatorname{sgn}(y_1)&2
\end{pmatrix}
\qquad(y_1\ne0).
$$
两侧都对称正定，迹为 $3$、行列式为 $1$，最小特征值均为 $(3-\sqrt5)/2>0$，因此仍一致椭圆。但跨越 $y_1=0$ 时非对角条目跳变，不能择取任何 Lipschitz 代表；定理 16.1 中控制 $\delta_h A$ 的那条假设失效。拉平后凹角的代价移进了系数，不能只因平面和椭圆性尚在就套用边界二阶估计。

</div>

[返回第十七章习题](17_curved_boundary_h2_and_reentrant_corner.md#习题)

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** $X_t(\xi)=\xi-t\tanh\xi$，其导数为 $1-t/\cosh^2\xi$。初始最小斜率 $-1$ 在 $\xi=0$ 取得，所以首次梯度发散时刻为 $t=1$。原点特征保持在原点，(18.2) 给 $u_x(t,0)=-1/(1-t)$。但沿每条特征 $u$ 始终是初始取值，故 $|u|\le1$；坏掉的是梯度，不是状态的有界性。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $X_t(\xi)=\xi+t\tanh\xi$，且 $X_t'\ge1$，因此全程可逆。令 $a=u_0'(\xi)=1/\cosh^2\xi\in(0,1]$，则 $u_x(t,X_t(\xi))=a/(1+ta)$。这个函数对 $a$ 的导数为 $1/(1+ta)^2>0$，故最大值在 $a=1$，即 $\xi=0$、$x=X_t(0)=0$ 的特征线上达到，等于 $1/(1+t)$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 跳速为 $(3-1)/2=1$，故对 $0\le t<2$，
$$
\int_{-2}^2 u(t,x)\,dx=3(2+t)-(2-t)=4+4t .
$$
其变化率为 $4$。左流入为 $f(3)=9/2$，右流出为 $f(-1)=1/2$，二者差也是 $4$。右态虽然为负，其流量仍为正，因为 Burgers 流量是状态的平方的一半。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 将积分分在 $[-R,-t],[-t,2t],[2t,R]$，得到
$$
-(R-t)+\int_{-t}^{2t}x/t\,dx+2(R-2t)
=-(R-t)+\tfrac32t+2(R-2t)=R-\tfrac32t.
$$
初值总量为 $R$，变化为 $-3t/2$。外侧仍保持原边界值，故左右流量差为 $f(-1)-f(2)=1/2-2=-3/2$，与直接积分相符。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 记 $s=(a+b)/2$。两解只在 $[at,bt]$ 内可能不同；其 $L^1$ 差为
$$
\int_{at}^{st}(x/t-a)\,dx+\int_{st}^{bt}(b-x/t)\,dx
=\tfrac t2(s-a)^2+\tfrac t2(b-s)^2=\frac{t(b-a)^2}{4}.
$$
每个正时刻的距离都非零，显示普通弱式不唯一；但这个距离当 $t\downarrow0$ 线性趋零，因此与两份解具有同一局部 $L^1$ 初始迹完全相容。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 两者速度均为 $1$。若 $(a,b)=(3,-1)$，(19.1) 给 $(b-a)^3/12=-64/12=-16/3$，是负熵贡献；若左右交换则为 $16/3$，是正熵贡献。分布熵不等式要求系数非正，因此只允许第一份向下跳跃。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 当 $k\le a$ 或 $k\ge b$，两侧的号相同，熵集中系数仅为同号因子乘 Rankine–Hugoniot 系数，故为零（端点也由连续性成立）。当 $a<k<b$，$[q_k]=f(a)+f(b)-2f(k)$、$[\eta_k]=a+b-2k$。代入 $s=(a+b)/2$ 得系数 $(k-a)(b-k)>0$。换成反向跳跃后，速度相同而两个跳跃量都变号，所以外段仍为零，中段变为 $-(k-a)(b-k)<0$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 对固定的 $t$ 用 (19.4)，把其中终时刻的半径取为 $R-Mt>0$。对应的初始扩大区间恰为 $[-R,R]$。右端的初始差为零，故左端终时刻积分也为零，得到在 $[-R+Mt,R-Mt]$ 上几乎处处相同。外侧差异没有被假设消失；结果只说明它不能穿过以速率 $M$ 向内收缩的锥边到达这个区间。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 写 $\xi=x-st$、$\kappa=d/(2\nu)$。两个目标水平分别满足 $\tanh(\kappa\xi)=-1/2,1/2$，故距离为 $2\operatorname{arctanh}(1/2)/\kappa=(2\nu/d)\log 3$。在 $\xi>0$ 一侧，理想右态是 $s-d$，故绝对差为 $d(1-\tanh(\kappa\xi))$；左侧由奇对称给同样积分。于是全空间距离为
$$
2d\int_0^\infty(1-\tanh(\kappa\xi))\,d\xi
=\frac{2d}{\kappa}\lim_{z\to\infty}(z-\log\cosh z)=4\nu\log2 .
$$
这里量化了过渡层的消失，而两端固定状态并不用缩小。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 两跳的速度均为 $s=(a+b)/2$，故位置分别为 $st$ 和 $h+st$，距离恒为 $|h|$。两解只在这些位置之间不同，且差的绝对值恒为 $a-b$，从而全空间 $L^1$ 距离恒为 $(a-b)|h|$。这是正距离时仍保持等号的例子，所以收缩不保证严格下降。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 函数 $v=c/r$ 在原点外调和，且 $-\partial_r v=c/r^2$，乘球面面积 $4\pi r^2$ 给总量 $4\pi c$。在挖孔积分中，孔边界的外法向指向原点，故 $\partial_\nu v=c/r^2$；对测试函数 $\psi$，相应边界项是 $4\pi c$ 乘 $\psi$ 的小球面平均。另一个边界项 $-\int_{|x|=r}v\partial_\nu\psi$ 的大小为 $O(r)$。令 $r\downarrow0$，得到 $-\Delta(c/r)=4\pi c\,\delta_0$，所以 $c=1/(4\pi)$ 给单位点源。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 在 $0<r<1$，$-(r^2u')'=r^2$，解为 $u'= -r/3+C/r^2$，球心有界迫使 $C=0$。在 $r>1$，调和且远处趋零，故 $u=D/r$。在 $r=1$ 连续匹配导数得 $D=1/3$；匹配函数值得内区常数 $1/2$。所以
$$
u(r)=
\begin{cases}
1/2-r^2/6,&r\le1,\\[2pt]
1/(3r),&r\ge1.
\end{cases}
$$
分片分部积分时两个球面法向相反，函数和法向导数从连续匹配转成同一几何方向后的相等值，因而两侧边界项抵消。球心附近为光滑二次式，也没有点源。于是分布源正是指定的球内密度，不多一个壳层。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 对 $r\ge3$，由总通量 $-2\pi r m'(r)=6\pi$ 得 $m'(r)=-3/r$，因此
$$
m(3e^2)=5-3\log((3e^2)/3)=-1.
$$
全空间调和函数在每个圆上的净法向通量为零，故它的圆平均对 $r$ 的导数为零，改加它至多改平均中的常数，不改变对数项。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 平移公式 (20.2) 给 $-\Delta u=\delta_p-\delta_{-p}$，总质量为零。对固定 $p$ 与 $|x|>2|p|$，分别在 $x$ 展开 $\Phi(x\pm p)$ 到二阶。零阶和二阶项相消，得到
$$
u(x)=-2p\cdot\nabla\Phi(x)+O(|p|^3|x|^{-n-1})
=\frac{2p\cdot x}{\omega_{n-1}|x|^n}+O(|p|^3|x|^{-n-1}).
$$
余项界来自线段上 $D^3\Phi$ 的上界：高维径向幂函数三阶导齐次度为 $-n-1$；二维对数的一阶导已齐次，另求两阶同样为 $-3=-n-1$。沿 $x$ 与 $p$ 同方向时，主项非零且为 $|x|^{1-n}$ 阶；相反方向变号，所以总质量为零只消去了更大的径向项。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 设紧集 $K$ 到原点距离为 $d>0$，$\epsilon<d/2$。对 $x\in K$ 和 $|y|\le\epsilon$，连接 $x$ 和 $x-y$ 的线段距原点至少 $d/2$，故 $|\Phi(x-y)-\Phi(x)|\le C_d\epsilon$。把此界按非负且质量一的 $\rho_\epsilon$ 积分，得到一致误差至多 $C_d\epsilon$。由定理 20.2，源等于 $\rho_\epsilon$。对任意紧支撑光滑 $\psi$，换元给 $\int\rho(z)\psi(\epsilon z)\,dz\to\psi(0)\int\rho=\psi(0)$，即源在分布意义趋于单位点源。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** $|y|^2=1/4$，故 $y^*=(2,0)$。当 $x=(-1/2,0)$ 时，$|x-y|=1$，$D=|y||x-y^*|=(1/2)(5/2)=5/4$。二维 $\Phi(r)=-\log(r)/(2\pi)$，于是 $G(x,y)=\log(5/4)/(2\pi)$。在边界两点，距 $y$ 分别为 $1/2,3/2$。Poisson 核的分子相同，分母含距离平方，所以近点与远点权重之比是 $(3/2)^2/(1/2)^2=9$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 在三维 $\Delta |x|^2=6$，故 $u(r)=(1-r^2)/6$ 满足 $-\Delta u=1$ 与零边界，最大值原理给唯一性。由 (21.1)，$G(x,0)=\frac1{4\pi}(1/r-1)$；按 (21.3) 在中心积分，
$$
u(0)=\int_0^1 \frac{1/r-1}{4\pi}\,4\pi r^2\,dr
=\int_0^1 (r-r^2)\,dr=\frac16 .
$$
这里球心处的核虽发散但体积加权后可积，和直接解一致。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 坐标函数 $x_i$ 调和，(21.3) 给一阶矩 $\int\omega_i P\,dS=y_i$。令 $h(x)=x_i x_j-\delta_{ij}|x|^2/n$，用 $\Delta(x_i x_j)=2\delta_{ij}$、$\Delta|x|^2=2n$ 知它也调和。将 $h$ 代入 (21.3)，连同 $\int P\,dS=1$ 与球面上 $|\omega|=1$，得
$$
\int_{\partial B}\omega_i\omega_j P(y,\omega)\,dS
=y_i y_j+\frac{\delta_{ij}}n(1-|y|^2).
$$
求和取 $i=j$ 给 $1$，符合球面单位长度的约束。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 对任意连续非零非负 $g$，$u(y)/u(0)$ 正好是 $P(y,\omega)/P(0,\omega)$ 按 $g(\omega)P(0,\omega)dS$ 归一化后的平均。该连续比值在 $\omega=e_1$ 达到最大值 $(1+r)/(1-r)^{n-1}$，在 $\omega=-e_1$ 达到最小值 $(1-r)/(1+r)^{n-1}$。分别取非负连续函数 $g_\epsilon$，支撑在对应点的半径 $\epsilon$ 球帽内，且积分为正。平均值夹在这个小帽内比值的最小和最大之间，故 $\epsilon\downarrow0$ 时趋于相应极端值。定理 21.3 给每个 $g_\epsilon$ 的合法解，所以不能降低上界常数，也不能提高下界常数。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 若 $L=0$，两端相同。否则令 $N=\lceil 2L/\delta\rceil$，按路程把折线均分并得到节点 $x=x_0,x_1,\ldots,x_N=z$。每步欧氏距离至多 $L/N\le\delta/2$，而 $B_\delta(x_j)\subset\Omega$。把 (21.4) 的上界缩放到该球、以 $x_j$ 为中心、$x_{j+1}$ 为比较点，得到 $u(x_{j+1})\le C_n u(x_j)$，其中 $C_n=(1+1/2)/(1-1/2)^{n-1}=3\cdot2^{n-2}$。反向以 $x_{j+1}$ 作中心得 $u(x_j)\le C_n u(x_{j+1})$。逐步相乘，得
$$
C_n^{-N}u(x)\le u(z)\le C_n^N u(x).
$$
推理对有零值的非负解也成立，并没有除以可能为零的 $u(x)$。

</div>


## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**习题 22.1 解。** Bôcher 分解及求球平均给 $m(r)=q/(4\pi r)+h(0)$。代入两数并相减，得 $2=q(4-2)/(4\pi)$，所以 $q=4\pi$；再代入 $r=1/2$，得 $h(0)=2$。正则部分不由这两个数唯一确定。例如 $h(x)=2+t x_1$ 对任意 $|t|\le1$ 都保留球心值，且在单位球上大于等于一；加回 $1/|x|$ 后均满足题设。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**习题 22.2 解。** 在足够小的 $r$，$\log\log(1/r)>0$ 且趋于正无穷。因此所给上界等于 $o(\log(1/r))$，也就是 $o(\Phi(r))$，不要求 $u$ 非负就能由定理 22.2 得到调和延拓。放宽后取 $u(r)=\log(1/r)$，在穿孔处径向调和，满足新界却发散；其分布源是 $2\pi\delta_0$，说明放宽恰好允许一个真实点源。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**习题 22.3 解。** 取 $u=\partial_{x_1}\Phi=-x_1/(\omega_{n-1}|x|^n)$。关于 $x_1$ 为奇函数，故球平均恒为零；在 $x_1$ 轴上绝对值按 $|x|^{1-n}$ 发散，不可去。其径向导数在球面上也关于 $x_1$ 为奇函数，故负径向通量为零。该函数局部可积，并确实代表 $\Phi$ 的分布一阶导数：去掉小球做一次分部积分，边界项由 $r^{n-1}|\Phi(r)|\to0$ 控制。因此分布微分可交换，$-\Delta u=\partial_{x_1}\delta_0$，在试验函数 $\psi$ 上的值是 $-\partial_{x_1}\psi(0)$。这不与通量为零矛盾，因为在原点附近取常数的试验函数被它消去。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**习题 22.4 解。** 逐点取不相交的小球，在每个穿孔小球上给 $u$ 加一个常数使之非负，用推论 22.3 分解。加常数不改通量，于是 $u-q_j\Phi(\cdot-p_j)$ 在第 $j$ 个点调和延拓，且 $q_j\ge0$。其它 $\Phi(\cdot-p_k)$ 在该处本就调和，故减去所有源后整球上调和。若 $D$ 是题给子域，在避开全部小球的 $D$ 中用散度定理，内孔区域的外法向与各小球径向相反，所以
$$
-\int_{\partial D}\partial_\nu u\,dS
=\sum_j\left(-\int_{\partial B(p_j,r_j)}\partial_r u\,dS\right)
=\sum_j q_j.
$$
通量和不依赖包围这些点的子域形状。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**习题 22.5 解。** 先说明全空间有下界的调和函数必常数：加常数后可设 $h\ge0$，在半径 $R$ 的球中使用式（21.4）。固定 $x$ 后令 $R\to\infty$，两个比较常数均趋于一，给 $h(x)=h(0)$。

对 $n=2$，式（22.2）的 $m(r)=q\Phi(r)+b$ 在所有 $r>0$ 成立。Bôcher 分解给 $q\ge0$；若 $q>0$，令 $r\to\infty$ 则 $m(r)\to-\infty$，与非负矛盾。因此 $q=0$，函数延拓后是全空间非负调和函数，必为非负常数。对 $n\ge3$，令 $h=u-q\Phi$，它在全空间调和。对于 $|x|\ge1$ 有 $h\ge-q\Phi(1)$，在闭单位球又因连续而有下界，故 $h$ 也是常数 $b$。由 $u\ge0$、$\Phi(r)\to0$ 得 $b\ge0$。反之 $q\Phi+b$ 对所有 $q,b\ge0$ 都满足条件。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**习题 23.1 解。** $K1=r^{2-n}$，$Kx_j=x_jr^{-n}$。第一式径向 Laplace 算子给出 $(2-n)((2-n)+n-2)r^{-n}=0$。第二式用 $\Delta r^{-n}=2n r^{-n-2}$ 与 $\partial_j r^{-n}=-n x_jr^{-n-2}$，得到
$$
\Delta(x_jr^{-n})=2n x_jr^{-n-2}-2n x_jr^{-n-2}=0.
$$
由基本解归一化，$\partial_{x_j}\Phi=-x_jr^{-n}/\omega_{n-1}$，所以第二式是这个方向导数的 $-\omega_{n-1}$ 倍。这些调和等式只断言在穿孔区域成立。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**习题 23.2 解。** 球内解是 $U(y)=2+3y_1$。式（23.2）取 $L=1$ 得
$$
w(x)=1+\frac1r+\frac{3x_1}{r^3}.
$$
它在 $r=1$ 取指定值，并趋于一。坐标方向项的球平均为零，故球平均为 $1+1/r$。负径向通量是 $-4\pi r^2$ 乘它的导数 $-r^{-2}$，即 $4\pi$，不依赖 $r$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**习题 23.3 解。** 盘内解为 $U(y)=2+y_1^2-y_2^2$，它是调和多项式，边界的平方差为 $\cos2\theta$。反演在二维没有额外权，于是
$$
w(r,\theta)=2+r^{-2}\cos2\theta.
$$
这个解有界并趋于二，由定理 23.2 它唯一。若试图保持边值再减去一个有界调和函数，使无穷远值改变，那么该差在反演后成为边值为零且奇点可去的盘内调和函数，只能恒为零。因此不能把极限改为零。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**习题 23.4 解。** 球内解就是 $P_\ell$。由齐次性，
$$
w(x)=r^{2-n}P_\ell(x/r^2)=r^{2-n-2\ell}P_\ell(x),
\qquad
w(r\xi)=r^{2-n-\ell}P_\ell(\xi).
$$
对 $n\ge2$、$\ell\ge1$，指数 $2-n-\ell<0$，故它衰减。球面均值 $\omega_{n-1}^{-1}\int P_\ell(\xi)\,dS$ 等于 $P_\ell(0)=0$，故每层的平均和通量都是零。这个零均值也正是二维允许额外要求趋零的条件。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**习题 23.5 解。** 高维按半径缩放单位球的常数边界解，得到 $w(r)=(R/r)^{n-2}$。它满足边值、衰减与径向调和方程；乘球面面积后的负导数是 $(n-2)\omega_{n-1}R^{n-2}$。二维有限环带上径向调和式为常数加对数，解
$$
w_S(r)=\frac{\log(S/r)}{\log(S/R)},\qquad
-2\pi r w'_S(r)=\frac{2\pi}{\log(S/R)}.
$$
所给解由最大值原理唯一。通量在 $S\to\infty$ 时趋零；固定 $r>R$，$w_S(r)=1-\log(r/R)/\log(S/R)\to1$。所以先把外圈推远再对极限函数取无穷远值，得到的是一，不是每个有限问题外圈的零。这正和二维有界外域解的远处极限只能等于边界平均值相合。

</div>


## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**习题 24.1 解。** 设球心为 $x$，球面点写作 $x+r\omega$。展开平方得 $|x|^2+2r x\cdot\omega+r^2$，而 $\omega$ 的平均为零，故球面平均为 $|x|^2+r^2$ 严格大于球心值。于是 $u$ 次调和，在任何内球处都不是超调和。边界数据恒为一时，下解族含常数一，其余下解由比较均不超过一，故上包络正是常数一。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**习题 24.2 解。** 在 $|x|=R$ 上 $u=R^2$，其调和填充是常数 $R^2$。替换后
$$
u^B(x)=\begin{cases}
R^2,& |x|\le R,\\
|x|^2,& |x|\ge R.
\end{cases}
$$
它可写成 $\max(R^2,|x|^2)$，由有限最大值性质直接知次调和。在接缝也可单独检查：替换后的球心值和 $u$ 相同，附近只被抬高，所以原来的次平均不等式继续成立。径向导数在内侧为零，外侧为 $2R$，的确跳变；定义使用比较而不要求跨缝二次可微。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**习题 24.3 解。** $H=x_1^2-x_2^2$ 全空间调和（两个二阶项相消），连续到边界，在边界上等于 $g$。因此 $H$ 自己属于下解族，给 $U_g\ge H$；它也超调和，可与每一个下解比较，给 $U_g\le H$。所以得到等式，完全不需先知道其它边值的边界恢复问题。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**习题 24.4 解。** 最大值是 $|x_1|$，由调和函数的有限最大值性质知它次调和。但在原点取任一足够小的球，球面上的 $|x_1|$ 在正测集上为正，所以平均严格大于球心值零，违反调和平均恒等式。取最大值能把多份下解合成一份更好的下解，却不能保证合成结果调和；小球替换另外用球面数据求调和解，才补上这一点。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**习题 24.5 解。** 当 $g_1\le g_2$ 时，一份满足 $u\le g_1$ 的下解自然也满足 $u\le g_2$，故 $\mathcal S_{g_1}\subseteq\mathcal S_{g_2}$，取上确界得单调性。若 $c$ 为常数，映射 $u\mapsto u+c$ 使 $\mathcal S_g$ 与 $\mathcal S_{g+c}$ 双射，所以 $U_{g+c}=U_g+c$。设 $\delta=\sup_{\partial\Omega}|g_1-g_2|$，则 $g_2-\delta\le g_1\le g_2+\delta$。结合这两条性质得 $U_{g_2}-\delta\le U_{g_1}\le U_{g_2}+\delta$，所用的只有下解族定义，不需要包络自己已能取到边界值。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**习题 25.1 解。** $b(x)=1-x\cdot\xi$ 为仿射函数，故调和，且在闭球内 $x\cdot\xi\le|x||\xi|\le1$。若取等，必须 $|x|=1$ 且与 $\xi$ 同方向，因此只能在 $x=\xi$。于是 $b$ 满足全局障壁要求。对每个球面点都有这样一个障壁，定理 25.1 给 Perron 包络连续接到 $g$；和球内 Poisson 解相比，由唯一性两者相等。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**习题 25.2 解。** 以角点 $(0,0)$ 为例，任取 $r>0$，球心取 $a=(-r/\sqrt2,-r/\sqrt2)$、半径取 $r$，则 $|a|=r$。对任何闭正方形中的非零点 $x$，$x\cdot a\le0$，于是 $|x-a|^2=|x|^2+|a|^2-2x\cdot a>r^2$。所以外球唯一的接触点是该角点；其它角点经平移或反射相同。对底边内点 $(t,0)$，用球心 $(t,-r)$、半径 $r$ 已足够，其余边同理。故每个边界点满足命题 25.2，定理 25.1 给任意连续 $g$ 的连续调和解。角点没有唯一切线，所以这组条件不需要边界有处处连续的切线。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**习题 25.3 解。** 先令 $H$ 为外球面数据的 Poisson 解。任一下解 $u$ 与 $H$ 的差在外球面不正，且在穿孔域有有限上界。对任意 $\epsilon>0$，用 $\epsilon[\Phi(|x|)-\Phi(1)]$ 在足够小内圈压住这一上界，再于环带比较。让 $\epsilon\downarrow0$，得到 $u\le H$，所以 $U_g\le H$。

反向取 $r\in(0,1)$，令 $V_r=1$ 当 $|x|\le r$，且 $V_r=(\Phi(|x|)-\Phi(1))/(\Phi(r)-\Phi(1))$ 在 $r<|x|\le1$。它连续且超调和：在两侧内部各自调和；在接缝点，向内延拓外圈的调和分支会大于一，而 $V_r$ 使用常数一，所以在那里 $V_r$ 等于该调和分支的球心值、在邻域内不高过它，满足局部超平均性质。令 $C=\max(H(0)-a,0)$，则 $H-CV_r$ 次调和，外球面取 $g_S$，在零点取 $H(0)-C\le a$，是一份合法连续下解。固定 $x\ne0$ 后 $V_r(x)\to0$，故 $U_g(x)\ge H(x)$。两个方向合起来证明了所需等式。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**习题 25.4 解。** 二维由 (25.3)，容量比为
$$
\frac{\operatorname{cap}(r/2,1)}{\operatorname{cap}(r,1)}
=\frac{\log(1/r)}{\log(1/r)+\log2}\longrightarrow1.
$$
三维 $\omega_2=4\pi$，容量为 $4\pi r/(1-r)$，所以比值为 $\tfrac12(1-r)/(1-r/2)\to1/2$。前者按 $1/\log(1/r)$ 趋零，每次减半相对损失越来越小；后者按 $r$ 线性趋零，减半约使容量也减半。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**习题 25.5 解。** 记 $\Delta=\Phi(r)-\Phi(R)$。中间球面 $|x|=t$ 上，$v_*'(t)=\Phi'(t)/\Delta$，故负径向通量为 $-\omega_{n-1}t^{n-1}v_*'(t)=1/\Delta$，不依赖 $t$。能量也可由 Green 公式写成 $\int_{\partial\Omega} v_*\,\partial_\nu v_*$：外球面 $v_*=0$，内球面 $v_*=1$ 且环带的外法向是负径向，所以恰留下通量乘单位边值差，而不是通量平方。内边值改为 $a$ 后，最优解为 $a v_*$，通量为 $a/\Delta$，最小能量为 $a^2/\Delta$，其中 $a$ 可为负数，此时通量反向而能量仍非负。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** $d=1$ 时 $P_y(x)=y/[\pi(x^2+y^2)]$，置 $x=yt$ 后得到 $(1/\pi)\int_{\mathbb R}(1+t^2)^{-1}dt=1$。$d=2$ 时 $P_y(x)=y/[2\pi(|x|^2+y^2)^{3/2}]$，用极坐标消去 $2\pi$，得到 $y\int_0^\infty r(r^2+y^2)^{-3/2}dr=y[-(r^2+y^2)^{-1/2}]_0^\infty=1$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 两个核的变换相乘为 $e^{-y_1|\xi|}e^{-y_2|\xi|}=e^{-(y_1+y_2)|\xi|}$，因核在 $L^1$ 且连续，Fourier 唯一性给卷积恒等式。Plancherel 给平方范数乘子 $e^{-2y|\xi|}\le1$。当 $y>0$，只有零频上等于一；若 $f\in L^2$ 非零，其变换不可能只支撑在零测集 $\{0\}$，所以估计严格。这也解释了为什么等长两次平滑等于两段高度相加，而不是各段高度平方相加。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 由 Poisson 核半群公式 $U(x,y)=P_{a+y}(x)$。微分得
$$
 -\partial_y U(x,0)=\frac{a^2-x^2}{\pi(x^2+a^2)^2}
                    =\frac1\pi\left(\frac{x}{x^2+a^2}\right)' .
$$
原函数在正负无穷远都趋零，故全线积分为零。等价地，该核族的总质量不随高度改变，其高度导数的积分为零。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** Plancherel 与 Tonelli 先积高度，得
$$
 \int_0^\infty\|U(\cdot,y)\|_2^2\,dy
  =(2\pi)^{-d}\int_{\mathbb R^d}\frac{|\widehat f(\xi)|^2}{2|\xi|}\,d\xi .
$$
高频因 Schwartz 性可积。在 $d=1$ 若 $\widehat f(0)\ne0$，连续性给零频附近一个正下界，因此按 $|\xi|^{-1}$ 发散；若 $\widehat f(0)=0$，平滑性给 $\widehat f(\xi)=O(|\xi|)$，局部可积。且 $\widehat f(0)=\int f$。当 $d\ge2$ 时，即使零频值非零，极坐标的局部积分也只有 $\int_0^1r^{d-2}dr$ 这一有限量。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** $V$ 的切向和法向能量分别为 $\|\nabla f\|_2^2/2$、$\|f\|_2^2/2$。减去 (26.4)，得到
$$
 (2\pi)^{-d}\int_{\mathbb R^d}\tfrac12(|\xi|-1)^2|\widehat f(\xi)|^2\,d\xi .
$$
当且仅当 $\widehat f$ 在 $|\xi|\ne1$ 几乎处处为零时取等；单位频率球面是零测集，所以对 $L^2$ 数据只有 $f=0$ 取等。这个比较直接从 Fourier 两份能量得到，无需先证明两条延拓的差可由紧支撑函数逼近。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 取 $s=1/2$，$y^{2s}=y$，分母幂次 $(d+2s)/2=(d+1)/2$，且 $k_{d,1/2}=\Gamma((d+1)/2)/\pi^{(d+1)/2}=c_d$。权 $y^{1-2s}=1$，方程变成 $\Delta U=0$。又 $d_{1/2}=1$，故通量本身就是 $(-\Delta)^{1/2}$，并且 $c_{d,1/2}=c_d$。三处归一化都相同。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 在两次 Taylor 式中一阶项反号相消，$|f(x)-(f(x+z)+f(x-z))/2|\le\|D^2f\|_\infty |z|^2/2$。极坐标中近端的绝对积分由 $\int_0^1 r^{1-2s}\,dr$ 控制，在 $s<1$ 时有限；远端由常量乘 $\int_1^\infty r^{-1-2s}\,dr$，需要 $s>0$。若近端只用一阶估计，积分改成 $\int_0^1r^{-2s}\,dr$，这一路只能保证 $s<1/2$。更高阶的分数指数要求对称消项，不能靠原来的绝对估计直接越过半阶。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** $f$ 在 $x_0$ 的一个邻域内恒为零，因此每阶局部导数都与零函数一致。但
$$
 (-\Delta)^s f(x_0)=-c_{d,s}
       \int_{\mathbb R^d}\frac{f(x_0+z)}{|z|^{d+2s}}\,dz<0 .
$$
这个积分没有原点奇性，因为支撑隔着一段正距离；负号严格是因为 $c_{d,s}>0$ 且连续非负的 $f$ 在某个开球内为正。零函数在该处的通量当然为零。故通量不能只靠一个点附近的微分资料决定。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 在主值积分中换 $w=\lambda z$，分母与体积元的比给 $\lambda^{2s}$，并且对称球截断只换成半径乘 $\lambda$ 的对称截断。因此乘上 $f(\lambda x)$ 共轭并在 $x$ 上换元，边界能量指数为 $2s-d$。核的缩放也给 $U_{s,\lambda}(x,y)=U_s(\lambda x,\lambda y)$。此时梯度平方乘 $\lambda^2$，高度权记成 $y^{1-2s}=\lambda^{2s-1}(\lambda y)^{1-2s}$，体积元换出 $\lambda^{-d-1}$，积为 $\lambda^{2s-d}$，与边界结果匹配。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 对称二阶差等于 $e^{i\zeta\cdot x}(1-\cos(\zeta\cdot z))$，在零点为 $O(|z|^2)$、远处有界，故绝对可积。取归一化系数 (27.5)，旋转并缩放 $z$，用命题 27.1 中计算的常数，得
$$
 c_{d,s}\int_{\mathbb R^d}\frac{1-\cos(\zeta\cdot z)}{|z|^{d+2s}}\,dz
   =|\zeta|^{2s}.
$$
所以点态的对称主值读数为 $|\zeta|^{2s}e^{i\zeta\cdot x}$，包括零频时为零。这里把公式用在有界光滑数据的点态积分意义下，未宣称平面波属于 $L^2$ 算子的作用域。

</div>

## 第二十八章　球面单层、双层势与跳跃

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 取 $\ell=0$，则 $M_0=N_0=n-2$。由 (28.2)，单层是球内的 $1/(n-2)$、球外的 $r^{2-n}/(n-2)$，都在球面取同一值。由 (28.4)，双层在球内为 $-1$，球外乘子为 $0/N_0$，恒为零；它的外减内迹是 $1$，导数在两侧均为零。这也可由将源点法向导数在整个球面积分、在球外不含基本解奇点来解释。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** $n=3,\ell=1$ 给 $N_1=3,M_1=2$。用 $\theta_1=x_1/r$，单层内侧 $x_1/3$，外侧 $x_1/(3r^3)$；两侧在 $r=1$ 都取 $\theta_1/3$，径向导数分别为 $\theta_1/3,-2\theta_1/3$，外减内为 $-\theta_1$。双层内侧 $-2x_1/3$、外侧 $x_1/(3r^3)$；迹外减内为 $\theta_1$，径向导数则都为 $-2\theta_1/3$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 把 $y$ 写成 $R\omega$，核缩放 $R^{2-n}$，面积缩放 $R^{n-1}$，得 $\mathcal S_R\mu(x)=R\mathcal S\mu(x/R)$。求径向导数时再乘 $1/R$，正好抵消 $R$，所以原球面的外减内导数 $-\mu$ 在新球面保持不变。双层的源法向导数再多一个 $R^{-1}$，与面积缩放相乘后总因子为一，即 $\mathcal D_R\mu(x)=\mathcal D\mu(x/R)$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 常数角模态就是球面平均；平均为零后只有 $\ell\ge1$ 留下。在 (28.2) 的外侧，最慢衰减率是 $r^{-(1+n-2)}=r^{1-n}$，有限和的其他项衰减更快。双层的外侧乘子 $\ell/N_\ell$ 在 $\ell=0$ 为零，所以即使密度含常数，也无法由双层生成 $r^{2-n}$ 那一项。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 分侧对 $u=\mathcal D\mu$ 使用 Green 公式，体内 Laplace 项为零，测试函数的紧支集令远处项消失。球面边界贡献为
$$
 \int_{\mathbb S^{n-1}} \bigl[(\partial_r^-u-\partial_r^+u)\psi
                  +(u^+-u^-)\partial_r\psi\bigr]\,\mathrm d\sigma .
$$
因双层径向导数两侧相同、迹外减内为 $\mu$，得到所求。单层源反而是 $\int\mu\psi\,\mathrm d\sigma$，由测试函数的边界值读取，不需要对测试函数取法向导数。

</div>

## 第二十九章　球面的边界积分方程与迹能量

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 在内 Dirichlet 情形，$T_-$ 在常数和一阶的乘子分别为 $-1,-2/3$，故密度为 $-2-\tfrac32\theta_1$。它生成的内函数为 $2+x_1$。在外 Dirichlet 情形，$T_+$ 的一阶乘子为 $1/3$，故均值零密度取 $3\theta_1$，生成 $r^{-2}\theta_1=x_1/r^3$。需再补常数边界的单极 $2/r$，所以外解 $2/r+x_1/r^3$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 对内调和函数，散度定理要求 $\omega_{n-1}\gamma=0$，故只有 $\gamma=0$ 可解，此时任取常数。外部取
$$
 u(r)=-\frac{\gamma}{n-2}r^{2-n};
 \qquad u'(r)=\gamma r^{1-n}.
$$
于是 $u'(1)=\gamma$、$u(\infty)=0$，半径 $R$ 的总径向通量为 $\gamma R^{1-n}\omega_{n-1}R^{n-1}=\omega_{n-1}\gamma$。若计算外区域在内壁的外法线，那里符号是负的，也正好和外球面的通量相消。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 该单层的共同边界值为 $f=Y_\ell/N_\ell$，故由 (29.4)，内能量为 $\ell/N_\ell^2$，外能量为 $(\ell+n-2)/N_\ell^2$。相加得 $1/N_\ell$，与 $\langle\mu,V\mu\rangle=\langle Y_\ell,Y_\ell/N_\ell\rangle=1/N_\ell$ 相同。特别 $\ell=0$ 时能量完全在球外。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** (29.1) 在 $s=1/2$ 的平方范数权为 $1+\ell$，(29.5) 的权为 $2\ell+n-2$。逐个用 (29.3)，得到总能量下界 $\min(2,n-2)\|f\|_{H^{1/2}}^2$、上界 $\max(2,n-2)\|f\|_{H^{1/2}}^2$。内能量权是 $\ell$，常数方向为零，故不可能在整个空间给同样的正下界；若先去均值，则从 $\ell\ge1$ 可恢复等价性。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 解对边界值线性，所以差的共同边界数据是 $\sum_{\ell>N} f_\ell$。合计能量由 (29.5) 及 (29.3) 至多
$$
 C_n\sum_{\ell>N}(1+\ell)\|f_\ell\|_2^2
 \le C_n(N+2)^{1-2s}\sum_{\ell>N}(1+\ell)^{2s}\|f_\ell\|_2^2,
 \qquad C_n=\max(2,n-2).
$$
这里用 $1+\ell\ge N+2$ 及 $1-2s<0$。取平方根，得到 $\sqrt{C_n}(N+2)^{1/2-s}\|f-f^{(N)}\|_{H^s}$，再用整份 $\|f\|_{H^s}$ 也给一个更容易计算的上界。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 令 $\mathbf 1$ 表示区域上的常数一，则
$$
 P_b f=B^{-1}\langle f,\mathbf 1\rangle_{L^2}\,\mathbf 1,\qquad
 \|P_b\|_{2\to2}=\|\mathbf 1\|_2^2/B=|\Omega|/B.
$$
Cauchy–Schwarz 给上界，取归一常数达到。由 (30.2) 与定理中的一致 $H^1$ 界，$\epsilon(-\Delta_{\epsilon b})^{-1}f-P_b f=\epsilon v_\epsilon$ 且其 $L^2$ 范数至多 $C\epsilon\|f\|_2$，得算子范数收敛。$P_b$ 是投影的正倍数，但一般不是投影本身。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 取径向解 $u_\epsilon(r)=c+(R^2-r^2)/(2d)$。有 $-\Delta u_\epsilon=1$，外壁导数为 $-R/d$，故 $c=R/(d\epsilon b_0)$。这是 (30.2) 的常数部分，因为球的体积与表面积之比为 $R/d$。于是 $v_\epsilon(r)=(R^2-r^2)/(2d)$ 对所有 $\epsilon>0$ 都一样；它在边界上为零，但法向通量仍为 $-R/d$，不是零。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 总源为零，故 $u_\epsilon=v_\epsilon$。权重对称，由奇对称及唯一性，$v_\epsilon=-x^3/6+A_\epsilon x$。在右端代入 Robin 条件，
$$
 A_\epsilon=\frac{R^2(1/2+\epsilon b_0R/6)}{1+\epsilon b_0 R},\qquad
 v_\epsilon-v_0=-\frac{\epsilon b_0R^3}{3(1+\epsilon b_0R)}x .
$$
左端由奇对称也满足条件。Neumann 极限为 $v_0=-x^3/6+R^2x/2$，因此差的首项为 $-\epsilon b_0 R^3x/3$（例如在 $H^1$ 中余项为 $O(\epsilon^2)$）。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 此时 $F=1$、$B=b_0+b_1$。在左端 $n=-1$、右端 $n=1$；(30.3) 要求 $-v_0'(0)=-b_0/B$ 和 $v_0'(1)=-b_1/B$。满足源方程和这两个通量的多项式是
$$
 v_0(x)=-\frac{x^2}{2}+\frac{b_0x}{B}+C,\qquad
 C=\frac{b_1}{B}\left(\frac12-\frac{b_0}{B}\right).
$$
$C$ 由 $b_0v_0(0)+b_1v_0(1)=0$ 解得。总通量为 $-1$，与 $-\Delta v_0=1$ 的积分一致；比较边界值可以看出体积零均值不是这里强加的规范。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 最小根从 $k=0$ 出发。对 $0<kR<\pi/2$，两端 Robin 条件等价于 $k\tan(kR)=\epsilon b_0$。令 $s=k^2$，Taylor 展开给
$$
 Rs+\frac{R^3}{3}s^2+O(s^3)=\epsilon b_0.
$$
左端作为 $s$ 的函数导数在零点是 $R>0$，由局部反函数展开，$s=(b_0/R)\epsilon-(b_0^2/3)\epsilon^2+O(\epsilon^3)$。它与 (30.7) 的 $d=1$ 完全相符。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 对任何边界谱值 $s\ge0$，有 $0\le(s+\alpha_2)^{-1}\le(s+\alpha_1)^{-1}$。谱定理给边界预解的算子序，左右乘 $P,P^*$ 保持半正定，便得内部预解差的序。由 (31.3)，$\|\alpha(R_\alpha-R_D)-PP^*\|\le C/\alpha$，所以 $\alpha\|R_\alpha-R_D\|\to\|PP^*\|=\|P\|^2>0$。例如一个非零光滑边界值的齐次延拓不能恒零，足以说明 $P\ne0$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 两端的正交单位向量为 $g_e=(1,1)/\sqrt2$ 与 $g_o=(-1,1)/\sqrt2$，延拓分别是
$$
 p_e(x)=\frac{\cosh x}{\sqrt2\cosh R},\qquad
 p_o(x)=\frac{\sinh x}{\sqrt2\sinh R}.
$$
用外法向取两端导数，得到 $\Lambda g_e=(\tanh R)g_e$、$\Lambda g_o=(\coth R)g_o$。两个内部延拓奇偶不同而正交，故预解差的非零特征值恰为 $\|p_e\|_2^2/(\alpha+\tanh R)$ 与 $\|p_o\|_2^2/(\alpha+\coth R)$。在 $|x|<R$ 有 $\tanh|x|<\tanh R$，故 $|p_o(x)|<p_e(x)$；同时 $\tanh R<\coth R$，第一个值较大。算 $\cosh^2$ 的积分得
$$
 \|R_\alpha-R_D\|=\frac{R+\sinh(2R)/2}{2\cosh^2R\,(\alpha+\tanh R)} .
$$

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 直接解得 $R_D1=1-\cosh x/\cosh R$。两端外法导数均为 $-\tanh R$，所以边界右侧 $P^*1$ 是同号向量 $(\tanh R,\tanh R)$。在偶边界方向解 $(\Lambda+\alpha I)g=P^*1$ 再延拓：
$$
 w(x)=\frac{\tanh R}{\alpha+\tanh R}\frac{\cosh x}{\cosh R}.
$$
因而 $\alpha w(x)\to (\tanh R)\cosh x/\cosh R$，这正是 $P$ 作用在 $P^*1$ 上的结果。两端都进入分子，而不能将出流符号抵消掉。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 写 $kR=\pi/2-\eta$，则 $\alpha\eta=k[\,1+O(\eta^2)\,]$；由于 $k\to k_D>0$，这首先给 $\eta=O(\alpha^{-1})$，进而 $\eta=k_D/\alpha+O(\alpha^{-2})$。故 $k=k_D-k_D/(R\alpha)+O(\alpha^{-2})$，平方得所求。归一 Dirichlet 基态是 $u=\cos(k_Dx)/\sqrt R$，两端法向导数的平方均为 $k_D^2/R$，总和 $2k_D^2/R$，代入 (31.4) 方向和系数均相同。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 令 $M_b$ 表示边界乘法，$T=M_b^{-1/2}\Lambda M_b^{-1/2}$ 按正闭型实现，则
$$
 (\Lambda+\alpha M_b)^{-1}
 =M_b^{-1/2}(T+\alpha I)^{-1}M_b^{-1/2}.
$$
与正文同样估计谱函数，且光滑正权重的逆在 $H^{1/2}(\Gamma)$ 上有界，给强 Robin 预解差
$$
 R_{\alpha b}-R_D=\alpha^{-1}P M_b^{-1}P^*+O(\alpha^{-2})
$$
（内部算子范数）。这里使用的型估计可写成 $\|T^{1/2}M_b^{-1/2}P^*f\|_2=\|\Lambda^{1/2}M_b^{-1}P^*f\|_2\le C\|f\|_2$。对简单归一模态用正文的倒数换算，得
$$
 \lambda_{\alpha b}=\lambda_D-\alpha^{-1}
            \int_\Gamma b^{-1}|\partial_nu|^2\,\mathrm dS+O(\alpha^{-2}).
$$
约束较弱、$b$ 较小的段，对首项偏差贡献较大。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 球平均的径向密度为 $d s^{d-1}/r^d$，故
$$
 (|x|^\beta)_{B_r}=\frac{d}{d+\beta}\,r^\beta.
$$
用 $x=ry$ 得
$$
 \left(\operatorname{avg}_{B_r}\bigl||x|^\beta-f_{B_r}\bigr|^p\right)^{1/p}
 =r^\beta\left(\operatorname{avg}_{B_1}
   \left||y|^\beta-\frac d{d+\beta}\right|^p\right)^{1/p}.
$$
括号内严格正，因为单位球上的径向幂不是几乎处处常数。若要求右侧不超过固定 $M r^\alpha$ 而 $\alpha>\beta$，除以 $r^\alpha$ 就随 $r$ 趋零而发散。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 对每个 $i=1,2$，
$$
 |f_{B_i}-f_B|\le
 \left(\frac1{|B_i|}\int_{B_i}|f-f_B|^p\right)^{1/p}
 \le\theta^{-1/p}\left(\operatorname{avg}_B|f-f_B|^p\right)^{1/p}.
$$
两式相加得所求。若 $|x-y|=\rho$，可取 $B=B_{2\rho}(x)$、$B_i=B_\rho(x),B_\rho(y)$，这时 $\theta=2^{-d}$。此步控制的是两个小球的平均差；还需分别把两个平均换成各自中心的点值代表。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 径向积分或缩放给
$$
 (\log|x|)_{B_r}=\log r+d\int_0^1 \log s\,s^{d-1}\,\mathrm ds
              =\log r-\frac1d.
$$
所以归一振荡的 $p$ 次方是 $d\int_0^1|\log s+1/d|^p s^{d-1}\,\mathrm ds$，与 $r$ 无关且有限。折半后平均值减少 $\log2$，重复 $m$ 次减少 $m\log2$。每一步都被统一常数控制，仍不足以使这些平均值成为 Cauchy 列，因为没有任何递减的尺度因子。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 球中心记为 $x_0$，则 $f_B=f(x_0)$。以 $z=x-x_0$ 写误差；旋转对称使不同坐标的交叉平均为零，且每个坐标的平方平均一样。由于 $\operatorname{avg}_{B_r}|z|^2=dr^2/(d+2)$，
$$
 \left(\operatorname{avg}_{B_r}|f-f_B|^2\right)^{1/2}
 =\frac{|\xi|\,r}{\sqrt{d+2}} .
$$
它恰按 $r$ 缩放，故指数一可行；当 $\xi\ne0$，任何更大的指数都会在 $r\downarrow0$ 时要求无界的常数。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 记 $t=\log(e^2/r)$，则径向导数的绝对值为 $1/(rt)$。其 $d$ 次积分在零附近等于球面常数乘 $\int_0^1 \mathrm dr/[r(\log(e^2/r))^d]=\int_2^\infty t^{-d}\,\mathrm dt$，因 $d\ge2$ 而收敛。函数本身的 $d$ 次积分在换元后由 $\int_2^\infty (\log t)^d e^{-dt}\,\mathrm dt$ 控制，同样有限。用穿孔球积分分部时，内边界项由 $C r^{d-1}\log\log(e^2/r)$ 控制并趋零，故点外梯度确实是弱梯度。任一有限水平以上的值在零附近都有正测度，不可能靠修改零测集使它局部有界。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 在 $x=0$，$f(-z)-f(0)$ 和 $f(-z)$ 都是只依赖 $|z|$ 的函数。对其各环径向积分，内外两个核积分的角平均都为零，因此 (33.5) 给 $\partial_i\partial_j u(0)=-a\delta_{ij}/d$。即使不假设 $f$ 在远处有 Dini 模量，原点附近数据恒定时，这个点的公式也成立：分出一个径向光滑局部截断，远处体势在原点附近调和可微。Hessian 的迹为 $-a$，正符合 $-\Delta u(0)=a$；去掉原点项会误得迹为零。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 对积分作 $t=\log(e/r)$，有 $\mathrm dr/r=-\mathrm dt$：
$$
 \int_0^\epsilon\frac{[\log(e/r)]^{-\beta}}r\,\mathrm dr
 =\int_{\log(e/\epsilon)}^\infty t^{-\beta}\,\mathrm dt
 =\frac{[\log(e/\epsilon)]^{1-\beta}}{\beta-1}\qquad(\beta>1).
$$
$\beta=1$ 时上端为对数发散，$0<\beta<1$ 为幂次发散。右端随 $r$ 变小确实趋零，并不足以保证 Dini 可积；阈值在 $\beta>1$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 写 $p'=p/(p-1)$。近区的 $p'$ 次幂径向积分正比于
$$
 \int_0^{3\rho}r^{(1-d)p'+d-1}\,\mathrm dr
   =\frac{(3\rho)^{d-(d-1)p'}}{d-(d-1)p'}.
$$
它有限恰要求 $p>d$，取 $1/p'$ 次方之后的幂是 $1-d+d/p'=1-d/p$。远区的 $p'$ 次幂积分正比于 $\rho^{p'}\int_{2\rho}^\infty r^{-dp'+d-1}\,\mathrm dr$，因为 $p'>1$ 而收敛，取根所得幂为 $1-d+d/p'$，与前一项相同。端点 $p=\infty$ 令 $p'=1$，远区不再可在无穷半径照用，截到有界源后便出现对数。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 对径向源 $f(r)$，径向势 $u(r)$ 满足
$$
 -r^{d-1}u'(r)=\int_0^r f(s)s^{d-1}\,\mathrm ds .
$$
没有额外的点通量，因为 $-\Delta u=f$ 在分布意义下没有原点质量；也可由梯度连续且旋转对称排除额外常数通量。故 $|u'(r)/r|\le d^{-1}\sup_{s\le r}|f(s)|\to0$。方程给 $u''(r)=-(d-1)u'(r)/r-f(r)\to0$。径向 Hessian 的切向特征值是 $u'(r)/r$、径向特征值是 $u''(r)$，所以所有分量连续延拓为零矩阵；由梯度的径向公式也可直接看出在原点的二阶导数为零。该源仍不满足 Dini，因为 $|f(r)-f(0)|=1/\log(e/r)$ 于小半径成立，但没有上一节的角向乘积放大，故不构成反例。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 用均匀球面平均，令 $A=\operatorname{avg}_{S^{d-1}}\theta_1^4$、$B=\operatorname{avg}_{S^{d-1}}\theta_1^2\theta_2^2$。旋转后 $(\theta_1+\theta_2)/\sqrt2$ 与 $\theta_1$ 同分布，奇项平均为零，故 $A=(2A+6B)/4$ 即 $A=3B$。从 $(\sum\theta_i^2)^2=1$ 又得 $d A+d(d-1)B=1$，所以 $A=3/[d(d+2)]$。由于 $\operatorname{avg}_{S^{d-1}}\theta_1^2=1/d$，
$$
 c_d=d^2A-2d/d+1=\frac{2(d-1)}{d+2}.
$$
截断核积分在 $\epsilon<r<1/4$ 恰给 $c_d[\log\log(e/\epsilon)-\log\log(4e)]$。外侧截断平滑过渡区仅给有界常数，所以领先发散项为 $c_d\log\log(e/\epsilon)$。

</div>

## 第三十四章　临界气泡

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 梯度平方积分的缩放因子是 $\epsilon^{d-2\gamma-2}$，故恰在 $\gamma=(d-2)/2$ 时不变。函数 $L^s$ 的 $s$ 次积分因子是 $\epsilon^{d-\gamma s}$，所以在这个 $\gamma$ 下恰当的指数是 $s=2d/(d-2)=q$。在 $s<q$ 时指数正，随浓缩而消失；$s>q$ 时若轮廓非零则反而发散。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 对任意紧支连续 $\zeta$，梯度能量的测试积分换元后为
$$
 \int_{\mathbb R^d}\zeta(x_0+\epsilon y)|\nabla w(y)|^2\,\mathrm dy
   \longrightarrow\zeta(x_0)\|\nabla w\|_2^2 .
$$
支配来自 $\|\zeta\|_\infty|\nabla w|^2$ 可积。对 $|w_\epsilon|^q$ 完全一样，因为该指数的缩放幂为零。弱 $H_0^1$ 收敛测试的是线性配对 $\int\nabla w_\epsilon\cdot\nabla v$，而这里测试的是梯度的平方密度，不是同一个极限命题。测试函数固定时，两结论可以同时成立。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 令 $a=(d-2)/2$、$V=(1+r^2)^{-a}$，则 $V'=-2ar(1+r^2)^{-a-1}$，且
$$
 V''+\frac{d-1}{r}V'
 =-2ad(1+r^2)^{-a-1}+4a(a+1)r^2(1+r^2)^{-a-2}
 =-d(d-2)(1+r^2)^{-(d+2)/2}.
$$
因为归一常数的 $(q-2)$ 次方是 $d(d-2)$，所以 $-\Delta U=U^{q-1}$。又 $U^q=[d(d-2)]^{d/2}(1+r^2)^{-d}$，径向换元 $s=r^2$ 后给
$$
 \int_{\mathbb R^d}U^q
 =[d(d-2)]^{d/2}\frac{|S^{d-1}|}{2}B(d/2,d/2)
 =[d(d-2)]^{d/2}\pi^{d/2}\frac{\Gamma(d/2)}{\Gamma(d)}.
$$

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 取固定内外半径包住截断的等一球及支撑球。用 $x-x_0=\epsilon y$，上下界化为常数乘
$$
 \epsilon^2\int_0^{R/\epsilon} r^{d-1}(1+r^2)^{-(d-2)}\,\mathrm dr ,
$$
其中上下界各用一个不同但固定的 $R>0$。在 $r\gg1$，被积式与 $r^{3-d}$ 同阶。因此 $d=3$ 时平方范数量级为 $\epsilon$，$d=4$ 时为 $\epsilon^2\log(1/\epsilon)$，$d\ge5$ 时为 $\epsilon^2$。未截断的 $U$ 在无穷远的同一个径向积分仅在 $d>4$ 时收敛，所以只在 $d\ge5$ 属于全空间 $L^2$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 设单个轮廓的梯度能量为 $A$、临界范数的 $q$ 次方为 $B$。支撑不相交使总梯度能量为 $2A$、总 $q$ 次量为 $2B$，因此
$$
 \frac{2A}{(2B)^{2/q}}=2^{\,1-2/q}\frac A{B^{2/q}}
                      =2^{2/d}\frac A{B^{2/q}} .
$$
因 $2^{2/d}>1$，两份等量浓缩不会改善单份的最优商。这里最好比较 $q$ 次量而非 $\|u\|_q^2$，后者不在不交支撑上线性相加。

</div>

## 第三十五章　临界水平的紧性

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 由均值估计，差的绝对值不超过 $p(|a|+|b|)^{p-1}|b|\le C_p(|a|^{p-1}|b|+|b|^p)$。以 $p/(p-1)$ 和 $p$ 为共轭指数，带小参数的 Young 不等式给 $C_p |a|^{p-1}|b|\le\delta |a|^p+C_{\delta,p}|b|^p$。用于 $a=w_j$ 时，$\delta|w_j|^p$ 有一致积分界却不一定被同一个可积函数逐点支配；对 $(g_j-\delta|w_j|^p)_+$ 取正部后，它才由单个 $(C_\delta+1)|u|^p$ 支配。极限后再令 $\delta$ 趋零而不是提前丢掉它。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 令 $X_j=\|\nabla u_j\|_2$，用 $\|u_j\|_2^2\le X_j^2/\lambda_1$，取 $c_0=(1-\lambda/\lambda_1)/d>0$。由正文恒等式，
$$
 c_0 X_j^2\le |J(u_j)|+\|J'(u_j)\|_{H^{-1}}X_j/q\le C+\eta_j X_j ,
 \qquad \eta_j\longrightarrow0 .
$$
Young 不等式给 $\eta_jX_j\le(c_0/2)X_j^2+\eta_j^2/(2c_0)$，故 $X_j$ 有一致上界。若 $\lambda=\lambda_1$，这个证明的 $c_0$ 正性就丢失，不能仍由同一不等式推出有界。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 记 $u_+=\max(u,0)$、$u_-=\max(-u,0)$。两者属于 $H_0^1$，梯度相互不重合。分别测试 $J'(u)[u_+]=0$ 与 $J'(u)[u_-]=0$，得到 $\|\nabla u_\pm\|_2^2=\|u_\pm\|_q^q$（负部等式的两项先反号）。设公共值为 $A_\pm>0$，Sobolev 界使 $A_\pm\ge S A_\pm^{2/q}$，故各自至少是 $S^{d/2}$。临界点满足 $J(u)=(A_++A_-)/d$，于是 $J(u)\ge2S^{d/2}/d$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 记两个截断气泡为 $v_\epsilon^{(1)},v_\epsilon^{(2)}$。支撑隔开使两个二次积分与 $q$ 次积分逐项相加，所以 $J(v_\epsilon^{(1)}+v_\epsilon^{(2)})\to2S^{d/2}/d$。同样由于在每个点最多一个非零，非线性项的差为零，$J'$ 对这个和的值等于两份单气泡的余项之和；两份各自趋零于 $H^{-1}$，故是所求序列。它弱收敛到零，但梯度能量趋于 $2S^{d/2}$，分布在两个浓缩点，仍不强收敛。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 令 $X=\|\nabla u\|_2$。由 Poincaré 和最优 Sobolev 不等式，
$$
 J(u)\ge \frac12(1-\lambda/\lambda_1)X^2
                -\frac1q S^{-q/2}X^q .
$$
因为 $q>2$，取正而充分小的固定 $X=\rho$ 时，右侧严格正并在球面上一致。对非零 $u$，$J(tu)=t^2(\|\nabla u\|_2^2-\lambda\|u\|_2^2)/2-t^q\|u\|_q^q/q$，故 $t\to\infty$ 时趋于负无穷。连接零与落在球外的负能点的每条路径必穿过小球面，给 $c>0$；但仍需独立证明 $c<S^{d/2}/d$。只有这样才由定理 35.2 得强极限，而 $J$ 的连续性和 $c>0$ 再排除零解。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 因 $\Delta |x|^2=2n$，故 $-\Delta u=1$，且 $u=0$ 在球面。径向积分得 $\int u=\omega_n R^{n+2}/(n(n+2))$，能量恒等式给 $\int|\nabla u|^2=\int u$。因此右边为 $(n+2)\int u/2=\omega_n R^{n+2}/(2n)$。球面有 $X\cdot\nu=R$（取 $c=0$），$\partial_\nu u=-R/n$，面积为 $n\omega_n R^{n-1}$，所算左边同为 $\omega_n R^{n+2}/(2n)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 此时 $u f(x,u)=|u|^q$，$F(x,u)=|u|^q/q$，两者无须正解即可成立。代入后左边非负，右边为 $(n/q-(n-2)/2)\int |u|^q$，对非零解严格为负。不存在需要取 $u$ 的符号、使用最小值原理或边界障碍的一步。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 取中心零，$X\cdot\nabla a=-2|x|^2$。因此若 $u$ 非零，连续性使 $|u|$ 在某个不只包含原点的开集非零，(36.3) 的右边严格为负。单位球边界上 $X\cdot\nu=1$，左边非负，直接矛盾。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 以 $c=0$ 的 (36.1) 减去以 $c=d$ 的同一等式；所有不含 $X$ 的项抵消，得 $d$ 与所求两侧的内积相等。因 $d$ 任意，向量相等。若 $F$ 不显含 $x$，右端为零，故所有边界上以 $(\partial_\nu u)^2$ 加权的单位外法向之和为零。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 用非负非零第一特征函数测试，$\int a(x)u^{q_*-1}\phi_1>0$。分部积分后它等于 $(\lambda_1-\lambda)\int u\phi_1$；后面积分也严格正，故 $\lambda<\lambda_1$。这只使用第一特征函数和正性，不要求区域星形。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** $\alpha=1$，$u(r)=(\log r)/r$，导数为 $(1-\log r)/r^2$，二阶导数为 $(2\log r-3)/r^3$。于是 $-u''-3u'/r=(\log r)/r^3$，与 $r^{-3}(-v''+v)=r^{-3}\log r$ 一致。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 正性及初值唯一性给 $u'(a)>0,u'(b)<0$。内球面的外法向朝内，故 $\partial_\nu u=-u'(a)<0$；外球面的 $\partial_\nu u=u'(b)<0$。由 $v=0$ 在各边界、式 (37.1) 和常能量，$r^nu'(r)^2=v'(\log r)^2=2E$ 在 $r=a,b$ 都成立。中心平移的改变量为各球面上 $-c\cdot\nu$ 的积分乘一个常数。以球心配对相反方向可见各球面的 $\int\nu\,dS=0$，故两块分别也不变。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** $u_{\kappa a,\kappa b}(r)=\kappa^{-\alpha}u_{a,b}(r/\kappa)$；拉普拉斯多一个 $\kappa^{-2}$，等于临界幂所多的因子，因为 $\alpha(q_*-1)=\alpha+2$。新变换得到 $v_{\rm new}(t)=v_{\rm old}(t-\log\kappa)$，而区间中点也增加 $\log\kappa$，所以中心化剖面相同。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** $L\downarrow0$ 等价于 $\beta\to\infty$。乘 $\sqrt\beta$ 后 (37.4) 的被积函数为 $\bigl[1-s^q-(\alpha^2/\beta)(1-s^2)\bigr]^{-1/2}$，点态趋于 $(1-s^q)^{-1/2}$；当 $\beta\ge2\alpha^2$，因 $1-s^2\le1-s^q$，它被 $\sqrt2(1-s^q)^{-1/2}$ 控制。由支配收敛，$L\sqrt\beta/2\to I_q$。将 $\beta=(2/q)A^{q-2}$ 代回即得所给渐近。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** $r\cosh(\log r)=(1+r^2)/2$，故 $u(r)=2^\alpha A_0(1+r^2)^{-\alpha}$。由于 $\alpha(\alpha+1)=n(n-2)/4$，$2^\alpha A_0=2^\alpha[n(n-2)/4]^{\alpha/2}=[n(n-2)]^{(n-2)/4}$。在剖面中心 $v=A_0,v'=0$，(37.3) 的极限能量即 $U(A_0)=0$；同样也可由两尾趋于零得到。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** $\nabla(\eta^2u)=\eta^2\nabla u+2\eta u\nabla\eta$。第一部分由椭圆性下界为 $\lambda\int\eta^2|\nabla u|^2$，而另一项的绝对值由系数上界控制为 $2\Lambda\int\eta |u|\,|\nabla u|\,|\nabla\eta|$。用 Young 将它界为 $\lambda\int\eta^2|\nabla u|^2/2+(2\Lambda^2/\lambda)\int u^2|\nabla\eta|^2$ 后吸收，即得结论。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 当 $s\to\infty$，$\vartheta_M(s)\to M$，所以 $\Phi_M(s)/s\to M^{m-2}$、$W_M(s)/s\to M^{(m-2)/2}$，都是线性增长，而未截断的两幂为超线性增长。由 $\Phi_M'(s)=\vartheta_M(s)^{m-2}(1+a)$，$0\le\Phi_M'\le(m-1)M^{m-2}$，故复合保持 $H^1$；再乘紧支撑的光滑截断便是合法的零边界检验。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 令 $b=\chi^{-1}=(n-2)/n$，则 $\sum 1/m_j=(2(1-b))^{-1}=n/4$，$\sum j/m_j=b/(2(1-b)^2)=n(n-2)/8$。把 $m$ 改为 $m^2$ 会多出一份 $\prod m_j^{1/m_j}$，其对数仍是有限的，因为 $\log m_j$ 只线性增长。半径的幂只来自 $(R-r)^{-2\sum 1/m_j}$，仍为 $-n/2$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 取 $u=C+x_1/a_\pm$ 于两半球，$C$ 足够大使它为正。两边在界面都等于 $C$，故是 Lipschitz 函数、梯度在各半球为 $e_1/a_\pm$。通量 $A\nabla u=e_1$ 几乎处处，所以其分布散度为零；若 $a_+\ne a_-$，梯度却在界面两侧不同。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 换元后系数为 $\widetilde A(z)=A(x_0+Rz)$，弱不等式整体仅多一个正的尺度因子，椭圆常数不变。并且 $\|v\|_{L^2(B_1)}=R^{-n/2}\|u\|_{L^2(B_R)}$。在单位球取内半径 $1/2$ 即得 $R^{-n/2}$。非零常数解的 $L^2$ 范数正比于 $R^{n/2}$，而内球上确界不变；若换成 $R^{-\gamma}$ 且常数须统一适用于所有尺度，$\gamma<n/2$ 在 $R\to0$ 失败，$\gamma>n/2$ 在 $R\to\infty$ 失败。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 比例为 $(v/s)(s+M)/(v+M)\ge v/s$。于是
$$
 v(v/s)^{m-2}\vartheta_M(s)^{m-2}
 \le \Phi_M(v)\le v\vartheta_M(s)^{m-2}.
$$
对 $v$ 从 $0$ 到 $s$ 积分，分别给 $s^2\vartheta_M(s)^{m-2}/m$ 和 $s^2\vartheta_M(s)^{m-2}/2$。$m=2$ 时 $\Phi_M(v)=v$，且 $W_M(s)=s$，两界都为 $s^2/2$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 三维时 $\kappa=5/3$。在固定时间，
$$
 \int |w|^{10/3}\le
   \left(\int |w|^2\right)^{2/3}
   \left(\int |w|^6\right)^{1/3}.
$$
用的是共轭指数 $3/2$ 与 $3$，后一个因子是空间 $L^6$ 范数平方，受梯度能量控制。因此从 $m=2$ 进入的第一个时空指数是 $m\kappa=10/3$，而不是每一帧的 Sobolev 指数 $6$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 两函数空间梯度都为零；$u_1$ 的时间导数为 $1$，不能是次解；$u_2$ 的为 $-1$，满足不等式。对 $u_2$，内时间段是 $(-1/4,0)$，故本质上确界为 $1/4$。外柱平方积分为 $|B_1|\int_{-1}^0t^2\,dt=|B_1|/3$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 新系数是 $A_R(s,y)=A(t_0+R^2s,x_0+Ry)$；时间导数和空间扩散项在缩放时同乘 $R^2$，弱次解不等式保持。$dt\,dx=R^{n+2}\,ds\,dy$，故 $\|v\|_{L^2(Q_1)}=R^{-(n+2)/2}\|u\|_{L^2(Q_R)}$。非零常数函数的平方范数正比于 $R^{n+2}$，而内柱本质上确界保持不变。故统一的任意半径估计若写为 $R^{-\gamma}$ 乘 $L^2$ 范数，就只能有 $\gamma=(n+2)/2$，否则在半径趋零或无穷处一边会失败。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** $z_{h_0}=t+h_0/2$，而
$$
 (Az)_{h_0}=t+t^2+(1+2t)h_0/2+h_0^2/3.
$$
因此差为 $t h_0/2+h_0^2/3$，一般不等于零，但当 $h_0\downarrow0$ 消失。对可测矩阵和弱梯度不能使用这一显式算式；证明中把平均通量整体保留，直到借 $L^2$ 平均收敛传递到原不等式。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** $\nabla v=c$、$\Delta v=0$，所以 $v$ 是调和函数。二次链式法则给 $\Delta(v^{-1})=2v^{-3}|c|^2\ge0$，即 $-\Delta(v^{-1})\le0$，确为次解方向，而不是超解。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** $\int_0^1-\log x\,dx=1$，故积分为 $e^{-q}\int_0^1 x^{-q}\,dx$，当且仅当 $q<1$ 时有限，此时值为 $e^{-q}/(1-q)$。在 $(0,a)$ 上平均为 $1-\log a$，代 $x=ay$ 以后，中心化后的指数平均与单位区间完全一样。奇性再靠近端点也不会改善这个临界指数。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 在同一内球上，第二个上确界就是本质下界的倒数。两个估计相乘，得 $\operatorname*{ess\,sup}v/\operatorname*{ess\,inf}v\le C^2D_n^{2/q}$。用 $Q$ 上的归一化测度，对 $v^{q/2}$ 与 $v^{-q/2}$ 应用 Cauchy–Schwarz，因其乘积恒为一，两个平方积分的乘积至少为一。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 对任一相邻球，交集上的函数几乎处处既不小于前球的本质下界，也不超过后球的本质上界，因此 $\operatorname*{ess\,inf}_{B_j}u\le\operatorname*{ess\,sup}_{B_{j+1}}u$。从 $B_0$ 的上界起步，反复做一次球内比较和一次交集转接，在 $B_k$ 内再比较一次，到它的下界时共用了 $k+1$ 次 $H$。若只是单点交集，恰可能落在本质估计的零测例外中，不能用这个逻辑。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** $F(s)=s^{-q}$ 有 $F'(s)=-q s^{-q-1}$、$F''(s)=q(q+1)s^{-q-2}>0$。以 $F'(v)\varphi$ 检验齐次弱方程，在 $v$ 有正下界时复合因子和导数都受控，得到 $\int A\nabla F(v)\cdot\nabla\varphi=-\int \varphi F''(v)A\nabla v\cdot\nabla v\le0$。若只知道 $v$ 是次解，允许的检验函数必须非负；$F'(v)\varphi$ 却非正，因而不能沿用这条推导。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** $\theta=(7-1)/(7+1)=3/4$，$\alpha=\log(4/3)/\log2$。缩球三次给 $\omega(R/8)\le(3/4)^3=27/64$。只比较 $u-m_R$ 时，可得 $\omega(R/2)\le(H-1)(m_{R/2}-m_R)\le(H-1)(\omega(R)-\omega(R/2))$，所以至多得到比例 $(H-1)/H=6/7$，比 $3/4$ 弱。另一份比较才能利用上下两端的改善。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 两半空间的函数在界面都趋于零，且各自斜率有限；把跨界线段在界面处分段，便得全局 Lipschitz 界。其弱梯度在两侧分别是 $e_1/a_\pm$，通量几乎处处等于 $e_1$，故弱散度为零。两侧斜率不同，界面不可微，更不可能是 $C^1$；Lipschitz 已蕴涵局部任意 $0<\alpha\le1$ 的 Hölder 连续，不与 (41.3) 冲突。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 若某点有 $f(x)\ne g(x)$，连续性给以该点为中心的一小球，使差的绝对值在那里有严格正下界；此球为正测度，违背几乎处处相等。若非负代表在 $x$ 为零，它非负，所以本质下界至少零；每个包含 $x$ 的小球中，连续性都使某个正测度邻域的值任意接近零，因此本质下界恰为零。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 若 $\|u\|_\infty\le M$，固定任何 $B_r(0)$，用 (41.2) 在外球半径 $R\to\infty$ 时得到 $\omega_0(r)\le C(r/R)^\alpha 2M\to0$。任意固定球都只有一个值，连续代表恒常。若只知道 $u\ge0$，先取连续代表，使用外球 $B_{2R}(0)$ 的 Harnack：$B_R(0)$ 的上确界至多 $H\inf_{B_R(0)}u\le H u(0)$。因 $R$ 任意，便给全空间一致上界，再用前一结论。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 对 $u_+$、$u_-$ 分别由 (38.4) 得 $B_{2R}$ 的上界不超过 $C R^{-n/2}$ 各自在 $B_{4R}$ 的 $L^2$ 范数；相加并吸收固定常数，(41.3) 变为
$$
 |\widetilde u(x)-\widetilde u(y)|
 \le C (|x-y|/R)^\alpha R^{-n/2}\|u\|_{L^2(B_{4R})}.
$$
在单位尺度中两点距离换成 $|x-y|/R$，而以 $u(x_0+Rz)$ 为新函数的 $L^2$ 范数为 $R^{-n/2}$ 倍原范数，两个尺度因子分别对应这两件事。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 若 $\widetilde g(y)=c\,g(x_0+Ly)$，其中 $c,L>0$，那么对任一球 $B$ 和 $p>0$，
$$
 A_B \widetilde g^{\,p}=c^p A_{x_0+LB} g^p .
$$
这是变量代换的 Jacobian $L^n$ 与平均分母中的体积比对消所得。因为 $x_0+L(2B)=2(x_0+LB)$，这里右侧的 $2$ 仍表示同心双倍半径，(42.1) 的常数不变；在 (42.2) 的两边同样消去 $c$。把大球中心移到零点并令 $L=R$，便从半径 $R$ 的问题变成半径一；反向代换还原。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 将总积分 $\ell|B|$ 拆成 $g\le\eta\ell$ 与 $g>\eta\ell$ 两部分；第一部分至多 $\eta\ell|B|$，所求不等式即从移项得到。将它用于各停球 $B_i$，得 $\ell\sum_i|B_i|\le(1-\eta)^{-1}\int_{B_t\cap\{g>\eta\ell\}}g$。五倍覆盖的 $5^n$ 和反向 Hölder 的 $A^q$ 保持不变，故 (42.3) 中的常数改为 $5^n A^q/(1-\eta)$。减小 $\eta$ 会让单次估计的常数变小，却会增大所测量的高值区域，也增大后续层积分里的比例损失。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 设 $b=\min(M,g)$。由于 $0<\eta<1$，$\min(M,g/\eta)\le b/\eta$，而 $b\le g$，因此
$$
 g\min(M,g/\eta)^{q+\epsilon-1}
 \le \eta^{-(q+\epsilon-1)}g\, b^{q-1}b^\epsilon
 \le \eta^{-q}g^q b^\epsilon .
$$
最后一步使用 $q+\epsilon-1\le q$。当 $M=+\infty$ 且 $g>0$，相对于 $g^{q+\epsilon}$ 的精确比例为 $\eta^{-(q+\epsilon-1)}$。实际证明中若从一开始取 $M=+\infty$，大球上 $g^{q+\epsilon}$ 的积分可能无穷，带小系数的那一项仍可能无穷，不能用迭代把它吸收。有限 $M$ 则保证 $\Phi_M\le M^\epsilon\int g^q$，终项消失后才能取单调极限。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 若 $|x|\ge4r$，则 $B_r(x)$ 上 $g\le (3|x|/4)^{-\alpha}$，而 $B_{2r}(x)$ 上 $g\ge(3|x|/2)^{-\alpha}$，故两个平均的比值至多 $2^\alpha$。若 $|x|<4r$，则 $B_r(x)\subset B_{5r}(0)$，由 (42.5) 和体积比，
$$
 (A_{B_r(x)}g^q)^{1/q}
 \le\left(\frac{n5^{n-q\alpha}}{n-q\alpha}\right)^{1/q}r^{-\alpha}.
$$
而 $B_{2r}(x)\subset B_{6r}(0)$，所以 $A_{B_{2r}(x)}g\ge (6r)^{-\alpha}$。合并两种情形得到统一的反向常数。靠近原点的 $p$ 阶积分与 $\int_0^\rho t^{n-1-\alpha p}\,dt$ 有同样的收敛性，因此恰在 $p<n/\alpha$ 收敛，端点为对数发散。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 取 $s_k=2R-R\sigma^k$，则 $s_0=R$、$s_{k+1}-s_k=R(1-\sigma)\sigma^k$。重复原不等式 $N$ 次，
$$
 \Phi(R)\le K(1-\sigma)^{-\gamma}
       \sum_{k=0}^{N-1}(\vartheta\sigma^{-\gamma})^k
       +\vartheta^N\Phi(s_N).
$$
末项由有界性趋零，级数由 $\vartheta<\sigma^\gamma$ 收敛，故得到指定上界。用于 (42.4) 时，$\gamma=n\epsilon$，$K=20^{n\epsilon} A_0^\epsilon\int_{B_{2R}}g^q$；固定 $M$ 可用 $\Phi_M$ 的有界性。书中用了 $\sigma=1/2$，并选更强的 $\vartheta 2^{n\epsilon}\le1/2$，这样几何级数的和不超过 $2$。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 写 $E=\int\zeta^2|\nabla u|^2$、$G=\int|u-c|^2|\nabla\zeta|^2$、$H=\int\zeta^2|F|^2$。弱式以 $\zeta^2(u-c)$ 作测试，由椭圆性和 Cauchy–Schwarz 给
$$
 \lambda E\le2\Lambda\sqrt{EG}+\sqrt{EH}+2\sqrt{GH}.
$$
前两项用 Young 不等式分别消去 $\lambda E/4$，第三项不超过 $G+H$，得
$$
 (\lambda/2)E\le (4\Lambda^2/\lambda+1)G+(1/\lambda+1)H,
$$
所以设计的估计成立。但 $H$ 在控制能量的右边以同等平方指数出现，并不能被一个更低阶的 $\nabla u$ 平均替代。仅从该式无法得到 (42.1) 的齐次假设。一般情形甚至取 $A=I$、$F=\nabla u$，便可令任意 $W^{1,2}$ 函数成为这样的弱解，梯度未必提升。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 一维连通区间上，分布导数为零的局部可积函数几乎处处等于一个常数，故 $a u'=J$ 为常数。由 $a\ge\lambda$，$\|u'\|_{L^\infty(I)}\le |J|/\lambda$；由 $a\le\Lambda$，几乎处处 $|u'|\ge |J|/\Lambda$，所以 $(A_{2I}|u'|^2)^{1/2}\ge|J|/\Lambda$。合并即得所需界。这里方程直接固定了整个区间的通量而不是仅给一个局部积分比较，不需要先降阶再自提升。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 由 (43.5)，$|\nabla u|^2=r^{2\beta-2}(\beta^2\cos^2\theta+\sin^2\theta)$。先积角变量得 $\pi(\beta^2+1)$，再积 $r^{2\beta-1}$，故精确值是
$$
          \int_{B_\rho}|\nabla u|^2
               =\frac{\pi(\beta^2+1)}{2\beta}\,\rho^{2\beta}.
$$
法向通量本身为 $\beta\rho^\beta\int_0^{2\pi}\cos\theta\,d\theta=0$。分部积分遇到的则是多乘一项 $\varphi(\rho\cos\theta,\rho\sin\theta)$ 的通量；它并不逐半径恒为零，例如测试函数在小球中恰等于第一坐标时，该积分为 $\pi\beta\rho^{\beta+1}$。证明弱方程需要的是后者趋零。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 极坐标的径向、切向通量分别为 $\gamma r^{\gamma-1}\cos(m\theta)$、$-\beta^2m r^{\gamma-1}\sin(m\theta)$。散度为 $(\gamma^2-\beta^2m^2)r^{\gamma-2}\cos(m\theta)$，故只能取 $\gamma=\pm m\beta$。梯度范数与 $r^{\gamma-1}$ 相差一个介于 $\min(|\gamma|,m)$ 与 $\max(|\gamma|,m)$ 之间的因子，平方积分当且仅当 $\gamma>0$ 收敛。取 $\gamma=m\beta$ 时，小圆边界上的通量乘圆周长度为 $O(r^{m\beta})$，所以在原点不产生分布源；同理 $v$ 也可连续补零。该支梯度本质有界恰在 $m\beta\ge1$，等号时范数在角方向可能有变化，但不随半径发散。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 在内部乘积区域上，梯度是 $(\nabla_{x'}u_0,0)$，通量也只有 $x'$ 分量。对每个 $y$，固定该 $y$ 的测试函数切片，应用二维弱式后再积分 $y$，结果为零；Fubini 合法，因为局部平方能量有限而测试支撑紧。故在任意内点小球上也是弱解。若小球内部含有 $x'=0$ 的点，它包含一个横截面圆盘与一个 $y$ 小球的乘积，也包含在一个这种乘积的较大者里。$y$ 方向的体积因此只提供正的有限常数；横截面的径向积分仍是 $\int_0^\rho r^{1-p(1-\beta)}\,dr$。这给临界指数 $2/(1-\beta)$，并非用整个空间体积替换横截面体积所得的指数。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 反射为 $Eu(x',t)=e^{-|x'|^2-|t|}$。在 $t\ne0$ 有 $D_t Eu=-\operatorname{sgn}(t)e^{-|x'|^2-|t|}$。把两侧各自分部积分时，两项在 $t=0$ 的边界读数同为 $e^{-|x'|^2}$ 而符号相反，所以这个分段导数就是全空间的弱导数，无额外质量。对函数和梯度的欧氏范数，积分在两半各相等，故 $\|Eu\|_{W^{1,p}}^p=2\|u\|_{W^{1,p}(H)}^p$。这里 $u$ 非零，所以偶反射算子的常数不可能小于 $2^{1/p}$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 对光滑情形，$u(x',t+h)-u(x',t)=\int_0^h D_tu(x',t+s)\,ds$。Minkowski 把 $L^p(H)$ 范数移到积分里面，平移后的 $D_tu$ 只从一个更小的半空间取值，范数不超过原范数，遂得所求界。利用 44.1 中的 $W^{1,p}$ 逼近，平移差和法向导数均在范数下收敛，给出一般情形。

对梯度差若模仿同一步，需要先已知二阶弱导数。这个障碍确实存在：在竖线上取 $u(t)=t^{1-a}\chi(t)$，其中 $\chi$ 在零点附近为一、支撑有界，$0<a<1/p$。它属于 $W^{1,p}$。对 $0<t<h$ 且 $h$ 充分小，$u'(t)-u'(t+h)\ge(1-a)(1-2^{-a})t^{-a}$，故梯度差的 $L^p$ 范数至少为常量倍的 $h^{1/p-a}$。指数小于一，因此不可能有线性的 $h$ 界。乘一个非零光滑紧支的切向因子即可在高维保留这个反例。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 记 $t=s-b\cdot x'$。链式法则给 $D_su=(D_tv)(x',t)$、$D_j u=(D_jv)(x',t)-b_j(D_tv)(x',t)$ 对 $j<n$。矩阵为单位矩阵添上一行切变，行列式为一。也可不算 Jacobian：固定 $x'$，积分中用 $s=t+b\cdot x'$ 只是平移，$ds=dt$，再用 Fubini 即知全维积分保持。斜率只改变梯度分量，并不改变这次切变的体积。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 代入两次，$2\psi(x')-(2\psi(x')-s)=s$，所以 $R^2=I$。在差分上把 $R$ 看作平边反射 $(x',s)\mapsto(x',-s)$，再添加竖向项 $2\psi(x')$；后者的差至多 $2L|x'-y'|$，故 $\operatorname{Lip}(R)\le1+2L$。因 $R$ 是自逆，逆向也有相同的界。固定 $x'$ 后，纵坐标是关于 $\psi(x')$ 的反射，保持一维 Lebesgue 测度，由 Fubini，全维测度亦保持。图高 $s-\psi(x')$ 在变换后变成其相反数，所以交换两个开图域。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 设 $(u_k)$ 在域内 Sobolev 范数有界，取 $v_k=E_\Omega u_k$。它们在全空间中有统一的 $W^{1,p}$ 界且支撑在统一的有界集，所以全空间 $L^p$ 尾部统一为零。对光滑 $v$，沿综合方向 $h$ 用微积分基本定理和 Minkowski 得
$$
     \|v(\cdot+h)-v\|_p\le |h|\,\|\nabla v\|_p .
$$
全空间 Sobolev 的光滑稠密性把此式传到每个 $v_k$，故全空间的平移差一致趋零。由 Kolmogorov–Riesz 判据得到一个全空间 $L^p$ 收敛子列；限制到 $\Omega$ 即为原列所需的子列。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 切片在 $t\downarrow0$ 时在 $L^p$ 中趋于 $\eta$，所以 $\Gamma u=\eta$。直接积 $t$ 得
$$
  \|u\|_p^p=\frac{\|\eta\|_p^p}{ap},\qquad
  \|D_tu\|_p=a\|u\|_p.
$$
对 $p>1$，命题中的右边 $p a\|u\|_p^p$ 正好等于 $\|\eta\|_p^p$；对 $p=1$，也有 $\|D_tu\|_1=\|\eta\|_1$。证明只沿竖线积分，估计中没有切向导数；切向函数的大小在这个分离变量例子里是同一个公因子。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 当 $t>0$ 普通导数为 $D_tu(x',t)$；当 $t<0$，负号和反射导数的负号抵消，仍为 $D_tu(x',-t)$。两边的迹分别是 $\Gamma u$ 与 $-\Gamma u$，所以由各侧分部积分得到
$$
        D_t U=(D_tu)(x',|t|)+2(\Gamma u)\,\delta_{\{t=0\}} .
$$
零延拓只有正侧的体导数，跳跃为 $\Gamma u$；偶反射的体导数在负侧变号，而两侧的迹一样，没有超平面项。一般 $u$ 的公式由光滑逼近及迹连续性保留。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 平面方程是 $(-b,1)\cdot(x',s)=c$，所以其上侧的距离为 $\delta=(s-b\cdot x'-c)/\sqrt{1+|b|^2}$。取法向单位向量 $\nu=(-b,1)/\sqrt{1+|b|^2}$，并作保体积的正交变换，把它作为最后一个坐标方向。此时 $\delta$ 就是半空间高度，$D_tu$ 化为 $\nu\cdot\nabla u$。因此对该半域的零迹函数，
$$
            \|u/\delta\|_p\le \frac p{p-1}\|\nu\cdot\nabla u\|_p
                       \le\frac p{p-1}\|\nabla u\|_p .
$$
正交变换保持欧氏梯度范数，因而不必像一般曲图那样用切变再比较两个距离。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** 写 $\beta_\epsilon=1-1/p+\epsilon$。函数在零点为零，它的导数在 $(0,1)$ 上为 $\beta_\epsilon t^{-1/p+\epsilon}$，其 $p$ 次积分仍收敛，因为 $-1+p\epsilon>-1$，所以 $v_\epsilon$ 属于 $W^{1,p}_0(0,\infty)$。在 $(0,1)$ 上两种积分分别是
$$
       \int_0^1 |v_\epsilon/t|^p=\frac1{p\epsilon},
 \qquad
       \int_0^1 |v_\epsilon'|^p=\frac{\beta_\epsilon^p}{p\epsilon}.
$$
固定的截断区 $[1,2]$ 只各加上一个随 $\epsilon\downarrow0$ 有界的数。因此 $\|v_\epsilon/t\|_p/\|v_\epsilon'\|_p\to(1-1/p)^{-1}$。高维时乘任意非零 $\eta(x')\in C_c^\infty(\mathbb R^{n-1})$，分子和法向导数的分母各乘 $\|\eta\|_p$，比值不变。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 对 $0<\epsilon<1/4$，让 $u_\epsilon$ 在 $[0,\epsilon]$ 为零，在 $[\epsilon,2\epsilon]$ 线性升到一，在 $[2\epsilon,1]$ 为一，在 $[1,2]$ 线性降到零，之后保持为零。它为 Lipschitz 且支撑远离零点，因此属于 $W_0^{1,1}$；总变差 $\|u_\epsilon'\|_1=2$。然而 $\int_0^\infty |u_\epsilon|/t\,dt\ge\int_{2\epsilon}^1 dt/t=\log(1/(2\epsilon))$，可任意大。这说明 $p>1$ 的限制与分部积分产生的 $p-1$ 因子一致，不能靠改变常数补救。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 重排为 $f^*(s)=A$ 当 $0<s<|E|$，随后为零。有限 $q$ 时
$$
 \|f\|_{L^{p,q}}^q=A^q\int_0^{|E|}s^{q/p-1}\,ds
   = A^q(p/q)|E|^{q/p},
$$
因而范数或拟范数是 $A(p/q)^{1/q}|E|^{1/p}$。$q=\infty$ 的值为 $A|E|^{1/p}$。取 $q=p$，因 $(p/q)^{1/q}=1$，与普通 $L^p$ 完全一致。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 写 $f=|\nabla u|$，则 $|\nabla u_\lambda|(x)=\lambda^{-1}f(x/\lambda)$，相应超水平集体积为 $\lambda^n m_f(\lambda a)$（阈值记为 $a$）。于是重排是 $\lambda^{-1}f^*(s/\lambda^n)$。代入 (46.1)，变量替换 $s=\lambda^n t$ 抵消 $\lambda^{-1}$，故梯度的 $L^{n,1}$ 范数不变；左侧最大值也不变。若 $u=(1-|x|)_+$，则 $u_\lambda(0)=1,u_\lambda(\lambda e_1)=0$，两点距离趋零而值总差一，所以不等度连续。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** 在 $0<|y|<R$ 时，$\nabla u(y)=-y/|y|$，而 $K(-y)=-y/|y|^n$；两个负号抵消，点积为 $|y|^{1-n}$。因此
$$
 \sigma_{n-1}^{-1}\int_{B_R}|y|^{1-n}\,dy
                      =\int_0^R dr=R=u(0).
$$
梯度模重排为体积 $\omega_n R^n$ 上的常数一，故范数 $n\omega_n^{1/n}R$。乘 (46.4) 的常数正得 $R$，式子精确取等。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 重排在前 $V$ 体积处至多为 $M$，之后为零，故 $\||\nabla u|\|_{L^{n,1}}\le nM V^{1/n}$。由尖锐上界，
$$
                          \|u\|_\infty\le M(V/\omega_n)^{1/n}.
$$
令 $R=(V/\omega_n)^{1/n}$，取 $u=M(R-|x|)_+$，其非零梯度集为球，梯度模达 $M$，而原点函数值为 $MR$，取等。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 先取 $r>0$ 使 $2C_*\eta(r)\le\varepsilon/2$，随后让 $C_n r^{-n}B|x-x'|\le\varepsilon/2$。这两个选量对整族函数一致；若 $B=0$，后一项本就为零。若已知 $\eta(r)\le C r^\beta$，对小距离 $d=|x-x'|>0$ 取 $r=d^{1/(n+\beta)}$；两项都为常数乘 $d^{\beta/(n+\beta)}$。由此至少得到这个指数的统一局部 Hölder 界，不需要宣称它是给定假设下的最优指数。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** $1-\beta=3/5$，有限 $q$ 要且只要 $3q/5>1$，即 $q>5/3$；$q=\infty$ 也成立。代入 (47.3)，$q=2$ 时有
$$
 \||\nabla u_\beta|\|_{L^{3,2}}^2
      =(2\omega_3^{1/3}/5)^2\cdot3\int_1^\infty t^{-6/5}\,dt
      =15(2\omega_3^{1/3}/5)^2.
$$
取平方根是 $(2/5)\sqrt{15}\,\omega_3^{1/3}$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 写 $s=\log(1/|x|)$，由 $(\sqrt{1+s}-1)^2=s+2-2\sqrt{1+s}$，指数积分正比于
$$
          \int_0^\infty
               e^{(\lambda-3)s+2\lambda-2\lambda\sqrt{1+s}}\,ds.
$$
当 $\lambda<3$，线性负项给收敛；当 $\lambda=3$，只剩常数及负的平方根项，令 $v=\sqrt{1+s}$ 后得到一个多项式乘 $e^{-6v}$，仍收敛。若 $\lambda>3$，正的线性项主导，积分发散。这里 $2$ 是特定函数平方的增长匹配，而全体归一化函数的幂在三维是 $p'=3/2$；两个结论的范围不同。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 梯度在 $e^{-T}<r<1$ 上为 $A_T/r$，其中 $A_T=\sigma_{n-1}^{-1/n}T^{-1/n}$，在内球和外部为零。按梯度从大到小，体积 $s$ 对应环带 $e^{-T}<r<(e^{-nT}+s/\omega_n)^{1/n}$，所以
$$
            (|\nabla U_T|)^*(s)=A_T(e^{-nT}+s/\omega_n)^{-1/n}
$$
当 $0<s<\omega_n(1-e^{-nT})$，再往后为零。令 $v=s/\omega_n$、$d=e^{-nT}$ 后，$L^{n,1}$ 范数为 $A_T\omega_n^{1/n}\int_0^{1-d}(v/(v+d))^{1/n}\,dv/v$。在 $v<d$，拿 $(v/d)^{1/n}$ 作上界，积分至多 $n$；在 $v\ge d$，用一作上界，积分至多 $nT$。于是总体不超过 $C_n T^{(n-1)/n}$ 对 $T\ge1$ 成立。反向用 (46.4) 和 $\|U_T\|_\infty=\sigma_{n-1}^{-1/n}T^{(n-1)/n}$，正给相反不等式。两边同阶。临界 Moser 界只要求普通 $L^n$ 梯度能量为一，并没有控制这个更强的梯度范数。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 设 $s=\log(1/r)$，则 $|U_T|^q\le \sigma_{n-1}^{-q/n}T^{-q/n}s^q$，而径向体积为 $\sigma_{n-1}e^{-ns}\,ds$。因 $\int_0^\infty s^q e^{-ns}\,ds<\infty$，有 $\|U_T\|_q\le C_{n,q}T^{-1/n}\to0$。另一方面，整个 $r\le e^{-T}$ 的球上都取平台值 $\sigma_{n-1}^{-1/n}T^{(n-1)/n}\to\infty$。梯度的 $n$ 次能量为 $\int_0^T (1/T)\,ds=1$。最大值集中在指数小的半径上，这才允许有限幂范数同时趋零。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 对整数 $k\ge1$，用 $x^k\le k!e^x$，取 $x=\alpha_n|u|^{p'}$，得到
$$
 \|u\|_{L^{kp'}(\Omega)}
      \le \alpha_n^{-1/p'}(C_n k!)^{1/(kp')}|\Omega|^{1/(kp')}
      \le C_n'k^{1/p'}|\Omega|^{1/(kp')}.
$$
将域测度归一成概率测度，$\|u\|_p/|\Omega|^{1/p}$ 随 $p$ 不减；选不小于 $p/p'$ 的最近整数即可传给中间指数。在球中取 (47.6) 的 $T=p/n$，只积分内球便得
$$
 \|U_T\|_p\ge
    \sigma_{n-1}^{-1/n}T^{1/p'}(\omega_n e^{-nT})^{1/p}
     =c_n p^{1/p'}\omega_n^{1/p}.
$$
所以任意小于 $1/p'$ 的幂不能提供维数固定的统一高次范数界。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 配方后目标等于 $a\cdot x+b-t|a|^2/2+|y-(x-ta)|^2/(2t)$。所以唯一出发点是 $x-ta$，输出 $Q_tf=a\cdot x+b-t|a|^2/2$。空间梯度 $a$、时间导数 $-|a|^2/2$ 正好满足方程。若取精确 Lipschitz 常数 $L=|a|$，则 $|x-y|=Lt$ 且初值落差为 $tL^2/2$；两个界都取等。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** 极小化 $|y|^2/(2s)+|x-y|^2/(2t)$，一阶条件给 $y=sx/(s+t)$。代回得 $Q_tf(x)=|x|^2/[2(s+t)]$，和 $f$ 属于同一族，参数由 $s$ 变成 $s+t$。再经过另一段路费时继续相加，且二次目标本身强制，因而这个直接例子无须借用全局 Lipschitz 估计。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 将 $-|y|$ 写成 $\min(-y,y)$ 后，对两个仿射分支分别用配方。最小值分别为 $-x-t/2$ 与 $x-t/2$，各自的出发点为 $x+t$ 与 $x-t$；最终取较小者。于是 $x>0$ 时唯一出发点为 $x+t$，$x<0$ 时为 $x-t$，$x=0$ 时 $\pm t$ 同为极小点。输出 $-\,|x|-t/2$ 在原点左右导数分别为 $1,-1$，但原点的二阶差是 $-2|h|$，小于 $|h|^2/t$。原点的向下折角没有违反半凹条件。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 对 $y>0$ 的目标，一阶方程给 $y=x-t$，要求 $x>t$；对 $y<0$ 得 $y=x+t$，要求 $x<-t$。在 $|x|\le t$ 时，零点处左右导数把零夹住，因目标严格凸，唯一最优点为零。故
$$
 Q_t|\cdot|(x)=
 \begin{cases}
      x^2/(2t), & |x|\le t,\\
      |x|-t/2, & |x|\ge t .
 \end{cases}
$$
在 $x=\pm t$ 两侧的空间导数都分别为 $\pm1$，所以即使两侧使用的最优起点公式不同，输出的一阶导数仍匹配。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** 命题 48.1 说明两份极小值都可以只在 $\overline B_{Lt}(x)$ 中取。若 $Lt\le R$，这个球内的两个目标对每个候选 $y$ 完全相同，极小值也相同。不用控制球外差的大小：每份初值各自的 Lipschitz 界 已经阻止其最优点跑出共同的搜索球。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 固定 $x=0$，两类测试若接触都必须有 $\phi_t=-1/2$，因为 $u(t,0)=-t/2$ 是普通可微函数。若从上方接触，对正、负方向分别比较 $-\,|h|\le\phi(t,h)-\phi(t,0)$，得 $-1\le\phi_x\le1$，故 $-1/2+\phi_x^2/2\le0$。若从下方接触，正方向要求 $\phi_x\le-1$，负方向却要求 $\phi_x\ge1$，不可能。其余点有经典导数，直接满足方程，所以这条折角轨道通过黏性检验。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 在 $|x|<t$，空间导数 $u_x=x/t$、时间导数 $u_t=-x^2/(2t^2)$；在 $|x|>t$，有 $u_x=\operatorname{sgn}(x)$、$u_t=-1/2$。代入 $x=\pm t$，两组分别匹配为 $(u_x,u_t)=(\pm1,-1/2)$。两区的分段公式在界面上的值也相等，故为 $C^1$；在两区以及界面上都有 $u_t+u_x^2/2=0$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 若初值为 $f,g$ 且 $f\le g+\varepsilon$，令 $v$ 为 $g$ 的解，$v+\varepsilon$ 仍是同一个方程的解。因此比较给 $u\le v+\varepsilon$。交换两份数据得到 $v\le u+\varepsilon$，即整个时空差的绝对值不超过 $\varepsilon$。常数平移不改变时间或空间导数；测试函数要相应平移同一个常数。正因方程没有 $u$ 自身的项，常数不会进入不等式。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 热核在 $x=0$ 对应 $y=\sqrt{2\nu t}\,Z$，其中 $Z$ 是标准正态随机变量。设 $b=\sqrt{t/(2\nu)}$，则完成平方得 $\mathbb E e^{b|Z|}=2e^{b^2/2}\Phi(b)$。所以
$$
 u^\nu(t,0)=-t/2-2\nu\log\!\left(2\Phi\!\left(\sqrt{t/(2\nu)}\right)\right).
$$
而第 48 章的值为 $-t/2$。两者差的绝对值在 $0$ 和 $2\nu\log2$ 之间，且 $u^\nu(t,0)$ 从不大于无黏性值。这里二次热核压住初值的线性增长，积分仍全都有限。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 把热核积分写成 $\mathbb E\exp[-f(x+\sqrt{2\nu t}Z)/(2\nu)]$。若 $f$ 为 $L$-Lipschitz，换 $x$ 为 $x+h$ 后，被积因子的相对比值落在 $[e^{-L|h|/(2\nu)},e^{L|h|/(2\nu)}]$，所以期望之比也落在同一区间。取 $-2\nu$ 倍对数，得到 $|u^\nu(t,x+h)-u^\nu(t,x)|\le L|h|$。若 $f\le g$，指数阶段顺序翻转为 $e^{-f/(2\nu)}\ge e^{-g/(2\nu)}$，取负对数时再翻转，故 $u^\nu_f\le u^\nu_g$。

</div>

## 第五十章

[返回本章](50_abp_gradient_image_and_critical_drift.md)

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1** 因 $u$ 是凹二次函数，每一点的切平面都在全图上方，故 $E=\Omega$。$\nabla u(x)=-2x/R^2$ 把 $E$ 映到 $B_{2/R}(0)$，最高点为原点，边界值为零，所以 $m=1$。因 $Lu=-2n/R^2$，(50.3) 的右边为
$$
            \frac{2R}{n\omega_n^{1/n}}\frac{2n}{R^2}
                    (\omega_n R^n)^{1/n}=4 .
$$
在本例梯度是单射，矩阵的算术—几何平均也正好取等；损失来自仅用全域直径确定保证覆盖的 $B_{m/D}=B_{1/(2R)}$，其半径是真实梯度像半径的四分之一。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2** 令 $w=u-v$，则 $Lw=Lu-Lv$，而 $w$ 的边界最大值不正。若 $Lw\ge0$，右边积分为零，故内域也非正。对一般残差，接触集改为 $w$ 的上接触集 $E_w$，有
$$
 \sup_{\Omega}(u-v)\le
           \frac{D}{n\omega_n^{1/n}}
           \left(\int_{E_w}\frac{[(Lu-Lv)^-]^n}{\det A}\,dx\right)^{1/n}.
$$
在统一下界 $A\succeq\lambda I$ 下，这又不超过
$D\|(Lu-Lv)^-\|_{L^n(\Omega)}/(n\omega_n^{1/n}\lambda)$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 写 $x=A^{1/2}y$，$\widetilde\Omega=A^{-1/2}\Omega$，且 $\widetilde u(y)=u(A^{1/2}y)$，于是
$D_y^2\widetilde u=A^{1/2}(D_x^2u)A^{1/2}$，故 $\Delta_y\widetilde u=Lu$。支撑不等式在可逆线性变换下保持，所以 $\widetilde E=A^{-1/2}E$。体积元 $dy=(\det A)^{-1/2}dx$，若记 $D_A=\operatorname{diam}\widetilde\Omega$，则所得估计为
$$
        m\le\frac{D_A}{n\omega_n^{1/n}}
                 (\det A)^{-1/(2n)}\|(Lu)^-\|_{L^n(E)}.
$$
直径要对变形后的域测量；Jacobian 则先进入积分，再随外层 $1/n$ 次方取幂。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** 先解一阶方程得 $u'=C e^{-Mx}-1/M$，两端条件固定常数，给出
$$
              u(x)=\frac1M\left(\frac{1-e^{-Mx}}{1-e^{-M}}-x\right).
$$
函数 $x\mapsto1-e^{-Mx}$ 严格凹，其图形在连结两端的弦上方，因此 $u(x)>0$ 在 $(0,1)$ 成立。对任何有限 $M$，漂移的 $L^1$ 范数都是有限的；(50.4) 给出的常数可以随着 $M$ 变大，却没有把 $M$ 放到一个必须吸收至左端的项里，故不需小性。这个具体解实际上还有 $u(x)\le1/M$，一般上界不必尖锐。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 有 $D_y\widetilde u=rD_xu$、$D_y^2\widetilde u=r^2D_x^2u$。等式或不等式原样乘 $r^2$，对应
$$
 \widetilde A(y)=A(x_0+ry),\qquad
 \widetilde b(y)=r b(x_0+ry),\qquad
 \widetilde f(y)=r^2 f(x_0+ry).
$$
换体积元 $dy=r^{-n}dx$，所以 $\|\widetilde b\|_n=\|b\|_n$，$\|\widetilde f^-\|_n=r\|f^-\|_n$；同样也可在对应的接触集上算这两个等式。区域直径变为 $D/r$，二阶下界 $\lambda$ 不变，因而 (50.4) 右端整体不变。

</div>

## 第五十一章

[返回本章](51_aleksandrov_monge_ampere_measure_and_comparison.md)

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 把 $\ell$ 代入 (51.1)，有 $\partial(u+\ell)(x)=a+\partial u(x)$；常数 $b$ 在比较函数值时直接约掉。正数缩放可约掉 $t$ 得 $\partial(tu)(x)=t\partial u(x)$。对任意 Borel 集取并后，分别用斜率空间的平移不变性和体积的 $t^n$ 缩放，便得两个测度关系。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 令 $r=|x|$。径向一阶导数是 $r/\sqrt{r^2+\varepsilon^2}$，径向 Hessian 特征值为 $\varepsilon^2/(r^2+\varepsilon^2)^{3/2}$，切向特征值为 $(r^2+\varepsilon^2)^{-1/2}$，后者重复 $n-1$ 次。因此
$$
    \det D^2u_\varepsilon=\frac{\varepsilon^2}{(r^2+\varepsilon^2)^{(n+2)/2}} .
$$
对 $0<s<R$，梯度像是半径 $s/\sqrt{s^2+\varepsilon^2}$ 的球，所以 $\mu_{u_\varepsilon}(B_s)=\omega_n(s/\sqrt{s^2+\varepsilon^2})^n$。每个固定 $s$ 的内球都得到趋于 $\omega_n$ 的质量，而与原点保持正距离的紧集上密度一致趋零。也可由 $u_\varepsilon$ 一致趋于 $|x|-R$ 和定理 51.1 直接得到弱极限 $\omega_n\delta_0$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** 一维凸函数的左右导数单调，且 $\partial u(x)=[u'_-(x),u'_+(x)]$：左右割线斜率的极限恰是支撑斜率的两侧边界。对 $0<a<b<L$，$\partial u((a,b))$ 在区间 $[u'_+(a),u'_-(b)]$ 内，并包含其内部；对严格夹在两端的斜率 $p$，$u(x)-px$ 在 $[a,b]$ 最小点不可能取在端点。故 $\mu_u((a,b))=u'_-(b)-u'_+(a)$，这正是单调导函数的 Stieltjes 测度在该区间上的值，也就是分布 $u''$。一点的原子质量为 $u'_+(x)-u'_-(x)$。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 原点的支撑条件是 $p\cdot y\le\|y\|_\infty$，与 $\|p\|_1\le1$ 等价；可分别用 Hölder 不等式和取各坐标符号证明。若 $x\ne0$，沿射线同时测试 $(1+t)x$ 和 $(1-t)x$（$t$ 足够小），得到 $p\cdot x=\|x\|_\infty$。此时一般支撑不等式也化为 $p\cdot y\le\|y\|_\infty$，所以 $\|p\|_1\le1$，且由 $x$ 处等号必满足 $\|p\|_1=1$。该球面体积为零，故所有质量集中在原点。每个正交象限内的 $1$-范数单位球是一只体积 $1/n!$ 的标准单纯形，总体积 $2^n/n!$，即 $\mu_u=(2^n/n!)\delta_0$。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 取 $u(x)=\frac12c^{1/n}(|x|^2-R^2)$，边界为零，$D^2u=c^{1/n}I$，所以 $\mu_u=c\,dx$，包括 $c=0$ 的零函数。由定理 51.2 对两个同测度同边值的解双向比较，得到唯一性。(51.4) 左边是 $c(R^2-|x_0|^2)^n/2^n$，右边中的 $\mu_u(\Omega)=c\omega_nR^n$，故两边随 $c$ 同为线性缩放。

</div>

## 第五十二章

[返回本章](52_plaplacian_monotonicity_and_dirichlet_energy.md)

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** $A_2(\xi)=\xi$，所以通量差与梯度差的乘积恰为 $|\xi-\eta|^2$，而 $c_2=1$。对两个同边值解，测试差方程得到 $\|\nabla(u-v)\|_2^2\le Q\|\nabla(u-v)\|_2$，即 (52.3) 的 $D\le Q$。通量对梯度是线性的；只给一个梯度差便能算出通量差，参考梯度不再参与。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 定义 $\mu=\operatorname{sgn}(\lambda)|\lambda|^{1/(p-1)}$。由 $A_p(\mu\xi)=\operatorname{sgn}(\mu)|\mu|^{p-1}A_p(\xi)=\lambda A_p(\xi)$，函数 $\mu u$ 仍为零边值，弱式的右端恰为 $\lambda F$；唯一性保证就是所求解。固定非零 $F$，当 $\lambda\downarrow0$，梯度范数与右端范数的比正比于 $\lambda^{1/(p-1)-1}$，若 $p>2$ 则趋于无穷。因此零附近一般不能把 Hölder 依赖改成 Lipschitz。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** 取 $u_-=(-u)_+$，它非负且在 $W_0^{1,p}$。其梯度在 $\{u<0\}$ 上为 $-\nabla u$，其他地方为零。所以左边恰是 $-\int_{\{u<0\}}|\nabla u|^p$，右边为 $\langle F,u_-\rangle\ge0$，两边只可能都为零。由 Poincaré 得 $u_-=0$，即 $u\ge0$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 取 $q=p/(p-1)$。函数
$$
             u(x)=\frac{1-|x|^q}{q}
$$
在两端为零，且 $u'(x)=-\operatorname{sgn}(x)|x|^{1/(p-1)}$。故通量恰为 $-x$，其负导数为一；在原点通量连续，不附加点质量。积分分部可核对弱式，由定理 52.2 得唯一性。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** 取截断 $\eta$ 在 $B_r$ 等于一、支在 $B_R$，且 $|\nabla\eta|\le C/(R-r)$；可用径向截断并在环带内平滑。于是
$$
          \int_{B_r}|\nabla u|^p
                   \le \frac{p^p C^p}{(R-r)^p}\int_{B_R}|u-k|^p.
$$
这里的 $C$ 只依赖固定截断形状，不随 $r,R$ 变化。即使梯度方程不线性，也仍可用函数在大球上的振荡控制小球的能量。

</div>

## 第五十三章

[返回本章](53_plaplacian_radial_flux_and_point_capacity.md)

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** 此时 $I_n(r,R)=\log(R/r)=m$，所以 $\operatorname{cap}_n(B_r;B_R)=\sigma_{n-1}m^{1-n}$。若原变量用 $r$，就是 $\sigma_{n-1}[\log(R/r)]^{1-n}$。原因在于径向通量守恒给出的积分恰是 $\int_r^R ds/s$，不像 $p\ne n$ 那样由非零幂给出端点尺度。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** $n=3,p=2$ 时 $\alpha=-1$、$\sigma_2=4\pi$，故
$$
        \operatorname{cap}_2(B_r;B_R)
             =\frac{4\pi}{1/r-1/R}
             =4\pi r\left[1+\frac rR+O\!\left((r/R)^2\right)\right].
$$
固定 $R$ 后首项是 $4\pi r$；半径趋零时点的容量为零。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 对 $p<n$，$\alpha<0$，所以 $R^\alpha\to0$、$I_p(r,R)\to r^\alpha/|\alpha|$。容量极限为
$$
                     \sigma_{n-1}|\alpha|^{p-1}r^{n-p}.
$$
若 $p=n$，对数 $I_p$ 发散；若 $p>n$，$R^\alpha/\alpha$ 也发散，所以这两种都得到零极限。前者将维持内球电位差所需的过渡区向外无限拉长；后者所指的内球缩点是固定 $R$ 改变 $r$，在 $p>n$ 时留下正成本，两种极限不能互换理解。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** 记 $C_0=\sigma_{n-1}^{-1/(p-1)}I_p(0,R)=\Gamma_p(0)$。直接径向积分有 $\int_{B_R}|\nabla\Gamma_p|^p\,dx=C_0$。由 (53.6)，$|\varphi(0)|\le \|A_p(\nabla\Gamma_p)\|_{p/(p-1)}\|\nabla\varphi\|_p=C_0^{(p-1)/p}\|\nabla\varphi\|_p$；故点值可从光滑函数连续延拓。延拓的公式仍是通量与梯度的积分，用 $\varphi=\Gamma_p$ 测试，它的值为 $C_0$，而测试范数是 $C_0^{1/p}$。所以上界正好达到，精确对偶范数为 $C_0^{(p-1)/p}$；由 (53.4) 也可写作 $\operatorname{cap}_p(\{0\};B_R)^{-1/p}$。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 当 $p<n$，$\alpha<0$，近零有 $\Gamma_p(x)\asymp |x|^\alpha$。其局部绝对积分有限，当且仅当 $n+\alpha>0$，即
$$
                            p>\frac{2n}{n+1}.
$$
在等号处的径向积分为 $\int ds/s$ 型并发散。这个条件比有限能量弱：在所考察的 $p<n$ 范围中，任何 $\Gamma_p$ 都不具有有限 $p$-能量。通量则不论这个条件是否成立，一直是模为 $1/(\sigma_{n-1}|x|^{n-1})$ 的局部可积场。

</div>

## 第五十四章

[返回本章](54_wave_energy_cones_and_kirchhoff_spherical_means.md)

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 右行波满足 $u_t=-c F'(x-ct)$、$u_x=F'(x-ct)$。收缩区间的左端外法向为 $-1$，故 $\partial_\nu u=-F'(x-ct)$，从而 $u_t-c\partial_\nu u=0$。右端外法向为 $+1$，故 $u_t-c\partial_\nu u=-2cF'(x-ct)$。一维没有切向梯度，因此通量被积式在左端恒为零，在右端为 $-2c^3|F'(x-ct)|^2$。右行波与左端缩进的速度同向且相等，所以从这一侧不造成能量损失；另一侧可产生非零的损失。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 设 $r=ct>0$。以 $x$ 的方向为极轴，球面平均成为
$$
 M_r g(x)=\tfrac12\int_{-1}^1 G\bigl(\sqrt{d^2+r^2+2drs}\bigr)\,ds .
$$
以 $v=\sqrt{d^2+r^2+2drs}$ 换元得到 $ds=v\,dv/(dr)$，从而
$$
 u(t,x)=t M_{ct}g(x)
       =\frac1{2cd}\int_{|d-ct|}^{d+ct}vG(v)\,dv .
$$
在固定 $t>0$ 时，令 $d\to0$，积分区间最终为 $(ct-d,ct+d)$，由连续性，除以 $2d$ 后趋于 $ctG(ct)$。于是 $u(t,0)=tG(ct)$，与中心处球面各方向取值相同的公式一致。$t=0$ 时两式给初值零。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 展开 $|x+r\omega|^2=|x|^2+2r x\cdot\omega+r^2$。球面上 $\omega$ 的平均为零，故 $M_r f(x)=|x|^2+r^2$。代入公式，
$$
 u(t,x)=\partial_t[t(|x|^2+c^2t^2)]=|x|^2+3c^2t^2 .
$$
此时 $u_{tt}=6c^2$ 且三维空间的 $\Delta u=6$，所以波方程成立。$u(0,x)=|x|^2$ 且 $u_t(0,x)=0$，初值一致。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 当 $t$ 足够大，所有满足 $g(x+y)\ne0$ 的 $y$ 都在运动圆盘严格内部；这些 $y$ 组成一个固定有界集。二维公式给
$$
 t\,u(t,x)=\frac1{2\pi c^2}
       \int_{\mathbb R^2}\frac{g(x+y)}{\sqrt{1-|y|^2/(c^2t^2)}}\,dy ,
$$
积分只取在 $g(x+y)$ 的支集上。分母的倒数在那里一致趋一；对充分大的 $t$ 还一致有界，故
$$
 \lim_{t\to\infty}t\,u(t,x)=\frac1{2\pi c^2}\int_{\mathbb R^2}g(y)\,dy .
$$
若 $g\ge0$ 非零，极限严格为正，波解有 $1/t$ 量级的尾迹。若 $g$ 的积分恰为零，首项可能消失，本计算不声称所有初值都有同样不为零的尾迹。对应三维紧支初速度，固定点在球面离开支集后就严格为零。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 置
$$
 u(t,x)=\int_0^t A_{F(s,\cdot)}(t-s,x)\,ds
       =\int_0^t (t-s) M_{c(t-s)}\bigl(F(s,\cdot)\bigr)(x)\,ds .
$$
记 $A$ 中的第一个变量为 $\tau$。它满足 $A(0)=0$、$A_\tau(0)=F(s,\cdot)$。因此 $u(0)=0$，且对上式微分一次没有上限项，$u_t(0)=0$。再微分一次得到
$$
 u_{tt}=F(t,x)+\int_0^t
             \partial_\tau^2 A_{F(s,\cdot)}(t-s,x)\,ds
       =F(t,x)+c^2\Delta_x u .
$$
在给定有限时间区间内，光滑性及有界空间取样确保这些微分与积分可以交换。每个时刻 $s$ 的取样只用半径 $c(t-s)$ 的球面，因此来自后向锥以外的源值不参与结果；若两个源在锥内相同，所得当前点值也相同。

</div>

## 第五十五章

[返回本章](55_dirichlet_string_profiles_and_sharp_observation_time.md)

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 轮廓在正负半区间均为 $h(s)=(\pi/(2L))\cos(\pi s/L)$，取 $\phi(s)=\tfrac12\sin(\pi s/L)$ 则直接给
$$
 u(t,x)=\sin(\pi x/L)\cos(c\pi t/L).
$$
初始能量为
$$
 E(0)=\tfrac12 c^2\frac{\pi^2}{L^2}\int_0^L\cos^2(\pi x/L)\,dx
     =\frac{c^2\pi^2}{4L}.
$$
左端导数为 $(\pi/L)\cos(c\pi t/L)$。在完整往返时间 $2L/c$ 上，余弦平方的积分恰为 $L/c$，故 $I_0(2L/c)=\pi^2/(cL)=4E(0)/c^3$，与定理一致。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 正半区间上 $h(s)=\sin(k\pi s/L)/(2c)$，负半区间由初值公式作奇延拓，因此同一正弦公式在整个周期成立。取 $\phi(s)=-L\cos(k\pi s/L)/(2ck\pi)$，于是
$$
 u(t,x)=\frac{L}{ck\pi}\sin(ck\pi t/L)\sin(k\pi x/L) .
$$
初位移确为零，初速度正是题给 $g$；能量 $E(0)=\tfrac12\int_0^L\sin^2(k\pi x/L)dx=L/4$。左端斜率为 $c^{-1}\sin(ck\pi t/L)$，在 $[0,2L/c]$ 内经历整数个周期。平方时间积分为 $I_0(2L/c)=L/c^3=4E(0)/c^3$，与 $k$ 无关。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** 因 $\eta$ 紧支于周期内部，$h=\eta'$ 的周期延拓光滑、且一个周期上的积分为零。又因 $\eta$ 非零且紧支，$h$ 不恒为零。定义
$$
 f(x)=\int_0^x (h(s)+h(-s))\,ds,\qquad
 g(x)=c(h(x)-h(-x)),\qquad 0\le x\le L.
$$
于是 $f(0)=0$、$f(L)=\int_{-L}^Lh=0$，且 $g(0)=g(L)=0$，后一端利用周期性 $h(L)=h(-L)$。它们光滑并恰满足定理的轮廓恢复式。若两初值同时为零，则由公式 $h(x)$、$h(-x)$ 均零，矛盾；实际能量为 $c^2\int|h|^2>0$。观测窗口中的 $ct$ 全在 $(0,cT)$ 内，而 $h$ 的支集在 $(cT,2L)$，故 $u_x(t,0)=2h(ct)=0$ 贯穿整个观测窗。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 单端空间积分长度为 $cT=5L$，包含两个完整的 $2L$ 周期和一个剩余长度 $L$ 的部分。故单端最优常数 $C_0=c^3/(4\cdot2)=c^3/8$。其积分实际为
$$
 I_0(T)=\frac{8E(0)}{c^3}+\frac4c\int_0^L |h(s)|^2\,ds ,
$$
剩余项仍依赖轮廓在两半周期之间的分布。双端合并的能量密度函数是 $L$ 周期，此时恰覆盖五个周期，无剩余。故
$$
 I_{01}(T)=20E(0)/c^3,\qquad C_{01}=c^3/20 .
$$
双端积分完全由初始能量确定，不再读取轮廓在周期中的具体位置。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 第一段左端读数是 $2h(ct)$，覆盖 $(0,L/2)$。第二段右端是 $2h(ct+L)$，而 $ct\in(L/2,L)$，故覆盖 $(3L/2,2L)$。中间整段 $(L/2,3L/2)$ 未被读取。选非零 $\eta\in C_c^\infty((L/2,3L/2))$，周期延拓 $h=\eta'$，仍满足零平均且正能量；按习题 55.3 构造初值。由于两个读数分别来自不含其支集的弧，轮流测量的全部积分都为零。定理 55.3 中的双端结果要求同一时间窗同时获得两个端点的读数，不能仅把两侧各自不同的观测时刻合计起来。本例即使总时间覆盖 $L/c$，仍不满足真正的圆周覆盖条件。

</div>

## 第五十六章

[返回本章](56_heat_kernel_covariance_and_euclidean_li_yau.md)

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** $u=c(4\pi t)^{-d/2}\exp(-|x-a|^2/(4t))$，所以
$$
 \nabla\log u=-\frac{x-a}{2t},\quad D^2\log u=-\frac{I_d}{2t},
 \quad\partial_t\log u=-\frac d{2t}+\frac{|x-a|^2}{4t^2}.
$$
相减得到 $|\nabla\log u|^2-\partial_t\log u=d/(2t)$，正好使标量界达到等号。矩阵界的协方差项为零，也全方向达到等号。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 在 $x=0$ 处两个点离观察位置的距离相等，高斯权重相同，故归一测度仍对两个点分别给权重 $1/2$。其均值为零，方差为 $a^2$。公式 (56.1) 给
$$
 (\log u)_{xx}(t,0)=-\frac1{2t}+\frac{a^2}{4t^2}
 =\frac{a^2-2t}{4t^2}.
$$
所以当 $t<a^2/2$ 为正，当 $t=a^2/2$ 为零，当 $t>a^2/2$ 为负。单个高斯的对数总是严格凹，但高斯的正混合未必对数凹，这个例子通过协方差项精确刻画了差异。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** 初始质量支持于超平面意味着某个常数 $b$ 使 $v^\top y=b$ 对 $\mu$ 几乎处处成立。归一测度与原测度零测集相同，因此 $v^\top m=b$，且
$$
 v^\top\Sigma v=\int|v^\top(y-m)|^2\,d\nu_{t,x}=0.
$$
由 (56.1) 即得 $v^\top D^2\log u\,v=-1/(2t)$。但标量等号需要 $\operatorname{tr}\Sigma=0$，即所有方向的方差都消失。仅在一个法向方向没有变化并不足够；只有整个初始质量集中在一个点时，标量界才达到等号。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** 代入 $d=2$、$t/s=3$、$|x-y|^2=4$、$t-s=2$ 得
$$
 u(1,x)\le3e^{1/2}u(3,y).
$$
使两点比较达到等号的单点位置为
$$
 a=\frac{3x-y}{2}=(-1,0).
$$
直接计算对应热核也得 $u(1,x)/u(3,y)=3\exp(-1/4+9/12)=3e^{1/2}$，核对了锐常数。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** 对任意单位向量 $v$，
$$
 0\le v^\top\Sigma v=\int(v^\top y)^2\,d\nu-(v^\top m)^2
 \le\int|y|^2\,d\nu\le R^2.
$$
因 $\Sigma$ 为半正定实对称矩阵，其欧氏算子范数等于最大 Rayleigh 商，故 $\|\Sigma\|\le R^2$。再代入 (56.1) 得
$$
 \left\|D^2\log u+\frac{I_d}{2t}\right\|\le\frac{R^2}{4t^2}.
$$
不仅 Hessian 与高斯基准的差半正定，而且其全部方向的偏差都随时间以二次倒数受控。这对已知初始支撑半径的数据提供了更明确的近高斯度量。

</div>

## 第五十七章

[返回本章](57_heat_flow_fisher_dissipation_and_entropy_power.md)

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1** 单点质量热流为方差 $2tI_d$ 的高斯密度。用 $\int p|x-a|^2\,dx=2dt$，直接计算
$$
 H(t)=\frac d2\log(4\pi et),\qquad
 \mathcal I(t)=\frac d{2t},\qquad N(t)=2t.
$$
所以 $H'=\mathcal I$。又 $D^2\log p=-I_d/(2t)$，Frobenius 范数平方为 $d/(4t^2)$，由 (57.2) 右侧等于 $-d/(2t^2)$，恰为 $\mathcal I'$。最后 $\mathcal I'=-2\mathcal I^2/d$ 且 $N''=0$，两个凹性界都恰为等号。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**57.2** 代入 $t-s=1,d=3$，有
$$
 \frac1{\mathcal I(s+1)}\ge\frac1{6}+\frac23=\frac56.
$$
因 Fisher 信息严格正，取倒数使不等号反向，得 $\mathcal I(s+1)\le6/5$。这是由 $\mathcal I'\le-(2/d)\mathcal I^2$ 积分直接得到的上界，不能把时间段内信息下降描述为固定的线性减量。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3** 初始均值零、方差四，故推论 57.5 给
$$
 2t\le N(t)\le2t+4.
$$
它的初始质量并非单点，所以定理 57.4 的等号判据给 $N''(t)<0$ 对每个 $t>0$ 成立。若某时刻 $N'(s)=2$，严格负的二阶导数使任意稍后的导数小于二，这与推论中的 $N'\ge2$ 矛盾，故 $N'(t)>2$。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4** 给定的 Hessian 为常数矩阵，对应一个各向异性高斯密度。其迹为 $-\sum_i a_i$，因此由 $\int p\Delta\phi=-\mathcal I$ 得 $\mathcal I=\sum_i a_i$；其 Frobenius 范数平方为 $\sum_i a_i^2$。对这种高斯衰减，分部积分同样合法，(57.2) 给
$$
 \mathcal I'=-2\sum_{i=1}^d a_i^2
 \le-\frac2d\left(\sum_{i=1}^d a_i\right)^2.
$$
这里最后一步是有限维 Cauchy–Schwarz，不等式达到等号恰当所有 $a_i$ 相等，即各方向方差相同。作为核对，更一般的各向异性高斯初始密度未必紧支撑，但直接高斯估计足以证明这一计算；在本章紧支撑初始类中，定理已进一步约束了等号的初始质量。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**57.5** 推论给 $0\le N(t)-2t\le\tau^2$ 且 $N'(t)\ge2$，故 $N(t)-2t$ 非减且有上界。所以存在某个 $\ell\in[0,\tau^2]$ 使
$$
 \lim_{t\to\infty}(N(t)-2t)=\ell.
$$
仅凭这些界及凹性不能断言 $\ell=\tau^2$。例如当 $\tau^2>0$ 时，抽象标量函数 $M(t)=2t+\frac{\tau^2}{2}(1-e^{-t})$ 满足同样的上下界、斜率界与严格凹性，却有余量极限 $\tau^2/2$。这不是声称 $M$ 是热流的熵功率，而是说明若要确定实际热流的余量精确极限，必须另外利用热核混合的长期展开，不能仅依靠上述不等式。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1** 当 $c=0$ 时，测试 $\phi=(v-w)_+$ 仍给出
$$
 \int_\Omega|\nabla\phi|^2\le0.
$$
零边界迹和 Poincaré 不等式使 $\phi=0$，从而 $v\le w$。若去掉边界迹条件，取常数 $v=1,w=0$，则对每个测试函数梯度项均为零，所以满足 $c=0$ 的弱不等式，却有 $v>w$ 处处成立。边界条件正是排除这种整体常数差的关键。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2** 下解的二阶导为零，满足 $0\le2$；上解的负二阶导为四，满足 $4\ge2$，且两者边界为零。因 $F$ 不依赖于未知量，可取 $M=0$，此时 $S(v)$ 对任何输入都等于线性问题 $-u''=2,\ u(\pm1)=0$ 的唯一解，即 $u=1-x^2$。所以下解迭代及上解迭代第一步均取同一个函数，此后不再改变。极小和极大解相同，正是该线性解。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**58.3** 对 $A>0$，函数 $q(A)=2Ae^{-A}$ 的导数为 $2e^{-A}(1-A)$，所以在 $A<1$ 时增加、$A>1$ 时减少；其两端极限均为零。最大值在 $A=1$ 处取得，为 $2/e$。于是取上解 $1-x^2$，能保证每个 $0<\lambda\le2/e$ 有非负弱解。此论证只是在一种特殊形状的试探上解中找最佳参数；它并不排除超过 $2/e$ 时还有其他上解或真实解，故只是充分条件。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**58.4** 在 $(-1,1)$ 上第一 Dirichlet 特征值为 $\pi^2/4$，对应函数 $\cos(\pi x/2)$。线性右端有
$$
 (F(x,s)-F(x,t))(s-t)=a(s-t)^2.
$$
因此命题 58.4 允许取单侧斜率 $L=a$，充分条件为 $a<\pi^2/4$。即使 $a$ 是绝对值非常大的负数，条件仍然满足；所以不需要 $|a|<\pi^2/4$。这正是一侧斜率与双侧 Lipschitz 常数的差别。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**58.5** 在共同有界值域上选一个同时支配两份右端 Lipschitz 常数的 $M$，定义 $G_i(x,t)=\lambda_i e^t+Mt$。对每个固定 $t$ 有 $G_1(x,t)\le G_2(x,t)$，且二者关于 $t$ 都非减。若当前层 $u_{n,1}\le u_{n,2}$，则
$$
 G_1(x,u_{n,1})\le G_1(x,u_{n,2})
 \le G_2(x,u_{n,2}).
$$
两份线性迭代使用同一个 $-\Delta+M$ 算子和零 Dirichlet 边界值，由比较原理得到 $u_{n+1,1}\le u_{n+1,2}$。初始下解相同，故归纳成立。取两份单调极限即得到所求极小解的顺序。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**59.1** 直接求导，
$$
 u_\beta'(x)=-2\beta\tanh(\beta x),\qquad
 u_\beta''(x)=-2\beta^2\operatorname{sech}^2(\beta x).
$$
另一方面
$$
 e^{u_\beta(x)}
 =\frac{\cosh^2\beta}{\cosh^2(\beta x)},\qquad
 \Lambda(\beta)e^{u_\beta(x)}
 =\frac{2\beta^2}{\cosh^2(\beta x)}
 =-u_\beta''(x).
$$
因 $\cosh$ 为偶函数，在 $x=\pm1$ 时两个双曲余弦相同，故边界值为零。两项均得到核对。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**59.2** 微分 $\Lambda(\beta)=2\beta^2\operatorname{sech}^2\beta$ 得
$$
 \Lambda'(\beta)=4\beta\operatorname{sech}^2\beta
  (1-\beta\tanh\beta).
$$
对 $\beta>0$，前两个因子严格正。函数 $g(\beta)=\beta\tanh\beta$ 的导数为 $\tanh\beta+\beta\operatorname{sech}^2\beta>0$，且在零点的极限为零，在无穷远的极限为无穷。故恰有一处 $g(\beta)=1$，并且 $1-g$ 在此前为正、此后为负。于是 $\Lambda'$ 恰改变一次符号。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3** 记 $|\beta x|\le\beta$。在小参数时由 Taylor 公式，
$$
 \begin{aligned}
 u_\beta(x)&=2\log\cosh\beta-2\log\cosh(\beta x)\\
 &=\beta^2(1-x^2)+O(\beta^4),
 \qquad \Lambda(\beta)=2\beta^2(1+O(\beta^2)).
 \end{aligned}
$$
两个余项都可以取关于 $x\in[-1,1]$ 的统一常数，因为函数 $\log\cosh$ 在零附近光滑且 $|\beta x|\le\beta$。相除得到 $u_\beta(x)/\Lambda(\beta)=(1-x^2)/2+O(\beta^2)$ 一致成立，故所述极限为一致收敛。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**59.4** 求参数导数，
$$
 w_\beta(x)=2(\tanh\beta-x\tanh(\beta x)).
$$
当 $|x|<1$ 时，$x\tanh(\beta x)=|x|\tanh(\beta|x|)<\tanh\beta$，故 $w_\beta>0$。在两个端点该差等于零。对方程关于参数求导，得到
$$
 (-\partial_x^2-\Lambda(\beta)e^{u_\beta})w_\beta
 =\Lambda'(\beta)e^{u_\beta}.
$$
当 $\beta=\beta_*$，右侧因临界条件为零；$w_{\beta_*}$ 非零且具有零 Dirichlet 边界值，故是线性化算子的零特征函数。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**59.5** 因 $\tanh1<1$，所以 $1\cdot\tanh1<1$。另一方面 $e^3>5$，故 $\tanh(3/2)=(e^3-1)/(e^3+1)>2/3$，其与 $3/2$ 的乘积大于一。由严格单调性得 $1<\beta_*<3/2$，代入 $\lambda_*=2(\beta_*^2-1)$ 给出 $0<\lambda_*<5/2$。

可以得到更有用的严格下界。因为 $\tanh t<t$ 对 $t>0$ 成立，积分得 $\log\cosh1=\int_0^1\tanh t\,dt<1/2$，所以 $\cosh^2 1<e$。由于 $\beta_*>1$ 且 $\Lambda$ 在临界点前严格增加，
$$
 \lambda_*>\Lambda(1)=\frac2{\cosh^21}>\frac2e .
$$
因此用抛物线上解得到的存在阈值确实只是保守充分界，而非真正的折叠阈值。

</div>

## 第六十章

[回到本章习题](60_exponential_dirichlet_minimal_branch_and_stability.md#习题)

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1** $-\Delta w=1$，最大值为 $R^2/(2d)$。只要 $\lambda e^{cR^2/(2d)}\le c$，$c w$ 就是上解。函数 $c\mapsto c e^{-cR^2/(2d)}$ 在 $c=2d/R^2$ 达到最大，值为 $2d/(eR^2)$。因此凡 $0<\lambda\le2d/(eR^2)$ 都保证存在；它是这个上解方法的充分界，不是所有球的精确极端值。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**60.2** 与第一本征函数配对给 $\lambda\int e^u\phi_1=\lambda_1 m$。$\phi_1\,dx$ 是概率测度，所以 Jensen 不等式给 $\int e^u\phi_1\ge e^m$。因此 $\lambda\le\lambda_1 m e^{-m}$，而 $m\ge0$ 上的最大值为 $1/e$，即所求上界。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3** $u_0=0\le v$。若 $u_j\le v$，则 $-\Delta u_{j+1}=\lambda e^{u_j}\le\mu e^{v}=-\Delta v$ 且边界相同，故 $u_{j+1}\le v$。迭代的每一步都由零初值和参数 $\lambda$ 唯一指定，并没有用 $v$ 修改右端；$v$ 只保证有界收敛。同样的比较也使每一个 $\lambda$ 的经典解都盖住该迭代，因此其极限与选择哪个上解无关，且确为最小。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**60.4** 上一证明给
$$
 \eta_1(\lambda)\ge
 (\mu-\lambda)\frac{\int_\Omega e^{u_\mu}\psi_\lambda}
                   {\int_\Omega(u_\mu-u_\lambda)\psi_\lambda}>0.
$$
归一化 $\psi_\lambda$ 的方式不影响比值。公式需要两个参数差、两条解的夹逼和正本征函数的积分读数；它本身不是在全然不知道本征函数时可立即计算的数值界。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5** 对 $r>0$ 取 $f_n(r)=\min(n,-\log r)$，在 $r=0$ 令 $f_n(0)=n$。它在原点附近恒为 $n$，所以每个 $f_n$ 都连续且在球面为零；从非负、随 $n$ 递增以及对 $r>0$ 最终取 $-\log r$ 都可直接看出。另一方面 $\|f_n\|_\infty=n$。这些函数并未被假定为指数方程的解；它们只说明从单调性本身不能自动得到统一的范数界。

</div>

## 第六十一章

[回到本章习题](61_singular_exponential_solution_hardy_dimension_and_extremality.md#习题)

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1** $u_s'=-2/r$、$u_s''=2/r^2$，所以 $\Delta u_s=u_s''+(d-1)u_s'/r=-2(d-2)/r^2$。在半径 $\varepsilon$ 的球面上，法向导数绝对值为 $2/\varepsilon$，表面积为 $\omega_{d-1}\varepsilon^{d-1}$，故总绝对通量为 $2\omega_{d-1}\varepsilon^{d-2}$。$d\ge3$ 时它趋零，所以对有界测试函数的内边界贡献也趋零；没有留下原点 Dirac 质量。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2** $r\le1$ 给 $1+\varepsilon\ge r^2+\varepsilon$，因而 $w_\varepsilon\ge0$；而 $r^2(1+\varepsilon)\le r^2+\varepsilon$，故 $w_\varepsilon\le-\log r^2=u_s$。从 $w_\varepsilon'=-2r/(r^2+\varepsilon)$，计算
$$
 -\Delta w_\varepsilon=\frac{2[(d-2)r^2+d\varepsilon]}{(r^2+\varepsilon)^2}.
$$
除以 $e^{w_\varepsilon}$ 得正文的比值，至少为 $\lambda_s/(1+\varepsilon)$。任取 $0<\varepsilon<\lambda_s/\lambda-1$ 即可使该界大于正参数 $\lambda$。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**61.3** 在 $d=9$，$h^2=49/4$，$\lambda_s=14$，两者相差 $7/4$。取长度 $L=3$，则 $\pi^2/L^2<7/4$，所以半正弦测试给的比值 $49/4+\pi^2/9$ 小于 $14$。因其 $r^{-2}$ 加权范数严格正，线性化二次型为负。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**61.4** 径向积分给
$$
 \int|\nabla u_s|^2=4\omega_{d-1}\int_0^1 r^{d-3}\,dr
                  =\frac{4\omega_{d-1}}{d-2}.
$$
而 $\int_0^1 r^{d-3}(-\log r)\,dr=(d-2)^{-2}$，所以 $\lambda_s\int e^{u_s}u_s=2(d-2)\cdot2\omega_{d-1}/(d-2)^2$，等于上式。两个积分都有限，奇异并不强制能量发散。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5** 当 $d=10$，$h^2=\lambda_s=16$。取引理中的半正弦试验并拉长 $L$，则
$$
 \frac{\int|\nabla\phi|^2-\lambda_s\int r^{-2}\phi^2}{\int|\nabla\phi|^2}
         =\frac{\pi^2/L^2}{16+\pi^2/L^2}\longrightarrow0 .
$$
所以没有正比例的统一余量，尽管原二次型非负。半正弦的径向测试属于 $H_0^1$；若要求光滑，可在所在闭环带内逼近，同样破坏任何指定的正比例界。

</div>
