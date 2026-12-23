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
