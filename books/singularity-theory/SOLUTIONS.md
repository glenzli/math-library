# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 按命题 1.2 证明中的矩阵公式，$\det DH(x,y)=2y$，所以
$$
\Sigma_H=\{(x,0):x\in\mathbb R\},\qquad
C_H=\{(u,u):u\in\mathbb R\}.
$$
第二个等式来自 $H(x,0)=(x,x)$。对给定的 $(u,v)$，原像必须满足 $x=u$ 和 $y^2=v-u$。由命题 1.4 对平方方程的计数，再取出相应的根，得到
$$
H^{-1}(\{(u,v)\})=
\begin{cases}
\varnothing,&v<u,\\
\{(u,0)\},&v=u,\\
\{(u,-\sqrt{v-u}),(u,\sqrt{v-u})\},&v>u.
\end{cases}
$$
因此对角线 $v=u$ 的上方有两个原像，下方没有原像。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 用 $\sigma\in\{-1,1\}$ 表示目标高度的符号。由第一坐标，原像的第一坐标是 $-3a^2$。纵坐标满足
$$
y^3-3a^2y-2\sigma a^3=(y-2\sigma a)(y+\sigma a)^2=0.
$$
所以目标点 $(-3a^2,2\sigma a^3)$ 的全部原像是
$$
(-3a^2,2\sigma a),\qquad (-3a^2,-\sigma a).
$$
因为 $a>0$，两点不同。由命题 1.2 的临界点条件 $3y^2+x=0$，第二点是临界点；第一点的行列式是 $12a^2-3a^2=9a^2>0$，故为正则点。若 $a=0$，两个目标点都是原点，方程变成 $y^3=0$，唯一原像是临界点 $(0,0)$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由命题 1.2，交点满足 $4u^3+27b^2=0$，故恰有一个交点 $(u_b,b)$，其中
$$
u_b=-\sqrt[3]{\frac{27b^2}{4}}.
$$
实数立方严格递增，所以在 $u<u_b$ 时 $Q(u,b)<0$，在 $u>u_b$ 时 $Q(u,b)>0$。由命题 1.6，交点左侧每个目标有三个原像，右侧每个目标有一个原像。

若 $b\ne 0$，交点不是原点，交点处有两个原像。若 $b=0$，交点就是尖点 $(0,0)$，交点处只有一个原像。因此左侧和右侧的计数不因 $b=0$ 而变，变的是交点处本身的计数。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 代入命题 1.6 的判别式，得到
$$
\begin{aligned}
Q(\gamma_b(t))
&=-108t^6+27t^6(2+bt)^2\\
&=27bt^7(4+bt).
\end{aligned}
$$
可取 $\varepsilon_b=1/(1+|b|)$。当 $0<t<\varepsilon_b$ 时，$|bt|<1$，所以 $4+bt>0$，上式的符号就是 $b$ 的符号。同时第一坐标 $-3t^2<0$，目标点不是原点。由命题 1.6，$b<0$ 时有三个原像，$b=0$ 时有两个，$b>0$ 时有一个；这三个数在各自规定的区间内都不随 $t$ 改变。$t=0$ 时所有路线都到达原点，只有一个原像。

对 $t>0$，第二坐标与 $2t^3$ 的比为 $1+bt/2$，对每个 $b$ 都趋于 $1$。上述三种不同计数说明，这个共同的极限不足以决定原像数；这里还要知道高度差 $bt^4$ 的符号。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 按命题 1.2 证明中的矩阵公式，$\det DK(x,y)=3y^2+x^2$。两项均非负，同时为零才有临界点，故 $\Sigma_K=\{(0,0)\}$。又因 $K(0,0)=(0,0)$，所以 $C_K=\{(0,0)\}$。

给定 $(u,v)$，第一坐标迫使 $x=u$。若 $u\ne 0$，函数 $y\mapsto y^3+u^2y$ 的导数 $3y^2+u^2$ 处处为正。函数可写成 $y^3(1+u^2/y^2)$（$y\ne 0$），故两端极限分别为 $-\infty$ 和 $+\infty$。由引理 1.3，每个高度恰有一个根。若 $u=0$，方程为 $y^3=v$，按命题 1.6 证明中的 $u=0$ 情形也恰有一个根。因此对所有目标点都有 $N_K(u,v)=1$。原点虽是临界值，它的任何邻域里都找不到原像数不同的两个目标点，所给说法不成立。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 的解答。** 记第二分量为 $f$。有
$$
f_y(x,y)=-2(1+x^2)(y+x-1),\qquad
f_{yy}(x,y)=-2(1+x^2).
$$
因此临界点是 $y=1-x$，临界值图像是 $v=c(u)=2u-u^2$。在 $(0,1)$ 处满足命题 2.3 的折叠条件，且 $\sigma=-1$。路径在 $t=0$ 处有 $v'(0)-c'(0)u'(0)=3-2=1$，由定义 2.4 知它横截。带符号差为
$$
D(t)=-\bigl(3t-(2t-t^2)\bigr)=-t(1+t).
$$
所以充分小的 $t>0$ 时无局部原像，$t<0$ 时有两个。代入 $x=t$ 得
$$
(1+t^2)(y+t-1)^2=-t(1+t),
$$
故两个原像是
$$
\left(t,\ 1-t\pm\sqrt{\frac{-t(1+t)}{1+t^2}}\right).
$$
它们趋于 $(0,1)$，按命题 2.3 各对应一个单根。在 $t=0$，方程为 $-(y-1)^2=0$，唯一原像 $(0,1)$ 对应二重根。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 的解答。** 坐标变换的逆是 $p=(x+y)/2$、$q=(x-y)/2$。因此映射在新坐标中写成
$$
G=\left(x,\frac{x^2+y^2}{2}\right).
$$
源点 $(1,1)$ 变成 $(2,0)$。第二分量的 $y$ 偏导为 $y$，二阶 $y$ 偏导为 $1$，所以这里是折叠，$\sigma=1$，临界值图像为 $v=c(u)=u^2/2$。所有 $\alpha$ 对应的路径在 $t=0$ 的速度都是 $(1,2)$，与图像相切，因为 $c'(2)=2$。

代入 $x=2+t$ 得
$$
y^2=(2\alpha-1)t^2.
$$
在 $t=0$，总只有 $(p,q)=(1,1)$，对应二重根。对充分小的非零 $t$，分三种情形：

- 若 $\alpha<1/2$，平方方程右边为负，没有原像。
- 若 $\alpha=1/2$，只有 $y=0$，对应二重根。原像是 $(1+t/2,1+t/2)$。
- 若 $\alpha>1/2$，有两个根 $y=\pm\sqrt{2\alpha-1}\,|t|$。两者都不为零，所以第二分量的 $y$ 偏导不为零，按定义 2.2 都是单根。对每个这样的 $y$，原像为 $\bigl((2+t+y)/2,(2+t-y)/2\bigr)$。

上述有解的原像都趋于 $(1,1)$，因而确实是局部原像。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 的解答。** 路径经过临界值，所以 $D(0)=0$。由 $C^k$ 函数在零点的泰勒公式，
$$
D(t)=\beta t^k+o(|t|^k),\qquad
\beta=\frac{D^{(k)}(0)}{k!}\ne0.
$$
因此 $D(t)/t^k\to\beta$，对充分小的非零 $t$，$D(t)$ 与 $\beta t^k$ 同号。若 $k$ 为奇数，$D$ 在两侧符号相反；按命题 2.3，$\beta t^k>0$ 的一侧有两个单根，另一侧无根。若 $k$ 为偶数，两侧都与 $\beta$ 同号：$\beta>0$ 时两侧各有两个单根，$\beta<0$ 时两侧都无根。在 $t=0$，两种情形都只有一个二重根。

对给定的 $N$，可取
$$
\begin{aligned}
\gamma_1(t)&=\bigl(a+t,c(a+t)+\sigma t^{2N+1}\bigr),\\
\gamma_2(t)&=\bigl(a+t,c(a+t)-\sigma t^{2N+2}\bigr).
\end{aligned}
$$
充分缩小参数区间，两条路径都在命题 2.3 的目标邻域内。它们的第一坐标导数都是 $1$。第二坐标的差由次数大于 $N$ 的幂组成，所以在 $0$ 处的位置及前 $N$ 阶导数都相同。但两条路径的带符号差分别是 $t^{2N+1}$ 和 $-t^{2N+2}$。前者换边，后者对一切充分小的非零 $t$ 都为负，因而没有局部原像。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 的解答。** 例 2.6 中 $c(u)=u^2$、$\sigma=1$。在 $(s,\lambda)=(0,0)$ 附近，$1+s+\lambda>0$，而 $(1+s)^2-s^4>0$。临界值条件是
$$
(1+s+\lambda)^2=(1+s)^2-s^4.
$$
由于左边括号内为正，只能取正平方根，故唯一的临界参数是
$$
\lambda_*(s)=\sqrt{(1+s)^2-s^4}-(1+s).
$$
它随 $s\to0$ 趋于零。固定 $s$ 时，带符号差
$$
D(s,\lambda)=(1+s)^2-s^4-(1+s+\lambda)^2
$$
对 $\lambda$ 的偏导为 $-2(1+s+\lambda)<0$。所以 $\lambda<\lambda_*(s)$ 时 $D>0$，有两个对应单根的原像；$\lambda>\lambda_*(s)$ 时 $D<0$，没有局部原像。这里两参数都取在足够小的邻域内，以便应用命题 2.3。在临界参数上，按例 2.6 的临界点图像 $y=2x$，唯一的根是
$$
y=2\bigl(1+s+\lambda_*(s)\bigr)
  =2\sqrt{(1+s)^2-s^4},
$$
且是二重根。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 的解答。** 在命题 2.3 的坐标中，两根对应 $(u(t),\pm\sqrt{D(t)})$。这两个坐标点都趋于 $(a,0)$，由坐标逆变换的连续性，$y_\pm(t)$ 都趋于 $b$。令 $z_\pm(t)=y_\pm(t)-\eta(u(t))$。命题 2.3 的证明用式 (2.1) 得到 $w=z\sqrt{\sigma A(x,z)}$，所以 $w$ 与 $z$ 同号。负号对应 $\eta(u(t))$ 下方的根，正号对应上方的根。于是
$$
\frac{z_\pm(t)}{\sqrt{|t|}}
=\pm\frac{\sqrt{D(t)/|t|}}{\sqrt{\sigma A(u(t),z_\pm(t))}}.
$$
由命题 2.5，$D'(0)\ne0$，且在有根一侧 $t$ 与 $D'(0)$ 同号，故 $D(t)/|t|\to |D'(0)|$。另一方面，$\sigma A(u(t),z_\pm(t))\to |f_{yy}(a,b)|/2$。两式相减得到
$$
\lim_{\substack{t\to0\\D(t)>0}}\frac{y_+(t)-y_-(t)}{\sqrt{|t|}}
=2\sqrt{\frac{2|D'(0)|}{|f_{yy}(a,b)|}}.
$$
此外，$\eta(u(t))$ 在 $0$ 附近为 $C^1$，所以 $\eta(u(t))-b=O(|t|)$。加上这项不会改变 $(y_\pm(t)-b)/\sqrt{|t|}$ 的非零极限。因此 $|(y_\pm(t)-b)/t|$ 都趋于无穷，两支都没有有限的单侧导数。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1　题解。** 固定 $\lambda$，令 $t=b(1-\lambda)/a$。则 $W_\lambda=aV_t+c(\lambda)$。加常数不改变前两阶导数，乘以正数 $a$ 不改变驻点位置和二阶导数的符号。

若 $\lambda<1$，则 $t>0$。由命题 3.2，临界点为
$$
-\sqrt{\frac{b(1-\lambda)}a},\qquad
 \sqrt{\frac{b(1-\lambda)}a}.
$$
左点是严格局部极大点，指标为 $1$；右点是严格局部极小点，指标为 $0$。将命题 3.4 的势差乘以 $a$，得到势垒
$$
a\cdot\frac43t^{3/2}
=\frac{4b^{3/2}}{3\sqrt a}(1-\lambda)^{3/2}.
$$
若 $\lambda=1$，则 $t=0$，只有退化临界点 $0$，它不是极值点。若 $\lambda>1$，则 $t<0$，没有临界点。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2　题解。** 对 $A_\eta$，只要 $\eta\ne0$ 就有 $\eta^4>0$。由命题 3.2，临界点为 $\pm\eta^2$，一左一右，分别为极大点和极小点。由命题 3.4，势垒为
$$
\frac43(\eta^4)^{3/2}=\frac43\eta^6.
$$
$\eta=0$ 时，只有退化临界点 $0$，没有势垒。因而 $A_\eta$ 的两点在零点处相遇，但零点两侧都有两个临界点，并不换边。

对 $B_\eta$，$\eta<0$ 时 $\eta^3<0$，没有临界点；$\eta=0$ 时只有退化临界点 $0$；$\eta>0$ 时有两个临界点 $\pm\eta^{3/2}$，一左一右，分别为极大点和极小点，势垒为 $\frac43\eta^{9/2}$。所以 $B_\eta$ 的参数路线换边。两条路线在零点处的导数都为零，但 $\eta^4$ 不换号而 $\eta^3$ 换号，故不能只凭一阶导数为零判断是否换边。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3　题解。** 此时 $\dot x=-\varepsilon-x^2\le-\varepsilon$，所以解严格递减。若一直没有到达 $-L$，解就留在紧区间 $[-L,L]$，由第 3.3 节的延拓准则可对所有正向时间存在。但积分速度不等式得到 $x(s)\le L-\varepsilon s$，这与它始终高于 $-L$ 矛盾。因此首次到达时间有限。

由于速度从不为零，分离变量，从 $x=L$ 积到 $x=-L$，得到
$$
T_\varepsilon
=\int_{-L}^{L}\frac{dx}{\varepsilon+x^2}
=\frac{2}{\sqrt\varepsilon}\arctan\!\frac{L}{\sqrt\varepsilon}.
$$
固定的 $L$ 为正，故 $L/\sqrt\varepsilon\to+\infty$，从而 $\sqrt\varepsilon\,T_\varepsilon\to\pi$。也就是说，虽已没有驻点，通过这段固定区间的时间仍会在 $\varepsilon$ 趋于零时发散。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4　题解。** 梯度为 $(x^2-t,z,y)$，所以临界点必有 $y=z=0$，且 $x^2=t$。Hessian 在 $x$ 方向的特征值为 $2x$，横向矩阵为
$$
\begin{pmatrix}0&1\\1&0\end{pmatrix},
$$
其特征值为 $1$ 和 $-1$，对应方向分别为 $(1,1)$ 和 $(1,-1)$。于是 $t<0$ 时无临界点；$t=0$ 时只有退化的原点；$t>0$ 时，$P_-=(-\sqrt t,0,0)$ 的指标为 $2$，$P_+=(\sqrt t,0,0)$ 的指标为 $1$。

负梯度方程的横向分量是 $\dot y=-z$、$\dot z=-y$，故 $\dot u=-u$、$\dot v=v$。$u$ 总是衰减，要使 $v$ 趋于零则必须有 $v(0)=0$，也就是初值满足 $y=z$。$x$ 分量是命题 3.5 的方程。当 $t>0$，收敛到 $P_-$ 的初值为 $\{(-\sqrt t,y,y):y\in\mathbb R\}$，收敛到 $P_+$ 的初值为 $\{(x,y,y):x>-\sqrt t,\ y\in\mathbb R\}$。当 $t=0$，$x$ 分量恰在初值非负时能一直存在并趋于零，所以收敛到原点的全部初值是 $\{(x,y,y):x\ge0,\ y\in\mathbb R\}$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5　题解。** 两个势在起点的值都是 $V_1(1)=-2/3$，且 $V_1(-1)=2/3$、$V_1(-2)=-2/3$。任一允许路径的 $x$ 坐标都由 $1$ 变到 $-2$，故某一时刻等于 $-1$。

对 $F_+$，在该时刻势值至少为 $V_1(-1)=2/3$。取始终满足 $z=0$ 的线段路径，由命题 3.4，其最高势值恰为 $2/3$。因此 $B_+=4/3$。

对 $F_-$，路径的最大势值至少等于起点势值，所以 $B_-\ge0$。取依次连接
$$
(1,0),\quad (1,2),\quad (-2,2),\quad (-2,0)
$$
的折线路径。两条竖直线段上，势值都是 $-2/3-z^2/2$，不超过 $-2/3$。水平线段上，$x\in[-2,1]$ 且 $z=2$。由命题 3.4，$V_1(x)\le 2/3$，故势值至多为 $2/3-2=-4/3$。整条路径的最高势值就是起点势值，所以 $B_-=0$。

两种势在临界点 $(-1,0)$ 和 $(1,0)$ 之间的势值差同为 $4/3$。但负平方方向允许路径在经过 $x=-1$ 时仍保持低势值，故这个临界值之差并不等于允许横向绕行时的势垒。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 命题 4.2 可用于 $\delta=b$，因为 $b>0$ 且 $t<0$。轨道从 $b$ 严格递减地走到 $-b$，必依次经过 $c,0,-c$。设三段的用时为 $\tau_1,\tau_2,\tau_3$。由该命题的分段计时公式，
$$
\begin{aligned}
\tau_1&=\frac1a\left(\arctan\frac ba-\arctan\frac ca\right),\\
\tau_2&=\frac1a\arctan\frac ca,\qquad
\tau_3=\frac1a\arctan\frac ca .
\end{aligned}
$$
后两段用时相等，因为积分中的速率倒数是位置的偶函数。

第一段离原点有固定的距离。对 $c\le u\le b$，
$$
0\le \frac1{u^2}-\frac1{a^2+u^2}
=\frac{a^2}{u^2(a^2+u^2)}\le\frac{a^2}{c^4}.
$$
积分后，两种被积函数给出的用时之差不超过 $(b-c)a^2/c^4$，故
$$
\lim_{t\uparrow0}\tau_1=\int_c^b\frac{\mathrm{d}u}{u^2}=\frac1c-\frac1b.
$$
而 $c/a\to+\infty$，所以 $a\tau_2$ 和 $a\tau_3$ 都趋于 $\pi/2$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 对正数 $z$，$\arctan z$ 的余角是 $\arctan(1/z)$，理由与例 4.4 相同：余角在 $(0,\pi/2)$ 内，正切为 $1/z$。因此命题 4.2 的精确式可写为
$$
T_\delta(t)=\frac{\pi}{a}-\frac2a\arctan\!\left(\frac a\delta\right).
$$
对任意 $r\ge0$，由微积分基本定理，
$$
r-\arctan r=\int_0^r\frac{u^2}{1+u^2}\,\mathrm{d}u.
$$
被积函数介于 $0$ 和 $u^2$ 之间，所以 $0\le r-\arctan r\le r^3/3$。取 $r=a/\delta$，再乘以 $2/a$，便得到
$$
0\le T_\delta(t)-\frac{\pi}{a}+\frac2\delta
\le\frac{2a^2}{3\delta^3}.
$$
由于 $\delta$ 固定且 $a\to0$，夹逼可得 $T_\delta(t)-\pi/a\to-2/\delta$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 令 $a=\sqrt{-t}>0$。由命题 4.2，任取 $0<w<\delta$，整条穿越轨道都会先经过 $w$，再经过 $-w$，两次经过之间的用时为 $(2/a)\arctan(w/a)$。所求条件等价于
$$
\arctan(w/a)=p\,\arctan(\delta/a).
$$
右端严格介于 $0$ 与 $\arctan(\delta/a)$ 之间。正切在这个区间上严格递增，因此条件有唯一的解
$$
w(t)=a\tan\!\left(p\,\arctan\frac{\delta}{a}\right),
$$
并且 $0<w(t)<\delta$。当 $t\uparrow0$ 时，$\arctan(\delta/a)\to\pi/2$。因为 $0<p<1$，正切在 $p\pi/2$ 处连续，所以
$$
\lim_{t\uparrow0}\frac{w(t)}{\sqrt{-t}}
=\tan\!\left(\frac{p\pi}{2}\right).
$$

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 由命题 4.7，从 $r>0$ 出发的解为 $r/(1+rs)$。令它等于 $r/2$，得到 $s=1/r$。从 $-r$ 出发的解为 $-r/(1-rs)$，向前存在到 $s=1/r$ 之前。令它等于 $-2r$，得到 $s=1/(2r)$，确实在存在区间内。两条解在各自的区间上严格递减，所以算出的都是第一次到达相应位置的时刻。

若所求的 $C,\lambda,r_0$ 存在，取任意 $0<r\le r_0$，在正侧解的减半时刻 $s=1/r$ 应有
$$
\frac r2\le Cr e^{-\lambda/r},
\qquad\text{即}\qquad
\frac12\le C e^{-\lambda/r}.
$$
让 $r\downarrow0$，右端趋于零，而左端不变，矛盾。因此不存在这样的统一指数估计。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由命题 4.2 证明中的关系 $F(X_t(s))=s$，对 $0\le s\le T_\delta(t)$ 有
$$
\arctan\!\left(\frac{X_t(s)}a\right)=\arctan\frac{\delta}{a}-as.
$$
右端在这段时间内位于 $(-\pi/2,\pi/2)$，故可以取正切，得到
$$
X_t(s)=a\tan\!\left(\arctan\frac{\delta}{a}-as\right).
$$

1. 由命题 4.3，$T_\delta(t)\to+\infty$。因此固定的 $s\ge0$ 在 $t$ 足够接近零时落在穿越区间内。设 $\theta_a=\arctan(a/\delta)+as$，由反正切的余角关系，上式可写成 $X_t(s)=a\cot\theta_a$。因为 $\arctan$ 在零处的导数为 $1$，
   $$
   \theta_a\to0,\qquad \frac{\theta_a}{a}\longrightarrow\frac1\delta+s.
   $$
   又因为 $\tan$ 在零处的导数为 $1$，有 $\theta_a\cot\theta_a\to1$，所以
   $$
   X_t(s)=\frac{a}{\theta_a}\,\theta_a\cot\theta_a
   \longrightarrow\frac{1}{1/\delta+s}=X_0(s).
   $$
   最后一个等号用了命题 4.7，初值为 $\delta$。

2. 命题 4.3 给出 $aT_\delta(t)\to\pi$。固定的 $\sigma$ 严格小于 $\pi$，所以当 $t$ 足够接近零时，$\sigma<aT_\delta(t)$。代入 $s=\sigma/a$，
   $$
   \frac{X_t(\sigma/a)}a
   =\tan\!\left(\arctan\frac{\delta}{a}-\sigma\right)
   \longrightarrow \tan\!\left(\frac\pi2-\sigma\right)
   =\cot\sigma.
   $$
   因为 $0<\sigma<\pi$，上式的极限角严格位于正切的连续区间内。若 $\sigma=\pi/2$，缩放后的极限虽是零，实际位置却不是零：用余角关系可得 $X_t(\pi/(2a))=a\tan(-\arctan(a/\delta))=-a^2/\delta<0$。这时轨道已经经过了原点。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** $f'(0)=0$、$f''(0)=-1$，所以 $0$ 是非退化临界点，也是严格局部极大点。由半角公式，
$$
\cos x=1-2\sin^2(x/2)=1-u(x)^2,\qquad u(x)=\sqrt2\sin(x/2).
$$
在 $I$ 内有 $u'(x)=\cos(x/2)/\sqrt2>0$，而 $u$ 在两端的极限分别为 $-1$ 和 $1$。因此 $u$ 是从 $I$ 到 $(-1,1)$ 的递增双射，逆为
$$
u^{-1}(z)=2\arcsin(z/\sqrt2),\qquad -1<z<1.
$$
反正弦的自变量在 $(-1,1)$ 内，故逆光滑。方程 $\cos x=y$ 等价于在 $(-1,1)$ 内解 $z^2=1-y$。当 $0<y<1$ 时有两个解，当 $y=1$ 时只有 $x=0$，当 $y\le0$ 或 $y>1$ 时无解。特别地，$y=0$ 会要求 $z=\pm1$，这两个端点不在坐标的值域内。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 由定理 5.4，两个平方系数都必须等于 $\operatorname{sgn}(f''(a))$，所以 $\varepsilon=\delta$。在两个坐标的公共定义域内有 $v(x)^2=u(x)^2$。当 $x\ne a$ 时，$u(x)\ne0$，因此 $v(x)/u(x)$ 只能取 $1$ 或 $-1$。另一方面，两坐标都在 $a$ 处为零，且 $u'(a)\ne0$，所以
$$
\lim_{x\to a}\frac{v(x)}{u(x)}
=\lim_{x\to a}\frac{v(x)/(x-a)}{u(x)/(x-a)}
=\frac{v'(a)}{u'(a)}.
$$
这个极限本身只能是 $1$ 或 $-1$。对充分接近 $a$ 的 $x\ne a$，商与极限的距离小于 $1$，因而只能等于极限。在 $x=a$ 处两坐标又都为零，所以同一个等式 $v=u$ 或 $v=-u$ 在整个小邻域上成立，不能在中心两侧分别选不同的符号。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 写 $t=x-1$。因 $t^3$ 在 $0$ 处到二阶为止的各阶导数都为零，而三阶导数为 $6$，由乘积法则得 $g'(1)=g''(1)=0$，$g'''(1)=-6$。按命题 5.7 的构造，取
$$
u(x)=(x-1)e^{(x-1)/3},\qquad g(x)=5-u(x)^3.
$$
这个函数满足 $u(1)=0$、$u'(1)=1$。由导数的连续性和一元逆函数定理，限制在足够小的开区间内，$u$ 是递增的局部光滑坐标。

在 $y=5$ 附近，唯一的局部反函数为 $h(y)=u^{-1}(\sqrt[3]{5-y})$，所以 $h$ 连续且 $h(y)\to1$。当 $y\ne5$ 时，
$$
\frac{h(y)-1}{\sqrt[3]{5-y}}=e^{-(h(y)-1)/3}\longrightarrow 1.
$$
从而
$$
\frac{h(y)-h(5)}{y-5}
=-\frac{h(y)-1}{\sqrt[3]{5-y}}\frac{1}{|y-5|^{2/3}}
\longrightarrow-\infty.
$$
因此 $h$ 在 $5$ 处不可微。光滑的是坐标的逆 $u^{-1}$，不是函数 $g$ 在临界值处的逆。

</div>


<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 先用差商得 $f'(0)=0$。对 $x\ne0$ 求导得 $f'(x)=2x+3x|x|$，这个公式在 $0$ 也成立。于是
$$
f''(0)=\lim_{x\to0}\frac{f'(x)-f'(0)}{x}
=\lim_{x\to0}(2+3|x|)=2.
$$
对 $x\ne0$，有 $f''(x)=2+6|x|$，趋于 $f''(0)$，故 $f\in C^2$。

从因式分解取 $u(x)=x\sqrt{1+|x|}$，则 $f=u^2$。由差商得 $u'(0)=1$；对 $x\ne0$，
$$
u'(x)=\sqrt{1+|x|}+\frac{|x|}{2\sqrt{1+|x|}},
$$
也趋于 $1$。故 $u$ 是 $C^1$ 的，且由一元逆函数定理，在 $0$ 附近有 $C^1$ 逆。但它没有二阶导数：当 $x\ne0$ 时，
$$
\frac{u'(x)-u'(0)}{x}
=\frac{|x|}{x}
\left(\frac{1}{\sqrt{1+|x|}+1}+\frac{1}{2\sqrt{1+|x|}}\right).
$$
括号内趋于 $1$，所以右极限是 $1$，左极限是 $-1$。

若有 $C^2$ 局部坐标 $v$ 使 $f=\pm v^2$，由于 $f(x)>0$ 对 $x\ne0$ 成立，只能取正号。这样，在公共定义域内 $v^2=u^2$。练习 5.2 中的商极限论证只用到两个坐标在中心可微、导数非零，因此在这里也适用：充分靠近 $0$ 时，$v=u$ 或 $v=-u$，且符号在两侧相同。两种情形都与 $u$ 在 $0$ 处没有二阶导数矛盾。所以 $C^2$ 的函数假设不足以保证存在 $C^2$ 的平方标准形坐标。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 例 5.6 的 $u(x)=x\sqrt{1+x}$ 满足 $u(0)=0$、$u'(0)=1$、$u''(0)=1$。记其局部逆为 $v$。对 $u(v(z))=z$ 在 $z=0$ 处求一、二次导数，得到 $v(0)=0$、$v'(0)=1$ 以及
$$
v''(0)=-u''(0)v'(0)^2/u'(0)=-1 .
$$
由于 $v$ 光滑，二阶泰勒公式给出 $v(z)=z-z^2/2+O(|z|^3)$。令 $z=\pm\sqrt y$ 即得所求展开。中点是 $-y/2+O(y^{3/2})$，所以对充分小的 $y>0$ 它落在原点左侧。这是旧坐标中的二阶偏差；$R'(0)=-1$ 只约束一阶项，两者没有矛盾。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** $D_xf=2x+2y+y^2$，所以部分临界图是 $x=h(y,\lambda)=-y-y^2/2$。配平方给
$$
f=(x+y+y^2/2)^2+r(y;\lambda),\qquad
r(y;\lambda)=y^2-y^3-\tfrac14y^4-\lambda y .
$$
故基点的约化 Hessian 是 $r_{yy}(0;0)=2$。也可由 (6.6) 得 $A=2,\ B=2,\ C=4$，因此 $C-B^\mathsf TA^{-1}B=4-2=2$。

约化临界方程是 $2y-3y^2-y^3-\lambda=0$。其对 $y$ 的导数在 $(0,0)$ 处为 $2$，所以隐函数定理给原点附近唯一的光滑分支 $y(\lambda)$。对方程求导得 $y'(0)=1/2$，即 $y(\lambda)=\lambda/2+O(\lambda^2)$。把它代回 $h$ 得全临界点。小参数下 $r_{yy}$ 仍正，非退化 $x$ 块也为正，因此全负指数为零且是严格局部最小。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 完成平方
$$
f=(x+y^2)^2+(\gamma-1)y^4+y^6.
$$
若 $\gamma\ge1$，右边非负且附近只有原点使全部项同时为零，故原点是严格局部最小。若 $\gamma<1$，沿 $x=-y^2$ 取足够小的非零 $y$，约化值 $y^4(\gamma-1+y^2)$ 为负；沿 $y=0$ 取非零 $x$ 又为正，所以原点是鞍点。

令 $r(y)=(\gamma-1)y^4+y^6$。$r'(y)=2y^3(2(\gamma-1)+3y^2)$，除 $y=0$ 外，当 $\gamma<1$ 有 $y_\pm=\pm\sqrt{2(1-\gamma)/3}$，它们在 $\gamma\uparrow1$ 时趋向原点。全临界点为 $(-y_\pm^2,y_\pm)$。由 $\gamma-1=-3y_\pm^2/2$ 得 $r''(y_\pm)=12 y_\pm^4>0$，再加上正的 $x$ 块，两点都是非退化严格局部最小。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 对 $|y|<1/2$，以 $1+y$ 为主元完成平方：
$$
(1+y)\Bigl(x_1+\frac{y}{1+y}x_2\Bigr)^2
-\frac{1}{1+y}x_2^2+y^3 .
$$
取 $Z_1=\sqrt{1+y}\,(x_1+y x_2/(1+y))$、$Z_2=x_2/\sqrt{1+y}$，$y$ 保持原样，得到 $f=Z_1^2-Z_2^2+y^3$。直接解回
$$
x_2=\sqrt{1+y}\,Z_2,\qquad
x_1=\frac{Z_1-y Z_2}{\sqrt{1+y}} .
$$
由于 $1+y$ 为正，根号与倒数都光滑，所以这组坐标及其逆光滑。没有随着 $y$ 改变去挑特征向量；代换只用一个固定不为零的主元。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 固定切片 $x=z=0$ 上 $f$ 恒为零。真实部分临界方程为 $2x+2y=0,\ 2z=0$，所以 $x=-y,\ z=0$；代回得到 $r(y)=-y^2$。按变量顺序 $(x,z;y)$，分块为
$$
A=\begin{pmatrix}2&0\\0&2\end{pmatrix},
\qquad B=\begin{pmatrix}2\\0\end{pmatrix},\qquad C=0.
$$
因此 $C-B^\mathsf T A^{-1}B=-2$，全 Hessian 的负指数是 $0+1=1$。直接完成平方也得 $(x+y)^2+z^2-y^2$，给出同一结论。负方向沿部分临界图的切向出现，固定切片把 $x$ 锁在零，无法捕捉跟 $y$ 同步变化的 $x=-y$，所以仅看它会错过整块负方向。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** $D_yf=2y$，且 $D^2_{yy}f=2$ 始终非零，所以部分临界图由 $y=0$ 给出。原坐标已经使 $y$ 以同一个标准正平方出现，余函数是 $x^4+\lambda x^2$。在 $\lambda=0$，余函数 $x^4$ 的二阶导数为零。若等于 $\pm Z(x)^2$ 且 $Z$ 是以原点为中心的光滑坐标，则二阶导数必须是 $\pm2Z'(0)^2\ne0$，矛盾。即便考虑两变量一起改坐标，在全临界点 Hessian 也只能作合同变换，不会由秩一变成两个标准平方的秩二。

$x$ 的临界方程是 $2x(2x^2+\lambda)=0$。$\lambda<0$ 时有三个根 $0,\pm\sqrt{-\lambda/2}$，它们随 $\lambda\uparrow0$ 同时趋到 $0$。在任何包含 $(0,0)$ 的开邻域内，都能找到同一个小负参数的三个根，因此不能将方程的全部近邻解写成一个单值图。这是非退化假设在偏导方程上的作用，而不只是某种开平方技巧失败。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 因 $2+x+x^2$ 在原点为正，取
$$
z=x(2+x+x^2)^{1/4}.
$$
则 $f=c+z^4$ 且 $z'(0)=2^{1/4}>0$，所以它在充分小的邻域内是递增光滑坐标。导数为
$$
f'=x^3\bigl(8+5x+6x^2\bigr),
$$
而括号中的因子在原点非零，故 $J_f=(x^3)$，$\mathcal Q_f\cong\mathbb R[x]/(x^3)$，维数 $3$。$c-x^4$ 的导数理想也为 $(x^3)$，所以两者的局部代数相同，不能借它区分。它们却不右等价：偶数消失阶的首项符号不随局部坐标改变，或者直接观察一个在原点为严格局部最小，另一个为严格局部极大。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 取 $u(x)=x(1+x^2)^{1/5}$、$v(x)=x(3e^x)^{1/5}$。它们在原点的导数分别为 $1,3^{1/5}$，近邻内均递增可逆；$f=u^5,\ g=-v^5$。令
$$
\psi(x)=v^{-1}(-u(x)).
$$
它固定原点，导数为 $-3^{-1/5}$，并有 $g(\psi(x))=-(-u(x))^5=f(x)$。奇数阶允许用递减坐标变换符号。

$h$ 在原点平坦，而 $f$ 的首项在五次，右等价下消失阶（包括是否平坦）不变，故两者不可右等价。$h$ 与零芽虽平坦且全部 Taylor 系数相同，但它在任何原点邻域的非零点上严格正。若它可通过局部可逆坐标化为恒零，那么它本来就在一个邻域恒零，矛盾。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** $f'=x^5(6+21x)$，末因子是单位。允许基点移动时，可由坐标吸收的一阶方向形成 $(x^5)$，商的基是 $1,x,x^2,x^3,x^4$，维数 $5$。固定基点时，坐标速度还要在原点为零，方向理想为 $x(f')=(x^6)$，商的基多了 $x^5$，维数 $6$。允许移动且忽略常数时，是在第一种商再去掉常数的向量，留下 $x,x^2,x^3,x^4$，维数 $4$。

要生成五次扰动，取速度 $v(x)=(6+21x)^{-1}$，则 $f'v=x^5$，可用 $x+\epsilon v(x)$ 局部实现。但 $v(0)=1/6$，不能令该坐标族逐参数固定原点。任何满足 $v(0)=0$ 的光滑速度都带因子 $x$，给出的 $f'v$ 消失阶至少为六，不可能等于 $x^5$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 代入 $x=z+s$ 后，$z^{m-1}$ 的系数为 $m\varepsilon s+a_{m-1}$，因此唯一可取
$$
s=-\frac{a_{m-1}}{m\varepsilon}.
$$
按二项式定理，$z^{m-2}$ 的新系数是
$$
a_{m-2}+(m-1)a_{m-1}s+\binom m2\varepsilon s^2
=a_{m-2}-\frac{m-1}{2m\varepsilon}a_{m-1}^2 .
$$
若 $a_{m-1}\ne0$，则 $s\ne0$，新坐标的 $z=0$ 对应原来的 $x=s$，不固定原点。所以这是移动基点后的家族坐标操作，不是两个以原点作基点的函数芽之间的固定原点右变换。算式只在已给的次数不超过 $m$ 的多项式族中做了精确代换。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 取 $(u,v)=(x+y^3,y)$，其逆为 $(x,y)=(u-v^3,v)$。于是 $f_\pm=u^2\pm v^8$。两个偏导分别是 $2u$ 与 $\pm8v^7$；常数 $2,\pm8$ 都是单位，所以两者的 Jacobian 理想同为 $(u,v^7)$。商中可以先置 $u=0$：由关于 $u$ 的一次积分余项，任意光滑芽与其在 $u=0$ 上的限制之差都有因子 $u$。再按一元 Taylor 截断，得到
$$
\mathcal Q_{f_+}\cong\mathcal Q_{f_-}\cong\mathbb R[v]/(v^7).
$$
换回原坐标不影响这个同构，因为偏导理想由可逆链式矩阵换基。

$f_+$ 在原点严格局部极小：两项非负，且只有中心同为零。$f_-$ 沿 $u=0,v\ne0$ 取负值，沿 $v=0,u\ne0$ 取正值，故不存在局部极小，而是鞍点。局部可逆的换坐标保持函数值，也保持每个足够小邻域内是否有低于中心的值，因此两者不可右等价。局部代数消掉了偏导中的单位系数，没有记住这里决定极值类型的偶次剩余项的符号。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 记 $p=3x^2+y^2$、$q=2xy$，即两个偏导。用线性乘子逐个表示三次单项式：
$$
x^2y=\tfrac x2 q,\quad xy^2=\tfrac y2 q,\quad
x^3=\tfrac13\bigl(xp-\tfrac y2 q\bigr),\quad
y^3=yp-\tfrac{3x}2 q .
$$
所以 $\mathfrak m^3\subseteq\mathfrak m J_f$，乘以 $\mathfrak m$ 得 $\mathfrak m^4\subseteq\mathfrak m^2J_f$。故 $f$ 是 $3$ 阶右决定的；零芽与它有相同二阶 Taylor 多项式，但任意可逆坐标作用在零芽上仍为零，故不能降到 $2$ 阶。

求商时，一切三次及更高余项都在 $J_f$ 中，二次项由关系 $xy=0,\ y^2=-3x^2$ 化为 $x^2$ 的倍数。若次数不超过二的多项式在 $J_f$，它的低于二次部分为零，二次部分只能是 $p,q$ 的实线性组合（乘子取常数项）；而 $x^2$ 不属于二者的线性张成。所以商的基可取 $1,x,y,x^2$，$\mu=4$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** $J_f=(x^4,y^6)$。总次数为 $9$ 的单项式至少有一个变量的幂次到达 $4$ 或 $6$，因为未达到时总次数至多 $3+5=8$。选相应的导数因子后，余下次数至少为 $9-6=3$，故 (8.1) 对 $k=8$ 成立。但 $x^3y^5$ 不在 $J_f$ 中：检查任何 $u x^4+v y^6$ 的八阶 Taylor 多项式，它不可能含该单项式。这说明 $k=7$ 不能满足 (8.1)，以下各阶也不能，因为包含的左端理想随 $k$ 减小而变大。

另一方面，$x^5$ 和 $x^5+y^7$ 的六阶 Taylor 多项式相同，而前者的临界集含整条局部 $y$ 轴，后者只有孤立原点。可逆坐标根据链式法则给临界集之间的局部双射，两者不能右等价。故最小决定阶至少 $7$、至多 $8$；到这里没有排除 $7$，因为 (8.1) 只是一项充分判据。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 给定 $k$，选择正整数 $j$ 使 $2j>k$，取 $g=x^2+y^{2j}$。新增项次数超过 $k$，故 $g$ 与 $f=x^2$ 同 $k$ 阶 Taylor 多项式。$f$ 的临界集由 $2x=0$ 给出，是一条直线芽；$g$ 的临界方程为 $x=0,y^{2j-1}=0$，只剩原点。若 $g\circ\phi=f$，链式法则和 $D\phi$ 局部可逆会将 $f$ 的临界集双射至 $g$ 的临界集；含无穷多个趋近原点的临界点的芽不能双射成单点芽。这个反例对每个 $k$ 均成立。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** $J_f=(x,y^3)$。每个五次单项式若含 $x$，提出它之后还剩四次；不含 $x$ 则为 $y^5=y^2y^3$。所以 $\mathfrak m^5\subseteq\mathfrak m^2J_f$。增量 $g-f=x^2y^3+2xy^4+y^6$ 均为五次及更高，故定理 8.1 适用。

显式地，在原点邻域令
$$
u=(1+y^3)^{1/2}\left(x+\frac{y^4}{1+y^3}\right),\qquad
v=y\left(1+y^2-\frac{y^4}{1+y^3}\right)^{1/4}.
$$
两括号对应的开方底数在原点为 $1$，缩小邻域后保持正，故坐标为光滑实函数。展开 $u^2$ 得 $(1+y^3)x^2+2xy^4+y^8/(1+y^3)$，而 $v^4=y^4+y^6-y^8/(1+y^3)$，所以 $u^2+v^4=g$。两坐标的一次部恰为 $x,y$，故原点导数是恒等矩阵。取此坐标的局部逆，即得到定理所要求的 $g\circ\phi=f$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** $J_f$ 由 $x_i^{a_i-1}$ 生成。若某个 $k+1$ 次单项式不被其中任何一个整除，则各指数至多 $a_i-2$，总次数至多 $D$，与 $k+1>D$ 矛盾。选一个可整除的指标 $i$ 并提出该导数因子，剩下次数为 $k+1-(a_i-1)\ge2$，因为 $k\ge A_{\max}\ge a_i$。于是所有左侧生成元都在 $\mathfrak m^2J_f$ 中，给出所需上界。

当 $D\le A_{\max}$ 时，上界为 $A_{\max}$。取 $a_j=A_{\max}$，令 $g=f-x_j^{a_j}$，则 $g,f$ 有相同的 $(A_{\max}-1)$ 阶 Taylor 多项式。$f$ 的临界点仅原点；$g$ 的临界集含 $j$ 轴（其他偏导在轴上均为零）。链式法则排除右等价，故最小决定阶不小于 $A_{\max}$，与上界相等。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 导数为 $x(x^2-3)$，根依次是 $-\sqrt3,0,\sqrt3$。两端是局部极小，中间为局部极大；在两端代入 $x^2=3$ 得 $V=9/4-9/2=-9/4$，中间值为 $0$，故左右两座障碍都高 $9/4$。在 $b<0$ 的近邻，全局最小来自右根，其临界值对 $b$ 求导等于该根，故左导数为 $\sqrt3$；$b>0$ 时全局最小来自左根，右导数为 $-\sqrt3$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 由
$$
(x+3)(x-1)(x-2)=x^3-7x+6
$$
得 $a=-7,b=6$。两极小点是 $-3$ 和 $2$，中间根为 $1$。由 (9.1)，$V(2)-V(-3)=1\cdot 5^3/4=125/4$。直接代入原势也给 $V(2)=4-14+12=2$，$V(-3)=81/4-63/2-18=-117/4$，其差同为 $125/4$。由于全局极小必为这两个极小点之一，故全局极小点为 $-3$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 在 $b=2$，导数为 $(x-1)^2(x+2)$，所以 $u=1$ 的附近是中间极大和右侧极小合并，左侧极小留在 $-2$ 附近。令 $\varepsilon=2-b>0$，由 (9.2) 障碍高度为 $\frac{4}{3\sqrt3}\varepsilon^{3/2}+O(\varepsilon^2)$。在 $b=-2$，导数为 $(x+1)^2(x-2)$，所以左侧极小与中间极大在 $u=-1$ 合并，右侧极小留在 $2$ 附近。取 $\varepsilon=b+2>0$，同一公式给相同系数。也可用 $V_{-3,-b}(-x)=V_{-3,b}(x)$ 得到两个单侧过程完全镜像。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 若 $a=0$，唯一临界点 $x=-\sqrt[3]{b}$，且 $bx=-x^4$，故 $E(0,b)=-\frac34|b|^{4/3}$。它在 $b=0$ 的导数为 $0$；非零处一阶导数为 $-\operatorname{sgn}(b)|b|^{1/3}$，用它减去原点导数再除以 $b$ 得 $-|b|^{-2/3}$，故不存在有限二阶导数。

若 $b=0$，临界条件为 $x(x^2+a)=0$。$a\ge0$ 时最小值为 $0$；$a<0$ 时两极小点满足 $x^2=-a$，得到 $E(a,0)=-a^2/4$。左右两侧的一阶导数都趋于 $0$，且原点差商趋于 $0$，所以可微。再对一阶导数取原点差商，左侧为 $-1/2$，右侧为 $0$，故也无二阶导数。这里两轴都可微，但一个二阶差商无界，另一个只是左右极限不相同。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 双势阱区的三个根都是单根，随 $b$ 光滑。在每个根上，$\frac{d}{db}V_{a,b}(r)=r$。所以 $B'_-=r_0-r_->0$，$B'_+=r_0-r_+<0$。

记 $c=\sqrt{-a/3}>0$。当 $b\uparrow2c^3$ 时，$r_0,r_+\to c$，$r_-\to-2c$：各根被其相应的单调区间限制，极限只能落在边界多项式 $(x-c)^2(x+2c)$ 的相应根上。因此 $B_+\to0$。此外 $V_{-3c^2,2c^3}(c)=\frac34 c^4$，$V_{-3c^2,2c^3}(-2c)=-6c^4$，故 $B_-\to\frac{27}4c^4=\frac34a^2$。由 $V_{a,-b}(-x)=V_{a,b}(x)$，在 $b\downarrow-2c^3$ 时这两个极限交换，即 $B_-\to0$、$B_+\to\frac34a^2$。

</div>
