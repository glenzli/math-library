# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在 $t=0$，经纬速度分量为 $(2,1)$，纬度为 $\pi/6$。由命题 1.1，球面速率为
$$
\sqrt{4\cos^2(\pi/6)+1}=\sqrt{4\cdot\frac34+1}=2.
$$
命题 1.3 给出 $M'(\pi/6)=\sec(\pi/6)=2/\sqrt{3}$，所以 Mercator 像曲线在 $t=0$ 的速度为 $(2,2/\sqrt{3})$，速率为 $4/\sqrt{3}$。等距经纬网的像曲线速度为 $(2,1)$，速率为 $\sqrt{5}$。按定义 1.2，各自除以球面速率 $2$，得到该方向的局部长度比分别为 $2/\sqrt{3}$ 和 $\sqrt{5}/2$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 这里 $y'=c>0$，由命题 1.2，保角纬度恰是满足 $c=\sec\phi$ 的 $\phi\in I$。
- 若 $0<c<1$，没有这样的纬度，因为 $\sec\phi\ge1$。
- 若 $c=1$，只有 $\phi=0$。
- 若 $c>1$，条件是 $\cos\phi=1/c$。余弦是偶函数，在 $[0,\pi/2)$ 上从 $1$ 严格递减至趋近 $0$，所以恰有两个解 $\phi=\pm\arccos(1/c)$，均在 $I$ 内。

在每个找到的纬度上，命题 1.4 给出的局部面积比为 $c\sec\phi=c^2$。这个比不随经度变化。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 由命题 1.4，所求条件等价于
$$
\sec\phi\,y'(\phi)=1\qquad(\phi\in I),
$$
亦即 $y'(\phi)=\cos\phi$。因此 $y-\sin$ 在 $I$ 上导数恒为零。按命题 1.3 证明中所用的中值定理，$y-\sin$ 是常数；由 $y(0)=0$ 得该常数为零。反过来，$y(\phi)=\sin\phi$ 在 $I$ 上的导数严格为正，代入命题 1.4 确实使局部面积比为 $1$，故它是唯一解。

沿纬圈的局部长度比为 $\sec\phi$，沿经线的为 $\cos\phi$。由命题 1.2，这张图在 $\cos\phi=\sec\phi$ 时才保角。在 $I$ 内余弦为正，所以这等价于 $\cos\phi=1$，即 $\phi=0$。因此保角点恰是坐标区域内的赤道点。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 令 $k=\sec\phi$。因为 $y'(\phi)=\cos\phi=1/k$，式（1.2）给出 $dF_p(u)=(ks,t/k)$。由定义 1.2，非零向量 $u$ 的局部长度比等于 $1$，当且仅当
$$
k^2s^2+k^{-2}t^2=s^2+t^2.
$$
若 $\phi=0$，则 $k=1$，每个非零切向量都满足条件。若 $\phi\ne0$，则 $k>1$，上式可写成
$$
(k^2-1)\left(s^2-\frac{t^2}{k^2}\right)=0.
$$
所以 $t=ks$ 或 $t=-ks$。在这两种情形下，若 $s=0$ 就会有 $t=0$，不合题意。因此所求恰为这两条直线上的非零向量，即 $u=s(E+kN)$ 或 $u=s(E-kN)$，其中 $s\ne0$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由式（1.3），球面面积为 $(\lambda_2-\lambda_1)(\sin b-\sin a)$。Mercator 图上的格子宽为 $\lambda_2-\lambda_1$，高为 $M(b)-M(a)$，因此面积比为
$$
\frac{M(b)-M(a)}{\sin b-\sin a}
=\frac{\int_a^b\sec\phi\,d\phi}{\int_a^b\cos\phi\,d\phi}.
$$
这里用到了命题 1.3 得到的 $M'=\sec$。在 $[0,\pi/2)$ 上，$\sec^2\phi$ 严格递增。因此对每个 $a<\phi<b$，乘以正数 $\cos\phi$ 后有
$$
\sec^2 a\,\cos\phi
<\sec^2\phi\,\cos\phi
=\sec\phi
<\sec^2 b\,\cos\phi.
$$
两侧的差在开区间内连续且为正，积分后仍是严格不等式。除以正数 $\int_a^b\cos\phi\,d\phi$，就得到所求的上下界。

若 $a=0$、$b=\pi/3$，则 $M(0)=0$，$M(\pi/3)=\ln(2+\sqrt{3})$，而 $\sin(\pi/3)=\sqrt{3}/2$。所求比值为
$$
\frac{2}{\sqrt{3}}\ln(2+\sqrt{3}).
$$

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 由式 (2.2)，经差相同的两块球面区域面积相等，当且仅当纬度端点的正弦差相等。因此
$$
\sin v-\frac12=\frac15,
\qquad v=\arcsin\frac7{10}.
$$
因为正弦在 $(-\pi/2,\pi/2)$ 内严格递增，这个纬度是唯一解。由命题 2.2 且 $a=R$，两块的图面高度均为 $R/5$，图面宽度均为 $R\delta$，共同面积为 $R^2\delta/5$。

第一块的上端 $\arcsin(1/5)$ 低于第二块的下端 $\pi/6$。在两个纬度区间分别对正弦函数使用中值定理，正弦差都等于区间的纬差乘以某个内部纬度的余弦。余弦在这段北半球纬度内严格递减，所以第二块用到的余弦较小。两块的正弦差相同，第二块的纬差必定较大。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 图幅宽为 $2\pi R$。因为 $f(\varphi)$ 在两端分别趋于 $-R$ 和 $R$，图幅高为 $2R$，面积为 $4\pi R^2$，等于球面总面积。

指定地块的纬差为 $\pi/3$，图面高度为 $(2R/\pi)(\pi/3)=2R/3$，图面宽度为 $R\delta$。由式 (2.2)，球面面积为
$$
R^2\delta\bigl(\sin(\pi/6)-\sin(-\pi/6)\bigr)=R^2\delta.
$$
所以图面面积与球面面积之比为 $2/3$，不等于 $1$。这个地块已经违反定义 2.1，故整张图虽有正确的总面积，却不是正积图。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 由命题 2.2，全纬度正积图的宽为 $2\pi a$，高为 $2R^2/a$，所以宽高比为 $\pi a^2/R^2$。令它等于 $4$，取正根，得
$$
a=\frac{2R}{\sqrt\pi}.
$$
赤道高度为零，故 $b=0$，从而
$$
f(\varphi)=\frac{\sqrt\pi\,R}{2}\sin\varphi.
$$
因为 $\pi<4$，有 $a>R$。命题 2.3 的保角条件 $\cos\varphi=a/R$ 无解，所以没有保角点。

若要求赤道保角，就令 $\varphi=0$ 代入同一个条件，得到 $a=R$。此时图幅宽高比必须为 $\pi$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 由命题 2.3，在此纬带中，东西尺度在 $\varphi=\pm\beta$ 处最大，值为 $a/(R\cos\beta)$；南北尺度在赤道处最大，值为 $R/a$。因此
$$
D(a)=\max\left\{\frac{a}{R\cos\beta},\,\frac Ra\right\}.
$$
大括号中的两个正数的乘积固定为 $1/\cos\beta$。两个正数中的较大者不小于其几何平均值，且只有两数相等才取到这个下界。令 $a/(R\cos\beta)=R/a$，得到唯一的最优半径及对应的最小值：
$$
a=R\sqrt{\cos\beta},
\qquad
D(a)=\frac{1}{\sqrt{\cos\beta}}.
$$
此时两侧边纬线的东西尺度和赤道的南北尺度都达到这个最大值。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 固定一段在 $J$ 内的经度区间，经差为 $\delta>0$。任取 $[u,v]\subset I$，其中 $u<v$。即使 $f$ 不单调，连续性仍保证它在该区间取遍最小值与最大值之间的所有高度。又因为经度和纬度可以独立变化，矩形的像恰是宽为 $a\delta$、高为 $\max_{[u,v]}f-\min_{[u,v]}f$ 的矩形；若高度为零，像的面积就是零。将像的面积与式 (2.2) 比较，再约去 $a\delta$，得
$$
\max_{[u,v]}f-\min_{[u,v]}f
=\frac{R^2}{a}(\sin v-\sin u).
$$

固定任意 $t\in I$，取充分小的 $h>0$，使 $[t,t+h]\subset I$。在这个区间上，端点的高度差不超过最大与最小高度之差；而对取得最大、最小高度的两点使用中值定理，可得上界。因此
$$
\frac{|f(t+h)-f(t)|}{h}
\le
\frac{\max_{[t,t+h]}f-\min_{[t,t+h]}f}{h}
\le
\max_{\xi\in[t,t+h]}|f'(\xi)|.
$$
由于 $f'$ 连续，左右两端在 $h\to0^+$ 时都趋于 $|f'(t)|$。中间一项按前面的面积等式趋于 $(R^2/a)\cos t$。所以
$$
|f'(t)|=\frac{R^2}{a}\cos t>0
\qquad (t\in I).
$$
连续函数 $f'$ 在区间 $I$ 上若有正值又有负值，就必须在两者之间取到零。这与上式矛盾，所以符号在整个纬带内固定。若符号为正，则 $f-(R^2/a)\sin$ 的导数恒为零；若为负，则 $f+(R^2/a)\sin$ 的导数恒为零。由中值定理，相应的差或和是常数，得到题中的两类函数。

反过来，正号的高度函数满足命题 2.2，因而满足矩形的面积要求。负号的图可由零常数的正号图先作上下反射、再作竖直平移得到。这两步都保持平面面积，所以负号也满足要求。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 图上半径为
$$
\frac{\pi R}{6}\sqrt{3+1}=\frac{\pi R}{3}.
$$
由命题 3.4，这就是所求球面距离。将图上坐标除以半径得到 $(\sqrt 3/2,-1/2)$，故 $\theta=-\pi/6$，按模 $2\pi$ 读取。由定义 3.3，$\alpha=\pi/3$。将 $p=(0,0,1)$ 与所给的 $e_1,e_2$ 代入定义 3.1 的恢复公式，得到
$$
Q=\left(\frac{3R}{4},-\frac{\sqrt 3 R}{4},\frac R2\right).
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 由定义 3.3，两点的中心角之和是 $3\pi/4+r/R$。它们在相反的射线上，按命题 3.7，恰在此和不超过 $\pi$ 时图距等于球面距离，即 $0<r\le\pi R/4$。等号的端点 $r=\pi R/4$ 对应球面上互为对跖点的两点。

当 $r=\pi R/2$ 时，图距为 $5\pi R/4$；这也是经过 $P$ 的那段大圆弧的长度。同一大圆上另一段弧经过 $P^\ast$，长度为 $2\pi R-5\pi R/4=3\pi R/4$。由命题 3.2 或命题 3.7，这段较短弧给出球面距离。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 由命题 3.2，$w_r,w_\theta$ 是两个正交的单位向量。因此两者的和与差的点积为 $1-1=0$，原夹角为 $\pi/2$。由命题 3.6，径向尺度为 $1$，横向尺度为
$$
k=\frac{\pi/6}{\sin(\pi/6)}=\frac{\pi}{3}.
$$
沿用第二章例题 2.4 的斜向点积算法。在图上的径向、横向正交单位基底中，两像向量是 $(1,k)$ 和 $(1,-k)$，各长 $\sqrt{1+k^2}$，故图上夹角的余弦为
$$
\frac{1-k^2}{1+k^2}=\frac{9-\pi^2}{9+\pi^2}.
$$
这个数为负，故图上的夹角是钝角。面积倍率为两个尺度的乘积，即 $\pi/3$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 由命题 3.2，球面片对应于 $0\le\alpha\le\beta$、方位转一整周。把面积元积分，得
$$
A_{\text{球面}}=\int_0^{2\pi}\int_0^\beta R^2\sin\alpha\,d\alpha\,d\theta
=2\pi R^2(1-\cos\beta).
$$
由命题 3.4，它的像是半径为 $R\beta$ 的闭圆盘，面积为 $A_{\text{图面}}=\pi R^2\beta^2$。两者之比为
$$
\frac{A_{\text{图面}}}{A_{\text{球面}}}
=\frac{\beta^2}{2(1-\cos\beta)}
\longrightarrow \frac{\pi^2}{4}\qquad(\beta\to\pi^-).
$$
横向尺度发散说的是单点附近的倍率，不是整片区域的面积比。由命题 3.6，算图面面积时要把局部倍率 $\alpha/\sin\alpha$ 乘以球面面积元。这里 $\sin\alpha$ 恰好约去，得到 $R^2\alpha\,d\alpha\,d\theta$，积分到 $\alpha=\pi$ 仍然有限。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 图上坐标是 $\rho(\alpha)(\cos\theta,\sin\theta)$。对 $\alpha$ 和 $\theta$ 求偏导，两个方向仍然正交，长度分别为 $\rho'(\alpha)$ 和 $\rho(\alpha)$。与命题 3.2 的球面面积元相比，保持局部面积等价于
$$
\rho(\alpha)\rho'(\alpha)=R^2\sin\alpha.
$$
左边是 $(\rho^2)'/2$。积分并用 $\rho$ 在 $0$ 处连续且 $\rho(0)=0$，得 $\rho(\alpha)^2=2R^2(1-\cos\alpha)$。由于 $\rho'>0$ 且从零起步，必须取正根：
$$
\rho(\alpha)=2R\sin(\alpha/2).
$$
它的导数是 $R\cos(\alpha/2)>0$，代回上式确实得到 $\rho\rho'=R^2\sin\alpha$，所以它满足所要求的面积条件。

对每个 $0<\alpha<\pi$，由 $\sin(\alpha/2)<\alpha/2$，图上半径 $\rho(\alpha)$ 小于命题 3.2 给出的球面距离 $R\alpha$。径向和横向尺度分别是
$$
\frac{\rho'(\alpha)}{R}=\cos(\alpha/2),\qquad
\frac{\rho(\alpha)}{R\sin\alpha}=\frac{1}{\cos(\alpha/2)}.
$$
两者乘积为 $1$，却不相等。按命题 3.6 证明中比较斜向夹角的方法，原先与径向成 $\pi/4$ 角的方向，投影后与径向所成的角的正切为两尺度之比 $1/\cos^2(\alpha/2)>1$，所以局部角度也不全保持。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 过球心的平面 $2x-y=z$ 与切平面 $z=2$ 相交，所得正是题给直线。由命题 4.3，它是对应大圆所在的唯一平面。在开半球边界 $z=0$ 上，这个平面满足 $y=2x$，再与半径为 $2$ 的球面相交，得到两个端点
$$
\frac{2}{\sqrt5}(1,2,0),\qquad -\frac{2}{\sqrt5}(1,2,0).
$$
图上点可写成 $(x,2x-2,2)$。由命题 4.2，它的原像是
$$
\frac{2(x,2x-2,2)}{\sqrt{x^2+(2x-2)^2+4}}.
$$
当 $x\to+\infty$ 时，分子与分母同除以 $x$，所得极限为 $2(1,2,0)/\sqrt5$，即第一个端点。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 令 $p=n\cdot P$、$q=n\cdot Q$，两者均为正。因 $P,Q$ 不是对跖点，$P+Q\ne0$，故
$$
U=R\frac{P+Q}{\|P+Q\|}
$$
是 $H$ 中的球面点。由命题 4.2，
$$
F(U)=\frac{R(P+Q)}{p+q}
=\frac{p}{p+q}F(P)+\frac{q}{p+q}F(Q).
$$
权重都为正，故 $F(U)$ 在线段内部。由命题 4.3 及投影的单射性，$U$ 在短弧内部。又因 $\|P\|=\|Q\|=R$，有 $(P+Q)\cdot P=(P+Q)\cdot Q$，所以 $U$ 与 $P,Q$ 的中心角相等。在这条短弧上，这意味着到两端的弧长相等，因而 $U=M$。上式即为所求的加权平均。

因 $F(P)\ne F(Q)$，这个加权平均是线段中点，当且仅当两个权重都为 $1/2$，即 $p=q$。而 $n\cdot P=R\cos c(P)$，余弦在 $[0,\pi/2)$ 上严格递减，所以这等价于 $P,Q$ 到 $C$ 的中心角相等。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 由命题 4.8，在中心角为 $c$ 的点，各方向中最大的局部长度比例是径向的 $\sec^2 c$：任意方向的比例平方是 $\sec^4 c$ 和 $\sec^2 c$ 以 $\cos^2\beta$ 和 $\sin^2\beta$ 为权重的平均。在 $c=0$ 处最大值也是 $\sec^2 0=1$。局部面积比例为 $\sec^3 c$。这两个上界都随 $c$ 增大，所以球冠的两项要求等价于
$$
\sec a\le\sqrt2,\qquad \sec a\le (5/2)^{1/3}.
$$
由于 $5/2<2\sqrt2$，第二项更严格。最大的中心角与对应的图上半径为
$$
a=\arccos\bigl((2/5)^{1/3}\bigr),\qquad
R\tan a=R\sqrt{(5/2)^{2/3}-1}.
$$
半径公式用的是命题 4.2；所有方位均被覆盖，且 $R\tan c$ 随 $c$ 从零增加到这个值，所以像是闭圆盘。若再扩大球冠，边缘的面积比例就会超过 $5/2$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 令 $w=C+d e_1$，$D=\|w\|=\sqrt{R^2+d^2}$。因 $w\perp e_2$，命题 4.2 的逆公式给出
$$
F^{-1}(X(s))
=R\frac{w+s e_2}{\sqrt{D^2+s^2}}
=R\left(\cos t\,\frac{w}{D}+\sin t\,e_2\right),
\qquad t=\arctan(s/D).
$$
$w/D$ 和 $e_2$ 是该大圆所在平面的一组正交单位向量，故 $t$ 是圆内的角参数。它随 $s$ 增大而增大，且始终在 $(-\pi/2,\pi/2)$ 内。由命题 4.3，线段对应两原像间的短弧；这段弧的长度为
$$
R\left(\arctan(b/D)-\arctan(a/D)\right).
$$
当 $a\to-\infty$、$b\to+\infty$ 时，两个角分别趋于 $-\pi/2$ 和 $\pi/2$，弧长趋于 $\pi R$。距离 $d$ 改变的是直线上位置与圆内角度的对应关系，并不改变整条直线对应一个开半圆的事实。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 把新画法记作 $G$。在切平面内取正交单位方向 $e_1,e_2$。对任意 $d>0$，考察原图上的直线 $X_y=C+d e_1+y e_2$，$y\in\mathbb R$。由命题 4.3，点 $P_y=F^{-1}(X_y)$ 都在同一个开半圆内，因此它们在新图上也都落在同一条直线上。

令 $r_y=\sqrt{d^2+y^2}$，并对 $r>0$ 定义
$$
h(r)=\frac{f(\arctan(r/R))}{r}.
$$
由命题 4.2，$P_y$ 的中心角为 $\arctan(r_y/R)$，其单位方向 $u$ 为 $(d e_1+y e_2)/r_y$。于是
$$
G(P_y)=C+h(r_y)(d e_1+y e_2).
$$
对 $y>0$，$G(P_y)$ 与 $G(P_{-y})$ 具有相同的 $e_1$ 坐标 $d h(r_y)$，而 $e_2$ 坐标不同，因为 $h(r_y)>0$。所以通过它们的直线平行于 $e_2$。这条直线还通过 $G(P_0)$，故 $d h(r_y)=d h(d)$。随 $y$ 取遍非负实数，$r_y$ 取遍 $[d,\infty)$，所以 $h(r)=h(d)$ 对所有 $r\ge d$ 成立。由于 $d>0$ 任意，任取两个正半径，以较小者为 $d$ 即可比较，故 $h$ 是正的常数。

取 $r=R\tan c$，得到 $f(c)=K\tan c$，其中 $K=Rh(r)>0$；在 $c=0$ 时也符合题设。反过来，如果 $f(c)=K\tan c$，则 $G(P)=C+(K/R)(F(P)-C)$。这只是在切平面内以 $C$ 为中心，对原图作统一缩放，直线仍是直线，因此满足条件。最后，$c\uparrow\pi/2$ 时 $K\tan c\to+\infty$，图上半径不可能有有限的边界极限。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 在标准的展开 Mercator 图上取射向东北的一整条直线，规定 $\tilde\lambda=M(\varphi)+\lambda_0$。由命题 5.4，它的球面反像是方位角为 $\pi/4$ 的恒方位线，随展开经度变化可以取到每个非极点纬度。若每一段在待定图上也画成直线，因其横坐标 $x=aM(\varphi)$ 严格递增，重叠的各段必在同一条非竖直直线上。于是 $f(\varphi)$ 是 $M(\varphi)$ 的仿射函数。由 $f(0)=0$ 去掉常数项，由 $f'>0$ 得到
$$
f(\varphi)=b\,M(\varphi),\qquad b>0.
$$
反过来，这些图都由标准 Mercator 图作纵向伸缩 $b/a$ 得到。非零伸缩把每一条直线都送到直线，所以任意恒方位线仍画直。而 $\pi/4$ 航线的切向横、纵增量现在之比为 $a/b$；图上相对向上的顺时针角为 $\arctan(a/b)$。它等于真实方位 $\pi/4$ 当且仅当 $b=a$。画直只要求保住一条线的方向不变，不要求保住这条线的方向角数值。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 令 $c=a/R$、$s=\sec\beta>1$。由第 5.5 节，尺度 $k$ 的取值区间为 $[c,sc]$，端点分别在赤道和纬带边缘达到。与练习 2.4 不同，这次要限制的是相对于 $1$ 的双向偏差，而不是单纯压低最大的尺度。区间内的数离 $1$ 最远时必在一个端点，所以最大误差为
$$
\mathcal D(c)=\max\{|c-1|,\ |sc-1|\}.
$$
取 $c_*=2/(1+s)$，则 $1-c_*=sc_*-1=(s-1)/(s+1)$，两端误差相等。若 $c<c_*$，赤道误差 $1-c$ 严格大于 $1-c_*$；若 $c>c_*$，边缘误差 $sc-1$ 严格大于 $sc_*-1$。因此唯一最优选择和最小误差分别为
$$
a=\frac{2R}{1+\sec\beta},
\qquad
\frac{\sec\beta-1}{\sec\beta+1}.
$$

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 记
$$
D_m=\lambda_2-\lambda_1+2\pi m,\qquad
U=M(\varphi_2)-M(\varphi_1)>0,
$$
其中 $M$ 见命题 5.2。展开图中两端点的坐标差是 $(aD_m,aU)$。由命题 5.4，连两点的线段反解后就是所求航线。反过来，恒方位段的像必须沿固定方向走在同一条直线上，所以这两个展开端点唯一确定航迹，不计走速。由于纵向增量为正，可以把方位角取在 $(-\pi/2,\pi/2)$ 内：
$$
A_m=\arctan(D_m/U).
$$

按定义 5.3，球面单位速度的向北分量是 $\cos A_m$。由 5.1 的球面度量，向北的有符号弧长增量是 $R\,d\varphi$，故 $R\,d\varphi=\cos A_m\,ds$。积分得到
$$
L_m=\frac{R(\varphi_2-\varphi_1)}{\cos A_m}
=R(\varphi_2-\varphi_1)\sqrt{1+(D_m/U)^2}.
$$
因此取使 $|D_m|$ 最小的整数 $m$。等价地，把经差折到 $[-\pi,\pi]$ 中。若经差不与 $\pi$ 模 $2\pi$ 同余，这个取法唯一；若同余，则 $D_m=\pi$ 和 $D_m=-\pi$ 的两条航线并列最短。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 由 5.1 的球面参数式，给定的平面条件等价于
$$
\tan\varphi=\frac32\cos\lambda.
$$
所取经度范围内 $\cos\lambda>0$，故这段弧全在 $X>0$ 的开半球内。按 4.1 的球心投射法，沿球心到 $(X,Y,Z)$ 的射线乘 $R/X$，便到达切平面 $X=R$。像点为
$$
\left(R,\ R\tan\lambda,\ \frac{3R}{2}\right).
$$
因此像是切平面内 $Z=3R/2$、$-\sqrt3 R\le Y\le\sqrt3 R$ 的整条线段，与 4.2 的大圆画直结论一致。

在 Mercator 图上，两端经度为 $\pm\pi/3$，此时 $\tan\varphi=3/4$，$\sec\varphi=5/4$。由命题 5.2，两端像点有不同的横坐标，却都有纵坐标 $a\log 2$。在经度 $0$ 处，$\tan\varphi=3/2$，纬度比两端大；因 $M$ 严格递增，这个像点的纵坐标严格大于 $a\log 2$。它不在两端像点确定的横线上，故三个像点不共线。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 由命题 5.4，方位角为 $\pi/4$ 时，展开图的横、纵增量相等。两坐标从零出发，因而 $\tilde\lambda=M(\varphi)$。由命题 5.2 的反解，射线上每个有限的 $\tilde\lambda\ge0$ 都对应一个 $\varphi<\pi/2$；反过来，当 $\varphi\to\pi/2$ 时，$M(\varphi)\to+\infty$。球面点趋向北极，但展开经度每增加 $2\pi$ 就绕一圈，故圈数无界。

按定义 5.3 和 5.1 的球面度量，
$$
R\,d\varphi=\cos(\pi/4)\,ds.
$$
所以从赤道到纬度 $\varphi$ 的球面长度为 $\sqrt2 R\varphi$，总长度的极限为 $\pi R/\sqrt2$。完成 $n$ 圈时，纬度 $\varphi_n$ 满足 $M(\varphi_n)=2\pi n$，于是
$$
\frac{\pi}{2}-\varphi_n
=\pi-2\arctan(e^{2\pi n})
=2\arctan(e^{-2\pi n}).
$$
剩余路程为 $\sqrt2 R(\pi/2-\varphi_n)=2\sqrt2 R\arctan(e^{-2\pi n})$。这个长度是到极限点的路程，并不意味着极点处还能定义同一个方位角。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 把 $a,b$ 记为主尺度。因 $\det A=1$，有 $ab=1$。又有
$$
A^\mathsf TA=\begin{pmatrix}1&s\\s&1+s^2\end{pmatrix},
\qquad a^2+b^2=2+s^2.
$$
所以 $(a+b)^2=4+s^2$、$(a-b)^2=s^2$，取非负根得
$$
a=\frac{\sqrt{4+s^2}+|s|}{2},\qquad
b=\frac{\sqrt{4+s^2}-|s|}{2}.
$$
局部面积倍率为 $1$，而定理 6.3 给最大角变形
$$
2\arcsin\frac{|s|}{\sqrt{4+s^2}}.
$$
若 $s\ne0$，$A^\mathsf TA$ 将每个坐标方向送到不与它共线的向量，故这两个方向都不是其特征方向。也可直接看到，原两个轴方向在投影后变成 $(1,0)$、$(s,1)$，已不正交，不可能同为一对主方向。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 投影经度的单位速度为 $(R\cos\phi_0,0)$，纬度的单位速度为 $(0,R\cos\phi/\cos\phi_0)$；用实地的单位长度 $R\cos\phi$、$R$ 归一化，得到
$$
k_E=q=\frac{\cos\phi_0}{\cos\phi},\qquad
k_N=1/q.
$$
主尺度是这两个正数按大小排列，面积倍率恒为 $1$。所以
$$
\Omega=2\arcsin\frac{|q-1/q|}{q+1/q}
=2\arcsin\frac{|q^2-1|}{q^2+1}.
$$
在 $(-\pi/2,\pi/2)$ 上，$q=1$ 恰当且仅当 $\phi=\pm\phi_0$（$\phi_0=0$ 时两者是同一条纬线）。其他纬度仍有正交的经纬网，只是它们的长度倍率不相等；斜方向的角度可以改变。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 球面上沿径向转过 $dc$ 的实地长度为 $R\,dc$，而图上半径的微分为 $R\cos c\,dc$，故径向尺度为 $\cos c$。沿横向，实地和图上共享角度 $d\theta$；二者的半径因子都为 $R\sin c$，故横向尺度为 $1$。这两个方向及其像均垂直，因此面积倍率为 $\cos c$，最大角变形为
$$
2\arcsin\frac{1-\cos c}{1+\cos c}.
$$
从中心向边界走时，径向尺度和面积倍率都从 $1$ 降到 $0$ 的极限，横向长度比仍为 $1$，所以椭圆在径向逐渐压扁；最大角变形从零增大到 $\pi$ 的极限。边界处的微分已退化，不应把这个极限误称为一个可逆微分在边界上的角变形。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 源球面的极坐标线元为 $R^2(dc^2+\sin^2c\,d\theta^2)$，图面极坐标线元为 $d\rho^2+\rho^2d\theta^2$。两方向在前后都垂直，故尺度分别为
$$
k_r=|\rho'(c)|/R,\qquad k_\theta=\rho(c)/(R\sin c).
$$
对 $\rho=2R\tan(c/2)$，利用 $\sin c=2\sin(c/2)\cos(c/2)$，两尺度均为 $\sec^2(c/2)$。所以这张图保角，面积倍率为 $\sec^4(c/2)$。对 $\rho=2R\sin(c/2)$，两尺度分别为 $\cos(c/2)$ 与 $\sec(c/2)$，乘积为一，所以正积，但角变形为
$$
2\arcsin\frac{1-\cos^2(c/2)}{1+\cos^2(c/2)} .
$$
这些计算是在 $0<c<\pi$ 上进行的，避开了极坐标在中心的退化以及对跖点的方位不唯一。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 对任意 $v$，
$$
b_2b_1\|v\|\le b_2\|A_1v\|\le\|A_2A_1v\|
\le a_2\|A_1v\|\le a_2a_1\|v\|.
$$
在单位圆上取最小、最大读数，得复合的最小尺度至少是 $b_2b_1$、最大尺度至多是 $a_2a_1$，故轴比不超过所写乘积。由行列式乘法，面积倍率 $|\det(A_2A_1)|=|\det A_2|\,|\det A_1|$。

取 $s>1$，令 $A_1=\operatorname{diag}(s,s^{-1})$、$A_2=\operatorname{diag}(s^{-1},s)$。两个轴比均为 $s^2$，上界为 $s^4$，但复合恒等，实际轴比为 $1$。因此只凭各一步的最大变形不能判断总变形，不同的主方向可能正好抵消。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 写 $u=\rho(\phi_0)-y$，则 $u+ix=\rho e^{i\theta}$，所以 $\rho=\sqrt{u^2+x^2}>0$。取其落在 $(-n\pi,n\pi)$ 的唯一辐角 $\theta$，再令 $\lambda=\lambda_0+\theta/n$。若不固定辐角分支，读出的 $\theta$ 可以加上任意 $2\pi$ 的整数倍，不能由这个读数判定经度位于原图幅内何处。

对 Lambert 图，式 (7.3) 给
$$
t=t_1\left(\frac{R\cos\phi_1}{n\rho}\right)^{1/n},\qquad
\phi=2\arctan t-\pi/2 .
$$
对 Albers 图，平方并移项得
$$
\phi=\arcsin\!\left(\frac{C-(n\rho/R)^2}{2n}\right).
$$
在所取图幅中纬度严格介于两极之间，这些反函数取通常的单值分支；由于题设该点本在图像内，算出的纬度必在原图幅的值域中。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 记 $s_*=\sin\phi_*$、$t_*=t(\phi_*)$。Lambert 的参数介于两标准纬线的正弦之间，所以随它们合一趋于 $s_*$；Albers 的参数本就是二者的平均，同样趋于 $s_*$。由于 $s_*>0$，可直接在半径公式取极限：
$$
\rho_L(\phi)=\frac{R\cos\phi_*}{s_*}\left(\frac{t_*}{t(\phi)}\right)^{s_*},
\qquad
\rho_A(\phi)=\frac R{s_*}\sqrt{1+s_*^2-2s_*\sin\phi}.
$$
Lambert 的共同尺度在 $\phi_*$ 为 $1$，且其对数导数是 $(\sin\phi-s_*)/\cos\phi$，所以在 $\phi_*$ 为零。Albers 的公式给
$$
k_E^2-1=\frac{(\sin\phi-s_*)^2}{1-\sin^2\phi}.
$$
因此在 $\phi_*$ 处 $k_E=1$，由等积也有 $k_N=1$；上式右边有二阶零点，故 $k_E$ 的导数在该处亦为零。这说明两条过尺度一的交点合成一条标准纬线时，尺度函数在该处与水平线相切。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 区域投影后是圆心角为 $n\Delta\lambda$、外半径 $\rho(u)$、内半径 $\rho(v)$ 的环形扇区。Albers 图的面积由 (7.4) 为
$$
\frac{n\Delta\lambda}{2}\bigl(\rho(u)^2-\rho(v)^2\bigr)
=R^2\Delta\lambda(\sin v-\sin u).
$$
球面的面积元为 $R^2\cos\phi\,d\lambda\,d\phi$，直接积分也给这一值。若 $u,v$ 都在 Lambert 的两条标准纬线之间，则每处的共同尺度 $k(\phi)<1$，面积倍率 $k(\phi)^2<1$，且区域有正面积。把这个倍率对球面区域积分，所得图面面积严格小于原面积。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 在两条标准纬线之间有 $k_E<1<k_N$，记 $K=k_E^2$，则长、短轴之比是 $1/K$。第六章给
$$
\sin(\Omega/2)=\frac{1-K}{1+K},
$$
它随 $K$ 严格减少，故最大角变形出现在 $K$ 最小处。令 $s=\sin\phi$，则
$$
K=\frac{C-2ns}{1-s^2},\qquad
\frac{dK}{ds}=\frac{2(Cs-n(1+s^2))}{(1-s^2)^2}.
$$
$C>2n>0$，所以 $ns^2-Cs+n=0$ 有两个正实根，乘积为一；唯一在 $(0,1)$ 的根为
$$
s_*=\frac{C-\sqrt{C^2-4n^2}}{2n}.
$$
由于两个端点的 $K$ 都是 $1$ 而内部严格小于 $1$，最小值在内部达到；上式的唯一临界点必是该点。在该点用 $Cs_*=n(1+s_*^2)$ 化简，有 $K_{\min}=n/s_*$，也就是 $(C+\sqrt{C^2-4n^2})/2$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 对 Lambert，设 $\gamma=\cos\phi_1\,t_1^n$，因 $0<n<\sin\phi_2$，有 $n\to0$、$\gamma\to1$。半径为 $(R\gamma/n)t(\phi)^{-n}$，且 $\rho(0)=R\gamma/n$。因此
$$
x=R\gamma\,t(\phi)^{-n}\frac{\sin(n\lambda)}n,\qquad
y=R\gamma\left(\frac{1-t(\phi)^{-n}}n+
t(\phi)^{-n}\frac{1-\cos(n\lambda)}n\right).
$$
在固定紧图幅上 $\lambda$ 和 $\log t(\phi)$ 有界，故 $\sin(n\lambda)/n\to\lambda$、$(1-t^{-n})/n\to\log t$、$(1-\cos(n\lambda))/n\to0$、$t^{-n}\to1$ 都是一致收敛。所得为 $(R\lambda,R\log t)$。

对 Albers，$n\to0$ 且 $C\to1$。写 $s=\sin\phi$，则
$$
\begin{aligned}
x&=R\sqrt{C-2ns}\,\frac{\sin(n\lambda)}n,\\
y&=\frac{2Rs}{\sqrt C+\sqrt{C-2ns}}
+R\sqrt{C-2ns}\,\frac{1-\cos(n\lambda)}n .
\end{aligned}
$$
纵坐标第一项是将 $\rho(0)-\rho(\phi)$ 的平方根之差有理化所得。两根号一致趋于 $1$，第二项一致趋于零，而横坐标一致趋于 $R\lambda$。所以极限为 $(R\lambda,R\sin\phi)$。两个无穷大的半径直接相减容易遮蔽极限；先写成上述差商，圆柱图的两种纬向读数就显现出来。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 当 $\varphi=0$，有 $(X,Y,Z)=(\sqrt3/2,1/2,0)$，故
$$
(x/R,y/R)=\left(\tfrac12\log3,0\right),\qquad k=2/\sqrt3.
$$
当 $\varphi=\pi/6$，有 $(X,Y,Z)=(3/4,\sqrt3/4,1/2)$。因此
$$
(x/R,y/R)=\left(\operatorname{arctanh}(\sqrt3/4),\,\arctan(2/3)\right),
\qquad
k=\frac4{\sqrt{13}}.
$$
由命题 8.1，两点到中央大圆的距离分别为 $R\arcsin(1/2)$、$R\arcsin(\sqrt3/4)$。因 $1/2>\sqrt3/4$，赤道上的点更远，其尺度 $2/\sqrt3$ 也更大。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 式 (8.4) 先给出 $Y=3/5$，以及 $\operatorname{sech}\xi=\sqrt{1-Y^2}=4/5$。所以
$$
(X,Y,Z)=\left(\frac{2\sqrt3}{5},\frac35,\frac25\right).
$$
原纬度 $\varphi=\arcsin(2/5)$，而原经差
$$
\delta=\operatorname{atan2}(Y,X)=\arctan\left(\frac3{2\sqrt3}\right)
=\arctan(\sqrt3/2).
$$
经差取 $(-\pi/2,\pi/2)$，因为 $X>0$。核对时，正向横坐标用 $Y=3/5$，纵坐标用 $Z/X=1/\sqrt3$，反正切正是 $\pi/6$，恢复题给的两个读数。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 由两项独立条件，$|\cos\varphi|\le1/2$、$|\sin\delta|\le1/2$，所以 $|Y|\le1/4$，即
$$
1\le k/k_0\le\frac4{\sqrt{15}}.
$$
$\delta=0$、$\varphi=\pi/3$ 给下界；$\delta=\pi/6$、$\varphi=\pi/3$ 给上界，两点都在开半球里。不限制纬度时可在赤道取到 $|Y|=1/2$，上界为 $2/\sqrt3$，严格较大。添加纬度限制移走了对于同一经差、实际离中央大圆最远的赤道点。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 固定 $\varphi$ 时，$Z$ 不变，且 $\partial_\delta Y=\cos\varphi\cos\delta$、$\partial_\delta X=-\cos\varphi\sin\delta$。令 $\partial_\delta$ 表示原纬线朝东增加经差的切向，单位化只会乘正数，不改像方向。对 (8.2) 求导，
$$
\frac{\partial x}{\partial\delta}
=\frac{k_0R\cos\varphi\cos\delta}{1-Y^2}>0,\qquad
\frac{\partial y}{\partial\delta}
=\frac{k_0R\sin\varphi\cos\varphi\sin\delta}{X^2+Z^2}.
$$
这里 $X^2+Z^2=1-Y^2$，所以有符号图面角为 $\arctan(\sin\varphi\tan\delta)$。到中央经线时 $\delta=0$，任何原纬线都在该点水平；若原纬线非赤道且 $\delta\ne0$，则有符号角不为零。赤道在整个图幅里是水平的。保角条件仍成立，但原纬切向可以相对图面横轴转动。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 用新经纬的面积元 $R^2\cos v\,du\,dv$，球面面积为
$$
A=R^2(u_2-u_1)\bigl(\sin(\pi/6)-\sin0\bigr)=\tfrac12R^2(u_2-u_1).
$$
图中是一个矩形，纵向高度为 $R(u_2-u_1)$，横向宽度为 $R\operatorname{arctanh}(1/2)=R(\log3)/2$，面积之比为 $\log3$。也可将局部面积倍率 $\sec^2 v$ 乘到球面面积元后积分：要积的是 $R^2\sec v\,du\,dv$，得到同一个面积。中央线仅在 $v=0$ 这一条线的面积倍率取 $1$；内部的倍率都大于 $1$，不能以这一条线的读数代替区域计算。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 从参数式知 $Z/\rho=(1-e^2)\tan\varphi=(b^2/a^2)\tan\varphi$，而 $Z/\rho$ 就是地心纬度的正切。因为 $a>b>0$，乘的常数严格小于 $1$。在正纬度半区由正切严格增加，便得 $0<\theta<\varphi$。本例 $\tan\varphi=1$，所以 $\tan\theta=16/25$，并非 $1$。取法线的角才是 $\pi/4$；椭球上这个法线不沿从地心出发的连线。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** $e^2=9/25$，赤道上 $W=1$，故 $N=5,\ M=5(1-9/25)=16/5$。球面纬向函数 $y=5\operatorname{arctanh}(\sin\varphi)$ 在赤道导数为 $5$。分别除以实地单位长度，得 $k_E=5/N=1$、$k_N=5/M=25/16$。两个尺度不同，因而不保角。

椭球公式的导数在赤道应为 $5(1-e^2)=16/5$。此时 $k_E$ 仍为 $1$，而 $k_N=(16/5)/M=1$，所以赤道是真尺度纬线。改公式只改变了南北纬向读数，东西横坐标并未改变。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 当 $\varphi_0=\pi/6$，$W^2=1-(9/25)(1/4)=91/100$，故
$$
c=N(\varphi_0)\cos\varphi_0=\frac{50}{\sqrt{91}}\frac{\sqrt3}{2}
=\frac{25\sqrt3}{\sqrt{91}}.
$$
赤道处尺度是 $c/N(0)=5\sqrt3/\sqrt{91}<1$。在 $\varphi=-\pi/6$ 时，$N$ 和 $\cos\varphi$ 都与 $+\pi/6$ 处相同，所以两个方向的尺度仍同为 $1$。选择的是一项公共尺度参数，而纵向尺度关于赤道对称；一次指定正纬度就自动兼顾它的对称纬度。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 按式 (9.2) 积分，先读出经差 $L$，再以 $u=\sin\varphi$ 换元：
$$
A=L\int_{-\varphi_0}^{\varphi_0} MN\cos\varphi\,d\varphi
=2La^2 S(\sin\varphi_0),
$$
使用了 $S$ 为奇函数。图面宽为 $cL$，高为 $(a^2/c)[S(\sin\varphi_0)-S(-\sin\varphi_0)]$，相乘恰好是同一个数。$c$ 只重新分配宽与高，不改变其乘积。$e=0$ 时 $S(u)=u$，再取 $\varphi_0=\pi/6$，面积为 $2L a^2(1/2)=La^2$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 当 $e>0$，被积函数 $(1-e^2)/(1-e^2t^2)^2$ 在 $0\le t\le1$ 上严格增加。因此对 $0<u<1$，它在 $[0,u]$ 上的平均值 $S(u)/u$ 小于在 $[u,1]$ 上的平均值，进而小于整体平均值 $S(1)$。所以 $S(u)/S(1)<u$。取 $u=\sin\varphi$，由式 (9.6) 得 $\sin\beta<\sin\varphi$，两角均在 $[0,\pi/2]$ 内，故 $\beta<\varphi$。

按等积球计算全经度纬带，其面积是 $2\pi R_A^2(1/2-1/4)=\pi R_A^2/2$。除以总面积 $4\pi R_A^2$，比例为 $1/8$。这里使用的是 $\sin\beta$ 的跨度，不是原大地纬差或原大地纬度的正弦跨度。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $r=Rc$，因此 $k_r=1$。另一尺度 $k_\theta=c/\sin c=(\pi/3)/(\sqrt3/2)=2\pi/(3\sqrt3)$。面积倍数是二者乘积，恰为后一尺度，所以在这个位置的保距只是径向保距。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 球冠面积是 $\int_0^{2\pi}\int_0^cR^2\sin s\,ds\,d\theta=2\pi R^2(1-\cos c)$。要求等于像圆盘的面积 $\pi r(c)^2$，便得 $r(c)=\sqrt{2R^2(1-\cos c)}=2R\sin(c/2)$。当 $c=\pi/3$，半径为 $R$，面积为 $\pi R^2$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 球极半径 $2R\tan(\pi/4)=2R$，两尺度都是 $\sec^2(\pi/4)=2$，所以轴比是 $1$。等积图的对应半径 $2R\sin(\pi/4)=\sqrt2R$，两尺度为 $1/\sqrt2$ 与 $\sqrt2$，轴比为 $2$。前者保小圆的形状而放大其尺度；后者保面积却不保小圆圆形。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 保角微分方程仍是 $r'/r=1/\sin c$，所以 $r=C\tan(c/2)$。约定 $r/(Rc)\to\gamma$ 得 $C=2\gamma R$。共同长度尺度为 $\gamma\sec^2(c/2)$，面积倍数为 $\gamma^2\sec^4(c/2)$；中心处的面积倍数因此是 $\gamma^2$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 取沿 $\theta=0$ 和 $\theta=\pi/2$ 的两列球点，令 $c\uparrow\pi$，它们在球面都趋于同一个对跖点。由 $r(c)\to2R$，两列像点却分别趋于 $(2R,0)$ 与 $(0,2R)$。连续延拓要求两个极限相同，故不能把那个球面点加成一个平面点。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $|u|^2=2$，代入逆式得 $P=R(2/3,2/3,-1/3)$。南图坐标由 $v=u/2=(1/2,1/2)$。它的平方范数为 $1/2$，故南图逆式的水平分量为 $R(1,1)/(3/2)=(2R/3,2R/3)$，第三分量为 $-R(1-1/2)/(3/2)=-R/3$，与北图恢复一致。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 在球冠公式中代 $a=2$，面积为 $4\pi R^2\cdot4/5=16\pi R^2/5$。除以总面积 $4\pi R^2$，盘内比例为 $4/5$，盘外为 $1/5$。被图排除的南极只是一个零面积点，不影响比例。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** $n=(1,0,0),b=1/2$，公式给圆心 $(2,0)$、半径 $\sqrt3$。也可从 $2u_1/(1+|u|^2)=1/2$ 直接得 $|u|^2-4u_1+1=0$，即 $(u_1-2)^2+u_2^2=3$，相同。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 由于 $X/R=2u_1/(1+|u|^2)$，$X=0$ 的像为直线 $u_1=0$，其原圆包含南极。赤道由 $Z=0$ 给 $1-|u|^2=0$，所以像是单位圆，南极不在原赤道上。它们都是大圆，说明「是大圆」不是球极图画直线的充分条件。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 北极居中时 $\cos c=Z/R=-1/2$，故 $c=2\pi/3$，尺度 $\sec^2(\pi/3)=4$。南极居中时角距是 $\pi-c=\pi/3$，尺度 $\sec^2(\pi/6)=4/3$。两者局部都保角，但南图只放大 $4/3$ 而非 $4$。按半球分图选择较小角距，所有点都不超过该图的半球边界，因而尺度可以统一控制在 $2$ 以内。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $\lambda\sin\phi=(\pi/2)(1/2)=\pi/4$，微分矩阵为 $\begin{pmatrix}1&-\pi/4\\0&1\end{pmatrix}$。两主尺度是 $\sqrt{1+\pi^2/64}+\pi/8$ 和 $\sqrt{1+\pi^2/64}-\pi/8$。乘积为 $(1+\pi^2/64)-\pi^2/64=1$，也可直接看微分行列式为一。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 正弦图在该纬度的水平宽度为 $2\pi R\cos\phi$，相邻纬线的竖直距离是 $dy=R\,d\phi$，故总面积是
$$
\int_{\phi_1}^{\phi_2}(2\pi R\cos\phi)R\,d\phi
=2\pi R^2(\sin\phi_2-\sin\phi_1).
$$
球面上同一纬向小带，用纬圈真实周长 $2\pi R\cos\phi$ 乘纬向宽度 $R\,d\phi$ 后积分，得到相同值。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 中心时 $\theta=\phi=\lambda=0$。纬线向尺度 $k_\parallel=2\sqrt2/\pi$；从面积方程 $4\cos^2\theta\,\theta'=\pi\cos\phi$ 得 $\theta'(0)=\pi/4$，所以经线向尺度是 $\sqrt2(\pi/4)=\pi/(2\sqrt2)$。两者互逆但不相等，故单位小圆在中心的一阶像也不是圆。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 图上纬线宽度是 $2A\cos\theta$，近极点与 $\delta\sim(3\pi/8)^{1/3}\varepsilon^{2/3}$ 成比例，所以极距减半后宽度约乘 $2^{-2/3}$。球上纬圈的长度 $2\pi R\cos\phi\sim2\pi R\varepsilon$ 则约乘 $1/2$，因此图上相对球上纬圈的尺度约乘 $2^{1/3}$。绝对宽度缩短、相对比例增大，两者同时发生。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 令 $t$ 为椭圆的纬向参数，截面宽度为 $2A\cos t$、竖直微元 $dy=B\cos t\,dt$，所以面积为
$$
2AB\int_0^\theta\cos^2 t\,dt
=AB\left(\theta+\tfrac12\sin2\theta\right)
=2\pi R^2\sin\phi.
$$
最后一步使用 $AB=4R^2$ 和换纬式。这正是球面从赤道到 $\phi$ 的整条纬带面积。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $\phi=0,\lambda/2=\pi/4$，故 $y=0$、$x=2R/\sqrt{1+\sqrt2/2}$。此时 $x^2/(8R^2)=1-\sqrt2/2\in(0,1)$，点在内部。因为先把经度减半才作方位图，面向图心的余弦 $C=\sqrt2/2$，角距应为 $\pi/4$，并非原坐标中的 $\pi/2$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** $x=0,y=R$ 时 $Z=\sqrt3/2$，所以 $(C,U,V)=(1/2,0,\sqrt3/2)$，反得 $\lambda=0,\phi=\pi/3$。当 $x=\pm2\sqrt2R,y=0$ 时，$Z=1/\sqrt2$，$(C,U,V)=(0,\pm1,0)$，从内部靠近时经度趋于 $\pm\pi$，纬度为零。这是原球面同一条拼接经线上的同一点，因从两个方向切开而在纸的相反端各出现一次。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 经度减半后得到面积 $2\pi R^2$ 的半球；等积方位图仍给盘面积 $2\pi R^2$（半径 $\sqrt2R$）。水平伸长一倍再乘二，椭圆总面积 $4\pi R^2$。拼接经线在球面是面积零的一维集合，左右副本在椭圆也是面积零的边界；复制这条线并未复制它任何具有正面积的邻域，所以没有额外需要扣减的面积。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 中心附近 $\sin(\lambda/2)=\lambda/2+o(|\lambda|)$，$\sin\phi=\phi+o(|\phi|)$，分母趋于 $\sqrt2$，其乘在已是一阶小量的分子上不改变一阶项。故 $x=R\lambda+o(\sqrt{\lambda^2+\phi^2})$、$y=R\phi+o(\sqrt{\lambda^2+\phi^2})$；球面的中心单位标架恰以 $R\,d\lambda,R\,d\phi$ 测长，微分是单位矩阵。Mollweide 的两尺度从练习 12.3 为 $2\sqrt2/\pi$ 与 $\pi/(2\sqrt2)$，乘积同为一却不相等，所以它在该点不保角。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** $\sin\phi=1/2$、$\cos\phi=\sqrt3/2$。在中央经线，$y=(\sqrt2/2)R/\sqrt{1+\sqrt3/2}=R/\sqrt{2+\sqrt3}$，约为 $0.518R$；靠近左右拼接线时 $\cos(\lambda/2)\to0$，$y\to R/\sqrt2\approx0.707R$。这条北纬线在中间较低、两端向北弯起；南半球的对应纬线则反向弯曲。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1 解。** 将起点经度记成 $175^\circ$，终点任选 $-170^\circ+360^\circ k$，经差是 $-345^\circ+360^\circ k$。最小绝对值在 $k=1$ 得 $15^\circ=\pi/12$；它朝东，而相邻朝西路线 $k=0$ 的经差为 $-23\pi/12$。球面单位半径给 $\Delta m=\pi/6$，且 $\Delta\psi=\operatorname{arctanh}(1/2)=\log\sqrt3$。故朝东的路线长度为
$$
\frac{\pi}{6}\sqrt{1+\left(\frac{\pi}{12\log\sqrt3}\right)^2}.
$$
相邻朝西路线只把根内的经差绝对值改成 $23\pi/12$，其余量不变，因此严格较长。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2 解。** 设 $\varphi(t)=\varphi_1+t\Delta\varphi$，并写 $w(t)=(M/G)(\varphi(t))>0$。于是 $\overline G=\int_0^1G(\varphi(t))w(t)\,dt/\int_0^1 w(t)\,dt$。用纬度段上的最小、最大值分别替代分子的 $G$ 即得两侧界；即使 $\Delta\varphi<0$，参数 $t$ 积分也保持正权。让 $\varphi_2\to\varphi_1$，连续性令上下界同时趋于 $G(\varphi_1)$；因 $\Delta\psi\to0$，(14.3) 趋于 $G(\varphi_1)|\Delta\lambda_k|$。若展开经差为零而纬度不同，(14.2) 直接给 $L=|\Delta m|$，是子午弧长；纬度也相同则取常值路径。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3 解。** 两个最近经差是 $+\pi,-\pi$，所以东西皆沿纬圈走半周，长度同为 $\pi R\cos(\pi/6)=\pi R\sqrt3/2$。两个单位位置向量的点积为 $\sin^2(\pi/6)-\cos^2(\pi/6)=-1/2$，球面距离为 $2\pi R/3$，严格短于纬线弧。其中的短大圆弧经北极，两端各距北极 $\pi R/3$。对跖点的纬度必互为相反数，这两个点却都在北纬 $30^\circ$，因此只是经差半圈，并非球面上的对跖。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4 解。** 当方向固定且向北，$|\Delta\widetilde\lambda|=|\tan A|\,\Delta\psi$；每绕一整圈便增加 $\Delta\psi=2\pi/|\tan A|$。设 $\psi(\pi/2-h)=\log(2/h)+C_e+\epsilon(h)$，其中 $\epsilon(h)\to0$。代入相邻位置相减得
$$
\frac{2\pi}{|\tan A|}=\log(h_n/h_{n+1})+\epsilon(h_{n+1})-\epsilon(h_n).
$$
因 $h_n,h_{n+1}\to0$，故 $h_{n+1}/h_n\to\exp(-2\pi/|\tan A|)$。由 (14.4) 剩余长度与 $h$ 之比趋于正的同一常数，连续两次剩余长度之比也趋于这个值。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5 解。** 两端单位向量之和正比于 $(\cos\varphi\cos\theta,0,\sin\varphi)$；它在短弧上且与两端角距相同，所以方向给出中点。因为 $\cos\varphi\cos\theta>0$，中点经度为零且 $\tan\varphi_{\rm mid}=\tan\varphi/\cos\theta>\tan\varphi$。点积是 $\sin^2\varphi+\cos^2\varphi\cos(2\theta)$，因此中央角 $\gamma$ 满足 $\sin(\gamma/2)=\cos\varphi\sin\theta$，$0<\gamma<\pi$。用 $\sin\theta=\theta+O(\theta^3)$ 和 $\arcsin z=z+O(z^3)$ 得
$$
R\gamma=2R\cos\varphi\,\theta+O(R\theta^3).
$$
首项恰为恒方位的纬圈长度 $G(\varphi)\,2\theta$；短路线和纬圈虽然不重合，端点合拢时长度的一阶项相同。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1 解。** 记 $W=\sqrt{1-e^2\sin^2\varphi}$，则
$$
G_\varphi=-\frac{a\sin\varphi}{W}+
\frac{ae^2\sin\varphi\cos^2\varphi}{W^3}
=-\frac{a(1-e^2)\sin\varphi}{W^3}=-M\sin\varphi.
$$
非极点的纬圈有 $\varphi'=\varphi''=0$、$G>0$；只要它以单位速度行进，$\lambda'\ne0$。代入 (15.1) 第四式强制 $G_\varphi=0$，而 $M>0$，所以 $\varphi=0$。赤道反过来满足定纬和恒经度速度的两条驻值式，确实是测地线。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2 解。** 真北偏西 $30^\circ$ 即 $A=-\pi/6$ 模 $2\pi$，所以 $c=G(0)\sin A=-1$。式 (15.2) 给 $\sin^2\varphi_*=4/5$，北转点满足 $\varphi_*=\arctan2$。利用 $b/a=\sqrt3/2$，得到 $\tan\beta_*=(\sqrt3/2)2=\sqrt3$，故 $\beta_*=\pi/3$。此时 $\sin A=-1$、$\cos A=0$，方位正西。由 $G_\varphi=-M\sin\varphi_*<0$、$\lambda'\ne0$ 和 $\varphi'=0$，得 $\varphi''<0$，仍然是由升转降。方向改成向西没有把北转点变成南转点。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3 解。** 当 $e=0$，$h=1$，长度是 $a\int_0^{\pi/2}du=\pi a/2$。展开经差为
$$
\Delta\lambda=\int_0^{\pi/2}\frac{q\,du}{\cos^2u+q^2\sin^2u}
=\int_0^\infty\frac{q\,dt}{1+q^2t^2}
=\operatorname{sgn}(q)\frac{\pi}{2}.
$$
中间用 $t=\tan u$，最后取 $\arctan(qt)$ 在无穷处的极限。结果表明球面这段距离和绝对经差均与非零初始偏东速度分量的大小无关；若 $q=0$，转点到了极点，不能用非极的经差公式硬作代入。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4 解。** 在整段上 $\sqrt{1-e^2}\le h(\beta(u))\le\sqrt{1-e^2q^2}<1$。第一式 (15.3) 积分给
$$
\frac{\pi a}{2}\sqrt{1-e^2}\le L\le\frac{\pi a}{2}\sqrt{1-e^2q^2}<\frac{\pi a}{2}.
$$
第二式的分母严格正、分子符号不变，因此
$$
\frac\pi2\sqrt{1-e^2}\le|\Delta\lambda|
\le\frac\pi2\sqrt{1-e^2q^2}<\frac\pi2,
$$
其中不乘 $h$ 的正权积分由练习 15.3 正好是 $\pi/2$。两者都比同 $a,q$ 的球面值严格更短或更小；这里比较的是同起始横向分量、各自到转点的路线，不是把同一组终点硬放到两种表面上比较。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5 解。** 令 $u_0=\arcsin(\sin\beta_0/k)\in(0,\pi/2)$。向北通过的是 $u_0$，转点后向南通过的是 $\pi-u_0$。两种积分的被积函数只依赖 $\sin^2u$，在 $u\mapsto\pi-u$ 下相同，故
$$
L=2a\int_{u_0}^{\pi/2}h(\beta(u))\,du,\qquad
\Delta\lambda=2q\int_{u_0}^{\pi/2}\frac{h(\beta(u))}{1-k^2\sin^2u}\,du .
$$
$u$ 沿途总是递增，因此转点后的弧长和经差不会抵消转点之前的那半段。若误用升降两段带符号的 $d\varphi$ 直接相加，会得到零，但那计算的只是纬度净变化。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** 对北冠，向东为正向，$\oint\omega_{\mathrm N}=2\pi R^2(1-\sin\varphi_0)$。南边的互补区域用向西边界和 $\omega_{\mathrm S}$，结果为 $2\pi R^2(1+\sin\varphi_0)$。两面积之和为 $4\pi R^2$。若都沿向东的同一条边，$\omega_{\mathrm S}$ 积分是互补面积的负值，所以与 $\omega_{\mathrm N}$ 的差恰为整球面积；这里经度的绕数为一。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 取展开经度 $170^\circ$ 到 $190^\circ$，宽度 $20^\circ=\pi/9$。区域避开两极，边界经差总和为零；两条经线不贡献积分，纬线边按（16.3）给
$$
R^2(\pi/9)[\sin(\pi/6)-\sin(-\pi/6)]=\pi R^2/9.
$$
直接用 $-170^\circ-170^\circ=-340^\circ$ 作为向东边的经差，相当于换成向西走三百四十度的另一条弧，围的也不是指定的窄矩形。经差要反映实际走过的边，而不只看两个主值。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 截去尖端后，经差宽为 $\gamma$，纬度从零到 $\pi/2-\varepsilon$。用纬度原函数算截后面积是 $R^2\gamma\cos\varepsilon$。被截的极尖包含在同纬度以北的整块球冠中，面积至多 $2\pi R^2(1-\cos\varepsilon)\to0$。因此原区域面积为 $R^2\gamma$。用截断补回了经过极点的边界，不必替一个经过极点的位置指定经度。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 令 $B=\tan\varphi_0/\cos h>0$，在无量纲直角坐标中，过两端点和球心的平面是 $z=Bx$。在 $-h\le\lambda\le h$ 用 $\tan\varphi=B\cos\lambda$ 描述它的北侧弧；整段都在 $x>0$，也就位于该大圆的一个开半圆内，故是较短弧。直接算面积，
$$
R^2\int_{-h}^h \frac{B\cos\lambda}{\sqrt{1+B^2\cos^2\lambda}}\,d\lambda
=2R^2\arcsin\frac{B\sin h}{\sqrt{1+B^2}},
$$
其中用 $v=\sin\lambda$。平行圈边给 $2hR^2\sin\varphi_0$；因 $|\lambda|<h$ 时 $\cos\lambda>\cos h$，大圆边纬度严格更高，面积也严格更大。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 沿边向东时，切向东、北分量正比于 $\cos\varphi$、$d\varphi/d\lambda$。由 $\tan\varphi=B\cos\lambda$，
$$
\cot A=\frac{d\varphi/d\lambda}{\cos\varphi}
=-\frac{B\sin\lambda}{\sqrt{1+B^2\cos^2\lambda}}.
$$
选向东的支 $A\in(0,\pi)$，即 $A=\pi/2+\arctan(B\sin\lambda/\sqrt{1+B^2\cos^2\lambda})$。于是向东跨边的 $\Delta A$ 为 $2\arctan(B\sin h/\sqrt{1+B^2\cos^2h})$。区域上边的正向实际是向西；（16.3）还带负号，所以面积为 $R^2$ 乘上这个向东的 $\Delta A$（经线和赤道在（16.3）都无贡献）。由 $\tan(\arcsin x)=x/\sqrt{1-x^2}$，此式与上一题的反正弦值相同。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 对 $u\in[-1,1]$，一致地有 $(1-e^2)(1-e^2u^2)^{-2}=1+e^2(2u^2-1)+O(e^4)$，故 $S(u)=u+e^2(2u^3/3-u)+O(e^4)$。因此 $S(1)=1-e^2/3+O(e^4)$，$S(1/2)=1/2-5e^2/12+O(e^4)$。用向东的纬圈作边界，面积为
$$
2\pi a^2\bigl[S(1)-S(1/2)\bigr]
=2\pi a^2\bigl(1/2+e^2/12+O(e^4)\bigr).
$$
相对面积要再除以整个椭球的 $4\pi a^2S(1)$，不是随意固定为 $4\pi a^2$，所以比例为 $1/4+e^2/8+O(e^4)$。曲面总面积本身也随偏心率改变。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 此时 $H=1,S(v)=v$、$k=\sqrt{1-q^2}$。式（17.2）除以 $a^2$ 后是 $\int_0^{\pi/2}(1-k\sin u)q/(1-k^2\sin^2u)\,du$。第一项令 $v=\tan u$，积分为 $\int_0^\infty q/(1+q^2v^2)\,dv=\pi/2$。第二项令 $v=\cos u$，积分为 $\int_0^1 qk/(q^2+k^2v^2)\,dv=\arctan(k/q)$。故边贡献是 $a^2(\pi/2-\arctan(k/q))=a^2\arcsin q$。方位法中，展开经差是刚求出的 $\pi/2$，起始方位 $A_0=\arcsin q$（北行），终点 $A_1=\pi/2$。由（16.4）得 $a^2[\pi/2-(A_1-A_0)]=a^2\arcsin q$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 取 $0<|q|<1$ 的振荡支。$H(u+\pi)=H(u)$，且 $d\lambda/du$ 也以 $\pi$ 为周期。相反 $\sin\varphi(u+\pi)=-\sin\varphi(u)$，而 $S$ 是奇函数，故 $C(\varphi(u+\pi))=-C(\varphi(u))$。于是两半区间中 $C(\varphi)d\lambda$ 的积分相反，完整积分只剩 $C_*\int d\lambda=C_*\Delta\lambda$。经过一整次纬度振荡后，纬度回原值但经度未必相差整数个 $2\pi$；路径可能不闭合。只有闭合边界且方向、所围区域都确认后，才可把边贡献之和解释为区域面积。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 由命题 17.2，二者的二阶导数都负，绝对值之比在转点趋近赤道时为 $1/(1-e^2)=4/3$。故对足够小的正转点，等积像的二阶导数严格更负。在共同转点经度 $\lambda_*$，两曲线纬度相同，一阶导数都为零。两条纬度函数的差（像减大圆）于是有负的二阶首项，形如 $-\gamma(\lambda-\lambda_*)^2+o((\lambda-\lambda_*)^2)$，$\gamma>0$。因此在充分小的非零位移上，等积像较低，大圆边较高。这个比较明确固定了同一点与正东的共同切向，没有把两种边误认为同一条边。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 记有向分段端点 $\lambda_j,\lambda_{j+1}$，步长 $\Delta\lambda_j=\lambda_{j+1}-\lambda_j$。对该段任意点，$|g(\lambda)-g(\lambda_j)|\le L|\lambda-\lambda_j|$。用无向区间积分其绝对值，得到单段误差不超过 $L|\Delta\lambda_j|^2/2$，无论经度递增还是递减。整边误差至多
$$
\frac L2\sum_j|\Delta\lambda_j|^2
\le \frac L2\max_j|\Delta\lambda_j|\sum_j|\Delta\lambda_j|.
$$
若多边形各边都这样处理，给每条边分别用自己的 $L$ 和分划，最后把所有误差上界相加，便得到面积积分的总误差界。原函数仍须在闭区域上可用；采样误差界不能纠正选错极点规范或绕数造成的整球偏差。

</div>


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 设 $x_c=\psi(\varphi_c)$、$G_c=G(\varphi_c)$。割线斜率由中值定理趋于 $g'(x_c)=\sin\varphi_c=:n_c>0$；（18.5）逐点给出极限
$$
\rho_c(\varphi)=\frac{G_c}{n_c}e^{-n_c(\psi(\varphi)-x_c)},\qquad
k_c(\varphi)=\frac{G_c}{G(\varphi)}e^{-n_c(\psi(\varphi)-x_c)}.
$$
在任意固定紧纬度区间，$\psi$ 和 $G^{-1}$ 有界，这两个式子的参数连续收敛也给出一致收敛。$k_c(\varphi_c)=1$，且 $\frac{d}{d\varphi}\log k_c=(\sin\varphi-n_c)\psi'(\varphi)$ 在 $\varphi_c$ 为零，导数从负转正。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 以 $n=n_0$、$D=G_1e^{nx_1}$ 表示（18.5），则 $n\to0$、$D\to a$，而 $\rho=D e^{-n x}/n$。在固定紧图幅内 $x=\psi(\varphi)$ 和 $\lambda$ 都有界。均匀使用 $\sin(n\lambda)/n=\lambda+O(n^2)$，得到横坐标
$$
D e^{-nx}\frac{\sin(n\lambda)}{n}\longrightarrow a\lambda .
$$
纵坐标是 $\frac Dn(1-e^{-nx}\cos(n\lambda))$。同一紧集上，$e^{-nx}=1-nx+O(n^2)$、$\cos(n\lambda)=1+O(n^2)$，所以纵坐标为 $Dx+O(n)$，一致趋于 $a\psi(\varphi)$。分开看 $\rho(0)=D/n$ 与 $\rho(\varphi)\cos(n\lambda)$ 都趋于正无穷，只有先相减才保留有限的纵向读数。两极不在这里的一致收敛范围内。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** $s k_0$ 在边界为 $s$，在中间唯一极小值处为 $s k_*$。因两侧分别严格递减和严格递增，恰有两个内部单位值要求两个端点都高于 $1$ 且极小值严格低于 $1$，即 $1<s<1/k_*$。若 $s=1$，只有两个边界点为单位值，开区间没有；若 $s=1/k_*$，内部仅极小点为单位值。低于前一临界值时整带低于 $1$，高于后一临界值时整带高于 $1$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 记 $H_i=g(x_i)-nx_i$。由（18.4），$g-nx$ 在 $[x_1,x_2]$ 严格递增（左端导数可以为零），所以 $H_2>H_1$。改变 $B$ 只加常数 $\log(nB/a)$，整带绝对值最大处必在两端；令两端一个为负、一个为正且绝对值相等，唯一得到
$$
B=\frac an\exp\!\left(-\frac{H_1+H_2}{2}\right),
\qquad
E=\frac{H_2-H_1}{2}=\frac{(n_0-n)(x_2-x_1)}2.
$$
最优性也可由端点差固定推出：任何两读数的最大绝对值至少是两者差的一半，等号恰在这次配平。因 $n\le\sin\varphi_1<n_0$，不可能等于定理 18.2 给出的唯一全体极小解，故 $E>\Delta/2$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 球面纵读数对大地纬度的导数是 $\sec\varphi$，所以 $-\rho'=n\rho\sec\varphi$。由（18.2），
$$
\frac{k_N}{k_E}=\frac{G\sec\varphi}{M}
=\frac{N}{M}=\frac{1-e^2\sin^2\varphi}{1-e^2}.
$$
$a=5,b=4$ 时 $1-e^2=16/25$，赤道上比值为 $25/16$。只要 $a>b$ 且纬度不在极点，该比值严格大于 $1$。参数 $B$ 同乘两个尺度，在比值中消失；改 $B$ 无法把变形椭圆变圆。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 设 $A_c=A(\varphi_c)$、$f_c=f(A_c)$。由（19.2）和中值定理，$n_0\to -f'(A_c)/2=:n_c=\sin\varphi_c$，直线趋于 $\ell_c(A)=f_c-2n_c(A-A_c)$。它是 $f$ 在 $A_c$ 的切线，严格凹性给出 $\ell_c(A)>f(A)$ 当 $A\ne A_c$，而 $A=A_c$ 时两者相等。这保证非极点半径 $\sqrt{\ell_c}/n_c$ 合法，且只有 $\varphi_c$ 真尺度。$(\ell_c/f)'$ 在 $A_c$ 为零，因为 $\ell_c=f$、$\ell_c'=f'$；又 $A'(\varphi_c)>0$，所以 $k_E$ 对纬度的导数也为零。南北尺度互为倒数，并在该线上一同取 $1$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 写 $s=\sin\varphi$，则 $A=a^2s$，$f=a^2(1-s^2)$。两给定点的弦在除以 $a^2$ 后是 $\ell_0/a^2=11/9-s$，即 $n_0=1/2$。式（19.4）变为 $s(11/9-s)=(1-s^2)/2$，即 $s^2-(22/9)s+1=0$。只有
$$
s_*=\frac{11-2\sqrt{10}}9
$$
落在 $(1/3,2/3)$；另一根大于 $1$。由极小点方程，$m=n_0/s_*=(11+2\sqrt{10})/18$，它约为 $0.96248$，严格小于 $1$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 图上是角宽 $nd<2\pi$、外半径 $\rho(u)$、内半径 $\rho(v)$ 的环形扇区。面积为
$$
\frac{nd}{2}(\rho(u)^2-\rho(v)^2)
=\frac d{2n}(\ell(A(u))-\ell(A(v)))
=d(A(v)-A(u)),
$$
最后用 $\ell$ 斜率为 $-2n$。故包括（19.5）在内，每张这样的图都精确保面积。若只把原来两个半径都乘 $r^{-1/2}$ 而扇区角宽不变，图面面积乘以 $1/r$；通常这就不再是等积图。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 记 $w=\rho(\varphi_0)-y$，由（18.1），$\rho=\sqrt{x^2+w^2}>0$，而 $\theta$ 是 $w+ix$ 在 $(-n\pi,n\pi)$ 内的辐角。由于 $0<n<1$，区间长度小于 $2\pi$，图幅内像点给出唯一这样的读数。于是 $\lambda=\lambda_0+\theta/n$，并由 $n^2\rho^2=L-2n A$ 得
$$
A=\frac{L-n^2(x^2+w^2)}{2n}.
$$
在 $(-\pi/2,\pi/2)$ 上，$A(\varphi)$ 严格递增且值域为 $(-A_{\mathrm p},A_{\mathrm p})$，所以可用单调求根唯一恢复纬度。给 $\theta$ 额外加上 $2\pi$ 会使经度改变 $2\pi/n$ 并离开取定切缝内的经度范围，不是地图上的同一个逆坐标。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 记 $q=k_E^2$。两轴尺度为 $\sqrt q,1/\sqrt q$，所以长短轴之比为 $\max(q,1/q)$。边界真尺度图中 $m\le q\le1$，最大轴比 $1/m$ 在 $A_*$ 取得。按定理 6.3，整带最大角误差是
$$
2\arcsin\frac{1-m}{1+m}.
$$
极小最大图中 $\sqrt m\le q\le1/\sqrt m$，最大轴比 $1/\sqrt m$ 在 $A_1,A_*,A_2$ 都取得。故整带最大角误差变为
$$
2\arcsin\frac{1-\sqrt m}{1+\sqrt m}.
$$
因 $m<\sqrt m<1$，函数 $z\mapsto(1-z)/(1+z)$ 严格递减，且反正弦严格递增，所以第二个角误差严格更小。

</div>

## 第二十章

[返回第二十章](20_oblique_mercator_and_great_circle_fitting.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 这组标架右手，因为 $\mathbf e_1\times(-\mathbf e_3)=\mathbf e_2$。由 (20.2) 得
$$
x=-k_0R\operatorname{atan2}(p_3,p_1),\qquad
y=k_0R\operatorname{arctanh}(p_2).
$$
第一式用到了 $p_1>0$，该分支内 $\operatorname{atan2}(-p_3,p_1)=-\operatorname{atan2}(p_3,p_1)$。若令第八章那张图的坐标为 $(x_8,y_8)$，则 $(x_8,y_8)=(y,-x)$。这只是纸面绕原点旋转四分之一圈，尺度 $k_0/\sqrt{1-p_2^2}$ 未变。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** $p$ 离新经度原点的经差为零，且 $n\cdot p=\sin(\pi/6)=1/2$，故 $(x,y)=(0,(R/2)\log3)$。真实横距是 $R\pi/6$，局部长度倍率为 $1/\cos(\pi/6)=2/\sqrt3$。图面对应的横距不同于真实距离，即使中央线的倍率取 $1$；横向积分读到的是逐渐增大的尺度。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 若两点不共线，取垂直于它们张成平面的单位法向 $n=\pm(p_1\times p_2)/|p_1\times p_2|$。所有平方项为零，得到最小值 $0$。反过来，权重均为正使取零必须同时垂直两个向量，所以中央大圆唯一。若两个点重合或对径，则只张成一条直线，垂直它的任意单位法向都使两项为零；去掉互为相反数的重复表示，仍有无穷多条过该对径轴的大圆。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** $z$ 分量成正负对，所以 $xz,yz$ 项抵消，而每个点的 $xy$ 积本来就为零。各对角项给
$$
C=\operatorname{diag}\bigl(\tfrac12\cos^2\delta,\ \tfrac12\cos^2\delta,\ \sin^2\delta\bigr).
$$
比较末项与前两项，交点为 $\tan\delta=1/\sqrt2$。低于该值时最小特征空间为竖直轴，只有 $\pm\mathbf e_3$；高于该值时为水平平面，任意水平单位法向都最优；正好相等时矩阵为标量矩阵，每个单位方向的代价都相同。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 三个水平角等间隔，故均值为 $\bar p=(0,0,\sqrt3/2)$。不减均值时，$C=\operatorname{diag}(1/8,1/8,3/4)$；代入 (20.3)，最小法向必须水平。减掉均值以后，协方差变为 $C-\bar p\bar p^{\mathsf T}=\operatorname{diag}(1/8,1/8,0)$，最小法向变成竖直。第二个算的是绕经过点群中心的平面怎样最贴合，水平面 $z=\sqrt3/2$ 恰好经过所有点，却不经过球心。如果要求中央线是大圆，就必须用第一个过球心的拟合。

</div>

## 第二十一章

[返回第二十一章](21_minimax_spherical_belts_and_scale_calibration.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 凸包等于 $\{|x_1|+|x_2|+|x_3|\le1\}$：这是包含各带符号单位基向量的凸集；反向可以按 $|x_j|$ 作权重写成带符号单位向量的凸组合，剩余权重给凸包中的原点。因此八个面半空间为 $\sigma_1x_1+\sigma_2x_2+\sigma_3x_3\le1$，其中每个 $\sigma_i\in\{-1,1\}$。所有面的距离都是 $1/\sqrt3$，故 $\rho_*=1/\sqrt3$。删去整体符号的重复后可令 $\sigma_1=1$，共四个法向 $(1,\sigma_2,\sigma_3)/\sqrt3$，对应四条中央大圆。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 八点已经关于原点对称，凸包是 $[-a,a]\times[-b,b]\times[-c,c]$。面距离为 $a,b,c$，所以在 $0<c<b<a$ 时最小距离为 $c$，半带宽角为 $\arcsin c$，唯一的无向最优法向是第三轴。若 $0<b=c<a$，第二轴和第三轴两对面都取等，最优的无向法向正好变成第二轴和第三轴。两轴间的斜向不取等，因为它对应的是棱附近另一张支撑平面，不是这里的最近面。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** $\delta=\pi/6$ 时 $s=2/\sqrt3$。绝对相对误差的最优解为
$$
k_0=\frac{2\sqrt3}{\sqrt3+2},\qquad
\max|k-1|=\frac{2-\sqrt3}{2+\sqrt3}.
$$
对数误差的最优解为
$$
k_0=\sqrt{\sqrt3/2},\qquad
\max|\log k|=\tfrac12\log(2/\sqrt3).
$$
两种 $k_0$ 都小于 $1$。把中央稍微压短，目的是也让尺度最膨胀的边缘付出更小的偏差。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 均方矩阵为 $\operatorname{diag}(8/11,2/11,1/11)$，所以第三轴的代价为 $1/11$。最窄带的三个法向分量平方都为 $1/3$，代价为 $\sum_jw_j/3=1/3$，确实比均方最优值大。可是均方解的第三个样本有 $|n\cdot p_3|=1$，落在新极点处，最大尺度发散。最窄带解对所有样本只有 $|n\cdot p_j|=1/\sqrt3$，最大倍率为 $k_0\sqrt{3/2}$，是有限的。两种准则优化的东西不同，没有必要用一个数去代替另一个。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 球面上到集合 $G_n$ 的角距离是 $1$-Lipschitz，由三角不等式可知，它在样本点的 $\eta$ 邻域内最多增加 $\eta$，且绝不会超过 $\pi/2$。沿恰当的一条新经线从该点向最近的新极点移动，就能让这个距离以所走角度等量增加，直到极点处饱和；样本在赤道上时任选一侧即可。因此固定法向的保证半带宽角为
$$
\min\bigl\{\pi/2,\ \arcsin\rho(n)+\eta\bigr\}.
$$
该表达式随 $\rho(n)$ 不减，故对法向也优化时得到 $\min\{\pi/2,\arcsin\rho_*+\eta\}$。若结果为 $\pi/2$，保护所有可能点并不能保证该投影的最大尺度有限。

</div>

## 第二十二章

[返回第二十二章习题](22_cartesian_ellipsoid_normal_height_and_inverse.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** $Aq=(0,-3/25,1/5)$，故 $R=(0,-27/5,36/5)$。从这组直角坐标独立出发，在式 (22.3) 代 $t=20$ 得
$$
q(20)=\left(0,\frac{25}{45}\frac{-27}{5},\frac{16}{36}\frac{36}{5}\right)
      =(0,-3,16/5).
$$
它满足椭球边界方程，因为 $9/25+16/25=1$。而 $R$ 有 $F(0)>1$，所以唯一非负根正是 $20$，不需比较任何其他候选足点。负 $Y$ 轴方向给出经度 $\lambda=-\pi/2$（模 $2\pi$）；外法线的竖、横分量绝对值之比为 $(1/5)/(3/25)=5/3$，即 $\tan\varphi=5/3$。最后 $h=20\|(0,-3/25,1/5)\|=4\sqrt{34}/5$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $\|R\|=\sqrt{4+9+36}=7$。球面时 $F(t)=16\cdot49/(16+t)^2$，因此在 $t\ge0$ 有 $16+t=28$，即 $t_*=12$。足点 $q=(16/28)R=(8,-12,24)/7$，法线高 $h=7-4=3$。由于 $Aq=q/16$，足点法线和 $R$ 共线，两种纬度都为 $\operatorname{atan2}(6,\sqrt{13})$。这是因为 $A$ 恰好是标量矩阵；对真正扁椭球，乘 $A$ 在不同轴缩放不同，不能照抄径向算法。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 对固定非零非极的 $\varphi$，$N$ 是常数。从式 (22.2) 得
$$
 |\tan\theta|=\left(1-\frac{e^2N}{N+h}\right)|\tan\varphi|,\qquad
 \frac{d}{dh}|\tan\theta|=\frac{e^2N|\tan\varphi|}{(N+h)^2}>0.
$$
极限是 $|\tan\varphi|$；除非让 $h$ 趋于无穷，比例不等于 $1$。最低比例在 $h=0$ 达到，为 $1-e^2$。故恰当的范围为 $1-e^2\le u<1$；解一次方程得 $h=N(e^2/(1-u)-1)$，在此范围恰非负。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 南极外点的方程是 $4b^4/(b^2+t)^2=1$，故 $t_*=b^2$ 且 $q=(0,0,-b)$，$h=b$；经度无意义。原点则在实体内部。对任一表面点，由
$$
 1=\frac{q_x^2+q_y^2}{a^2}+\frac{q_z^2}{b^2}
 \le\frac{\|q\|^2}{b^2}
$$
知 $\|q\|\ge b$；当且仅当 $q_x=q_y=0$ 才达等，正负两极都达到。外点的问题是投影到凸实体，唯一性由严格的距离平方差保证；原点的问题强制找表面点而非实体点，最近表面点不唯一。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 每次二分保留根，区间长度至多为 $T/2^k$，故 $|\tilde t-t_*|\le T/2^{k+1}$。记 $c_1=c_2=a,c_3=b$。对 $t\ge0$，各分量满足
$$
 |q_i'(t)|=\frac{c_i^2|R_i|}{(c_i^2+t)^2}
       \le\frac{|R_i|}{c_i^2}\le\frac{|R_i|}{b^2}.
$$
所以 $\|q'(t)\|\le\|R\|/b^2$。对拟合区间积分，得到 $\|q(\tilde t)-q(t_*)\|\le\|R\||\tilde t-t_*|/b^2$；两距离的差不超过中间两个足点候选的距离，这是反三角不等式。代入区间半宽得到题设误差界。若某次正好命中根，误差就是零。

</div>

## 第二十三章

[返回第二十三章习题](23_local_east_north_up_and_curvature_sag.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 由式 (23.1)，
$$
 e_E=(-4/5,3/5,0),\quad
 e_N=(-9/25,-12/25,4/5),\quad
 e_U=(12/25,16/25,3/5).
$$
分别与 $(5,5,5)$ 取内积，得到 $E_{\rm loc}=-1$、$N_{\rm loc}=-1/5$、$U_{\rm loc}=43/5$。原长度平方是 $75$，变换后为 $1+1/25+1849/25=75$。符号不同不妨碍保长，局部方向仍需逐个以轴的朝向解释。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 记 $r=a+h_0$。赤道等高线正是 $Z=0$ 平面中的半径 $r$ 圆；相对起点的单位法线沿径向，东向沿逆时针切线，北向沿正 $Z$。对转角 $\delta$ 的位置做投影，得到
$$
 (E_{\rm loc},N_{\rm loc},U_{\rm loc})=(r\sin\delta,\ 0,\ r(\cos\delta-1)).
$$
因此 $U_{\rm loc}=-r\delta^2/2+O(\delta^4)$。赤道有 $N_0=a$ 且 $\cos\varphi_0=1$，二阶系数与式 (23.4) 相同；这里对称性还使三阶项消失。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 赤道上 $N_0=a=5$、$M_0=b^2/a=16/5$，加高度后分别为 $6$ 与 $21/5$。同一条经线的弦在经线平面内，故其局部东向分量为零；赤道弦的局部北向分量为零。两个水平分量各随对应小转角以正的一阶系数增加，因而可以在正向各取一个使水平长度为 $d$ 的邻近点。由式 (23.5)，北向下沉绝对值为 $d^2/(2(21/5))+O(d^3)$，东向为 $d^2/(2\cdot6)+O(d^3)$；比值趋于 $6/(21/5)=10/7$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** $d=\sqrt{3^2+4^2}=5$，所以精确值是 $-10+\sqrt{100-25}=-10+5\sqrt{3}$，二次近似是 $-25/(2\cdot10)=-5/4$。精确值减近似值等于 $5\sqrt{3}-35/4<0$。一般而言，只要 $0<d<r$，就有 $\sqrt{r^2-d^2}<r$，从而
$$
  |U_{\rm loc}|=\frac{d^2}{r+\sqrt{r^2-d^2}}>\frac{d^2}{2r}.
$$
零距离为等号。可见低估不是把某个数取近似时的偶然舍入，而是分母结构决定的。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 同经纬的法线方向不变，$R_1-R_0=(h_1-h_0)e_U$，故三个站心分量是 $(0,0,h_1-h_0)$。一旦换经纬，局部天轴仍然固定在出发点，不能替代目标点处的法线。举例：半径 $a=5$ 的球、两点高度均为 $0$，在赤道取第一点经度 $0$、第二点经度 $\pi/3$。两点高度差为零，但式 (23.2) 直接给 $U_{\rm loc}=5(\cos(\pi/3)-1)=-5/2$。第一个情形的相等不应外推到第二个情形。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

各 $p_i\cdot p_i=1$，任意两个不同标记点点积为 $-1/3$。在 $x=-p_i$ 时，其与 $p_i$ 的点积为负一，而与另外三点的点积都为 $1/3$，故共同最近角距为 $\arccos(1/3)$。四点之和为零，且其三维凸包是正四面体，零在内部，四个面分别由去掉任一点后的三点组成。因此定理 24.2 给全部 Voronoi 顶点正是四个 $-p_i$；没有其他二维支撑面，故没有其他 Voronoi 顶点。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

写 $x=(x_1,x_2,x_3)$，最近于 $e_1$ 等价于 $x_1\ge\max(|x_2|,|x_3|)$，这是从与五个其余标记点比较点积得到的。开半球条件给 $x_1>0$。在 $x_1=1$ 的中心投影平面中，区域是 $-1\le x_2,x_3\le1$ 的正方形，归一化其四顶点得 $(1,\pm1,\pm1)/\sqrt3$。正八面体凸包的每个三角面选取每个坐标轴的一个符号，八个面都是三角形，原点在内部。$n=6$ 给边数 $3\cdot6-6=12$，面数为 $2\cdot6-4=8$，与凸包直接计数一致。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

在 $e_1$ 方向，与第一坐标为正的四个点点积均为 $1/\sqrt3$，与其余四点点积为 $-1/\sqrt3$。因此四个点共同最近，其凸包是立方体的一个正方形二维面。该面在球面上的径向投影为四边形，四个顶点都在同一个空球冠的边界上。选四边形的两条对角线中任意一条均可剖成两个三角形，且它们顶点仍同球冠边界；单从标记点的空球冠数据不能选择哪条对角线，故 Delaunay 多边形的对角线并不唯一。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

棱 $[p_1,p_2]$ 邻接的两个三角面分别缺少 $p_3,p_4$，故由练习 24.1 其外法向为 $-p_3,-p_4$，正是共同边的两个端点。归一化的向量和给弧的等距中点：
$$
 \frac{-p_3-p_4}{\|-p_3-p_4\|}=e_1.
$$
其中两端点的第一坐标同为 $1/\sqrt3$，其余分量相反。与两标记点点积都为 $1/\sqrt3$，另两点均为负，因此中点确在共同边相对内部。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

三个标记点均在平面 $x_3=0$，故南北极 $\pm e_3$ 与它们的点积都为零，角距离均为 $\pi/2$。这两个极点属于每个闭 Voronoi 区域。因此区域不可能包含在 $x\cdot p_i>0$ 的开半球内，中心投影到 $p_i\cdot y=1$ 时极点处的分母为零。原点不是凸包的三维内部点，找不到一个正半径的欧氏三维球包含于凸包；命题 24.1 的统一正内积下界和有界平面多边形论证失效。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

三个顶点间以四分之一大圆连接，每个顶点的两条切方向是另外两个坐标轴方向，故内角全为 $\pi/2$。由 (25.1) 面积为 $R^2(3\pi/2-\pi)=\pi R^2/2$。对三个坐标分别选正、负符号得到八个面积相同的卦限，合计 $8(\pi R^2/2)=4\pi R^2$，正好全球面积。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$p_1$ 与另外三点各邻一边，三条内向单位法向为 $(0,1,1)/\sqrt2,(1,0,1)/\sqrt2,(1,1,0)/\sqrt2$。任意两条的点积均为 $1/2$，夹角为 $\pi/3$。由 (25.2) 区域面积为 $R^2(2\pi-3\pi/3)=\pi R^2$，等于全球四分之一。凸包各三角面支撑常数为 $1/3$（练习 24.1），故最坏最近距为 $R\arccos(1/3)$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

从 $x_1\ge|x_2|,|x_3|$ 得四条边的内向法向可按中心投影正方形的循环顺序取 $(1,1,0)/\sqrt2,(1,0,1)/\sqrt2,(1,-1,0)/\sqrt2,(1,0,-1)/\sqrt2$。相邻点积均为 $1/2$，故四个相邻法向夹角都是 $\pi/3$。面积为 $R^2(2\pi-4\pi/3)=2\pi R^2/3$，六区相加为全球。支撑面方向为 $(\pm1,\pm1,\pm1)/\sqrt3$，支撑值均为 $1/\sqrt3$；所以覆盖角为 $\arccos(1/\sqrt3)$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

因为可独立选择每个坐标的符号，给定方向 $x$ 时，最大内积是 $(|x_1|+|x_2|+|x_3|)/\sqrt3$。标记点 $p$ 达到最大值恰当 $x_1,x_2,x_3$ 全部非负，所以其闭区域为第一卦限，与练习 25.1 一致，面积为 $\pi R^2/2$。对任意单位向量，$\sum_j|x_j|\ge(\sum_jx_j^2)^{1/2}=1$，等号恰当只有一个非零坐标。故最小支撑值为 $1/\sqrt3$，最坏角半径为 $\arccos(1/\sqrt3)$。这与正八面体相同，是两个凸包最近支撑面到原点的距离均为 $1/\sqrt3$ 导致的，虽然各个区域面积不同。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

点数四、六、八在 (25.4) 中分别给必要角下界 $\arccos(1/2)$、$\arccos(2/3)$、$\arccos(3/4)$。实际正四面体角为 $\arccos(1/3)$，因 $1/3<1/2$ 而严格大于对应下界。正八面体与正立方体实际角同为 $\arccos(1/\sqrt3)$，因 $1/\sqrt3<2/3<3/4$，也各严格大于点数下界。这些比较仅表明一条简单共同必要界没有被这些规则点组取到；它们不能单独证明某个点数的最优覆盖半径，也不能从下界倒推出具体网格的质量。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 球冠面积为 $2\pi(1-1/2)=\pi$；向量面积为 $\pi(1-1/4)e_3=3\pi e_3/4$。最优方向为 $e_3$，最小误差 $2(\pi-3\pi/4)=\pi/2$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 依正向取 $e_1,e_2,e_3$，三边长均为 $\pi/2$，法线为 $e_3,e_1,e_2$。因此 $M=\pi(e_1+e_2+e_3)/4$，模为 $\pi\sqrt3/4$，最优代表点是 $(e_1+e_2+e_3)/\sqrt3$。区域面积 $\pi/2$，故极小误差

$$
2\left(\frac\pi2-\frac{\pi\sqrt3}4\right)=\pi\left(1-\frac{\sqrt3}2\right).
$$

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 站点为 $a,-a$ 时，最大点积分区为两半球 $x\cdot a\ge0$ 与 $x\cdot a\le0$。二者质量各为 $2\pi$，向量面积分别为 $\pi a,-\pi a$，按命题26.2 更新方向不变。每个半球的最小误差 $2(2\pi-\pi)=2\pi$，总误差为 $4\pi$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 北半球 $M=\pi e_3$。旧代表点与向量面积的点积为 $\pi\cos(\pi/3)=\pi/2$，所以固定区域误差下降量为 $2(\pi-\pi/2)=\pi$。直接核验：旧误差 $4\pi-2(\pi/2)=3\pi$，新误差 $4\pi-2\pi=2\pi$，差为 $\pi$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 整球的 $\int x\,dA=0$；由旋转与反射对称，$\int x_ix_j dA=0$ 对 $i\ne j$，对角项相等且其和为 $\int|x|^2dA=4\pi$。因此

$$
m_\rho(S^2)=4\pi,\qquad
M_\rho(S^2)=c\int_{S^2}x(x\cdot e_3)dA=\frac{4\pi c}3 e_3.
$$

最优方向为 $e_3$。整球没有边界，普通向量面积公式只给零；现在密度并非常数，加权向量面积非零，不能直接套用原边界公式。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 两站点之差的模为 $\sqrt2$，所以权重差为

$$
w_2-w_1=\sqrt2(1-3/2)=-\frac{\sqrt2}{2}.
$$

第一胞为 $x_1-x_2\ge-\sqrt2/2$，分界小圆在平面 $x_1-x_2=-\sqrt2/2$ 上。第一胞确比半球大，符号与第一权重较高一致。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 这里 $d=2$，目标 $m_1=\pi$ 给 $\Delta=2(1-1/2)=1$；配合零和得到 $w_1=-1/2,w_2=1/2$。边界阈值 $q=\Delta/2=1/2$。由最小误差公式，

$$
E_{\min}=4\pi(1+1/4)=5\pi.
$$

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 权重全为零时，按 $2\pi/3$ 绕极轴旋转，站点及对应胞被循环交换，因此三个胞面积完全相同。它们分割整球（边界面积为零），每个面积为 $4\pi/3$，符合目标。定理27.2 的正目标条件成立，所有其他实现目标的权重都只是这组权重加公共常数；零和条件强制该常数为零。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 第一胞为 $x_3\ge(w_2-w_1)/2$。要求其面积为零，等价于阈值至少为一，即 $w_2-w_1\ge2$；等号对应单个北极点，大于二对应空集。第二胞质量均为 $4\pi$。所有差值不小于二均成立，公共加数不改变差值，所以这些不同差值不能通过公共平移互相得到，唯一性失效。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 权重差为 $-1/2$，阈值为 $-1/4$。第一胞面积 $2\pi(1+1/4)=5\pi/2$，第二胞 $3\pi/2$。由梯度公式，

$$
\nabla\Phi=(\pi/2,-\pi/2).
$$

第一胞面积过大，应降低 $w_1$、升高 $w_2$；在零和约束下恢复等面积的唯一解为两权重均零。这个方向也就是当前的负梯度方向。

</div>

## 第二十八章

[返回第二十八章习题](28_spherical_cell_boundary_derivatives_and_graph_laplacian.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1 解。** 对每对 $i,j$，其两侧质量增量分别有 $c_{ij}(v_i-v_j)$ 和 $c_{ji}(v_j-v_i)$，因对称而抵消。故所有胞质量变化总和为零。若 $v=t e_j$ 且 $i\ne j$，则 $DM_i[v]=-t c_{ij}$。没有活动弧时 $c_{ij}=0$，所以没有一级变化；某些构型中仍可能有二阶或更高变化。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2 解。** 第一胞为 $t\ge-\delta/d$，其中 $t=x\cdot(p_1-p_2)/d$。因此
$$
 M_1(\delta)=
 \begin{cases}
 0,&\delta\le-d,\\
 2\pi(1+\delta/d),&-d\le\delta\le d,\\
 4\pi,&\delta\ge d.
 \end{cases}
$$
在 $\delta=d$，左导数 $2\pi/d$、右导数零；第二胞退化为至多一个点，二点并列平面此时与球面相切。这正是定理 28.1 特意排除的几何情形。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3 解。** 三个站点的评分在固定非极点纬度上，都等于共同的赤道投影长度乘其方向余弦。因此每对活动分界选取一个从北极到南极的经线半圆，长度 $\pi$，而不是整个包含反方向的经线圆。两点弦长 $\sqrt3$，并列阈值 $q=0$，故 $c_{ij}=\pi/\sqrt3=c$。矩阵 $L=c(3I_3-\mathbf1\mathbf1^{\mathsf T})$，在零和空间的两个本征值均为 $3c=\sqrt3\pi$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4 解。** 在并列小圆上 $t=q$，密度为常数 $1+bq$；用带权面积元或 (28.1) 得
$$
     c_{12}=\frac{2\pi}{d}(1+bq).
$$
第一胞质量为 $2\pi\int_q^1(1+bt)\,dt$。对 $q$ 求导给 $-2\pi(1+bq)$，而权重差 $w_1-w_2$ 的增量令 $q$ 以速率 $-1/d$ 改变。两负相乘，正说明加大第一权重会增加第一胞质量。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5 解。** 若间隙至少为 $\gamma>0$，对每个权重的扰动绝对值小于 $\gamma/2$，任意两评分之差的变化都小于 $\gamma$；该站点仍不可能赢。因此它和其他任何站点都没有活动分界。若 $L$ 在此由定理 28.1 给出，它的第 $i$ 行及第 $i$ 列都为零，$e_i$ 是一个零方向。只有在还存在别的站点时这才是相对于公共方向的额外零方向；该条件下确有至少一个其他站点。

</div>

## 第二十九章

[返回第二十九章习题](29_prescribed_spherical_area_sensitivity_and_transport_cost.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1 解。** $d=2$，故 $c=2\pi/d=\pi$。在零和空间，$L$ 的唯一特征值为 $2c$。方向 $\delta=(1,-1)$ 范数平方为二，给
$$
 \frac{d^2 E_*}{dm_1^2}=2\delta^{\mathsf T}L_V^{-1}\delta=2/c=2/\pi.
$$
由第二十七章，$q=1-m_1/(2\pi)$ 且 $E_*=4\pi(1+q^2)$，直接二次求导也为 $4\pi\cdot2/(2\pi)^2=2/\pi$。两边都只在两个目标质量严格正的区间内部比较。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2 解。** 令 $c=\pi/\sqrt3$。有 $L_V^{-1}=(3c)^{-1}I$，故
$$
 w(m_0+s(e_1-e_2))
     =\frac{s}{3c}(1,-1,0)^{\mathsf T}+o(|s|).
$$
零权重使一级代价为零，误差差为 $2s^2/(3c)+o(s^2)$。若错误地只用直接边 $12$，会给 $s^2/c$；绕经第三站点的两条边使实际二阶系数更小，虽然第三胞的净目标变化为零。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3 解。** 沿一条路径，有 $v_i-v_j=\sum_e\Delta_e v$。由 Cauchy–Schwarz，
$$
 (v_i-v_j)^2\le\left(\sum_{\text{路径}}c_e^{-1}\right)
                     \sum_{\text{路径}}c_e(\Delta_e v)^2 ,
$$
后一能量不超过全图能量，代入 (29.3) 得上界。若跨组切口分开 $i,j$，取一组电位一、另一组零，再减去平均来满足零和，则分子为一，分母恰为跨组总权，得到下界。

对只有两条边的路径，取 $v_1-v_2=c_1^{-1}$、$v_2-v_3=c_2^{-1}$ 使上式等号成立，再减去平均不会改变这些差，因此 $R_{13}=c_1^{-1}+c_2^{-1}$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4 解。** 因 $L_V$ 是正定实对称矩阵，$L_V^{-1}$ 的谱范数正是 $1/\lambda_*$。选 $\delta m$ 为相应最小 $L_V$ 本征值的非零本征向量，(29.1) 的两边之比等于该范数。它在 $V$ 内故总面积不改；原来每个 $m_{0,i}>0$，选择足够小的比例即可保持所有分量正，所以不是只在代数上可取的方向。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5 解。** 残差 $g=M(w)-m\in V$。取 $\Delta w=-L_V(w)^{-1}g$，则线性模型给 $M(w)+L(w)\Delta w=m$。如果 $g\ne0$，
$$
 D\Phi_m(w)[\Delta w]=-g^{\mathsf T}L_V(w)^{-1}g<0,
$$
所以沿 $\Delta w$ 走充分小的正比例必降低目标。完整一步可能越出局部近似有效区，不能仅按符号保证它的结果；若 $g=0$，已经满足目标，修正为零。每步均在 $V$ 内，公共规范不变。

</div>

## 第30章　把球面凸多边形的内向法向当作顶点，为什么面积会变成周长

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$u$ 确定的半球包含北极球冠恰当 $d(u,e_3)+\rho\le\pi/2$，故极球冠半径为 $\pi/2-\rho$。原面积 $A=2\pi(1-\cos\rho)$、周长 $L=2\pi\sin\rho$。极面积为 $2\pi(1-\cos(\pi/2-\rho))=2\pi(1-\sin\rho)=2\pi-L$，极周长为 $2\pi\sin(\pi/2-\rho)=2\pi\cos\rho=2\pi-A$。虽然球冠不是多边形，但其关系可由直接计算核对，下一章也将一般光滑凸形的此结论证明。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

极三角形的边长是 $\pi-\alpha_i$（对应原顶点），内角是 $\pi-\ell_i$（对应原边）。因此极形面积为 $\sum_i(\pi-\ell_i)-\pi=2\pi-\sum_i\ell_i$。因为极形具有非空内点，其面积严格正，所以 $\sum_i\ell_i<2\pi$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

包含关系反转为 $K^*\supset L^*$，故面积 $A(K^*)\ge A(L^*)$。由 (30.2)，$L(K)=2\pi-A(K^*)\le2\pi-A(L^*)=L(L)$。此处周长单调性转化为了两个区域的面积单调性，与各自边数或边的配对无关。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

不失一般性，闭半球 $K=\{x:x\cdot e_3\ge0\}$。其中包含整个赤道，正反两个赤道点都在 $K$，故任意 $u\in K^*$ 必须与整个赤道平面正交，即 $u=\pm e_3$。由北极也在 $K$，只能取 $u=e_3$。因此极形退化为一点，无球面内点。原闭半球不包含于任何开半球（包含对跖点），这正是命题 30.1 假设缺失的地方。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

点积 $v_1\cdot v_2=v_1\cdot v_3=\cos\rho$，故两相应边长都是 $\rho$；$v_2\cdot v_3=\cos^2\rho$，第三边长为 $\arccos(\cos^2\rho)$。两条等长边对应的极内角都为 $\pi-\rho$，第三极内角为 $\pi-\arccos(\cos^2\rho)$。由 (30.2)，极面积为
$2\pi-2\rho-\arccos(\cos^2\rho)$。在允许的 $\rho$ 范围内它为正。

</div>

## 第31章　沿球面凸区域的外法向移动时，面积和周长如何一起改变

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

无损一般性以北极为中心，边界 $\gamma=(\sin\rho\cos\varphi,\sin\rho\sin\varphi,\cos\rho)$，$ds=\sin\rho\,d\varphi$。正向切向 $T=(-\sin\varphi,\cos\varphi,0)$，外向法向 $n=(\cos\rho\cos\varphi,\cos\rho\sin\varphi,-\sin\rho)$，故直接计算 $n'=(\cot\rho)T$。由 (31.1) 得 $\kappa=\cot\rho$。$A=2\pi(1-\cos\rho)$、$L=2\pi\sin\rho$，代入 (31.3) 并用三角加法公式，
$$
 A(K_t)=2\pi(1-\cos(\rho+t)),\qquad
 L(\partial K_t)=2\pi\sin(\rho+t).
$$
这与角半径 $\rho+t<\pi$ 的球冠面积、长度一致（最大允许 $t$ 仍不足 $\pi/2$）。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

单位球的原面积 $A=A_R/R^2$，周长 $L=L_R/R$，角偏移 $t=\tau/R$。面积公式还原为
$$
 A_R(K_\tau)=A_R+R L_R\sin(\tau/R)
          +(2\pi R^2-A_R)(1-\cos(\tau/R)).
$$
对 $\tau$ 求导得
$L_R\cos(\tau/R)+(2\pi R^2-A_R)\sin(\tau/R)/R$，
即有量纲的偏移边界长度。再求导在 $\tau=0$ 得 $2\pi-A_R/R^2$，是无量纲的面积二阶导数。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

对 (31.3) 的长度式求导即得所列式子。由于 $L>0$、$2\pi-A=\int\kappa ds>0$，在 $0\le t<\pi/2$ 的唯一零点为
$t_*=\arctan((2\pi-A)/L)$，此前导数正、此后负。最大值由三角函数合成为 $\sqrt{L^2+(2\pi-A)^2}$。它表示外偏移边界长度的极大，而不是区域面积极大，因为长度一直为正、面积一直增加。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

由极对偶保持同类（命题 30.1），$K^*$ 有非空内点，故 $A(K^*)>0$，而由 (31.4) 得 $L(K)=2\pi-A(K^*)<2\pi$。命题 31.4 给 $2\pi-A(K)=L(K^*)>0$，因为极边界是非退化的闭正则曲线；因此 $A(K)<2\pi$。后一个面积上界也可由紧集含于某个开半球直接得到。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

全等意味着 $A(K)=A(K^*)$、$L(K)=L(K^*)$，故由任一公式 $A+L=2\pi$。球冠角半径 $\rho$ 的极球冠角半径 $\pi/2-\rho$，在 $(0,\pi/2)$ 区间上球冠面积关于半径严格递增，所以全等当且仅当 $\rho=\pi/2-\rho$，即 $\rho=\pi/4$。此时 $A=2\pi(1-1/\sqrt2)$、$L=2\pi/\sqrt2$，和为 $2\pi$。

</div>


## 第32章　随机大圆穿过球面图形的次数，为什么能给出边界长度

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

两端夹角为 $\ell=\pi/3$。取投影角 $\theta\in[0,2\pi)$，两内积符号分别为 $\cos\theta,\cos(\theta-\pi/3)$ 的符号。前者负后者正的区间为 $(\pi/2,5\pi/6)$，前者正后者负的区间为 $(3\pi/2,11\pi/6)$。两区间总长 $2\pi/3$，故概率 $1/3$；端点事件零概率。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

角弧长和为 $\pi(1/4+1/3+1/3+1/2)=17\pi/12$，故 $\mathbb E N=17/12$。在半径 $2$ 的球上实际总长度 $2(17\pi/12)=17\pi/6$，也等于 $\pi R(17/12)$，与 (32.3) 一致。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

前两条从北极出发的弧长均为 $\rho$；其余两个顶点内积为 $\cos^2\rho$，第三边长为 $\arccos(\cos^2\rho)$。所以周长为 $2\rho+\arccos(\cos^2\rho)$，穿过概率为
$$
 \frac{2\rho+\arccos(\cos^2\rho)}{2\pi}.
$$
在 $\rho\uparrow\pi/2$ 时，第三边长度趋 $\pi/2$，周长趋 $3\pi/2$，概率趋 $3/4$，即正交卦限的例子。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

一条随机大圆穿过原弧时，六次单程全都穿过同一点；反之均不穿过。故按重数计数时 $N=6X$，其中 $\Pr(X=1)=\ell/\pi$，期望为 $6\ell/\pi$；仅不同交点计数时为 $\mathbb EX=\ell/\pi$。路径长度是 $6\ell$，而图像作为集合的弧长仅 $\ell$。Crofton 公式 (32.2) 采用前者的长度和相交重数。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

对凸多边形，穿过内部的概率为 $L(K)/(2\pi)$。避开的概率等于 $A(K^*)/(2\pi)$，而由命题 30.1，$K^*$ 有非空内点，面积严格为正。因此 $L(K)/(2\pi)<1$，即 $L(K)<2\pi$。若 $K\subset H$，任何大圆穿过 $\operatorname{int}K$ 也穿过 $\operatorname{int}H$，用概率包含关系和 (32.4) 即得 $L(K)\le L(H)$，不需建立边的配对。

</div>

## 第33章　两个球面凸多边形随机转动后相交的概率，如何由面积和周长决定

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

代入 $\ell=\pi/3,m=\pi/2$，得到 $\mathbb EX=\ell m/(2\pi^2)=1/12$，以及 $\mathbb E(X\theta)=\ell m/(4\pi)=\pi/24$。在已相交条件下夹角均值为 $\pi/2$；这并不意味着该夹角在所有角度上取值等概率。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

这里 $A=B=\pi/2,L=M=3\pi/2$。每类原顶点的期望外角和为 $(2\pi-A)B/(4\pi)=3\pi/16$，共 $3\pi/8$；新交点的期望外角和为 $LM/(4\pi)=9\pi/16$。平均交集面积为 $AB/(4\pi)=\pi/16$。所以
$$
 2\pi\Pr(J_g\ne\varnothing)
 =\pi/16+3\pi/16+3\pi/16+9\pi/16=\pi.
$$
概率为 $1/2$。原顶点外角、新交点外角和交集面积都是获得该值所需的项。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

极多边形 $H^*$ 的面积为 $2\pi-M$，周长为 $2\pi-B$。代入 (33.3) 后概率是
$$
 \frac{2\pi[A+2\pi-M]-A(2\pi-M)+L(2\pi-B)}{8\pi^2}
 =\frac{4\pi^2-2\pi M+AM+2\pi L-LB}{8\pi^2}.
$$
它与原概率相加一般不为一。例如 $H$ 取自对偶的正交卦限、$K$ 不是同一大小的卦限而逐渐收缩到一点，两个概率相等且都趋 $B/(4\pi)=1/8$（由 (33.3) 交换两个形状即可得此极限），总和趋 $1/4$。因此存在足够小的非退化 $K$ 使总和不为一；极对偶不是球面集合补集。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

记新形状的面积、周长分别为 $A',L'$。面积包含直接给 $A'\ge A$；由推论 32.3 和事件包含，$L'\ge L$。差值为
$$
 \frac{(2\pi-B)(A'-A)+M(L'-L)}{8\pi^2}\ge0,
$$
因为 $B<2\pi$（$H$ 紧含于开半球）且 $M>0$。这与每一个旋转下交集非空事件的包含关系一致。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

面积放大 $R^2$ 倍、周长放大 $R$ 倍，(33.1) 变成
$$
 \mathbb E A_R(J_g)=\frac{A_RB_R}{4\pi R^2},\qquad
 \mathbb E L_R(J_g)=\frac{L_RB_R+A_RM_R}{4\pi R^2}.
$$
在 (33.3) 代入归一化量 $A=A_R/R^2,B=B_R/R^2,L=L_R/R,M=M_R/R$，即得 (33.4)。保持两个形状的角坐标不变而将球半径加倍，两个实际面积变四倍、实际周长变两倍，所以相交概率不变，平均重叠面积四倍，平均重叠周长两倍。

</div>


## 第三十四章习题解答

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

交集为一条短弧，面积为零、延伸周长 $2\ell$、Euler 特征一。两个二维凸片各具有 Euler 特征一。因此容斥给
$$
 A(K\cup H)=A+B,\qquad
 \mathcal L(K\cup H)=L+M-2\ell,\qquad
 \chi(K\cup H)=1+1-1=1 .
$$
公共边在普通二维并集中被两侧填满，故扣掉两次边长也符合几何图像。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

八个卦限的三角剖分有六个顶点（坐标轴正负方向）、十二条边及八个面，所以 $\chi=6-12+8=2$；每三角形面积 $\pi/2$，总面积 $4\pi$。每个大圆截面是整圆，其 Euler 特征零，因此 $\mathcal L(S^2)=0$。代入 (34.7)，面积平均为 $A(H)$、延伸周长平均为 $\mathcal L(H)$，Euler 特征平均为
$$
 \frac{2\pi[2A(H)+4\pi\chi(H)]-4\pi A(H)}{8\pi^2}=\chi(H).
$$
这与 $S^2\cap gH=gH$ 及旋转不变性一致。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

由弧和二维片的公式
$$
 \Pr(K\cap gH\ne\varnothing)=\frac{B}{4\pi}
        +\frac{\ell M}{4\pi^2}
   =\frac18+\frac{(\pi/3)(3\pi/2)}{4\pi^2}=\frac14.
$$
期望相交弧长为固定弧长乘随机区域覆盖一个固定点的概率，即 $\ell B/(4\pi)=(\pi/3)(1/8)=\pi/24$。延伸周长期望是它的两倍 $\pi/12$，与 (34.5) 一致。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$K$ 的面积为 $\pi$、延伸周长为 $3\pi$、Euler 特征为二；$H$ 相应为 $\pi/2,3\pi/2,1$。故平均面积为 $\pi(\pi/2)/(4\pi)=\pi/8$，Euler 特征期望为
$$
 \frac{2\pi[2(\pi/2)+\pi]-(\pi)(\pi/2)+(3\pi)(3\pi/2)}
           {8\pi^2}=1 .
$$
它还等于两个凸三角形各自与 $gH$ 相交概率 $1/2$ 的和。若两片可被同一旋转三角形同时截中，交集可能有两个分离凸分量，Euler 特征为二，不是非空指示；所以一般不能从该均值为一就判定相交事件几乎必然，须额外研究两个命中事件的重叠。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

三个弧不相交，所以延伸周长按容斥直接相加，得到 $\mathcal L(K)=2\sum_i\ell_i$，面积为零。与 $gH$ 的交集几乎必然是若干彼此不同的点，因此点数等于 Euler 特征。由 (34.7)，
$$
 \mathbb E\#(K\cap gH)
 =\frac{(2\sum_i\ell_i)(2m)}{8\pi^2}
 =\frac{m(\ell_1+\ell_2+\ell_3)}{2\pi^2}.
$$
也可将引理33.2 对三条弧各自使用，再直接对点数期望相加。

</div>

## 第三十五章习题解答

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

代 $A=4\pi a_K,B=4\pi a_H,L=2\pi\ell_K,M=2\pi\ell_H$ 于 (34.7)，得到
$$
 \mathbb E\chi(J)=\chi_Ka_H+a_K\chi_H-2a_Ka_H+\ell_K\ell_H/2.
$$
由 $\mathbb Ea(J)=a_Ka_H$，减去两倍并整理：
$$
 \mathbb Ec(J)=(\chi_K-2a_K)a_H+a_K(\chi_H-2a_H)+\ell_K\ell_H/2.
$$
这即 (35.2)。系数 $1/2$ 源于周长各除以 $2\pi$、而原 Euler 公式分母为 $8\pi^2$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

每个卦限有 $a=1/8,\ell=3/4,c=3/4$。由 (35.4)，
$$
 \mathbb Ea(I_3)=a^3=1/512,\quad
 \mathbb E\ell(I_3)=3\ell a^2=9/256,\quad
 \Pr(I_3\ne\varnothing)=37/256.
$$
所以平均面积为 $4\pi/512=\pi/128$，平均延伸周长为 $2\pi(9/256)=9\pi/128$。空交集的面积为零，故非空条件下平均面积为 $(\pi/128)/(37/256)=2\pi/37$。同理条件下平均延伸周长为 $18\pi/37$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

两弧的面积比例为零、延伸周长归一化量分别为 $\ell/\pi,m/\pi$，第三片面积比例为 $a$。在 (35.5) 中只有取两弧的双边界乘积并乘第三片面积的项非零，得到
$$
 \Pr(I_3\ne\varnothing)=\frac{\ell m\,a}{2\pi^2}.
$$
也可直接解释：两弧几乎必然不相交或交恰一个点，它们相交概率为 $\ell m/(2\pi^2)$；条件于该点，第三片独立均匀旋转覆盖它的概率即 $a$，不涉及第三片的周长。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

每个区域 $a=1/8,b=7/8,\ell=3/4,c=3/4$，故
$$
 \mathbb E a(U_2)=1-(7/8)^2=15/64,\qquad
 \mathbb E\ell(U_2)=2(3/4)(7/8)=21/16 .
$$
实际面积平均为 $15\pi/16$，延伸周长平均为 $21\pi/8$。Euler 特征由
$\mathbb Ec=2(3/4)(7/8)-(3/4)^2/2=33/32$，加 $2\mathbb Ea=15/32$，得 $3/2$。直接容斥为 $\chi(K)+\chi(H)-\mathbb E\chi(K\cap gH)=2-1/2=3/2$，相符。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

全球 $a=1,b=0,\ell=0,c=0$。式 (35.7) 的面积项立即给一；周长单指标和的每项要么从全球自身取 $\ell=0$，要么包含全球的补面积 $b=0$，故为零。$c$ 的单指标与双指标和也同样至少有一个因子全球的 $b,\ell,c$ 取零，所以 $c$ 期望为零，Euler 特征期望 $c+2a=2$。实际并集恒为球面，结果正确。含除以面积或补面积的简写在全球 $b=0$ 时没有定义，而乘积形式直接给出正确结果。

</div>


## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$\Delta=\sin^2\theta$，内积为 $a\cdot b=a\cdot c=\cos\theta,b\cdot c=\cos^2\theta$，所以 $L=(1+\cos\theta)^2>0$。故
$$
 \Omega=2\arctan\left(\frac{\sin^2\theta}{(1+\cos\theta)^2}\right)
       =2\arctan(\tan^2(\theta/2)).
$$
当 $\theta\downarrow0$，$\tan^2(\theta/2)\sim\theta^2/4$，故 $\Omega\sim\theta^2/2$，与局部平面直角三角形两直角边为 $\theta$ 的面积首项一致。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$z=1/3$ 时 $L=(9z^2-1)/2=0$，$\Delta=(3\sqrt3/2)\cdot(1/3)\cdot(8/9)=4\sqrt3/9>0$。故 $\operatorname{atan2}(\Delta,0)=\pi/2$，有向面积为 $\pi$，不需要将一个数除以零。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

$L$ 对任何顶点置换均不变；混合积在偶置换下不变，在奇置换下反号。对固定 $L$ 及非零 $\Delta$，复数 $L-i\Delta$ 是 $L+i\Delta$ 的共轭，其主辐角恰反号（它们不在负实轴上）。因此 (36.3) 循环置换不变、奇置换反号；即便 $L<0$，atan2 已保留正确象限，无需另加整圈。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

令 $u=a\cdot b,v=b\cdot c,w=c\cdot a$。Gram 矩阵的行列式等于 $\Delta^2=1+2uvw-u^2-v^2-w^2$。加上 $(1+u+v+w)^2$ 后得到
$$
 L^2+\Delta^2=2+2(u+v+w)+2(uv+vw+wu)+2uvw
 =2(1+u)(1+v)(1+w).
$$
线性无关的单位向量两两不对径，所以三个因子严格正，证明右端正，两输入不可能同时为零。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

对 $(e_1,e_2,d)$，$\Delta=1/\sqrt2$、$L=1+1/\sqrt2$，故面积 $2\arctan(1/(\sqrt2+1))=\pi/4$（用 $\tan(\pi/8)=\sqrt2-1$）。另一三角形有相同的内积和行列式，面积也为 $\pi/4$，相加 $\pi/2$ 正是整个卦限面积。

</div>

## 第三十七章习题解答

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$\det M=2$、$|Me_1|=2,|Me_2|=|Me_3|=1$，所以 $J_M(e_1)=2/8=1/4$，$J_M(e_2)=J_M(e_3)=2$。矩阵最大、最小奇异值分别 $2,1$，由 (37.6) 全局最小、最大值为 $1/4,2$；面积畸变比为八。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

正对角矩阵与其逆都保持每个坐标的符号。因此非负三坐标构成的第一卦限球面三角形映到自身、总面积仍 $\pi/2$。这并不要求内部局部面积因子为一：例如在 $M=\operatorname{diag}(2,1,1)$ 时，练习37.1 已给不同方向的面积伸缩，整个卦限的积分相等只是一种整体抵消。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

$\operatorname{tr}A=0$ 且 $x^{\mathsf T}Ax=x_1^2-x_2^2$，所以
$$
 J=1-3\epsilon(x_1^2-x_2^2)+O(\epsilon^2).
$$
在 $e_1$、$e_2$ 处分别为 $1-3\epsilon+O(\epsilon^2)$、$1+3\epsilon+O(\epsilon^2)$。对小正 $\epsilon$，沿第一方向附近面积收缩、沿第二方向附近面积扩张。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$|\det M|=c$、$|M^{-1}y|^2=y_1^2+y_2^2+y_3^2/c^2$，故
$$
 f_M(y)=\frac{1}{4\pi c\, [1+(c^{-2}-1)y_3^2]^{3/2}} .
$$
北极 $y_3=1$ 给 $c^2/(4\pi)$，赤道 $y_3=0$ 给 $1/(4\pi c)$，北极相对于赤道的比值为 $c^3$。若 $c>1$，随机方向更集中于两个极附近。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

北极保持不变，第二、第三点同样具有方位角差 $\pi/2$，新的极角 $\theta'$ 满足 $\tan\theta'=\tan\theta/c$、$0<\theta'<\pi/2$。由练习36.1，像面积为 $2\arctan(\tan^2(\theta'/2))$。若 $c>1$，则 $\theta'<\theta$，函数 $\theta\mapsto2\arctan(\tan^2(\theta/2))$ 在所述范围严格增，像面积严格减少。这也说明固定所有大圆的集合并不保证各三角面的面积保持。

</div>


## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

由 (38.3)，北极 $r=0$ 得 $\ell=3,J=9$；赤道 $r=1$ 得 $\ell=3\cdot2/10=3/5,J=9/25$；南极 $r\to\infty$ 得 $\ell=1/3,J=1/9$。尺度随 $r^2$ 严格减小，故全域长度最小 $1/3$、最大 $3$，面积最小 $1/9$、最大 $9$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

由 (38.7)，$k^2=(1/2)(4/5)/[(1/5)(1/2)]=4$，因此唯一正解为 $k=2$。对原北半球 $p=1/2$，(38.6) 给 $p'=4/5$；原南半球的像仅占全球 $1/5$。同一个放缩并不是给每块球冠乘同一个面积比例。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

代入并清分母得
$$
 f_a(f_b(h))=\frac{(1+ab)h+(a+b)}{1+ab+(a+b)h}=f_{(a+b)/(1+ab)}(h).
$$
由于 $|a|,|b|<1$，$1+ab>0$，并且 $(1+ab)^2-(a+b)^2=(1-a^2)(1-b^2)>0$，故新参数绝对值小于一。若 $a=(1-k^2)/(1+k^2),b=(1-l^2)/(1+l^2)$，代入化简，新参数为 $(1-k^2l^2)/(1+k^2l^2)$，正对应 $T_{kl}$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

像点北半球要求 $h'\ge0$。原像满足 $h+1/2\ge0$（分母恒正），即 $h\in[-1/2,1]$，原高度均匀，概率为 $3/4$。另一方面，积分 (38.8) 为
$$
 \int_0^1\frac{3}{8(1-h'/2)^2}\,dh'
 =\frac34\left[\frac1{1-h'/2}\right]_0^1=\frac34.
$$
两种方法一致。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

若处处等积，则北极的面积尺度 $k^2=1$，正数 $k$ 必为一；此时映射是恒等，充分性也成立。对任何 $k>0$，用高度变量及 (38.5)，
$$
 \int_{S_R^2}J_k dA
 =2\pi R^2\int_{-1}^1 f_a'(h)dh
 =2\pi R^2[f_a(1)-f_a(-1)]=4\pi R^2.
$$
全部面积之和相同仅给 Jacobian 的球面平均值为一，并不迫使每个点的值都等于一。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$f_M(z)=-1/z$（在扩充平面意义下），零和无穷互换，因此北极、南极互换。$M^*M=I$，奇异值均为一，(39.2) 给 $\ell\equiv1$；按推论39.4，这是一球面旋转。直接代入北图逆坐标，$-1/z=-\overline z/|z|^2$ 导致 $(X,Y,Z)\mapsto(-X,Y,-Z)$，即绕 $Y$ 轴旋转 $\pi$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$M^*M=\begin{pmatrix}1&1\\1&2\end{pmatrix}$，特征多项式为 $\lambda^2-3\lambda+1$，根 $\lambda_\pm=(3\pm\sqrt5)/2$。因两根积一，$\kappa=\sqrt{\lambda_+/\lambda_-}=\lambda_+=(3+\sqrt5)/2$。故面积极值分别为
$$
 \kappa^{-2}=(7-3\sqrt5)/2,\qquad
 \kappa^2=(7+3\sqrt5)/2.
$$
平面变换只是平移 $z\mapsto z+1$，但球面度量随坐标位置变化，球面上并非刚体旋转。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

原弦长由 (39.4) 为 $2R/\sqrt2=\sqrt2R$，像点为 $0,2$，弦长为 $4R/\sqrt5$。尺度 $\ell(0)=2,\ell(1)=4/5$，则 (39.5) 给 $\sqrt{8/5}\cdot\sqrt2R=4R/\sqrt5$，完全一致。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

由行列式乘法，
$$
 \ell_{MN}([v])=
 \frac{|\det M\det N|\|v\|^2}{\|MNv\|^2}
 =\frac{|\det M|\|Nv\|^2}{\|MNv\|^2}
    \frac{|\det N|\|v\|^2}{\|Nv\|^2}.
$$
这恰是两个局部因子的乘积。因此全域最大至多为 $\kappa_M\kappa_N$；取等要求存在某点使 $N$ 在该点取最大且 $M$ 在其像点也取最大。若极值点不这样对齐，复合最大值可以严格较小，例如 $M=N^{-1}$ 时复合为恒等。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

令 $k(1+r^2)=1+k^2r^2$，因 $k\ne1$ 化为 $r^2=1/k$，即 $r=1/\sqrt k$。高度公式给 $h=(1-r^2)/(1+r^2)=(k-1)/(k+1)$。这条纬圈的局部长度和面积尺度确实为一，但北极尺度为 $k$、南极尺度为 $1/k$，故整球并不等积。真尺度圆只是局部无长度变形的点集。

</div>


## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$\phi_j=\pi j/2$，二次谐波在四点的值为 $1,-1,1,-1$，平均零，与连续平均一致。四次谐波在四点均为一，离散平均一，与连续平均零不一致。这验证最高频小于 $m$ 的充分条件，不可对任意同次数以上谐波随意延伸。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

$x^2y^2z=(1-z^2)^2z\cos^2\phi\sin^2\phi$，而 $\cos^2\phi\sin^2\phi=\sin^2(2\phi)/4$ 的平均为 $1/8$，故经度平均为 $z(1-z^2)^2/8$，为五次多项式。$x^3z^2$ 对 $\cos\phi$ 反号的变换积分为零。三点 Gauss–Legendre 精确至五次，故两个结果都可精确积分；第一式为奇函数，积分也恰为零。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

$t=5$，需 $m>5$、$2n-1\ge5$。取最小 $m=6,n=3$，总节点数十八。一般高度权重并非相同，因此不声称这是十八个等权节点的五次设计。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

高度均为 $\pm1/\sqrt3$，故每个节点 $z^2=1/3$。纬圈半径平方 $2/3$，四个经度上 $x^2$ 依次为 $2/3,0,2/3,0$，平均 $1/3$；$y^2$ 恰交换位置，平均亦为 $1/3$。三个平均之和一，吻合球面单位半径约束。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

$\lfloor t/2\rfloor=4$，故下界 $(4+1)^2=25$。直接乘积规则可取 $n=5,m=9$（$2n-1=9\ge8,m=9>8$），有四十五个节点。下界只提供必要条件，不能由此认定存在恰二十五节点的规则。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$\mathbb EZ^6=\tfrac12\int_{-1}^1z^6dz=1/7$。由交换对称性 $\mathbb EX^6=1/7$、$\mathbb EX^4Y^2=\mathbb EX^4Z^2$。对 $X^4(X^2+Y^2+Z^2)=X^4$ 取期望，得 $1/7+2\mathbb EX^4Y^2=1/5$，故混合矩为 $1/35$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

四个符号模式 $(+,+,+),(+,-,-),(-,+,-),(-,-,+)$，实际坐标都除以 $\sqrt3$。$X$ 的符号两正两负，平均零；$XY$ 的符号两正两负，平均零；每个 $XYZ=1/(3\sqrt3)$，平均同值而球面连续平均为零。三个平方矩均为 $1/3$，其余一次及二次交叉矩也由符号枚举为零，故二次精确而三次失败。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

由 $\varphi^2=\varphi+1$，得 $\varphi^4=(\varphi+1)^2=3\varphi+2$。于是 $5(1+\varphi^4)=5(3\varphi+3)=15\varphi+15$；而 $3(1+\varphi^2)^2=3(\varphi+2)^2=3(5\varphi+5)=15\varphi+15$，确相等。因此二十面体纯第四矩 $(1+\varphi^4)/[3(1+\varphi^2)^2]=1/5$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

十四点等权等价于混合比例 $6/14=3/7$ 与 $8/14=4/7$。纯第四矩为 $(3/7)(1/3)+(4/7)(1/9)=1/7+4/63=13/63$，不等于 $1/5$（差 $2/315$）。故该等权并集甚至不达到四次，更非五次设计。这说明权重选择不能仅依据两集合节点数量。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

$t=7$ 时取 $s=3$，反足规则由 (41.5) 至少需 $(3+1)(3+2)=20$ 个不同节点。若不要求反足，(40.8) 给至少 $(3+1)^2=16$ 个节点。这两条都是必要条件，而不是节点数最优的存在性结论。

</div>


## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$d_s=\binom{s+2}{2}$，当 $s=0,1,2,3$ 依次为 $1,3,6,10$。节点下界 $N\ge2d_s$ 分别为 $2,6,12,20$，对应奇次数 $1,3,5,7$。虽然 $s=0$ 只有常数函数，奇因子仍使任一个一般位置半球至少拥有一个节点。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

令半球正向为 $a$，仅有两个正半球节点 $u_1,u_2$。由于 $\mathbb R^3$ 中两个向量最多张成二维空间，存在非零 $b$ 同时垂直于二者，因此 $P(u)=b\cdot u$ 在两个正半球节点为零且不恒零。$(a\cdot u)P(u)^2$ 为奇的三次函数，其真实积分零，由三次精确性其离散积分零。正半球项都消失，剩余项非正且系数严格负（正权、无赤道点），只能在所有负半球点也有 $P=0$。所以全节点 $P$ 都为零。对二次的平方精确性会给 $\int P^2d\sigma=0$，但由二阶矩 (41.1) 该积分为 $|b|^2/3>0$，矛盾。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

设节点 $u,v$ 权重 $p,1-p$ 且均正。由均匀球面的一次矩为零，$pu+(1-p)v=0$。取两端范数得 $p=1-p$（因为两节点范数为一），即 $p=1/2$，继而 $v=-u$。零阶矩给权重和一，已使用；反过来任意反足两点等权显然一次精确。与定理42.2和42.4在 $s=0$ 时的结论完全一致。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

原证明选 $P$ 在正半球消失后，利用
$\sum_{i\in I_-}w_i(a\cdot u_i)P(u_i)^2=0$。
如果部分权重负，$w_i(a\cdot u_i)$ 可能为正，求和中的不同符号项可相互抵消，不能推出每个平方为零。如果允许赤道节点，则这些点的 $(a\cdot u_i)P(u_i)^2$ 总为零，即使 $P$ 在该点不消失。因此即便负半球所有点均消失，也无法推出 $P$ 在全部节点消失，后续平方精确性矛盾的关键条件缺失。选取一般位置方向与严格正权分别排除了这两种问题。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

由齐次性 $P(-v_j)=(-1)^sP(v_j)$，切换该代表只是在取值映射对应的一行乘 $(-1)^s$（若 $s$ 为偶数则不变，为奇数则取负），这是一维非零标量变化，不妨碍可逆性。定理42.4证明的是 $v_j$ 与 $-v_j$ 两节点的权重相等；切换代表只是交换这两个标签，仍为同一结论。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

对角处 $z=1$。故 $\mathcal V_1$ 的核值为三，$\mathcal P_1$ 为四，$\mathcal V_2$ 为 $15/2-3/2=6$，$\mathcal P_2$ 为 $15/2+3-3/2=9$，分别是各自维数。由定理43.1的 $w_iK(u_i,u_i)=1$，紧规则的节点（奇次反足规则为节点对的总权）恰为对角值的倒数。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

核零条件给 $u_i\cdot u_j=-1/3$ 对 $i\ne j$，故弦长平方为
$|u_i-u_j|^2=2-2u_i\cdot u_j=8/3$。由 Gram 矩阵，
$$
 \left|\sum_{i=1}^4 u_i\right|^2
 =4+2\binom42(-1/3)=0,
$$
所以向量和为零。这也直接核对其一次矩等于球面均值零。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$\mathcal V_2$ 的核仅依赖 $(v_i\cdot v_j)^2$，切换代表的符号只可能改变内积符号，不改变平方。因此 (43.7) 及零核条件不变；加上反足点后每一对仍为 $\{v_i,-v_i\}$，节点全集和其等权也不变，故所得十二点规则无任何改变。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

代入 $a=(-1+\sqrt6)/5,b=(-1-\sqrt6)/5$，
$$
 5(1+ka+(8-k)b)
 =5-8+(2k-8)\sqrt6.
$$
令其为零得 $k=4+3/(2\sqrt6)=4+\sqrt6/4$。由于 $\sqrt6$ 无理，该数不可能是整数，而 $k$ 是八个点中满足某夹角条件的节点数，必为整数。因此九节点的假设矛盾。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

因为 $\mathcal P_1$ 维数为四，而两个空间函数乘积次数至多二，所以六点的正八面体规则满足 (43.3)。但此时取值阵有六行、四列，$F^{\mathsf T}F=I_4$ 不意味着 $FF^{\mathsf T}=I_6$，事实上后者的秩最多四。故不能推断不同行彼此正交。具体对 $u_i=e_1,u_j=e_2$，$z=e_1\cdot e_2=0$，所以 $K_{\mathcal P_1}(e_1,e_2)=1+3z=1\ne0$。这说明两个核值为零是紧节点数情形的约束，不是所有精确规则的普遍性质。

</div>


## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

由权重和一，$G=\Phi(u)\Phi(u)^{\mathsf T}$，其秩一非零特征值为 $\|\Phi(u)\|^2=d$，其他 $d-1$ 个为零。因此 $\mathcal E=\operatorname{tr}G^2=d^2$，缺口 $D=d^2-d$。单纯重复同一方向不会增加观测函数空间的秩。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$d=4$、$N=3$，由 (44.10) 得 $D\ge16/3-4=4/3$。若 $N=2$，同一式给 $D\ge16/2-4=4$。这些界不要求节点的方向分布或权重相等，只依赖秩及总迹。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

取 $\varepsilon=\sqrt D\le1/10$。由 (44.7)，$w_i\le(1+1/10)/4=11/40$。若 $N=d=4$，由 (44.9) 得 $w_i\ge(1-1/10)/4=9/40$，且
$$
 |K(u_i,u_j)|\le\frac{4/10}{9/10}=\frac49,\qquad i\ne j .
$$
这是对所有不同节点对的统一界。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$d=4$，等权时由 (44.12)，$\mathbb E D=4(4-1)/N=12/N$。$N=16$ 时为 $3/4$，$N=32$ 时为 $3/8$，因此节点数倍增使平均平方核缺口减半。并不能据此断言每次具体样本的缺口一定减半。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

取基 $\phi_j(u)=\sqrt3 u_j$，等权 $1/3$，三个节点的 $\Phi$ 分别为 $\sqrt3 e_i$，所以 $G=(1/3)\sum_i3 e_i e_i^{\mathsf T}=I_3$，得 $\mathcal E=3,D=0$。它准确积分所有线性乘线性的二次齐次函数，但是单独线性函数 $u_1$ 的离散均值为 $1/3$，球面均值为零，因此不具备含常数空间 $\mathcal P_1$ 所要求的全部配对精确性。原因是常数不属于 $\mathcal V_1$。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$N=d+1=4$，每权 $1/4$，由 (45.2) 有 $v_i^2=1-3/4=1/4$，故 $v_i=\epsilon_i/2$。对不同节点，
$K(u_i,u_j)=-v_iv_j/\sqrt{(1/4)(1/4)}=-\epsilon_i\epsilon_j$，其绝对值为一。若空间含常数，(45.7) 给 $\sum_i\epsilon_i=0$，所以两正两负。若不含常数，不能直接推断这种符号数量平衡。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

$\mathcal P_s$ 含常数，且 $2s$ 次精确规则对 $\mathcal P_s$ 的任意两函数乘积精确。若 $s$ 为奇数，则 $s+1$ 为偶数，$d=(s+1)^2$ 为偶数，$d+1$ 为奇数。命题45.2在等权且一额外节点的情况下要求 $d+1$ 为偶数，矛盾，所以此节点数的等权规则不可能。这并不排除不等权或更多节点的规则。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

三个权重都严格小于 $1/d$，故 (45.2) 给三个补空间坐标均非零。将
$K(u_i,u_j)=-v_iv_j/\sqrt{w_iw_j}$ 及另外两对对应式相乘，得
$$
 K(u_i,u_j)K(u_j,u_k)K(u_k,u_i)
       =-\frac{v_i^2v_j^2v_k^2}{w_iw_jw_k}<0.
$$
若例如 $w_i=1/d$，则 $v_i=0$，与该节点相连的两个核都为零，因此乘积为零。这严格区分两类情况。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

赤道三点的外积和为 $\operatorname{diag}(3/2,3/2,0)$，极点的外积和为 $\operatorname{diag}(0,0,2)$。等权 $1/5$ 的离散二次矩为 $\operatorname{diag}(3/10,3/10,2/5)$，不等于 $I_3/3$。若极点权 $a$、赤道权 $b$，则需 $2a=1/3,(3/2)b=1/3$，解为 $a=1/6,b=2/9$，二者正且 $2a+3b=1$。这些点的一次矩自动为零，因此所有二次以下多项式均精确。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

题给权重有三个 $1/4$、两个 $1/8$，次序不重要。前三个重权点根号因子 $\sqrt{w_i(1-4w_i)}=0$，两个轻权点根号相等，可选择相反符号抵消，故 (45.9) 成立。三个重权点的补坐标为零，故重权点与一切不同节点（包括另两个重权点）的核为零。由于 $K(u,v)=1+3u\cdot v$，三个重权点 Gram 矩阵对角一、非对角 $-1/3$，为正定，故这三个向量构成 $\mathbb R^3$ 的基。每一个轻权点都必须与三者的内积等于 $-1/3$；这个可逆线性系统的解至多一个，两个轻权点必重合。不可能有五个互异节点的精确规则。

</div>


## 第四十六章习题解答

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

系数 $a=(1,-2,1)$ 的和为零，且 $0-2+2=0$，所以对基 $1,x$ 的矩均为零。正系数处的最小权重比为 $1/3$，取 $t=1/3$ 得新权 $(0,1,0)$，也就是只保留节点 $1$。原常数矩为一、一次矩 $(0+1+2)/3=1$，新规则仍给一和一。原二次矩 $(0+1+4)/3=5/3$，新二次矩为一，已不相同。因为消元只针对基 $1,x$，不要求保持 $x^2$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

赤道点写成 $(x,y,0)$，所以 $\mathcal P_1$ 的取值向量 $(1,x,y,0)$ 限制于仿射维数二的平面。由定理46.2 可取不超过三点，均在支撑中。均匀赤道测度的一阶坐标积分为零，选角度 $0,2\pi/3,4\pi/3$ 的三点，每点权 $1/3$，其向量和为零、权重和一。故常数和全部三个坐标都精确，线性性给整个 $\mathcal P_1$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

直接预算为 $(t+1)^2$，$t=4$ 时 $25$，$t=5$ 时 $36$。反足构造中两者均有 $m=\lfloor t/2\rfloor=2$，偶子空间维数 $d_+=(2+1)(2\cdot2+1)=15$，反足配对后节点数最多 $30$。因此保持对称的专门预算在五次时比直接预算更小，在四次时反而较大。这里比较的是保证上界，而不是最少节点数，更不说明一般四次规则必需二十五或三十节点。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

在 $x_s=s/\sqrt3$ 上，
$f(x_s)=s_1s_2s_3/(3\sqrt3)$。八点正、负符号积各四个，等权平均为零。消元后只保留符号积为负的四点，各给 $f=-1/(3\sqrt3)$，故新规则的积分值为 $-1/(3\sqrt3)$。球面均匀积分本来因反足奇性为零，但消元只保证保持 $\mathcal P_2$ 的矩，三次函数 $f$ 不在该空间内，所以并无矛盾。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

令 $K=\operatorname{supp}\mu$，连续性和紧性给支撑上最小值 $a=f(x_a)$ 和最大值 $b=f(x_b)$，令 $c=\int f\,d\mu$，则 $a\le c\le b$。当 $a<b$，取节点 $x_a,x_b$，权重为 $(b-c)/(b-a)$、$(c-a)/(b-a)$，权重非负且和为一，加权 $f$ 值为 $c$。零权项可删去；当 $a=b$ 时任取一个支撑点。更一般地，一个节点精确的充要条件是 $c\in f(K)$，因为单节点的权只能为一，必须且只需 $f(x)=c$。例如 $K$ 连通时 $f(K)$ 是包含两端点的区间，因而一个节点足够。

</div>

## 第四十七章习题解答

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

用第47.1节的变量 $u=(1+x\cdot y)/2$。弦距平方 $4(1-u)$，故 $\delta>r$ 等价于 $u<1-r^2/4$。由于核测度在 $u$ 上的密度为 $(M+1)u^M$，

$$
 \int_{\{\delta>r\}}K_M(x,y)\,d\sigma(y)
   =(M+1)\int_0^{1-r^2/4}u^M\,du
   =(1-r^2/4)^{M+1}.
$$

端点 $r=0,2$ 分别给一和零（单点事件的面积为零）。若 $r>0$，由 (47.3) 的二阶矩界，该质量至多 $4/((M+2)r^2)$，还可与一取较小值。精确表达在固定 $0<r<2$ 时随 $M$ 指数衰减，而粗界只以 $1/(M+2)$ 衰减。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

代入 $\beta=1/2,L=3,t+2=64$，(47.9) 给

$$
 2L\left(\frac4{t+2}\right)^{1/4}
   =6(1/16)^{1/4}=3 .
$$

这是对任意满足该 Hölder 常数的函数以及任意该精确次数的正求积的保证界，不是实际误差必须等于三。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

由 (47.1)，$K_M(x,y)=K_M(y,x)$，所以交换变量后 (47.2) 给 $\int K_M(x,y)d\sigma(x)=1$。因 $f$ 与核连续且球面紧，双重积分可交换，

$$
 \int A_M f(x)\,d\sigma(x)
   =\int f(y)\left(\int K_M(x,y)\,d\sigma(x)\right)d\sigma(y)
   =\int f(y)\,d\sigma(y).
$$

一次齐次函数 $b\cdot y$ 在均匀球面上积分为零。缩放它后积分仍为零，故 (47.11) 并不违反积分保持；函数逐点不同与积分相同可以同时成立。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

对任意 $p\in\mathcal P_t$，由精确性消去多项式项，且 $Q_t$ 的绝对权重和不超过 $C$，故 $|Q_tf-\int f\,d\mu|\le(C+1)\|f-p\|_\infty$。取 $p=A_t f$，由定理47.1 一致误差趋零，所以求积收敛。若 $f$ 为 $L$-Lipschitz，(47.7) 给 $2L/\sqrt{t+2}$ 的一致误差，故积分误差不超过 $2(C+1)L/\sqrt{t+2}$。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

用 (47.11) 取 $M=3,b=(0,0,1)$，得 $A_3f=(3/5)f$。单位球上 $|y_3|$ 的最大值一，故一致误差为 $2/5$。因为 $f\in\mathcal P_1\subseteq\mathcal P_3$，直接用 $Q_3$ 积分时由精确性知误差严格为零。核逼近的目的在于给一般连续函数构造某个多项式，并不保证对低次多项式原样保持；求积的精确性则正是要求对有限多项式空间保持积分。

</div>


## 第四十八章习题解答

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

模平方为 $\sum_{j,l=0}^{m-1}e^{i(j-l)\theta}$。对于固定差 $k\ge0$，符合 $j-l=k$ 的有序对恰有 $m-k$ 个；负差具有同样数量。零差总项为 $m$，对 $1\le k<m$ 将正、负差配对得到 $(m-k)(e^{ik\theta}+e^{-ik\theta})=2(m-k)\cos(k\theta)$，相加为 (48.2)。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

$m=2$ 时模平方 $|1+e^{i\theta}|^2=2+2s$，所以 $q_2=4(1+s)^2$。由归一化极坐标，$Z_2=\tfrac12\int_{-1}^1 4(1+s)^2ds=16/3$，故 $K_2(x,y)=(3/4)(1+x\cdot y)^2$。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

未归一化二阶矩至多
$$
 \frac12m^4\int_0^{1/m}\theta^3d\theta+
 \frac{\pi^4}2\int_{1/m}^\pi\theta^{-1}d\theta
 =\frac18+\frac{\pi^4}2\log(\pi m).
$$
除以 $Z_m\ge8m^2/\pi^5$，得上界
$\tfrac{\pi^5}{8m^2}\bigl(\tfrac18+\tfrac{\pi^4}2\log(\pi m)\bigr)$，确为 $O(m^{-2}\log(m+1))$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

弧距正是 $\theta$。因此
$|\mathcal J_m f(x)-f(x)|\le L\int\theta K_m\,d\sigma\le LC_1/m$，无需将弧距改写成弦距。取 $m=1+\lfloor t/2\rfloor$，则 $2(m-1)\le t$ 且 $m\ge t/2$，从而误差至多 $2LC_1/t$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

由核非负，非负函数乘核后的积分仍非负，所以 $\mathcal J_m f\ge0$。若 $f(x)=c$ 恒定，则 $\mathcal J_m f(x)=c\int K_m(x,y)d\sigma(y)=c$；所有 $m$ 的误差都恰为零。

</div>

## 第四十九章习题解答

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

对任意固定 $y$，$x\mapsto K_m(x,y)$ 的次数至多 $2(m-1)\le t$，故
$$
 \sum_iw_iK_m(x_i,y)=\int K_m(x,y)d\sigma(x)=1.
$$
对第二坐标的任意 Borel 集 $B$，(49.1) 的边缘质量为 $\int_B \sum_iw_iK_m(x_i,y)d\sigma(y)=\sigma(B)$，所以整个测度相等。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

次数条件 $2(m-1)\le9$ 等价于 $m\le 11/2$，故最大的整数 $m=5$。由 (49.2)，耦合平均弦距不超过 $C_1/5$，一阶 Wasserstein 距离也至多此数。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

在均匀概率测度下 $u\cdot y$ 均匀于 $[-1,1]$。边界层对应区间 $[h-\delta,h+\delta]\cap[-1,1]$，长度不超过 $2\delta$，乘均匀密度 $1/2$ 即概率不超过 $\delta$。若 $h=1$ 或 $-1$，且 $\delta\le1$，长度仅为 $\delta$，概率为 $\delta/2$，同样满足上界。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

唯一耦合是 $\delta_x\otimes\sigma$。令 $s=x\cdot y$，它在第二边缘均匀于 $[-1,1]$，则弦距均值为
$$
 \frac12\int_{-1}^1\sqrt{2-2s}\,ds=\frac43.
$$
与 (49.5) 在 $N=1$ 得出的 $4/3$ 相等，所以此情形下界取得。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

令 $m=1+\lfloor t/2\rfloor$，定理49.1 给 $W_1\le C_1/m$，定理49.3 给 $4/(3\sqrt N)\le W_1$，故 $N\ge16m^2/(9C_1^2)$。因 $m\ge t/2$，可再写为 $N\ge4t^2/(9C_1^2)$，这是一个显式但不追求最优常数的二次增长下界。

</div>
