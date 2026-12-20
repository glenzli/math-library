# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 令 $m=P/4$。由定义 1.1，有 $a+b=2m$，故可写成 $a=m+t$、$b=m-t$。两条边都至少长 $\ell$，恰好等价于 $|t|\le m-\ell$。由命题 1.2，
$$
A=m^2-t^2.
$$
所以面积的取值范围包含在区间
$$
\left[m^2-(m-\ell)^2,\ m^2\right]
=\left[\ell(P/2-\ell),\ P^2/16\right]
$$
内。反过来，给定该区间内的任意数 $B$，取 $t=\sqrt{m^2-B}$。此时 $0\le t\le m-\ell$，对应边长满足要求，面积恰为 $B$，所以整个区间都能取到。

上端点在 $t=0$ 时取到，即两条边都长 $P/4$。下端点在 $|t|=m-\ell$ 时取到，即一条边长 $\ell$，另一条边长 $P/2-\ell$。若 $\ell=P/4$，两个端点重合，只有正方形可行。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 令 $s=P/2$，把指定的边记为 $a=d$。由定义 1.4 后的坐标对应，$x=s-d$，且 $y+z=d$。要使三项都为正，必须有 $0<d<s$。反过来，若 $0<d<s$，取 $y=z=d/2>0$，便得到一组总和为 $s$ 的正坐标，所以条件充分。

在可行情形下，由引理 1.5，
$$
A^2=s(s-d)yz.
$$
因为 $s(s-d)>0$，最大化面积等价于最大化 $yz$。两项都为正且和为 $d$，可用命题 1.2 比较周长为 $2d$ 的矩形：$yz\le d^2/4$，等号当且仅当 $y=z=d/2$。因此最大面积为
$$
\frac d2\sqrt{s(s-d)},
$$
取到它的边长为 $a=d$、$b=c=s-d/2=(P-d)/2$。

若 $d=s$，则 $x=0$，原模型中没有可行三角形。在定义 1.8 的放宽模型中，任取 $y,z\ge 0$ 且 $y+z=s$ 都可行，此时 $a=b+c=s$。这些点都在退化边界上，由命题 1.9，它们的面积均为零。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 对任意周长为 $P$、面积为 $A_0$ 的矩形，命题 1.2 给出 $A_0\le P^2/16$，因此 $P\ge 4\sqrt{A_0}$。边长为 $\sqrt{A_0}$ 的正方形达到这个周长。命题 1.2 的等号条件还说明，只有正方形能达到。

对任意周长为 $P$、面积为 $A_0$ 的三角形，命题 1.6 给出
$$
A_0\le \frac{\sqrt{3}}{36}P^2,
\qquad\text{所以}\qquad
P\ge \sqrt{12\sqrt{3}\,A_0}.
$$
取周长恰为 $\sqrt{12\sqrt{3}\,A_0}$ 的等边三角形，由命题 1.6 的等号条件，其面积正好是 $A_0$，也只有等边三角形能达到这个最小周长。

三角形的最小周长与矩形的最小周长之比为 $3^{3/4}/2$。其四次方为 $27/16>1$，所以围出同样的面积，最省绳的三角形仍比最省绳的矩形用绳更多。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 令 $s=P/2$。若 $0<\ell\le P/4$，例题 1.10 中的三角形每条边都长于 $P/4$，因此满足本题的边长限制，而面积可以趋于零。由于非退化三角形的面积为正，下确界是 $0$，不能取到。

现在设 $P/4<\ell\le P/3$。三边和为 $P$ 且每条边至少长 $\ell$，所以任一边至多长 $P-2\ell<s$。按定义 1.4 后的坐标判定，这样的边长组都满足严格的三角不等式。写成
$$
a=\ell+u,\qquad b=\ell+v,\qquad c=\ell+w,\qquad
u,v,w\ge0,\quad u+v+w=T=P-3\ell.
$$
令 $M=s-\ell$，则 $M-T=2\ell-s>0$。由引理 1.5，
$$
A^2=s(M-u)(M-v)(M-w).
$$
利用恒等式
$$
(M-u)(M-v)=M(M-u-v)+uv,
$$
以及 $M-w>0$，可得
$$
(M-u)(M-v)(M-w)
\ge M(M-u-v)(M-w)
\ge M^2(M-T).
$$
第二个不等式是对 $u+v$ 和 $w$ 再用一次同一恒等式。第一个等号要求 $uv=0$，第二个等号要求 $(u+v)w=0$。由于 $u,v,w$ 非负，两者同时成立，当且仅当至多一项非零。

因此面积的下确界为
$$
(s-\ell)\sqrt{s(2\ell-s)}.
$$
它在边长为 $(\ell,\ell,P-2\ell)$ 及其排列时取到。这个边长组满足下限与总和要求，且三边都小于 $s$，所以确实是非退化三角形。若 $\ell=P/3$，三边都等于 $\ell$，上述取等条件仍然成立。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 设围矩形的绳长为 $p$，则 $0<p<P$，围三角形的绳长为 $P-p$。由命题 1.2 和命题 1.6，以及第 1.3 节的比较 $\sqrt{3}/36<1/16$，面积之和满足
$$
A_{\text{矩形}}+A_{\text{三角形}}
\le \frac{p^2}{16}+\frac{\sqrt{3}}{36}(P-p)^2
\le \frac{P^2-2p(P-p)}{16}
<\frac{P^2}{16}.
$$
最后一步用到两段绳长均为正，因此这个上界不能取到。

要验证它是上确界，取 $0<\varepsilon<P$，用长 $P-\varepsilon$ 的一段围正方形，用长 $\varepsilon$ 的一段围等边三角形。两个图形都非退化，面积之和恰为
$$
\frac{(P-\varepsilon)^2}{16}+\frac{\sqrt{3}}{36}\varepsilon^2.
$$
令 $\varepsilon\to0^+$，这个和趋于 $P^2/16$。因此上确界确为 $P^2/16$，但没有最大值。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 由命题 2.2，充分小的 $|t|$ 下，$\gamma_t$ 正则、简单、正向。由于 $\kappa$ 有界，还可把区间缩小，使 $1+t\kappa(s)>0$ 对所有 $s$ 成立。将 $f=1$ 代入式 (2.5)，速度的模就是 $1+t\kappa(s)$，所以
$$
P(\gamma_t)=\int_0^L(1+t\kappa)\,ds=L+tK.
$$
将 $h=t$ 代入式 (2.4)，得到
$$
A(\gamma_t)=A(\gamma)+tL+\frac12t^2K.
$$
后一式在这段区间内求导，得到 $L+tK$，正好等于 $P(\gamma_t)$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 初始速度为 $a$，故法向速度为 $f=a\cdot n$。由闭合性，$\int_0^L T\,ds=\gamma(L)-\gamma(0)=0$。把这个等式顺时针旋转直角，得到 $\int_0^L n\,ds=0$，再与 $a$ 点乘便有 $\int_0^L f\,ds=0$。由式 (2.1) 和 $T$ 的周期性，
$$
\int_0^L\kappa f\,ds=-a\cdot\int_0^L T'\,ds
=-a\cdot\bigl(T(L)-T(0)\bigr)=0.
$$

在圆上可取 $n(s)=(\cos(s/R),\sin(s/R))$。写 $a=(a_1,a_2)$，则 $f=a_1\cos(s/R)+a_2\sin(s/R)$。在一圈上，正弦和余弦的平方积分都为 $\pi R$，乘积积分为零，故 $\int_0^L f^2\,ds=\pi R|a|^2$。由命题 2.2 和式 (2.4)，利用 $\kappa=1/R$，得到
$$
A(\gamma_t)=\pi R^2+\frac{\pi}{2}|a|^2t^2.
$$
对充分小的非零 $t$，面积严格增加，因而 $\gamma_t$ 的像不是原圆的平移。两种改动有相同的初始法向速度，却不是同一条变形路径。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 因为 $m$ 是正整数，一圈上有 $\int_0^L f\,ds=0$ 和 $\int_0^L f^2\,ds=\pi R$。用式 (2.4) 和圆的曲率 $1/R$，得到 $A(\gamma_t)=\pi R^2+\pi t^2/2$。命题 2.6 中的伸缩因子为
$$
c(t)=\left(1+\frac{t^2}{2R^2}\right)^{-1/2},
\qquad c(0)=1,\quad c'(0)=0,\quad c''(0)=-\frac1{2R^2}.
$$

对式 (2.5) 的平方根在零处求两次导。平方根内的函数在零处取值为 $1$，一、二阶导数分别为 $2\kappa f$ 和 $2(\kappa^2f^2+(f')^2)$，故平方根的二阶导数为 $(f')^2$。充分小的 $|t|$ 下速度一致远离零，二阶导数也连续，可以在积分号下求导。于是
$$
\left.\frac{d^2}{dt^2}P(\gamma_t)\right|_{t=0}
=\int_0^L(f')^2\,ds=\frac{\pi m^2}{R}.
$$
伸缩后 $P(\widehat\gamma_t)=c(t)P(\gamma_t)$。利用 $c'(0)=0$ 和 $P(\gamma)=2\pi R$，得
$$
\left.\frac{d^2}{dt^2}P(\widehat\gamma_t)\right|_{t=0}
=\frac{\pi m^2}{R}-\frac{2\pi R}{2R^2}
=\frac{\pi}{R}(m^2-1).
$$
一阶导数由式 (2.3) 和 $c'(0)=0$ 得到，等于零。因此 $m\ge2$ 时，二阶泰勒展开给出充分小的非零 $t$ 下周长严格增加。$m=1$ 时二阶导数也为零，不能用这项计算判断高阶变化。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 由曲率连续性，在 $U_1,U_2$ 内分别取包含 $s_1,s_2$ 的较小开弧 $I_1,I_2$，使 $\inf_{I_1}\kappa>\sup_{I_2}\kappa$。各取一个非负光滑函数 $g_i$，使其支集包含在 $I_i$ 中，且 $\int_0^L g_i\,ds=1$。例如，可把函数
$$
b(x)=
\begin{cases}
\exp\bigl(-1/(1-x^2)\bigr), & |x|<1,\\
0, & |x|\ge 1
\end{cases}
$$
平移缩放到 $I_i$ 内的一个闭子区间，再除以它的积分。这个函数的各阶导数在端点内侧都趋于零，因为指数因子比 $1-x^2$ 的任意正幂衰减得更快，故零延拓是光滑的。

在低曲率弧段外推，在高曲率弧段内收。具体取
$$
\eta_t=\gamma+(t g_2-u(t)g_1)n.
$$
记 $\alpha=\tfrac12\int_0^L\kappa g_1^2\,ds$，$\beta=\tfrac12\int_0^L\kappa g_2^2\,ds$。由于两函数支集不交，式 (2.4) 的面积差为 $t-u+\beta t^2+\alpha u^2$，没有交叉项。令 $q(t)=t+\beta t^2$，并取
$$
u(t)=\frac{2q(t)}{1+\sqrt{1-4\alpha q(t)}}.
$$
根号内在零处为 $1$，所以此式在充分小的 $|t|$ 下光滑，且 $u(0)=0$、$u'(0)=1$。直接相乘可验得 $u(1-\alpha u)=q$，包括 $\alpha=0$ 的情形。因此面积差等于零。

因为 $t$ 和 $u(t)$ 都趋于零，$\eta_t$ 的位置和一阶导数一致趋近 $\gamma$ 和 $T$。命题 2.2 保证在充分小的区间内各条曲线仍正则、简单、正向，因而上述面积计算确实适用。两函数在 $U_1\cup U_2$ 外都为零，所以那些参数点始终不动。最后，由命题 2.4，
$$
\left.\frac{d}{dt}P(\eta_t)\right|_{t=0}
=\int_0^L\kappa(g_2-g_1)\,ds
\le \sup_{I_2}\kappa-\inf_{I_1}\kappa<0.
$$
由导数的定义，对充分小的正 $t$，周长严格小于原周长。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 伸缩映射是全平面上的光滑微分同胚，初速度为 $V(z)=z$。记 $C=\cos\theta$、$S=\sin\theta$。在原圆周上，
$$
z=(1+C,-2+S),\qquad n=(C,S),\qquad ds=d\theta,
$$
所以 $v=z\cdot n=1+C-2S$。以下撇号均表示在 $t=0$ 求导。由式 (3.2)，
$$
\begin{aligned}
M_{00}'&=\int_0^{2\pi}(1+C-2S)\,d\theta=2\pi,\\
M_{10}'&=\int_0^{2\pi}(1+C)(1+C-2S)\,d\theta=3\pi,\\
M_{01}'&=\int_0^{2\pi}(-2+S)(1+C-2S)\,d\theta=-6\pi,\\
M_{20}'&=\int_0^{2\pi}(1+C)^2(1+C-2S)\,d\theta=5\pi.
\end{aligned}
$$
这里 $C^2$、$S^2$ 的积分各为 $\pi$，而 $C$、$C^3$ 及 $S$ 乘任意 $C$ 的多项式在一整圈上的积分为零。特别地，最后一项中除常数 $1$ 和 $3C^2$ 之外的项都积分为零。

原面积是 $\pi$，由圆盘关于圆心对称可知 $c(0)=(1,-2)$。用式 (3.3)，或直接对一阶矩除以面积求导，得到
$$
c'(0)=\frac{(3\pi,-6\pi)-2\pi(1,-2)}{\pi}=(1,-2).
$$
这也与圆心随伸缩走到 $e^t(1,-2)$ 相符。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 映射保持极角不变，把半径 $r$ 换成 $r_t=(1-t)r+2t$。在给定的邻域和时间范围内，$1-t>0$，且 $r_t>1/2+3t/2>0$。半径严格递增，逆变换用 $r=(r_t-2t)/(1-t)$ 恢复半径，并保持极角不变。由于原半径和像半径都远离零点，给出的径向映射及其逆在各自的开集上光滑，并且 $\Phi_0$ 是恒等映射，符合定义 3.1。

初速度为 $V(z)=(2-r)z/r$。外圈 $r=2$ 上，$V=0$，所以 $v=0$。内圈 $r=1$ 上，$V=z/r$，但环域的外法线指向洞里，是 $-z/r$，所以 $v=-1$。由式 (3.2)，只有内圈有贡献：
$$
M_{00}'(0)=-\int_0^{2\pi}1\,d\theta=-2\pi,\qquad
M_{20}'(0)=-\int_0^{2\pi}\cos^2\theta\,d\theta=-\pi.
$$

变形后的环域是 $\{z:1+t<|z|<2\}$。直接积分得到
$$
M_{00}(\Phi_t(\Omega))=\pi\bigl(4-(1+t)^2\bigr),\qquad
M_{20}(\Phi_t(\Omega))=\frac{\pi}{4}\bigl(16-(1+t)^4\bigr).
$$
第二式使用 $x^2=r^2\cos^2\theta$ 及面积元 $r\,dr\,d\theta$。在 $t=0$ 求导，得到同样的两个数。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 逆映射为 $(x,y)\mapsto(x,y-t(x^2-\lambda))$，雅可比行列式恒为 $1$，所以任意 $\lambda$ 都使面积恒为 $\pi$。第一坐标不动，故 $M_{10}$ 保持为零。换元回到 $D$，由上下反射对称得到
$$
M_{01}(\Phi_t(D))
=\int_D(y+t(x^2-\lambda))\,dA
=t\left(\frac{\pi}{4}-\lambda\pi\right).
$$
这里 $\int_D x^2\,dA=(\int_0^1 r^3\,dr)(\int_0^{2\pi}\cos^2\theta\,d\theta)=\pi/4$。原质心是原点，面积不变，故使质心保持不动的唯一选择是 $\lambda=1/4$。

这时再用同一个换元，
$$
M_{21}(\Phi_t(D))
=\int_D x^2\bigl(y+t(x^2-\tfrac14)\bigr)\,dA
=t\left(\int_D x^4\,dA-\frac14\int_D x^2\,dA\right).
$$
$x^2y$ 一项关于 $y$ 为奇函数。极坐标下 $\int_D x^4\,dA=(1/6)(3\pi/4)=\pi/8$，其中 $\int_0^{2\pi}\cos^4\theta\,d\theta=3\pi/4$ 可由平方降幂公式得到。因此 $M_{21}'(0)=\pi/16$。

恒等变形也一直保持同样的面积和质心，但它给出的 $M_{21}'(0)$ 为零。可见面积和质心都相同，仍不足以保证其他区域矩的一阶变化相同。这两种变形并没有相同的边界法向速度：例如在 $(0,1)$，本题变形的法向速度为 $-1/4$，恒等变形的为零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 例题 3.3 已验证两种映射都是到开像的微分同胚，且行列式为正。按题意换元，权重拉回原圆盘后都是 $x$，故
$$
K_F(t)=\int_D x\,\det D F_t(x,y)\,dA.
$$
平移的行列式为 $1$，所以 $K_\Phi(t)=\int_D x\,dA=0$。另一种变形的行列式为 $1-2tx$，所以
$$
K_\Psi(t)=\int_D x(1-2tx)\,dA
=-2t\int_D x^2\,dA=-\frac{\pi}{2}t.
$$
因此 $K_\Phi'(0)=0$，$K_\Psi'(0)=-\pi/2$。

命题 3.2 比较的是同一个固定的空间权重。这里的权重是用 $F_t^{-1}$ 给当前点寻找初始横坐标，随变形而改变。若改回从固定坐标轴读取当前横坐标，例题 3.3 已算出两个初始导数都为 $\pi$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 令 $\delta=v_\Phi-v_\Psi$。它在原边界上连续。对任意题设允许的 $f$，用命题 3.2 取 $W=\mathbb R^2$，可得
$$
\int_{\partial\Omega}f\,\delta\,ds=0.
$$
如果 $\delta$ 在某个 $z_0\in\partial\Omega$ 不为零，必要时交换 $\Phi$ 与 $\Psi$，使 $\delta(z_0)>0$。由连续性，可以取 $\rho>0$，使原边界上所有满足 $|z-z_0|<\rho$ 的点都有 $\delta(z)\ge \delta(z_0)/2$。

取固定权重
$$
f(z)=\bigl(\max\{0,\rho^2-|z-z_0|^2\}\bigr)^2.
$$
函数 $s\mapsto(\max\{0,s\})^2$ 在 $s=0$ 处两侧导数都趋于零，故这个 $f$ 是全平面上的 $C^1$ 函数。它在半径 $\rho$ 的球外为零，在球内为正。因此 $f\delta$ 在整个边界上非负，并且在 $z_0$ 附近的一小段边界上严格为正。这样的弧段有正弧长：边界在 $z_0$ 附近是一个定义在非退化区间上的 $C^2$ 图像，缩短该区间即可使图像落在球内。于是 $\int_{\partial\Omega}f\delta\,ds>0$，与上式矛盾。所以 $\delta$ 在原边界上处处为零。

</div>
