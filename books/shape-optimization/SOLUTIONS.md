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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 设 $\beta(\theta)=\theta+\varepsilon\sin\theta$，则 $\beta'=1+\varepsilon\cos\theta>0$，两端角度相差 $2\pi$。因此
$$
|z'|=R(1+\varepsilon\cos\theta),\qquad
\operatorname{Im}(\overline z z')=R^2(1+\varepsilon\cos\theta).
$$
积分给出 $L=2\pi R$、$A_{\rm sgn}=\pi R^2$，而平均速度平方是 $R^2(1+\varepsilon^2/2)$，因为余弦的平均为零、余弦平方平均为 $1/2$。将引理 4.2 的两个等式相减，得到
$$
\sum_k k(k-1)|c_k|^2=R^2\varepsilon^2/2.
$$
当 $\varepsilon\ne0$ 时，该和大于零，但几何亏量 $L^2-4\pi A_{\rm sgn}$ 恰好为零。这不矛盾：定理 4.3 用等速将平均速度平方换成平均速度的平方。这里这两项不同，差恰是速度的方差，而不是形状离圆的程度。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 除平移项 $c_0=z_\star$ 外，唯一系数为 $c_{n_{\rm turn}}=R$。由 $|z'|=|n_{\rm turn}|R$ 和（4.1），有
$$
L=2\pi |n_{\rm turn}|R,\qquad A_{\rm sgn}=\pi n_{\rm turn}R^2,
\qquad
\Delta=4\pi^2R^2 n_{\rm turn}(n_{\rm turn}-1).
$$
比较 $L^2$ 与 $4\pi|A_{\rm sgn}|$，等号要求 $n_{\rm turn}^2=|n_{\rm turn}|$，即 $n_{\rm turn}=\pm1$。有向等号（4.2）只认正向一次：$n_{\rm turn}=-1$ 的路径是反向的一圈，绝对面积等号成立，但有向亏量非零。$n_{\rm turn}=2$ 则是两次正向绕行，积分面积变成 $2\pi R^2$、长度变成 $4\pi R$；图像还是同一圆，它所围的几何面积没有加倍。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 记第 $j$ 条边界长度为 $L_j>0$，单独用这条曲线围出的几何面积为 $A_j>0$，有向面积为 $\sigma_jA_j$，其中 $\sigma_j=1$ 或 $-1$。由带有分支定向的格林公式，
$$
A=\sum_j\sigma_j A_j\le\sum_j A_j.
$$
对每条单独边界应用定理 4.3（若其反向，则先取反向参数使面积为正），得到 $4\pi A_j\le L_j^2$。故
$$
4\pi A\le\sum_j L_j^2\le\Bigl(\sum_j L_j\Bigr)^2=L_{\rm all}^2.
$$
若至少两条边界，最后一步中有严格为正的交叉项，故严格不等。若只有一条边界并且等号成立，该曲线必须正向且为圆周；区域为其有界内部即圆盘，确实取等。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 写 $\alpha=\pi/N$、$R_L=L/(2\pi)=Na/(2\pi)$。对等速走法有 $z(\theta+2\pi/N)=e^{2\pi i/N}z(\theta)$，所以 $e^{2\pi i k/N} c_k=e^{2\pi i/N}c_k$；不满足 $k\equiv1\pmod N$ 的系数必须为零，尤其 $c_0=0$。第一条边竖直向上，故其参数区间内 $z'=iR_L$。对于 $k\equiv1\pmod N$，每条边在 $\int z'e^{-ik\theta}$ 中贡献相同。由导数系数是 $ikc_k$，
$$
c_k=\frac{N R_L}{2\pi i k^2}(1-e^{-2\pi i/N})
=\frac{N R_L\sin\alpha}{\pi k^2}\,e^{-i\alpha}.
$$
面积由 $N$ 个以圆心为顶点的三角形相加得 $A=\frac N2R^2\sin(2\alpha)$，周长为 $2NR\sin\alpha$，故
$$
\frac{4\pi A}{L^2}=\alpha\cot\alpha
=\frac{1-\alpha^2/2+O(\alpha^4)}{1-\alpha^2/6+O(\alpha^4)}
=1-\frac{\pi^2}{3N^2}+O(N^{-4}).
$$
这里趋近的是无量纲的等周比，和整体放大多少无关。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 圆周式 $w_{p,\omega}$ 的 Fourier 系数只有第 $0$ 项 $p$、第 $1$ 项 $R_L\omega$。故所求平均平方误差为
$$
|c_0-p|^2+|c_1-R_L\omega|^2+\sum_{k\notin\{0,1\}}|c_k|^2.
$$
第一项只在 $p=c_0$ 取最小。第二项为 $|c_1|^2+R_L^2-2R_L\operatorname{Re}(c_1\overline{\omega})$。若 $c_1\ne0$，最后的实部唯一在 $\omega=c_1/|c_1|$ 达到 $|c_1|$；若 $c_1=0$，每个单位 $\omega$ 都等价。因此最小值为
$$
(R_L-|c_1|)^2+\sum_{k\notin\{0,1\}}|c_k|^2
$$
且取等参数正是上述全部参数。推论 4.5 已有 $0\le R_L^2-|c_1|^2\le\Delta(z)/(2\pi^2)$；除以 $R_L+|c_1|\ge R_L>0$ 便得所求的改进半径界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 竖截线长度为 $1+3x$，中点为 $(1+x)/2$，所以新边界是 $y=\pm(1+3x)/2$。两面积都为 $\int_0^2(1+3x)\,dx=8$；两端竖边共有 $1+7=8$ 的长度。原两张图的斜率分别是 $-1$、$2$，所以原周长为 $8+2\sqrt2+2\sqrt5$；新两张图的斜率分别是 $-3/2$、$3/2$，所以新周长为 $8+4\sqrt{1+(3/2)^2}=8+2\sqrt{13}$。因中点斜率恒为 $1/2\ne0$，定理 5.3 的严格凸性比较在整个内部区间都为严格不等，故周长下降。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 令 $c_M=(1+M^2)^{-3/2}$，则 $\psi''(t)\ge c_M$ 于 $[-M,M]$。因此 $g(t)=\psi(t)-c_Mt^2/2$ 在该区间凸。注意 $\rho'+m'=y_+'$，$\rho'-m'=-y_-'$，所以两个数和它们的中点 $\rho'$ 都在区间内。对 $g$ 用中点凸性再展开平方，得到
$$
\psi(\rho'+m')+\psi(\rho'-m')-2\psi(\rho')
\ge \frac{c_M}{2}\big((\rho'+m')^2+(\rho'-m')^2-2(\rho')^2\big)
=c_M|m'|^2.
$$
两条端部竖边不改变，用（5.1）逐点积分就得到结论。给所有截线的中点同时加一个常数只把 $K$ 竖直平移；$m'$ 没变，该界测量的是局部中点相对彼此如何移动，而不是它们离指定横轴多远。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 令 $\delta=d_{\rm H}(K,L)$。由（5.2），对每个方向都有 $|h_K(\xi)-h_L(\xi)|\le\delta$，故宽度之差的绝对值至多为 $2\delta$。在（5.3）中积分得 $\lvert P(K)-P(L)\rvert\le2\pi\delta$。

若 $L=K+\delta\overline B$，对单位 $\xi$ 有
$$
h_L(\xi)=\max_{p\in K,\;q\in\delta\overline B}(p+q)\cdot\xi
=h_K(\xi)+\delta,
$$
因为两项的最大值独立取得，圆盘一项在 $q=\delta\xi$ 取得。由（5.2）知 Hausdorff 距离为 $\delta$，而所有方向的宽度都增长 $2\delta$；所以周长增长恰为 $2\pi\delta$，不等式确实取等。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 给定单位方向 $\xi$，
$$
h_{K_\lambda}(\xi)=
\max_{p\in K,\;q\in L}\big((1-\lambda)p+\lambda q\big)\cdot \xi
=(1-\lambda)h_K(\xi)+\lambda h_L(\xi).
$$
系数均非负，且两点可独立选到各自方向的最大值，所以包括 $\lambda=0,1$ 在内都成立。相反方向也同理，宽度线性；用 Cauchy 周长公式积分即得所求的周长等式。

矩形的 Minkowski 和可按两个坐标区间分别相加。取中点系数 $1/2$ 后，水平、竖直边长都是 $(4+1)/2=5/2$，面积为 $25/4$。原两个面积都是 $4$，平均仍为 $4$，因此与平均后的面积不同。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 以两轴交点为原点。依次作两次反射，复合为绕原点转过 $2\alpha$，所以凸体在这次转动及其所有整数次幂下不变。写 $\beta=\alpha/\pi$；无理性保证 $0,\beta,\ldots,N\beta$ 的模 $1$ 余数互异。把 $[0,1)$ 分成 $N$ 个等长半开区间，至少有两个余数在同一区间。取其差并择正号，就在旋转子群的模 $1$ 角度中得到一个 $0<d<1/N$。对任意目标角度余数 $a\in[0,1)$，取 $k=\lfloor a/d\rfloor$；则 $kd$ 在该子群中，距 $a$ 小于 $1/N$。让 $N$ 增大，得到子群稠密。

凸体闭合，所以每一个目标角度的旋转仍把每个点送入该凸体；对反向角也使用同一论证，得到任意旋转都把它映为自身。取最大半径上的一点，其完整轨道是一整圆周；借凸性便包含圆周内的圆盘，而最大半径又使它不超出该圆盘。若夹角取有理倍数 $\alpha=\pi/2$，非正方形的轴对齐矩形就关于相交的水平与竖直中线对称，但不是圆盘。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 对任何 $u\in H_0^1(\Omega)$，它限制到 $\Omega_j$ 后仍在 $H_0^1(\Omega_j)$ 中；这可先对紧支光滑函数验证，再由 $H^1$ 密度得到。由于各块互不相交，
$$
\int_\Omega|\nabla u|^2=\sum_j\int_{\Omega_j}|\nabla u|^2
\ge(\min_j\lambda_1(\Omega_j))\sum_j\int_{\Omega_j}u^2 .
$$
反过来，在取最小值的一块上取其第一特征函数，向其余块延拓为零，便取得该下界。因此 $\lambda_1(\Omega)=\min_j\lambda_1(\Omega_j)$。

令 $A_j=|\Omega_j|,A=\sum_j A_j$。第六章定理与圆盘的伸缩公式给出 $\lambda_1(\Omega_j)\ge \pi j_{0,1}^2/A_j$。若至少两块非空，则每个 $A_j<A$，且块数有限，故最小值仍严格大于 $\pi j_{0,1}^2/A$。若恰是两个等面积圆盘，各自的面积为 $A/2$，且各取上述不等式的等号；比值为 $2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 忽略特征函数的符号归一化不影响商；取圆盘上正的 $u$ 且 $\int_{B_R}u^2=1$。令 $w(y)=u(T^{-1}y)$，则 $w\in H_0^1(TB_R)$ 且 $\int w^2=1$，因为 $|\det T|=1$。分子为
$$
\int_{B_R}\nabla u^{\mathsf T}T^{-1}T^{-\mathsf T}\nabla u\,dx
=\operatorname{tr}\!\left(T^{-1}T^{-\mathsf T}
               \int_{B_R}\nabla u\,\nabla u^{\mathsf T}\,dx\right).
$$
$u$ 径向，故括号中的积分矩阵在平面旋转下不变；可用旋转 $\pi/2$ 和它的对称性验证它是标量矩阵。其迹是 $\lambda_1(B_R)$，所以积分矩阵为 $\lambda_1(B_R)I_2/2$。将 $w$ 代入 Rayleigh 商得右侧上界，左侧下界来自等面积的 Faber–Krahn。

对于题给的 $T$，迹的一半为 $(e^{-2t}+e^{2t})/2=\cosh(2t)$，故
$$
0\le\lambda_1(TB_R)-\lambda_1(B_R)
\le\lambda_1(B_R)\big(\cosh(2t)-1\big)=O(t^2).
$$
这里只得到二阶的上界，没有计算真正的二阶系数。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 当 $0\le\tau\le R^2$，超水平集半径为 $\sqrt{R^2-\tau}$，故 $m(\tau)=\pi(R^2-\tau)$，$-m'=\pi$。该函数已经径向递减，它的重排就是自身，所以层积分为
$$
\int_0^{R^2}\frac{4\pi m(\tau)}{-m'(\tau)}\,d\tau=2\pi R^4.
$$
直接计算，$|\nabla u|^2=4r^2$，在圆盘积分也是 $2\pi R^4$。分母为
$$
\int_{B_R}u^2\,dx=2\pi\int_0^R(R^2-r^2)^2r\,dr=\pi R^6/3.
$$
故 Rayleigh 商为 $6/R^2$，给出 $j_{0,1}^2\le6$。若等号成立，试探函数本身达到（6.1）的下确界，必须满足第一特征方程。但 $-\Delta u=4$ 是常数，而 $\lambda_1u$ 不是常数，矛盾。故实际是不等号严格。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 当 $0\le\tau<1$，超水平集为半径 $1-\tau/2$ 的圆盘，故 $m(\tau)=\pi(1-\tau/2)^2$；$m(1)=0$，因为严格不等式排除了整个高度为 $1$ 的平台。因而 $m$ 在 $\tau=1$ 处跳下 $\pi/4$。对 $0<\tau<1$，水平圆周长 $2\pi(1-\tau/2)$、梯度模为 $2$，故 $b(\tau)=\pi(1-\tau/2)$，积分为 $3\pi/4$。

余面积公式对梯度非零的区域计算得正是盘外的环带 $1/2<r<1$ 的面积 $3\pi/4$。梯度为零的核心盘不能用 $1/|\nabla u|$ 按通常水平集读出，其面积集中于单个高度 $1$。等价地，高度的面积分布在 $1$ 处有一个质量 $\pi/4$ 的原子；绝对连续部分才由上面的 $b$ 给出。第六章的第一特征函数没有正面积平台，所以那里的计算并未丢掉这笔面积。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 对紧支光滑试探函数固定 $y$，在区间 $(0,a)$ 用一维 Dirichlet 不等式，得 $\int |u_{x_1}|^2\,dx_1\ge(\pi/a)^2\int |u|^2\,dx_1$。在 $y$ 上积分；沿另一轴同理。用密度将两式延拓到 $H_0^1$，相加为
$$
\int|\nabla u|^2\ge\pi^2(a^{-2}+b^{-2})\int u^2.
$$
函数 $\sin(\pi x_1/a)\sin(\pi x_2/b)$ 两个方向都取等，故第一特征值恰为 $\pi^2(a^{-2}+b^{-2})$。由算术与几何平均不等式，$a^{-2}+b^{-2}\ge2/(ab)$，等号当且仅当 $a=b$；故正方形的最小谱值为 $2\pi^2/A$。同面积圆盘的值是 $\pi j_{0,1}^2/A<6\pi/A$，又因 $\pi>3$ 有 $6\pi/A<2\pi^2/A$。于是矩形族内的最优者仍严格输给圆盘。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 对任意常向量 $a$，平移族 $\Phi_t(x)=x+ta$ 的谱值不变，法向速度为 $a\cdot n$。由（7.5），$a\cdot\int_{\partial\Omega}g n\,ds=0$；$a$ 任意，故向量积分为零。二维绕原点转过角度 $t$ 的旋转族同样保持 Rayleigh 商，且 $\Phi_t(x)=x+tJx+O(t^2)$，法向速度是 $Jx\cdot n$，故第二个积分也为零。

若把伸缩中心从原点换成 $a$，速度场由 $x$ 变为 $x-a$，右侧边积分的改变量是 $-a\cdot\int_{\partial\Omega}g n\,ds=0$。因此（7.7）的右端仍为 $2\lambda$，与伸缩的中心无关。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 初始速度 $X(x_1,x_2)=(x_1,-x_2)$。在 $x=(R\cos\theta,R\sin\theta)$ 上，$n=(\cos\theta,\sin\theta)$，故法向速度为
$$
v=R(\cos^2\theta-\sin^2\theta)=R\cos(2\theta).
$$
圆盘的第一特征函数径向，故 $g$ 常值；$\int_0^{2\pi}\cos(2\theta)\,d\theta=0$，从而谱导数为零。变形面积是 $(1-t^2)\pi R^2$，乘整体尺度 $s(t)=(1-t^2)^{-1/2}$ 后面积精确恢复。因 $s(t)=1+O(t^2)$，没有改变初始速度与（7.5）的导数。也可由修正后谱值为 $s(t)^{-2}\lambda_1(\Phi_t(B_R))=(1-t^2)\lambda_1(\Phi_t(B_R))$ 直接核对。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 在边界管邻域令 $X(z)$ 等于最近边界点的 $v n$ 乘一个径向截断函数，使边界上的 $X\cdot n=v$，再平滑延至全平面。取 $\Phi_t=\operatorname{id}+tX$，小 $t$ 时为微分同胚。因为 $v$ 零平均，$\Omega_t=\Phi_t(\Omega)$ 的面积与 $|\Omega|$ 相差 $O(t^2)$。定义 $\widehat\Omega_t=(|\Omega|/|\Omega_t|)^{1/2}\Omega_t$，则面积严格相同，初始法向速度仍为 $v$。由（7.5），
$$
\lambda_1(\widehat\Omega_t)
=\lambda-t\int_{\partial\Omega}(g-\overline g)^2\,ds+o(|t|).
$$
$g$ 不恒定时，连续性使积分严格为正，故小的正 $t$ 下谱值下降。若 $X$ 只在内部作用，或更一般地 $X\cdot n=0$，则（7.5）给出的初始谱导数为零；后者并未断言任意这样的变形的高阶效应也为零。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 圆盘的正归一化第一特征函数径向，故边界上 $g=(\partial_n u)^2$ 是常量。而 $x\cdot n=R$，所以（7.7）化为 $g R(2\pi R)=2\lambda$，得 $g=\lambda/(\pi R^2)$。当法向速度是常数 $c$，Hadamard 导数为
$$
-cg(2\pi R)=-2\lambda c/R .
$$
同一个变形可直接写成半径 $R+tc$ 的圆盘，谱值为 $\lambda (R/(R+tc))^2$，其导数同样为 $-2\lambda c/R$。因此这个核对既检查了边界导数平方的归一化，也检查了外移导致谱值下降的符号。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 由矩形公式，
$$
\lambda_1(\Omega_t)=\frac{\pi^2}{a^2(1+\alpha t)^2}
                    +\frac{\pi^2}{b^2(1+\beta t)^2},
\qquad
\lambda'_0=-2\pi^2(\alpha/a^2+\beta/b^2).
$$
在 $t=0$，归一化特征函数为 $u(x_1,x_2)=\frac{2}{\sqrt{ab}}\sin(\pi x_1/a)\sin(\pi x_2/b)$，因为两个正弦平方各积为边长的一半。初始速度场 $X=(\alpha x_1,\beta x_2)$。在左、下边，法向速度为零。在右边 $x_1=a$，$v=\alpha a$，并有
$$
\int_0^b(\partial_n u)^2\,dx_2
=\frac{4\pi^2}{a^3b}\int_0^b\sin^2(\pi x_2/b)\,dx_2
=\frac{2\pi^2}{a^3};
$$
上边 $x_2=b$ 同理给 $v=\beta b$、边积分 $2\pi^2/b^3$。含负号的贡献之和即 $-2\pi^2(\alpha/a^2+\beta/b^2)$，与精确导数一致。

这里可直接求解域上的特征函数，而且能够逐边检查法向导数和其平方积分。一般有角区域的特征函数可能在角点附近缺少本章所用的边界正则性，不能由「角点本身的长度为零」就推断所有逼近中的边界项都正常；因此这只是该显例的独立核对，不是推出一般角域的 Hadamard 公式。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 两次积分再代入边值，得 $u(x)=x(L-x)/2$、$u'(x)=L/2-x$。直接积分，
$$
\int_0^L u\,dx=\frac12\left(\frac{L^3}{2}-\frac{L^3}{3}\right)=\frac{L^3}{12},\qquad
\int_0^L (L/2-x)^2\,dx=\frac{L^3}{12}.
$$
将长度乘 $r$ 后，一维的值乘 $r^3$：解函数的幅度仍乘 $r^2$，但积分的长度只乘 $r$。平面对应的面积乘 $r^2$，故第八章的总幂次为 $4$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 分离的圆盘上各自解 $-\Delta u_j=1$、边界为零。将这些解在各自的分量上拼合，就是并集上的弱解：任意测试函数的积分分成在各分量上的贡献，且每一份满足对应的弱等式。于是总刚度为各圆盘刚度之和，即 $\sum_j A_j^2/(8\pi)$。若有两个等面积圆盘、每个面积 $A_0$，分开的刚度是 $2A_0^2/(8\pi)$，总面积 $2A_0$ 的圆盘则为 $4A_0^2/(8\pi)$，故只占其一半。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 记 $u_1,u_2$ 为两个区域的解。把 $u_1$ 零延拓到 $\Omega_2$，得到一个在该域可用的比较函数，并且在式 (8.2) 中的值与 $\Omega_1$ 的最大值相同。若两刚度相等，它就达到了 $\Omega_2$ 上的最大值；由唯一性，零延拓应与 $u_2$ 几乎处处相同。但在假设的开球上，零延拓为零，而 $u_2$ 逐点严格为正，矛盾。因此严格不等。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 由第六章的 Rayleigh 定义，$\|u\|_2^2\le \|\nabla u\|_2^2/\lambda_1=\mathcal T/\lambda_1$。再对 $u$ 与常函数 $1$ 使用 Cauchy–Schwarz，
$$
\mathcal T=\int_\Omega u<\sqrt{|\Omega|}\,\|u\|_2\le\sqrt{|\Omega|\mathcal T/\lambda_1}.
$$
第一处严格，是因为若取等，则 $u$ 几乎处处为常数。零边界使这个常数只能为零，但方程的非零源不允许恒零解。因此利用 $\mathcal T>0$ 平方、约去 $\mathcal T$，得到 $\mathcal T<|\Omega|/\lambda_1$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** $u=(R^2-r^2)/4$，因此 $0<t<R^2/4$ 的水平半径为 $r_t=\sqrt{R^2-4t}$。有
$$
m(t)=\pi r_t^2,\quad L(t)=2\pi r_t,\quad |\nabla u|=r_t/2.
$$
所以 $-m'=4\pi=\int_{\{u=t\}}|\nabla u|^{-1}ds$，且 $\int |\nabla u|\,ds=(r_t/2)(2\pi r_t)=\pi r_t^2=m(t)$，两式都吻合。再比较 $4\pi m(t)=4\pi^2 r_t^2=L(t)^2=m(t)(-m'(t))$，定理中两级估计在每个中间层都取等；前者因为一层是圆盘，后者因为梯度大小在该圆周上固定。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 圆盘的外法向导数为 $-R/2$，故式 (9.2) 的积分值是 $(R^2/4)v\cdot2\pi R=\pi R^3v/2$。直接取半径 $R+tv$，刚度为 $\pi(R+tv)^4/8$，其在 $t=0$ 的导数同为 $\pi R^3v/2$。若 $v<0$，两式一致给出负的变化；这里的正号并不是说向任意方向移动都增大刚度。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 取平移 $\Phi_t(x)=x+tc$、常向量 $c$。刚度不变，故式 (9.2) 给 $c\cdot\int_{\partial\Omega}(\partial_nu)^2 n\,ds=0$。对任意 $c$ 成立，推出向量恒等式。若 $X$ 在边界处处切向，则 $V_n=0$，刚度和面积的一阶导数都为零。切向条件只要求一阶法向速度为零，允许边界点沿边界的切向移动；它比 $X$ 在边界逐点为零的要求宽，也不对任意给定的变形断言所有高阶法向变化都为零。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 该椭圆族中 $a(t)b(t)=R^2$，故面积不变。式 (8.6) 给 $\mathcal T(t)=\mathcal T(B_R)/\cosh(2t)$，所以
$$
\mathcal T(t)=\mathcal T(B_R)\bigl(1-2t^2+O(t^4)\bigr),\quad
\mathcal T'(0)=0,\quad \mathcal T''(0)=-4\mathcal T(B_R).
$$
这里 $t=0$ 是圆盘，不是非圆椭圆；而且驻点条件要求所有等面积初始方向的一阶导数为零，不能只检查某一个一参数族。该展开说明从圆盘沿这条族离开时，刚度从第二阶开始下降。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 椭圆解是 $u=C(1-x^2/a^2-y^2/b^2)$。在 $(\pm a,0)$ 处梯度沿内法向，大小为 $2C/a$；在 $(0,\pm b)$ 处大小为 $2C/b$。当 $a\ne b$，平方密度 $g=(\partial_nu)^2$ 不恒定。令 $v=g-\overline g$，其中上横线为对整个边界取长度平均值，则 $\int v\,ds=0$ 且
$$
\int_{\partial\Omega} gv\,ds=\int_{\partial\Omega}(g-\overline g)^2\,ds>0.
$$
将 $v n$ 延拓为边界附近的光滑速度，作变形得到 $\widetilde\Omega_t$，再乘缩放因子 $\sqrt{|\Omega|/|\widetilde\Omega_t|}$。该因子取值为 $1$、初导数为零于 $t=0$，故不改变初始速度，同时令面积精确不变，刚度的一阶导数仍为正。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 令 $A=|\Omega|$。由商法则、式 (9.2) 和面积导数，
$$
I'(0)= A^{-2}\int_{\partial\Omega}\left((\partial_nu)^2-\frac{2\mathcal T}{A}\right)V_n\,ds .
$$
圆盘上 $(\partial_nu)^2=R^2/4$，又 $2\mathcal T/A=2(\pi R^4/8)/(\pi R^2)=R^2/4$，括号处处为零。对任意区域整体伸缩，式 (9.4) 使第一项积分等于 $4\mathcal T$；又 $\int_{\partial\Omega} x\cdot n\,ds=2A$，一减也为零。这与 $\mathcal T$ 乘 $r^4$、面积平方同样乘 $r^4$ 的尺度不变性相吻合。

</div>
