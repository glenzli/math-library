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

<div data-mb-solution="ch08-ex06-answer" data-mb-for="ch08-ex06">

**练习 8.6 题解。** 对固定的 $K$，两条弱方程相减，取 $w=u_{F,K}-u_{G,K}$ 为测试函数。由对偶范数定义，
$$
\|\nabla w\|_2^2=(F-G)(w)\le\|F-G\|_{H^{-1}(D)}\|\nabla w\|_2 .
$$
若 $\|\nabla w\|_2=0$，所求界直接成立；其余情形约去它即可。在各自的方程中以解为测试函数，还得到 $\|\nabla u_{F,K}\|_2\le\|F\|_{H^{-1}(D)}$，$G$ 同理。用（8.7）把顺应性写成能量，并对两个能量之差使用 Cauchy–Schwarz，
$$
|C_F(K)-C_G(K)|
\le \bigl(\|F\|_{H^{-1}(D)}+\|G\|_{H^{-1}(D)}\bigr)\|F-G\|_{H^{-1}(D)} .
$$
最后，用 $u_{F,K_j}$ 作中间项，有
$$
\|\nabla(u_{F_j,K_j}-u_{F,K})\|_2
\le\|F_j-F\|_{H^{-1}(D)}
+\|\nabla(u_{F,K_j}-u_{F,K})\|_2.
$$
第一项由载荷收敛趋零，第二项由定理 8.3 对固定 $F$ 的结论趋零。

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

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 两圆盘的首值分别是 $\alpha/R^2$、$\alpha/r^2$，其中大盘首值不大于小盘首值；大盘的下一值是 $\beta/R^2$。因此并域的第二值是 $\min\{\beta/R^2,\alpha/r^2\}$，高于这两候选值的模态无需参与比较。若 $r/R<\sqrt{\alpha/\beta}$，小盘首值较大，第二值来自大盘第二模态；若 $r/R>\sqrt{\alpha/\beta}$，则来自小盘第一模态。等于该比值时两者重合。特别地，$r=R$ 时二域首值相同，合起来已把前两个序号填满。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 用截断 $u_+$ 和 $-u_-$ 分别测试弱方程，得到 $a(u_\pm,u_\pm)=\lambda m(u_\pm,u_\pm)$。两部分支撑不交（梯度也分别在不同的符号区域几乎处处非零），故 $a(u_+,u_-)=m(u_+,u_-)=0$。对任意 $v=\xi u_++\eta u_-$，分子分母分别是其两个单独贡献乘以 $\xi^2,\eta^2$ 后相加，所以只要 $v\ne0$，比值就是 $\lambda$。变号使该空间确为二维，代入第二特征值的极小极大式得到 $\lambda_2(\Omega)\le\lambda$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 模态 $(i,j)$（$i,j\ge1$）的特征值是 $\pi^2(i^2/a^2+j^2/b^2)$，首个是 $(1,1)$。第二值应从 $(2,1)$ 和 $(1,2)$ 取较小者，因为继续增大任一指标都增加数值；由 $a\ge b$ 选 $(2,1)$。写 $\rho=a/b\ge1$，则第二值为 $\pi^2(4/\rho+\rho)/A$。由均值不等式，$\rho=2$ 取最小的 $4\pi^2/A$。两盘最优值是 $2\pi j_{0,1}^2/A<12\pi/A$，而 $\pi>3$ 给 $4\pi^2/A>12\pi/A$，所以矩形的最优也严格落后。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 由引理 10.1，$A_\pm\ge\gamma/\lambda_2\ge A/[2(1+\epsilon)]$。另一方面 $A_++A_-\le A$，故较大者至多 $A-A/[2(1+\epsilon)]$。因此
$$
\frac{|A_+-A_-|}{A}\le 1-\frac{1}{1+\epsilon}=\frac{\epsilon}{1+\epsilon}.
$$
这是两个符号区域体量接近平分的说明，单靠此计算不能推出区域边界或形状接近圆盘。后者需要控制各层等周亏量或调用定量 Faber–Krahn 型稳定性，而不是把面积近似相等当作形状证据。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 第 $n$ 次把两闭圆盘（各面积 $A/2$）的圆心取在相距至少 $n+2\sqrt{A/(2\pi)}$ 的两点，用线段相接为紧集 $C_n$。对每个固定的 $n$，它的外邻域面积在半径趋于零时趋于 $A$，所以可分别挑足够薄的光滑连通邻域 $U_n$，使其面积介于 $A$ 与 $A+1/n$。两盘首模态的零延拓给 $\lambda_2(U_n)\le2\gamma/A$。把 $U_n$ 按面积缩放到恰为 $A$，比例趋于一，故由 (10.3) 与缩放后的上界得到第二值趋于 $2\gamma/A$。缩放前直径至少是圆心距离，缩放后仍趋于无穷。这里无需统一指定所有细管半径；每次只须把长线段的邻域做得足够薄。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 对固定可容许振幅 $f$，频率 $m$ 与 $1$ 的 Rayleigh 商之差是
$$
(m^2-1)\frac{\int_0^R |f|^2/r\,dr}{\int_0^R r|f|^2\,dr}
\ge \frac{m^2-1}{R^2}.
$$
因为 $r^{-1}\ge r/R^2$，且两种正角频率的有限能量振幅类相同，所以取下确界仍保留该差距。径向均值零问题有另一套约束，并没有相同的 $r^{-1}|f|^2$ 项；不能从正频率的这一逐振幅比较直接得出。正文对径向极小振幅取导数，才把它变成可比较的频率一振幅。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 先直接求导：
$$
N_d'=2g'g''+(d-1)\left(\frac{2gg'}{r^2}-\frac{2g^2}{r^3}\right).
$$
代入 $g''=-(d-1)g'/r-\mu g+(d-1)g/r^2$ 并合并平方，得
$$
N_d'=-2\mu gg'-\frac{2(d-1)}r\left(g'-\frac gr\right)^2.
$$
因 $d\ge2,r>0$，后一项必非正。前一项在 $\mu>0,g>0$ 时非正恰需 $g'\ge0$，且 $g'>0$ 能给严格下降。只知道方程或 $g$ 为正而不了解单调性，不能直接以这份分解把两项都判成非正。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 矩形关于原点中心对称，$G(|x|)x/|x|$ 在 $x\mapsto-x$ 下变号，所以其向量积分为零。Neumann 余弦模态的特征值为 $\pi^2(i^2/a^2+j^2/b^2)$，$i,j$ 为非负整数，常量对应 $(0,0)$。排除常量后，最小就是 $\pi^2/\max(a,b)^2$。固定面积 $A=ab$ 时，$\max(a,b)\ge\sqrt A$，且恰在正方形时取等，因此该族内最大为 $\pi^2/A$。这是矩形族内的比较，并不改变圆盘在一般光滑域中的最优性。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 几何重心使两个坐标函数均值零。将两个 Rayleigh 不等式相加，分子为两个常梯度的平方积分之和 $2|\Omega|$，分母为 $\int_\Omega |x-c|^2\,dx$，得到所求界。对半径 $R$ 圆盘，分母是 $2\pi\int_0^R r^3\,dr=\pi R^4/2$，粗界为 $4/R^2$。若等于准确值，两个独立且 Rayleigh 商相同的坐标试探函数都必须是极小元；然而在圆边上，$\partial_\nu(x_i-c_i)=(x_i-c_i)/R$ 不恒为零，违反极小元的 Neumann 边界条件。因此准确圆盘值严格更小，亦即 $\kappa^2<4$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 记 $B=B_R(c)$，并令 $D_B=\int_B D>0$。定理证明给 $\int_\Omega D\ge D_B$，故
$$
\mu_1(B)-\mu_1(\Omega)\ge
\frac{\int_{B\setminus\Omega}N-\int_{\Omega\setminus B}N}{D_B}.
$$
两个差集面积相同，可在它们各自的积分中减去常数 $N(R)$。外侧的 $N(R)-N$ 全非负，内侧的 $N-N(R)$ 也全非负。内侧至少有面积 $q$ 的部分处在半径 $R-\delta$ 以内，故得到
$$
\mu_1(B)-\mu_1(\Omega)\ge
\frac{q\bigl(N(R-\delta)-N(R)\bigr)}{D_B}>0 .
$$
它给的是选定中心后的深层缺失量估计，不假定外侧增出的面积分布在某个固定半径。

</div>

## 第十二章

[返回本章习题](12_steklov_spectrum_and_annular_modes.md#习题)

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 取放大后域上的函数 $u_\lambda(x)=u(x/\lambda)$。梯度多出因子 $\lambda^{-1}$，面元乘 $\lambda^2$，故在二维域内能量不变。边界弧长乘 $\lambda$，因此 $\int_{\partial(\lambda\Omega)}u_\lambda^2=\lambda\int_{\partial\Omega}u^2$，而边界均值分子也乘 $\lambda$，仍为零时才符合约束。沿相应的外单位法向 $\partial_\nu u_\lambda=\lambda^{-1}(\partial_\nu u)(x/\lambda)$，调和性保持，所以所有 Steklov 值都乘 $\lambda^{-1}$（反向缩放给回原值）。周长乘 $\lambda$，与本征值的乘积因此保持不变。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** $|\nabla x|=1$，故圆盘内能量为 $\pi R^2$；边界上 $x=R\cos\theta$，平方积分为 $R^3\int_0^{2\pi}\cos^2\theta\,d\theta=\pi R^3$，而均值为零。因此商为 $1/R$，恰是最低正值。$x,y$ 分别对应独立的余弦与正弦一次模式，并满足 $\partial_\nu u=u/R$，故都属于该本征空间。若错误地以域内平方积分作分母，$\int_{\Omega}x^2\,dA=\pi R^4/4$，商变成 $4/R^2$；这是二次逆长度的变化，不是 Steklov 谱的尺度。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 写 $\xi=f(0)=A$、$\eta=f(\ell)=A+B\ell$。两端条件是 $-B/a=\sigma\xi$、$B/b=\sigma\eta$。若取非恒定模态 $B\ne0$，相减振幅得
$$
B\ell=\eta-\xi=\frac{B}{\sigma}\left(\frac1a+\frac1b\right),
\qquad \sigma=\frac{a+b}{ab\ell}.
$$
同时 $a\xi+b\eta=0$。边界均值分子等于 $2\pi(a\xi+b\eta)$，故为零；但两条边的振幅 $\xi=-B/(a\sigma)$、$\eta=B/(b\sigma)$ 各自非零且异号，所以各自的单边均值都不是零。这是一条在两边之间交换边界量的径向模式。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 在一次角频率选 $f(0)=f(\ell)=1$。对应整个曲面试验函数可取 $f(t)\cos\theta$，在边界的总均值为零。由 (12.5) 其 Rayleigh 商为 $2(\coth\ell-\operatorname{csch}\ell)/(a+b)=2\tanh(\ell/2)/(a+b)$。乘边界长 $2\pi(a+b)$，得到
$$
0<\sigma_1|\partial\Omega_{a,b}|\le4\pi\tanh(\ell/2)\longrightarrow0.
$$
这里固定的是形状参数 $\ell$ 的极限，无论整体尺度怎样同时改变都成立；单凭尺度不变性不能把厚度小这一条件转成上界。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** $\ell=\log2$，$\coth\ell=5/3$，$ab=1/2$，$a+b=3/2$。$k=1$ 的二次式化为 $\sigma^2-5\sigma+2=0$，两根是 $(5\pm\sqrt{17})/2$。总边界长为 $2\pi(1+1/2)=3\pi$。由定理 12.2，第一正值取减号，其归一化值是 $3\pi(5-\sqrt{17})/2$。要使它小于 $2\pi$ 等价于 $\sqrt{17}>11/3$，而 $17>121/9$，所以确实小于。

</div>

## 第十三章

[返回本章习题](13_weinstock_inequality_and_conformal_centering.md#习题)

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 当 $|z|=1$ 时，$|z-a|^2=1-2\operatorname{Re}(\bar a z)+|a|^2=|1-\bar a z|^2$，故模长为一。若 $a\to\zeta\in S^1$ 且 $z\ne\zeta$，分母的极限是 $1-\bar\zeta z=-\bar\zeta(z-\zeta)$，所以分式趋于 $-\zeta$。若 $\mu$ 是单位点质量 $\delta_\zeta$，则 $\int B_a\,d\mu=B_a(\zeta)$ 对所有内点参数都具有模长一，不会为零。此例说明边界的单点例外不能在有原子的测度下一概从积分中去掉。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 把 $\theta$ 平移 $\pi$，密度不变而两坐标取负，故二者加权均值都为零。分别用 $\cos^2\theta=(1+\cos2\theta)/2$、$\sin^2\theta=(1-\cos2\theta)/2$，分母为
$$
\int_0^{2\pi}\cos^2\theta(1+\varepsilon\cos2\theta)\,d\theta
=\pi(1+\varepsilon/2),\qquad
\int_0^{2\pi}\sin^2\theta(1+\varepsilon\cos2\theta)\,d\theta
=\pi(1-\varepsilon/2).
$$
这给商 $1/(1+\varepsilon/2)$ 和 $1/(1-\varepsilon/2)$。当 $\varepsilon\ne0$ 时不相等，其中较小的那个已小于一；但两分母仍相加为测度的总质量 $2\pi$。因此两条坐标共用的估计不要求各自单独取得同样的商。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 设该转角为 $\varpi=e^{2\pi i/m}$。由测度不变性，$\int z\,d\mu=\int\varpi z\,d\mu=\varpi\int z\,d\mu$，而 $\varpi\ne1$，所以该一次矩为零。因 $B_0(z)=z$，已经居中。若 $m\ge3$，则 $\varpi^2\ne1$，相同论证给 $\int z^2\,d\mu=0$。令 $z=x+iy$，分别取实部、虚部，得到 $\int x^2\,d\mu=\int y^2\,d\mu$ 与 $\int xy\,d\mu=0$。只有二阶旋转时，$\varpi^2=1$，所以不能直接推出后两条。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 若归一化上界取等，两项各自的 Rayleigh 差均非负，所以都必须为零。实际上只要一个试验坐标达到最小商就够：例如 $u_1$ 满足边界条件，在圆周反推得 $(|G'|^{-1}-\sigma_1)\operatorname{Re}z=0$。$\operatorname{Re}z$ 只在两点为零，故 $|G'|$ 在其余圆周恒为 $\sigma_1^{-1}$，由连续性在那两点也相同。随后 $\log|G'|$ 用调和最大原理在盘内也为常数，开映射定理迫使 $G'$ 恒定，故 $G$ 仿射。因此若 $G$ 不仿射，连这两个试验函数中的任意一个都不能单独达到最小商，更不可能整体取等。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 令 $P(s)=ab s^2-(a+b)\coth\ell\,s+1$，其较小根为 $\sigma_1$。欲使归一化值大于 $2\pi$，恰要求 $\sigma_1>s_0=1/(a+b)$。二次式的顶点处 $s_{\mathrm{v}}=(a+b)\coth\ell/(2ab)>s_0$，因为 $(a+b)^2\ge4ab$ 且 $\coth\ell>1$。所以 $s_0$ 在较小根左侧恰当且仅当 $P(s_0)>0$。由 $\coth\ell=(1+q^2)/(1-q^2)$，
$$
P(s_0)
=\frac{q}{(1+q)^2}+1-\frac{1+q^2}{1-q^2}
=\frac{q(1-3q-2q^2)}{(1+q)^2(1-q)} .
$$
分母正，故超过 $2\pi$ 的精确范围是 $0<q<(\sqrt{17}-3)/4$，在临界半径比恰好相等，高于临界比则小于。$a/b=1/4$ 与 $1/2$ 分居临界值两侧，所以前面的两个单例并不矛盾。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** $g=x$ 有 $g'=1,g''=0$，故第一和式为 $\int_0^L u_1^2\,dx=1$。第二和式为 $4\|u_1'\|_2^2=4(\pi/L)^2$，既可由求导积分，也可由 $u_1$ 的归一化能量求得。将 $g$ 减掉 $L/2$ 时，$a_{1j}$ 只在 $j=1$ 处减少 $L/2$，因为 $\langle u_1,u_j\rangle=\delta_{1j}$；而此处的谱差为零，故两条和式都不变。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 特征值为 $m^2+n^2$，$m,n$ 从一开始，因此前四项为 $2,5,5,8$，中间的两个五来自 $(1,2),(2,1)$。$k=2$ 时实际谱隙 $0$，(14.2) 的右侧为 $4(2+5)/(2\cdot2)=7$。$k=3$ 时谱隙 $3$，上界为 $4(2+5+5)/(2\cdot3)=8$。重复特征值跨过截断时，结论只是对零谱隙给出一个非负界，不需要对其中两个振型人为排序。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** $g=v\cdot x$ 有 $\nabla g=v,\Delta g=0$，且 $|v|=1$，故两条和式右侧分别为 $1$ 与 $4\|\partial_vu_i\|_2^2$。同样让低频方块相消，得到 $\lambda_{k+1}-\lambda_k\le(4/k)\sum_{i\le k}\|\partial_vu_i\|_2^2$。令长边为 $L$、短边为 $L/3$，记 $b=(\pi/L)^2$。谱为 $b(m^2+9n^2)$，首两项是 $10b,13b$（仅把长边方向的 $m$ 从一改到二）。第一振型沿长边的导数能量为 $b$，故方向界是 $4b$；(14.2) 给 $4\lambda_1/2=20b$，实际谱隙为 $3b$。保留方向信息在长薄矩形上更有用。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 不相交分量的谱合并后保持重数。令 $b=(\pi/L)^2$，前四项为 $b,b,4b,4b$。$k=1$ 时左侧为零，右侧为 $4b$；$k=2$ 时左侧为 $3b$，右侧仍为 $4(b+b)/2=4b$。若恰在重根中间切开，谱差可能为零，而证明只要求 $j>k$ 时 $\lambda_j-\lambda_i\ge\lambda_{k+1}-\lambda_k\ge0$。这个要求不受重数影响；基可以选在各分量上单独支承，也可以在等谱空间中作正交变换。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 用 $\sin^2\theta=(1-\cos2\theta)/2$ 与给定积分，得到 $\int x^2u_1^2\,dx=L^2(1/3-1/(2\pi^2))$。第一条和式因此是 $4L^2(1/3-1/(2\pi^2))$。第二条和式为 $\|4x u_1'+2u_1\|_2^2$，其中 $2u_1$ 来自 $\Delta g=g''=2$。由分部积分 $\int x u_1'u_1=-1/2$，而 $\cos^2$ 的积分给 $\int x^2(u_1')^2=\pi^2/3+1/2$。平方展开并合并便得 $16(\pi^2/3+1/2)+16(-1/2)+4=16\pi^2/3+4$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** $\mu=7/2$、$v=(3/2)^2=9/4$。$d=2$ 时 (15.3) 给 $t^2-7t+27/4\le0$，较大的根为 $7/2+\sqrt{11/2}$。因此 $z=\mu+t\le7+\sqrt{11/2}$，约为 $9.35$。舍去方差后只得 $z\le(1+4/2)\mu=21/2=10.5$，确实较宽。两种界都能约束真实的 $5$；保留方差提升的是根据已给信息能得到的上界，并非保证任何具体形状取等。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 阈值处两个等于五的特征值都没有正的距离，只有二这一项。所以 $R_1(5)=3,R_2(5)=9$，且 $R_2'(5)=2R_1(5)=6$。新进的两项都是 $(z-5)_+^2$，在五的左右导数都是零，故平方和可微。对一次和而言，新进的是两项 $(z-5)_+$，每项从右增加斜率一；令 $z$ 停在五附近且没有别的特征值，则斜率从左侧的一变成右侧的三。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** 区间谱此时为 $j^2$，在 $1<z<4$ 仅有第一项贡献，故比值是 $(z-1)^2z^{-5/2}$（$d=1$）。导数为
$$
(z-1)z^{-7/2}\frac{5-z}{2}>0
\qquad(1<z<4).
$$
这与定理的单调方向一致。跨过四以后应纳入新项，所以不能把这个单项导数外推到整个半轴。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 令 $G(z_0)=(z_0-\lambda_1)^2/z_0^{2+d/2}$。它在 $z_0\downarrow\lambda_1$ 和 $z_0\to\infty$ 都趋零。正区间内对数导数是 $2/(z_0-\lambda_1)-(2+d/2)/z_0$，于是唯一最大点为 $z_0=(1+4/d)\lambda_1$。代回 (15.5)，得到
$$
N(z)\ge
\frac{(4/d)^2}{(1+4/d)^{2+d/2}}
\left(\frac{z}{\lambda_1}\right)^{d/2}
\qquad \bigl(z\ge(1+4/d)\lambda_1\bigr).
$$
最佳是指仅用第一项构造的这个下界；若还知道更多低频，直接使用 $R_2(z_0)$ 可以给出另一条较强的比较。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 拉伸后各特征值为 $L^{-2}\lambda_i$，故 $\widetilde R_2(z)=\sum_i(z-L^{-2}\lambda_i)_+^2=L^{-4}R_2(L^2z)$。于是
$$
\frac{\widetilde R_2(z)}{z^{2+d/2}}
=L^d\frac{R_2(L^2z)}{(L^2z)^{2+d/2}} .
$$
右侧把阈值换成与原区域对应的值后，剩下的是 $L^d$；这和区域的 $d$ 维体积缩放相同。单调性本身不会告诉我们比值高频极限的具体常数，只说明这种归一化在尺度上与体积相容。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 取
$$
K_t=\begin{pmatrix}3&0&0\\0&3&0\\0&0&1\end{pmatrix}
+t\begin{pmatrix}1&2&1\\2&1&-2\\1&-2&0\end{pmatrix}.
$$
对小 $|t|$ 仍正定。压缩的正交特征方向为 $(1,1)$ 与 $(1,-1)$，对应斜率 $3,-1$；耦合到第三坐标的一阶项不会进入压缩。两条按升序排列的簇特征值在 $t>0$ 分别为 $3-t+O(t^2),3+3t+O(t^2)$；在 $t<0$ 分别为 $3+3t+O(t^2),3-t+O(t^2)$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 对每个簇成员，精确谱值为 $(1+t)^{-2}\lambda$，所以所有一阶斜率都为 $-2\lambda$。实对称矩阵的全部特征值相等，则矩阵恰为这一标量乘单位阵。代入 $v(x)=x\cdot n(x)$ 得
$$
\int_{\partial\Omega}(x\cdot n)\,\partial_n u_i\,\partial_n u_j\,ds
=2\lambda\,\delta_{ij}.
$$
这个结论包括 $i\ne j$ 时积分为零。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 对系数向量 $a\in\mathbb R^m$ 对应的 $u=\sum_i a_i u_i$，有 $-a^\top M(v)a=\int_{\partial\Omega}v(\partial_n u)^2\,ds\ge0$，故 $M(v)$ 负半定。谱定理把 $-a^\top M(v)a$ 写成非负特征值乘坐标平方的和；该量为零当且仅当 $a\in\ker M(v)$。等价地，$\partial_n u$ 在边界测度 $v\,ds$ 下几乎处处为零。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 未排序的两项为 $(1+pt)^{-2}+4(1+qt)^{-2}$ 和 $4(1+pt)^{-2}+(1+qt)^{-2}$，故斜率依次为 $-2p-8q$ 与 $-8p-2q$。它们相差 $6(p-q)$，一阶分裂当且仅当 $p\ne q$。面积的一阶变化为 $\pi^2(p+q)$；若保持到一阶，则 $q=-p$，斜率为 $6p,-6p$，任何 $p\ne0$ 的此类拉伸都会一阶分裂。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 参数每一侧，簇位移的多重集合都可逐项写为 $t\mu_j+O(t^2)$，只是有序编号不同。平方再求和得到 $G(t)=t^2\sum_j\mu_j^2+O(|t|^3)$，而 $\sum_j\mu_j^2=\operatorname{tr}(M(v)^2)$。若 $G(t)=o(t^2)$，非负的平方和为零，所有 $\mu_j=0$，即 $M(v)=0$，并不能推出重数不变：如普通对称矩阵 $\lambda I+\operatorname{diag}(t^2,-t^2)$，一阶全为零，但非零 $t$ 已分裂。这里反例说明的是一阶谱信息的局限；不需要把它实现成某个边界变形。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 常数积分总为零。若 $k\ne2\nu$，正交性给 $I_c=I_s=0$，两条一阶斜率同为零。若 $k=2\nu$，余弦速度给 $I_c=\pi R,I_s=0$，斜率为 $-\lambda,+\lambda$。正弦速度交换了两个积分的作用：命中时 $I_c=0,I_s=\pi R$，得到同一间隔；未命中则仍不分裂。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 有 $I_0=2\pi Ra,\ I_c=\pi Rb,\ I_s=0$。面积导数为 $RI_0=2\pi R^2a$，两条斜率为 $-2\lambda a-\lambda|b|$ 与 $-2\lambda a+\lambda|b|$，迹导数为 $-4\lambda a$。去掉共同的均值 $-2\lambda a$ 后，只剩 $\pm\lambda|b|$，不依赖 $a$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 取 $v=G-\overline G$，它零平均而不恒零。先延拓成边界附近的光滑法向场，得到一条面积变化只是 $O(t^2)$ 的形变，再乘 $(|\Omega|/|\Omega_t|)^{1/2}$ 真正修正面积。因修正没有一次项，命题 17.1 给
$$
S'(0)=-\int_{\partial\Omega}(G-\overline G)G\,ds
=-\int_{\partial\Omega}(G-\overline G)^2\,ds<0.
$$
取小正参数使总和严格下降。将初始方向取反，沿同样的构造则使导数严格正，总和严格上升。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 两个圆盘的第一特征值分别为 $\lambda/(1+t)$ 和 $\lambda/(1-t)$，由 $R^{-2}$ 缩放得到。对小 $|t|$ 两盘仍分离，各自后续特征值在初始点与这个簇有正间隙，所以排序后的前两项是 $\lambda/(1+|t|)$、$\lambda/(1-|t|)$。总和为 $2\lambda/(1-t^2)$，导数在零处为 $0$，二阶导数为 $4\lambda$。两个未排序支的斜率是 $\pm\lambda$，都不为零；因此从迹一阶消失不能推出单项一阶静止。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 在 $L^2([0,2\pi],d\theta)$ 中，$\cos(2\nu\theta)$ 与 $\sin(2\nu\theta)$ 正交，平方范数都为 $\pi$。所以 $v$ 在它们的张成空间上的投影平方范数为 $(I_c^2+I_s^2)/\pi$，不超过 $\int v^2=\pi R^2$，等号恰为 $v$ 本来就在这个空间中。由命题 17.3，最大的斜率间隔为 $2\lambda$。取等的速度正是 $R\cos(2\nu\theta-\varphi)$（任意相位 $\varphi$），其平均确实为零。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 设长度倍率为 $s=1+pt$。在二维，梯度缩 $s^{-1}$、体积元乘 $s^2$，所以拉回后的 $a_t=a_0$；边界长度乘 $s$，故 $b_t=s b_0$。弱方程中的特征值于是乘 $s^{-1}$，整簇的斜率都为 $-p\sigma$。更直接地，由 $a'_0-\sigma b'_0$ 在边界正交归一基上即 $-p\sigma I$，得
$$
\int_{\partial\Omega}p(x\cdot n)
(\nabla_\tau u_i\cdot\nabla_\tau u_j-\sigma^2u_i u_j-\sigma H u_i u_j)\,ds
=-p\sigma\,\delta_{ij}.
$$
不只是对角线为 $-p\sigma$，同一归一基中的交叉项也为零。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 平移场 $V=w$ 的导数矩阵与全散度皆零，切向散度也为零，因此 (18.2) 的两个导数都为零。把 $h=w\cdot n$ 代入 (18.3) 可得对任意常向量 $w$
$$
\int_{\partial\Omega}(w\cdot n)
(\nabla_\tau u_i\cdot\nabla_\tau u_j-\sigma^2u_i u_j-\sigma H u_i u_j)\,ds=0 .
$$
虽然平移包含非零的法向与切向分量，沿边界的纯换参数部分已经在两个弱形式之间抵消。若只把其中一条切向导数另当作谱变化，就会破坏平移所需的恒等式。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 若 $\sigma=0$，在弱式中取 $v=u$ 得 $\int_\Omega|\nabla u|^2=0$，故连通域内 $u$ 常数；反过来常数直接满足。代入 (18.3) 时 $\nabla_\tau u=0$、$\sigma=0$，故零簇的形状斜率为零。设 $K_t$ 为证明中的紧算子，在特征值换元 $\kappa=(1+\sigma)^{-1}$ 下，零 Steklov 特征值对应正数 $\kappa=1$ 而非紧算子的零谱点；它是重数一的孤立点，可以用相同压缩。加上的边界质量正使常数也有有限的正范数。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 由 $\partial_\tau=R^{-1}\partial_\theta$，该切向场的切向散度为 $2\cos(2\theta)/R$，法向速度为零。边界上 $u^2=\cos^2\theta/(\pi R)$，故
$$
b'_0(u,u)=\frac2{\pi R}\int_0^{2\pi}\cos(2\theta)\cos^2\theta\,d\theta
=\frac1R .
$$
这里 $\sigma=1/R$。上一节边界通量计算在 $h=0$ 时给 $a'_0(u,u)=-\sigma\int V_\tau\cdot\nabla_\tau(u^2)=\sigma b'_0(u,u)=1/R^2$。因此 $a'_0-\sigma b'_0=0$；变化来自共同搬运下测试函数的参数化，域谱的一阶项并没有改变。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 对 $t>0$ 逐项使用 $\sigma+t\mu_j+O(t^2)$；$t<0$ 仅将 $\mu_j$ 的排列反转。相加或相乘时排列不起作用，因此
$$
\sum_{j=1}^m\sigma_j(t)=m\sigma+t\operatorname{tr}M+O(t^2),\qquad
\prod_{j=1}^m\sigma_j(t)=\sigma^m+t\sigma^{m-1}\operatorname{tr}M+O(t^2).
$$
两式的线性系数在两侧相同，就是各自的导数。单个有序位置可能在 $t$ 的两侧跟随不同的一阶分支，和与乘积则不会区分这些排列。这是簇的对称函数可微，不是说每个编号都可微。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**习题 19.1 解。** $\bar h=R a_0,\ a_4=R a,\ b_4=R b$，其余所需系数为零。故
$$
M_2=-\frac{2a_0}{R}I_2-\frac5R\begin{pmatrix}a&b\\b&-a\end{pmatrix}.
$$
两项展开分别为 $2/R-2a_0 t/R-(5/R)\sqrt{a^2+b^2}|t|+O(t^2)$ 和把绝对值项改正号的式子。在 $m=1$ 簇需要的是频率二，但它不存在；两项同为 $1/R-a_0t/R+O(t^2)$，只发生共同的一阶移动。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**习题 19.2 解。** $\bar h=a_4=0,\ b_4=b$，故 $M_2=\begin{pmatrix}0&-5b\\-5b&0\end{pmatrix}$。向量 $(1,1)/\sqrt2$ 的特征值为 $-5b$，向量 $(1,-1)/\sqrt2$ 的特征值为 $+5b$，对应归一函数 $(u_c+u_s)/\sqrt2$ 与 $(u_c-u_s)/\sqrt2$。当 $t>0$，前者给较小支路的一阶方向；$t<0$ 时有序位置相反。这里说的是原子空间的分裂组合，不是说边界变形后的振型在所有点仍等于这些原函数。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**习题 19.3 解。** 这个 $h$ 只有频率一、无平均，因此每个双簇用到的平均和频率 $2m$ 系数都为零；所有分裂斜率为零。写 $w=(a,b)$、$e_\theta=(\cos\theta,\sin\theta)$，平移后的圆沿该射线满足 $|r e_\theta-tw|^2=R^2$，正的交点为
$$
r=t h(\theta)+\sqrt{R^2-t^2(\|w\|^2-h(\theta)^2)}
=R+t h(\theta)-\frac{t^2}{2R}(\|w\|^2-h(\theta)^2)+O(t^4).
$$
当 $w\ne0$，该二阶项不是恒零，所以只作 $R+t h$ 是同一份一阶速度，但不是同一个精确变形。真正的平移保整个谱；径向图的一阶零斜率不能预言它的更高阶。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**习题 19.4 解。** 设 $\lambda=m/R$。从 (19.2) 获得簇和在零处的导数 $-2m\bar h/R^2$、积的导数 $\lambda(-2m\bar h/R^2)$；共同的 $|t|$ 项相消。又 $P'(0)/P(0)=\bar h/R$，所以
$$
\begin{aligned}
\frac{(P(\sigma_-+\sigma_+))'(0)}{P_0}
&=(\bar h/R)\,2\lambda-2m\bar h/R^2=0,\\
\frac{(P^2\sigma_-\sigma_+)'(0)}{P_0^2}
&=2(\bar h/R)\lambda^2-\lambda\,2m\bar h/R^2=0 .
\end{aligned}
$$
个别排序项可能换了支路、只有单侧斜率；两项的和与积是簇的对称量，不依赖一阶支路被怎样排序，故它们的双侧导数存在。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**习题 19.5 解。** 在内积 $\pi^{-1}\int uv$ 中，$\cos(2m\theta)$、$\sin(2m\theta)$ 是两个正交单位向量。$h$ 在其张成空间的投影的范数平方是 $a_{2m}^2+b_{2m}^2$，由正交分解不超过 $h$ 范数平方，故 $\rho_m\le1$。两有序右斜率之差是 $2K_m\rho_m$，最大值为
$$
2K_m=\frac{m(2m+1)}{R^2}.
$$
取等要求范数用满且没有正交余项，所以且仅所以 $h=a\cos(2m\theta)+b\sin(2m\theta)$、$a^2+b^2=1$。这些函数自动零平均。这里最大化的是对给定形状的小扰动产生的一阶差，不是把任意有限扰动也变成最优。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** $\phi^2=a^2+2abz+b^2z^2$，所以第一项是 $\pi|ab|^2/4+\pi|b|^4/8$。边界相关的唯一正频率为 $d_1=b\overline a$，贡献第二项的 $\pi|ab|^2/4$。两者相减只留 $\pi|b|^4/8$，恰为半径 $|b|$ 的圆盘，不论 $a$ 在哪里。若漏掉调和校正，会把平移错判成刚度增加。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 映射扰动的差分至多为 $(2|\alpha|+3|\beta|)|z-w|$，故题设确保该映射单叶并且 $\phi'$ 不消失。面积为 $\pi(1+2\alpha^2+3\beta^2)$。非恒定的平方系数按次数 $2,3,4,5,6$ 排列为 $1,2\alpha,\alpha^2+2\beta,2\alpha\beta,\beta^2$；正频率的边界相关为 $d_1=\alpha(1+\beta)$、$d_2=\beta$。代入 (20.2) 得
$$
\mathcal T=\frac{\pi}{16}
 [2+8\alpha^2+8\beta^2+4\alpha^4+8\alpha^2\beta+
                       16\alpha^2\beta^2+6\beta^4].
$$
同面积圆盘的刚度为 $\tfrac{\pi}{8}(1+2\alpha^2+3\beta^2)^2$。取其比值，二阶展开是 $1-2\beta^2+O((|\alpha|+|\beta|)^3)$；$\alpha^2$ 的二阶贡献抵消，不代表纯 $\alpha$ 方向对有限形状没有影响。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 预复合旋转使 $a_n$ 乘 $e^{\mathrm i n\theta_0}$，于是平方系数 $c_n$ 乘同样的相位，$d_k$ 乘 $e^{\mathrm i k\theta_0}$。模平方和均不变，面积也不变；同一圆盘参数的旋转仅是重参数化。像域上乘 $s e^{\mathrm i\theta_0}$ 则使面积系数的模平方乘 $s^2$、$c_n$ 的模平方乘 $s^4$（还带无关的公共旋转），且 $d_k$ 本身乘 $s^2$。故对刚度，两项分别乘 $s^4$；以 $s=1$ 就是纯旋转不变性。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 令 $m=1$，(20.3) 的分子是 $1+4\varepsilon^2+2\varepsilon^4$，分母是 $1+4\varepsilon^2+4\varepsilon^4$。归一化亏量恰为 $2\varepsilon^4/(1+2\varepsilon^2)^2$，首项 $2\varepsilon^4$；未归一化的首项是 $\pi R^4\varepsilon^4/4$。只要非零的 $\varepsilon$ 满足单叶条件，亏量就严格正。等号唯一性要求的是完整的刚度之差为零，并不要求它从二阶就开始严格。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 设轴向单位长度压力降为 $G$、动力黏度为 $\mu$。稳态速度满足 $-\Delta U=G/\mu$，无滑移给边界零值，故 $U=(G/\mu)u$，体积流量为 $(G/\mu)\mathcal T$。本题 $3|\varepsilon|=3/5<1$，可用 (20.3)。代 $m=2,\varepsilon=1/5$ 得比值 $(728/625)/(784/625)=13/14$，即同一压力梯度下波纹截面的流量为圆截面的 $13/14$。若坚持同一体积流量，则波纹截面的压力梯度须为圆盘的 $14/13$，不是再乘 $13/14$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 未修正的面积是 $\pi R^2(1+\varepsilon^2\langle f^2\rangle)$。用 $\sqrt{1+\varepsilon^2\langle f^2\rangle}$ 除半径，每个实际面积就严格为 $\pi R^2$。新极径展开为
$$
r_\varepsilon=R[1+\varepsilon f-\tfrac12\varepsilon^2\langle f^2\rangle+O(\varepsilon^3)].
$$
修正因子的首项在二阶，且与 $\theta$ 无关；因此一阶的 $f$ 完全没变，二阶均值刚好满足 (21.2)。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** $\int_0^{2\pi}\cos^2 2\theta=\int_0^{2\pi}\sin^2 3\theta=\pi$，交叉积分为零。两个权重分别是 $2-1=1$、$3-1=2$，所以 (21.3) 的亏量为 $(9\pi R^4/4)\varepsilon^2+O(\varepsilon^3)$。原轮廓的平方积分为 $5\pi$，与 $f_{\rm alt}=\sqrt5\cos2\theta$ 相同，但后者全用权重一，亏量成为 $(5\pi R^4/4)\varepsilon^2+O(\varepsilon^3)$。均方相同并不足以得到相同的形状效用。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 圆方程是 $r^2-2\varepsilon Rr\cos\theta+\varepsilon^2R^2=R^2$。取正根
$$
r=R[\varepsilon\cos\theta+\sqrt{1-\varepsilon^2\sin^2\theta}]
 =R[1+\varepsilon\cos\theta-\tfrac12\varepsilon^2\sin^2\theta+O(\varepsilon^4)] .
$$
所以 $f=\cos\theta$, $g=-\sin^2\theta/2$，其平均为 $0,-1/4$，与 $\langle f^2\rangle=1/2$ 匹配。$f$ 只有 $\pm1$ 频率，刚度二阶亏量为零；实际上几何只作平移，所有阶的刚度变化均为零。这里精确的平移比任选一个拥有相同 $f$ 的支路约束更强。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 取 $g=0$ 时，$\int_{B_R}u_2=(R^2/2)\int u_2(R)$ 中的 $R^2 f^2/4$ 不再被 $g$ 抵消，因此比严格等面积的二次系数多出 $(R^4/8)\int f^2$。具体是
$$
\mathcal T(\Omega_\varepsilon)=\frac{\pi R^4}{8}
  +\varepsilon^2\frac{R^4}{4}\int f\left(\tfrac32-|D|\right)f\,d\theta
  +O(\varepsilon^3).
$$
对 $\cos2\theta$，二次变化为 $-\pi R^4\varepsilon^2/8$，只有严格等面积变化 $-\pi R^4\varepsilon^2/4$ 的一半。这不是不同的 Hessian 算法给了矛盾答案：路径的面积本来就相差二阶。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 用 $\tau$ 参数化单位圆，像点是 $s e^{\mathrm i\tau}(1+\varepsilon e^{\mathrm i m\tau})$。像极角满足 $\theta=\tau+\varepsilon\sin m\tau+O(\varepsilon^2)$，故 $\tau=\theta-\varepsilon\sin m\theta+O(\varepsilon^2)$。该点的模是 $s[1+\varepsilon\cos m\tau+\tfrac12\varepsilon^2\sin^2 m\tau+O(\varepsilon^3)]$。又 $s/R=1-(m+1)\varepsilon^2/2+O(\varepsilon^4)$，代回即得 $f(\theta)=\cos m\theta$ 与 $g(\theta)=(m+1/2)\sin^2 m\theta-(m+1)/2$。于是 (21.3) 给亏量 $(\pi R^4/4)(m-1)\varepsilon^2+O(\varepsilon^3)$。按 $\pi R^4/8$ 归一化，系数为 $2(m-1)$，与 (20.3) 的精确展开相同。

</div>

## 第二十二章　圆环的扭转刚度、等面积亏量与小孔尺度

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

这里 $L=\log2,D_2=3$，解为

$$
u(r)=\frac{4-r^2}{4}-\frac{3}{4\log2}\log(2/r),\qquad 1\le r\le2.
$$

驻点半径 $r_*=\sqrt{3/(2\log2)}$，它介于 $1,2$，由导数符号变化知此圆周取得最大值。刚度为

$$
\mathcal T=\frac\pi8\left(15-\frac9{\log2}\right).
$$

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

当 $1<t<z$ 时，严格有 $1/z<1/t<1$。积分得

$$
1-\frac1z=\frac{z-1}{z}<\int_1^z\frac{dt}{t}=\log z<z-1.
$$

取 $z=R^2/a^2$，于是 $2L=\log z$。由 $\log z<z-1$，得 $a^2<D_2/(2L)$；由 $\log z>1-1/z$，得 $D_2/(2L)<R^2$。开平方即得 $a<r_*<R$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

由 $u'(r)=-r/2+D_2/(4Lr)$，得

$$
2\pi\int_a^R r |u'|^2\,dr
=2\pi\int_a^R\left(\frac{r^3}{4}-\frac{D_2r}{4L}
+\frac{D_2^2}{16L^2r}\right)dr.
$$

依次积分，三项为 $\pi(R^4-a^4)/8$、$-\pi D_2^2/(4L)$ 与 $\pi D_2^2/(8L)$，相加为

$$
\frac\pi8\left(R^4-a^4-\frac{D_2^2}{L}\right),
$$

正好等于独立对 $u$ 本身积分所得到的刚度值。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

等面积圆盘半径为 $\sqrt{D_2}$，其刚度 $\pi D_2^2/8$。比较闭式可得

$$
\mathcal T(B_{\sqrt{D_2}})-\mathcal T(\Omega_{a,R})
=\frac{\pi D_2}{8L}(D_2-2a^2L).
$$

由第二题的对数上界，括号严格为正。固定 $R$，并令 $a\to0$，将亏量乘 $L$，得到 $\pi D_2(D_2-2a^2L)/8\to\pi R^4/8$，其中 $a^2L\to0$。同样的极限对原圆盘亏量成立，因此两者均等价于 $\pi R^4/(8L)$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

记 $\tau=h/R$。Taylor 展开后

$$
\begin{aligned}
\frac{D_2^2}{L R^4}
&=(4\tau^2-4\tau^3+\tau^4)
(\tau^{-1}-1/2-\tau/12+O(\tau^2))\\
&=4\tau-6\tau^2+\frac83\tau^3+O(\tau^4),
\end{aligned}
$$

而 $(R^4-a^4)/R^4=4\tau-6\tau^2+4\tau^3+O(\tau^4)$。两式相减再乘 $\pi R^4/8$，给出 $\mathcal T=\pi R h^3/6+O(h^4)$，所求极限为 $\pi R/6$。

等面积圆盘刚度为 $\pi(2Rh-h^2)^2/8=\pi R^2 h^2/2+O(h^3)$，所以归一化比为

$$
\frac{\mathcal T(\Omega_{R-h,R})}{\mathcal T(B_{\sqrt{D_2}})}
=\frac h{3R}+O((h/R)^2)\longrightarrow0.
$$

</div>

## 第二十三章　平面小孔的相对容量与扭转刚度损失

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

径向导数 $h'(r)=-1/(r\log(R/a))$，所以

$$
2\pi\int_a^R r|h'(r)|^2dr
=\frac{2\pi}{\log(R/a)^2}\int_a^R\frac{dr}{r}
=\frac{2\pi}{\log(R/a)}.
$$

孔内梯度为零，所以这就是整个外域的能量。外半径换为 $R^2/a$ 后，对数分母成为 $\log(R^2/a^2)=2\log(R/a)$，故容量恰减半。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

容量对外域包含关系反向单调，故

$$
\frac{2\pi}{\log(4/a)}\le\operatorname{cap}_\Omega(K_a)
\le\frac{2\pi}{\log(1/a)}.
$$

两边乘 $\log(1/a)$，下界为 $2\pi\log(1/a)/[\log(1/a)+\log4]\to2\pi$，上界恰为 $2\pi$。夹逼得所求极限为 $2\pi$。这一结论只用两个包络圆盘，不要求外域本身圆形。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

原圆盘的解为 $u(x)=(R^2-|x|^2)/4$，故

$$
U=u(x_0)=\frac{R^2(1-\lambda^2)}4,\qquad
2\pi U^2=\frac{\pi R^4(1-\lambda^2)^2}8.
$$

由于 $\lambda<1$ 固定，可以将任意固定的适当参考尺度换成 $R$ 而不改变对数首项，所以亏量等价于 $\pi R^4(1-\lambda^2)^2/[8\log(R/a)]$。与中心小孔相比，系数比为 $(1-\lambda^2)^2$。$\lambda=1/2$ 时该比为 $9/16$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

取任意紧支于 $\Omega_a$ 的光滑测试函数 $\varphi$，向孔内零延拓后是原域可用的测试函数且在孔内为零。因此由两域弱方程相减，

$$
\int_{\Omega_a}\nabla w_a\cdot\nabla\varphi
=\int_{\Omega_a}\varphi-\int_{\Omega_a}\varphi=0,
$$

即 $\Delta w_a=0$ 于 $\Omega_a$ 的分布意义下；调和正则性给出内部调和函数。原扭转函数限制到穿孔域，仍满足内部 Poisson 方程与原外边界零值，却不满足内圆边界零值：该内圆位于原域内部，$u>0$。因此它一般不在穿孔区域的 $H_0^1$ 空间内，不能充当带新零边界条件的弱解；必须减去调和校正。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

穿孔面积为 $A_0-\pi a^2$。放大倍数

$$
r_a=\sqrt{\frac{A_0}{A_0-\pi a^2}},\qquad
r_a^4=(1-\pi a^2/A_0)^{-2}=1+O(a^2).
$$

由平面刚度四次缩放规律，补偿后的刚度为 $r_a^4\mathcal T(\Omega_a)$。原域刚度与之差可写为

$$
\mathcal T(\Omega)-\mathcal T(\Omega_a)
-(r_a^4-1)\mathcal T(\Omega_a).
$$

最后一项为 $O(a^2)$，因为包含单调性给 $\mathcal T(\Omega_a)\le\mathcal T(\Omega)$。定理23.3 的首项为正的常数乘 $1/\log(R_-/a)$，且 $a^2\log(R_-/a)\to0$。故面积缩放修正不改变对数首项，等面积刚度亏量也等价于 $2\pi u(x_0)^2/\log(R_-/a)$。

</div>

<div data-mb-solution="ch23-ex06-answer" data-mb-for="ch23-ex06">

**练习 23.6 题解。** 取 $0<a<1/4$，令径向函数 $h_a$ 在半径 $a$ 内为一、在半径一以外为零，中间取 $\log(1/r)/\log(1/a)$。它的梯度在中间环带上模长为 $1/(r\log(1/a))$，故
$$
\int |\nabla h_a|^2
=\frac{2\pi}{\log(1/a)} .
$$
用半径小于 $a/2$ 的非负单位积分平滑核卷积，得到 $\eta_a\in C_c^\infty(D)$，仍在原点邻域等于一。卷积由 Jensen 不等式控制梯度能量不增，所以（23.1）的容量为零。

对任意 $\varphi\in C_c^\infty(D)$，令 $\varphi_a=(1-\eta_a)\varphi$，它属于 $C_c^\infty(D\setminus\{0\})$。由乘积法则，
$$
\|\nabla(\varphi-\varphi_a)\|_2
\le\|\varphi\|_\infty\|\nabla\eta_a\|_2
+\|\nabla\varphi\|_\infty\|\eta_a\|_2
\longrightarrow0 .
$$
第二项用 Poincaré 不等式估计。梯度范数在 $H_0^1(D)$ 上等价于通常范数，故由密度得 $H_0^1(D)$ 的所有元素都在去点空间的零延拓像中；反向包含由零延拓直接得到。点附近的截断可以用趋零能量完成，而线段上的迹估计（23.2）给出至少为 $2$ 的容量下界，并排除了在缝上有非零迹的函数。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** $h=1$ 给 $k_0=\pi/2,k_1=3\pi/2$。系数为 $a_0=2/(\pi/2)^3=16/\pi^3$，$a_1=-2/(3\pi/2)^3=-16/(27\pi^3)$。交替因子来自积分 $\int_{-1}^1\cos(k_n y)dy=2\sin k_n/k_n=2(-1)^n/k_n$，而两次分部积分只贡献正的波数平方因子。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 各级数项严格为正，所以仅保留 $n=0$ 给

$$
D(L,h)\ge\frac{256h^4}{\pi^5}\tanh(\pi L/(4h))>0.
$$

每个双曲正切严格小于一，故 $D(L,h)<C_0h^4$，其中 $C_0=248\zeta(5)/\pi^5$。由第24.4节的指数界，$0<C_0-D/h^4\le2C_0e^{-\pi L/(2h)}$，当长宽比增大时趋零，故上界的相对误差趋零。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 将 $h=b/2$ 代入：$(2/3)Lh^3=Lb^3/12$，$256h^4=16b^4$，而 $(2n+1)\pi L/(4h)=(2n+1)\pi L/(2b)$。因此

$$
\mathcal T(R_{L,b/2})=\frac{Lb^3}{12}-\frac{16b^4}{\pi^5}\sum_{n\ge0}
\frac{\tanh((2n+1)\pi L/(2b))}{(2n+1)^5}.
$$

同时取 $L\mapsto rL,b\mapsto rb$，比值 $L/b$ 不变，而主项 $Lb^3$ 与修正项的外因子 $b^4$ 都乘 $r^4$，符合第八章的缩放律。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 由 $\sinh t\cosh t-t>0$，$\tanh(t)/t$ 在正轴严格递减；取 $t=k_nL/2$，每个 $\tanh(k_nL/2)/L$ 都严格递减。各级数系数为正，任意 $L_2>L_1>0$ 可逐项比较共同收敛的级数，至少第一项严格，所以 $D(L,h)/L$ 严格递减。因 $\mathcal T/L=2h^3/3-D/L$，前者严格递增；又 $D<C_0h^4$ 与 $L$ 无关，故极限为 $2h^3/3$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 将 $D(L,h)/h^4\to C_0$ 与带形主项比较，得到

$$
\frac{D(L,h)}{(2/3)Lh^3}\sim \frac{3C_0}{2}\frac hL
=\frac{372\zeta(5)}{\pi^5}\frac hL.
$$

相对亏损在长宽比增大时趋零。若保持 $L/h$ 固定、两坐标同时缩放，$D$ 与带形主项都按缩放因子的四次方变化，因此相对亏损完全不变，不存在这种长条趋近过程。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** $H=h_0$，$\int h^3h'^2=0$，所以

$$
0\le \frac23L\varepsilon^3h_0^3-\mathcal T(\Omega_\varepsilon)
\le\left(\frac49h_0^3+\frac{16}{15}h_0^5\right)\varepsilon^4.
$$

上一章矩形公式在实际半宽 $\varepsilon h_0$ 时给出亏损 $\sim C_0\varepsilon^4h_0^4$。因此这个上界虽不试图取得精确常数，但给出相同的四次尺度。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 由多项式直接积分或 Beta 积分得 $\int_0^1 x^3(1-x)^3dx=1/140$。又 $h'=1-2x$，

$$
\begin{aligned}
\int_0^1 h^3h'^2dx
&=\int_0^1 x^3(1-x)^3(1-4x+4x^2)dx\\
&=1/140-4/280+4/504=1/1260.
\end{aligned}
$$

故 $S_\varepsilon=\varepsilon^3/210$，而 $S_\varepsilon-\mathcal T\le\varepsilon^5/630$。这里两端轮廓值为零，故可以调用五次误差界。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** $\int_0^1(1+x)^3dx=15/4$，所以 $S_\varepsilon=(5/2)\varepsilon^3$。$H=2$ 且 $h'=1$，故 $\int h^3h'^2=15/4$。当 $0<\varepsilon\le1/2$，取 $\delta=\varepsilon$ 得

$$
0\le \frac52\varepsilon^3-\mathcal T(\Omega_\varepsilon)
\le\left(\frac{32}9+\frac{512}{15}\right)\varepsilon^4
+15\varepsilon^5 .
$$

两个正端点意味着不能直接使用定理25.3；主项仍是截面积分，但余项含四次端点尺度。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 两轮廓的积分均为一，所以域面积均为 $2\varepsilon$。展开立方：余弦的一次、三次项在整周期平均为零，平方项平均为 $1/2$，故 $\int_0^1 h_2^3dx=1+3\cdot(1/4)\cdot(1/2)=11/8$。常轮廓的立方积分为一，主响应分别为 $\frac23\varepsilon^3$ 与 $\frac{11}{12}\varepsilon^3$。第二个严格更大，故在充分小的 $\varepsilon$ 下其泛函也严格更大，但这只比较这两个固定轮廓的薄域，不表示对给定任意面积形状的普遍最优性。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 换元 $t=\pi x$ 得 $\int_0^1\sin^3(\pi x)dx=4/(3\pi)$，且 $h'(x)=\pi\cos(\pi x)$，所以

$$
\int_0^1h^3h'^2dx
=\pi\int_0^\pi\sin^3t\cos^2t\,dt
=\pi\int_{-1}^1(v^2-v^4)dv
=\frac{4\pi}{15}.
$$

用定理25.3 夹住泛函：

$$
\frac8{9\pi}\varepsilon^3-\frac{8\pi}{15}\varepsilon^5
\le\mathcal T(\Omega_\varepsilon)
\le\frac8{9\pi}\varepsilon^3 .
$$

小 $\varepsilon$ 时两端的五次差相对于三次主项趋零。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 取 $r=|x-x_0|$，截断 $\chi_\delta$ 在 $r\le\delta$ 为一，在 $r\ge\sqrt\delta$ 为零，中间等于 $\log(\sqrt\delta/r)/\log(\sqrt\delta/\delta)$。极坐标积分给
$$
\int|\nabla\chi_\delta|^2
=\frac{2\pi}{\log(\sqrt\delta/\delta)}
=\frac{4\pi}{|\log\delta|}.
$$
扣掉 $\varphi\chi_\delta$ 后所得函数在 $B(x_0,\delta)$ 内为零。被扣项的 $L^2$ 范数不超过 $\|\varphi\|_\infty\sqrt{\pi\delta}$。梯度按乘积法则分为两项：$\chi_\delta\nabla\varphi$ 的 $L^2$ 范数不超过 $\|\nabla\varphi\|_\infty\sqrt{\pi\delta}$；$\varphi\nabla\chi_\delta$ 的范数不超过 $\|\varphi\|_\infty\sqrt{4\pi/|\log\delta|}$。三项皆趋零。对每个 $\delta$ 在支撑内作半径足够小的平滑卷积，还可得到光滑且避开 $x_0$ 的逼近。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 取第二个极小者 $h_2$。$h_2+\psi$ 在孔内等于 $f_1$，于是 $\sqrt{F_1}\le\|\nabla(h_2+\psi)\|_2\le\sqrt{F_2}+\|\nabla\psi\|_2$。从第一个极小者 $h_1$ 减去 $\psi$，同理得 $\sqrt{F_2}\le\sqrt{F_1}+\|\nabla\psi\|_2$。两式相合即为所需绝对值界。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 正方形上的 Dirichlet 正弦乘积模式有特征值 $m^2+n^2$，$m,n$ 为正整数，故最低值为二。因为 $\int_0^\pi\sin^2x\,dx=\pi/2$，归一化首振型是 $u(x,y)=(2/\pi)\sin x\sin y$。其中心值为 $2/\pi$，乘进 $2\pi u(x_0)^2$ 得 $8/\pi$。具体为 $\lambda_1(\Omega\setminus K_\varepsilon)=2+8/(\pi|\log\varepsilon|)+o(|\log\varepsilon|^{-1})$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 若 $\psi$ 为任一单位第二特征函数，则 $\psi\perp u$，且 $Q_\lambda(\psi)/\int|\nabla\psi|^2=(\lambda_2-\lambda)/\lambda_2$。因此 (26.3) 的常数达到，不能再提高。又由 $\int|\nabla z_\varepsilon|^2\ge\lambda_2\|z_\varepsilon\|_2^2$，有 $\delta_\varepsilon=Q_\lambda(z_\varepsilon)\ge(\lambda_2-\lambda)\|z_\varepsilon\|_2^2$；归一化和正交分解给 $\|z_\varepsilon\|_2^2=1-a_\varepsilon^2$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 在 $tx$ 处写 $v_t(tx)=v(x)$，则梯度乘 $t^{-1}$、面积乘 $t^2$，所以 $\operatorname{cap}_{t\Omega}(tK)=\operatorname{cap}_{\Omega}(K)$。若 $u$ 归一化，则 $u_t(tx)=t^{-1}u(x)$ 保持其 $L^2$ 范数为一；Rayleigh 商给 $\lambda_1(t\Omega)=t^{-2}\lambda_1(\Omega)$，穿孔区域同理。因而振型平方乘容量的首项也乘 $t^{-2}$。对固定 $t$，$\log(t\varepsilon)$ 与 $\log\varepsilon$ 只差常数。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 在极坐标写 $\int_a^b\int_0^{2\pi}(|\partial_r v|^2+r^{-2}|\partial_\theta v|^2)r\,d\theta\,dr$。丢掉角导数项，Jensen 给至少 $2\pi\int_a^b r|M'|^2\,dr$。写 $B-A=\int_a^b \sqrt r\,M'(r)\,r^{-1/2}\,dr$，Cauchy–Schwarz 给 $|B-A|^2\le \log(b/a)\int_a^b r|M'|^2\,dr$。函数
$$
v(r)=A+(B-A)\frac{\log(r/a)}{\log(b/a)}
$$
使各步均达到等号。凡不几乎处处径向的 $H^1$ 函数，其角导数平方的积分为正，因而不能达到等号。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 令 $A=4\pi/L_{\mathrm{i}}$、$B=2\pi/L_{\mathrm{o}}$，则 $A(1-t)^2+Bt^2=(A+B)(t-A/(A+B))^2+AB/(A+B)$。故最优点就是 $2L_{\mathrm{o}}/(L_{\mathrm{i}}+2L_{\mathrm{o}})$，最小值为 $4\pi/(L_{\mathrm{i}}+2L_{\mathrm{o}})$。在 $\alpha=1/3$ 时，$L_{\mathrm{i}}/L\to2/3,L_{\mathrm{o}}/L\to1/3$，最优点趋于 $1/2$，且 $L$ 倍最小能量趋 $3\pi$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 在固定内点 $x_1,x_2$ 取两只闭圆盘 $B(x_i,R_i)$ 互不相交且包含在 $\Omega$ 内。每只圆盘上的单孔对数截断加起来是试函数，给上界 $C_\varepsilon\le\sum_i2\pi/\log(R_i/\varepsilon)=O(L^{-1})$。极小函数由全域 Poincaré 得 $H^1$ 范数 $O(L^{-1/2})$，由固定圆盘的迹定理知两个外圈均值 $m_i$ 都为 $O(L^{-1/2})$。所以 (27.4) 给至少 $\sum_i2\pi(1-m_i)^2/\log(R_i/\varepsilon)$ 的能量。乘 $L$ 后，上下界都是趋于 $4\pi$ 的量。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 并集含其中一只半径 $\varepsilon$ 的闭圆盘，并包含在以中点 $x_0$ 为中心、半径 $(1+c/2)\varepsilon$ 的闭圆盘内。扩大内孔会缩小容量可行集，从而使容量增大。对外加大区域则使容量减小。固定小 $R_-$ 令 $B(x_0,R_-)\subset\Omega$，另取足够大的固定 $R_+$ 令 $B(x_+,R_+)$ 包含 $\Omega$（对小 $\varepsilon$ 一致成立）。上下分别可用 $2\pi/\log(R_-/((1+c/2)\varepsilon))$ 和 $2\pi/\log(R_+/\varepsilon)$ 夹住。乘 $L$ 后，两者皆趋于 $2\pi$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 中心振幅平方是 $4/\pi^2$。由 (27.1)，当 $\alpha=1/2$ 时容量首项系数为 $8\pi/3$，再乘上中心振幅平方，得
$$
\lambda_1(\Omega\setminus K_\varepsilon)-2
=\frac{32}{3\pi|\log\varepsilon|}+o(|\log\varepsilon|^{-1}).
$$
单孔系数是 $8/\pi$，双孔的系数是它的 $4/3$ 倍。这个数大于一但小于二，共同外环解释了它为什么没有翻倍。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 写 $r=|x-x_0|$，单位球体积记作 $\omega_n$。则 $u=(R^2-r^2)/(2n)$，$q=R/n$，$P=r^2/n^2+(R^2-r^2)/n^2=R^2/n^2$。球坐标给 $\int u=\omega_n R^{n+2}/[n(n+2)]$。在 (28.3) 取 $a=x_0$，右侧为 $(R/n)^2R\cdot n\omega_n R^{n-1}=\omega_n R^{n+2}/n$，恰与左侧相等。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 分别以 $a=0$ 和 $a=v$ 使用 (28.3)，两左侧相同，相减得 $v\cdot\int_{\partial\Omega}q^2\nu\,dS=0$。因 $v$ 可遍历所有向量，所述向量积分为零。这使用的是 Pohozaev 恒等式，并没有要求 $q$ 常值。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 在每个连通分支上单独应用定理 28.1，得到球。由于球的边界通量等于半径除以 $n$，若整个边界共用一个常通量，所有球的半径都必须相同。反过来，两只闭球彼此相离且半径相同，分别取各球的扭转解就满足所有方程和同一常通量，却不是单个球。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 第九章给刚度的一阶导数为 $\int_{\partial\Omega}q^2 v\,dS$，一阶等面积要求 $\int_{\partial\Omega}v\,dS=0$。取 $v=q^2-\overline{q^2}$（上横线为边界平均）并沿法向延拓：导数即 $\int_{\partial\Omega}(q^2-\overline{q^2})^2\,dS$，必为零。故 $q^2$ 常值，由定理 28.1 域为圆盘。若只检查一个方向，得到的只是 $q^2$ 与一个均值为零的函数正交，不能据此说 $q^2$ 本身是常数。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 令 $C=(2/a^2+2/b^2)^{-1}$，解为 $C(1-x^2/a^2-y^2/b^2)$。在 $(\pm a,0)$ 通量为 $2C/a$，在 $(0,\pm b)$ 为 $2C/b$，因为梯度在这些点沿内法向。若 $a\ne b$，两值不等。二次解本身只说明 Hessian 恒定，超定条件要求它还沿各方向完全等向。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 任何 $h$ 的一致误差至少是 $\max(|m-h|,|M-h|)\ge(M-m)/2$，中点达到下界。把 $a$ 改为 $a+v$ 时，(29.1) 右端改变 $v\cdot\int_{\partial\Omega}(q^2-h)\nu/n$。第一项的积分由练习 28.2 为零，第二项由散度定理 $\int\nu=0$ 为零，故整条等式不依赖 $a$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 平方后的值域包含于 $[Q^2(1-\varepsilon)^2,Q^2(1+\varepsilon)^2]$，半宽是 $2\varepsilon Q^2$，故实际的最优误差 $\delta\le2\varepsilon Q^2$。星形支撑条件下，用 $\int q=|\Omega|$ 及 $\int (x-a)\cdot\nu/n=|\Omega|$，(29.1) 给 $W\le\delta|\Omega|\le2\varepsilon Q^2|\Omega|$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 在参数点 $(a\cos t,b\sin t)$，外单位法向为 $(\cos t/a,\sin t/b)/\sqrt G$。故 $q=2C\sqrt G$、$x\cdot\nu=1/\sqrt G$、$ds=ab\sqrt G\,dt$。代入 (29.1) 得
$$
2W=ab\left(8C^3\int_0^{2\pi}G^2\,dt-2C^2\int_0^{2\pi}G\,dt\right).
$$
三角平均给 $\int G=\pi(A+B)$、$\int G^2=\pi[3(A^2+B^2)+2AB]/4$。又 $2C(A+B)=1$，整理得 $2W=2\pi ab C^3(A-B)^2$，与 (29.5) 一致。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 代入 $ab=R^2$、$C=R^2/(4\cosh 2t)$ 与 $A-B=-2\sinh(2t)/R^2$，得到
$$
W=\frac{\pi R^4}{16\cosh 2t}\tanh^2(2t)
  =\frac{\pi R^4}{4}t^2+O(t^4).
$$
由于 $q^2=4C^2G$，其最大最小值在两种轴端达到，所以 $\delta=2C^2|A-B|=R^2|\sinh(2t)|/(4\cosh^2(2t))=R^2|t|/2+O(|t|^3)$。可见这个例子中亏量为二次，单用振幅的粗上界只给一次控制；两者不应混成等阶结论。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** $D^2v=H$，在 $B(x_0,r/2)$ 中由 (29.4) 得 $\|D^2v\|_{\mathrm{op}}\le |H|\le M_r$，其中 $M_r=(2nW/(r^2|B(0,r/2)|))^{1/2}$。沿 $[x_0,x]$ 用一维 Taylor 积分余项，
$$
|v(x)-L(x)|\le\frac12 M_r|x-x_0|^2.
$$
这是一张内球上二次模型的误差估计，并不要求给整条边界拟合球面。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 在 $\beta$ 的任意紧正区间上，导数各项分别可由固定倍数的 $|q_j|^2$ 控制，可逐项求导。结果是
$$
T_\beta'=-\sum_j\frac{|q_j|^2}{(\beta+\sigma_j)^2},\qquad
T_\beta''=2\sum_j\frac{|q_j|^2}{(\beta+\sigma_j)^3}.
$$
$q_0=A/\sqrt P$ 非零，故第一个严格负而第二个严格正。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 设 $y=sx$，取 $U(y)=s^2u_{s\beta,\Omega}(x)$，则 $-\Delta_yU=1$、$\partial_{\nu_y}U+\beta U=s(\partial_{\nu_x}u_{s\beta,\Omega}+s\beta\,u_{s\beta,\Omega})=0$。于是 $T_\beta(s\Omega)=s^{n+2}T_{s\beta}(\Omega)$。左边常数项为 $s^{2n}A^2/(\beta s^{n-1}P)=s^{n+1}A^2/(\beta P)$，和右边 $s^{n+2}A^2/(s\beta P)$ 相同。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 径向函数 $u_\beta(r)=(R^2-r^2)/(2n)+R/(n\beta)$ 解方程；边界外法导数为 $-R/n$，所以 $q$ 为常数。积分径向二次函数，得到
$$
T_\beta=|B_R|\left(\frac{R^2}{n(n+2)}+\frac{R}{n\beta}\right).
$$
由于 $|\partial B_R|=n|B_R|/R$，后一项正等于 (30.2) 的 $A^2/(\beta P)$，所有正频率投影都为零。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 记 $q_\perp=q-(A/P)$。除去常数项后，谱和为 $\sum_{j\ge1}|q_j|^2/(\beta+\sigma_j)$，小于等于 $\|q_\perp\|^2/(\beta+\sigma_1)$。等号恰在所有 $\sigma_j>\sigma_1$ 的系数为零时成立；也包括 $q_\perp=0$，而不是要求只有一个一维模态。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 有限极限为 $L_0=T_D+\sum_{j\ge1}|q_j|^2/\sigma_j$。两者之差等于 $\sum_{j\ge1}\beta |q_j|^2/[\sigma_j(\beta+\sigma_j)]$，在 $0$ 与 $\beta\|q-A/P\|^2/\sigma_1^2$ 之间。每项随 $\beta\downarrow0$ 减小；若通量确非常数，这确是从严格下方逼近。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 这时 $C=3/(4\log2)$，所以 $q_a=3/(4\log2)-1/2$，$q_b=1-3/(8\log2)$，特征值为 $3/(2\log2)$。总通量 $2\pi(q_a+2q_b)=3\pi=A$；且 $P=6\pi$，常数模项为 $(3\pi)^2/(6\pi\beta)=3\pi/(2\beta)$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 方括号项贡献 $\pi b^2 a/(2\beta)+O(a^2)$，而 $M-R$ 由 (31.3) 贡献 $\pi b^3a/2+O(a^2 L)$。最后 $R\beta/(\beta+\sigma_{\mathrm{rad}})$ 用 $R=\pi b^4/(8L)+O(a)$ 与 $\sigma_{\mathrm{rad}}^{-1}=aL(1+O(a))$ 化为 $\pi\beta b^4a/8+O(a^2L)$。$\pi a^4/8$ 更小。三项相加的一次系数
$$
\frac{\pi b^2}{2\beta}+\frac{\pi b^3}{2}+\frac{\pi\beta b^4}{8}
=2\pi\beta\left(\frac{b^2}{4}+\frac{b}{2\beta}\right)^2.
$$

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** $\sigma\to\infty$，故相应的 $\beta/\sigma$ 依次趋于 $0,1,\infty$；三种 $\beta$ 在足够小的孔下都有正下界。于是 (31.5) 给比例 $0,\tfrac12,1$。三个例子皆有 $\beta\to\infty$，但只有第三个在小孔对数首阶上完全达到 Dirichlet。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 由 (31.1)，$q_a-q_b=(a+b)(C/(ab)-1/2)$，所以只需证明 $(b^2-a^2)/(2ab)>L$。令 $b/a=e^L$，左边化为 $\sinh L$；因 $\cosh L>1$ 对 $L>0$ 成立，积分得到 $\sinh L>L$。故通量不等而 $Q>0$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** $v$ 在两条圆周上的边界积分都为零，是可用试验函数。它的 Dirichlet 能量为 $\pi(b^2-a^2)=3\pi$，而边界平方积分为 $\pi(a^3+b^3)=9\pi$，故首值至多 $1/3$。径向频率为 $3/(2\log2)>1/3$。这正说明 (31.2) 的简化是由载荷的径向对称性带来的，而不是说整个边界谱只剩两个值。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** $A(t)=\pi(R-t)^2$、$P(t)=2\pi(R-t)$，故 $\phi_*'(t)=(R-t)/2$、$\phi_*(t)=(2Rt-t^2)/4$。因圆盘上 $d(x)=R-|x|$，试函数就是 $(R^2-|x|^2)/4$，满足原 Poisson 方程及零边界。距离最大值 $W=\int_0^R \pi(R-t)^3/2\,dt=\pi R^4/8$，等于 $\mathcal T$。面积周长下界为 $(\pi R^2)^3/(3(2\pi R)^2)=\pi R^4/12$，是真值的 $2/3$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 内层仍为正方形，边长 $2(r-t)$，故 $A(t)=4(r-t)^2$、$P(t)=8(r-t)$。比值 $(r-t)/2$ 与圆盘一致，最佳函数剖面仍是 $(2rt-t^2)/4$，而 $W=\int_0^r2(r-t)^3dt=r^4/2$。在一个仅离某条边最近的开区域内，$d(x)$ 为单位梯度的仿射函数，因此 $-\Delta\phi_*(d)=-\phi_*''(d)=1/2$，并非所需常载荷一。就算暂不考虑两条最近边相交的折痕，距离试函数也已不是真实解。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 由 $A=ab$、$P=2(a+b)$ 得下界 $a^3b^3/[12(a+b)^2]$。将每个短边截面视为长度 $b$ 的区间，最优一维刚度 $b^3/12$，对长边积分再忽略非负的纵向梯度能量，得到真正刚度的上界 $ab^3/12$。二界之比 $a^2/(a+b)^2$，在 $a=9b$ 时为 $81/100$，细长极限趋一。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 放大后内切半径为 $\lambda r$，内平行面积、周长分别为 $A_\lambda(t)=\lambda^2 A(t/\lambda)$、$P_\lambda(t)=\lambda P(t/\lambda)$。于是 $\phi_{\lambda,*}'(t)=\lambda\phi_*'(t/\lambda)$，初值为零故 $\phi_{\lambda,*}(t)=\lambda^2\phi_*(t/\lambda)$。在 $W$ 中，$A_\lambda^2/P_\lambda$ 给三次因子，厚度换元再给一次，得到 $W(\lambda\Omega)=\lambda^4W(\Omega)$，和真实扭转刚度尺度一致。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 内平行域外圆半径为 $10-t$，两个孔半径各为 $1+t$。对 $0<t<1$ 两个扩孔未相交，也没有与收缩外圆相交。因此总周长为 $2\pi(10-t)+4\pi(1+t)=24\pi+2\pi t$，反而随着 $t$ 增大。凸集的包含关系才保证 Cauchy 宽度能控制周长；这里有独立的内边界，故用 $P(t)\le P(0)$ 的那一步不适用。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 由 $P(t)=-A'(t)$ 积分，得
$$
-\int_0^r(r-t)^2A'(t)dt
=Ar^2-2\int_0^r(r-t)A(t)dt=Ar^2-2I.
$$
距离试函数的泛函值为 $I-(Ar^2-2I)/4=3I/2-Ar^2/4$。而 $A(t)\ge A(1-t/r)^2$ 给 $I\ge (A/r^2)\int_0^r(r-t)^3dt=Ar^2/4$，故该值至少 $Ar^2/8$。圆盘的每条内层确是原圆盘的等比缩像，面积界取等；所取距离函数又是真实扭转解，变分界也取等。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** $A=ab$，$r=b/2$，且 $\mathcal T\ge a^3b^3/[12(a+b)^2]$。相除得
$$
\frac{a^2}{3(a+b)^2}\le\frac{\mathcal T}{Ar^2}\le\frac13 .
$$
细长极限中左端也趋于 $1/3$，所以中间比值趋于同一个值，普适上界无法换成更小常数。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 圆心放到原点后，$d(x)>t$ 等价于所有单位外法向 $\nu_i$ 都满足 $\nu_i\cdot x<r-t$（到任一支撑线的内侧距离均大于 $t$）。令 $x=(1-t/r)y$，便等价于 $y$ 在原多边形内。故面积及周长分别乘 $(1-t/r)^2$ 和 $(1-t/r)$。三角形拆分得 $A=Pr/2$，代入 (32.2)，$W=(A^2/P)\int_0^r(1-t/r)^3dt=(A^2/P)r/4=Ar^2/8$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 在标准三角形 $x,y\ge0,x+y\le1$，其面积为 $1/2$，故归一化平均为
$$
2\int_0^1\int_0^{1-x}xy(1-x-y)\,dy\,dx
=\frac13\int_0^1 x(1-x)^3dx=\frac1{60}.
$$
任意三角形经仿射换元平均值不变。等边三角形的真实解为 $9r^2\lambda_1\lambda_2\lambda_3$，所以 $\mathcal T=3Ar^2/20$。距离最优值 $Ar^2/8$，其比 $\mathcal T/W=6/5$。固定最小距离即固定最小重心坐标，但另外两个重心坐标的乘积还会沿层变化，真实解不只是该最小值的函数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 写 $\rho=|x|$，$d=\rho-a$。在所给区域内 $0<d<r$，且 $|\nabla d|=1$、$\Delta d=1/\rho>0$。于是
$$
-\Delta F(d)=1-(r-d)/\rho<1 .
$$
凸域论证用了 $\Delta d\le0$ 来保证比较函数是超解，而这里靠内圆的一段正好违反了该符号要求。不能根据凸域的同一比较证明得出圆环的上界。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 限定 $u=1+w$、$\int_\Omega w=0$，用 $v=1$ 得 $\beta(P+\int_{\partial\Omega}w)=A\lambda$，即 (34.2)。对任意均值零 $v$，右侧的 $\lambda\int_\Omega(1+w)v$ 只剩 $\lambda\int_\Omega wv$，左侧梯度也只剩 $\nabla w$，即 (34.3)。因为 $w(0)=0$ 且分支连续，(34.2) 给 $\lambda_1'(0+)=P/A$。均值零限制除去了 Neumann Laplace 算子的常数核，使初始线性化可逆，并固定振型归一化。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 设径向坐标为 $\rho$，解 $-(\rho w_1')'=(2/R)\rho$，中心正则性使 $w_1'=-\rho/R$。边界导数 $w_1'(R)=-1$；积分后 $w_1=c-\rho^2/(2R)$。圆盘上 $\rho^2$ 的平均值为 $R^2/2$，故 $c=R/4$ 给零均值。梯度平方为 $\rho^2/R^2$，平均值 $1/2$，于是首值展开 $2\beta/R-\beta^2/2+O(\beta^3)$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 取
$$
w_1=(a+b)/12-x^2/a-y^2/b.
$$
在四条边上，其外法向导数均为负一；$-\Delta w_1=2/a+2/b=P/A$。两个坐标平方的平均值分别为 $a^2/12,b^2/12$，给零均值。梯度平方为 $4x^2/a^2+4y^2/b^2$，平均 $1/3+1/3=2/3$，所以
$\lambda_1(\beta)=2(1/a+1/b)\beta-(2/3)\beta^2+O(\beta^3)$。多边形角点不影响弱边界等式，因为四边通量成立于几乎处处。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 令 $x=sy$，试函数 $u_s(x)=u(y)$，二维域内梯度积分不随 $s$ 变，边界积分乘 $s$，域内平方积分乘 $s^2$，所以 Rayleigh 商为原域中参数 $s\beta$ 的商再乘 $s^{-2}$，取极小即证缩放关系。放大后取 $w_{1,s}(x)=s w_1(x/s)$，其外法向导数仍为负一，Laplacian 乘 $s^{-1}$ 与 $P_s/A_s$ 的变化一致，域内均值仍零。其梯度平方的积分和面积都乘 $s^2$，故二阶系数不随尺度改变；第一阶系数则乘 $s^{-1}$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 若 $\int_\Omega|\nabla w_1|^2=0$，由连通性和均值零得 $w_1=0$。但 (34.4) 对域内有紧支撑且积分非零的测试函数 $v$ 给 $0=(P/A)\int_\Omega v\ne0$，不可能。故记 $D=A^{-1}\int|\nabla w_1|^2>0$，则 $\beta P/A-\lambda_1(\beta)=D\beta^2+O(\beta^3)$，充分小的正参数时严格为正。常试函数只给线性上界，不能取代变分极小者。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 将 $u_{\beta_2}$ 的归一 Rayleigh 商改用 $\beta_1$，内部梯度项不变，边界项少 $(\beta_2-\beta_1)\|u_{\beta_2}\|_{L^2(\partial\Omega)}^2$。由于较小参数处的首值不超过此商，即得 (35.1) 第一不等式。若要严格，必须知道首函数的迹非零；若迹为零且仍满足 Robin 弱方程，零延拓在全空间解同一个常系数特征值方程，其 $L^2$ Fourier 变换只能支撑在测度零的等能频率集合上，强制原函数为零，与归一化矛盾。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 对 $\beta+h$ 使用 $u_\beta$，得 $\lambda(\beta+h)\le\lambda(\beta)+h\int_\partial |u_\beta|^2$；对 $\beta$ 使用 $u_{\beta+h}$ 得反向夹界 $\lambda(\beta)\le\lambda(\beta+h)-h\int_\partial|u_{\beta+h}|^2$。取 $h>0$ 除以它并用首函数的强 $H^1$ 连续性、迹连续性，导数两端均趋到 $\int_\partial|u_\beta|^2$；左导数同理。严格凹的可微函数导数严格减小，否则两个不同参数的导数相同将使中间导数恒定、函数成线性段，违反严格凹性。因此边界质量也严格减小。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 取 $\beta=\theta\beta_1+(1-\theta)\beta_2$，$0<\theta<1$，其归一首函数 $u$ 的 Rayleigh 商恰是同一 $u$ 在两端的商按 $\theta,1-\theta$ 加权。若它等于两端首值的加权和，每个两端商都必须取到各自的最小值。于是 $u$ 同时满足两份弱方程。选域内紧支撑测试函数，使 $\int_\Omega uv\ne0$；它没有边界迹，两弱方程相减给 $(\lambda(\beta_1)-\lambda(\beta_2))\int uv=0$，故两首值相等。这与严格单调矛盾，证明凹性严格。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** Dirichlet 试函数无边界代价，故 $\int|\nabla u_\beta|^2+\beta\int_\partial|u_\beta|^2=\lambda(\beta)\le\lambda_D$，首先给边界平方质量 $\le\lambda_D/\beta\to0$。沿 $\beta\to\infty$ 的任意序列，可取弱 $H^1$、强 $L^2$ 收敛子序列；限函数归一且迹零。Dirichlet 变分原理给限函数梯度能量至少 $\lambda_D$，弱下半连续性及上界又给至多 $\lambda_D$。故首值和梯度积分都趋于 $\lambda_D$，再对总能量减去梯度能量，得到 $\beta\int_\partial |u_\beta|^2\to0$。子列任意使所得结论对整个参数极限成立。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 共同面积为 $A$，两域各自由 (34.5) 得 $\lambda_2(\beta)-\lambda_1(\beta)=\beta(P_2-P_1)/A+O(\beta^2)$，这里下标指域的编号。首项的系数严格正，故足够小的正 $\beta$ 上差严格正。但余项的常数依赖具体形状，此展开只在零附近控制误差；较大的参数下不能保证一阶项仍然支配，也不能由两域各自的单调凹性推出它们的差永远同号。全参数形状不等式需要另外的几何论证。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 阈值为 $a=2/L=1$，严格大于一时才有负的奇根。取 $u(x)=x-1$，则 $-u'(0)=-1=a u(0)$，$u'(2)=1=a u(2)$，且 $-u''=0$。所以在阈值处该奇模态的特征值恰为零，而非负数。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 因 $\tanh(k_+L/2)<1$，$a=k_+\tanh(k_+L/2)<k_+$。将双曲正切写成 $(e^{k_+L}-1)/(e^{k_+L}+1)$ 得

$$
k_+-a=\frac{2k_+}{e^{k_+L}+1}.
$$

由此可知 $k_+>a$ 且 $\lambda_1=-k_+^2<-a^2$；更精细解可给出相对于 $-a^2$ 的指数小改正。常函数只给出线性于 $a$ 的上界 $-2a/L$，在大吸引参数下尚看不见平方尺度。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 正方形的四边 Robin 形式分解为两份同长区间形式。Fubini 给二维能量下界为两倍区间首值，首模乘积给取等。由 (36.3)，

$$
\lambda_1(-a;(0,L)^2)=2\lambda_1(-a;(0,L))
=-2a^2-8a^2e^{-aL}(1+o(1)).
$$

指数改正系数八来自两个同样的端点方向各贡献四。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** $\nabla u_*=-k b u_*$，$\Delta u_*=k^2\|b\|^2u_*=k^2u_*$；外法向导数为 $-k(b\cdot\nu)u_*=k\sin(\theta/2)u_*=a u_*$。故满足 Robin 条件且是负特征值 $-k^2$ 的可积函数。三个角分别由 $\sin(\pi/6)=1/2,\sin(\pi/4)=1/\sqrt2,\sin(\pi/3)=\sqrt3/2$ 给底部能量 $-4a^2,-2a^2,-4a^2/3$。平方完成已保证这些是最低值而非任意候选。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 在第一象限有 $b=(1,1)/\sqrt2,k=\sqrt2a$，所以

$$
Q_a(u)+2a^2\|u\|^2
=\int_{x,y>0}\big(|\partial_xu+au|^2+|\partial_yu+au|^2\big)\,dxdy.
$$

两个平方同时为零时 $u$ 为 $C e^{-ax}e^{-ay}$，即各自半线指数函数的乘积；它平方可积且满足两边 Robin 条件。由恒等式最低能量为 $-2a^2$。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 交叉项为 $a\int_0^\delta w(|f|^2)'dt=a w(\delta)|f(\delta)|^2-a|f(0)|^2-a\int_0^\delta w'|f|^2dt$。故原法向能量等于 (37.1) 第一行的右侧再减去 $a w(\delta)|f(\delta)|^2$。这个额外项可能为负，不能仅凭平方项非负就丢开它。IMS 截断使边界层函数在 $t=\delta$ 消失，另外的内部函数无原边界项，同时将截断的梯度代价严格记录为 $O(\delta^{-2})$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 两项依次为 $a^{1-r}$ 与 $a^{2r}$，在 $a$ 大时最大幂次为 $\max(1-r,2r)$。$1-r$ 随 $r$ 减小，$2r$ 随 $r$ 增大，平衡点满足 $1-r=2r$，故 $r=1/3$，最小最大幂次为 $2/3$。若偏离这个点，至少一项给出更大的幂次。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 半径 $R$ 的圆盘曲率为 $1/R$，所以 $\lambda_1=-a^2-a/R+O(a^{2/3})$。环域外半径 $R$ 的边界曲率 $1/R$，内半径 $r$ 的边界曲率 $-1/r$，最大值仍 $1/R$，这两阶相同。放大两倍使曲率减半，主项 $-a^2$ 不变，下一项成为 $-a/(2R)$；常数依新区域而变，亦与 $\lambda_1(-a;2\Omega)=\tfrac14\lambda_1(-2a;\Omega)$ 一致。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 在支撑 $|s-s_0|\le\ell$ 内，曲率亏损至多为 $C\ell^2$，乘系数 $a$ 后为 $O(a\ell^2)=O(a^{1/2})$。切向导数平方的 Rayleigh 贡献为 $O(\ell^{-2})=O(a^{1/2})$。不过法向权重 $(1-t\kappa)^{-1}$ 的粗估计仍给 $O(a\delta)=O(a^{2/3})$；下界的 IMS 局部化误差也仍是 $O(a^{2/3})$。仅改切向尺度不能改进这两份估计，需要进一步利用法向指数分布或重新构造更锐的下界。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 固定光滑区域由 (37.3) 得 $\lim_{a\to\infty}\lambda_1(-a;\Omega)/a^2=-1$；固定矩形由上一章分离变量得相应极限 $-2$。Neumann 小参数展开只控制参数趋近零的局部扰动，首项由面积与周长比给出。大吸引参数使特征函数在边界和角附近集中，这时控制底部能量的是不同的局部几何，故即使平均几何量一致也不能由小参数结论推出大参数极限一致。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 转动 $F_t(x)=e^{tJ}x$ 保持欧氏梯度、边界面积、体积及固定 Robin 系数，因此 Rayleigh 商在原域与新域之间完全一致，$\lambda'(0)=0$。其速度 $W=Jx$，由 (38.1) 得 $\int_{\partial\Omega}G(Jx\cdot\nu)dS=0$。若绕点 $a$ 转动，替换 $Jx$ 为 $J(x-a)$，两式之差为 $-Ja\cdot\int G\nu$，正由平移恒等式 (38.2) 消失。这两份读数分别对应平移与旋转的不变性。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 作 $x=ry,\ v(y)=u(ry)$，梯度平方积分乘 $r^{n-2}$、边界平方积分乘 $r^{n-1}$、内部平方积分乘 $r^n$，故整个 Rayleigh 商成为 $r^{-2}$ 乘原域系数 $r\beta$ 的商。取全体非零函数的最小值即可。求导得 $-2\lambda+\beta\int_{\partial\Omega}u^2$，即 $-2\int_\Omega|\nabla u|^2-\beta\int_{\partial\Omega}u^2<0$，因为 $\beta>0$ 且 $u$ 边界严格正。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 由 $k\tan(kL)=\beta$ 有
$$
k'[\tan(kL)+kL\sec^2(kL)]=-k^2\sec^2(kL).
$$
再用 $\tan(kL)=\beta/k$ 和 $\sec^2(kL)=(k^2+\beta^2)/k^2$，得 $2kk'=-2k^2(k^2+\beta^2)/[\beta+L(k^2+\beta^2)]$。归一化有 $C^{-2}=L+\sin(2kL)/(2k)=L+\beta/(k^2+\beta^2)$，而 $\cos^2(kL)=k^2/(k^2+\beta^2)$。遂
$$
u(L)^2=\frac{k^2}{L(k^2+\beta^2)+\beta}.
$$
两端均向外移动单位速度，一维边界系数都是 $G=-(k^2+\beta^2)u(L)^2$，总导数 $2G$ 恰同隐式导数。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 简单首特征函数径向，边界上的 $G=-cU^2$。圆盘在原点居中，$x\cdot\nu=R$，故 (38.3) 左边为 $-2\pi R^2cU^2$，右边为 $-2\int|\nabla u|^2-\beta\int_{\partial B_R}u^2<0$。因此 $c>0$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 由边界 Laplace 分解及 $\partial_\nu u=-\beta u$，得 $u_{\nu\nu}+\beta\partial_\nu u=-(\lambda+\beta^2-\beta H)u-\Delta_{\partial\Omega}u$。所以边界方程的右端
$$
b=V(\lambda+\beta^2-\beta H)u
+\operatorname{div}_{\partial\Omega}(V\nabla_\tau u).
$$
与 $u$ 作边界内积并分部积分，得 $\int_{\partial\Omega}ub=-\int_{\partial\Omega}GV=-\lambda'$。另一方面 Green 恒等式及原 Robin 条件给 $\int_\Omega u(-\Delta-\lambda)u'=-\int_{\partial\Omega}u(\partial_\nu+\beta)u'$；左边依 (38.4) 为 $\lambda'$。故相容条件恰同 (38.1)，不存在额外限制。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 径向特征函数满足 $u_{rr}+u_r/r+\lambda u=0$；求导给 $u_{rrr}+u_{rr}/r-u_r/r^2+\lambda u_r=0$，恰为 (39.2) 中 $m=1$ 的方程。$-u_r(R)/(\beta U)=1$，中心正则性给唯一 $f_1$。又 $f_1'(R)=-u_{rr}(R)/(\beta U)=(\lambda-\beta/R)/\beta$，加 $\beta$ 得 $(\lambda+\beta^2-\beta/R)/\beta=c/\beta$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 角向正交积分给 $\int_{\partial B_R} V^2\,ds=\pi R(A^2+B^2)$。由 (39.7)，$\lambda''=\pi R U^2\gamma_m(A^2+B^2)$。因 $m>1$ 且 $D_m>c/\beta$，第二项严格正，所以 $\lambda''>\pi\beta U^2(m^2-1)(A^2+B^2)/R>0$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 面积为 $\frac12\int_0^{2\pi}r_t^2\,d\theta$，故首导数为 $R\int\cos(m\theta)d\theta=0$（$m\ge1$），二阶导数为 $\int(\cos^2(m\theta)+RW)d\theta=\pi+2\pi RW$。令它为零即 $W=-1/(2R)$。可以用依赖 $t$ 的整体尺度进一步调成每一时刻精确等面积。在拉格朗日泛函中初始一阶形状系数为零，所以无论何种二阶补偿，乘该系数的加速度项都消失，只需计算给定首速度的二阶形式。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 对 $f=(r/R)^m$，$f'=mf/r$，故两项能量之和为 $2m^2\int_0^R(r/R)^{2m}dr/r=m$；质量为 $\int_0^R(r/R)^{2m}r\,dr=R^2/[2(m+1)]$。所以 $E_m(f)=m-\lambda R^2/[2(m+1)]$。另一方面 $\int f^2r\le R^2/m^2$ 乘无质量能量，故对 $m^2>\lambda R^2$ 有极小值下界 $m-\lambda R^2/m$。于是 $D_m=m/R+\beta+O(m^{-1})\to\infty$；(39.4) 的纯模随动边界值系数趋于 $-\beta U$。高频模的 Euler 导数边界值系数 $cU/D_m$ 趋于零，主要贡献仅来自将已有的径向梯度沿法向移过一小段距离。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 此速度 Fourier 模仅含 $m\ge2$，且 $m^2-1\ge3m^2/4$。代入 (39.8) 得
$$
\lambda''\ge\frac{3\beta U^2}{4}
\sum_{m\ge2}\frac{m^2}{R^2}\int_{\partial B_R}V_m^2\,ds
=\frac{3\beta U^2}{4}\int_{\partial B_R}|\partial_sV|^2\,ds.
$$
若速度非零，则至少一项非零，而该项的 $\gamma_m$ 严格大于 $\beta(m^2-1)/R^2$，故整个不等式严格。二阶导数只对固定方向的无穷小光滑变化给信息；没有统一的余项控制或对有限变化的比较，不能用它直接推出全局最优性。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** $\int\rho=0,\int\rho^2=\pi$。取 $\kappa=-1/2$ 常数，便有 $\int(\rho^2+\kappa)=0$。因此 $r_t=1+t\cos2\theta-t^2/4+O(t^3)$ 保持面积到二阶（也可将 $1+t\cos 2\theta$ 除以 $\sqrt{1+t^2/2}$ 得严格等面积路径）。由 (40.7) 只有第二模，故 $\lambda''_0=2\beta^2\pi(1+\tau_2)=2\lambda(1+\tau_2)$。练习 40.3 的递推又给 $1+\tau_2=j^2/2-1$，所以 $\lambda''_0=\lambda(j^2-2)>0$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 平移后的圆方程为 $r^2-2tr\cos\theta+t^2=1$，正根 $r=t\cos\theta+\sqrt{1-t^2\sin^2\theta}$。展开得 $\rho=\cos\theta,\kappa=-\sin^2\theta$。两者满足 $\int\rho=0,\int(\rho^2+\kappa)=0$，后者因为正弦平方和余弦平方积分相等。只有平移第一模，$\tau_1=-1$，故 $\lambda''=0$，与任意大小的纯平移都不改变特征值完全相容。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** $j$ 为 $J_0$ 的零点，递推给 $J_2(j)=2J_1(j)/j$、$J_3(j)=4J_2(j)/j-J_1(j)$。故 $jJ_3(j)/J_2(j)=4-j^2/2$。再由导数式 $jJ'_2(j)=2J_2(j)-jJ_3(j)$，得到 $\tau_2=2-(4-j^2/2)=j^2/2-2$。因 $\tau_2>\tau_1=-1$，此表达给 $\lambda=j^2>2$（更强的 $j^2>4$ 会由下一章的对数斜率比较证明）。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 以 $r^m$ 为试探，梯度和角向两项总积分 $2m^2\int_0^1r^{2m-1}dr=m$，势项为 $-\lambda\int_0^1r^{2m+1}dr=-\lambda/(2m+2)$，故极小值 $\tau_m$ 不大于其和。当 $m>j$，取 $a=\sqrt{m^2-\lambda}$，用 $m^2/r-\lambda r\ge a^2/r$ 并配平方，$E_m(f_m)\ge a+\int_0^1r(f_m'-a f_m/r)^2dr\ge a$。于是 $0<m-\tau_m\le m-\sqrt{m^2-\lambda}=\lambda/(m+\sqrt{m^2-\lambda})=O(m^{-1})$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 对该纯模 $\int\rho^2=\pi$、$\int|\partial_\theta\rho|^2=m^2\pi$；二阶导数为 $2\beta^2\pi(1+\tau_m)$，由 (40.8) 知 $\tau_m\sim m$。所以比值 $2\beta^2(1+\tau_m)/m^2\to0$。这不是说任何单个 $m$ 模的 Hessian 非正，而是说明不能取一个独立于所有 $m$ 的正下界，将整个 $H^1$ 范数平方控制住；实际正定性是在 $H^{1/2}$ 量级获得的。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 缩放后组合为 $a^{-2+\gamma(d+2)}\lambda_1 T^\gamma$。尺度不变要求指数为零，故 $\gamma=2/(d+2)$。二维 $d=2$ 时 $\gamma=1/2$，恰为本文的平方根组合。这里该指数只来自尺度分析，本身还没有证明哪种形状使组合极小。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** $\int\rho^2=\pi$，故 (41.3) 给 $\mathcal F''_0/\mathcal F_0=2(2-\xi_m)$。当 $m\to\infty$，$\xi_m\to0$，于是极限为四。相比之下 $\lambda''_0/\lambda=2(1+\tau_m)=2(1+m-O(m^{-1}))$ 随 $m$ 线性增长。归一化组合中的扭转平方根贡献 $-2(m-1)$ 正好抵消这项领先增长。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 写 $L=g_m'/g_m$，则 $L'=-(2m+1)L/r-j^2-L^2$。令 $z=-rL$，求导得 $z'=-L-rL'=2mL+j^2r+rL^2$，代入 $L=-z/r$ 即 $rz'=z^2-2mz+j^2r^2$。对两个不同 $m$，若其正解首次相遇，在相等值 $z$ 上差的导数为 $-2(m'-m)z/r$。严格负性依赖 $z>0$；若共同值为零此比较不能立即产生矛盾。本题中正性由 $(r^{2m+1}g_m')'<0$、中心端点正则及 $g_m>0$ 得到。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 两个频率正交且各平方积分 $\pi$，故 $\mathcal F''_0/\mathcal F_0=2(2-\xi_2)+2(2-\xi_3)$。同均方的纯二阶模可取 $\sqrt2\cos2\theta$，归一化 Hessian 为 $4(2-\xi_2)$。由 $\xi_3<\xi_2$，原混合模代价严格更大，所以改为纯二阶模使 Hessian 变小，并保持其严格正性。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 对任意固定 $\alpha>0$，纯 $m$ 模的周期 $H^\alpha$ 范数平方与 $(1+m^2)^\alpha\pi$ 成比例（常数取决于 Fourier 归一化）。而组合 Hessian $\mathcal F''_0/\mathcal F_0=2(2-\xi_m)$ 有界且趋向四，两者比值趋零。因此不可能存在统一正常数使 Hessian 下界控制任何固定正指数 Sobolev 范数平方。但 $m\ge2$ 时它始终严格为正，并由 (41.8) 控制 $L^2$ 范数平方；更强的范数不能被控制，与这种严格正定性没有矛盾。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1 解。** 以 $\mu/V$ 为概率测度，则 $Q(t)/V=\mathbb E e^{-t\lambda}$。两函数 $f(\lambda)=e^{-t\lambda},g(\lambda)=e^{-s\lambda}$ 同为非增，故

$$
 \mathbb E(fg)-\mathbb Ef\,\mathbb Eg
 =\tfrac12\mathbb E[(f(\lambda)-f(\sigma))(g(\lambda)-g(\sigma))]\ge0,
$$

其中 $\lambda,\sigma$ 独立同分布。乘以 $V^2$ 即得结论。当 $t=0$ 或 $s=0$ 时有等号；当二者均正，函数均严格递减，且本章已经证明 $\mu$ 至少有两个支持点，所以严格。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2 解。** 因 $V>0$ 且谱值严格正，每个 $M_p=\sum a_j\lambda_j^{-p}$ 都正且有限。对 $p=0,h=1$ 使用 (42.8) 得到 $T^2<VM_2$；对 $p=1$ 使用 (42.9)，且连通性保证 $\lambda_*=\lambda_1$，得到 $M_2/T<1/\lambda_1$。因此

$$
 \frac{T^2}{V}<M_2<\frac{T}{\lambda_1}.
$$

第一项也来自 $1$ 与 $v$ 的 Cauchy–Schwarz（常函数与 Dirichlet Poisson 解不会成比例）。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3 解。** 逐点代入得到

$$
 M_0=4,\quad M_1=\tfrac32+\tfrac18=\tfrac{13}{8},\quad
 M_2=\tfrac34+\tfrac1{64}=\tfrac{49}{64}.
$$

故 $r_0=13/32,\ r_1=49/104$。一般地，

$$
 r_p=\frac{3/2+4^{-p}/8}{3+4^{-p}}\longrightarrow \tfrac12.
$$

具体数值满足 $13/32<49/104<1/2$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4 解。** 根据 (42.10)，$V(c\Omega)=c^dV$、$M_p(c\Omega)=c^{d+2p}M_p$，故分子分母同乘 $c^{d+2p}$；对于 $r_p$，二者同乘 $c^2$。当 $d=3,p=2,c=2$ 时，$M_2$ 乘 $2^7=128$，$r_2$ 乘 $2^2=4$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5 解。** 长度 $L$ 的区间归一第一振型为 $\sqrt{2/L}\sin(\pi x/L)$，特征值 $\pi^2/L^2$，积分平方为

$$
 \bigg(\sqrt{2/L}\frac{2L}{\pi}\bigg)^2=\frac{8L}{\pi^2}.
$$

两个区间的谱为直和，较长的区间有严格较低第一特征值 $\pi^2/4$（另一区间最低值为 $\pi^2$）。因此 $\lambda_*=\pi^2/4,\ a_*=16/\pi^2$。由 (42.3) 所求极限为 $16/\pi^2$。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1 解。** 可见点编号 $1,3,5,\ldots$，所以第一及第二权为 $16/\pi^2,16/(9\pi^2)$。直接代入区间 Poisson 解矩公式，

$$
 T=2^3/12=2/3,\quad M_2=2^5/120=4/15,\quad
 r_0=(2/3)/2=1/3,\quad r_1=(4/15)/(2/3)=2/5.
$$

二者都小于第一特征值的倒数 $4/\pi^2$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2 解。** 由 (43.8) 得

$$
 Q(t)=1-\frac{12}{\sqrt\pi}\sqrt t+\frac{48}{\pi}t
 -\frac{64}{\pi^{3/2}}t^{3/2}
 +O(\sqrt t\,e^{-1/(4t)}).
$$

余维零是单位体积，余维一是六个单位面积的面，余维二是十二条单位长度的棱，余维三是八个顶点（零维体积每点为一）。它们分别乘 $( -2/\sqrt\pi)^k$，恰为上述四个系数。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3 解。** 张量基特征值为 $\pi^2(m^2/a^2+n^2/b^2)$，唯一最小编号 $(1,1)$。其权是区间首权的乘积 $64ab/\pi^4$。写 $A=ab,\ \rho=a/b>0$，则第一特征值为 $\frac{\pi^2}{A}(\rho+\rho^{-1})$，由 AM–GM 当 $\rho=1$ 时最小；且在 $\rho\ge1$ 时随 $\rho$ 严格增加（端点导数为零）。谱权恒为 $64A/\pi^4$，与长宽比无关。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4 解。** 由 $t\downarrow0$ 极限知面积 $ab$ 相同。再取

$$
 P=\frac{\sqrt\pi}{2}\lim_{t\downarrow0}\frac{ab-Q(t)}{\sqrt t},
$$

由 (43.9) 得周长亦相同。边长 $a,b$ 正是二次方程 $z^2-(P/2)z+ab=0$ 的两个正根，所以两个矩形的无序边长组相同。这个推断只用了短时两项。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5 解。** 首点权 $64ab/\pi^4$ 且 $\lambda_1=\pi^2(a^{-2}+b^{-2})$。级数中还有其他正权点，所以

$$
 \frac{64ab}{\pi^6(a^{-2}+b^{-2})}<T
 <\frac{ab}{\pi^2(a^{-2}+b^{-2})}.
$$

左端是首点对逆矩的贡献，右端是所有谱权乘最大倒数所得的界，并且另一正权点的倒数严格更小。对于正方形，

$$
 \frac{32}{\pi^6}L^4<T<\frac{1}{2\pi^2}L^4.
$$

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1 解。** 路径振幅五。长度四时允许范围 $-m_t<x<L-M_t$ 即 $2<x<1$ 为空，长度零、比例零。长度七时范围 $2<x<4$，长度二，归一化比例 $2/7$。两者均符合 $(L-R_t)_+/L$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2 解。** 两步长度各为 $t/2$，增量方差 $t$，写作 $\sqrt t Z_1,\sqrt t Z_2$。离散位置为 $0,\sqrt t Z_1,\sqrt t(Z_1+Z_2)$；两两绝对差不超过 $L$ 等价于 $|Z_1|\le L/\sqrt t,\ |Z_2|\le L/\sqrt t,\ |Z_1+Z_2|\le L/\sqrt t$。三个闭对称条带的交为原点中心对称的闭凸多边形，且随 $L>0$ 正比例缩放，所以满足 Gaussian B 不等式的条件。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3 解。** 令 $u=\pi^2te^{-2s}$。每一奇数模指数 $\exp(-j^2u)\le e^{-u}$，谱权和一，故 $s\to-\infty$ 时 $f_t(s)\le e^{-u}\to0$；当 $s\to+\infty$ 时指数逐点趋一、可由正权和支配，故 $f_t(s)\to1$。因此 $h_t$ 左端趋负无穷、右端趋零，不可能是全局仿射函数。一般凹函数可以在局部有仿射区段，即使全局不仿射也不足以严格 Jensen；这里实解析性把任一仿射开区间延拓到整个实线，排除局部等号。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4 解。** 初始体积十六，均衡后边长为 $(\sqrt8,2,\sqrt8)$，仍保持体积。对数边长的第一、第三项原先不同，取平均由严格凹性使 $\sum h_t(\log L_i)$ 严格增加，故初始热含量严格小于均衡后的热含量。最终立方体的边长为 $16^{1/3}$，均衡后的三条边仍不全等，所以其热含量又严格小于该立方体。对所有 $t>0$ 都有这两个严格不等式。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5 解。** 正方形 $B_*$ 在每个 $t>0$ 有 $Q_{B_*}(t)>Q_B(t)$。对 $p=1/2$ 用严格正的权函数 $t^{-1/2}/\Gamma(1/2)$，对 $p=2$ 用 $t/\Gamma(2)=t$，分别积分得到 $M_{1/2}(B_*)>M_{1/2}(B)$ 及 $M_2(B_*)>M_2(B)$。积分有限因为短时间热含量有面积上界、长时间指数衰减。$M_0$ 恰等于总谱权即面积，已由约束固定，故相等。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** $Q_{\Omega,1}(t)=\int_{\Omega^2}p_t(x_1-x_0)\,dx_0dx_1$；$Q_{\Omega,2}(t)=\int_{\Omega^3}p_{t/2}(x_1-x_0)p_{t/2}(x_2-x_1)\,dx_0dx_1dx_2$。第二式多检查一个中间时刻，存活事件包含于第一式事件，故 $Q_{\Omega,2}(t)\le Q_{\Omega,1}(t)$。二进细分增加检测时刻，序列非增束向连续存活积分，光滑边界正则性保证该极限恰为 $Q_\Omega(t)$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 稠密采样中全部位置位于开域，连续性只保证所有未采样位置位于闭包。连续路径可能在两个采样时刻之间恰接触边界又返回内部且始终不进入闭包外，而 Dirichlet 杀死过程在首次接触就停止。$C^2$ 边界的局部二次图估计和布朗小时间重对数律证明，从边界出发会几乎必然立即进入闭包外；对首退出时间应用强 Markov 性，继而依靠外部开时间区间会被某层稠密采样捕捉，才得到连续杀死事件的正确极限。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** (45.8) 给极限 $2P/\sqrt\pi$。这里生成元为 $\Delta$ 的布朗运动在单位时间的法向分量方差二，最大值与其绝对值同分布，所以期望为 $2/\sqrt\pi$。若改用方差一的标准布朗运动（生成元 $\frac12\Delta$），相应热方程的时间尺度另差一半，边界热损系数变为 $P\sqrt{2/\pi}$；不能混用两种常数。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** 等周严格性和短时公式给球热含量在某小时间区间严格更大；全时重排证明其他正时间差非负。于是

$$
M_{3/2}(\Omega^*)-M_{3/2}(\Omega)
=\frac1{\Gamma(3/2)}\int_0^\infty\sqrt t\,(Q_{\Omega^*}(t)-Q_\Omega(t))\,dt>0.
$$

零附近热含量差有体积上界，所以 $\sqrt t$ 乘差可积；无穷处两个区域的热含量均由体积乘正指数衰减上界控制，乘 $\sqrt t$ 仍可积。严格差来自具有正测度的小时间区间。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 两区域热含量在整个正时间轴实解析，若在非空开区间相等，则恒等定理使它们在全部正时间相等。取短时热损极限来比较周长（高维为表面积），必相等。与同体积球等周等号刻画结合，得另一光滑区域亦为球（允许平移）。若只在单独一个正时刻相等，实解析恒等定理不能直接应用，因为非零实解析函数允许孤立零点；本章的非严格式与短时严格性并未排除所有这样的孤立等号。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** 体积参数重排在 $(0,3)$ 为二、$(3,10)$ 为一，故 $F(s)=2s$ 当 $0\le s\le3$，$F(s)=6+(s-3)=s+3$ 当 $3\le s\le10$。面积五的子集载荷至多 $F(5)=8$；若选入全部面积三的高载荷部分，再取两面积的低载荷部分，便取等号。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** $F(t)=t$，所以 (46.8) 给
$v^*(s)=K_n^{-1}\int_s^V t^{2/n-1}dt=(V^{2/n}-s^{2/n})/(2n\omega_n^{2/n})$。代入 $V=\omega_n R^n$、$s=\omega_n r^n$，为 $v(r)=(R^2-r^2)/(2n)$，中心值恰为 $R^2/(2n)$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** 二维 $K_2=4\pi$。累计载荷为 $F(s)=2s$ 对 $s\le V/2$，而 $F(s)=s+V/2$ 对 $s\ge V/2$。由径向公式
$v^*(0)=(4\pi)^{-1}[\int_0^{V/2}2\,ds+\int_{V/2}^V(1+V/(2s))\,ds]=V(3+\log2)/(8\pi)$。
该载荷只分段常值，但径向通量连续、在中心为零，故该公式作为弱解积分仍有效。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 式 (46.8) 把每个 $v_i^*(s)$ 表为正权 $t^{2/n-2}/K_n$ 对 $F_i(t)$ 的积分，故 $F_1\le F_2$ 直接推出 $v_1^*\le v_2^*$。总载荷相等只给 $F_1(V)=F_2(V)$，不给中间体积参数顺序。例如二维单位总面积区间的两递减载荷 $f_1^*=3$ 于前 $1/4$、$1/3$ 于后 $3/4$，总量一；$f_2^*=2$ 于前 $1/2$、零于后 $1/2$，总量一。其累计量在 $1/4$ 时 $F_1=3/4>F_2=1/2$，在 $1/2$ 时 $F_1=5/6<F_2=1$，故仅总量相等不能保证前提中的累计量顺序。甚至这两种球解并不全程有序：取单位面积二维圆盘，由 (46.8) 可算 $4\pi(v_1^*(0)-v_2^*(0))=\int_0^1(F_1(t)-F_2(t))dt/t=(\log 2)/3>0$（在 $1/4,1/2$ 处分段积分）；但对 $1/2\le s<1$，累计差为 $(t-1)/3<0$ 当 $s\le t<1$，故 $v_1^*(s)<v_2^*(s)$。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 椭圆面积 $V=\pi ab$。在 $0<t<C$，上层集为相似缩小椭圆，面积 $V(1-t/C)$，故 $u^*(s)=C(1-s/V)$。同面积圆盘半径平方为 $ab$，其重排为 $v^*(s)=\frac{ab}{4}(1-s/V)$。比较两个常数的比为 $C/(ab/4)=2ab/(a^2+b^2)\le1$，恰在 $a=b$ 取等。若 $a\ne b$，则每个 $0\le s<V$ 严格小于球解（边界参数 $V$ 二者均零）。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1 解。** 由 (47.8) $a_1\ge4\pi/(8\pi)=1/2$。又 $a_1<|\Omega|$，故域面积严格大于 $1/2$。这里 $a_1$ 是首振型与常函数投影的平方，首振型已按平方积分一归一；未归一时需除以 $\int\phi^2$ 才得到谱权。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2 解。** 极坐标代换 $x=j r/R$ 得
$I_1=2\pi R^2j^{-2}\int_0^j xJ_0(x)dx=2\pi R^2J_1(j)/j$；
$I_2=2\pi R^2j^{-2}\cdot(j^2/2)J_1(j)^2=\pi R^2J_1(j)^2$。因此 $I_1^2=4\pi^2 R^4 J_1(j)^2/j^2$，右端 $4\pi I_2/\lambda_1$ 恰同值。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3 解。** 分别积分得 $I_1=(2\sqrt A/\pi)^2=4A/\pi^2$，$I_2=(\sqrt A/2)^2=A/4$，$\lambda_1=2\pi^2/A$。左、右比为
$(16A^2/\pi^4)/(4\pi A/4\cdot A/(2\pi^2))=32/\pi^3>1$。严格性也符合正方形的非圆形状；虽角点不在光滑域假设中，显式积分直接证实这个例子。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4 解。** 此时 $u(r)=\lambda(R^2-r^2)/4$，积分 $\int u=\lambda\pi R^4/8$，左端是面积平方 $\pi^2R^4$，右端 $(8\pi/\lambda)\int u=\pi^2R^4$，故取等。对相同面积非圆光滑连通域，定理 47.2 的必要等号形状排除取等，故不等式严格。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5 解。** 将平面水平集等周常数改为 $K_n=n^2\omega_n^{2/n}$，得 $K_n\mu^{2-2/n}\le\lambda M_p(-\mu')$。乘 $2t^{p-1}/\lambda$，左侧是题中被积量，右侧由 (47.12) 恰为 $-(M_p^2)'$。积分到最大值、利用 $M_p(\max u)=0$，得所述式。当 $n=2$ 时 $\mu$ 指数为一，层积分将该积分化为 $\int u^p/p$，就是 (47.13)。在 $n>2$ 时指数大于一，层积分恒等式只处理 $\mu$ 的一次方，不能直接将该非线性分布积分化为普通的 $p$ 次积分，故相同证明不产生同一型的 $L^p$ 比较。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1 解。** $p=q=2$，因此 $I(s)^q/F(s)^{1/(p-1)}=d^2\omega_d^{2/d}s^{2-2/d}/F(s)$。由 (48.6) 正好是线性章节的 $-\mu'\ge K_d\mu^{2-2/d}/F(\mu)$，其中 $K_d=d^2\omega_d^{2/d}$。式 (48.7) 则给 $G(s)=K_d^{-1}\int_s^V v^{2/d-2}F(v)dv$，完全一致；本章不同之处在使用分布测度的单调增长来证明而无需假定反函数的正则性。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2 解。** $d=2,p=3,q=3/2$，由 (48.10)，$v(r)=\frac{2}{3\sqrt2}(R^{3/2}-r^{3/2})$，中心值为 $\frac{\sqrt2}{3}R^{3/2}$。求导得 $|\nabla v|=-v'(r)=\sqrt{r/2}$。径向通量乘圆周长 $2\pi r$ 为 $(r/2)\cdot 2\pi r=\pi r^2$，恰为半径 $r$ 的累计载荷，亦验证方程。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3 解。** 累计函数 $F(s)=2s$ 对 $s\le V/2$，而外层 $F(s)=s+V/2$。令 $R=\sqrt{V/\pi}$，分界半径为 $r_0=R/\sqrt2$。由 (48.9) 得

$$
 -v'(r)=
 \begin{cases}
  \sqrt r,&0<r\le r_0,\\
  \sqrt{(\pi r^2+V/2)/(2\pi r)},&r_0\le r\le R.
 \end{cases}
$$

在 $r=r_0$ 时 $\pi r_0^2=V/2$，外层平方值为 $V/(2\pi r_0)=r_0$，与内层相同，所以径向一阶导数连续。载荷跳跃不导致累计通量本身跳跃。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4 解。** 两球轮廓都是 $G_i(s)=\int_s^V F_i(v)^{1/(p-1)} I(v)^{-q}dv$，正幂函数严格递增，故 $G_1(s)\le G_2(s)$ 对全体 $s$。若在非空开区间 $(a,b)\subset(0,V)$ 上累计量严格不等，则对 $s<b$ 的积分区间 $(s,V)$ 与它有正测交集，因而 $G_1(s)<G_2(s)$。这包括对应较小体积百分位的内区；对 $s\ge b$ 则仅凭所给区间不能保证严格。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5 解。** $H(t)=G(\mu(t))$ 非减，因为 $G$ 非增且 $\mu$ 非增；在 $\mu$ 可导且其值处于内区间的点（$K$ 连续给 $G'=-K$），$H'(t)=-K(\mu(t))\mu'(t)\ge1$。单调函数的区间增量至少为导数积分，故对 $0<a<t$ 有 $H(t)-H(a)\ge t-a$。由 $H(a)\ge0$，让 $a\downarrow0$ 得 $H(t)\ge t$。若 $\mu$ 向下跳跃，$G(\mu)$ 只会向上跳跃，因此其正奇异增量只会增加左端，不破坏导数下界的积分结论；这里不曾扣除这些跳跃。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** $d=2,p=3,q=3/2,R=2$；由 (48.10)，最大高度 $\frac{2}{3\sqrt2}\cdot2^{3/2}=4/3$。由 (49.5) 得

$$
 T_p=\frac{\pi/\sqrt2}{2+3/2}\,2^{7/2}
     =\frac{16\pi}{7}.
$$

体积 $V=4\pi$，所以 (49.8) 的下界 $(4/3)^{-2}=9/16$，上界 $V^2/T_p^2=(7/4)^2=49/16$，严格有 $\lambda_{1,3}<49/16$，下界为非严格关系。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** 用 $w_\rho(x)=w(x/\rho)$ 在 Rayleigh 商中换元，梯度积分乘 $\rho^{d-p}$，函数 $p$ 次积分乘 $\rho^d$，所以两域下确界之比恰为 $\rho^{-p}$（换元在两域的零边界函数空间间双射）。又 $T_p^{p-1}$ 乘 $\rho^{(d+q)(p-1)}$，$V^{p-1}$ 乘 $\rho^{d(p-1)}$，相乘后净指数为 $-p+q(p-1)=0$，故谱积无量纲不变。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** 对任何非负光滑紧支撑试探函数，等周给其超水平集周长 $P(E_t)\ge d\omega_d^{1/d}|E_t|^{1-1/d}\ge d\omega_d^{1/d}V^{-1/d}|E_t|$。余面积及层积分得 $\int|\nabla\phi|\ge d\omega_d^{1/d}V^{-1/d}\int\phi$，取下确界即 $h(\Omega)\ge d\omega_d^{1/d}V^{-1/d}=d/R=h(B_R)$。因此 $1/h(\Omega)\le R/d$；由 (49.10)，这正是 $p$-扭转幂归一极限的同体积球上界，亦可从 (49.6) 取极限得到。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** 将 $\delta$ 作为 (49.3) 的试探函数，因 $\int|\nabla\delta|^p\le V$，得 $(1-1/p)T_p\ge\int\delta-V/p$。乘以 $p/(p-1)>0$ 即所需式。若 $p\int\delta<V$，右侧为负，只给平凡下界；当 $p\to\infty$，右端趋于 $\int\delta$，故 $\liminf T_p\ge\int\delta$。在无穷指数紧性证明中，这一积分下界与所有一致极限的点态上界 $u_\infty\le\delta$ 联合迫使极限函数等于 $\delta$。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** 在球内 $\delta(r)=R-r$，故

$$
 \int_{B_R}\delta=d\omega_d\int_0^R(R-r)r^{d-1}dr
    =\omega_d R^{d+1}/(d+1).
$$

上一题的等周下界在球上为 $d/R$，取紧含的半径 $R'<R$ 球给 $h(B_R)\le d/R'$，令 $R'\uparrow R$，知 $h(B_R)=d/R$。从 (49.5)，$p\to\infty$ 时 $q\to1$、几何常数 $d^{-1/(p-1)}\to1$，得 $T_p\to\omega_dR^{d+1}/(d+1)$。另一方面 $p\downarrow1$ 时取 $p-1$ 次幂，$R^{(d+q)(p-1)}\to R$、$\omega_d^{p-1}\to1$、$(d+q)^{p-1}\to1$、$d^{-(p-1)/(p-1)}=d^{-1}$，故归一极限 $R/d=1/h(B_R)$，恰与两端点定理一致。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** 内平行体为半径 $a-r$ 圆盘，(50.6) 为 $\pi(a-r)^2=\pi r^2$。因 $0<r<a$，取正平方根得到 $r=a/2$，$h=2/a$。将半径 $a/2$ 的内平行圆盘加半径 $a/2$ 的圆盘正好恢复原圆盘，原比值 $2\pi a/(\pi a^2)=2/a$。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** 对 $t<\rho(C)$，$P(C_t)\le P(C)-2\pi t$；内层面积公式积分至 $\rho(C)$，因末端中心集面积零，得 $|C|\le\rho(C)P(C)-\pi\rho(C)^2$。若 $\rho(C)\le r$，由于 $\rho(C)>0$，右端严格小于 $rP(C)$，所以 $P(C)/|C|>1/r$，不能取等。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** $|K_r|=\pi r^2$，外 Steiner 给 $|E_*|=|K_r|+rp+\pi r^2=rp+2\pi r^2$，周长 $p+2\pi r$。比值 $(p+2\pi r)/(rp+2\pi r^2)=1/r$。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** 由包含关系，$K_t\subseteq K'_t$，特别在 $t=r(K)$，$|K'_t|\ge|K_t|=\pi t^2$。$|K'_t|-\pi t^2$ 随 $t$ 严格递减，其唯一零点不能早于该 $t$，故 $r(K')\ge r(K)$。缩放时 $(aK)_{at}=aK_t$，因面积乘 $a^2$，方程给 $r(aK)=a r(K)$，因此 $h(aK)=h(K)/a$。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** 凸包是连接两中心、长度十的线段加单位圆盘，边界由两条各长十的平行直线和两端总长 $2\pi$ 的半圆组成，故周长 $20+2\pi$。两圆盘总周长 $4\pi$，而 $20+2\pi>4\pi$。所以直接凸化断开的集合不保证减周长，引理中必须先选择具有合适比值的连通分支。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** 由 (51.5)，$r=2/(2+\sqrt\pi)$，$h=(2+\sqrt\pi)/2$。原正方形周长为八、面积四，比值二。因 $\sqrt\pi<2$，$h<2$，故严格改善原比值。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** $(2,2)$ 情形给 $h=(2+\sqrt\pi)/2$。$(4,1)$ 情形用 (51.2) 得 $h=(5+\sqrt{9+4\pi})/4$。两个面积相同而边长和分别为四和五，(51.4) 对边长和严格增大，故后者较大。这不要求计算小数近似。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** 三角形外切内切圆，且 $A=6,\rho=1$，所以 $h=1+\sqrt{\pi/6}$，原周长面积比 $P/A=2/\rho=2$，严格较大。半径 $r=(1+\sqrt{\pi/6})^{-1}<1$，先关于内切圆中心缩放三角形为 $(1-r)K$，再加半径 $r$ 的闭圆盘，得到最优圆角集合。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** $N=6$ 时 $N\tan(\pi/N)=6/\sqrt3=2\sqrt3$，所以 $h_6(\pi)=1+\sqrt{2\sqrt3/\pi}>2$（因 $\tan x>x$ 对正 $x$ 成立）。面积 $\pi$ 的圆盘半径一、Cheeger 常数二。代 $A=\pi$ 入 (51.11)，首项亏量为 $\pi^2/(6N^2)$，余项 $O(N^{-4})$。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** 对凸域存在上一章构造的圆角最优凸体 $E_*$。题设使 $P(E_*)/|E_*|=2\sqrt{\pi/A}$。而等周下界及包含给 $P(E_*)/|E_*|\ge2\sqrt\pi/\sqrt{|E_*|}\ge2\sqrt\pi/\sqrt A$。两边取等，故 $|E_*|=A$ 且等周不等式取等，即 $E_*$ 为圆盘。同面积的凸体包含关系 $E_*\subseteq K$ 强制两者相等，所以原域是圆盘内部。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** 因 $w'= -V'w$，原方程为 $-u''+V'u'=\lambda u$。对它求导并取 $v=u'$，得到 $-v''+V'v'+V''v=\lambda v$。再令 $v=e^{V/2}z$，则 $v'=e^{V/2}(z'+V'z/2)$，$v''=e^{V/2}(z''+V'z'+V''z/2+(V')^2z/4)$。代入后二阶算子成为 $e^{V/2}[-z''+((V')^2/4+V''/2)z]$，所以 $V''$ 系数为正的二分之一；$v$ 的两端零值等价于 $z$ 的两端零值。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** $a=2,\ell=\pi$，由 (52.8) 得 $\lambda_{j,w}=j^2+1$，前三个非零值为 $2,5,10$。均匀区间的对应值为 $1,4,9$；常漂移使非零谱整体增加一（零常数模态仍是零）。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** $V''=1$，故 (52.6) 给 $\lambda_{1,w}\ge\pi^2/4+1/2$。且 Schrödinger 势为 $t^2/4+1/2$，在开区间严格为正，即 $\lambda_{1,w}>\pi^2/4$。与均匀长度界的等号不相容。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** $V=-2\log(1+t)$，$V'=-2/(1+t),\ V''=2/(1+t)^2$。势为 $2/(1+t)^2$，在 $t=1$ 时最小为 $1/2$。因此 $\lambda_{1,w}\ge\pi^2+1/2$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** $\log w=\log t+\log(1-t)$ 的二阶导数为 $-1/t^2-1/(1-t)^2<0$，故对数凹。虽然在端点 $w=0$ 导致漂移形式奇异，但在每个内部闭子区间 $[\epsilon,1-\epsilon]$ 上权重正光滑，可先应用带权 Poincaré 不等式，其常数至多 $1/\pi^2$；随后内部区间递增，带权均值和能量积分均按 (52.7) 的有限矩假设收敛，从而得到整个区间的不等式。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** 由 (53.3) 有 $\mu_1\ge\pi^2/D^2$，因 $D\le3$，故 $\mu_1\ge\pi^2/9>0$。这里不需要知道区域面积。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 最长边为二，故 $\mu_1=\pi^2/4$。直径平方 $4+1+1/4=21/4$，所以 $\mu_1D^2=21\pi^2/16$。同直径的立方体由 (53.5) 有 $\mu_1D^2=3\pi^2$，本盒明显更低但比 $\pi^2$ 严格大。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** 写长边 $L$、短边 $\epsilon L$，直径平方 $L^2(1+\epsilon^2)=1$，故长边 $1/\sqrt{1+\epsilon^2}$，短边 $\epsilon/\sqrt{1+\epsilon^2}$。首谱 $\pi^2/L^2=\pi^2(1+\epsilon^2)$，当 $\epsilon\downarrow0$ 时趋至 $\pi^2$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** 一维 Poincaré 界控制的是 $\int |u-\bar u|^2$，而非任意函数的 $\int u^2$；若各针条件均值非零，则多出的条件均值平方无法由针内导数控制。在正方形 $(-1,1)^2$ 上，$u(x,y)=x$ 整体均值零。沿竖线固定 $x=c$ 的针上 $u$ 恒等于 $c$，纵向导数零，但当 $c\ne0$ 时条件平方积分为正，无法直接比较。定位分解保证针的条件均值逐条零，正是弥补此处的关键输入。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** 对称域与奇函数的积分为零；在两个单位方块上 $u^2=1$，故全域平方积分至少二。梯度在中间走廊 $(-1,1)\times(-\epsilon,\epsilon)$ 为 $(1,0)$，其他部分为零，故平方梯度能量 $2\cdot2\epsilon=4\epsilon$。Rayleigh 商给 $\mu_1\le4\epsilon/2=2\epsilon$。域包含于一个固定长宽矩形，直径有统一上界，而谱隙趋零，说明没有凸性时不存在 (53.3) 的统一结论。

</div>
