# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 记 $W=\sqrt{1+u_x^2+u_y^2}$。用乘积法则以及 $C^2$ 函数的混合偏导相等，得到
$$
\begin{aligned}
\operatorname{div}F_u
&=\frac{u_{xx}+u_{yy}}{W}
-\frac{u_x(u_xu_{xx}+u_yu_{xy})
       +u_y(u_xu_{xy}+u_yu_{yy})}{W^3}\\
&=\frac{(1+u_y^2)u_{xx}-2u_xu_yu_{xy}+(1+u_x^2)u_{yy}}{W^3}.
\end{aligned}
$$
因为 $W>0$，命题 1.4 的方程等价于分子为零，这是所求的非散度形式。

对 $u=xy$，有 $u_{xx}=u_{yy}=0$，所以 $\Delta u=0$。但 $u_x=y$、$u_y=x$、$u_{xy}=1$，上式的分子为 $-2xy$，在 $(1,1)$ 处不为零。因此 $xy$ 不满足极小图像方程，也不在整个平面内平稳。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 若所有方向的一阶变分都为零，取 $\varphi=u$。由命题 1.3，
$$
0=\delta A_D(u)[u]
=\int_D\frac{|\nabla u|^2}{\sqrt{1+|\nabla u|^2}}\,dx\,dy.
$$
被积函数连续且非负；若它在某个内点为正，就在该点附近的小圆盘上给出正的积分。因此 $\nabla u=0$ 在 $D$ 内处处成立。任意两个内点之间的线段仍在圆盘内，沿线段求导可知两点高度相同。反过来，若 $u$ 在 $D$ 内为常数，则 $F_u=0$ 在 $D$ 内成立，命题 1.3 给出每个方向的一阶变分均为零。

若只知道内部平稳，则由命题 1.4 得 $\operatorname{div}F_u=0$ 在 $D$ 内成立。此时取 $\varphi=u-c$；它在圆周上为零，故命题 1.5 给出 $\delta A_D(u)[u-c]=0$。又因为 $\nabla(u-c)=\nabla u$，命题 1.3 给出与上面相同的非负积分。于是 $u$ 在 $D$ 内为常数，由连续性和边界值知该常数就是 $c$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 平图像的通量 $F_0=0$，故由命题 1.3 有 $\delta A_D(0)[\varphi]=0$。对 $t\ne0$，由定义 1.1 把根式之差有理化：
$$
\frac{A_D(t\varphi)-A_D(0)}{t^2}
=\int_D\frac{|\nabla\varphi|^2}{\sqrt{1+t^2|\nabla\varphi|^2}+1}\,dx\,dy.
$$
因为 $\nabla\varphi$ 在 $\overline D$ 上有界，右侧被积函数一致趋于 $|\nabla\varphi|^2/2$。底域有有限面积，所以积分趋于题中的极限。

若这个极限为零，则由连续性和非负性，$\nabla\varphi$ 在 $D$ 内处处为零。由于 $\varphi$ 的支集紧含于 $D$，将它从 $D$ 向外补零得到平面上的 $C^1$ 函数，其梯度处处为零。沿线段积分可知这个延拓是常数，而它在支集之外为零，只能处处为零。这与 $\varphi$ 非零矛盾，故极限严格为正。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $e_r=(x,y)/r$、$e_\theta=(-y,x)/r$。由例题 1.7，$\nabla\theta=e_\theta/r$，而直接求导有 $\nabla r=e_r$。因此
$$
F_u=b(r,\theta)e_\theta,\qquad
b(r,\theta)=\frac{f'(\theta)}{\sqrt{r^2+(f'(\theta))^2}}.
$$
由 $\partial_x(-y/r)=xy/r^3$、$\partial_y(x/r)=-xy/r^3$ 得 $\operatorname{div}e_\theta=0$。又因为 $e_r\cdot e_\theta=0$、$|e_\theta|=1$，所以
$$
\begin{aligned}
\operatorname{div}F_u
&=\nabla b\cdot e_\theta
=\frac{1}{r}\,\partial_\theta b\\
&=\frac{r f''(\theta)}{\bigl(r^2+(f'(\theta))^2\bigr)^{3/2}}.
\end{aligned}
$$
这里对 $\theta$ 求偏导时固定 $r$。在 $H$ 上，$r>0$，而 $\theta$ 取遍 $(-\pi/2,\pi/2)$。由命题 1.4，平稳性等价于 $f''$ 在整个区间上为零。两次积分得到全部解 $f(\theta)=a\theta+b_0$，其中 $a,b_0\in\mathbb R$；代回上式可验证它们都满足方程。$a=0$ 的常值高度也包括在内。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 写 $B=a(r)(-y,x)$，其中 $a(r)=1/(r\sqrt{r^2+1})$。例题 1.7 中对这个向量场的求导只用到了 $r>0$，并未用到 $x>0$。在 $P$ 上同样有
$$
\partial_x B_1=-y\,a'(r)x/r,\qquad
\partial_y B_2=x\,a'(r)y/r,
$$
故 $\operatorname{div}B=0$。

若 $F_v=B$，由命题 1.3 对 $F_v$ 的公式可知
$$
1-|B|^2=\frac{1}{1+|\nabla v|^2},\qquad
\nabla v=\frac{B}{\sqrt{1-|B|^2}}=\frac{(-y,x)}{r^2},
$$
其中用了 $|B|^2=1/(1+r^2)$。令 $\gamma(s)=(\cos s,\sin s)$，$0\le s\le2\pi$。那么 $\nabla v(\gamma(s))=\gamma'(s)$，从而
$$
\frac{d}{ds}v(\gamma(s))=\gamma'(s)\cdot\gamma'(s)=1.
$$
从 $0$ 积分到 $2\pi$，得到 $v(\gamma(2\pi))-v(\gamma(0))=2\pi$。但两端是同一个底面点，单值函数在那里的高度差只能为零。因此这样的 $v$ 不存在。右半平面内的角度函数没有这个矛盾，因为单位圆的一整圈并不包含在右半平面内。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 因 $\nabla u=0$，取 $s=t^2|\nabla h|^2$ 后，所求面积差减去二次项的被积函数为 $\sqrt{1+s}-1-s/2$。对 $s\ge 0$，
$$
\sqrt{1+s}-1-\frac s2
=\frac{s}{1+\sqrt{1+s}}-\frac s2
=-\frac{s^2}{2(1+\sqrt{1+s})^2}.
$$
分母至少为 $8$。代回 $s$ 并积分，即得所求的两边不等式。当 $t\ne 0$ 时除以 $t^4$，被积函数变为
$$
-\frac{|\nabla h|^4}{2(1+\sqrt{1+t^2|\nabla h|^2})^2}.
$$
由于 $\nabla h$ 在闭域上有界，这个函数一致趋于 $-|\nabla h|^4/8$，而底域面积有限。所以所求极限为 $-\frac18\int_\Omega|\nabla h|^4$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 若 $u$ 是驻点，取允许方向 $h=u$。式（2.1）给出
$$
0=L_u[u]=\int_\Omega \frac{|\nabla u|^2}{\sqrt{1+|\nabla u|^2}}.
$$
被积函数连续且非负，所以处处为零。于是 $\nabla u=0$，由命题 2.3 证明中的连通性论证，$u$ 为常数。反之，常数的梯度为零，式（2.1）对所有方向都给出零。

对任意 $v$，$F(\nabla v)\ge 1$，所以 $A[v]\ge|\Omega|$。常数达到下界，而等号迫使连续的非负函数 $F(\nabla v)-1$ 处处为零，因此最小者也恰好是所有常数。在常数底图上，命题 2.2 给出 $Q_u[h]=\int_\Omega|\nabla h|^2$，它为零当且仅当 $h$ 是常数。这些方向对应整体竖直平移。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 在一个底点记 $p=\nabla u$、$q=\nabla v$。两个法向都是单位向量，点积为 $(1+p\cdot q)/(F(p)F(q))$，所以
$$
\begin{aligned}
\frac{F(q)}2|N_v-N_u|^2
&=F(q)-\frac{1+p\cdot q}{F(p)}\\
&=F(q)-F(p)-B(p)\cdot(q-p).
\end{aligned}
$$
第二行用了 $F(p)^2=1+|p|^2$。积分时，最后一项的积分是式（2.1）的 $L_u[v-u]$；由于 $v-u$ 的边值为零且 $u$ 是驻点，该积分为零。

若两张图像面积相等，右端积分为零。权重 $F(q)>0$，被积函数连续且非负，因此 $N_v=N_u$ 在底域内处处成立。用单位法向的前两分量除以其正的第三分量，再取负号，就能恢复梯度，故 $\nabla v=\nabla u$。由命题 2.3 证明中的零梯度论证及相同边值，$v-u=0$。反之，$v=u$ 时等号成立。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 题给的 $v_n$ 在正方形四边都为零，且 $\max_{\overline\Omega}|v_n|\le n^{-1/2}$。它的两个偏导分别为 $\sqrt n\cos(nx)\sin y$ 和 $n^{-1/2}\sin(nx)\cos y$。正弦、余弦的平方在这里各有一维积分 $\pi/2$，因此
$$
E_n:=\int_\Omega|\nabla v_n|^2=\frac{\pi^2}{4}(n+n^{-1}).
$$
对 $a\ge 0$ 有 $0\le\sqrt{1+a^2}-1\le a$。用这个不等式和积分的柯西–施瓦茨不等式，
$$
0\le A[v_n]-A[0]\le \int_\Omega|\nabla v_n|
\le |\Omega|^{1/2}E_n^{1/2}.
$$
于是 $(A[v_n]-A[0])/E_n\le \pi/E_n^{1/2}\to 0$。无论给定多小的 $\rho>0$ 和 $c>0$，足够大的 $n$ 都满足高度限制而使该比值小于 $c$。这不否定 $0$ 的严格最小性；它说明不能只靠高度限制获得统一的二次下界。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 记 $w=u-v$、$w_+=\max\{w,0\}$。实函数 $a\mapsto(\max\{a,0\})^2$ 是 $C^1$ 的，包括在 $a=0$ 处，其导数为 $2\max\{a,0\}$。故 $h=w_+^2$ 属于 $C^1(\overline\Omega)$，且 $\nabla h=2w_+\nabla w$。边界上 $w\le 0$，故 $h$ 对 $u$ 和 $v$ 都是允许方向。由式（2.1），
$$
0=L_u[h]-L_v[h]
=2\int_\Omega w_+\bigl(B(\nabla u)-B(\nabla v)\bigr)\cdot\nabla w.
$$
对任意 $p,q\in\mathbb R^2$，$B=DF$，所以沿连接 $q$ 与 $p$ 的线段用微积分基本定理和命题 2.2 的二阶导数公式，有
$$
(B(p)-B(q))\cdot(p-q)
=\int_0^1 H_{q+s(p-q)}(p-q)\,ds.
$$
取 $p=\nabla u$、$q=\nabla v$。线段上的坡度至多为 $M=\max\{M_u,M_v\}$，故由命题 2.3 的逐点估计，右端至少为 $(1+M^2)^{-3/2}|\nabla w|^2$。于是 $\int_\Omega w_+|\nabla w|^2=0$，连续性又给出 $w_+|\nabla w|^2=0$ 处处成立。哪里 $w_+>0$，哪里就有 $\nabla w=0$；在其余点 $w_+=0$。两种情形都给出 $\nabla h=0$。由于 $h$ 在边界上为零，命题 2.3 证明中的零梯度论证给出 $h\equiv 0$，即 $u\le v$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 命题 3.2 的一阶变分计算不要求两个端值相等。将积分区间换成 $[z_1,z_2]$，分部积分仍无边界项，因为扰动在两端都为零。用同样的局部同号检验，得到驻点条件仍是 $rr''=1+(r')^2$，且此条件也充分。

命题 3.3 中的 Beltrami 恒等式是逐点计算，也不使用端值相等。因此在驻点上仍有 $r/\sqrt{1+(r')^2}=a>0$。令 $v=\operatorname{arsinh}(r')$，由面积方程和首积分得到 $v'=1/a$。这次不需要先在区间内找 $r'=0$ 的点：直接积分得到 $v(z)=z/a+c$。置 $b=-ac$，则
$$
r(z)=a\sqrt{1+(r')^2}=a\cosh((z-b)/a).
$$
反过来，任何这样的轮廓若满足给定端值，代入即可验证面积方程，因而是驻点。

例如取 $z_1=0$、$z_2=1$，$R_1=\cosh 1$、$R_2=\cosh 2$。轮廓 $r(z)=\cosh(z+1)$ 正且满足两端条件，由上面的充分性可知它是驻点。这里 $b=-1$ 不在区间内。完整悬链线的腰在 $z=-1$，实际截出的曲面在 $[0,1]$ 上却一直变宽。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 记 $e_r=(\cos\theta,\sin\theta,0)$，$e_\theta=(-\sin\theta,\cos\theta,0)$，$e_z=(0,0,1)$。三个向量两两正交且均为单位向量。于是
$$
X_z=\rho_z e_r+e_z,\qquad X_\theta=\rho_\theta e_r+\rho e_\theta.
$$
用两切向量的长度与内积算面积元，得到
$$
|X_z\times X_\theta|^2
=(1+\rho_z^2)(\rho_\theta^2+\rho^2)-\rho_z^2\rho_\theta^2
=\rho^2(1+\rho_z^2)+\rho_\theta^2.
$$
面积公式因此为
$$
\int_0^{2\pi}\int_{-h}^h
\sqrt{\rho^2(1+\rho_z^2)+\rho_\theta^2}\,dz\,d\theta.
$$

取允许的扰动 $\eta(z,\theta)$，代入 $\rho=r+\varepsilon\eta$。由 $r$ 的正最小值，充分小的双侧变分保持半径为正。在 $\varepsilon=0$ 时有 $\rho_\theta=0$，所以 $\rho_\theta^2$ 的参数导数为零。面积的一阶导数为
$$
\int_0^{2\pi}\int_{-h}^h
\left(\sqrt{1+(r')^2}\,\eta+
\frac{rr'}{\sqrt{1+(r')^2}}\,\eta_z\right)dz\,d\theta .
$$
对每个固定的 $\theta$，沿 $z$ 分部积分，端项因 $\eta(\pm h,\theta)=0$ 而消失。余下的 $\eta$ 的系数是命题 3.2 证明中的同一个系数。由于 $r$ 是旋转面积驻点，它满足 (3.2)，该系数为零。因此允许扰动随角度变化后，一阶导数仍为零。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 对 $a$ 求导得到
$$
w(z)=\cosh(z/a_*)-\frac z{a_*}\sinh(z/a_*).
$$
有 $w(0)=1$。又因为 $w$ 为偶函数，且 $h/a_*=u_*$，所以
$$
w(\pm h)=\cosh u_*(1-u_*\tanh u_*)=0.
$$
故 $r+\varepsilon w$ 在充分小的正、负 $\varepsilon$ 下都是可行轮廓。

对每个 $a>0$，$r_a$ 都满足内部方程 $r_a r_a''=1+(r_a')^2$，这可由命题 3.3 证明末尾的代入计算核对，不要求该 $a$ 给出原来的端值。对这个等式关于 $a$ 求导，再取 $a=a_*$，得到
$$
rw''+r''w-2r'w'=0.
$$
令 $s_\varepsilon=r+\varepsilon w$。命题 3.2 证明中的一阶变分公式可用在每个充分小的 $\varepsilon$ 处，给出
$$
\frac{d}{d\varepsilon}A[s_\varepsilon]
=2\pi\int_{-h}^h
\frac{1+(s_\varepsilon')^2-s_\varepsilon s_\varepsilon''}
     {(1+(s_\varepsilon')^2)^{3/2}}\,w\,dz .
$$
在 $\varepsilon=0$ 处，分子由 (3.2) 为零；分子的参数导数也为零，因为它是 $2r'w'-rw''-r''w$。分母始终为正，所以再对 $\varepsilon$ 求导，得到所求的二阶导数为零。

这只给出一个非零的固定边界变分方向，没有构造第二张驻点曲面。$w$ 在两端为零，只说明改变 $a$ 时端半径的一阶变化为零；定理 3.5 则给出精确的边界结论：临界比下只有一张悬链面。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 由定理 3.5，两个根满足 $u_-<u_*<u_+$，且 $f(u_-)=f(u_+)=h/R$。因为 $a=h/u$，细腰面对应 $u_+$。两个面的圆盘基准 $D=2\pi R^2$ 相同，所以只需比较 $F(u_+)$ 和 $F(u_-)$。

由式 (3.6) 和定理 3.5 中的 $f'$ 公式，
$$
F'(u)=\frac{2(1-u\tanh u)}{\cosh^2u}
=\frac{2}{\cosh u}\,f'(u).
$$
又有 $\int_{u_-}^{u_+} f'(u)\,du=0$，从而
$$
F(u_+)-F(u_-)
=\int_{u_-}^{u_+}
\left(\frac{2}{\cosh u}-\frac{2}{\cosh u_*}\right) f'(u)\,du.
$$
在 $(u_-,u_*)$ 上，括号和 $f'$ 都为正。在 $(u_*,u_+)$ 上，它们都为负。这用到了 $\cosh u$ 在正半轴上严格递增，以及定理 3.5 证明中的 $f'$ 符号。因此积分严格为正，细腰面的面积较大。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 取 $0<\varepsilon<1$，记 $b=\varepsilon R$、$\delta=\varepsilon h$。在 $|z|\le h-\delta$ 上令 $r_\varepsilon(z)=b$。在 $h-\delta\le |z|\le h$ 上令
$$
r_\varepsilon(z)=b+(R-b)P\left(\frac{|z|-(h-\delta)}{\delta}\right),
\qquad P(t)=10t^3-15t^4+6t^5.
$$
在 $[0,1]$ 上，$P(0)=0$、$P(1)=1$，且 $P'(t)=30t^2(1-t)^2\ge0$。$P$ 的一、二阶导数在 $t=0$ 处都为零，因而过渡段与常数段接成 $C^2$ 轮廓；$z=0$ 附近本来就是常数。整个轮廓正且端值为 $R$，符合定义 3.1。

每个过渡段上，$r_\varepsilon$ 在 $b$ 与 $R$ 之间单调变化。由 $(r_\varepsilon^2)'=2r_\varepsilon r_\varepsilon'$，两端合计给出
$$
\int_{-h}^h r_\varepsilon|r_\varepsilon'|\,dz=R^2-b^2.
$$
常数段长不超过 $2h$，而两个过渡段总长为 $2\delta$，故
$$
\int_{-h}^h r_\varepsilon\,dz\le 2hb+2\delta R.
$$
将题给的不等式用于面积式 (3.1)，得到
$$
R^2-b^2\le \frac{A[r_\varepsilon]}{2\pi}
\le R^2-b^2+2hb+2\delta R.
$$
当 $\varepsilon\to0^+$ 时，$b,\delta$ 都趋于零，两端都趋于 $R^2$，所以 $A[r_\varepsilon]\to2\pi R^2$。

若驻点 $r$ 的面积严格大于 $2\pi R^2$，取足够小的 $\varepsilon$，就能找到同一可行类中面积严格小于 $A[r]$ 的曲面。但 $r_\varepsilon(0)\to0$，而 $r(0)>0$，所以用来作比较的这族轮廓并不趋近于 $r$，甚至不一致趋近。这个比较没有给出对 $r$ 的任意小降面积扰动，不能据此判定局部不稳定。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 由 $f_x=2xy+1$、$f_y=x^2$，得 $\nabla f(1,1)=(3,1)$。按命题 4.8 的计算，
$$
E=10,\qquad F=3,\qquad G=2,\qquad J_Y=\sqrt{10\cdot2-3^2}=\sqrt{11}.
$$
对单位向量 $h=(a,b)$，$DY(1,1)h=(a,b,3a+b)$，所以
$$
|DY(1,1)h|^2=1+\bigl((3,1)\cdot h\bigr)^2.
$$
由柯西–施瓦茨不等式，内积平方最多为 $10$，恰在 $h$ 平行于 $(3,1)$ 时取得。因此最大伸长倍数为 $\sqrt{11}$，方向是 $\pm(3,1)/\sqrt{10}$。内积平方最小为零，恰在 $h$ 垂直于 $(3,1)$ 时取得，故最小伸长倍数为 $1$，方向是 $\pm(1,-3)/\sqrt{10}$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 记 $m=(1+(s+t)^2+4t^2)^2$。在例 4.4 的第一基本形式中代入 $du=ds+dt$、$dv=2\,dt$，得到
$$
I=m\bigl((ds+dt)^2+4\,dt^2\bigr)
  =m(ds^2+2\,ds\,dt+5\,dt^2).
$$
因此 $E=m$、$F=m$、$G=5m$。由于 $F>0$，两条坐标线不正交。命题 4.2 给出新的面积密度 $\sqrt{5m^2-m^2}=2m$。因子 $2$ 也正是 $|\det D\Phi|$。

映射 $\Phi$ 把 $V$ 双射到 $D_1$，逆为 $t=v/2$、$s=u-v/2$，两边都是光滑的。由命题 4.5 和式 (4.2)，
$$
\mathcal A(X\circ\Phi;V)=\mathcal A(X;D_1)=\frac{7\pi}{3}.
$$

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 记 $r(t)=|\gamma(t)|$。由命题 4.2 和例 4.4，
$$
L(X\circ\gamma)=\int_0^1(1+r(t)^2)|\gamma'(t)|\,dt.
$$
设 $c$ 为 $\gamma$ 最后一次经过原点的时刻。这样的时刻存在，因为零点集是 $[0,1]$ 中含有 $0$ 的闭集，且 $c<1$。在 $(c,1]$ 上，$r>0$，故
$$
r'=\frac{\gamma\cdot\gamma'}{|\gamma|}\le |\gamma'|.
$$
对任意 $0<\varepsilon<1-c$，长度积分的非负性给出
$$
L(X\circ\gamma)\ge
\int_{c+\varepsilon}^1(1+r^2)r'\,dt
=R+\frac{R^3}{3}-r(c+\varepsilon)-\frac{r(c+\varepsilon)^3}{3}.
$$
令 $\varepsilon\to0^+$，由连续性和 $r(c)=0$ 得下界 $R+R^3/3$。取直线参数曲线 $\gamma(t)=tb$，此时 $r(t)=Rt$、$|\gamma'(t)|=R$，直接积分恰得该下界。因此这就是所求最小值。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 取闭单位圆盘中不同的两点 $p,q$。对 $0<t<1$，
$$
|(1-t)p+tq|^2
=(1-t)|p|^2+t|q|^2-t(1-t)|p-q|^2<1.
$$
所以线段除端点外都在开单位圆盘内。例 4.10 的积分论证仍适用：令 $\delta=q-p$，则被积函数 $\delta^{\mathsf T}DP(p+t\delta)\delta$ 在 $0<t<1$ 处处为正，故 $(P(q)-P(p))\cdot\delta>0$。这证明了闭盘上的单射性。例 4.10 的行列式公式同时表明，$\det DP$ 在边界上为零。

给定 $R>1$，取 $1<b<\min\{R,\sqrt3\}$，并令 $h(u)=u-u^3/3$。$h$ 在 $[0,1]$ 上严格递增，在 $[1,\sqrt3]$ 上严格递减，且 $h(0)=h(\sqrt3)=0$，故 $0<h(b)<h(1)$。由介值定理，存在 $0<a<1$ 使 $h(a)=h(b)$。于是 $(a,0)$、$(b,0)$ 同在 $D_R$ 内，水平投影都是 $(h(b),0)$；但 $X$ 的第三分量分别为 $a^2$ 和 $b^2$，并不相等。水平投影的重合并不等于曲面上的重合。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** $s\mapsto s^3$ 严格递增，而 $Y$ 的第二分量保留了 $t$，所以 $Y$ 单射。$Z(s,t)=Z(-s,t)$，故 $Z$ 不单射。两映射对 $t$ 的偏导均为 $(0,1,0)$，对 $s$ 的偏导分别是 $(3s^2,0,0)$ 和 $(2s,0,0)$。按定义 4.1，它们都恰在 $s\ne0$ 时是浸入。

由命题 4.2，两者的面积密度分别为 $3s^2$ 和 $2|s|$。再由定义 4.3，
$$
\mathcal A(Y;W)=2\int_{-1}^1 3s^2\,ds=4,\qquad
\mathcal A(Z;W)=2\int_{-1}^1 2|s|\,ds=4.
$$
$Y(W)=(-1,1)\times(-1,1)\times\{0\}$，平面面积为 $4$，每点只有一个原像。$Z(W)=[0,1)\times(-1,1)\times\{0\}$，平面面积为 $2$；其中第一坐标为正的点各有两个原像，第一坐标为零的线段只有一个原像且面积为零。因此 $Z$ 的参数面积是像集面积的两倍。两例中都存在导数降秩的点，但面积是否重复，要看覆盖次数，而不是只看有没有降秩。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** $\nabla u=(2,-1)$，所以 $W_u=\sqrt 6$，且 $q_u$ 是常向量，满足式 (5.2)。由命题 5.4，竖直校准场是
$$
N_u=\frac{(-2,1,1)}{\sqrt 6}.
$$
由式 (5.1)，穿过 $\Gamma_{v_t}$ 的通量可回到平面计算：
$$
\begin{aligned}
\Phi_u(v_t)
&=\int_D \frac{(-2,1,1)}{\sqrt 6}
       \cdot(-2+2tx,1+2ty,1)\,dx\,dy\\
&=\int_D\frac{6-4tx+2ty}{\sqrt 6}\,dx\,dy
=\pi\sqrt 6.
\end{aligned}
$$
最后一步用到圆盘对两条坐标轴的对称性，含 $x$、$y$ 的两项积分均为零。这个通量就是 $\mathcal A(u)$，但不一定等于 $\mathcal A(v_t)$。两高度函数在闭圆盘的邻域内光滑，且边界上 $v_t=u$，所以定理 5.6 给出：面积相等当且仅当 $v_t=u$。由于在圆心 $v_t-u=t$，这恰好发生在 $t=0$；其余情形 $\mathcal A(v_t)>\mathcal A(u)$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** $M$ 的前两个散度项都为零，第三项为 $\partial_z(\cos z)$，所以 $\operatorname{div}_{xyz}M=-\sin z$，并不在柱体内恒为零。

记 $\Phi_M(w)=\int_{\Gamma_w}M\cdot\nu_w\,dS$。$\Gamma_u$ 是水平圆盘，其上 $M=(0,0,1)$，故 $\Phi_M(u)=\pi$。对 $v_t$，由式 (5.1) 得
$$
\Phi_M(v_t)=\int_D\bigl(\cos(v_t)+2tx\sin(v_t)\bigr)\,dx\,dy.
$$
第二项关于 $x$ 是奇函数，在圆盘上的积分为零。第一项用极坐标计算：
$$
\Phi_M(v_t)
=2\pi\int_0^1 r\cos\bigl(t(1-r^2)\bigr)\,dr
=\pi\int_0^1\cos(ts)\,ds
=\pi\frac{\sin t}{t},
$$
其中 $s=1-r^2$。当 $0<t<\pi$ 时，$\cos(ts)<1$ 对 $0<s\le 1$ 成立，故 $\Phi_M(v_t)<\pi$。两图像在圆周上的高度都为零，通量却不同。单位长度和在原图像上对准法向，都不能代替散度为零的条件。

</div>


<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 写 $u=f(r)$。由于 $R_1>a$，$f(r)$ 的表达式在闭环域的某个邻域上光滑。求导得
$$
f'(r)
=a\frac{1+r/\sqrt{r^2-a^2}}{r+\sqrt{r^2-a^2}}
=\frac{a}{\sqrt{r^2-a^2}}.
$$
令 $e_r=(x,y)/r$，则
$$
\nabla u=f'(r)e_r,\qquad W_u=\frac{r}{\sqrt{r^2-a^2}},
\qquad q_u=\frac{a}{r}e_r=\frac{a}{r^2}(x,y).
$$
计算平面散度，
$$
\operatorname{div}_{xy}q_u
=a\left(\frac{2}{r^2}-\frac{2x^2+2y^2}{r^4}\right)=0.
$$
因此 $\Gamma_u$ 为极小图像。环域是非空有界连通开集，两条边界圆都光滑。只要比较图像在两条圆上都与 $u$ 同高，定理 5.6 就给出 $\Gamma_u$ 的面积最小性和唯一性。

在最后一种边界条件下，式 (5.4) 的外圈积分为零。内圈的外法向为 $-e_r$，故内圈上 $q_u\cdot n=-a/R_1$，从而
$$
\Phi_u(v)-\Phi_u(u)
=c\left(-\frac{a}{R_1}\right)2\pi R_1=-2\pi ac.
$$
只固定外圈，不能保证通量不变。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** $u$ 满足式 (5.2)，因为 $q_u=(1,0)/\sqrt 2$ 是常向量。向量场 $q_u$ 与 $\nabla(v-u)=(0,h'(y))$ 正交，故命题 5.5 证明中的平面积分 $\int_D q_u\cdot\nabla(v-u)\,dx\,dy$ 为零。无须逐点保持边界高度，通量仍不变。在定理 5.6 中边界项因而为零，剩下的非负项等于零，当且仅当 $h$ 在 $[-1,1]$ 上为常数。常数可以不为零，这时两图面积相同却有不同的边界高度；若 $h$ 不恒定，则 $\mathcal A(v)>\mathcal A(u)$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 对 $Y$，两根切向量为 $(2,0,0),(0,1,0)$，第一基本形式是 $4\,du^2+dv^2$。所有二阶导数都为零，所以 $Y_{uu}+Y_{vv}=0$；但参数并不共形。对 $Z$，两根切向量为 $(-\sin u,\cos u,0),(0,0,1)$，相互垂直且均为单位向量，第一基本形式是 $du^2+dv^2$。另一方面，$Z_{uu}+Z_{vv}=(-\cos u,-\sin u,0)\ne0$，故按定理 6.2 它不是极小浸入。

还可不换参数，直接核对 $Y$ 驻定。设紧支撑变分为 $Y+tW$，当前 $E=4,F=0,G=1,J=2$。面积密度的导数为
$$
\frac{E'_0G+E G'_0-2FF'_0}{2J}
=\frac{4\partial_u W_1+8\partial_v W_2}{4}
=\partial_u W_1+2\partial_v W_2.
$$
积分后为零，因为各分量在边界附近均为零。$Y$ 的极小性来自平面的驻定性，而不是对非共形参数直接套用共形定理。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 代入得 $\Phi=(1-z^4,i(1+z^4),2z^2)\,dz$，所以
$$
X=\operatorname{Re}\left(z-\frac{z^5}{5},\,i\left(z+\frac{z^5}{5}\right),\,\frac{2z^3}{3}\right).
$$
这是全纯原函数的实部，不存在非零周期；$g$ 处处有限，$\eta=2dz$ 从不为零，故由定理 6.3 和命题 6.4 得处处浸入与极小性。度量的长度换算率是 $\lambda=1+|z|^4$。在原点，$\varphi=(1,i,0)$，故 $X_u=(1,0,0),X_v=(0,-1,0)$，按本书定向 $N=(0,0,-1)$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 三个系数分别为
$$
\frac{z^j-z^{j-4}}2,\qquad
\frac{i(z^j+z^{j-4})}{2},\qquad
z^{j-2}.
$$
若 $j<4$，前两项的负幂 $z^{j-4}$ 不会与 $z^j$ 抵消，所以无法全纯延拓。若 $j=4$，前三个系数延拓到 $( -1/2,i/2,0)$，向量非零，且全纯微分在原点附近有原函数，故曲面在原点浸入。若 $j>4$，三个系数都可全纯延拓，恰有公共因子 $z^{j-4}$，除去它以后在原点所得向量仍是 $(-1/2,i/2,0)$。所以分支阶是 $j-4$。这与命题 6.4 中二阶极点要求 $\eta$ 恰有四阶零才不分支相符。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** $(1,i,0)$ 的复双线性平方是 $1+i^2=0$，而 $1/z$ 在穿孔平面不为零。局部取 $\log z=\log r+i\alpha$，原函数为 $(1,i,0)\log z$，所得实部（省略常平移）是 $(\log r,-\alpha,0)$。逆时针绕单位圆一周后，$\log z$ 增加 $2\pi i$，故周期为
$$
(2\pi i,-2\pi,0).
$$
这个周期的实部非零；换相位之后，它的实部为 $(-2\pi\sin\theta,-2\pi\cos\theta,0)$。两个实分量不能同时为零，因此不存在所要求的相位。局部浸入没有坏掉，障碍是全局单值。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 系数恰有公共因子 $z^m$，除去后为非零向量 $(1,i,0)$，故分支阶为 $m$。设 $w=z^{m+1}/(m+1)$，原函数的实部为 $X=(\operatorname{Re}w,-\operatorname{Im}w,0)$。除原点外，$\lambda^2=|z|^{2m}$；它在原点连续取零。于是参数面积为
$$
2\pi\int_0^R r^{2m+1}\,dr=\frac{\pi R^{2m+2}}{m+1}.
$$
像集是半径 $R^{m+1}/(m+1)$ 的平面圆盘，其面积是 $\pi R^{2m+2}/(m+1)^2$。每个非零像点有唯一的原像半径，而原像角度有 $m+1$ 个，它们相差 $2\pi/(m+1)$ 的整数倍。反射第二坐标不改面积，因此参数面积为像集普通面积的 $m+1$ 倍。原点虽不浸入，但单点不改变面积积分。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** $g$ 在零处有一阶极点，$\eta$ 恰有二阶零，所以按命题 6.4，微分全纯穿过该点而且不为零。无极点处的度量系数为
$$
\lambda^2=\tfrac14(1+|z|^{-2})^2|z|^4=\tfrac14(1+|z|^2)^2;
$$
延拓到零处后仍为正。由命题 7.1，$N(0)=(0,0,1)$，$N(1)=(1,0,0)$，$N(-1)=(-1,0,0)$。令换图函数 $w=1/g=z$。定理 7.2 给
$$
-K\lambda^2=\frac{4}{(1+|z|^2)^2},\qquad
K(z)=-\frac{16}{(1+|z|^2)^4},
$$
所以 $K(0)=-16$，$K(1)=K(-1)=-1$。这里 $(1/g)'(0)=1$，没有给极点代入一个无定义的无穷比。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** $g$ 全纯有限，$\eta=2dz$ 从不为零；域 $\mathbb C$ 单连通，所以数据给出处处浸入的曲面。令 $r=|z|$，由定理 7.2，
$$
\lambda^2=(1+r^{2m})^2,\qquad
K(z)=-\frac{4m^2 r^{2m-2}}{(1+r^{2m})^4},
$$
$m=1$ 时分子中的 $r^0$ 恒为 $1$。于是全参数平面的曲率积分为
$$
-8\pi m^2\int_0^\infty\frac{r^{2m-1}}{(1+r^{2m})^2}\,dr
=-4\pi m\int_0^\infty\frac{ds}{(1+s)^2}
=-4\pi m,
$$
其中 $s=r^{2m}$。$m>1$ 时，原点的 $g'$ 消失，所以 $K(0)=0$；但 $\lambda(0)=1$，微分不降秩，因此不是分支点。Gauss 映射的临界点和曲面微分的退化点是两回事。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 原曲面单值，所以对每条闭路可将周期写成 $i b_\gamma$，其中 $b_\gamma\in\mathbb R^3$。换相位后实部变成 $-\sin\theta\,b_\gamma$。若某个 $b_\gamma\ne0$，所有实部同时为零就等价于 $\sin\theta=0$，即 $\theta\in\pi\mathbb Z$。若每个 $b_\gamma=0$，所有相位都满足全局条件。任意小圆盘上总有局部全纯原函数，故每个相位都能局部重建；这对绕域中洞的闭路没有约束，不能替代全局条件。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 在固定 $v$ 时，高度恒为 $-v$，水平位置是 $\sinh u$ 乘以单位向量 $(\sin v,-\cos v)$。函数 $\sinh$ 是从 $\mathbb R$ 到 $\mathbb R$ 的严格递增双射，所以该参数线是一整条水平直线。若两点像相同，高度先使其 $v$ 相等，再从水平位置在这一单位向量上的投影读回相同的 $\sinh u$，于是 $u$ 也相等。这证明单射，不是只在一个整周里单射。

用例 7.4 的 $K\,dA_X=-\,du\,dv/\cosh^2u$，得到
$$
\int_{[-A,A]\times[0,T]}K\,dA_X=-T[\tanh u]_{-A}^{A}=-2T\tanh A.
$$
当 $T=2\pi$ 时是 $-4\pi\tanh A$，与悬链面同样高度范围的单周积分相同。但螺旋面的一周并没有回到原位置，故不是完整参数域。保持 $A>0$ 不变，令 $T\to\infty$，结果趋于 $-\infty$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 由 $g=e^{u+iv}$，命题 7.1 给出
$$
N=(\cos v/\cosh u,\ \sin v/\cosh u,\ \tanh u).
$$
从 $X_0$ 的式子求二阶导数：
$$
\begin{aligned}
(X_0)_{uu}&=(-\cosh u\cos v,-\cosh u\sin v,0),\\
(X_0)_{uv}&=(\sinh u\sin v,-\sinh u\cos v,0),\\
(X_0)_{vv}&=(\cosh u\cos v,\cosh u\sin v,0).
\end{aligned}
$$
与 $N$ 作点积依次得 $-1,0,1$，这是 $X_0$ 第二基本形式的三个系数。定理 7.3 中相位为常数，且 $N$ 不变，对两根切向量分别求导再取法向投影即可，得到 $X_\theta$ 的矩阵
$$
\begin{pmatrix}-\cos\theta&\sin\theta\\
\sin\theta&\cos\theta\end{pmatrix}.
$$
在参数方向 $(a,b)$ 上，$\theta=0$ 时二次型是 $-a^2+b^2$，所以渐近方向为 $b=\pm a$；$\theta=\pi/2$ 时二次型是 $2ab$，所以渐近方向就是两条坐标方向。一般相位虽然不改度量，仍可改哪些方向上的法曲率为零。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 平面有 $|S|^2=0$，而 $|\nabla f|^2=4(x^2+y^2)$。故由 (8.1)，
$$
Q(f)=2\pi\int_0^1 4r^3\,dr=2\pi.
$$
直接算时，图像的斜率是 $\tau\nabla f$，面积为
$$
A(\tau)=2\pi\int_0^1 r\sqrt{1+4\tau^2r^2}\,dr
       =\pi+\pi\tau^2+O(\tau^4).
$$
最后一步用的是在 $0\le r\le1$ 上一致的平方根展开，所以 $A''(0)=2\pi$，吻合。沿 $r=1$ 恰有 $f=0$，使整个边界的点在每个 $\tau$ 都固定；紧曲面的边界条件不要求在边界附近的一整条带上都为零。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 外法向满足 $N=X/R$，故 $S=-I/R$，$H=-1/R$，$|S|^2=2/R^2$。$f=c$ 是常值，$\Delta f=0$，代入 (8.2) 得 $2\dot H=2c/R^2$。直接变分后仍为同心圆球，$2H_\tau=-2/(R+\tau c)$，求导得到同一个正号。球面不是极小浸入，$k_1$ 和 $k_2$ 都等于 $-1/R$ 而非互为相反数；(8.1) 用到 $2k_1k_2=-|S|^2$，在这里并不成立。事实上球面面积 $4\pi(R+\tau c)^2$ 的二阶导数是 $8\pi c^2$，不是形式上把球面数据塞进 (8.1) 得到的 $-8\pi c^2$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 取定理 8.4 中 $N$ 的方向，竖直平移的法向分量是 $\langle e_3,N\rangle=\tanh u$，伸缩的分量是 $\langle X,N\rangle=a(u\tanh u-1)$。对只依赖 $u$ 的函数，$Lw=0$ 等价于练习给出的一维方程，因为度量因子与 $|S|^2$ 在 (8.4) 中恰好变成相应的势。设 $T=\tanh u,\ B=\operatorname{sech}^2u$，则 $T'=B,\ T''=-2TB$，故 $T''+2BT=0$。而 $(uT-1)''=2B-2uTB=-2B(uT-1)$，所以第二个也确实是解。$T$ 过零变号，$uT-1$ 在腰部为负、在两端为正，因此两者都不是全域正解，不能用 (8.3) 推出全域稳定。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** $\int_0^{2\pi}\cos^2(mv)\,dv=\int_0^{2\pi}\sin^2(mv)\,dv=\pi$，所以
$$
\frac{Q(f)}{\pi}
=\int_{\mathbb R}\bigl((\psi')^2+(m^2-2\operatorname{sech}^2u)\psi^2\bigr)\,du .
$$
令 $w_1=\operatorname{sech}u$。它解 $w_1''+(2\operatorname{sech}^2u-1)w_1=0$，于是正解恒等式把上式改写为
$$
\int_{\mathbb R}w_1^2\bigl((\psi/w_1)'\bigr)^2\,du
   +(m^2-1)\int_{\mathbb R}\psi^2\,du .
$$
第一项非负，得要求的下界。若 $m=1$ 且为零，因 $w_1>0$，$\psi/w_1$ 在整个实轴上为同一常数；$\psi$ 紧支撑意味着该常数必须为零。故无非零紧支撑函数达到零能量。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 由练习 8.3，$w=1-u\tanh u$ 是 Jacobi 函数。它是偶函数，在 $u>0$ 单调下降，唯一正零点为 $s=u_*$。若 $U\le s$，在开条带内部 $w>0$，于是 (8.3) 证明稳定，即使 $U=s$ 时边缘的值恰为零，也不妨碍在内部紧支撑的试探函数使用 (8.3)。

若 $U>s$，定义 $w_0$ 在 $[-s,s]$ 内等于 $w$、在外面为零。它连续且分段光滑，属于 $H_0^1(-U,U)$。对只依赖 $u$ 的函数，用 $q(\xi,\psi)=\int_{-U}^U(\xi'\psi'-2\operatorname{sech}^2u\,\xi\psi)\,du$ 表示 $Q/(2\pi)$ 的双线性型。利用 $w$ 的方程在 $[-s,s]$ 分部积分，
$$
q(w_0,w_0)=[w'w]_{-s}^s=0,\qquad
q(w_0,\psi)=[w'\psi]_{-s}^s.
$$
取 $\psi\in C_c^\infty(-U,U)$，使 $\psi(s)=1,\psi(-s)=0$，则交叉项等于 $w'(s)<0$。因此 $q(w_0+\epsilon\psi,w_0+\epsilon\psi)=2\epsilon q(w_0,\psi)+\epsilon^2 q(\psi,\psi)<0$ 对充分小的 $\epsilon>0$ 成立。因为这个扰动支撑远离 $\pm U$，可在 $H^1$ 中用紧支撑光滑函数逼近（对分段光滑函数作磨平即可）；势有界使 $q$ 连续，所以某个光滑扰动也有负能量。由此得到不稳定性。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 在 $0$ 处 $m=3,s=4$，所以 $b=2$。按 (9.3) 穿孔完备，不依赖 $c$。计算周期时，
$$
g^2\eta=(z^{-2}+c z^{-1})\,dz,\qquad
g\eta=z(1+c z)\,dz.
$$
所以 $\Phi$ 的留数向量是 $(-c/2,ic/2,0)$。第一项为实数要求 $c$ 为实数，第二项为实数又要求 $c$ 为纯虚数，两者同存只可能 $c=0$。穿孔圆盘的闭路由绕原点的圈生成，故实部周期为零恰在 $c=0$。

这时 $(g,\eta)$ 在 $\mathbb C^*$ 处处给正定度量，且同样没有全局周期障碍。在 $\infty$ 令 $w=1/z$，则 $g=w^3$ 没有极点，而 $\eta=-w^{-6}\,dw$，所以 $b_\infty=6$。两端的 $b$ 分别为 $2,6$，均完备。$g:\widehat{\mathbb C}\to\widehat{\mathbb C}$ 的度数为 $3$（普通非零有限值有三次根这一组三个原像），故总曲率为 $-12\pi$；也可核对 $2\cdot3=-2+2+6$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 在新穿孔 $z=1$，$g=z$ 有限，$\eta=2\,dz$ 不消失，故 $b=0$。沿实轴从 $2$ 到 $1$ 的长度是
$$
\int_1^2(1+x^2)\,dx
=1+\frac{8-1}{3}=\frac{10}{3}.
$$
因此参数点能以有限长度趋向被删掉的点，度量不完备。Gauss 映射仍是球面上的度数 $1$ 的映射，删去一点只删掉一个零面积的原像点，故依 (9.4)，总曲率仍为 $-4\pi$。有限总曲率控制的是球面面积积分，不排除参数域中人为删掉了一个有限距离的正常点。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 记 $P=z^2+1,\ Q=z-1$。排除分母后有
$$
\Phi=(Q^2-P^2,\ i(Q^2+P^2),\ 2PQ)\,dz .
$$
三个分量全纯；若前两个系数都零，则 $Q=P=0$，而它们无公共根。在 $z=1$ 向量系数是 $(-4,4i,0)$，故这里不是分支点。多项式有全局全纯原函数，实部周期自然为零。无穷远用 $w=1/z$，$g$ 有一阶极点，$\eta= -2(1-w)^2w^{-4}\,dw$，所以 $s_\infty=-4$、$b_\infty=6$。唯一端完备。$g(z)=\xi$ 是 $z^2-\xi z+1+\xi=0$，普通 $\xi$ 有两个不等根且无根为 $1$，因此 $d=2$，总曲率为 $-8\pi$。又紧化亏格为零，(9.6) 给 $2d=-2+6=4$，和根数直接计算相符。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 给任意 $\xi\in\mathbb C^*$ 选一个复对数 $L_\xi$。对所有充分大的正整数 $k$，
$$
z_k=\frac{1}{L_\xi+2\pi i k}
$$
既是 $g(z_k)=\xi$ 的解，又在任何指定的原点小穿孔邻域中；这些解彼此不同。故除 $0,\infty$ 对应的两个球面点外，每个值都在该邻域内被覆盖无穷次。用 (9.5) 即知绝对总曲率无穷。只要更换后的 $\eta$ 仍给正定的局部极小度量，$-K\,dA$ 仍是同一个 Gauss 映射拉回的球面密度，所以换 $\eta$ 不能改变这个发散结论。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 因 $G=1$，公式 (9.6) 变为 $2d=b_1+b_2+b_3$。若极阶是 $2,2,3$，右边为 $7$，不可能等于偶数，故这种读数不能同时成立。若总曲率是 $-16\pi$，则 (9.4) 给 $d=4$。因此 $8=2+2+b_3$，第三个端必须是 $b_3=4$。该三元组既满足整式，也符合完备单值端的最低极阶 $2$；但这仅是必要条件，未构造有这些端的全局亚纯数据，更未解决所有实部周期。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $g^2\eta$ 和 $g\eta$ 都为零，$\eta$ 的一份原函数是 $-2z^{-(k-1)}/(k-1)$；因 $k\ge2$，没有对数项。由 (10.1)，
$$
\Pi(z)=-\frac{1}{k-1}\,\overline z^{-(k-1)},\qquad X_3(z)=\text{常数}.
$$
对任一充分大的 $w$，方程 $\Pi(z)=w$ 有 $k-1$ 个互不相同、同模长的根，都落在穿孔小圆盘。所以重数 $k-1$，且因高度相同，只有 $k=2$ 时端嵌入。Gauss 映射恒为同一点，拉回的球面面积密度为零，故所有这些浸入的总曲率密度都为零。零曲率并不减少参数的覆盖重数。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 有 $\eta=2z^{-4}\,\mathrm dz$、$g^2\eta=2z^{-2}\,\mathrm dz$、$g\eta=2z^{-3}\,\mathrm dz$，三个式子都没有负一次项，故 $\Phi$ 各分量实部周期都为零。对这三项各自积分，
$$
\Pi(z)=-\frac13\,\overline z^{-3}+z^{-1},\qquad
X_3(z)=-\operatorname{Re}(z^{-2}).
$$
当 $\rho=|z|\to0$，$|\Pi|\ge \frac13\rho^{-3}-\rho^{-1}$，而 $|X_3|\le\rho^{-2}$，相除趋零。端的最大极阶是 $b=4$，由定理 10.2 得覆盖重数 $3$；显式公式的首项也绕三圈。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** $g^2\eta=(2z+c z^3)\,\mathrm dz$ 全纯，$g\eta=(2z^{-1}+c z)\,\mathrm dz$ 的留数为实数 $2$。水平两分量的留数分别为 $c/2,ic/2$，实部周期同时为零要求这两个数均为实，即 $c=0$。在这一情形 $\eta$ 为三阶极点，$g$ 在零点无极点，故 $b=3$、覆盖重数 $2$，定理 10.3 排除端的嵌入性。第三坐标虽能单值积分，却不能单独判定整体浸入的单值性或嵌入性。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 因 $F,G$ 局部全纯且 $F'=h,\ G'=g^2h$，有
$$
\Pi_z=-\frac{g^2 h}{2},\qquad
\Pi_{\overline z}=\frac{\overline h}{2}.
$$
因此 $\det D\Pi=\frac14(|g|^4-1)|h|^2$。在 $g$ 有限的浸入点，$h\ne0$，故恰在 $|g|=1$ 时投影退化；在 $|g|<1$ 时行列式为负，反转由 $(x,y)$ 给定的局部定向。在 $g$ 有极点的浸入点，要用延拓后的两条微分计算：$h$ 消失而 $g^2h$ 有非零极限，所以行列式为正，并不退化。这与几何条件「法线在投影平面内时才退化」一致。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 令 $\delta(t)=h(t+2\pi)-h(t)$。周期条件给 $\delta(t+2\pi)=-\delta(t)$。若 $\delta(0)=0$ 已给出一对；否则 $\delta(0)$ 与 $\delta(2\pi)$ 异号，中值定理给某个 $t$ 使 $\delta(t)=0$。这里两参数点有同一圆周投影，走完一圈它们互相交换。若用高度把两片分开又想保持高度不相等，交换会迫使高度差变号，无法绕开相等的时刻。对应定理 10.3 中用连续性禁止高度顺序互换的步骤。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 这时 $\eta$ 的原函数为 $-2/z$，$g^2\eta=2z^2\,\mathrm dz$ 的原函数为 $2z^3/3$，故
$$
\Pi(z)=-\overline z^{-1}-z^3/3,\qquad
X_3(z)=2\operatorname{Re}z
$$
（忽略平移）。三个分量微分都没有留数，所以端通量为零。水平首项模为 $|z|^{-1}$，远处有 $|z|=O(R^{-1})$，故 $X_3=O(R^{-1})$。又 $b=2$ 给远处单片图；高度虽然不是恒定函数，却趋近一张固定的平面，所以它是平面端。平面端要求渐近平面，并不要求实为平面的一部分。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** $\eta$ 和 $g^2\eta=A\,\mathrm dz$ 均无留数，竖直微分 $g\eta=A z^{-1}\,\mathrm dz$ 的留数为 $A$。绕零点逆时针一圈的实部周期是 $\operatorname{Re}(2\pi i A)=-2\pi\operatorname{Im}A$，所以单值当且仅当 $A$ 是实数。若 $A=1+i$，高度一圈变化 $-2\pi$。坐标换成 $w=e^{i\theta}z$ 后，$g=e^{-i\theta}w$、$\eta=Ae^{i\theta}w^{-2}\,\mathrm dw$，乘积仍是 $A w^{-1}\,\mathrm dw$，留数和周期都不变。因此旋转参数不能修正这个真实的单值性障碍。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 两个方向的切向量为
$$
X_u=(a\sinh u\cos v,\ a\sinh u\sin v,\ a),\quad
X_v=(-a\cosh u\sin v,\ a\cosh u\cos v,\ 0).
$$
它们正交，长度均为 $a\cosh u$。沿正 $v$ 方向行进，右侧余法向是 $X_u/(a\cosh u)$，弧长元为 $a\cosh u\,dv$，所以
$$
\mathcal F=\int_0^{2\pi}X_u\,dv=2\pi a e_3.
$$
在 $z=e^{u+iv}$ 中，增大 $v$ 是绕零点逆时针，右余法向为增大 $u$，也就是指向更大半径。$X_3=au$ 对应 $a\,\mathrm dz/z$，留数为 $a$，故 (11.7) 给相同的正向通量。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 由 (11.8)，第三个端的 $\mathcal F_3/(2\pi)$ 必为 $-2e_1-3e_3$，非零。因此它不是平面端，而必须是悬链面型端；其极限切平面的法线与这个向量平行。旋转到该端的水平坐标后，$\mathcal F_3/(2\pi)=\beta e_3$，所以 $\lvert\beta\rvert=\sqrt{2^2+3^2}=\sqrt{13}$。高度中 $\log R$ 的系数为 $-\beta$，其绝对值也是 $\sqrt{13}$。这些只是在假设曲面存在时必须满足的条件；没有构造匹配的全局极小浸入，也未解完其余闭路的实部周期。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 有 $g^2\eta=2z^3\,\mathrm dz$、$g\eta=2\,\mathrm dz$、$\eta=2z^{-3}\,\mathrm dz$，三份微分都无留数，所以单值，且通量为零。直接积分给
$$
\Pi(z)=-\frac12\,\overline z^{-2}-\frac14 z^4,\qquad
X_3(z)=2\operatorname{Re}z
$$
（忽略平移）。高度趋零，却有 $b=3$，故远处水平覆盖是两片而不是一片；由定理 10.3，此端不嵌入。通量只读微分的负一次系数，并不限制决定覆盖重数的最高极阶，因而单独不能保证远处是一张图。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 若 $R\le d$，球内与平面不交，或仅在闭球上相切而面积为零。若 $R>d$，垂足是截面圆心，由直角三角形，截面半径为 $\sqrt{R^2-d^2}$，故面积为 $\pi(R^2-d^2)$。球心在平面上时，面积为 $\pi R^2$，而 (12.1) 的上界是 $2\pi R^2$，两者之比为 $2$（上界比实际值）。通量证明只用了球面上的法向内积绝对值至多 $1$，没有把半球上各点的不同入射角加起来，所以不要求这一上界被平面取得。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 取 $\psi$ 光滑，在 $s\le0$ 为 $1$、$s\ge1$ 为零，令 $\eta_R=\psi((r-R)/R)$。如同正文，靠近可能不光滑的距离中心处它恒为 $1$，而其支撑因固有性紧。梯度被 $\|\psi'\|_\infty/R$ 控制，且只在 $R<r<2R$ 可能非零。因此
$$
\int|\nabla\eta_R|^2\le \frac{\|\psi'\|_\infty^2}{R^2}\,C(2R)^{2-\alpha}
=C2^{2-\alpha}\|\psi'\|_\infty^2 R^{-\alpha}\longrightarrow0 .
$$
面积比二次少一个正幂次，这个幂次已胜过截断所消耗的平方梯度，不必额外分摊到 $\log R$ 个尺度。这里 $\alpha>0$ 若改为零，所得只是一份有界、未必趋零的估计。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 在半径 $a$ 的圆柱上，参数 $(\theta,z)$ 的度量为 $a^2\mathrm d\theta^2+\mathrm dz^2$，Laplace 为 $a^{-2}\partial_{\theta\theta}+\partial_{zz}$，所以 $\Delta z=0$。梯度长度恒为 $1$，故从 $-L$ 到 $L$ 的能量正是柱段面积 $4\pi aL$。这是在正、负两侧都不受界的调和函数。不能给它加一个全局常数就成为正函数，也不能对它取负后再补常数令其正；因此不满足推论从一侧有界转换为正超调和的所需条件。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 固定半径 $R$，$|X|^2=a^2(\cosh^2s+s^2)$。因此若 $R<a$ 球内为空；若 $R\ge a$，球内逆像落在 $|s|\le S=\operatorname{arcosh}(R/a)$ 的闭环带，且逆像本身闭，故紧。任何环境紧集含在这种球中，所以浸入固有。参数面积元为 $a^2\cosh^2s\,\mathrm ds\,\mathrm d\theta$，所以球内面积至多
$$
2\pi a^2\int_{-S}^{S}\cosh^2s\,\mathrm ds
=2\pi a^2(S+\sinh S\cosh S).
$$
因 $S\le\sinh S\le\cosh S$ 且 $1+\cosh S\le2\cosh S$，上式至多 $4\pi a^2\cosh^2 S=4\pi R^2$。这里仅用参数范围的外包络，所以不需先解实际球面与悬链面的相交方程。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 这个浸入不是固有的：环境中的闭单位球是紧的，其逆像却是整个开单位圆盘，在曲面的自身拓扑中不紧。圆盘作为开流形无边界，但原来的单位圆边缘在缺失的极限处，并不能被当成曲面内部的紧点。对 $R>1$，正文的径向截断在整个圆盘上都等于 $1$，支撑就是整个开圆盘，仍不紧。因此它不能作为分部积分所需的紧支撑测试函数；若强行积分，便会遗漏接近缺失边缘时的边界项。这说明只看球内面积上界不够。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 记 $w=\langle N,v\rangle\ge0$。若 $w$ 不恒为零，(13.1) 给 $\Delta w=-|A|^2w\le0$。取任意 $\varepsilon>0$，$w+\varepsilon$ 为处处正的超调和函数；由二次增长的 Liouville 结论，它恒定，故 $w$ 是正的常数。回代方程得 $|A|^2w=0$，即 $A=0$。若 $w\equiv0$，则恒定向量 $v$ 处处切于曲面且不为零。对任意切向 $Y$，$D_Y v=0$ 的法分量是 $\langle S Y,v\rangle=0$；形算子自伴，故 $S v=0$。在二维切平面内，另一个特征值由极小性 $\operatorname{tr}S=0$ 也为零，仍得 $A=0$。两种情形均可按定理 13.3 的末尾，从法向恒定及固有性推出像为整张平面。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 有 $X_s=(a\sinh s\cos\theta,a\sinh s\sin\theta,a)$、$X_\theta=(-a\cosh s\sin\theta,a\cosh s\cos\theta,0)$。按 $X_s\times X_\theta$ 的方向归一化，得
$$
N=(-\operatorname{sech}s\cos\theta,-\operatorname{sech}s\sin\theta,\tanh s).
$$
竖直分量 $\tanh s$ 在颈圈处为零，在上下两端异号；整体反转法向也不能让它处处为正。引理 13.1 不要求同号，所以它确是 Jacobi 函数，但命题 13.2 用 $\log w$，需要整张曲面上的一个正函数，不能越过零点或仅取其中一个端。两个半部各有正分量不等于全曲面稳定。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 用上一章练习 12.2 的紧支撑截断，$\eta_R=1$ 在 $r\le R$，且能量 $\le C'R^{-\alpha}$。代入 (13.2) 得
$$
\int_{\{r\le R\}}|A|^2\,\mathrm dA
\le \int\eta_R^2|A|^2\le C'R^{-\alpha}\longrightarrow0 .
$$
所以曲面处处平坦，若有多个连通分支则每个分支都平坦；以任一非空分支为例，固有性和无边界性仍成立，像是整张平面。一个从平面某固定点或环境中任意固定中心量得的大球截面，面积为 $\pi(R^2-d^2)$，其中 $d$ 是球心到平面的固定距离；它不可能由 $CR^{2-\alpha}$ 控制。故在这些稳定性、无边界与固有性要求下，根本不存在非空的低于二次面积增长的极小曲面。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 若该方向是 $v$，位置读数 $\langle X,v\rangle$ 在极小浸入上调和（$\Delta_\Sigma X=0$）。题设保证它上下有界，便可用推论 12.3；事实上只一侧有界也足够。该函数常数，像落在相应平面内，固有局部微分同胚的开闭论证给全平面。若只知道法向读数 $\langle N,v\rangle$ 有界，这没有强制性，因为单位法向本来就使它总有 $|\langle N,v\rangle|\le|v|$，而它满足的是含势项 $|A|^2$ 的 Jacobi 方程，不是普通调和方程。练习 13.2 所问悬链面分量即有界而不恒定。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 第七章的约定给 $N_1+iN_2=2g/(1+|g|^2)$，$1+N_3=2|g|^2/(1+|g|^2)$，因而
$$
G=\frac{g}{|g|^2}=\overline{\frac1g}.
$$
向上法向使 $N_3>0$，所以 $g$ 若有限则 $|g|>1$；它若为 $\infty$，则 $1/g$ 延拓为零。故 $G$ 是反全纯的全局复函数，且 $|G|^2=(1-N_3)/(1+N_3)<1$。其两个实分量在任一共形坐标都调和；曲面 Laplace 与平面 Laplace 在共形图中只差正的因子。因此推论 12.3 使两个分量都常数，$G$ 常数；这个立体投影在上半球单射，故 $N$ 常定。由图像的正常量或定理 13.3 的末尾，$f$ 于是仿射。面积增长和截断回收的是调和函数的一侧有界性，未假设全曲面的共形型已知。

</div>

## 第十四章

[返回本章习题](14_euclidean_area_monotonicity_and_density.md#习题)

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 以球心在平面上的正射影为极坐标中心，令平面内半径为 $s$，则 $r^2=h^2+s^2$、$|Z^\perp|^2=h^2$。两球截出的圆环半径为 $s_0=\sqrt{\rho^2-h^2}$、$s_1=\sqrt{R^2-h^2}$，故
$$
\int_{s_0}^{s_1}\frac{2\pi h^2 s}{(h^2+s^2)^2}\,ds
=\pi h^2\left(\frac1{\rho^2}-\frac1{R^2}\right).
$$
另一方面，$A_a(R)/R^2=\pi(1-h^2/R^2)$，所以面积比的差恰是同一个值。面积比本身不是常数，因为球心偏离平面时径向向量总有法向分量。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 在原点处两张平面各截出面积 $\pi R^2$ 的圆盘，所以原点密度是 $2$。若中心 $b$ 只在第一张平面上，它到第二张的距离 $h>0$，小于 $h$ 的球不碰第二张，密度为 $1$。当 $R>h$ 时，第二张贡献 $\pi(R^2-h^2)$，所以以 $b$ 为心的归一化总面积 $2-h^2/R^2$ 也趋于 $2$。两张平面交在一条线，其二维面积为零；从参数域计数时，每张面按各自的诱导面积计算，交线上的双原像也不因此造成额外二维面积。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 在 $u=\pm L$ 处，$|X|^2=a^2(\cosh^2L+L^2)$，且右边随 $L\ge0$ 严格增加。若 $R>a$，小于 $R$ 的部分对应 $|u|<L$，由面积元 $a^2\cosh^2u\,du\,d\theta$ 得
$$
A_0(R)=2\pi a^2\int_{-L}^{L}\cosh^2 u\,du
=2\pi a^2\bigl(L+\sinh L\cosh L\bigr).
$$
故 $A_0(R)/(\pi R^2)=2(L+\sinh L\cosh L)/(\cosh^2L+L^2)$。除以 $\cosh^2L$，由 $L^2/\cosh^2 L\to0$ 与 $\tanh L\to1$ 得无穷远密度 $2$。小于腰半径 $a$ 的球完全不碰曲面，所以原点小球密度为零；换成曲面上的中心，小球密度是 $1$，仍与大球不同。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 任取像内一点 $b$，令 $d=|b-a|$。对 $R>d$，半径为 $R-d$ 的 $b$ 中心球包含于半径为 $R$ 的 $a$ 中心球，所以
$$
A_a(R)\ge A_b(R-d)\ge\pi(R-d)^2 .
$$
第二个不等式由命题 14.3 与单调性得到，无边界使该下界适用于任意有限半径。两端除以 $R^2$，下界趋于 $\pi$，而给定上界趋于零，矛盾。故对非空固有极小曲面，任何中心都不可能有严格次二次的全局增长。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 令 $a'=\lambda Qa+b$。环境变换把以 $a$ 为心半径 $r$ 的球送到以 $a'$ 为心半径 $\lambda r$ 的球，并把诱导面积乘 $\lambda^2$。所以
$$
A_{a'}^{Y}(R)=\lambda^2 A_a^X(R/\lambda),
\qquad
\frac{A_{a'}^{Y}(R)}{\pi R^2}=\frac{A_a^X(R/\lambda)}{\pi(R/\lambda)^2}.
$$
小尺度与大尺度密度都在相应中心保持。若已知某个不在像内的中心有无穷远密度 $1$，先用半径加减两中心距离的比较，将中心换到像上而不改大尺度密度，再用推论 14.4 得到一张单片平面。不在像内只会改小球密度，不影响这里的大尺度论证。

</div>

## 第十五章

[返回本章习题](15_free_boundary_catenoid_and_steklov_modes.md#习题)

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 在单位圆盘极坐标 $(r,\theta)$ 上，零角频率的调和径向部分形为 $A+B\log r$，原点光滑故只能留常数。在模式 $k\ge1$，径向方程 $r^2f''+rf'-k^2f=0$ 给 $r^k,r^{-k}$ 两解，原点光滑只留下 $r^k$。边缘 $r=1$ 的外导数是 $\partial_r$，故该模式本征值是 $k$，可配正弦与余弦各一个。Fourier 完备性给全体，零本征值为单重，所有正整数本征值为二重。圆盘的两个非零坐标 $r\cos\theta,r\sin\theta$ 对应最低正本征值 $1$，第三坐标为零；面积为 $\pi$，周长 $2\pi$，两个非零坐标在边界圆上均值都为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 圆盘半径 $s=\sqrt{1-h^2}<1$。边界在 $(s\cos\theta,s\sin\theta,h)$，曲面外余法向是 $(\cos\theta,\sin\theta,0)$。它与球面径向并不一致，因为径向有非零第三分量，故不满足 (15.1)。面积与边界长分别为 $\pi s^2$ 和 $2\pi s$，其比为 $s/2<1/2$。此处径向函数 $|X|^2/2$ 的外余法向导数为 $s$ 而不是 $1$，所以散度定理实际给 $2\,\operatorname{area}=s\,\operatorname{length}$，与两个直接公式一致，未反驳自由边界情形。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 由 (15.4)，
$$
\operatorname{area}
=2\pi a^2\int_{-L}^{L}\cosh^2 u\,du
=2\pi a^2(L+\sinh L\cosh L).
$$
由 (15.5) 有 $L\sinh L=\cosh L$，所以 $L+\sinh L\cosh L=L\cosh^2 L$，再由 $a\cosh L=1/L$ 得面积为 $2\pi/L$。两个边界圆的半径都是 $a\cosh L=1/L$，周长总和为 $4\pi/L$，恰为面积的二倍。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** $\tanh L<1$ 给 $L>1$。而 $e^3>5$ 使 $\tanh(3/2)>2/3$，于是 $(3/2)\tanh(3/2)>1$；按 $s\tanh s$ 严格递增，$L<3/2$。由 (15.7)，一次奇模式为 $L\coth L=L^2$。对 $k\ge2$，奇模式大于 $kL\ge2L>L^2$。偶模式在 $k\ge2$ 的最小值为 $2L\tanh(2L)$，利用 $\tanh L=1/L$，
$$
2L\tanh(2L)=\frac{4L^2}{L^2+1}>L^2 ,
$$
因为 $L^2<9/4<3$。零频与一次偶模式不产生大于 $1$ 的值，故 $L^2$ 是下一本征值且只来自一次奇模式 $\sinh(u)\cos\theta,\sinh(u)\sin\theta$，重数为二。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 球半径为 $R$ 时 (15.1) 改为 $dX(\nu)=X/R$。对 $f=|X|^2/2$，仍有 $\Delta_\Sigma f=2$，但 $\partial_\nu f=\langle X,X/R\rangle=R$，所以 $2\,\operatorname{area}=R\,\operatorname{length}$。坐标仍调和且 $\partial_\nu X=X/R$；积分调和方程得 $(1/R)\int_{\partial\Sigma}X=0$，故边界均值仍为零。缩放临界悬链面使度量乘 $R^2$，Laplace 算子乘 $R^{-2}$，外单位余法向微分乘 $R^{-1}$，因此所有 Steklov 本征值同乘 $R^{-1}$，最低正值为 $1/R$。面积长度公式中的 $R$ 来自平方距离沿单位余法向的导数，不是额外给长度带的归一化因子。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 写 $A=b_{ss}=-b_{tt}$、$B=b_{st}$，则 $Q_z=(A-iB)/2$。代入第二基本形式，方向 $V_\varphi$ 上的法曲率为
$$
\frac{A\cos(2\varphi)+B\sin(2\varphi)}{\lambda^2}
=\frac{2}{\lambda^2}\operatorname{Re}\bigl(e^{2i\varphi}Q_z\bigr).
$$
若 $Q_z\ne0$，模长的极限是 $2|Q_z|/\lambda^2$，当 $2\varphi+\arg Q_z\equiv0\pmod{2\pi}$ 时取正主曲率，等于 $\pi$ 模 $2\pi$ 时取负主曲率。两个无向主方向相差 $\pi/2$，对应第二基本形式相对于第一基本形式的两个特征方向。若 $Q_z=0$，整个第二基本形式为零，两条主曲率都为零，每个方向都可作主方向，辐角本身也不再有定义。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 对 $|w|=1$，有 $w-a=w(1-a\bar w)$，故 $|z|=1$。链式法则给
$$
w^2Q_w=\left(\frac{w\psi'(w)}{\psi(w)}\right)^2 z^2Q_z,\qquad
\frac{w\psi'(w)}{\psi(w)}
=\frac{1-|a|^2}{|1-\bar a w|^2}>0 .
$$
第二式使用 $\psi'(w)=(1-|a|^2)/(1-\bar a w)^2$ 和 $1-a\bar w=\overline{1-\bar a w}$。因此边界上只乘了正实数，保留实值性。这个比值写法不应在 $\psi(w)=0$ 处使用；原函数 $w^2Q_w$ 在整个参数盘内全纯。特别地 $\psi$ 与 $\psi'$ 在 $w=0$ 正则，$Q_w(0)$ 有限，无论旧坐标 $z=\psi(0)$ 是什么，因子 $w^2$ 都使新函数在中心为零。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 取
$$
N=(-\cos\theta/\cosh u,-\sin\theta/\cosh u,\tanh u),
$$
即 $X_u\times X_\theta$ 的单位化。由
$X_{uu}=a(\cosh u\cos\theta,\cosh u\sin\theta,0)$、
$X_{\theta\theta}=-X_{uu}$、
$X_{u\theta}=a(-\sinh u\sin\theta,\sinh u\cos\theta,0)$，
得到 $b_{uu}=-a$、$b_{\theta\theta}=a$、$b_{u\theta}=0$，所以 $Q_w=-a/2$。在环域坐标 $z=e^w$，对每个局部对数有 $dw/dz=1/z$，故 $Q_z=-a/(2z^2)$；不同对数支路相差固定的 $2\pi i$，并不改变答案。两条边上的 $z^2Q_z$ 都等于同一个非零实数。在这种参数域里没有要求它在原点延拓，便不会与第十六章圆盘的零点论证冲突。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 约定 $b(T,V)=-\langle D_TN,V\rangle$，与正文从二阶导数取法向的符号相同。沿边界 $n$ 是曲面余法向，因而 $\langle N,n\rangle=0$。对该等式沿 $T$ 微分，得到 $b(T,n)=\langle N,D_Tn\rangle$。在单位圆柱上以 $e_\theta,e_z$ 表示周向、轴向的单位向量；圆柱径向单位法向满足 $D_{e_\theta}n=e_\theta$、$D_{e_z}n=0$。在某边界点取 $T=(e_\theta+e_z)/\sqrt2$，$N=(-e_\theta+e_z)/\sqrt2$，使曲面切平面由 $T,n$ 张成，则
$$
\langle N,D_Tn\rangle=\left\langle N,\frac{e_\theta}{\sqrt2}\right\rangle=-\tfrac12 .
$$
这只是一个正交切平面和方向的局部计算，不宣称已构造出有这种边界的全局极小曲面。它说明球面证明中用的是球面的 $D_Tn=T$，不能只保留“正交”两个字。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 复导数 $m z^{m-1}$ 只在 $0$ 消失，故除圆心外都是共形浸入，三个坐标调和。边界上 $X_r=mX$、$|X_r|=m$，所以外单位余法向的像为 $X$，确实满足自由边界。参数面积元是 $|m z^{m-1}|^2$ 乘平面面积元，故面积为 $2\pi m^2\int_0^1r^{2m-1}\,dr=m\pi$；边界角速度模长为 $m$，参数边界长为 $2m\pi$。像集的面积只计算一张圆盘，为 $\pi$；非零像点有 $m$ 个原像，参数面积于是按 $m$ 层累计。此映射在中心失去浸入性，定理 16.3 的假设不允许把它当成无分支的参数例子。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 在单位球面上 $\langle x-y,x\rangle/|x-y|^2=1/2$，故径向分量是 $a-b/2$，恰在 $b=2a$ 时为零。记 $v=x-y$、$\rho=|v|$，将导数沿 $m$ 条正交切向量取迹，得到
$$
m a-b\left(\frac{m}{\rho^2}-2\frac{|v^\top|^2}{\rho^4}\right)
=m a-b\frac{m-2}{\rho^2}-2b\frac{|v^\perp|^2}{\rho^4}.
$$
若保持二次分母，在距离约 $\epsilon$ 的坐标小半球上场为 $O(\epsilon^{-1})$，而这条新边界的 $(m-1)$ 维面积为 $O(\epsilon^{m-1})$。因此总通量只有 $O(\epsilon^{m-2})$，当 $m>2$ 趋于零；无从像二维那样留下正的下界常数。简单地改成 $m$ 次分母则球面上的第二项径向分量正比于 $\rho^{2-m}$，不能再由一个固定的 $a$ 抵消。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 写 $x=y+\epsilon w$，其中 $w$ 是赤道平面内的单位向量。以 $-y$ 为零角，记 $y\cdot w=-\cos\alpha$；条件 $|x|\le1$ 等价于 $\cos\alpha\ge\epsilon/2$。所以新弧的参数区间为 $[-\beta,\beta]$，$\beta=\arccos(\epsilon/2)$，且外余法向为 $-w$。代入 (17.1) 得
$$
\langle W_y,-w\rangle=\epsilon^{-1}+\tfrac12(\cos\alpha-\epsilon),
\qquad
d\ell=\epsilon\,d\alpha.
$$
因此内弧通量为 $2\beta(1-\epsilon^2/2)+\epsilon\sin\beta$，令 $\epsilon\downarrow0$ 即得 $\pi$。弧不是精确的半圆，但它的方向角长度趋于 $\pi$；两种截去小块的方式有同一个极限。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 取 $W_y^{(R)}(x)=x/2-R^2(x-y)/|x-y|^2$。在 $|x|=R$ 的球面上仍有 $\langle x-y,x\rangle=|x-y|^2/2$，故该场和外余法向 $x/R$ 正交。把 $x,y$ 都除以 $R$，切平面方向不变，面积元缩为 $dA/R^2$；(17.3) 由此变成
$$
\operatorname{area}(\Sigma)-\pi R^2
=2 R^2\int_\Sigma\frac{|(x-y)^{\perp_x}|^2}{|x-y|^4}\,dA(x).
$$
右边非负给面积下界 $\pi R^2$。对场 $x/2$，切向迹为一，边界通量密度为 $\langle x/2,x/R\rangle=R/2$，故 $\operatorname{area}(\Sigma)=R\operatorname{length}(\partial\Sigma)/2$，下界为 $2\pi R$。等号缩放回单位球就是定理 17.2 的赤道盘情形。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 记 $A=\operatorname{area}(\Sigma)$，令 $d\mu(y)=d\ell(y)/\operatorname{length}(\partial\Sigma)$ 为边界上的概率测度。用非负性和 Tonelli 定理交换两个积分，且 $|x-y|^4\le16$，得到
$$
\frac{A-\pi}{2}
\ge\frac1{16}\int_\Sigma\int_{\partial\Sigma}|(x-y)^{\perp_x}|^2\,d\mu(y)\,dA(x).
$$
对每个固定内部 $x$，法向投影是固定的线性算子。将平方展开后，交叉项因 $\int y\,d\mu(y)=0$ 而消失；内层变成 $|x^{\perp_x}|^2+\int |y^{\perp_x}|^2\,d\mu(y)$，不小于第一项。移项即得所求系数八。这个结论控制的是径向向量的法向分量的积分，而不是不加条件的逐点距离估计。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 在紧的参数曲面上，浸入在每个点附近局部嵌入，故同一像点的原像离散；它又是紧空间中的闭集，所以必有限。内部在开球内意味着 $y$ 的全部原像都在参数边界。分别从这 $k$ 个点取互不相交的边界半圆坐标图，各挖掉一个半圆。对剩余的参数曲面按诱导度量用散度定理，原边界零通量，每条新弧的极限通量均为 $\pi$。正交投影取各参数点对应的切平面，于是
$$
\operatorname{area}(\Sigma)-k\pi
=2\int_\Sigma\frac{|(X(p)-y)^{\perp_p}|^2}{|X(p)-y|^4}\,dA(p)\ge0 .
$$
这里右端及面积都在参数域上积分。多个原像的小邻域即使映到同一块曲面，仍有各自的边界项。例如把临界悬链面的角参数换成 $k\theta$ 构成无分支的 $k$ 层覆盖，像集没有变大，但参数面积与边界原像数都乘以 $k$；若只取像集面积就不会保留这样的计数。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 赤道是穿原点的一个 $n$ 维线性子空间与单位球面的交，因此沿正半径展开恰给这个子空间。截口在球面内全测地，所有 $\kappa_i=0$，加上径向零曲率，锥的第二基本形式为零。半径 $R$ 内面积为 $\omega_n R^n$，密度为一。当 $n=2$ 时，任意闭光滑极小截口都是球面测地线，其每支在某一条大圆上；紧且无边界使它沿该圆完整绕合。嵌入性不容许两支大圆相交，故必是一个赤道。非平面的曲面锥若想在三维空间中驻定，不能满足这里的光滑嵌入截口假设。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 极小条件给 $a=1/\sqrt3,\ b=\sqrt{2/3}$。截口的第一因子是一维，给主曲率 $-\sqrt2$ 一份；第二因子二维，给 $1/\sqrt2$ 两份。锥在距顶点 $r$ 处加一个径向零曲率，其余除以 $r$，所以曲率表为 $0,-\sqrt2/r,1/(\sqrt2r),1/(\sqrt2r)$。它们的和为零，平方和是 $2/r^2+2\cdot(1/(2r^2))=3/r^2$，与四维锥的一般乘积结果 $(n-1)/r^2$ 一致。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 两个圆的半径均为 $1/\sqrt2$，每个周长为 $\sqrt2\pi$，乘积诱导度量是直积，所以截口面积为 $2\pi^2$。锥的维数为三、环境是四维；（18.2）给球内三维面积 $2\pi^2R^3/3$。用同维数单位球的体积 $\omega_3=4\pi/3$ 归一化，得到顶点密度 $\pi/2$。也可直接拿截口面积除以 $S^2$ 面积 $4\pi$；分母不是四维环境球的体积。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 所给 $N$ 的长度为一，且与 $\theta$ 和 $\theta'$ 都正交。直接微分有 $N'=(b/a)\theta'$，所以按形算子 $-dN$ 的约定，球面曲率为 $-b/a$。去心锥的两主曲率为 $0$ 与 $-b/(ar)$，按取二者平均的定义，平均曲率为 $-b/(2ar)$。因 $a<1$，有 $b\ne0$，所以非零。沿母线为直线只贡献其中一个零主曲率，不能让余下的弯曲相消。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 令 $P$ 为所假设光滑锥在原点的切平面。每个 $\theta\in\Gamma$ 都是曲线 $r\mapsto r\theta$ 在 $r=0^+$ 的速度，故 $\theta\in P$。于是 $\Gamma$ 作为紧嵌入的 $(n-1)$ 维子流形包含于单位球 $P\cap S^n$ 内。二者维数相同，包含映射局部可逆，故 $\Gamma$ 在该球中既开又闭；既非空且 $n\ge2$ 时该球连通，所以就是整个 $P\cap S^n$。沿正半径取锥得到整个 $P$。因此任何非平面锥在顶点都不具普通的光滑嵌入结构，而不仅是用坐标 $r=0$ 写得不好。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** $n=4$ 时 $\beta_n=1$，令 $u(r)=r^{-1}v(\log r)$，则
$$
\int |u'|^2r^3\,dr=\int_{\mathbb R}|v'|^2\,ds+\int_{\mathbb R}|v|^2\,ds,\quad
\int|u|^2r\,dr=\int_{\mathbb R}|v|^2\,ds .
$$
固定非零紧支撑 $\chi$，置 $v_T(s)=\chi(s/T)$，则两个径向积分之比为 $1+T^{-2}\int|\chi'|^2/\int|\chi|^2$，趋向一。$u(r)=r^{-1}$ 对应 $v$ 常数一，它不是紧支撑，且 $\int |u|^2r\,dr=\int_0^\infty dr/r$ 发散，因而没有在所用测试空间取到等号。任意非零紧支撑 $v$ 的导数平方积分严格为正。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 赤道的球面第二基本形式为零，角向比值不小于零，并由常函数取零，故 $\lambda_\Gamma=0$。于是（19.4）成立。$n=2$ 时锐阈值确为等号，但平面锥的原二阶型就是 $\int|\nabla f|^2$。若其为零，光滑函数 $f$ 在连通的去心平面为常数，而紧支撑使此常数只能为零。故「锐阈值恰等号」是说存在比值趋于该值的测试序列，不承诺在测试空间有非零的等号函数。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 对 $S^2\times S^3$ 极小截口，$n=2+3+1=6$，有 $\lambda_\Gamma=-5$；而 $(n-2)^2/4=4$，和为 $-1$，去心锥不稳定并由定理有无穷多个独立负方向。对 $S^3\times S^3$，$n=7$，$\lambda_\Gamma=-6$、Hardy 常数为 $25/4$，和为 $1/4$，故稳定。区别既不是「是否沿每根母线弯曲」也不是截口是否极小，而是径向梯度的最小代价能否抵住角向负项。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 作 $f=r^{-\beta_n}v(s,\theta)$，$s=\log r$。式（19.3）给径向部分在 $\int|\partial_s v|^2$ 外多 $\beta_n^2\int|v|^2$，角向部分在 $s$ 中权恰为一。区间长度为 $L$，Dirichlet Poincaré 不等式给 $\int|\partial_s v|^2\ge\pi^2/L^2\int|v|^2$；再每个 $s$ 使用 $\lambda_\Gamma$ 界，所以所给和非负时 $Q_C\ge0$。若和为负，先取角函数使其比值逼近 $\lambda_\Gamma$；在径向取首个正弦模态 $\sin(\pi(s-\log R_0)/L)$，其比值等于 $\pi^2/L^2$。它在端点消失但不在端点邻域恒零，可以乘光滑截断逼近：在长度 $\epsilon$ 的端点层内，正弦为 $O(\epsilon)$，截断导数为 $O(1/\epsilon)$，所添导数误差的平方积分为 $O(\epsilon)$。因此可以用光滑内支撑径向函数将该比值逼近到仍使总二阶型为负，给出必要性。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 截口维数二，锥维数 $n=3$，角向下界为 $-2$，Hardy 常数为 $1/4$，相加是 $-7/4$。局部环带再加正项 $\pi^2/L^2$，恰当且仅当 $L\le2\pi/\sqrt7$ 时非负。所以最大比例是 $\exp(2\pi/\sqrt7)$，等号也满足非负。完整去心锥可让 $L$ 无限大；此时径向的额外 Dirichlet 项可以趋零，而原来的和仍负。因此环带足够短时的稳定，与整体存在长尺度负扰动没有矛盾。

</div>


## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 取常量法向幅度 $f=1$。它的梯度为零，而边缘非空，故
$$
Q(1)=-\int_\Sigma |A|^2\,dA-\frac{\operatorname{length}(\partial\Sigma)}R<0.
$$
因此常量所张成的一维空间即为负定。边缘处 $N$ 切于球面，速度可以由沿球面移动的真实路径实现；但是若把边缘固定，初速度必须在边缘为零，$f=1$ 不符合那个约束。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** $f$ 是调和函数，在边缘 $\partial_\nu f=(k/R)\cos(k\theta)$。由（20.2）及 $d\ell=R\,d\theta$，
$$
Q(f)=\frac{k-1}R\int_{\partial\Sigma} f^2\,d\ell
=(k-1)\int_0^{2\pi}\cos^2(k\theta)\,d\theta=\pi(k-1).
$$
当 $k=1$ 时，内方程和 Robin 边界条件都满足，所以对任意测试 $g$，式（20.2）的两项都为零。这才表明 $f$ 在双线性型的核中，比 $Q(f)=0$ 强。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 用原圆盘的笛卡尔参数 $(x,y)$ 写
$$
X_\tau(x,y)=\left(\sqrt{1-\tau^2/R^2}\,x,\sqrt{1-\tau^2/R^2}\,y,\tau\right).
$$
当 $x^2+y^2=R^2$ 时，像的范数始终为 $R$，内部也留在球内。初始导数是竖直单位向量，所以 $f=1$。其面积精确为 $\pi(R^2-\tau^2)$，二阶导数 $-2\pi$。原盘上 $|A|^2=0$、$\nabla f=0$，而 $\operatorname{length}(\partial\Sigma)=2\pi R$，由（20.1）给 $-\operatorname{length}(\partial\Sigma)/R=-2\pi$，完全相同。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 沿单位边界切向 $\xi$ 微分 $\langle X,N\rangle=0$，因 $D_\xi X$ 切于曲面，得到 $\langle X,D_\xi N\rangle=0$。所以 $D_\xi N$ 的余法向分量为零；由第二基本形式对称，$D_\nu N$ 的边界切向分量也为零，故它与 $\nu$ 平行。球面切向性给 $\langle KX,\nu\rangle=\langle KX,X/R\rangle=0$。于是
$$
\partial_\nu f=\langle K\nu,N\rangle+\langle KX,D_\nu N\rangle
=\frac1R\langle KX,N\rangle,
$$
正是 Robin 条件。旋转族使平均曲率始终为零；剔除切向重参数的贡献后，正常速度因平均曲率线性化满足 Jacobi 方程。代入（20.2）得零方向；若旋转本来只沿曲面切向移动，就有 $f\equiv0$，不贡献零度。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 度量在缩放后乘 $a^2$，所以 $\|\nabla f\|^2$ 除以 $a^2$、面积元乘 $a^2$，梯度能量不变。主曲率分别除以 $a$，其平方和与面积相乘也不变。边缘长度元乘 $a$，而球半径从 $R$ 变成 $aR$，因此边缘积分的总系数同样没有变化。由这个参数对应，整个二次型和它的极化相同，指标与零度保持不变。若另外将法向速度的数值也乘 $a$，则二次型全乘 $a^2>0$，仍不改变符号或核。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** $u\tanh u$ 在正半轴严格增加且 $\tanh u<1$，故达一的点 $L$ 必大于一。由 $e^2>7$ 得 $\tanh1>3/4>1/\sqrt2$，故在 $\sqrt2$ 所乘已超过一，得到 $L<\sqrt2$。取 $\psi=\tanh u$，用 $\tanh L=1/L$ 可算
$$
\frac{\psi'(L)}{\psi(L)}-\frac1L
=\frac{1-\tanh^2L}{\tanh L}-\frac1L
=L-\frac2L<0.
$$
$\psi$ 在 $0$ 简单为零，确为奇块试探。令 $g=\psi$，式（21.2）的内部平方项为零，$\mathcal L_0\psi=0$，只剩负的边缘项，所以这是严格负方向。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 取 $\psi=\cosh u>0$，有 $\psi'(0)=0,\ \psi'(L)/\psi(L)=1/L$，式（21.2）不剩边缘项。因为 $\psi''=\psi$，
$$
\frac{\mathcal L_k\psi}{\psi}=k^2-1-2\operatorname{sech}^2u\ge k^2-3.
$$
因此保留这个积分项、去掉非负的内部平方，即得下界。这里的 $\psi$ 只是一条满足边界比值且有正内部剩余的试验函数，不需是任何本征值的解。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 选绕 $y$ 轴的无穷小转动 $(x,y,z)\mapsto(z,0,-x)$ 作为速度。代入悬链面参数，与 $N$ 点乘得到
$$
f=-a\big(u\operatorname{sech}u+\sinh u\big)\cos\theta.
$$
这恰是一次奇的 $\cos\theta$ 方向。绕 $x$ 轴同理给 $\sin\theta$ 方向（可能差一个整体符号，取决于定义的旋转正向）。绕对称轴的速度正比于 $X_\theta$，完全切于悬链面，故法向分量恒等于零，不能增加核的维数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 固定边缘时半区间都加 $g(L)=0$，并且（21.1）的边缘项消失。零频偶块用 $\psi=1-u\tanh u$，它在 $L$ 简单为零，与试探条件相合；（21.2）化为非负的平方积分，等号恰当 $g$ 为 $\psi$ 的倍数。零频奇块用 $\psi=\tanh u$；虽然它在自由边界型的 Robin 剩余为负，但现在 $g(L)=0$，该项为零，故仍非负。等号若成立需要 $g$ 为 $\psi$ 的倍数，而 $\psi(L)>0$，故奇块等号只允许零函数。所有更高频的固定边界型是在同奇偶的零频型上加 $k^2\int_0^L g^2\,du$，对非零试探严格正。总指标为零，唯一的 Dirichlet 核由 $1-u\tanh u$ 张成。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 取 $1,\ \tanh u,\ \operatorname{sech}u\cos\theta,\ \operatorname{sech}u\sin\theta$。第一份在零频偶块给 $-3/L$；第二份在零频奇块由正解恒等式给 $(L-2/L)\tanh^2L$；后两份各在一次偶块给 $-(2/L)\operatorname{sech}^2L$。这些是半区间的读数，变回整个曲面时每项只乘一个角周期积分和倍区间带来的正因子。四份位于不同的角向或奇偶块，交叉双线性项为零，故任何非零线性组合的 $Q$ 都是至少一项严格负的平方加权和，仍为负。

</div>

## 第二十二章

[返回第二十二章](22_capillary_first_variation_and_young_angle.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 把半径写成 $R+t$。面积 $4\pi(R+t)^2$ 的导数是 $8\pi R$，体积 $\tfrac43\pi(R+t)^3$ 的导数是 $4\pi R^2$。球面对称，$H$ 为常数；由 $f=1$ 与曲面上一阶面积公式，$4\pi R^2H=8\pi R$，所以 $H=2/R>0$。把一阶能量导数除以体积导数，得到 $\lambda=\gamma(8\pi R)/(4\pi R^2)=2\gamma/R>0$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 对应的 $\beta$ 是 $0,\,1/2,\,-1/2$。由 $\cos\theta=\beta$，接触角分别是 $\pi/2,\,\pi/3,\,2\pi/3$。当 $\beta>0$ 时，向外移动相同长度的湿区边缘，会有负的湿区能量导数 $-\gamma\beta v$。在一阶平衡，总接触项为零，所以自由面提供的 $\gamma\cos\theta v$ 必须为正。这要求 $\cos\theta>0$ 而不是小于零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 接触线钉住意味着 $v=0$，因而 (22.3) 的第二项对于所有允许变分恒为零，与 $\theta$ 的取值无关。仍可用支集在自由面内部的法向变分，连同内部的体积补偿，得到一个乘子 $\lambda$，满足 $\gamma H-\lambda=0$。钉住的材料边界可以承受接触线的力差；在这种变分问题里，角度随解的形状决定，不能再从 Young 方程先验指定。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 积分 $\int_\Omega z\,dx$ 的一阶导数为 $\int_{\partial\Omega} z X\cdot N_\Omega\,dA$，其中 $N_\Omega$ 是整个边界的外法向。湿区所在平面上 $z=0$ 且 $X$ 切于平面，剩下自由面的 $\int_M zf\,dA$。因此带乘子的一阶式内部项变成 $\int_M(\gamma H+\rho g z-\lambda)f\,dA$，由任意内部变分得
$$
\gamma H+\rho g z=\lambda .
$$
势能的变分没有接触线项。把内部方程代回后，还是由任意接触线速度 $v$ 推出 $\cos\theta=\beta$。重力改变了自由面的曲率分布，未在此理想模型中改变接触角方程。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 可取接触线速度 $v$ 在该小段非负、某处严格正，其他位置为零；它能平滑延拓，并可在内部补偿体积而不改变 $v$。因为 $H$ 为常数且 $\delta V=\int_M f\,dA=0$，面积的一阶内部贡献 $\gamma H\int_M f\,dA$ 为零。剩下的能量导数是 $\gamma\int_C(\cos\theta-\beta)v\,ds<0$。所以这种向外移动能在一阶降低总能量，原接触状态并不平衡。

</div>

## 第二十三章

[返回第二十三章](23_spherical_cap_energy_and_volume_scaling.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** $\beta=0$ 对应 $c=0$ 的半球，$P(0)=2$，所以 $R=(3V/(2\pi))^{1/3}$，湿区项的系数为零，$F_*=2\pi\gamma R^2$。又有 $dR/dV=R/(3V)$，直接微分得 $F_*'=(4\pi\gamma R^2)/(3V)=2\gamma/R$。它即半球的固定体积乘子，因为 $H=2/R$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 取 $c=\beta=1/2$，则 $P(c)=(1/2)^2(5/2)=5/8$，由 (23.1) 得
$$
R=\left(\frac{24V}{5\pi}\right)^{1/3},\qquad
h=\tfrac12 R,\qquad r_b=\tfrac{\sqrt3}{2}R.
$$
同体积的脱离球取 $R_s=(3V/(4\pi))^{1/3}$，其能量 $4\pi\gamma R_s^2=3\gamma V/R_s$。球冠能量等于 $3\gamma V/R$，二者之比为 $R_s/R=(P(1/2)/4)^{1/3}=(5/32)^{1/3}<1$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 固定 $\gamma,\beta$ 时 $R_*(V)$ 是 $V^{1/3}$ 的常数倍，故 $F_*(V)=3\gamma V/R_*(V)$ 是 $V^{2/3}$ 的常数倍。合并后的最优能量除以两个原能量之和等于 $2^{2/3}/2=2^{-1/3}<1$。这只说明两个给定形状族内的静态末态谁省能，不能预测液滴是否跨过相隔的干区、合并的时间，或钉扎能否阻碍合并。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 将 (23.4) 乘以 $r$ 然后从 $0$ 积分，中心正则性给 $ru'/\sqrt{1+u'^2}=-Hr^2/2$。取 $R=2/H$，便有 $u'(r_b)=-r_b/\sqrt{R^2-r_b^2}$。图形自由面的向上法线满足
$$
\cos\theta=N\cdot\mathbf e_z
=\frac1{\sqrt{1+u'(r_b)^2}}
=\frac{\sqrt{R^2-r_b^2}}{R}>0 .
$$
图形边缘的斜率有限就只可能是锐角；$r_b\uparrow R$ 时，斜率趋于负无穷，角趋于直角。钝角的球冠超过半球，接触附近的外法线竖直分量为负，整个自由面不可能仍是一张向上定向的图。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 最优值取 $c=-1+\delta$，有 $P(c)=4-3\delta^2+\delta^3$。于是
$$
R_*=\left(\frac{3V}{\pi(4-3\delta^2+\delta^3)}\right)^{1/3}\longrightarrow R_s,\quad
r_b=R_*\sqrt{2\delta-\delta^2}\sim \sqrt2R_s\delta^{1/2},\quad
h=R_*(2-\delta)\longrightarrow 2R_s.
$$
与正文的润湿端相反，湿区的面积趋零而非扩张。形状在固定体积下趋于与桌面相切的整球。

</div>

## 第二十四章

[返回第二十四章](24_minkowski_offset_and_support_integral.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 两个同心实心球的 Minkowski 和是半径相加的球：三角不等式给一个包含关系，反向把任一点按半径比例拆成两个向量即可。平移 $W$ 后，$A+tW$ 的半径为 $R+ta$、中心平移 $tb$，故体积的一阶项为 $4\pi R^2at$。另一方面 $h_W(N)=a+b\cdot N$。常向量 $b$ 在整个球面上的总通量为零，因此支撑积分等于 $a\,4\pi R^2$，与直接展开一致。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 对水平投影圆盘中的任意点 $y$，球的竖直截线是长度 $2\sqrt{R^2-|y|^2}$ 的区间。加上 $tW$ 只让每个区间延长 $t(a+b)$，不会增加水平投影范围。积分新增长度得到新增体积 $\pi R^2 t(a+b)$，这里没有更高阶项。

对法向的支撑值是 $h_W(N)=b\max\{N_z,0\}+a\max\{-N_z,0\}$。在上半球，$\int N_z\,dA=\pi R^2$，可用上半球加底圆盘组成的闭边界对 $\mathbf e_z$ 应用散度定理；下半球同样得到 $\int (-N_z)\,dA=\pi R^2$。故支撑积分为 $\pi R^2(a+b)$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 可逐坐标加区间，所以三个新边长是 $a+tp,\,b+2tq,\,c+tr$，乘起来得到
$$
|A+tW|=abc+(pbc+2qac+rab)t+(2pqc+prb+2qra)t^2+2pqrt^3.
$$
两片法向为 $\pm\mathbf e_x$ 的面的支撑值分别为 $p,0$，面积各为 $bc$；法向为 $\pm\mathbf e_y$ 的两片支撑值均为 $q$，面积各为 $ac$；法向为 $\pm\mathbf e_z$ 的面支撑值分别为 $r,0$，面积各为 $ab$。加总得到一阶项的系数。两个方向同时增加的体积从 $t^2$ 算起，三个方向都增加的角块是 $t^3$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 当 $\beta=0$ 时，对 $n_z\ge0$ 的方向，母球的支撑点 $n$ 留在半球内，值为 $1$；其他方向的值是底盘半径乘以向量的水平分量长度。因此题中依次得到 $1,0,1,3/5$。整球在这四个单位方向的支撑值都为 $1$，特别是向下也会让平底外移；留半球时向下的支撑值为零。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 根据集合和的定义，$A+t(W+a)=(A+tW)+ta$，体积对平移不变，所以一阶导数仍为 (24.1) 的右边系数。又因为对 $w+a$ 作点积只是多加固定项 $a\cdot n$，有 $h_{W+a}(n)=h_W(n)+a\cdot n$。边界上多出来的积分是 $\int_{\partial A}a\cdot N\,dA=0$，可把常向量 $a$ 的散度用区域体积积分得到零。这个证明不要求平移后的位置包含原点。

</div>

## 第二十五章

[返回第二十五章](25_sharp_half_space_capillary_isoperimetry.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 把原区域与反射区域连在一起，并在共同的湿区内部把平面补入。两部分的体积和是 $2V$，湿区在拼合后不作外边界；外表面积为 $2|M|$（接触线至多是边缘，对面面积无贡献）。把通常等周不等式用于这份分片光滑区域，得
$$
2|M|\ge3(4\pi/3)^{1/3}(2V)^{2/3},
\qquad |M|\ge3(2\pi/3)^{1/3}V^{2/3}.
$$
这和 $|W_0|=2\pi/3$ 代入 (25.3) 一致。半球反射后成为整球，所以镜像构造也直接核对了可达到的常数。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 把两种材料的 $\beta$ 代入 $|W_\beta|=\frac{\pi}{3}(1-\beta)^2(2+\beta)$，得到
$$
|W_{1/2}|=\frac{5\pi}{24},\qquad |W_{-1/2}|=\frac{9\pi}{8}.
$$
固定 $V,\gamma$ 时，最小能量与 $|W_\beta|^{1/3}$ 成正比，故两桌面上最小能量的比值为 $\bigl((5/24)/(9/8)\bigr)^{1/3}=(5/27)^{1/3}<1$。较润湿的一侧省能，本比较已同时考虑自由面与湿区，而不是只减去固液能量。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 令 $C=3\gamma|W_\beta|^{1/3}>0$。两滴彼此相隔，表面能可以分开求和，各用相应体积的球冠可以达到 $C(V_1^{2/3}+V_2^{2/3})$。单滴最小值为 $C(V_1+V_2)^{2/3}$。令 $s=V_1/(V_1+V_2)\in(0,1)$。两能量之比是 $s^{2/3}+(1-s)^{2/3}>s+(1-s)=1$，因为 $x^{2/3}>x$ 对每个 $0<x<1$ 成立。不论两份是否等体积，拆分都严格更贵。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 脱离桌面时湿区消失，半径为 $R_s=(3V/(4\pi))^{1/3}$，能量为 $4\pi\gamma R_s^2=3\gamma(4\pi/3)^{1/3}V^{2/3}$。对 $-1<\beta<1$，截冠 $W_\beta$ 是从单位母球切掉一块正体积后留下的部分，所以 $|W_\beta|<4\pi/3$，式 (25.3) 的取等能量更低。只有在 $\beta\downarrow-1$ 的端点极限，切掉的体积趋零，两能量才趋于一致；这时最优冠的湿区也趋零。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 沿 $z$ 方向，两体高度都是 $1$，各切片面积都是 $1$，分位点都等于 $u$。沿 $x$ 方向，$K$ 的切片面积为 $1/2$、高度跨度为 $2$，其分位点为 $2u$；$L$ 的切片面积和跨度都为 $1$，分位点为 $u$。二者在 $x$ 方向的分位点差不是常数，而这沿 $z$ 看不出来。直接加盒子可得平均后的边长为 $3/2,\,3/4,\,1$，体积为 $9/8>1$。沿 $x$ 用两份不同的切片面积也能在 (25.4) 读出严格不等，所以只沿一个方向检查不能断定位似。

</div>

## 第二十六章

[返回第二十六章](26_chemical_steps_and_unilateral_contact_variation.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 材料系数连续，因此两侧迹相同，式 (26.4) 退化为 $\cos\theta(s)=\beta_0+g x(s)$。沿以 $(x_0,y_0)$ 为中心、半径 $a>0$ 的圆周，有 $x=x_0+a\cos\varphi$，右边的振幅为 $|g|a>0$，故不可能由同一常数接触角满足。这不排斥接触角随位置变化的形状；排斥的是所问的圆周兼常角。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 总体积不变时，常平均曲率的内部贡献为零。对前进的速度幅值和后退的速度幅值，一阶能量系数各自为 $\gamma(\cos\theta-0.25)$ 和 $\gamma(0.65-\cos\theta)$。当余弦为 $0.10$ 时，这两个系数除以 $\gamma$ 是 $-0.15,0.55$，所以前进降能；当余弦为 $0.45$ 时是 $0.20,0.20$，两方向都增能；当余弦为 $0.80$ 时是 $0.55,-0.15$，所以后退降能。补偿体积所需的内部变分不影响所选的接触线速度。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 前进不降能需要 $\cos\theta\ge\beta_{\rm d}$，后退不降能需要 $\cos\theta\le\beta_{\rm w}$。当 $\beta_{\rm w}<\beta_{\rm d}$ 时，两不等式没有共同解。若 $\beta_{\rm w}<\cos\theta<\beta_{\rm d}$，则 $\cos\theta-\beta_{\rm d}<0$ 且 $\beta_{\rm w}-\cos\theta<0$，所以两方向各自都能降能。等于某个端点时，一个方向代价为零，另一个仍严格降能。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 独立的交点弧长为零，(26.2) 和 (26.3) 都只按弧长积分，所以不产生额外的点力。交点的两个邻侧却各有一段同材质的接触线，每一段都要求 $\cos\theta$ 等于那一侧的 $\beta$。如果 $M$ 和 $C$ 的法向连续，$\cos\theta$ 也连续，其左右极限却要等于两个不同的常数。这说明假设的光滑横穿不能同时满足两段 Young 方程；要描述另一种局部形态，就要换掉横穿或光滑的假设，不能靠给交点补一份力来维持原假设。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 移动后湿区是 $D+t\mathbf e_x$。把变量平移回 $D$，湿区积分正好增加 $t g|D|$；刚性平移不改面积或体积，所以 $\mathcal F'=-\gamma g|D|$。从薄条公式，连续材料的湿区导数是 $\int_C\beta\,\mathbf e_x\cdot n\,ds$。对平面向量场 $\beta\mathbf e_x$ 应用散度定理，得到 $\int_D\partial_x\beta\,dA=g|D|$。自由面面积和体积的一阶式对这个平移各自为零，合回 (26.3) 后仍是 $-\gamma g|D|$。

</div>

## 第二十七章

[返回第二十七章](27_circular_patch_and_pinned_volume_window.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 由 (27.5)，$h_{\beta_{\rm i}}=a_0/2$、$h_{\beta_{\rm o}}=a_0$。第一个体积为 $(\pi/6)(a_0/2)(3a_0^2+a_0^2/4)=13\pi a_0^3/48$，第二个为 $(\pi/6)a_0(4a_0^2)=2\pi a_0^3/3$。给定体积的系数 $1/2$ 介于 $13/48$ 和 $2/3$，故最优半径是 $a_0$，接触线在圆周上。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 当 $c=\eta$ 固定时，(27.1) 给 $h/a=\sqrt{(1-\eta)/(1+\eta)}$ 固定。与参考半径 $a_0$ 的球冠相比，所有长度按 $a/a_0$ 缩放，体积按三次方缩放，故 $V=T(\eta)(a/a_0)^3$。于是 $V<V_-=T(\beta_{\rm i})$ 时，$\eta=\beta_{\rm i}$ 的分支有 $a<a_0$；$V>V_+=T(\beta_{\rm o})$ 时，$\eta=\beta_{\rm o}$ 的分支有 $a>a_0$。都和各自材料范围一致。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 由 $\cos\theta=(1-(h/a_0)^2)/(1+(h/a_0)^2)$ 和 $0<\theta<\pi$，可取 $\theta=2\arctan(h/a_0)$。固定 $a_0$ 时 $d\theta/dh=2a_0/(a_0^2+h^2)$，且 $dV/dh=(\pi/2)(a_0^2+h^2)$，所以
$$
\frac{d\theta}{dV}=\frac{4a_0}{\pi(a_0^2+h^2)^2}>0 .
$$
湿区面积保持 $\pi a_0^2$，但滴高在增加，边缘处的球面切向随之转动，因此角度仍能连续增大。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 对 $a=a_0$，$c(a_0)$ 随 $V$ 下降；在两阈值之间恰有 $\beta_{\rm i}<c(a_0)<\beta_{\rm o}$。因而内侧导数到达 $a_0$ 时为正、外侧刚离开它时为负，跳点是局部最大。内侧 $c(a)$ 从 $-1$ 严格升到 $c(a_0)>\beta_{\rm i}$，所以唯一经过 $c=\beta_{\rm i}$，导数由负变正。外侧从 $c(a_0)<\beta_{\rm o}$ 升到 $1$，唯一经过 $c=\beta_{\rm o}$，导数也由负变正。这就得到两个局部最小值，但没有断言二者的能量相等，也没有决定在动态实验中先到哪一个。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 在 $V<V_-$ 的滑动分支，$a=a_0(V/V_-)^{1/3}$，故左侧导数极限为 $a_0/(3V_-)>0$。在紧邻右侧的钉住分支，$a=a_0$ 恒定，右侧导数极限为零。两侧的滴高都趋于 $h_{\beta_{\rm i}}$，因此球半径都趋于 $a_0/\sqrt{1-\beta_{\rm i}^2}$。由 (27.6)，两侧压力极限相同，均为 $2\gamma\sqrt{1-\beta_{\rm i}^2}/a_0$。半径的斜率跳变，并不要求半径本身或压力跳变。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 判别式为 $1-4c=1/4$，故 $r_-=1/4$、$r_+=3/4$。在转向点，(28.2) 给 $r''=1/r-2$，所以细颈处 $r''=2$，鼓包处 $r''=-2/3$。由于 $r_-r_+=3/16$ 且 $r_-+r_+=1$，(28.6) 给 $\pi\sqrt3/2<P<\pi$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 由 $c=0$ 可得 $1/\sqrt{1+(r')^2}=Hr$。转向点的正半径为 $H^{-1}$，而 $r''=-H$，所以它是局部最大。对两侧单调段，取 (28.2) 的负根或正根，积分得
$$
|z-z_0|=\int_r^{1/H}\frac{Hs}{\sqrt{1-H^2s^2}}\,ds=\sqrt{H^{-2}-r^2}.
$$
故正半径图是 $r(z)=\sqrt{H^{-2}-(z-z_0)^2}$，定义于 $|z-z_0|<H^{-1}$。回转得到半径 $H^{-1}$ 的球面去掉两极；极点处虽不是正半径图，球面本身光滑。没有半径严格为正的第二个转向点来接成周期解。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** $r_-\to0$、$r_+\to1/H$。因此 $\rho(\phi)\to H^{-1}\cos(\phi/2)$，并且 $0<\rho\le r_+\le1/H$。第二项满足 $0<r_-r_+/\rho\le r_+\le1/H$，因为 $\rho\ge r_-$；对 $\phi<\pi$ 它逐点趋零。至多在一点 $\pi$ 不适用这一逐点结论，不影响积分。用支配收敛定理得到 $P\to H^{-1}\int_0^\pi\cos(\phi/2)d\phi=2/H$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 新剖面是 $r_\lambda(Z)=\lambda r(Z/\lambda)$。一阶导数保持同一数值，二阶导数除以 $\lambda$；代入 (28.2) 第一式得 $H_\lambda=H/\lambda$。代入守恒式得 $c_\lambda=\lambda r/\sqrt{1+(r')^2}-(H/\lambda)\lambda^2r^2=\lambda c$。细颈位置之间的距离乘以 $\lambda$，故 $P_\lambda=\lambda P$。组合 $4Hc$ 不变。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 取细颈在 $z=0$，下一鼓包在 $z=P/2$。上升段上恰有一个 $z(a)\in(0,P/2)$ 通过半径 $a$，由 (28.4) 的积分式知 $z(a)$ 对 $a$ 连续严格递增。反射给细颈段的端点 $\pm z(a)$，长度 $2z(a)$；也给鼓包段的端点 $z(a),P-z(a)$，长度 $P-2z(a)$。这两个分别是离对应中心最近的过点对，故为题意的最短段。长度总和为 $P$，相等恰当 $z(a)=P/4$；严格递增且值域为 $(0,P/2)$ 给出存在唯一性。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 由体积式，$\epsilon$ 项为 $R\int_\Omega u$，$\epsilon^2$ 项为 $\int_\Omega(Rv+u^2/2)$，所以 $\langle u\rangle=0$ 且 $\langle v\rangle=-\langle u^2\rangle/(2R)$。面积被积式展开为
$$
R+\epsilon u+\epsilon^2\left(v+\frac{Ru_z^2}{2}+\frac{u_\theta^2}{2R}\right)+O(\epsilon^3).
$$
将二次项积分，代入 $\int_\Omega v=-\int_\Omega u^2/(2R)$，再乘二得到二阶导数，恰为 (29.2)。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** $L=4\pi$ 时 $L/(2\pi R)=2$，只有 $m=0,|n|=1$ 严格负，给 $\cos(z/2),\sin(z/2)$，实负指标二。核由 $\cos\theta,\sin\theta,\cos z,\sin z$ 张成，零度四。$L=5\pi$ 时比值为 $5/2$，严格负的轴向频率是 $|n|=1,2$，即 $\cos(2z/5),\sin(2z/5),\cos(4z/5),\sin(4z/5)$，实负指标四。此时无整数临界轴向频率，核只余两个横移模式，零度二。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 可取平移方向为水平 $x$ 轴。射线与新圆周交点满足 $(r\cos\theta-a)^2+r^2\sin^2\theta=R^2$，故正根为
$$
r(\theta)=a\cos\theta+\sqrt{R^2-a^2\sin^2\theta}.
$$
根号大于 $|a\cos\theta|$，因为两者的平方差是 $R^2-a^2>0$。原点在圆内，各射线确有唯一正交点。此式对 $a$ 在零点求导为 $\cos\theta$。每一截面的圆盘面积仍为 $\pi R^2$，柱面是水平平移的等距像，所以体积和侧面积都不变。若改沿 $y$ 轴平移，初速度即 $\sin\theta$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 记 $\varphi=z/R$，$b=\sqrt{1-\delta^2/2}$。半径平方的无量纲轴向平均为 $b^2+\delta^2/2=1$，体积不变。又有 $r_z=-\delta\sin\varphi$，面积比为周期平均 $\langle(b+\delta\cos\varphi)\sqrt{1+\delta^2\sin^2\varphi}\rangle$。余弦乘项积分为零。根号的平均为 $1+\delta^2/4-3\delta^4/64+O(\delta^6)$，而 $b=1-\delta^2/4-\delta^4/32+O(\delta^6)$。相乘得到 $1-9\delta^4/64+O(\delta^6)$，与乘法归一的试探面给出相同的首个非零系数。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 用 $\varphi=2\pi z/L$，轴向导数为 $r_z=-\kappa\delta\sin\varphi$。体积保持与上题相同，面积只需将根号平均中的 $\delta$ 换成 $\kappa\delta$，但前置系数依然是 $\sqrt{1-\delta^2/2}$。故
$$
\frac{A(r_\delta)}{A(R)}
=1+\frac{\kappa^2-1}{4}\delta^2
-\left(\frac{1}{32}+\frac{\kappa^2}{16}+\frac{3\kappa^4}{64}\right)\delta^4
+O(\delta^6).
$$
固定 $\kappa>1$ 时，正二次项使小的非零扰动增加面积；$\kappa<1$ 时负二次项使面积降低；$\kappa=1$ 时二次项消失、四次系数为 $-9/64$，仍降低面积。这里的增加只针对指定试探路径，并未据此断言一般扰动下的非线性极小性。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 平移坐标使平面过原点，令其常单位法向为 $n$。实轴上 $n\cdot\gamma=0$，故全纯延拓有 $n\cdot C=0$；叉积积分的被积函数 $n\times C'$ 也处处与 $n$ 正交。于是 $n\cdot F=0$，取实部得 $n\cdot X=0$。还原平移后，曲面片落在原平面。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 此时 $\nu\times\gamma'=(0,0,R)$，故
$$
X(x,y)=\big(R\cos x\cosh y,\ R\sin x\cosh y,\ Ry\big).
$$
若物理高度记为 $s=Ry$，横截面的半径为 $R\cosh(s/R)$。因此改变腰圆的半径把悬链面三维坐标整体按 $R$ 缩放，而不是只改变原来截面的横向半径。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 记 $s=\sinh(ay)$、$c=\cosh(ay)$，直接求得
$$
X_x=(1,s\cos(ax),s\sin(ax)),\qquad
X_y=(0,c\sin(ax),-c\cos(ax)).
$$
点积为 $sc(\cos(ax)\sin(ax)-\sin(ax)\cos(ax))=0$，平方长度分别为 $1+s^2$ 和 $c^2$，相等。在 $y=0$，叉积为 $(0,\cos(ax),\sin(ax))$，已经是单位向量，恰是 $\nu(x)$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 实轴上的 $F'=\gamma'-i\lambda\,\nu\times\gamma'$，交叉点积为零，而且 $\nu\times\gamma'$ 与 $\gamma'$ 等长。于是
$$
F'\cdot F'=(1-\lambda^2)|\gamma'|^2.
$$
$\gamma'$ 不为零且 $\lambda>0$，故只有 $\lambda=1$ 的点处才满足共形的零向量条件；若要在整段实轴附近得到共形解，应先把法向数据逐点除以其正长度，再作解析延拓。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 令 $G$ 是 $g$ 的局部全纯延拓。对新数据，复导数为
$$
(C'\circ G)G'-i(N\circ G)\times\big((C'\circ G)G'\big)
=(F'\circ G)G'.
$$
这就是 $F\circ G$ 的导数。两原函数至多差一个常数；比较实轴上的曲线值可知这个常数实部为零，故新实部是 $X\circ G$。$g'>0$ 使所给实轴曲线的行进方向一致，且 $G$ 在实轴附近局部全纯可逆。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 以 $e_r=(\cos t,\sin t,0)$、$e_\theta=(-\sin t,\cos t,0)$ 和 $e_z=(0,0,1)$ 记圆周标架。$\gamma'=e_\theta$，故 $\nu\times\gamma'=\cos\alpha\,e_z-\sin\alpha\,e_r$。$e_r$ 一周期积分为零，所以 $P=2\pi\cos\alpha\,e_z$，关联曲面按 (31.2) 的位移为 $2\pi\sin\theta\cos\alpha\,e_z$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** $\alpha=\pi/2$ 时，被积向量为 $(-\cos z,-\sin z,0)$。去掉不改实部的积分常数后，$F=(\cos z+i\sin z,\ \sin z-i\cos z,\ 0)=(e^{iz},-ie^{iz},0)$，所以 $X=(e^{-y}\cos x,e^{-y}\sin x,0)$。$F$ 自身以 $2\pi$ 为周期，乘任意 $e^{i\theta}$ 仍保持周期；也可由 $P=0$ 和 (31.2) 直接得到。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** (30.2) 的第一坐标不依赖于 $y$，另外两坐标各含一个奇函数 $\sinh(ay)$ 乘一个只依赖于 $x$ 的因子。故 $X(x,-y)$ 是把 $X(x,y)$ 的第二、第三坐标同时取负得到的点。这正是绕第一坐标轴的半转。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 腰圆上 $X_x=e_\theta$、$X_y=e_z$，故曲面单位法向是 $e_\theta\times e_z=e_r$，正 $y$ 单位共法向则是 $e_z$。曲面法向 $e_r$ 平行于水平面，平面反射适用，也可从 $\cosh y$ 偶、高度 $y$ 奇直接核对。周期取的是共法向通量 $\int_0^{2\pi}e_z\,dt=2\pi e_z$；若错误地积分曲面单位法向，反而得到零。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 共形性使沿 $y=y_0$ 的共法向乘弧长元等于 $X_y(x,y_0)\,dx$。记 $P(y_0)=\int_0^T X_y(x,y_0)\,dx$，它对 $y_0$ 的导数为
$$
P'(y_0)=\int_0^T X_{yy}(x,y_0)\,dx
=-\int_0^T X_{xx}(x,y_0)\,dx
=-X_x(T,y_0)+X_x(0,y_0)=0 .
$$
最后一步仅用周期性的可微性。故整条规则的参数条带上通量保持同一个向量。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 此时 $W=\sqrt{1+f'^2+g'^2}$，故
$$
\partial_x(f'/W)=f''(1+g'^2)/W^3,\qquad
\partial_y(g'/W)=g''(1+f'^2)/W^3.
$$
求和为零，乘 $W^3$ 并除以 $(1+f'^2)(1+g'^2)$ 得 (32.1)。若 $f''=0$，则 $c=0$，因此 $g''=0$，两者均为仿射函数。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 第一个余弦的参数应落在 $(-\pi/2,\pi/2)$，对另一个余弦同理，所以中心矩形为 $(2-\pi,2+\pi)\times(-1-\pi,-1+\pi)$。中心两个余弦都等于一，因此高度为三。两个一阶偏导分别是 $\tan((x-2)/2)$ 和 $-\tan((y+1)/2)$，中心 Hessian 为 $\operatorname{diag}(1/2,-1/2)$。两条 $x$ 边的分母余弦趋于零，所以各自边内部的高度趋向正无穷。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 两条 $x$ 边的外向通量相同，设 $T=\tan a$，每边通量为
$$
\int_{-b}^{b}\frac{T}{\sqrt{1+T^2+\tan^2 y}}\,dy
=\int_{-\sin b}^{\sin b}\frac{T}{\sqrt{1+T^2-T^2 s^2}}\,ds
=2\arcsin(\sin a\sin b).
$$
第二步乘以正数 $\cos y$ 并令 $s=\sin y$。交换 $a,b$ 与坐标方向，$u$ 整体变号，故两条 $y$ 边各给相反通量。总和为零，也符合散度定理。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 取 $x=\pi/2-\delta$，令
$$
y=\frac\pi2-\arcsin(e^h\sin\delta).
$$
只需把 $\delta>0$ 取到足够小，使 $e^h\sin\delta<1$，这两点坐标就在 $Q$ 中。由 $\cos y=e^h\cos x$ 知 $u=h$，且当 $\delta\to0$ 时，$x,y$ 都趋于 $\pi/2$。所以每个给定高度都确实有一条趋近路径，而非仅沿不同高度的路径取极限。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 令 $A(p)=\sqrt{1+|p|^2}$。其 Hessian 为 $I/A-pp^{\mathsf T}/A^3$，特征值沿 $p$ 为 $A^{-3}$、垂直于 $p$ 为 $A^{-1}$（$p=0$ 时全为一），故严格凸。对任意竞争图 $v$，逐点用支撑平面不等式：
$$
A(\nabla v)-A(\nabla u)\ge X\cdot\nabla(v-u).
$$
右侧积分为零：内部 $\operatorname{div}X=0$，边界项中 $v-u=0$。若面积相等，非负的连续差必处处为零，严格凸性迫使 $\nabla v=\nabla u$。区域连通，故差为常数，由边界条件得差为零。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 平移 $(\pi,0,t)$ 会把已经在曲面上的原点移到 $(\pi,0,t)$，而那里 $F=-e^t-1$，对任何实数 $t$ 都不为零，故不存在这种周期。对 $(\pi,-\pi,0)$，两个余弦同时变号，$F$ 整体变号、零集不变，因此它是周期。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 高度零时 $\cos x=\cos y$，即 $x\equiv y$ 或 $x\equiv -y\pmod{2\pi}$。每个方程在矩形环面上给一个圆，二者共同满足 $2x\equiv0$ 且 $y\equiv x$，所以正好交于 $(0,0)$ 与 $(\pi,\pi)$，各处切线方向分别为 $(1,1)$、$(1,-1)$。在任一交点附近，高度的二阶项为 $((x-x_0)^2-(y-y_0)^2)/2$，它的零方向恰为这两条直线。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 令 $a=e^{-Z}$。则
$$
\partial_yx_+=\frac{a\sin y}{\sqrt{1-a^2\cos^2 y}},\qquad
\partial_y^2x_+=\frac{a(1-a^2)\cos y}{(1-a^2\cos^2 y)^{3/2}}.
$$
$Z\ge1$ 时分母有共同正下界，因此两式一致为 $O(a)$。用 $y$ 参数，环境中的曲线坐标为 $(x_+(y,Z),y,Z)$，速度至少为一，曲率绝对值是 $|\partial_y^2x_+|/(1+(\partial_yx_+)^2)^{3/2}=O(a)$，且长度由 $\int_0^{2\pi}\sqrt{1+(\partial_yx_+)^2}\,dy$ 一致控制。$|k_g|$ 不超过环境曲率，故 $|\int k_g\,ds|\le\int|k_g|\,ds=O(e^{-Z})$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 对固定的 $y,z>Z$，$x$ 在每段长 $2\pi$ 的周期内给两支，故共有 $2m$ 个上端；下端同理共 $2n$ 个。当前商是 $S_0$ 的 $mn$ 重覆盖，所以有 $2mn$ 个鞍点，紧截取的 Euler 示性数为 $-2mn$。它仍连通且可定向，且这 $2m+2n$ 个端对应同样多的边界圆。于是 $2-2g-2m-2n=-2mn$，即 $g=(m-1)(n-1)$。例如 $m=2,n=3$ 时，十个端与十二个鞍点给亏格二。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 缩放对应矩形格 $r\Lambda_0=(2\pi r\mathbb Z)^2$，完整格为 $r\Lambda=\{(\pi r m,\pi r n):m+n\text{ 偶}\}$。主曲率各乘 $r^{-1}$，故 $K$ 乘 $r^{-2}$；面积元乘 $r^2$，因此 $K\,dA$ 的拉回不变。两个商的曲率积分仍分别为 $-4\pi$ 和 $-2\pi$，周期格也随尺度一起变化。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 度量为 $\cos^2\alpha\,du^2+\sin^2\alpha\,dv^2$，所以面积是 $4\pi^2\cos\alpha\sin\alpha=2\pi^2\sin(2\alpha)$。二阶导数在 $\alpha=\pi/4$ 为 $-8\pi^2$。因 $\partial_\alpha X_\alpha=N_\alpha$，这里速度函数是常数一；(34.2) 给 $Q(1)=-4\operatorname{Area}(X_{\pi/4})=-8\pi^2$，一致。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 赤道是全测地的，$S=0$，故二次型谱为 $\ell(\ell+1)-2$。常数的 $\ell=0$ 是唯一负空间，表示把赤道推到不同纬度；$\ell=1$ 的三个坐标函数构成核，可由将赤道法向轴分别跟三个坐标轴混合的环境旋转产生。$\ell\ge2$ 全为正，所以指标一、零度三。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 三个函数的平方积分在面积元 $du\,dv/2$ 下均为 $\pi^2$。其频率平方和分别为 $1,2,4$，二次型算子特征值分别为 $-2,0,4$，所以答案是 $-2\pi^2,0,4\pi^2$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 代入 $-2x^{\mathsf T}Ay$ 得 $-\cos u\sin v+\sin u\cos v=\sin(u-v)$。它满足 $-\Delta f=4f$，故 $(-\Delta-4)f=0$。$A=I$ 时同一计算得 $-\cos(u-v)$，也是零模。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 零平均只去掉常数，还有 $\cos u$ 等四个负方向。若再与这四个模式正交，Fourier 展开中剩下的频率均满足 $m^2+n^2\ge2$，所以 $Q\ge0$。取等要求所有 $m^2+n^2>2$ 的系数为零，即恰是四维零空间。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** $X_{uu}=-X$；$X_{vv}=(-m^2\cos u\,a,-n^2\sin u\,b)$，其两块分别与 $Ja,Jb$ 正交，故纯二阶项的法向分量都为零。$X_{uv}=(-m\sin u\,Ja,n\cos u\,Jb)$，与 $N$ 的内积为 $-mn/w$；再用单位的 $v$ 方向需除以 $w$，得混合项 $-mn/w^2$。当 $m=2,n=1$ 时，$w^2(0)=4,w^2(\pi/2)=1$，故 $K(0)=3/4,\ K(\pi/2)=-3$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 对复数 $z_1,z_2$，有 $|z_1+iz_2|^2+|z_1-iz_2|^2=2(|z_1|^2+|z_2|^2)$，除以二得到保范数；该线性映射可逆。参数相位 $(v+u,v-u)$ 同时为零模 $2\pi$ 时，$u=v$ 模 $2\pi$ 且 $2u=0$ 模 $2\pi$，所以核为 $(0,0),(\pi,\pi)$。它在实数平面上满秩，故到相位环面满射，所有纤维均有两个点。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 识别是 $(-u,v+\pi)$ 并使 $N$ 变号。$f=\sin v$ 因 $v$ 平移半圈而变号，能下降；$\cos u\cos(2v)$ 的两个因子都保持，不能下降；$\sin u\cos(2v)$ 由反射 $u$ 而变号，能下降。在能下降的两种情形中，不变的是乘积 $fN$，不是 $f$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 令 $h(q)=2q+2m^2n^2/q$，二阶导为 $4m^2n^2/q^3>0$。在给定闭区间内 $\max h=2(m^2+n^2)$，因两个端点恰给同值（若相等则区间只有一个点）。式 (35.4) 势项乘 $w^2$ 等于 $j^2-h(w^2)$，故 $j^2\ge2(m^2+n^2)$ 时 $q_j\ge0$。$m=2,n=1$ 时门槛是 $j^2\ge10$，即所有 $j\ge4$；不能以此判定 $j=3$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 面积元是 $w\,du\,dv$，所以总面积为 $2\pi\int_0^{2\pi}w(u)\,du$。因 $w$ 介于 $\min(m,n)$ 与 $\max(m,n)$ 之间，代入积分即得两界；当 $m\ne n$ 时两界均严格。自由对合是面积保持的，覆盖度为二，商浸入的面积按参数重数计是原来的一半；这不是对有重叠像集的无重数面积作断言。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 由 (36.1)，第一项和为 $\kappa_i^2\sum_{k\ne i}\kappa_k=-\kappa_i^3$；第二项为 $-\kappa_i\sum_{k\ne i}\kappa_k^2=-\kappa_i|h|^2+\kappa_i^3$。两立方相消，给 $-\kappa_i|h|^2$。若第一项改成反号，这两个立方将同号相加，无法从极小条件得到 (36.2)。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 主曲率对为 $(\kappa,-\kappa)$；对每个 $k$，无迹给 $(T_{11k},T_{22k})=(a_k,-a_k)$，故第一步 Cauchy–Schwarz 为等号。二维没有三个不同指标，故 $|\nabla h|^2=D_0+3B_0$；无迹又给 $T_{111}=-T_{221}$、$T_{222}=-T_{112}$，因此 $D_0=B_0$。全部界取等，即 $|\nabla h|^2=2|\nabla u|^2$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 锥度量的径向 Laplace 算子为 $\partial_r^2+(n-1)r^{-1}\partial_r$，故 $\Delta u=(3-n)\sqrt{n-1}/r^3$，而 $|\nabla u|^2=(n-1)/r^4$。代入得
$$
u\Delta u+u^4=\frac{(n-1)(3-n)+(n-1)^2}{r^4}=2|\nabla u|^2.
$$
比值为二，对 $n\ge3$ 严格大于下界 $2/n$。这只是曲率微分不等式的核查，不单凭它判断锥是否稳定。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** $\nabla h=0$ 使 $u^2$ 局部恒定，故 (36.2) 的第二式给 $0=-u^4$，从而 $h=0$。若只知 $u$ 恒定，等式给的是 $|\nabla h|^2=u^4$；不能先宣称 $\nabla h=0$，所以该式本身没有排除正的 $u$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 由 $\tfrac12\Delta u_\varepsilon^2=u_\varepsilon\Delta u_\varepsilon+|\nabla u_\varepsilon|^2$ 与 (36.2)，差精确是
$$
|\nabla h|^2-\left(1+\tfrac2n\right)|\nabla u_\varepsilon|^2+u^2\varepsilon^2.
$$
在 $u>0$ 时第一组差由 Kato 控制；在 $u=0$ 时 $\nabla(u^2)=2\langle h,\nabla h\rangle=0$，因此 $\nabla u_\varepsilon=\nabla(u^2)/(2u_\varepsilon)=0$，且分母始终至少为 $\varepsilon$。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 取 $s=0$ 后 (37.1) 是 $(2/n)I\le K$，直接给第一界。稳定性上界变成 $H\le I+2J+K\le(\sqrt I+\sqrt K)^2$，故 $H/K\le(1+\sqrt{n/2})^2$；若 $K=0$，同一估计直接给 $I=H=0$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** $\delta=2/5-9/25=1/25$，严格正；$p=4+6/5=26/5$，所以 $n-p=5-26/5=-1/5$。外在增长项被 $R^{-1/5}$ 压到零，指数虽小但足以证明内区曲率为零。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 取光滑截断 $\eta_R$ 在半径 $R$ 内为一、半径 $R^2$ 外为零，在中间视为 $\log(r/R)/\log R$ 的光滑函数。则中间 $|\nabla\eta_R|\le C/(r\log R)$。按倍半径分环，总共 $O(\log R)$ 圈；每圈的体积至多其内半径的 $p$ 次的固定倍数，抵消梯度界的 $r^{-p}$，仅剩 $C/(\log R)^p$。因此总积分 $O((\log R)^{1-p})\to0$。这是在已有 (37.3) 的某个允许 $p$ 上改截断，不能治愈 $s^2\ge2/n$ 导致的吸收失败。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 将径向试验函数选到 $|\nabla\eta|\le C/r$，且只在 $B_{2r}$ 的原像上有支撑。(37.3) 给所需界。加入体积上界时有标准化积分 $r^{-n}\int_{\Sigma\cap B_r}u^p\le C' r^{-p}$。若另外有 $\operatorname{Vol}(\Sigma\cap B_r)\ge c_0 r^n$，也能写成真正的体积平均 $\bigl[\operatorname{Vol}(\Sigma\cap B_r)\bigr]^{-1}\int_{\Sigma\cap B_r}u^p\le (C'/c_0) r^{-p}$；单靠上界不应直接用作除数的下界。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** $n=6$ 时，吸收允许 $p<4+2/\sqrt3<6$。可以在这个范围内取到正余量，得到有效的 (37.3)，但 $R^{6-p}$ 不会趋零；想取到 $p\ge6$ 才直接压住 Euclidean 增长，则已越过吸收范围。失败是两种所需范围没有交集，不意味着稳定超曲面一定非平坦。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 由 (38.2)，$Q_U(f)=\int_U w^2|\nabla(f/w)|^2+c\int_U f^2$，故所需下界成立。等号恰要求 $\nabla(f/w)=0$，即 $f/w$ 在每个连通分支恒定。若 $U$ 连通且非紧，$f$ 紧支撑、$w>0$，常数只能为零，故等号只有零函数；一般允许紧连通分支时，其上的 $f$ 可为 $w$ 的常数倍。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 平面曲率势 $V=0$，$w=y$ 在上半平面严格正并满足 $\Delta w=0$。将 $f=w\eta$ 代入平面 Dirichlet 能量，交叉合并项 $\int\nabla w\cdot\nabla(w\eta^2)$ 经分部积分为零，所以 $\int|\nabla f|^2=\int y^2|\nabla(f/y)|^2$。若区域包含 $y=0$，则 $w$ 在那里为零，甚至经过它会变号；一般测试函数除以 $w$ 不再光滑，因此上述变换不能在整个新区域直接应用。平面仍稳定，可另外取常数正解一。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 稳定性使 $\lambda_1(D)\ge0$。若其为零，取在 $D$ 正的第一特征函数 $u$，零延拓到 $E$ 属于 $H_0^1(E)$，其 Rayleigh 商仍零。结合 $\lambda_1(E)\ge0$，延拓函数达到 $E$ 的最小商，故是其非负第一特征函数，由方程正则性和内部严格正性，它不可能在非空开集 $E\setminus\overline D$ 为零。矛盾使 $\lambda_1(D)>0$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 令四个函数为 $f_i$，分离支撑使二次型所有交叉项都零，且各函数均非零并线性独立，所以任何非零系数向量都有 $Q(\sum a_i f_i)=\sum a_i^2 Q(f_i)<0$；指标至少四。若只知道线性独立且各自负，则不能如此断言。简单线性代数模型取 $\mathbb R^4$ 上 $q(x)=-x_1^2+x_2^2+x_3^2+x_4^2$，选 $e_1,e_1+\tfrac12e_2,e_1+\tfrac12e_3,e_1+\tfrac12e_4$，四个线性独立向量皆负，而整个二次型只有一维负指标。需要约束交叉项或证明整个张成空间负定，才足以推出指标下界。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** $5-26/5=-1/5$，所以尾界是 $CR^{-1/5}$。第 $j$ 个环带的上界为 $C(2^jR)^{-1/5}$，相邻倍率 $2^{-1/5}$；求和为 $CR^{-1/5}/(1-2^{-1/5})$。若用 Hölder 从每环的 $L^{26/5}$ 控制降到 $L^5$，还须乘环带体积的 $1-5/p$ 次幂；体积上界是半径五次，抵消前项的衰减指数，只留下每环常数上界，不能保证可求和。这并不否定临界次曲率可积可能由更强论证得到。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 共形因子为 $a^2\cosh^2s$，令 $\sigma=\log(a\cosh s)$，则 $\Delta_0\sigma=\operatorname{sech}^2s$，所以 $K=-a^{-2}\operatorname{sech}^4s$。极小性意味着两主曲率相反，故 $|A|^2=-2K=2a^{-2}\operatorname{sech}^4s$。乘 $d\mu=a^2\cosh^2s\,ds\,dt$ 得 $2\operatorname{sech}^2s\,ds\,dt$。梯度平方中的逆共形因子同样与面积测度抵消，所以两项都不含 $a$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** $h'=-\tanh s\,h$，故 $Dh=h'+\tanh s\,h=0$。由 $H=D^*D-1$，得 $Hh=-h$。平方范数为 $\int_{\mathbb R}\operatorname{sech}^2s\,ds=[\tanh s]_{-\infty}^\infty=2$；将 $Dh=0$ 代入 (39.3)，得 $q(h)=-\|h\|_2^2=-2$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 代入尺度公式得到 $Q=-2R+15/R$。因 $R>0$，严格负恰等价于 $2R^2>15$，即 $R>\sqrt{15/2}$；$R=\sqrt{15/2}$ 时为零，较小时为正。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** $T=\pi$ 时正整数 $k$ 皆不满足 $2\pi k<T$，指标一；$T=4\pi$ 时只有 $k=1$，指标三，$k=2$ 恰为零模；$T=5\pi$ 时 $k=1,2$ 均符合且无等号，指标五；$T=6\pi$ 时仍只有 $k=1,2$ 严格符合，指标五，$k=3$ 恰为零模。每个非零临界频率的平直零方向可取 $\psi(s)\cos(2\pi kt/T)$ 和 $\psi(s)\sin(2\pi kt/T)$，它们不计入严格负指标，也非诱导测度下平方可积。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 分解 $h=b\psi+h_\perp$，由 (39.4) 有 $q(h)+\omega^2\|h\|_2^2=(\omega^2-1)b^2\|\psi\|_2^2+q(h_\perp)+\omega^2\|h_\perp\|_2^2$。若 $\omega\ge1$，所有项非负。若 $\omega<1$，对 $\psi$ 的紧支撑近似严格负；但任何二维子空间必有非零向量与 $\psi$ 正交，该向量的型值非负，所以一维即精确指标。非零频率还包含与余弦正交的正弦模式；二次型对这两实模独立，二者分别贡献一维，当且仅当该频率小于一才合贡献二维。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** $\tilde h_{ij}=\tilde g_{\mathrm E}(\tilde D_{X_i}X_j,\tilde N)$。共形联络中两个 $X_i(u)X_j,X_j(u)X_i$ 项切于曲面，配法向为零；另外 $-g_{ij}\nabla u$ 的法向读数为 $-g_{ij}N(u)$。新的度量乘 $e^{2u}$ 而法向乘 $e^{-u}$，故 $\tilde h_{ij}=e^u(h_{ij}-g_{ij}N(u))$。升指标用 $\tilde g^{-1}=e^{-2u}g^{-1}$，给 $\tilde k_j=e^{-u}(k_j-N(u))$，其差乘 $e^{-u}$；面积乘 $e^{2u}$，故曲率差的平方密度不变。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 半径 $R$ 球每点 $H^2=1/R^2$，面积 $4\pi R^2$，能量 $4\pi$。平移反演中心到原点，设球心为 $c$、$|c|=R$，球方程 $|X-c|^2=|c|^2$ 等价于 $|X|^2=2c\cdot X$。对于 $Y=X/|X|^2$，此即 $2c\cdot Y=1$，是离原点距离 $1/(2R)$ 的平面。其平均曲率零，故反演能量为零，与 (40.3) 的 $4\pi-4\pi=0$ 完全相同。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 原 $H=0$，取 $N=(0,0,1)$，则 $q=c/(x^2+y^2+c^2)$。反演能量为
$$
4c^2\int_0^{2\pi}\int_0^\infty\frac{\rho}{(\rho^2+c^2)^2}\,d\rho\,d\theta=4\pi.
$$
反演坐标 $Y$ 满足 $Y_3=c|Y|^2$，即以 $(0,0,1/(2c))$ 为球心、半径 $1/(2|c|)$ 的球，删去原点。面积与曲率的直接球面计算也给 $4\pi$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 任一像点的重数 $m$ 满足 $4\pi m\le\mathcal W$，故 $\mathcal W<12\pi$ 给 $m\le2$；$\mathcal W<8\pi$ 则 $m\le1$，浸入单射。紧域到 Hausdorff 空间的连续单射是其像上的同胚，再结合浸入性即为嵌入。能量恰 $8\pi$ 仅给重数至多二；若存在二重像点则反演后极小，但不能由本不等式推出两个不相交圆球，尤其本节假设原曲面连通。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 对局部图面 $f=O(\rho^2),df=O(\rho)$，$r^2=\rho^2+f^2=\rho^2(1+O(\rho^2))$，故面积密度乘 $r^{-4}$ 后为 $\rho^{-4}(1+O(\rho^2))\rho\,d\rho\,d\theta$。反演后处于球 $B_R$ 内要求 $\rho\ge R^{-1}(1+O(R^{-2}))$，从这一截断积分到固定 $\rho_0$，主项 $\int \rho^{-3}\,d\rho\,d\theta$ 贡献 $\pi R^2+O(1)$；相对 $O(\rho^2)$ 的误差为 $O(\int_{1/R}^{\rho_0}d\rho/\rho)=O(\log R)$。远离该点的原区域反演面积固定有界。故无穷远密度恰为一，再由面积单调性和光滑内点的密度一迫使反演极小曲面为平面。仅知道反演曲面极小，不能排除其他非平坦完整极小曲面；密度信息正用于此处。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 积分最高项得 $A z^{-3}$，$A=-B/3$。由 $\Phi\cdot\Phi=0$ 的 $z^{-8}$ 项知 $B\cdot B=0$，故 $A\cdot A=0$，将 $A=U+iV$ 后取实部、虚部得 $|U|=|V|>0,U\cdot V=0$，距离最高项为 $|U|\rho^{-3}$。低阶项及其径向导数均为低阶，故 $\rho\partial_\rho\log|X-a|\to-3$。外共法向通量为 $6\pi$，由 (41.4) 乘二得该端贡献 $12\pi$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 正端 $w=e^{-u+iv}$，$\rho=e^{-u}$，水平半径 $c(\rho^{-1}+\rho)/2$，高度 $-c\log\rho$；故最高阶长度为 $c/(2\rho)$，阶 $m=1$。负端用 $\rho=e^u$ 及适当相反角向的共形坐标，同样水平主阶 $c/(2\rho)$，高度 $c\log\rho$。两端各贡献 $4\pi$，总 $8\pi$。正端反演高度为 $-c\log\rho/[c^2(\rho^{-1}+\rho)^2/4+c^2(\log\rho)^2]$，即 $-(4/c)\rho^2\log\rho(1+o(1))$。其值为 $o(\rho)$，故任何可微延拓的一阶导数必零；若存在 $C^2$ 延拓则该高度必须为 $O(\rho^2)$，但其除以 $\rho^2$ 的值发散，矛盾。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 第 6 章约定 $\Phi=(1-g^2,i(1+g^2),2g)\eta/2$，本例即多项式微分 $(1-z^2,i(1+z^2),2z)dz$。以 $w=1/z$，前两分量的最高阶为 $w^{-4}dw$，第三为 $w^{-3}dw$，均没有 $w^{-1}dw$ 留数。最高极阶 $b=4$，故 $m=3$。反演添点按 (41.6) 光滑、分支阶二，能量 $4\pi\cdot3=12\pi$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 每个端 $b_j=2$、无留数，故 $m_j=1$；(41.6) 的最低齐次项是 $\Re(A_j\bar z)/c_j^2$，其微分满秩，光滑添点为普通浸入。原穿孔部分的反演微分已满秩，因此延拓到紧曲面后处处是浸入。各端补点在面积积分中为零测集，由 (41.5) 能量为 $4\pi r$。所有端都被反演到同一个目标原点，而有限原曲面点均不映为原点；因此原点恰有 $r$ 个原像，当 $r>1$ 时存在重叠像点。这也符合 (40.4) 的多重度能量等号。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 由 $2d_G=2G-2+\sum_j b_j$，代入 $G=1,d_G=4$ 得 $\sum b_j=8$。端数三，所以 $\sum m_j=\sum(b_j-1)=5$，反演能量为 $20\pi$。若三个端皆为一重端，则每个 $m_j=1,b_j=2$，端极阶总和仅六，矛盾。因此至少有一个端的重数大于一；这只用必要的总阶和曲率公式，未证明所有符合总和的端类型组合都存在。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** $p=(3,4)$、$W=\sqrt{26}$，$q=(-4,3)/\sqrt{26}$，故 $v=(-4x+3y)/\sqrt{26}+C$。欧氏诱导度量 $g_u=\left(\begin{smallmatrix}10&12\\12&17\end{smallmatrix}\right)$；Lorentz 对偶度量为 $I-qq^T=\frac1{26}\left(\begin{smallmatrix}10&12\\12&17\end{smallmatrix}\right)$，共形比为 $1/W^2=1/26$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** $S=\sqrt{1-\lambda^2}$，$q=(\lambda,0)$，故 $p=-Jq/S=(0,-\lambda/S)$，原函数 $u=-\lambda y/\sqrt{1-\lambda^2}+C$。当 $\lambda\uparrow1$，梯度范数趋无穷；在等号处对偶图的诱导度量不再正定，逆变换分母为零，不能以光滑类空极大图方程继续处理。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** $p=0$、$W=S=1$，(42.6) 给 $D^2v=J D^2u=\left(\begin{smallmatrix}0&c\\c&0\end{smallmatrix}\right)$，它同样为行列式 $-c^2$ 的对称矩阵。故 $K_u=-c^2$，$K_v^-=c^2$。该点的两份图均有单位面积密度，比例一。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** $JP=(a/r)e_\theta$，对应微分 $\beta=a\,d\theta$，即 $a(-y dx+x dy)/r^2$。对任何绕孔次数为 $n$ 的闭路，其沿路连续极角提升的净增量 $2\pi n$，所以周期恰为 $2\pi an$。曲线形状或半径沿途变化不影响净极角增量；若绕数零（例如一次绕正向、一次绕反向），周期为零。存在绕数一的闭路且 $a>0$，故全域共轭势不可能单值。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** $v_r=-a/\sqrt{r^2+a^2}$，$S=r/\sqrt{r^2+a^2}$，故归一化通量为 $-(a/r)e_r$；对 $r>0$ 散度 $\frac1r\partial_r(-a)=0$，满足方程。面积元 $S\,dx\,dy=(r^2/\sqrt{r^2+a^2})\,dr\,d\theta$，所以环带的 Lorentz 面积为 $2\pi\int_\delta^R r^2/\sqrt{r^2+a^2}\,dr$，亦可写为 $\pi[r\sqrt{r^2+a^2}-a^2\operatorname{arsinh}(r/a)]_\delta^R$。这不表示原点已可光滑类空添点；其梯度模仍趋向一。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** $W=\sqrt{10}$，等号点为 $w=(0,3/\sqrt{10})$。点积 $9/\sqrt{10}$，根号 $1/\sqrt{10}$，所以和为 $\sqrt{10}=F(p)$。若取 $w=(0,1)$，根号零、点积三，严格小于 $\sqrt{10}$；单位球边界上的 $w$ 无法对有限的 $p$ 给 Fenchel 等号。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** $p=(2,-1)$，$W=\sqrt6$，常通量 $(2,-1)/\sqrt6$。体积项为 $5/\sqrt6$，边界项由散度定理等于 $5\lvert p\rvert^2/\sqrt6=25/\sqrt6$，故面积最小值 $5\sqrt6$。对偶梯度 $Jp/W=(1,2)/\sqrt6$。给势加常数不会改变通量，(43.6) 的边界项差也为常数乘 $\int_{\partial\Omega}\partial_\tau h=0$，故最优值不变。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 单位圆周弧长参数就是 $\theta$，所以 $\partial_\tau h=-\sin\theta$，(43.7) 的通量条件右端为 $\sin\theta$。$u=x$ 的 $p=(1,0)$，故对偶取 $v=y/\sqrt2$，$S=1/\sqrt2$，$\nabla v/S=(0,1)$；其散度零，与外法线 $n=(\cos\theta,\sin\theta)$ 点积 $\sin\theta$，精确满足全部方程和自然边界条件。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** $W=\sqrt{1+a^2}$，$q=(0,a/W)$，$S=1/W$。按坐标，
$$
A=\begin{pmatrix}W^{-3}&0\\0&W^{-1}\end{pmatrix},\quad
B=\begin{pmatrix}W&0\\0&W^3\end{pmatrix},\quad
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
矩阵相乘 $BJA$ 的非对角元为负一、一，其余零，与 $J$ 一致。$a\to+\infty$ 时 $W\to\infty$，$A$ 两特征值均趋零（最小 $W^{-3}$、最大 $W^{-1}$），$B$ 两特征值均趋无穷（最小 $W$、最大 $W^3$）。故一致椭圆的上下界不能跨越这一无界梯度族。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 在此环域 $r>1$，$|w|=|a|/r<1$，且 $\operatorname{div}w=r^{-1}\partial_r(a)=0$，场光滑至两边界，故可行。若 $w=-J\nabla v$，则 $\nabla v=Jw=(a/r)e_\theta$，沿任一逆时针同心闭圆积分为 $2\pi a\ne0$，不可能是全域单值势的梯度。因此通量版的对偶可行空间含这一场，而单值势版排除了它；没有周期条件时不能将两空间相等作为推论。这里也没有据此声称对某一特定边界数据该场恰是最优场。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 标准复结构 $J\partial_{x_1}=\partial_{y_1}$，故 $\omega(u,v)=\langle Ju,v\rangle=\cos\theta$。在指定区间内只有 $\theta=0$ 给正一，此时平面恰为第一复坐标平面并具有复定向；当 $\theta>0$，其切平面不再被 $J$ 保持，校准等号失效。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** 限制形式为 $dx_1\wedge dy_1+dx_2\wedge dy_2$，平方除以二恰为 $dx_1\wedge dy_1\wedge dx_2\wedge dy_2$。在标准实复定向标架 $(\partial_{x_1},\partial_{y_1},\partial_{x_2},\partial_{y_2})$ 上取值一。若反转定向则取值负一，虽然绝对值仍一，但不再被同一正向校准所校准。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 代入 (44.6)，$R=1,m=3,|a|^2=4$，故面积为 $\pi+12\pi=13\pi$。图是全纯复一维子流形，由 $\omega$ 校准；且 $\omega=d\lambda$，对任意相同有向边界的比较曲面，其形式积分相同而实际面积不小于该积分，所以面积至少 $13\pi$。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** $D_{\mathbb C} f=(a,b)$，故

$$
H=\begin{pmatrix}1+|a|^2&\bar a b\\\bar b a&1+|b|^2\end{pmatrix},\qquad
\det H=1+|a|^2+|b|^2.
$$

实四维度量矩阵行列式为 $(\det H)^2$，所以体积密度为 $1+|a|^2+|b|^2$，与 $\omega^2/2$ 的图上拉回密度相同。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** 全纯子流形 $N_0$ 的体积为 $\int_{N_0}\alpha_k$，由正合性和相同有向边界则 $\int_{N_1}\alpha_k$ 相同。而 $N_1$ 的体积密度减去 $\alpha_k$ 拉回密度处处非负连续；若总积分为零，必须处处等零。定理 44.1 的等号判据于是给 $N_1$ 每点切空间复线性且为复定向，局部也为复子流形。这只约束切空间及其局部性质，没有额外给出全局唯一性，不能立刻断言两者的像相同。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**解 45.1。** 标准实平面的正向标架在复坐标中为单位矩阵，$\Psi$ 的值一，故复相位为零模 $2\pi$。同时乘 $e^{i\phi}$ 后，每一个列向量都乘相同复数，复行列式变为 $e^{in\phi}$，所以相位增加 $n\phi$ 模 $2\pi$。这份旋转仍保持 Lagrange 性与 Euclidean 体积。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**解 45.2。** $H=aI$，全部特征值为 $a$，相位 $\Theta=n\arctan a$。由 (45.2)，体积密度为 $(1+a^2)^{n/2}$。故图被 $\operatorname{Re}(e^{-in\arctan a}\Psi)$ 校准；若相位整数倍改变 $2\pi$，校准形式仍为同一个。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**解 45.3。** 实 Hessian 为 $\begin{pmatrix}6x&-6y\\-6y&-6x\end{pmatrix}$，其迹为零且 $H^2=36(x^2+y^2)I_2$，故相位 $\arctan\lambda+\arctan(-\lambda)=0$，面积密度由 (45.2) 为 $1+36(x^2+y^2)$。单位圆盘上积分给

$$
\int_0^{2\pi}\int_0^1(1+36r^2)r\,dr\,d\vartheta
=2\pi(1/2+9)=19\pi.
$$

此面积也是同一有向边界比较曲面的下界，因为图被相位零的实复体积形式校准。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**解 45.4。** $\sigma_1=1-4/3=-1/3$，$\sigma_2=1/4-2/3-2/3=-13/12$，$\sigma_3=(1/4)(-4/3)=-1/3$。所以虚部零、实部 $1-\sigma_2=25/12>0$，满足零相位正确分支。线性化矩阵为 $\operatorname{diag}(4/5,4/5,9/25)$，各对角元正，说明此处方程严格椭圆。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**解 45.5。** 可取 $H=\sqrt3 I_3$。有 $\sigma_1=3\sqrt3=\sigma_3$、$\sigma_2=9$，所以虚部为零而实部 $1-\sigma_2=-8<0$。由 (45.3) 实值相位为 $3\arctan\sqrt3=3(\pi/3)=\pi$，也可直接从 $\det(I+iH)=-8$ 看出其复相位为负一。因此它被相位 $\pi$ 的校准而非相位零的校准所校准，说明仅令虚部为零会混入错误分支。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**解 46.1。** $\cot(\pi/2)=0$、$\csc^2(\pi/2)=1$，条件成为 $H>0$ 且 $\det H=1$。仅行列式一会容许两个特征值同时为负，例如 $H=-I$，此时相位为 $-\pi/4-\pi/4=-\pi/2$，而非所求正相位。因此必须保留正定分支。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**解 46.2。** 由 $\bar x=cx+sy,\bar y=-sx+cy$，得 $\bar y\cdot d\bar x-y\cdot dx=-sc\,x\cdot dx+sc\,y\cdot dy-s^2(x\cdot dy+y\cdot dx)$，恰为 $d(\frac{sc}{2}(|y|^2-|x|^2)-s^2 x\cdot y)$。再用 $du=y\cdot dx$ 即得 $\bar y\cdot d\bar x=d\bar u$。若 $\bar x$ 不具有单值逆映射，一个 $\bar x$ 可能对应不同的原 $x$，因而右侧不一定是单值势，旋转后也未必能作为一个梯度图；所以需要局部逆或证明整域全局逆。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**解 46.3。** $\arctan2+\arctan(1/2)=\pi/2$（两角均正且余角正切互为倒数），故 $\beta=\pi/4$。由 (46.6)，特征值变为 $(2-1)/(1+2)=1/3$ 与 $(1/2-1)/(1+1/2)=-1/3$。迹为零，算子范数 $1/3$ 小于 $\cot(\pi/4)=1$，符合两项条件。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**解 46.4。** 由 (46.9)，导数对称且 $D\Phi\ge(2\cos(\theta/2))^{-1}I$。沿线段积分后与原两点差向量作内积，得 $\|\Phi(x)-\Phi(z)\|\ge(2\cos(\theta/2))^{-1}\|x-z\|$。由引理 46.2 的全局微分同胚结论，任意两像点都可写为这两个原点的像，因此逆映射全局 Lipschitz 常数至多为 $2\cos(\theta/2)$。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**解 46.5。** 取 $u(x_1,x_2)=e^{x_1}\cos x_2$，其两个纯二阶导数分别为 $e^{x_1}\cos x_2$ 和 $-e^{x_1}\cos x_2$，迹恒为零，故为零相位整域解。它不是多项式。反之，零相位给 $\Delta u=0$；若 Hessian 有界，每个二阶偏导都是有界整域调和函数，Liouville 定理迫使它们常值。对常值 Hessian 积分两次即可知 $u$ 至多二次。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**解 47.1。** 相位为 $\arctan1+\arctan(-1)=0$，度量 $G=I+A^2=2I$，单位基本域面积为 $v_A=\sqrt{\det G}=\sqrt4=2$。该截面的复体积行列式 $(1+i)(1-i)=2$，为正实数，也验证零相位及面积。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**解 47.2。** 如果存在该截面，则其实提升满足 $\widetilde f(x)=Ax+b(x)$，其中 $b$ 周期，Lagrange 条件要求 $D\widetilde f$ 对称。对基本胞积分给 $\int D\widetilde f=A$，因为每个周期偏导的积分为零。对称矩阵逐点积分后仍对称，因此 $A$ 必对称，与给定 $A$ 矛盾。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**解 47.3。** 公式 (47.4) 在 $A=0,n=2$ 给 $\int(1-\det D^2u+i\Delta u)=1$，取实部即 $\int\det D^2u=0$。直接展开为 $\int(u_{11}u_{22}-u_{12}^2)$，按周期边界先对 $x_1$ 分部积分，再对 $x_2$ 分部积分，有 $\int u_{11}u_{22}=-\int u_1u_{122}=\int u_{12}^2$，故差为零。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**解 47.4。** $G=\operatorname{diag}(5,1)$，$v_A=\sqrt5$，而 $\Delta_Gu=-\frac{4\pi^2}{5}\cos(2\pi x_1)$。由 (47.6) 积分 $\cos^2$ 得 $V''(0)=\sqrt5\cdot\frac{16\pi^4}{25}\cdot\frac12=\frac{8\pi^4\sqrt5}{25}$。这只计算初始仿射截面处给定周期势方向的二阶变分。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**解 47.5。** 任意 $c\in T^n_y$，截面 $x\mapsto Ax+c$ 的导数恒为 $A$，具有同样的相位和面积，并达到 (47.5) 的下界。若两个 $c$ 不同模整数格，则在 $x=0$ 处截面不同，所以参数族与 $T^n_y$ 一一对应，光滑参数关系通过评价 $x=0$ 读出，是 $n$ 维实环面族。式 (47.6) 只考虑周期势的梯度形变 $\nabla u$，任一周期梯度各分量平均值零，不包含非零常平移方向；常值势反而给零形变。故两种核来自不同的变动空间，没有矛盾。

</div>

## 第四十八章

[回到本章习题](48_quantitative_volume_gap_for_near_affine_torus_graphs.md#习题)

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

$D^2u=-(2\pi)^2kk^{\mathsf T}u$，而 $L_Au=-(2\pi)^2(k^{\mathsf T}M_Ak)u$。因 $k\ne0$，整个环面上余弦平方的平均为 $1/2$，故
$$
 \|D^2u\|_2^2=(2\pi)^4|k|^4\epsilon^2/2,\qquad
 \|L_Au\|_2^2=(2\pi)^4(k^{\mathsf T}M_Ak)^2\epsilon^2/2 .
$$
对非零幅值，范数比为 $k^{\mathsf T}M_Ak/|k|^2$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

$M_A=\operatorname{diag}(1,1/5)$，所以对应 $(1,0)$ 的范数比为一，对应 $(0,1)$ 的范数比为 $1/5$。同等的 Hessian 范数下，沿第二方向的相位线性变化只有第一方向的五分之一。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

用 $U^{-1}-V^{-1}=U^{-1}(V-U)V^{-1}$，其中 $U=I+H^2,V=I+A^2$。两个逆的算子范数都不超过一，故差逆的 Frobenius 范数至多 $\|H^2-A^2\|_{\rm F}$。写成 $H(H-A)+(H-A)A$，两项各用一个算子范数乘一个 Frobenius 范数即得所求。若直接写 $(H+A)(H-A)$，一般会额外生成不为零的交换子。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

因 $M_A$ 常系数且 $u$ 周期，$\int L_Au=0$。由 (48.2)，$|\int(\theta-\theta(A))|=|\int R_A|\le C_A\|D^2u\|_2^2$。另一方面，去均值是正交投影，$\|R_A-\int R_A\|_2\le\|R_A\|_2$。所以
$$
 \|\theta-\textstyle\int\theta\|_2
    \ge\|L_Au\|_2-\|R_A-\textstyle\int R_A\|_2
    \ge(m_A/2)\|D^2u\|_2 .
$$
用的是去均值后的整个相位，不必把真实均值假设成 $\theta(A)$。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

由下界 $\|D^2u\|_2\le(\sqrt2\,\pi/m_A)\sqrt\varepsilon$。非零周期频率至少 $2\pi$，所以
$$
  \|u-\overline u\|_2\le(2\pi)^{-2}\frac{\sqrt2\,\pi}{m_A}\sqrt\varepsilon,
  \qquad
  \|\nabla u\|_2\le(2\pi)^{-1}\frac{\sqrt2\,\pi}{m_A}\sqrt\varepsilon .
$$
常数项既不影响梯度也不影响图和面积，所以面积不可能约束没有扣除平均值的势函数。

</div>

## 第四十九章

[回到本章习题](49_lagrangian_phase_piola_identity_and_area_dissipation.md#习题)

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

一维时 $v(H)=\sqrt{1+H^2}$，$C=H/\sqrt{1+H^2}$，$K=1/\sqrt{1+H^2}$，$\theta=\arctan H$。于是
$$
            C'=\frac{H'}{(1+H^2)^{3/2}}
                =K\theta' .
$$
将 $\int C\eta''$ 分部积分一次，正得到负号的 $\int -K\theta'\eta'$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

$\partial_tH=D^2(\theta-\int\theta)=D^2\theta$，再用 $D\theta(H)[B]=\operatorname{tr}(G^{-1}B)$，得 $\partial_t\theta=\operatorname{tr}(G^{-1}D^2\theta)$。在有限光滑时段与紧环面上，$H$ 有界，故 $G^{-1}$ 一致正定；抛物最大值原理给全局最高相位不增、最低相位不减。这个结论本身没有控制 Hessian 的每个分量。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

$E'(t)=-s(t)\int(\nabla\theta)^{\mathsf T}K\nabla\theta$。定理 49.2 证明中的空间估计不依赖 $s(t)$，所以 $E'(t)\le-\lambda s(t)E(t)$，从而
$$
     E(t)\le E(0)\exp\left(-\lambda\int_0^t s(r)\,dr\right).
$$
若某时段 $s$ 为零，式子只保证没有在该时段凭空产生耗散。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

相位线性化为 $\theta(A)+L_Au$。因为 $\int L_Au=0$，(49.4) 线性化为 $u_t=L_Au$。记 $\nu_k=(2\pi)^2k^{\mathsf T}M_Ak$，对 $k\ne0$ 得 $u(t)=\epsilon e^{-\nu_k t}\cos(2\pi k\cdot x)$。第47章的面积差二次项是 $\tfrac12v(A)\|L_Au\|_2^2$，在此模式上等于 $v(A)\nu_k^2\epsilon^2 e^{-2\nu_k t}/4$，衰减率是对应振幅的两倍。$k=0$ 只改势常数，面积差始终为零。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

$K=v(H)(I+H^2)^{-1}\succeq(1+B^2)^{-1}I$。积分 (49.5) 得
$$
 \int_0^T\int|\nabla\theta|^2\,dx\,dt
      \le(1+B^2)(E(u(0))-E(u(T)))
      \le(1+B^2)E(u(0)),
$$
末步使用第47章的全局非负性。它只给耗散的总预算；要得到这里的指数衰减，还需要把每一时刻的耗散从下方用一个正系数乘当时的面积差控制，这不是该积分不等式本身的内容。

</div>
