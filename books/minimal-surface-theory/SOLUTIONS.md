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
