# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 对角元都为正，故对每个非零 $z$，有 $z^{\mathsf T}Az=\sum_{i=1}^n a_i z_i^2>0$。可以使用定理 1.5。式 (1.4) 在第 $i$ 个坐标上要求
$$
u_i\ge\ell_i,\qquad r_i=a_i u_i-f_i\ge0,\qquad (u_i-\ell_i)r_i=0.
$$
若 $f_i>a_i\ell_i$，取 $u_i=\ell_i$ 会使 $r_i<0$，所以必有 $u_i>\ell_i$。互补条件给出 $r_i=0$，即 $u_i=f_i/a_i$。若 $f_i\le a_i\ell_i$，假如 $u_i>\ell_i$，则 $r_i=0$ 又会给出 $u_i=f_i/a_i\le\ell_i$，矛盾。因此此时 $u_i=\ell_i$，且 $r_i=a_i\ell_i-f_i$。

合起来是
$$
u_i=\max\{\ell_i,f_i/a_i\},\qquad r_i=\max\{a_i\ell_i-f_i,0\}
\quad(i=1,\ldots,n).
$$
这些值逐项满足式 (1.4)。其中 $f_i>a_i\ell_i$ 时非接触；$f_i<a_i\ell_i$ 时接触且反力为正；$f_i=a_i\ell_i$ 时接触但反力为零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 写 $u=\ell+s$，则 $u\in K$ 与 $s\ge0$ 逐坐标等价。由式 (1.1)，
$$
J(\ell+s)=J(\ell)+\tfrac12 s^{\mathsf T}As-(f-A\ell)\cdot s.
$$
常数 $J(\ell)$ 不影响比较能量，因此新问题的矩阵仍为 $A$，下限为零，载荷为 $\widetilde f=f-A\ell$。新残量 $As-\widetilde f=A(\ell+s)-f$ 与原残量相同。

在给定数据下，$A\ell=(3,-3)$，故 $\widetilde f=(-2,1)$。写 $s=(p,q)$，则
$$
r=(2p-q+2,\,-p+2q-1).
$$
若 $q=0$，则 $r_2=-p-1<0$，所以由式 (1.4) 必有 $q>0$，进而 $r_2=0$，即 $q=(p+1)/2$。代回得到 $r_1=(3p+3)/2>0$，故 $p=0$。这样 $s=(0,\tfrac12)$，$r=(\tfrac32,0)$。两向量都逐坐标非负，对应乘积为零，由命题 1.4 与定理 1.5 可知
$$
u=\ell+s=(1,-\tfrac12)
$$
是唯一最小点。第一坐标接触，第二坐标非接触。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 设 $u=(x,y)$。与例 1.6 一样，矩阵满足定理 1.5 的假设。这里的残量为
$$
r=(2x-y-t,\,-x+2y+2).
$$
按式 (1.4) 分情形。

- 若 $x=0$，则 $r_2=2y+2>0$，所以 $y=0$。此时 $r=(-t,2)$，互补系统成立恰好要求 $t\le0$。
- 若 $x>0$、$y=0$，则 $r_1=0$ 给出 $x=t/2$。要求 $x>0$ 且 $r_2=2-t/2\ge0$，恰好是 $0<t\le4$。在这个范围内，$u=(t/2,0)$、$r=(0,2-t/2)$ 确实满足互补系统。
- 若 $x>0$、$y>0$，则两个残量都为零。由 $r_2=0$ 得 $x=2y+2$，代入 $r_1=0$ 得 $3y=t-4$。所以
  $$
  u=\left(\frac{2t-2}{3},\frac{t-4}{3}\right),\qquad r=(0,0).
  $$
  两个坐标严格为正恰好要求 $t>4$；此时互补系统成立。

这些情形覆盖所有可能，定理 1.5 保证每个参数下所求的点都是唯一最小点。接触状态在 $t=0$ 和 $t=4$ 两处改变。$t=0$ 时两个坐标都接触，只有第一残量为零；$t=4$ 时只有第二坐标接触，且第二残量为零。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 由定理 1.5，两解都存在，并且都属于同一个可行集 $K$。记 $d=u_f-u_g$。在载荷为 $f$ 的式 (1.2) 中取 $v=u_g$，在载荷为 $g$ 的式 (1.2) 中取 $v=u_f$，分别得到
$$
(Au_f-f)\cdot d\le0,\qquad (Au_g-g)\cdot d\ge0.
$$
用左边第一式的量减去第二式的量，得到 $(Ad-(f-g))\cdot d\le0$。由式 (1.5) 和柯西–施瓦茨不等式，
$$
\mu\|d\|^2\le d^{\mathsf T}Ad\le(f-g)\cdot d\le\|f-g\|\|d\|.
$$
若 $d=0$，所求不等式直接成立；若 $d\ne0$，除以 $\mu\|d\|>0$ 即得结论。

一维时取 $A=(2)$、$\ell=0$、$f=2$、$g=4$。由练习 1.1 的公式，两个解分别是 $1$ 和 $2$。此时 $\mu=2$，不等式两端都等于 $1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。**

（1）对任意 $z\in\mathbb R^2$，有 $z^{\mathsf T}Az=(z_1-z_2)^2\ge0$，但在非零向量 $(1,1)$ 上取零，因此 $A$ 是半正定的而不是正定的。当 $f=(0,0)$ 时，能量为 $\tfrac12(v_1-v_2)^2$，故最小值为零，所有最小点恰为 $(t,t)$，其中 $t\ge0$。当 $f=(1,1)$ 时，沿可行点 $(t,t)$ 有 $J(t,t)=-2t$。令 $t$ 趋于正无穷可知能量无下界，因而没有最小点。

对这个矩阵，命题 1.2 的等价关系仍成立。必要性的证明只用对称性给出的式 (1.1) 和可行线段，并未用正定性；充分性只需要式 (1.3) 的二次项非负。失去的是对 $v\ne u$ 时能量严格增加的保证，以及定理 1.5 中 $\mu>0$ 给出的远处能量下界。

（2）在 $u=0$ 处，残量 $Au-f=1$。对每个 $v\ge0$，有 $(Au-f)(v-u)=v\ge0$，所以式 (1.2) 成立。但 $J(v)=v-\tfrac12v^2$，于是 $J(3)=-\tfrac32<J(0)=0$。失效的是从变分不等式推回最小性的步骤：式 (1.1) 中的一阶项仍非负，二次项却可能为负，不能再作出式 (1.3) 中最后的非负判断。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 若 $\langle a,z\rangle\le b$，则 $z\in K$，投影就是 $z$。若 $\langle a,z\rangle>b$，令 $\alpha=(\langle a,z\rangle-b)/\|a\|^2$，$p=z-\alpha a$，则 $\langle a,p\rangle=b$。对任意 $v\in K$，
$$
\langle z-p,v-p\rangle=\alpha(\langle a,v\rangle-b)\le0.
$$
由式 (2.1)，$p$ 是最近点。两种情形合起来，
$$
P_Kz=z-\frac{(\langle a,z\rangle-b)_+}{\|a\|^2}a,\qquad t_+=\max(t,0).
$$
对 $F(x)=x-w$，不等式 $\langle u-w,v-u\rangle\ge0$ 恰等价于 $\langle w-u,v-u\rangle\le0$，所以唯一解为 $u=P_Kw$，在上式把 $z$ 换成 $w$ 即可。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 由例题 2.4，逐坐标的不动点条件是 $u_i=\max\{\ell_i,u_i-\tau F_i(u)\}$，其中 $\tau>0$。特别地 $u_i\ge\ell_i$。若 $u_i>\ell_i$，最大值必须由第二项取得，故 $F_i(u)=0$。若 $u_i=\ell_i$，则 $u_i-\tau F_i(u)\le\ell_i=u_i$，等价于 $F_i(u)\ge0$。这正是所述三项互补条件。

反过来，若互补条件成立，$u_i>\ell_i$ 时必有 $F_i(u)=0$，投影最大值等于 $u_i$；$u_i=\ell_i$ 时因 $F_i(u)\ge0$，最大值也为 $u_i$。故得到不动点，由命题 2.6 得到原变分不等式。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 写 $s=\sqrt{L^2-\mu^2}$、$d=x-y$。因为 $\langle Jd,d\rangle=0$ 且 $\|Jd\|=\|d\|$，
$$
\langle F(x)-F(y),d\rangle=\mu\|d\|^2,\qquad
\|F(x)-F(y)\|^2=(\mu^2+s^2)\|d\|^2=L^2\|d\|^2.
$$
于是不等式对每个非零 $d$ 都取等。无约束时投影为恒等，从 $x$ 的更新为 $(1-\tau\mu)x-\tau s Jx$，其平方范数比恰为
$$
(1-\tau\mu)^2+\tau^2s^2=1-2\tau\mu+\tau^2L^2 .
$$
唯一解是 $0$，因为 $\langle F(x),x\rangle=\mu\|x\|^2$ 只在 $x=0$ 可能为零。取 $\tau=2\mu/L^2$，从非零初值出发，范数保持正的常数；取更大的步长，范数严格指数增长。因此不能只用这两个算子界统一把端点或更大的步长纳入收敛条件。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 在 $u$ 的变分不等式中取比较点 $v$，在 $v$ 的变分不等式中取比较点 $u$，分别得到 $\langle F(u),u-v\rangle\le0$、$\langle G(v),u-v\rangle\ge0$。因此
$$
\begin{aligned}
\mu\|u-v\|^2
&\le\langle F(u)-F(v),u-v\rangle\\
&\le \langle G(v)-F(v),u-v\rangle\\
&\le \|G(v)-F(v)\|\,\|u-v\|.
\end{aligned}
$$
若 $u=v$，所求界显然，否则除以末尾的距离即可。对 $G=F-d$，上界是 $\|d\|/\mu$。在 $H=K=\mathbb R$ 取 $F(x)=\mu x$、$G(x)=\mu x-d$，无约束解分别为 $0$ 与 $d/\mu$，故等号取到。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 投影不放大距离，而投影前两个试探点的差为 $(I-\tau A)(x-y)$。由对称矩阵谱定理，$I-\tau A$ 在同一组正交特征基下的特征值为 $1-\tau\lambda_i(A)$，故其算子范数为 $\max_i|1-\tau\lambda_i(A)|$。标量函数 $\lambda\mapsto|1-\tau\lambda|$ 在闭区间 $[\mu,L]$ 上的最大值发生在端点，而且两个端点确是特征值，于是得到所述上界。

对 $\tau>0$，这个上界可写成 $\max\{1-\tau\mu,\tau L-1\}$：其余两项 $1-\tau L$、$\tau\mu-1$ 分别不超过这两个候选之一。两条直线一降一升，最大值在交点最小，故
$$
\tau_{\mathrm{opt}}=\frac{2}{\mu+L},\qquad
q_{\mathrm{opt}}=\frac{L-\mu}{L+\mu}.
$$
两直线都小于 $1$ 当且仅当 $0<\tau<2/L$。当 $\mu<L$，这个充分范围比定理 2.8 的 $0<\tau<2\mu/L^2$ 更宽；因为这里额外知道 $A$ 对称，不能将此改进直接套到练习 2.3 的非对称模型上。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** $F(x)=x^3$ 单调递增，所以 $(F(x)-F(y))(x-y)\ge0$。取 $y=0$ 时，这个乘积与 $|x-y|^2$ 的比为 $x^2$，随 $x\to0$ 趋于零，不存在正的强单调常数。对非零 $u\in K$，取 $v=0$，则 $F(u)(v-u)=-u^4<0$，故唯一解是零。

间隙为 $g_K(z)=\sup_{-1\le v\le1}v^3(z-v)$。先取 $z\ge0$，则 $v<0$ 或 $v>z$ 时乘积非正，最大值可以在 $[0,z]$ 中找。导数是 $v^2(3z-4v)$，所以当 $z>0$ 最大处为 $v=3z/4$，其值是 $(3z/4)^3(z/4)=27z^4/256$。$z=0$ 时最大值为零；对 $z<0$，同时将 $z,v$ 取反，乘积不变。于是
$$
g_K(z)=\frac{27}{256}|z|^4.
$$
若有常数 $C$ 使 $|z|\le Cg_K(z)$ 对每个可行点成立，对非零的 $z$ 除以 $|z|$，令 $z\to0$ 就有 $1\le0$ 的极限矛盾。因此一般的间隙估计不能直接换算成同样阶数的距离估计。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 此时 $F(x_0)=(0,-1)$，第一次试探点 $(1,1/2)$ 已在方盒中，所以 $y_0=(1,1/2)$。再算 $F(y_0)=(1/2,-1)$，第二次从原来的点 $x_0=(1,0)$ 更新，得到 $x_1=(3/4,1/2)$，也已经可行。对 $D=K$，
$$
\sup_{v\in K}\|x_0-v\|^2=\sup_{|v_1|,|v_2|\le1}\bigl((1-v_1)^2+v_2^2\bigr)=5.
$$
所以定理 3.7 给出 $g_K(\bar y_N)\le 5/N$。当 $N=1$，$\bar y_1=y_0$，由例题 3.8 的公式，实际间隙为 $1+1/2=3/2$，确实不超过 $5$。注意此处用于均值的是 $y_0$，不是本轮真正更新后的 $x_1$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 由 $J^2=-I$，一轮更新矩阵是 $(1-\tau^2)I-\tau J$。对任意 $x$，$x$ 与 $Jx$ 正交且等长，所以平方范数倍率为
$$
(1-\tau^2)^2+\tau^2=1-\tau^2+\tau^4
=\left(\tau^2-\tfrac12\right)^2+\tfrac34 .
$$
使倍率最小的步长为 $\tau=1/\sqrt2$，最小的范数倍率为 $\sqrt3/2$。当 $\tau=1$，更新为 $-J$，每轮顺时针旋转直角，非零轨迹以四步为周期而不趋于解。若 $\tau>1$，则 $1-\tau^2+\tau^4=1+\tau^2(\tau^2-1)>1$，每轮范数都乘一个大于 $1$ 的常数，故非零迭代发散。这不和定理 3.7 在端点步长的均值估计矛盾：对固定有界比较集的均值估计和逐点收敛本来就是两件事。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 取任意 $\tau>0$。推论 2.3 保证 $P_K$ 连续，故 $T_\tau(x)=P_K(x-\tau F(x))$ 是从 $K$ 到 $K$ 的连续映射。有限维中非空闭有界的 $K$ 紧，且有凸性。Brouwer 定理的紧凸集形式（若必要，在 $K$ 的仿射包内使用）保证 $T_\tau$ 至少有一个不动点。命题 2.6 把它识别为变分不等式解；这个存在性论证本身不需要单调性。

取无界的 $K=\mathbb R$、$F(x)=1$。该常值映射连续、单调且满足任意正常数的 Lipschitz 上界。对任取的候选 $u$，使用 $v=u-1$ 就有 $F(u)(v-u)=-1<0$，所以不存在解。这说明定理 3.4 在无界集上的有解假设不能凭单调和 Lipschitz 条件删掉。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 在式 (3.2) 取 $v=u$。强单调和 $u$ 的变分不等式给出
$$
\langle F(y_k),y_k-u\rangle\ge
\langle F(u),y_k-u\rangle+\mu\|y_k-u\|^2\ge\mu\|y_k-u\|^2.
$$
记 $d=\min\{1-\tau L,2\tau\mu\}>0$。将这项与式 (3.2) 中的 $\|x_k-y_k\|^2$ 项合并，丢掉还剩的非负改进量 $(1-\tau L)\|y_k-x_{k+1}\|^2$，得
$$
\|x_{k+1}-u\|^2
\le\|x_k-u\|^2-d\bigl(\|x_k-y_k\|^2+\|y_k-u\|^2\bigr).
$$
由 $\|x_k-u\|^2\le2(\|x_k-y_k\|^2+\|y_k-u\|^2)$，代入就有题中的界。因为 $0<d\le1-\tau L<1$，平方距离每步由一个严格小于 $1$ 的常数控制；反复运用得到线性收敛。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 因 $\int_0^L v'=0$，
$$
v(x)=\int_0^L \left(\mathbf 1_{(0,x)}(t)-\frac{x}{L}\right)v'(t)\,dt .
$$
括号内的函数记为 $k_x$，它的积分为零，且
$$
\|k_x\|_2^2=x(1-x/L)^2+(L-x)(x/L)^2=\frac{x(L-x)}{L}.
$$
故点值泛函的范数至多为 $\sqrt{x(L-x)/L}$。取 $v(t)=\int_0^t k_x(s)\,ds$，它属于 $V$ 且不为零，Cauchy–Schwarz 正好取等。对 $x$ 取最大值得 $\|v\|_\infty\le\frac{\sqrt L}{2}\|v\|_V$；在 $x=L/2$ 处用刚才的函数取等，因此嵌入的范数是 $\sqrt L/2$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 取连接 $(0,0),(c,h),(L,0)$ 的两段折线
$$
u(x)=\begin{cases} hx/c,&x\le c,\\ h(L-x)/(L-c),&x\ge c.\end{cases}
$$
左侧障碍从 $c-d$ 开始上升，斜率 $h/d$ 大于该折线的左斜率 $h/c$；它们在 $c$ 取同高，所以在 $c-d\le x<c$ 折线严格高于障碍。右边比对两条降线，或将 $x$ 换成 $L-x$ 作同一推理，也得严格不等式；在障碍支撑外的内部点，折线为正。故 $u$ 唯一的内部接触点是 $c$。对任意 $\phi\in V$，分段积分得
$$
a(u,\phi)=\frac h c\bigl(\phi(c)-\phi(0)\bigr)
-\frac h{L-c}\bigl(\phi(L)-\phi(c)\bigr)
=h\left(\frac1c+\frac1{L-c}\right)\phi(c).
$$
取 $\phi=v-u$，对 $v\in K_\psi$ 有 $\phi(c)\ge0$，故由定理 4.1，$u$ 确是唯一解。

若这个反力等于 $\int_0^L \lambda\phi$ 且 $\lambda\in L^2$，取一列在 $c$ 处值为 $1$、支撑缩到 $c$ 的非负尖顶函数 $\phi_\epsilon$。每个都在 $V$ 中，且 $\|\phi_\epsilon\|_2\le\sqrt{2\epsilon}\to0$。Cauchy–Schwarz 迫使积分趋于零，但已算出的反力在每个 $\phi_\epsilon$ 上都是同一个正数，矛盾。所以这里的反力只能通过点值等更一般的泛函表示，而不是平方可积密度。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 取 $\eta=(u_1-u_2)_+\in V$。则 $u_1-\eta=\min(u_1,u_2)$ 不低于 $\psi_1$，因为 $u_1\ge\psi_1$ 且 $u_2\ge\psi_2\ge\psi_1$；$u_2+\eta=\max(u_1,u_2)$ 也不低于 $\psi_2$。两者都是合法试探函数。代入两个变分不等式有
$$
a(u_1,\eta)\le\int_0^L f_1\eta,\qquad
a(u_2,\eta)\ge\int_0^L f_2\eta.
$$
相减，并用正部导数公式，得到 $\|\eta\|_V^2=a(u_1-u_2,\eta)\le\int_0^L(f_1-f_2)\eta\le0$。因此 $\eta=0$，即 $u_1\le u_2$ 处处成立。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 无障碍解为 $w(x)=(F/2)x(1-x)$。令 $B=1/4-c>0$、$\beta=1-F/2$，去载荷后的障碍为 $g(x)=\beta x(1-x)-B$。$w$ 可行恰当且仅当 $\beta\le4B$：必要性只需在中点代入；充分性在 $\beta\ge0$ 时由 $x(1-x)\le1/4$，在 $\beta<0$ 时由 $x(1-x)\ge0$。所以临界载荷 $F_*=8c$。当 $F=F_*$ 时，$u=w$，仅在 $x=1/2$ 接触，反力为零；$F>F_*$ 时 $u=w$、没有接触，反力仍为零。

若 $F<F_*$，则 $\beta>4B>0$。取 $a=\sqrt{B/\beta}\in(0,1/2)$，令
$$
z(x)=\begin{cases}
\beta(1-2a)x,&0\le x\le a,\\
\beta x(1-x)-B,&a\le x\le1-a,\\
\beta(1-2a)(1-x),&1-a\le x\le1 .
\end{cases}
$$
它与 $g$ 在中段重合，左端直线比 $g$ 高 $\beta(x-a)^2$，右端由对称性得到。接点导数连续且 $z''=-2\beta$ 仅在中段、段外为零。因此 $u=w+z$ 可行，对任意 $v\in K_\psi$，其残量在 $v-u$ 上的值为 $2\beta\int_a^{1-a}(v-\psi)\ge0$，所以它是唯一解。接触集为 $[a,1-a]$，反力泛函为 $\mathscr R(v)=2\beta\int_a^{1-a}v(x)\,dx$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 记 $b$ 为连接共同端点值的仿射函数，设 $d_i=\psi_i-b\in V$，则 $K_{\psi_i}=d_i+K_b$。投影公式改写为
$$
P_{K_{\psi_i}}w_i=d_i+P_{K_b}(w_i-d_i)
=w_i-(\operatorname{Id}-P_{K_b})(w_i-d_i).
$$
对任意 $x,y\in V$，令 $p=P_{K_b}x-P_{K_b}y$。由推论 2.3，$\|p\|_V^2\le a(p,x-y)$，故
$$
\|(x-y)-p\|_V^2=\|x-y\|_V^2-2a(p,x-y)+\|p\|_V^2\le\|x-y\|_V^2.
$$
所以固定同一个无障碍解 $w$ 时，上面的投影公式说明改变障碍使解的变化不超过 $\|d_1-d_2\|_V$。固定同一个障碍时，推论 2.3 说明改变 $w$ 使解的变化不超过 $\|w_1-w_2\|_V$。依次改变这两项并用三角不等式，即得所求。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 两个内部节点的帽函数面积均为 $1/3$，网格步长为 $1/3$，故
$$
A=\begin{pmatrix}6&-3\\-3&6\end{pmatrix},\qquad F=(-1,-1)^{\mathsf T}.
$$
若两个节点都贴障碍，$U=(1/2,0)^{\mathsf T}$，此时第二残量为 $-3/2+1=-1/2<0$，不能满足互补条件。令第一点取 $1/2$，第二点离开障碍，其残量必须为零，于是 $-3/2+6U_2+1=0$ 得 $U_2=1/12$。此时第一残量为 $3-1/4+1=15/4$，因此 $R=(15/4,0)^{\mathsf T}$，两个节点的间隙为 $(0,1/12)^{\mathsf T}$。间隙和残量均非负，互补成立，故这组节点值加上两端的零值所确定的折线，就是唯一离散解。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 障碍本身连续凹且两端为零，故 $u=\psi$。$I_{\mathcal T}\psi$ 的折线斜率不增，亦为凹函数，所以是插值障碍自己的最小凹上界。由定理 5.1，$u_{\mathcal T}=I_{\mathcal T}\psi$。记 $D=m_--m_+>0$。只有包含 $c$ 的网格段与原障碍不同，其插值斜率为 $(a m_-+b m_+)/(a+b)$。于是误差在 $[r,c]$ 的斜率为 $bD/(a+b)$，在 $[c,s]$ 的斜率为 $-aD/(a+b)$。由此
$$
\|u-u_{\mathcal T}\|_V^2
=a\left(\frac{bD}{a+b}\right)^2+b\left(\frac{aD}{a+b}\right)^2
=\frac{ab}{a+b}D^2,\qquad
\|u-u_{\mathcal T}\|_\infty=\frac{ab}{a+b}D .
$$
后一极值在 $c$ 取得。若在一列等分网格上 $a,b$ 均占该段固定正比例，则 $a+b=h$，两种范数误差分别与 $h^{1/2}$、$h$ 成正比。例如尖点在中点、等分段数不断取奇数时即如此。该障碍的斜率有跃变，不满足定理 5.2 中光滑误差率的假设。若某一网格把 $c$ 直接取为节点，插值就精确，不能用这一特例替代一般误差率。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** $z_{\mathcal T'}$ 是连续凹函数，在所有粗网格节点处不低于 $g$。由凹性，它位于粗网格上相邻节点的 $g$ 值连线之上，也就是 $z_{\mathcal T'}\ge I_{\mathcal T}g$。由粗网格最小凹上界的定义，$z_{\mathcal T'}\ge z_{\mathcal T}$；而 $z_{\mathcal T'}\le z$ 已见定理 5.1。若 $f\ge0$，$w''=-f\le0$，所以 $w$ 凹。细网格插值不超过 $w$，在粗节点与粗插值相同，且细网格折线本身凹（相邻网格段的平均斜率不增），故 $I_{\mathcal T}w\le I_{\mathcal T'}w\le w$。与刚才的 $z$ 比较相加，即得 $u_{\mathcal T}\le u_{\mathcal T'}\le u$。

在 $[0,1]$ 上取 $f=-2,\psi=-1$，则 $w(x)=x^2-x\ge-1/4>-1$，障碍在连续问题中不生效。$g<0$，且各插值 $I_{\mathcal T}g<0$，故 $z=z_{\mathcal T}=0$。$u_{\mathcal T}=I_{\mathcal T}w$，而 $w$ 严格凸，它的弦处处不低于 $w$、加密所得的诸弦处处不高于粗弦。所以 $u_{\mathcal T}\ge u_{\mathcal T'}\ge u$，新增内部节点所在处第一个不等号严格。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** $\psi$ 本身是凹函数且两端为零，故 $u=\psi$。其节点插值也凹，恰为插值障碍的最小凹上界，故 $u_{\mathcal T}=I_{\mathcal T}\psi$。记 $h=1/N$。在任意网格段 $[r,s]$ 上，误差是 $(x-r)(s-x)$，峰值为 $h^2/4$。其导数为 $r+s-2x$，在这一段平方积分为 $4\int_{-h/2}^{h/2}t^2\,dt=h^3/3$。对 $N$ 段求和得到
$$
\|u-u_{\mathcal T}\|_V=\frac h{\sqrt3},\qquad
\|u-u_{\mathcal T}\|_\infty=\frac{h^2}{4}.
$$
定理 5.2 的一致误差上界是 $h^2\|\psi''\|_\infty/8=h^2/4$，恰好达到。这个例子中，所有节点上的误差都为零，最大误差却在每段的中点。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 从原障碍与改动后的障碍分别减去同一个无障碍解的节点值，再将两组数据线性插值，得到 $g_1,g_2$。每个网格段上的差是仿射的，端点差绝对值不超过 $\delta$，故 $\|g_1-g_2\|_\infty\le\delta$。令 $z_1,z_2$ 为两条最小凹上界。$z_1+\delta$ 是 $g_2$ 的凹上界并且端点非负，故 $z_2\le z_1+\delta$；交换二者同得 $z_1\le z_2+\delta$。按定理 5.1，加回同一个 $I_{\mathcal T}w$ 后，两解的一致误差与 $\|z_1-z_2\|_\infty$ 相同，所以不超过 $\delta$。

取 $[0,1]$、网格 $(0,1/2,1)$、$f=0$。原节点障碍全为零，离散解是零；只把中点障碍提高到 $\delta>0$，离散解就是连接 $(0,0),(1/2,\delta),(1,0)$ 的凹折线。两解在中点差为 $\delta$，达到该界。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** 在单位球，$-\Delta\psi=2d$。若 $F\le2d$，令 $u=\psi$、$\lambda=2d-F$；此时方程、非负反力和互补关系均成立。若 $F>2d$，令 $u=(F/(2d))\psi$、$\lambda=0$；因 $\psi>0$ 于球内，有 $u>\psi$，且 $-\Delta u=F$。由命题 6.3，两者分别是唯一解。$F<2d$ 时内部整片接触并有正反力；$F=2d$ 时仍整片接触但反力处处为零；$F>2d$ 时内部没有接触，反力也为零。接触不等价于存在正反力，边界因迹固定所以不作为内部接触区来区分。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 两个解都在同一可行集，因此在第一条（6.1）用 $v=u_2$、在第二条用 $v=u_1$，然后相加。置 $w=u_1-u_2$，得到
$$
\mathfrak a(w,w)\le(f_1-f_2,w)\le\|f_1-f_2\|_2\|w\|_2
\le C_P\|f_1-f_2\|_2\|\nabla w\|_2 .
$$
若 $\|\nabla w\|_2=0$，所求界已成立；否则除以它即得结论。这里不需知道接触区，也不需 $f_1-f_2$ 有固定符号。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 展开 $\psi=1-2r^2+r^4$，由 $\Delta r^2=2d$、$\Delta r^4=4(d+2)r^2$，得到
$$
-\Delta\psi=4d-4(d+2)r^2.
$$
在 $\sqrt{d/(d+2)}<r<1$ 的开壳上此函数严格负。取非零的非负光滑测试函数 $w$ 紧支撑在这壳上，则 $\langle-\Delta\psi,w\rangle<0$。如果 $u=\psi,f=0$，这会违背反力正性。所以障碍虽是可行形状，却不能在需要负反力的区域维持为解，仍须由最小能量选择另一形状。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 球内 $\nabla\widetilde u=-2x$，球外为零。对光滑测试函数 $w$，在 $B_R$ 分部积分，
$$
\langle-\Delta\widetilde u,w\rangle
=2d\int_{B_R} w-2R\int_{\partial B_R}w\,dS.
$$
因此球面项是负的面积测度，来自内侧外法向导数 $-2R$ 与外侧零导数不匹配。选择非负光滑 $w_\delta$，取值不超过 $1$，在 $\partial B_R$ 上恒为一，支撑留在 $|r-R|<\delta$ 的薄层内。球内的体积分随 $\delta\to0$ 趋于零；对任何 $f\in L^2$，$|(f,w_\delta)|\le\|f\|_2|\operatorname{supp}w_\delta|^{1/2}\to0$。而反力测试的球面项始终是 $-2R|\partial B_R|<0$。故 $\langle-\Delta\widetilde u-f,w_\delta\rangle<0$ 于充分小的 $\delta$，不满足（6.2）。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** 因 $u$ 的迹为零、$v$ 的迹非负，Sobolev 正部截断 $w=(u-v)_+$ 的迹为零，故 $w\in H_0^1$。$u-w=\min(u,v)$ 仍在 $H_0^1$，也仍不低于 $\psi$。把它代入（6.1）得到 $\mathfrak a(u,w)\le(f,w)$，而 $v$ 的弱超解性质给 $\mathfrak a(v,w)\ge(f,w)$。作差再用截断导数公式，得 $\|\nabla w\|_2^2=\mathfrak a(u-v,w)\le0$，故 $w=0$。原解由（6.2）自身已经是非负反力的超解；这个比较说明它确是这些超解中的最小者。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 因 $u_\epsilon\le0$，反力等于 $-u_\epsilon/\epsilon$，即
$$
\lambda_\epsilon(x)=G\left(1-\frac{\cosh((x-L/2)/\sqrt\epsilon)}
{\cosh(L/(2\sqrt\epsilon))}\right).
$$
积分分子时原函数是 $\sqrt\epsilon\sinh((x-L/2)/\sqrt\epsilon)$，故
$$
\int_0^L\lambda_\epsilon(x)\,dx
=GL-2G\sqrt\epsilon\,\tanh(L/(2\sqrt\epsilon)).
$$
对 $0<x<L$ 固定，分子指数增长的速率小于分母，因为 $|x-L/2|<L/2$，所以比值趋于零、反力趋于 $G$。在两端，反力却对每个 $\epsilon$ 都为零。因而在闭区间上不可能一致趋于常数 $G$；体积分仍趋于 $GL$，因为端点附近的偏差只占趋小的区域。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 由 $g-f\le0$ 得 $M=0$。定理 7.2 此时直接给 $\lambda_\epsilon=0$ 且 $u=u_\epsilon$，因此（7.1）退回无约束的弱 Poisson 方程。反过来，如果无约束解 $z$ 已在 $\mathcal K$ 中，$z$ 同时使基础能量最小、使罚能为零，而其他函数的基础能量不可能更低、罚能也非负。所以 $z=u=u_\epsilon$ 对所有 $\epsilon$ 成立。不需要 $M=0$；在给出的区间例子，$f=0$ 的无约束解为零而 $\psi\le0$，它已可行。另一方面 $g=-\psi''=2-12x+12x^2$ 在近端处为正，所以 $M>0$。这是上界不总取等的例子。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 记 $w=(u_{\epsilon_2}-u_{\epsilon_1})_+$，在 $w>0$ 处有
$(\psi-u_{\epsilon_2})_+\le(\psi-u_{\epsilon_1})_+$；再因 $\epsilon_2>\epsilon_1$ 且两量非负，得到 $\lambda_{\epsilon_2}\le\lambda_{\epsilon_1}$。用 $w$ 测试两个方程的差，载荷抵消，给出
$$
\|\nabla w\|_2^2=\int(\lambda_{\epsilon_2}-\lambda_{\epsilon_1})w\le0 .
$$
故 $u_{\epsilon_2}\le u_{\epsilon_1}$，且命题 7.1 又给二者都不超过原解。这是从下方接近原障碍解的一种单调性。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 由弱方程相减，$\langle\lambda-\lambda_\epsilon,w\rangle=\int\nabla(u-u_\epsilon)\cdot\nabla w$。按以 $\|\nabla w\|_2$ 为准的对偶范数，Cauchy–Schwarz 给不等式；若 $u-u_\epsilon\ne0$，选 $w=u-u_\epsilon$ 再归一化便取等，所以
$$
\|\lambda-\lambda_\epsilon\|_{H^{-1}}=\|\nabla(u-u_\epsilon)\|_2
\le \tfrac12\sqrt\epsilon\,\|\lambda\|_2 .
$$
在 $(0,\pi)$，令 $g_n(x)=\sin(nx)$，$\|g_n\|_2=\sqrt{\pi/2}$ 恒定。但 $v_n(x)=\sin(nx)/n^2$ 是 $-\Delta v_n=g_n$ 的零迹解，用同样的对偶计算得 $\|g_n\|_{H^{-1}}=\|v_n'\|_2=\sqrt{\pi/2}/n\to0$。因此在弱范数中的量变小，不意味着在强范数中也变小。这只排除从范数关系直接推断，不判断这个具体罚问题是否还有更强收敛性质。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 对固定 $\psi$，函数 $r\mapsto(\psi-r)_+/\epsilon$ 关于 $r$ 非增，故逐点有 $(\lambda_{\epsilon,1}-\lambda_{\epsilon,2})(u_{\epsilon,1}-u_{\epsilon,2})\le0$。设 $w=u_{\epsilon,1}-u_{\epsilon,2}$，两式作差以 $w$ 测试，就有
$$
\|\nabla w\|_2^2
=(f_1-f_2,w)+\int(\lambda_{\epsilon,1}-\lambda_{\epsilon,2})w
\le C_P\|f_1-f_2\|_2\|\nabla w\|_2.
$$
零梯度时直接成立，否则约去梯度范数。这一步只利用罚力差乘位移差的符号，不使用罚映射的 Lipschitz 常数 $1/\epsilon$，所以稳定性没有随罚得更重而变差。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** $g=-\psi''=2$。如果 $w>0$ 在 $a<x<1$ 成立，间隙方程给 $w''=g-f=-x$。匹配 $w(a)=w'(a)=0$ 后，
$$
w(x)=-\frac{x^3}{6}+\frac{a^2 x}{2}-\frac{a^3}{3}.
$$
在 $x=1$ 处它等于 $-(1-a)^2(2a+1)/6$，故 $-1<a<1$ 的唯一候选是 $a=-1/2$。此时在右区 $w(x)=(1-x)(2x+1)^2/24$，严格大于零。令左区 $w=0$，取 $u=\psi+w$，则两端为零，且在接点 $w,w'$ 连续，分布二阶导数不含接点的原子。左区有 $-u''=g$，右区有 $-u''=f$，于是 $\lambda=-x\mathbf1_{(-1,-1/2]}$ 非负，在 $w>0$ 的地方为零。由弱互补条件，验证成功，也由唯一性排除了其他不同的解。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 对紧支撑光滑 $\varphi$，对局部线性段积分得 $\int_{-1}^1 v\varphi'=-\int_0^1\varphi$，故 $v'=\mathbf1_{(0,1)}$，属于 $L^2$。但 $\langle v'',\varphi\rangle=-\int_0^1\varphi'=\varphi(0)$，所以二阶导数是 $\delta_0$，不是 $L^\infty$ 或 $L^2$ 密度。事实上若它是有界密度，将一片在零点取值一的光滑测试缩到零点附近，积分会趋零，点质量的配对始终为一。这不是第八章模型的障碍解；它只说明不能从 $H^1$ 和两侧各自的方程自动排除接点分布。第七章的反力界和本章的二阶弱导数恰好补上了所缺的信息。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 写开集 $(0,1)\setminus K$ 为两两不交的开区间 $I_j=(a_j,b_j)$ 的并（每个区间含一个有理数，所以至多可数）。取 $\beta_j$ 在 $I_j$ 内严格正、在其外为零，并且光滑，如在 $I_j$ 内取 $\exp(-1/((x-a_j)(b_j-x)))$，在其余处为零。端点的任意阶单侧导数趋零，因为指数衰减快过所有有限次幂。给各项乘正数
$$
c_j=\frac{2^{-j}}{1+\max_{0\le k\le j}\|\beta_j^{(k)}\|_\infty}\qquad(j\ge1).
$$
对固定导数阶 $k$，从 $j\ge k$ 开始有统一可和的 $2^{-j}$ 界，故 $u=\sum_j c_j\beta_j$ 光滑，且各阶导数可逐项相加。有限多个区间时不用收敛论证。$u\ge0$、在两个区间端点处为零；在 $(0,1)$ 中，它恰在 $K$ 上为零。置 $f=-u''$，它光滑有界，$\lambda=0$ 使方程和互补条件成立，故 $u$ 确是零障碍的唯一解。可任选 $K$ 表明，在没有额外非退化条件时，接触集不由数据光滑性或零反力单独决定。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 由假设 $\lambda\in L^2$ 与 $w\in H_0^1\subset L^2$，互补配对为 $\int\lambda w=0$，仍推出 $\lambda=0$ 于 $D=\{w>0\}$。现有 $\Delta w=g-f-\lambda\in L^2$，引理 8.2 给出局部 $H^2$，引理 8.1 则给 $\Delta w=0$ 于 $C=\{w=0\}$，故 $\lambda=g-f$ 于 $C$。非负性照样给 $\lambda\le(g-f)_+$，代回得到间隙方程。证明是从给定的 $L^2$ 反力出发，不是反力存在与正则性的独立定理。确实也不能由这些假设得 $L^\infty$：在 $(0,1)$ 取 $u=\psi=0$、$f=-x^{-1/4}$，则 $\lambda=x^{-1/4}$ 可平方积分但无界，方程和互补都满足。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 令 $p(x)=c(r^2-|x-x_0|^2)/(2d)$，它在球面为零且 $-\Delta p=c$。由原弱方程 $-\Delta w=f+\lambda-g\ge c$，故 $-\Delta(p-w)\le0$。因为 $w\in H^1$ 且 $w\ge0$，球面上的迹非负，$(p-w)_+$ 属于该球的 $H_0^1$。以此作非负测试得到 $\int|\nabla(p-w)_+|^2\le0$，所以 $(p-w)_+=0$，得所需结论。球内 $p>0$，因此 $w>0$ 几乎处处，反力为零；(8.1) 也禁止 $g-f<0$ 的这片区域有正测度的接触集，两结论相容。屏障法还给出了离障碍的量。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** $w_1$ 在 $x_d$ 趋于 $r$ 时趋于 $c r^2/2$，因为 $x_d\le |x|<r$，所以这是球内上确界。接触集为 $x_d\le0$，由反射对称与超平面测度零，体积分数是 $1/2$。$w_2$ 的上确界是 $c r^2/(2d)$，接触集仅原点，体积分数为零。两者都满足 (9.3) 的二次下界，即使看见了同一幂次，也没有测到接触集体积分数或边界形状。$d=1$ 时两个上确界甚至相等，接触集依然不同。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** $u$ 非负、两端为零，在零点处连同一阶导数都与左侧零函数接合，故它的分布二阶导数没有原子。对 $x>0$，$u''=12x^2-20x^3$；对 $x<0$ 为零。取题设 $f=-u''$，$\lambda=0$，就满足方程和互补条件，因此是唯一障碍解。$u'(x)=x^3(4-5x)$ 在 $0<x<4/5$ 为正，故对 $0<r<4/5$，$\sup_{(-r,r)}u=r^4(1-r)$。另一方面 $g-f=u''>0$ 在 $0<x<3/5$ 成立，却趋于零，任一靠近自由边界的球里本性下确界为零。于是没有定理 9.3 要求的正 $c_0$，而且 $\sup u/r^2=r^2(1-r)\to0$，确证二次下界会失败。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 取放大后区域内的紧支撑光滑测试 $\varphi$，令 $\widetilde\varphi(x)=\varphi((x-x_0)/r)$。则
$$
\int w_r(y)\Delta_y\varphi(y)\,\mathrm dy
=r^{-d}\int w(x)\Delta_x\widetilde\varphi(x)\,\mathrm dx
=\int b(x_0+ry)\mathbf1_{\{w_r(y)>0\}}\varphi(y)\,\mathrm dy .
$$
第一步用 $dx=r^d\,dy$，以及 $(\Delta\varphi)((x-x_0)/r)=r^2\Delta_x\widetilde\varphi(x)$。第二步用原间隙方程和反向换元。故放大后的 $\Delta_y w_r=b(x_0+ry)\mathbf1_{\{w_r>0\}}$，悬空区是 $(D-x_0)/r$。两个模型都满足 $w(ry)=r^2w(y)$ 对 $r>0$，在原点放大时它们不变。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** $b=g-f=0$ 在该球内，间隙方程说明 $\Delta w=0$，不管球内如何接触。Weyl 引理使 $w$ 调和，而 $w\ge0$。若某个内点的值为零，调和平均值性质给以该点为中心的每个足够小球上积分为零。由于非负且连续，函数在该邻域恒为零。这样同一球里的零点集既闭又开，因球连通，非空时整个球都为零；否则处处正。只用了内部平均值，完全无需球面数据。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 令 $s=x-1/2$，悬空部分为 $0<s<r$，在那里 $b=4-6x=1-6s$，故本性下确界是 $1-6r>0$。$w=\tfrac12s^2-s^3$，其导数 $s(1-3s)>0$ 在此区间成立，左半球间隙为零。故上确界的精确值是 $(1/2-r)r^2$。因 $d=1$，(9.3) 的保证值为 $(1-6r)r^2/2$，与精确值的比是 $(1-6r)/(1-2r)$，随 $r\downarrow0$ 趋于一。这里界能渐近达到，是因为一侧的曲率趋于同一个正数，且一维半线模型与球形屏障的系数一致。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 若第二点接触，$w_2=0$，自由的第一点满足 $2w_1=1$，故 $w=(1/2,0)$。乘矩阵并减去 $b$ 得 $r=(0,3/2)$，符号与互补全满足。若两点都自由，就需 $Aw=b$，解为 $(0,-1)$，第二点间隙为负，故这个候选不可行。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $Ag=(1,1)$，故 $b=f-Ag=(1,-2)$，与例 10.3 相同。于是 $u=g+w=(3/2,1)$；反力可在平移坐标中算 $Aw-b=(0,3/2)$，等于 $Au-f$。原坐标只有第二点位移等于障碍值。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $F=\{1\},S=\{2\}$，$a=1/2,c=3/2,M=1/2,L=1$。所以 $a/M=1$、$c/(1+LM)=(3/2)/(3/2)=1$，定理保证 $\|\Delta b\|_\infty<1$ 内名单不变。指定扰动给 $b'=(5/4,-9/4)$，仍用 $w_2'=0$，求 $w_1'=5/8$，$r_2'=-5/8+9/4=13/8$，$r_1'=0$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $w=0$ 时 $r=-b=(0,1)$，满足互补；退化的是第一点，$w_1=r_1=0$。把 $b_1$ 改为 $\delta\in(0,1/2)$ 时，试第一点自由得 $w_1=\delta/2>0$、$w_2=0,r_2=1-\delta/2>0$，从而仅第二点接触。若 $\delta\in(-1/2,0)$，保留 $w=0$ 给 $r=(-\delta,1)>0$，两点都接触。任意小的载荷改动就能改变严格状态。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 方程 $r_i=a_iw_i-b_i$ 配上符号与互补，逐坐标给 $w_i=\max(b_i,0)/a_i$、$r_i=\max(-b_i,0)$。$b_i>0$ 时有正间隙零反力，$b_i<0$ 时有零间隙正反力；$b_i=0$ 时二者都零，正好是退化情形。代入三种取值都满足 (10.2)，故由唯一性确为解。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $J(1,0)=\frac12(2)-1=0$。$b+r=(1,-1)$，解出 $v=(1/3,-1/3)$，所以 $D(r)=-\frac12(1,-1)\cdot(1/3,-1/3)=-1/3$，间隙为 $1/3$。用 (11.2) 时 $w-v=(2/3,1/3)$，经 $A$ 加权的范数平方为 $2/3$，而 $r^{\mathsf T}w=0$，也得 $1/3$。因此真实能量范数误差至多 $\sqrt{2/3}$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $Aw-b=(-1,2)$，故 $r=(0,2)$，残量 $e=(-1,0)$，互补项为零。由 $\alpha=1$，(11.4) 给上界 $1/2$。精确地，$b+r=(1,0)$，$v=(2/3,1/3)$，于是 $D=-1/3$，$J(0)=0$，实际配对间隙为 $1/3$。只用矩阵下谱界免去一次求逆，但证书相应宽松。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** $A(1,1)=(1,1)$，再减 $b=(1,-2)$ 恰得 $(0,3)=r$，所以平衡残量为零。因 $v=A^{-1}(b+r)=w$，(11.2) 的平方项为零，但 $r^{\mathsf T}w=3$，故配对间隙为 $3$。精确的互补要求 $w_2r_2=0$，而这里 $1\cdot3>0$，所以不能是精确解。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** $Aw-b=(0,6)$ 已非负，取正部即 $r=(0,6)$。平衡残量零，故间隙恰等于 $r^{\mathsf T}w=6$，给误差界 $\sqrt{12}$。对角系统的精确解是 $w_*=(1,0)$，故误差向量为 $(0,1)$，真实能量范数是 $\sqrt3$。近似反力合法但较松，间隙证书不必等于真实误差。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 真反力满足 $A^{-1}(b+r_*)=w_*$。把它代入 (11.2)，得到 $2(J(w)-D(r_*))=\|w-w_*\|_A^2+2r_*^{\mathsf T}w$，左边就是证书右端的平方。因为 $r_*,w$ 都非负，额外项为零恰当且仅当每个真反力为正的节点上候选间隙仍是零；此时证书精确。候选并不必须在其余节点上已经等于真实解。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** $w_0=(2,0,0)$，$r_0=(0,0,1)$；第一坐标自由，第三固定，第二弱接触。故 $C=\mathbb R\times[0,\infty)\times\{0\}$，$v(h)=(h_1,(h_2)_+,0)$。直接看 $w(b)$ 是逐坐标正部；若 $\|h\|_\infty<1$，第一坐标所受的载荷仍正，第三仍负，所以这时精确增量就是 $v(h)$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 直接验算 $w_0=(1,0)$、$r_0=(0,0)$。因此 $v_1$ 自由、$v_2\ge0$，首行平衡给 $v_1=(p+v_2)/2$。第二行的增量反力是 $(3/2)v_2-(q+p/2)$，故
$$
v_2=\frac23(q+p/2)_+,\qquad v_1=\frac{p+v_2}{2}.
$$
第二节点沿该方向离开障碍当且仅当 $q+p/2>0$。这说明只看载荷的第二坐标是不够的：矩阵的非对角元会传递第一坐标的变化。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 对 $f(t)=f+t g,\ \psi(t)=\psi+t\eta$，有效载荷变为 $b_0+t(g-A\eta)$。按定理 12.2，$w$ 的方向响应为 $v(g-A\eta)$，因此 $z$ 的响应为 $\eta+v(g-A\eta)$。本例 $g-A\eta=(1,-2)$；习题 12.2 给 $v_2=0,\ v_1=1/2$，于是 $z$ 的响应为 $(1/2,1)$。第二个间隙不变，不等于第二个物理位置不变：它跟着升起的障碍一起走。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 记 $F=J_{\mathrm{free}}$、$S=J_{\mathrm{fixed}}$。条件是 $v_S=0$ 与 $A_{FF}v_F=h_F$，故矩阵为
$$
\begin{pmatrix} A_{FF}^{-1}&0\\0&0\end{pmatrix}.
$$
若 $F$ 非空，由 $A$ 正定知其主子块 $A_{FF}$ 对称正定，逆亦如此；因此整体矩阵对称半正定且秩为 $|F|$。若 $F$ 为空，不需解空线性系统，$v=0$，秩为零。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 对增量 $h=(2t,-t\pm t^2)$，有 $q+p/2=\pm t^2$。由习题 12.2 的公式和局部精确性，
$$
w_+(t)=(1+t+t^2/3,\ 2t^2/3),\qquad
w_-(t)=(1+t,\ 0).
$$
第二坐标反力在正支为零，在负支为 $t^2$。两支的一阶响应都为 $(1,0)$；对弱节点，一阶间隙与一阶反力都为零，二阶方向才决定该节点是离开，还是压住障碍。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 各行按 $D$ 重组后，
$$
J_D=\begin{pmatrix}1+d_1&-d_1\\-d_2&1+d_2\end{pmatrix},
\qquad \det J_D=1+d_1+d_2.
$$
由于两个权重都非负，行列式至少是 $1$。这也展示了为什么非对称的选行矩阵仍可能完全可逆；不用硬把它称为对称正定矩阵。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 算得 $b+(I-A)c=(0,1)$。在该载荷下无约束解为 $(1/3,2/3)$，两坐标非负，所以也是约束解。故 $F^{-1}(c)=(4/3,-1/3)$。回代得 $Ay-b=(1,-1)$，与 $y$ 逐坐标取 min 正好为 $c$，即使 $y$ 本身并不全可行。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 基准解 $w^*=(1,0)$。对 $y=(1+s,s)$，反力向量为 $(s,s)$，因此首行严格选反力，次行完全打平。故 $D=\operatorname{diag}(1,d_2)$，$d_2$ 可为任意 $[0,1]$ 中的数；$F(y)=(s,s)$。利用习题 13.1 的矩阵，
$$
J_D\binom{s}{s}=\binom{s}{s}=F(y).
$$
所以校正量就是 $(s,s)$，更新后恰为 $(1,0)$。这个特例沿所给直线甚至不需要 $s$ 小。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 第一分量的反力是 $y_1+1$，互补只容许 $y_1=0$。第二分量反力是 $1-y_2$，互补给 $y_2=0$ 或 $y_2=1$。在 $y=(0,1/2)$，第二行的间隙与反力都是 $1/2$，可选 $d_2=1/2$；该行系数为 $1-d_2-d_2=0$，所以 $J_D$ 奇异，且第二行残量仍为 $1/2$。引理 13.2 最后由 $v^\mathsf TAv\le0$ 推出 $v=0$ 的步骤，在此失效；这个例子也没有严格凸性保障唯一解。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 绝对值函数在特征值区间凸，且两端真是特征值，所以 $q(\tau)=\max\{|1-\tau\alpha|,|1-\tau\beta|\}$。若 $\tau<2/(\alpha+\beta)$，有 $q(\tau)\ge1-\tau\alpha>(\beta-\alpha)/(\beta+\alpha)$；若 $\tau$ 大于该值，则 $q(\tau)\ge\tau\beta-1>(\beta-\alpha)/(\beta+\alpha)$。故最优步长与常数为
$$
\tau_*=\frac{2}{\alpha+\beta},\qquad q_*=\frac{\beta-\alpha}{\beta+\alpha}.
$$
若 $q_*>0$，任何满足 $q_*^N R<r$ 的非负整数 $N$ 都足够：至多做 $N$ 次后备步，下一次试步必命中。若 $q_*=0$，至多一次后备步就已抵达真解。若 $R<r$，不需要后备步。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解 14.1。** $\|a\|^2=5$，$\langle a,w-y\rangle=8$，故（14.2）给 $p=w-(8/5)a=(4/5,13/5)$，且 $\langle a,p-y\rangle=0$。对任意 $z\in D$，$\langle w-p,z-p\rangle=(8/5)\langle a,z-y\rangle\le0$，验证了投影条件。对于 $w'$，内积是 $-2$，它已在半空间内，投影即 $w'$；位移为零，满足全部投影不等式。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解 14.2。** 正象限上的变分不等式等价于 $u_i\ge0$、$F_i(u)\ge0$、$u_iF_i(u)=0$（逐坐标比较 $u$ 向正向的一步、以及把该坐标设零，反向代入不等式）。因 $F_1(u)=u_2+2>0$，必须有 $u_1=0$，继而 $F_2(u)=5/2>0$，故 $u_2=0$。原点确实满足这组式子。第一次投影得 $y=(0,1/4)$，第二次投影输入为 $(-1/8,-1/4)$。投到正象限得到 $(0,0)$，而投到半空间 $\{z_1\ge0\}$ 得到 $(0,-1/4)$，两者到解的距离分别为零与 $1/4$。这一轮的便宜投影并不比双投影更贴近解，但比初值到解的距离 $\sqrt2$ 小。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解 14.3。** 强单调性用于同在 $K$ 的 $y,u$：$\langle F(y),y-u\rangle\ge\mu\|y-u\|^2$。由（14.3）估计交叉项，再丢掉 $a\|x^+-y\|^2$，可得
$$
\|x^+-u\|^2\le\|x-u\|^2-a\|x-y\|^2-b\|y-u\|^2.
$$
对两个长度 $s=\|x-y\|$、$t=\|y-u\|$，加权 Cauchy–Schwarz 给 $(s+t)^2\le(1/a+1/b)(as^2+bt^2)$，且 $s+t\ge\|x-u\|$。故得所求系数。因 $0<a<1$、$b>0$，$0<ab/(a+b)<a<1$。整个过程不需要在不可行的 $x$ 处使用强单调性。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解 14.4。** $L=1$ 可取，$\tau=1$ 时 $y_k=x_k-F(x_k)=0$；约束是全空间，故 $D=H$，$x_{k+1}=x_k-F(0)=x_k$。非零初值永远保持非零，不能收敛到唯一解零。但每个可行输出 $y_k$ 已是解；对任何非空比较集 $E$，$g_E(0)=\sup_{v\in E}(-v^2)\le0$，所以（14.5）的非负上界仍然成立。推导均值估计时只需 $\tau L\le1$，而在（14.4）中要让位移趋零，系数必须严格为正。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解 14.5。** $\langle F(x)-F(y),x-y\rangle=\sum_{j\ge1}(x_j-y_j)^2/j\ge0$，同时 $\|F(x)-F(y)\|\le\|x-y\|$。只有零使 $F(x)=0$，在全空间它就是唯一解。两次投影都是恒等映射，故第 $j$ 坐标每轮乘以 $q_j=1-\tau/j+\tau^2/j^2$。$0<q_j<1$，且 $q_j\to1$。任取有限坐标，$q_j^k x_{0,j}\to0$；剩余坐标的平方和不超过初值相应尾和，可先取有限截断让尾和任意小。这证明范数收敛。若有共同 $q<1$，取标准单位向量 $e_j$ 初值便要求 $q_j\le q$ 对所有 $j$ 成立，与 $q_j\to1$ 矛盾。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** $y_\tau=1-\tau$；这里 $\tau>0$，将（15.1）除以 $\tau$ 得 $1-(1-\tau)^3\le1/2$（所有候选不超过一）。$\tau=1,1/2,1/4$ 时左侧分别为 $1,7/8,37/64$，均不通过。$\tau=1/8$ 时为 $169/512<1/2$，故首次接受，得到 $y=7/8$。半空间为整个实线，故 $x^+=1-(1/8)(7/8)^3=3753/4096$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** $y_\tau=x-\tau\sqrt{x}$，所以（15.1）等价于 $|\sqrt{x}-F(y_\tau)|\le\eta\sqrt{x}$。$y_\tau\le x$ 而 $F$ 非减，故左侧为 $\sqrt{x}-F(y_\tau)$。通过时 $F(y_\tau)\ge(1-\eta)\sqrt{x}>0$，所以 $y_\tau>0$，且平方得到 $y_\tau\ge(1-\eta)^2x$。代入 $y_\tau$ 即 $\tau\le(2\eta-\eta^2)\sqrt{x}$。反过来这个阈值保证 $y_\tau\ge(1-\eta)^2x>0$，逐步反推就得通过。当 $x\downarrow0$，通过阈值趋零，确实没有统一的正下界；定理 15.2 在步长趋零时用被拒档位证明极限仍为解，不要求（15.4）。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 第一档 $\tau=1/2$ 给 $y=(1/2,0)$。方向差和位移范数都为 $1/2$，故（15.1）是 $1/4\le7/20$，通过。$D=\mathbb R^2$，输出为 $x-(1/2)F(y)=(3/4,0)$。算子的最小全域 Lipschitz 常数为 $10$，用它保证（15.1）会要求 $\tau\le7/100$；本轮两点都在横轴上，方向差只见到该方向的斜率一，因此允许更大步长。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 第 $k$ 轮选的 $\tau_k=\bar\tau\beta^{k+1}$ 在候选网格上。$y_k=(1-\tau_k)x_k$，故（15.1）只要求 $\tau_k\le 1/2$（位移为零时也通过）。输出为 $x_{k+1}=(1-\tau_k+\tau_k^2)x_k$。设 $v_k=\tau_k-\tau_k^2$，则 $0<v_k\le\tau_k\le1/4$，$\sum v_k\le\sum\tau_k=1/2$。由 $-\log(1-v_k)\le2v_k$，部分积 $\prod_{k<N}(1-v_k)$ 单调下降而始终不小于 $e^{-1}$。因此极限至少为 $x_0e^{-1}>0$，不是唯一解零。首档 $\tau=1/2$ 原本每次都通过；故这个选择故意违背了接受首档的规则，不与定理冲突。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** 旋转保长，所以在位移不为零的情况下，（15.1）化为 $\tau\le3/4$，首次接受 $1/2$。若某个候选使位移为零，投影条件已给出一个解，可停止。第一轮 $y_0=(1,-1/2)$ 且投影法向量为零，于是 $x_1=x_0-(1/2)F(y_0)=(3/4,-1/2)$。对任意 $z\in K$，$\langle F(v),z-v\rangle=-v_2z_1+v_1z_2$，在方盒上的上确界为 $|z_1|+|z_2|$，所以 $g_K(y_0)=3/2$。初值到比较点的平方距离最大为 $5$，在例如 $(-1,1)$ 取到；前 $N$ 个完成且未停止的轮次各取 $\tau_k=1/2$，故（15.5）给可行点均值的 $g_K$ 不超过 $5/N$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** 此时 $D_\psi(u,z)=\tfrac12\|u-z\|_2^2$，目标配方后只差一个与 $u$ 无关的常数，故 $P_z(g)=\Pi_K(z-g)$。在一维 $F(z)=z$ 且两步未触及边界时，$w=(1-\eta)z$，正确校正为 $z^+=z-\eta w=(1-\eta+\eta^2)z$。若锚到 $w$，校正变成 $w-\eta w=(1-\eta)^2z$，不是同一更新。式（16.3）来自相同锚点产生的距离相消，不能沿用到后一算法。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** $w=z-\eta Jz$，故 $z^+=z-\eta Jw=(1-\eta^2)z-\eta Jz$，用到 $J^2=-I$。$z\perp Jz$ 且范数相同，因此非零初值的平方范数比为 $(1-\eta^2)^2+\eta^2=1-\eta^2+\eta^4$。当且仅当 $0<\eta<1$ 时（在所问区间中）严格小于一；$\eta=1$ 恰好只旋转初值，不缩短。这不与平均点缺口界矛盾。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 未归一的权重为 $(1/2,1/6)$，总和 $2/3$，所以 $P_z(g)=(3/4,1/4)$。对 $u=(1,0)$，$D_\psi(u,z)=\log2$，且 $\|u-z\|_1=1$，强凸界要求 $\log2\ge1/2$；例如 $\log2=\int_1^2 dt/t>1/2$，确实成立。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 对 $A=I_2$，$\max_{y'}x^{\mathsf T}Ay'=\max_i x_i=3/4$，$\min_{x'}{x'}^{\mathsf T}Ay=\min_j y_j=1/3$，因为单纯形上的线性最大、最小在某个顶点实现。故缺口为 $3/4-1/3=5/12$。若双方均为 $(1/2,1/2)$，最大与最小都为 $1/2$，缺口为零。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 每次一阶下界从 $0$ 降至 $-\varepsilon$，使式（16.1）的右侧多加 $+\varepsilon$。对两步分别取 $u$ 和 $z^+$ 仍合法，因为误差界对所有试探点都成立。式（16.3）中来自共用锚点的同一个距离依旧相消，只多出 $\varepsilon_t^{(1)}+\varepsilon_t^{(2)}$。原步长条件仍吸收算子变化项，故对时间求和、除 $S_N$ 后，式（16.4）的新上界为
$$
\frac{\Omega_0+\sum_{t<N}(\varepsilon_t^{(1)}+\varepsilon_t^{(2)})}{S_N}.
$$
这里没有把「近端目标值误差」自动当成这个一阶不等式误差；前者需要另行推导。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 每固定一个 $u$，$\mathbb E[\zeta u]=u\mathbb E[\zeta]=0$，故第一量为零。看见 $\zeta$ 后取 $u=\zeta$，第二量为 $\mathbb E|\zeta|=1$，也是每次可取的最大值。它说明对固定试探点可消掉的项，在缺口允许取随机化后的最坏试探点时不会自动消掉；先拿期望再取上确界只控制了另一个量。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 写共享误差为 $\xi_0=\zeta_0=\varepsilon\in\{-1,1\}$。第一步 $w_0=-\eta\varepsilon$，未触及边界，所以知道第一步查询或知道 $w_0$ 就知道 $\zeta_0$：$\mathbb E[\zeta_0\mid\mathcal G_0]=\varepsilon$，不是零。并且
$$
\mathbb E[\zeta_0(0-w_0)]=\mathbb E[\eta\varepsilon^2]=\eta>0 .
$$
两次误差各自的无条件均值虽都为零，仍不能用于主证明的第二个条件期望。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 配方给 $v^+=v+\eta\zeta$。直接展开，
$$
\tfrac12\|u-v\|^2-\tfrac12\|u-v^+\|^2
=\eta\langle\zeta,u-v\rangle-\tfrac12\eta^2\|\zeta\|^2 .
$$
移项即表明（17.4）取等。若参数写成 $+\eta\zeta$，则更新为 $v-\eta\zeta$；相同距离差的线性项变成 $-\eta\langle\zeta,u-v\rangle$，不能拿来抵消原待控制的正号项。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 写对偶内积为 $(\cdot,\cdot)_*$。因为 $\xi_t$ 在 $\mathcal G_t$ 已知，
$$
\mathbb E[(\zeta_t,\xi_t)_*]
=\mathbb E[(\mathbb E[\zeta_t\mid\mathcal G_t],\xi_t)_*]=0.
$$
所以 $\mathbb E\|\zeta_t-\xi_t\|_*^2=\mathbb E\|\zeta_t\|_*^2+\mathbb E\|\xi_t\|_*^2$。式（17.5）的方差常数于是可由 $2\sigma_1^2+\tfrac52\sigma_2^2$ 降为 $\sigma_1^2+\tfrac32\sigma_2^2$。用到的是条件均值零，不是无条件独立。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 两份平均的条件二阶矩分别至多 $\sigma^2/b_1,\sigma^2/b_2$，因为在内积展开时不同样本的条件交叉项为零。按上一题，方差常数为
$$
\sigma^2\left(\frac1{b_1}+\frac{3/2}{b_2}\right).
$$
令 $b_2=B-b_1$，对括号求导得 $-1/b_1^2+(3/2)/(B-b_1)^2$。二阶导为正且导数在两端一负一正，唯一极小处 $b_2/b_1=\sqrt{3/2}$，最小值为 $\sigma^2(1+\sqrt{3/2})^2/B$。若 $\sigma=0$，任何分配的方差项都为零。若 $\sigma>0$ 且 $B$ 是至少为二的整数，令 $b_1$ 在 $1$ 与 $B-1$ 之间，比较连续极小点相邻的两个可行整数（越界则取最近边界），选方差常数较小的一对；离开两侧相邻整数后目标只会增大。

</div>
