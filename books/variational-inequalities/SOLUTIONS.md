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


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** 在 $x=ry$ 下，$\nabla u_r(y)=r^{-1}\nabla u(x)$，体积元为 $dy=r^{-d}dx$，故平方梯度项乘 $r^{-d-2}$。线性项中的 $u_r$ 本身乘 $r^{-2}$，同样得到 $r^{-d-2}$。球面积元换元为 $r^{-(d-1)}dS_x$，同时 $u_r^2$ 乘 $r^{-4}$，得到 $r^{-d-3}$。再缩放的函数是 $\rho^{-2}u_r(\rho y)=\rho^{-2}r^{-2}u(r\rho y)=u_{\rho r}(y)$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 设 $\nabla u$ 在一个小球内的 Lipschitz 常数为 $K$。因 $\nabla u(0)=0$，有 $|\nabla u(x)|\le K|x|$；从零点沿线段积分再得 $|u(x)|\le K|x|^2/2$。对 $w_r(y)=r^{-1}u(ry)$，在任一固定 $B_L$ 上，$|w_r(y)|\le KrL^2/2$，且 $|\nabla_yw_r(y)|=|\nabla u(ry)|\le KrL$，故在 $C^1$ 趋零。二次尺度上，非退化下界给 $r^{-2}\sup_{B_r}u\ge1/(2d)$；放大子列在闭单位球上一致收敛，因此不能趋向零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 球的坐标对称性给每个对角矩相同，且非对角矩由反射为零。极坐标给 $\int_{B_1}|y|^2\,dy=|S|/(d+2)=d|B_1|/(d+2)$，平均到 $d$ 个坐标得所求。于是 $\int_{B_1}P_A=\tfrac12\operatorname{tr}A\,|B_1|/(d+2)=|B_1|/[2(d+2)]$。转动半空间法向成坐标轴，$(y\cdot\nu)^2$ 在正负半球贡献相同，所以 $Q_\nu$ 的积分是该多项式积分的一半。能量只看迹而不是秩。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** $H$ 调和三次齐次，且 $|H(y)|\le|y|^3$，故在 $0<|y|<1/(8|\epsilon|)$ 有 $u(y)\ge |y|^2/8>0$。零集只含原点、$\Delta u=1$，所以方程成立。$u_r=P+\epsilon rH$。展开 (18.2)，一次交叉项由 $\Delta P=1$、$\partial_\nu P=2P$ 抵消。二次差为
$$
 \epsilon^2r^2\left(\int_{B_1}|\nabla H|^2-2\int_S H^2\right).
$$
调和性与三次齐次性给 $\int_{B_1}|\nabla H|^2=\int_SH\partial_\nu H=3\int_SH^2$。因此能量差正是 $\epsilon^2r^2\int_S H^2$。这里 $H$ 在单位圆上为 $\cos3\theta$，积分为 $\pi$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 该积分等于 $(W(2r,u)-W(r,u))/2$，两项趋向同一个有限极限，所以差趋零。取 $b(t)=\sin(\log(-\log t))$，定义于 $0<t<e^{-1}$。它在 $t\downarrow0$ 的不同子列分别取 $1$、$-1$，不收敛，却满足 $|t b'(t)|\le1/|\log t|$。对小 $r$，所给积分至多 $(\log2)/|\log(2r)|^2\to0$。这说明只知道相邻固定倍数尺度上的平方变化小，不能直接排除累积变化。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1** 用 $r^2\cos2\theta=y_1^2-y_2^2$、$r^2\sin2\theta=2y_1y_2$，得到
$$
 A=\begin{pmatrix}1/2+2c&2s\\2s&1/2-2c\end{pmatrix},\qquad
 \lambda_\pm=1/2\pm2\sqrt{c^2+s^2}.
$$
若 $\sqrt{c^2+s^2}<1/4$，则 $a>0$ 且两特征值都正；等于 $1/4$，则 $a$ 恰有零点，低特征值为零、高特征值为一，故秩一。超过阈值后 $a$ 在部分角度为负，不可能是障碍模型。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2** 记 $D=A-B$，则 $u_r=P_A$，所以 $M_{P_B}=\tfrac14\int_S(y^{\mathsf T}Dy)^2\,dS$ 与 $r$ 无关。对角化 $D$。记 $b=\int_Sy_1^2y_2^2$；用 $45^\circ$ 转动和反射消去奇项，得到 $\int_Sy_1^4=3b$。积分 $\bigl(\sum_i y_i^2\bigr)^2=1$ 得 $b=|S|/[d(d+2)]$。展开对角平方后得到
$$
 M_{P_B}=\frac{|S|}{4d(d+2)}
       \bigl[(\operatorname{tr}D)^2+2\operatorname{tr}(D^2)\bigr]
       =\frac{|S|\,\operatorname{tr}(D^2)}{2d(d+2)} .
$$
若 $A\ne B$，该正数说明 $P_B$ 根本不是一个放大极限；唯一性推论没有要求任一同能量候选都可达。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3** 由 (18.6)，能量差为 $-|B_1|/[4(d+2)]$。接触半球内 $P$ 的积分恰为全单位球积分的一半，即 $|B_1|/[4(d+2)]$。两项抵消，(19.3) 给 $M_P'=0$；直接看也一样，因为 $u_r=u$，所以到 $P$ 的平方距离在每个半径都相同。尽管总导数为零，能量差这一部分却严格为负，不能把括号中的各项单独断为非负。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4** 若 $A$ 正定，设最低特征值 $\mu>0$。在单位球面 $P_A\ge\mu/2$，而 $u_r\to P_A$ 一致，故小半径下 $u(r\theta)=r^2u_r(\theta)\ge r^2\mu/4$ 对全部 $\theta$ 成立。这证明去心球里没有接触点。对 $d\ge2$，取 $P(y)=y_d^2/2$，其秩一，零集是 $y_d=0$，包含直线。$\Delta P=1$ 处处，而接触超平面测度零，因此等式 (18.1) 几乎处处成立。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5** $|B_1|=\pi$、$d+2=4$，故半空间刻度 $\pi/16$、多项式刻度 $\pi/8$。第一个否定只需定理 18.2：同一点所有放大极限的刻度是同一个 $W_0$，两类无法混用。第二个否定不能只靠刻度，因为所有迹为一的正半定二次型的刻度相同；必须对已知的那个 $P_A$ 使用 Monneau 距离，证明其他放大极限与其在单位球面一致，再凭二次齐次得到矩阵相同。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1** 半空间只约束第一坐标，因此投影保持其他坐标，第一坐标改为 $\max\{x_{i,1},a(t_{i+1})\}$。在各节点递推得到 $x_{i,1}=\max\{x_{0,1}, a(t_1),\ldots,a(t_i)\}$。固定时刻 $t$，任一 $s\in[0,t]$ 都可用其前一个采样点近似，$a$ 值误差至多 $Lh$；而折线和左节点的差亦不超过 $Lh$。因此
$$
 x_1(t)=\max\{x_{0,1},\max_{0\le s\le t}a(s)\},
 \qquad x_j(t)=x_{0,j}\ (j\ge2).
$$
约束边界扫过才需挪动的原则在此成为只记录新高。$a$ 回落时，以往扫到的位置仍合法，逐步投影不会把点往回拉。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2** 记 $P_V,P_{V^\perp}$ 为正交分量投影。仿射集可以写为 $V+P_{V^\perp}b(t)$，其投影为
$$
 P_{C(t)}z=P_Vz+P_{V^\perp}b(t).
$$
因此离散递推保持 $P_Vx_i=P_Vx_0$，并在每个节点都将正交部分赋值为 $P_{V^\perp}b(t_i)$。连续曲线 $x(t)=P_Vx_0+P_{V^\perp}b(t)$ 有相同节点值、合法初值且处处可行。它的速度在 $V^\perp$ 内，而该空间也是这仿射集在每点的法向锥；故它满足 (20.2)，由唯一性即为真解。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3** 几乎处处，取 $z=P_{C(t)}y(t)$，由 $y(t)\in D(t)$ 得 $\|z-y(t)\|\le\epsilon$。法向条件给 $\langle\dot x,x-z\rangle\le0$，因此
$$
 \langle\dot x,x-y\rangle\le\|\dot x\|\epsilon\le L_C\epsilon .
$$
反向取 $w=P_{D(t)}x(t)$，可得 $\langle\dot y,y-x\rangle\le L_D\epsilon$。将两式相加，左边恰为 $\frac12(\|x-y\|^2)'$。积分并保留初值项，即得所求界。$\epsilon=0$ 时，它正好化为同一约束下的距离不增。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4** 对 $x=c+u\in C+u$，取另一集中的对应点 $c+v$，距离就是 $\|u-v\|$。反向也可这样配对，给出上界。若 $C$ 为中心 $c_0$、半径 $R$ 的闭球，且 $u\ne v$，令 $e=(u-v)/\|u-v\|$，取 $x=c_0+u+Re$。它与另一球心的距离为 $R+\|u-v\|$，故到球的距离为 $\|u-v\|$，上界达到。$u=v$ 时两侧都零。若 $C=\mathbb R(1,0)\subseteq\mathbb R^2$，对不同的 $u,v$ 只要 $u-v$ 沿水平方向，则直线平移后还是同一条，Hausdorff 距离为零。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5** 若曲线连续，其在 $t=1$ 的值必须是 $[-1,0]$ 中左极限，又必须属于 $[1,2]$，这两个条件不相容。离散过程在 $1$ 之前一直保持初值 $0$，在第一个 $t_i\ge1$ 的节点变成 $1$。跨跳点时无论步长多小，投影仍跳 $1$，所以由 Hausdorff Lipschitz 假设推得的单步估计 $\|x_{i+1}-x_i\|\le L(t_{i+1}-t_i)$ 不可能对一个固定的 $L$ 成立；折线也不能保持统一速度界。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 逐段用两种单调公式。首段终值 $\max(0,3-1)=2$；第二段为 $\min(2,1+1)=2$；第三段为 $\min(2,-2+1)=-1$；第四段为 $\max(-1,0-1)=-1$。故节点上两输出是
$$
 y=(0,2,2,-1,-1),\qquad z=(0,1,-1,-1,1).
$$
每段的 $y$ 单调，因此总变差为 $2+0+3+0=5$。由 (21.3)，总功为 $(1^2-0^2)/2+5=11/2$。输入虽回到零，$y$ 却从 $0$ 变成 $-1$，$z$ 亦不同；其中 $1/2$ 是储能改变，不是滑移耗散。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** 初值 $-1$ 合法。上行至 $3$ 时 $y=\max(-1,3-2)=1$；回到零时 $y=\min(1,0+2)=1$。故首圈只有上行移动，从 $-1$ 到 $1$，滑移耗散为 $r\operatorname{Var}(y)=2\cdot2=4$。初末 $z$ 分别为 $1,-1$，储能碰巧相同，故首圈的总功也为 $4$；但内部状态未闭合。以后 $1$ 属于 $[3-2,0+2]=[1,2]$，该区间包含于整圈任意时刻的可行区，$y$ 保持 $1$，变差和每圈耗散均为零。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 当 $R<r$，各瞬间可行区的交是 $[R-r,-R+r]$，稳定的 $y$ 位于其中且不动，故变差和功均零。$R=r$ 时交只剩零，稳定后还是不动。若 $R>r$，稳定初值位于左端输入 $-R$ 的区间上端，等于 $-R+r$；随输入升至 $R$，$y$ 到达 $R-r$。再回到 $-R$ 时回到 $-R+r$。每段位移的绝对值为 $2(R-r)$，故总变差是 $4(R-r)$，稳定功是 $4r(R-r)$。三种情形合写为 $4r\max(R-r,0)$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 任一时刻，两个约束的左、右端点的差均至多 $\|u-\widetilde u\|_\infty+|r-\widetilde r|$。取 $\epsilon$ 为题目右侧；裁剪函数的单调性和平移式仍保证每步误差不超过 $\epsilon$，折线极限也如此。要看取等，取同一上升输入 $u(t)=\widetilde u(t)=t$（$0\le t\le4$），两个阈值为 $1,2$，且初值都为零。输出依次为 $\max(0,t-1)$、$\max(0,t-2)$，所以在 $t\ge2$ 时差恰为 $1$，达到界。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** 对同一输入的积分对输出线性。上一题给每个阈值 $r$ 的功 $4r(R-r)_+$，其中 $t_+=\max(t,0)$，所以
$$
 \oint (2z_1+z_2)\,du
   =8(R-1)_++8(R-2)_+.
$$
对于 $R<1$ 无滑移，斜率零；$1<R<2$ 只有第一套滑移，斜率 $8$；$R>2$ 两套都滑移，斜率 $16$。这样由两个分量开始滑移的临界振幅，直接读出功曲线的两个折点。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 盒约束按坐标分解：第一坐标在 $t=1/3$ 达 $+1$，第二坐标在 $t=1/2$ 达 $+2$，接触后各 stop 分量保持相应上阈值。因此 $z(1)=(1,2)$、$y(1)=(2,2)$。两 play 坐标各从零单调增至二，由盒支撑函数给耗散 $1\cdot2+2\cdot2=6$。储能变化为 $(1^2+2^2)/2=5/2$，总功 $17/2$，也等于分别对两条截断路径积分之和。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 输入差为常向量，故速度差几乎处处为零；初值也相同，由 (22.3) 两 stop 的距离至多零，所以 $z=\widetilde z$。若 $\widetilde u=u+c$，则 $\widetilde y=\widetilde u-\widetilde z=y+c$，速度和总变差相同。耗散 $\int h_K(\dot y)$ 完全相同，输入整体平移不增加耗散。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** $q_0=-1,a=1,v=1$，前方球面坐标 $q_*=\sqrt3$，故 $t_*=\sqrt3+1$；接触点 $(\sqrt3,1)$，此前在线段中有 $\dot y=0$。由 $s_*=\sqrt3/2$，滑移速度右极限为 $v s_* z(t_*)/r=(3/4,\sqrt3/4)$。它沿球面的外法向，且与接触后的切向 stop 速度相加恰为 $(1,0)$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 初始已在切向接触点，故 $t_*=0,s_*=0,r=v=1$。式 (22.5) 给 $z(t)=(\tanh t,\operatorname{sech}t)$。在 $t=\log3$，由 $\cosh(\log3)=(3+1/3)/2=5/3$、$\sinh(\log3)=4/3$ 得 $z=(4/5,3/5)$。耗散 $\log\cosh(\log3)=\log(5/3)$，且始终在单位球面，储能不变，因此这同时为该时间段功积分。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 连续状态 $z(1)=(\tanh1,\operatorname{sech}1)$，两坐标并不相等。一步离散 stop 是 $P_K(z(0)+u(1)-u(0))=P_K(1,1)=(1,1)/\sqrt2$，两坐标相同。由 $\sinh1>1$（从零到一积分 $\cosh t>1$ 可得），$\tanh1$ 比 $\operatorname{sech}1$ 大，两者确实不同。单次终点投影只给追赶过程的离散近似；直线路径下球面的切向演化仍有贡献，不能套用标量单调输入的单步截断性质。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** $\cos\phi=1/\sqrt2$，故 $\phi=\pi/4$；$a=\sqrt{2-1}=1$，play 半径与速度范数都是一。周期为 $2\pi$，一圈功 $2\pi r a=2\pi$。初始 $z_*(0)=(1/\sqrt2,1/\sqrt2)$、$u(0)=(\sqrt2,0)$，故 $y_*(0)=(1/\sqrt2,-1/\sqrt2)$，其范数恰为一。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 全部周期 play 状态常值 $c$ 满足 $\|c\|\le r-R=1$，各自 stop 路径为 $z(t)=2e(\omega t)-c$，它们的整个圆周都在半径三的约束内。一圈耗散为零。一般初值由 (23.4)，$\int_0^\infty\|\dot y\|\le\|y(0)\|^2/(2(3-2))=\|y(0)\|^2/2$，尾变差趋零，故 $y(t)$ 收敛于某常值。每个固定相位上的周期时刻可行性传至极限，得到极限范数不超过一，与周期常值范围相符。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $\nu=\omega\sqrt{R^2-r^2}=2$，故衰减指数率 $\nu/(2r)=1$。周期为 $2\pi$，在 $t=2\pi j$ 处由 (23.7) 距离不超过 $e^{-2\pi j}\|z(0)-z_*(0)\|$。两初态均在单位圆盘中，距离至多二，故有与具体初态无关的上界 $2e^{-2\pi j}$。这是一条距离上界而非声称任一初态必然精确按该速率衰减。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 仍令 $\phi=\arccos(r/R)>0$、$a=\sqrt{R^2-r^2}$。顺时针时取 $z_*(t)=r e(-\omega t-\phi)$，即相对于输入半径的角差为 $-\phi$。记 $n=e(-\omega t-\phi)$，此时 $e(-\omega t)=\cos\phi\,n+\sin\phi\,Jn$，故 $\dot u=-R\omega J e(-\omega t)=R\omega\sin\phi\,n-R\omega\cos\phi\,Jn$，$\dot z_*=-r\omega Jn$。相减得到 $\dot y_*=\omega a n$，仍为非负系数外法向。功率 $\langle z_*,\dot u\rangle=r\omega a>0$，一圈功同为 $2\pi r a$，旋转方向翻转不导致耗散变负。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** $W(r+\epsilon)=2\pi r\sqrt{2r\epsilon+\epsilon^2}\sim 2\pi r\sqrt{2r}\,\epsilon^{1/2}$。对 $R>r$ 求导得 $W'(R)=2\pi r R/\sqrt{R^2-r^2}$，所以当 $\epsilon\downarrow0$ 有 $W'(r+\epsilon)\sim2\pi r^2/\sqrt{2r\epsilon}$，趋于正无穷；阈值左边功恒零。标量往返在阈值上方为 $4r\epsilon$，其右导数恒为 $4r$，起始量级线性。大振幅时圆形功比振幅为 $2\pi r\sqrt{1-r^2/R^2}\to2\pi r$，标量比值为 $4r(1-r/R)\to4r$。这给出了小、大振幅的两个不同振幅标度关系。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 从 $y_a=1/2$ 开始，上升到四的状态为 $\max(1/2,3)=3$；降到二的状态为 $\min(3,3)=3$；最终到五为 $\max(3,4)=4$。直接从零上升到五则为 $\max(1/2,4)=4$，故中间的 $4\to2$ 回环片段不改变最终状态，且有 $0\le2\le4\le5$ 确保定理24.3 可用。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 第一次到三有 $y=\max(3,2)=3$，退到负一时 $y=\min(3,0)=0$，再到三有 $y=\max(0,2)=2$。因此两次到达三的状态不同。本例中回退低点 $-1$ 小于来路起点二，缺少 $a\le c$ 的嵌套条件，故不能使用回返点恢复定理。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 输入最大值三、最小值零，所以公共交集下端 $L=3-2=1$，上端 $H=0+2=2$。定理24.1 给任意 $y_0\in[-1,3]$，

$$
y_N=P_{[1,2]}(y_0)=\min(2,\max(1,y_0)).
$$

范围三小于 $2r=4$，交区间非单点，因此没有完全遗忘初态，例如初态一和二会分别保持不变。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 第一历史的状态为 $0\to2\to-2\to-1$，第二历史的状态为 $0\to-2\to2\to1$。终点分别为 $-1,1$。两历史的输入范围都是六，大于 $2r=2$，所以每份历史本身已忘掉初态；但最后一次大幅运动的方向不同，历史次序改变仍会改变末态。对初值不敏感与对输入顺序不敏感不是同一性质。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 带回环历史的状态为 $0\to4\to3\to4\to5$，直接历史的状态为 $0\to5$，终态均为五。两者首尾 $z$ 分别为零、一，所以储能改变同为 $1/2$。第一历史内部状态总变差为 $4+1+1+1=7$，第二历史为五。由功分解，两输入功分别为 $15/2,11/2$，差二。被擦除小回环 $5\to2\to5$ 的振幅为三，闭合功由定理24.2 为 $2(3-2)=2$，与计算完全一致。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 初次加载曲线为

$$
F(s)=2\min(s,1)+3\min(s,2)=
\begin{cases}5s,&0\le s\le1,\\2+3s,&1<s\le2,\\8,&s>2.\end{cases}
$$

周期功为

$$
D(\Delta)=4(\Delta-2)_++12(\Delta-4)_+
=\begin{cases}0,&0\le\Delta\le2,\\
4\Delta-8,&2<\Delta\le4,\\16\Delta-56,&\Delta>4.\end{cases}
$$

故 $D(3)=4,D(5)=24$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 三段连续衔接，斜率依次三、二、零，非负且非增，因此连续凹非减，零点值零、零点右导数有限、无穷端右导数为零，恰满足定理25.2。右导数在阈值一处从三降至二，在阈值三处从二降至零，故原谱为 $\delta_1+2\delta_3$。代回 $F_\mu(s)=\min(s,1)+2\min(s,3)$ 可逐段核验。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 若 $0\le s\le R$，

$$
F(s)=R^{-1}\left(\int_0^s r\,dr+\int_s^R s\,dr\right)
=s-\frac{s^2}{2R},
$$

超过 $R$ 后为 $R/2$。左段导数 $1-s/R$ 在 $R$ 处变为零，与右段相接。对周期功令 $b=\min(R,\Delta/2)$，有

$$
D(\Delta)=\frac1R\int_0^b2r(\Delta-2r)\,dr
=\frac{\Delta b^2-\frac43 b^3}{R}.
$$

所以当 $\Delta\le2R$ 为 $\Delta^3/(12R)$，更大时为 $R\Delta-4R^2/3$。在分界点 $2R$ 两值均为 $2R^2/3$，导数分别为左侧 $\Delta^2/(4R)$ 与右侧 $R$，在此也都是 $R$。连续谱没有单个阈值的斜率跳跃。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 功曲线在 $\Delta=2$ 和 $6$ 处分别有斜率跳量二和十二，所以阈值分别为一和三。定理25.3 给质量为对应跳量除以两倍阈值，依次为 $2/2=1$ 与 $12/6=2$。各开区间内斜率恒定，故没有其他阈值质量，$\mu=\delta_1+2\delta_3$。代回积分公式恰为题中功曲线。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 取 $\mu_\varepsilon=\delta_\varepsilon$ 与 $\mu_0=0$，两者总质量差为一。第25.5节已经证明区间上的曲线一致距离至多 $2\varepsilon L$，该量随 $\varepsilon\downarrow0$ 趋零。因此若所述函数存在，选 $\eta=2\varepsilon L$ 就会迫使 $1\le\omega(2\varepsilon L)$ 对所有正 $\varepsilon$ 成立，与右端趋零矛盾。故这类无条件统一逆稳定估计不存在。

</div>

## 第二十六章

[回到本章习题](26_stop_threshold_lipschitz_and_transport_discretization.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 末段前有 $z_r\ge-r$、$z_s\ge-s$。加同一个增量 $\Delta u\ge2s$ 后，分别至少为 $-r+2s\ge r$ 和 $-s+2s=s$，所以两次截断都落在上端 $r,s$。结束时输出差为 $s-r$。此前无论多少次反转，只要最后这一段足够长，同样能达到最坏阈值差。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 每格长 $1/n$，把格中心取为局部零点，其搬运积分为 $\int_{-1/(2n)}^{1/(2n)}|x|\,dx=1/(4n^2)$，全域共 $1/(4n)$。其实任何配对中，对每一点搬到固定中心集的代价都至少是到最近中心的距离；本配对每点都搬到最近中心，故它也达到 $W_1$。于是任意输入下两输出的点态差至多 $1/(4n)$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 只有一种配对，把一单位质量从阈值一搬到阈值二，故 $W_1=1$。输入从零单调走到二，得到 stop 状态一和二，合成输出差的绝对值为一，达到同一界。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 若 $\mu$ 总质量较小，取 $\widetilde\mu=\mu+[\nu([0,R])-\mu([0,R])]\delta_0$。由于 $z_0(t)=0$，$Z_{\widetilde\mu}(t)=Z_\mu(t)$，另一方面两谱已等量，所以输出误差至多 $W_1(\widetilde\mu,\nu)$。若 $\nu$ 较小，就对它作同样补足。这个处理并不是说零阈值具有非零物理响应。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** $r=1/2$ 时单圈功为 $1(4-1)=3$；$r=1$ 时为 $2(4-2)=4$，差为一。两单位谱的 $W_1$ 为 $1/2$，所以上界 $2\Delta W_1=4$，确实覆盖实际差，但此例未达到等号。

</div>

## 第二十七章

[回到本章习题](27_nested_reversals_and_exact_stop_spectrum_observability.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 第一步后为 $r$；反转 $-2b$ 后，在 $r\le b$ 时为 $-r$，在 $r\ge b$ 时为 $r-2b$。再加 $2a$ 并截断，得到
$$
 z_r=\begin{cases}
 r,&0\le r\le a,\\
 -r+2a,&a\le r\le b,\\
 r-2b+2a,&b\le r\le R.
 \end{cases}
$$
在两断点表达式彼此一致。最后一次只改了最左边的斜率，左右两边的平移量由连续性补齐。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 两份各半单位的质量都要搬到阈值二，每份移动一格，所以 $W_1=1$。取 $R=3$，输入先从零走到三，再反向走四格到负一。末态对 $r\le2$ 是 $-r$，对 $r\ge2$ 是 $r-4$。在三个原子阈值一、二、三上，末态分别为 $-1,-2,-1$。于是 $Z_\mu=(-1-1)/2=-1$、$Z_\nu=-2$，差为一。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 单调加载到 $s$ 时，差值为
$$
 \tfrac12[\min(s,1)+\min(s,3)]-\min(s,2)
 =\begin{cases}
 0,&0\le s\le1,\\
 (1-s)/2,&1\le s\le2,\\
 (s-3)/2,&2\le s\le3,\\
 0,&s\ge3.
 \end{cases}
$$
其最大绝对值只有 $1/2$，在 $s=2$ 取得，只有上一题一次反转读数的一半。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 初始行程的长度是 $R$，每个折点 $a_j\in(0,R)$ 随后给一次长度 $2a_j$ 的反转。因此总变差为 $R+2\sum_{j=1}^k a_j\le(2k+1)R$。输入的值域总留在 $[-R,R]$，这只限制单个端点离零多远，不限制在这段范围内往返的累计长度；后者可随折点数增长。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 格长为 $h=R/n$。在每格左端，构造折线和 $f_*$ 值相等；因两者各为 1-Lipschitz，格中任意点的差至多 $2h$。所以积分差绝对值至多 $(\mu([0,R])+\nu([0,R]))2h=4MR/n$。$f_*$ 的积分差正是 $W_1$，由同一误差界，实际末态输出差的绝对值与 $W_1$ 之间也最多差 $4MR/n$。每格最多两段，合起来最多 $2n$ 段，故引理所需反转次数最多 $2n-1$；合并相邻同斜率段还能减少。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

此时 $D(v)=r|v|$，$A^{-1}$ 度量只把平方距离乘 $1/a$，所以投影仍是普通区间夹取。令 $p=z_{j-1}+a\Delta u_j$，有 $z_j=\min(r,\max(-r,p))$，$\Delta y_j=(p-z_j)/a$。力阈值为 $r$，但相对位移 $u-y=z/a$ 的绝对阈值为 $r/a$，不应直接等同两者。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

对半空间活动边约束，投影应满足 $A^{-1}(p-z)=\lambda n$、$\lambda\ge0$、$n\cdot z=b$。故 $z=p-\lambda An$，且 $\lambda=(n\cdot p-b)/(n^TAn)>0$，正定性保证分母正。于是
$$
 z=p-\frac{n\cdot p-b}{n^TAn}An.
$$
该点满足半空间最优性，故若额外属于其它凸约束组成的交集，则交集是半空间的子集且含这个最小值点，不可能有更近的点，也仍为唯一投影。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

试探力为 $p=2$，夹取给 $z_1=1$，内部位移为 $y_1=u_1-z_1/a=1/2$。新储能为 $(2/2)(1/2)^2=1/4$，耗散为 $1\cdot(1/2)=1/2$，附加项为 $(2/2)(1/2)^2=1/4$。总和一。旧储能为零，固定旧位移改变输入的功 $W_1=(2/2)\cdot1^2=1$，恰好核对 (28.8)。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$p\in K$ 时投影的最小距离为零，唯一投影是 $p$ 本身。由 (28.5)，$\Delta y_j=0$，故内部位移保持旧值。在撤回时若试探力始终可行，则每步同样不滑移，力始终等于 $A(u-y_{j-1})$，最终撤回到旧输入时力恢复 $z_{j-1}$，内部位移始终不变。未经屈服滑移的这段循环没有支撑函数耗散。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

反复应用 (28.6)，得到
$$
 \|z_N-\widetilde z_N\|_{A^{-1}}
 \le\|z_0-\widetilde z_0\|_{A^{-1}}+
 \sum_{j=1}^N\|\Delta u_j-\Delta\widetilde u_j\|_A .
$$
右侧和是输入差的离散总变差，可以因为差的符号频繁振荡而逐步增长，即使输入值的最大差很小也如此。因此该估计本身不能推出仅依赖最大点态输入差、与步数无关的同一形式上界；那需要另外的特殊结构或更强论证。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$E(t,\cdot)$ 为凸可微函数，力为 $z=t-y^3$。命题29.2给全局稳定当且仅当 $-r\le t-y^3\le r$，等价于 $t-r\le y^3\le t+r$，而实立方根严格递增，故稳定集合为 $[(t-r)^{1/3},(t+r)^{1/3}]$。凸性和力约束已经精确等价于全部 $v$ 上的不等式，无需分别比较每个测试点。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$t\le1/2$ 时 $y(t)=0,z(t)=2t$；之后保持 $z=1$、$y=t-1/2$。在前段，外功 $\int_0^t2sds=t^2$，储能为 $z^2/(2a)=t^2$，耗散零。后段的总外功为 $\int_0^{1/2}2sds+\int_{1/2}^t1ds=1/4+(t-1/2)$，储能为常数 $1/4$，耗散为位移增长 $D$ 积分 $t-1/2$。两段均满足 (29.8)；屈服后新增外功全部变为耗散。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

由稳定和命题29.2，$z(t)\in K$，故 $D(\dot y)-z\cdot\dot y\ge0$。链式法则 (29.3) 积分到 $T$，与终点能量等式相减得到这个非负可积函数在整个区间的积分为零，因而几乎处处为零。由 (28.3) 得 $\dot y\in N_K(z)$ 几乎处处。再把该取等关系代入 (29.3)，积分到任意 $t$ 即得相应能量等式，不需要事先知道每个中间时刻的平衡。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

$A^{-1/2}=\operatorname{diag}(1/2,1)$，故 $\widehat K=\{w:4w_1^2+w_2^2\le1\}$，即两个半轴分别 $1/2,1$ 的椭圆。$\widehat u=(2u_1,u_2)$。原力的变化是 $A(\dot u-\dot y)$，而非 $\dot u-\dot y$；若直接用原欧氏 stop 方程，不仅输入增量的力尺度错误，还把应在变换后椭圆上的法向条件换成原球上的错误速度分解。因此必须作整个度量变换。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

$D(v)=r_+v$ 若 $v\ge0$，$D(v)=-r_-v$ 若 $v<0$。单调上升段积分得 $r_+ b$，单调回落段积分得 $r_- b$，总量 $(r_++r_-)b>0$。只要两段单调且绝对连续，无论历时和速度怎样，积分都是相应位移增量乘阈值。整个循环净位移零，却仍有正的累计耗散。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

同心闭球的 Hausdorff 距离等于半径差的绝对值：较小球包含于较大球，较大球边界点到较小球的距离为半径差且达到最大。由于 $R$ 非增，任意划分的距离和望远镜相消，$V(t)=R(0)-R(t)$。若 $x_0=0$，解恒零；否则
$$
 x(t)=\frac{\min(\|x_0\|,R(t))}{\|x_0\|}\,x_0 .
$$
因为闭球逐步缩小，每次投影保持原方向并将长度减为当前长度与新半径的较小者，所有追赶节点都给上述公式的精确值。由定理30.4取网格趋细且利用半径连续，得到连续扫掠解即为该式。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

单点之间的 Hausdorff 距离恰为 $\|b(t)-b(s)\|$，故 $V_C[a,b']=V_b[a,b']$ 对任意时间区间（这里 $b'$ 为区间右端变量）。唯一可行路径就是 $x(t)=b(t)$，因此 (30.6) 构造的解必为这条路径。其变差与集合变差处处相等；若 $b$ 不绝对连续，解一般也不绝对连续。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

由 (30.10)，统一误差上界为 $\sqrt{8\cdot2/100}+1/100=2/5+1/100=41/100$，即 $0.41$。这只是基于总变差与最大网格变差的保守证书，不声称实际投影误差一定达到此值。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

每格原时间长度不超过 $h$，故 $\mu_\pi\le K h^{1/2}$。代入 (30.10)，得到
$$
 \sup_t\|x_\pi(t)-x(t)\|
 \le\sqrt{8SK}\,h^{1/4}+K h^{1/2}.
$$
因此对固定 $S,K$，保证误差上界为 $O(h^{1/4})$，而未要求原时间集路径本身为 Lipschitz。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

第一段区间右移，左端 $b(t)=t$ 把初值零持续推至一，故 $x(t)=t$。第二段区间左移，点 $x=1$ 始终落在 $[2-t,4-t]$ 内，无需再移动，故 $x(t)=1$。可用逐步投影直接验证这两段的节点值并取极限。集合变差为 $1+1=2$，路径只单调上升一，变差为一。约束回落并不自动将已可行的状态带回原点。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

初始状态 $1/2$ 在第一集。首次跳变到 $[2,3]$ 时投影至二，下一次新集合 $[1,4]$ 已包含二，所以状态仍为二。路径变差 $|2-1/2|+|2-2|=3/2$。一维闭区间的 Hausdorff 距离为对应左右端点差的最大值；这里两跳的距离分别为二、一，所以集合变差为三，确有 $3/2\le3$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

旧状态 $1/2$ 已位于新集 $[0,2]$ 内，其投影仍为 $1/2$，实际跳跃位移为零。两区间左右端点分别相差一，故 Hausdorff 距离为一；(31.8) 只给变化上界而不强制状态一定跳动。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

由 (31.10)，全程误差至多 $2\sqrt{9/400}=2(3/20)=3/10$。此证书覆盖整个区间，包括逼近正确采样的跳跃时点，不只是对某个终点的误差判断。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

代入总变差和九及 $\delta\le1/100$，得到
$$
 \sup_t\|x(t)-y(t)\|^2
       \le(1/10)^2+2(1/100)(4+5)=19/100.
$$
开平方为 $\sqrt{19}/10$ 的统一距离上界。两个来源分别是初值差的平方与集合路径最大偏差乘总运动长度的项。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

直接从 $[-1,1]$ 投影到自身时初始零不变，结果为零。若连续平移至 $[2,4]$，左端逐渐升高，零先保持到左端越过零，再被推至二。回到 $[-1,1]$ 的过程中起初二仍可行，但当回移区间的右端低于二后，状态被右端推回，最终为一。两端的集合虽相同，往返历史的 Hausdorff 距离与常值集合的最大差在 $[2,4]$ 处等于三，并不随压缩往返时间而变小，因此不存在对常值集合路径的一致收敛，(31.11) 不要求两个结果相同。

</div>

## 第三十二章　从归零的坐标判定线性互补的解

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解答 32.1。** 空支撑给 $z=0$，而 $w=q$ 有负分量，不可行。支撑 $\{1\}$ 给 $z_1=3/2,z_2=0$，此时 $w=(0,1/2)^{\mathsf T}\ge0$，互补成立。支撑 $\{2\}$ 给 $z_1=0,z_2=1/2$，但 $w_1=-7/2<0$。全支撑要解 $2z_1-z_2=3$、$z_1+2z_2=1$，得 $(z_1,z_2)=(7/5,-1/5)$，不满足正性。因此唯一解是 $z=(3/2,0)^{\mathsf T}$，$w=(0,1/2)^{\mathsf T}$。两个一阶主子式均为 $2$，行列式为 $5$，所以它确是 $P$ 矩阵。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解答 32.2。** $M=2\mathbf1\mathbf1^{\mathsf T}-I$，在 $\mathbf1$ 方向上乘 $5$，在其正交补上乘 $-1$，所以总行列式为 $5$。取前两个坐标的主子式，值为 $1-4=-3$，因此 $M$ 不是 $P$ 矩阵。所取 $u$ 满足 $Mu=(-1,1,0)^{\mathsf T}$。取 $z=u^+=(1,0,0)^{\mathsf T}$、$w=(Mu)^+=(0,1,0)^{\mathsf T}$，则 $q=w-Mz=(-1,-1,-2)^{\mathsf T}$。另取 $z'=u^-=(0,1,0)^{\mathsf T}$、$w'=(Mu)^-=(1,0,0)^{\mathsf T}$，得 $w'-Mz'=q$。两对各自非负且互补，给出同一右端的两个不同解。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解答 32.3。** 若 $\|u\|_\infty=1$，至少有一项 $|u_i|=1$，故 $\max_i d_i u_i^2\ge\min_i d_i$。取 $d_j=\min_i d_i$ 对应的单位向量 $e_j$，最大项恰为 $d_j$，所以 $\eta=\min_i d_i$。逐坐标求解可得 $z_i=\max(0,-q_i/d_i)$、$w_i=\max(0,q_i)$。取 $q=0$、$q'=-e_j$，则 $\|q-q'\|_\infty=1$，而两个解在第 $j$ 坐标相差 $1/d_j$，其余坐标相同，扰动界取等。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解答 32.4。** 记 $s=z_1+z_2$。当 $q=(-1,-1)^{\mathsf T}$ 时，$w=(s-1,s-1)^{\mathsf T}$。非负性要求 $s\ge1$；若 $s>1$，两项 $w_i$ 都正，互补迫使 $z=0$，矛盾。因此所有解恰为 $z\ge0,\ z_1+z_2=1$，且 $w=0$。当 $q=(-2,-1)^{\mathsf T}$ 时，$w=(s-2,s-1)^{\mathsf T}$，故 $s\ge2$ 且 $w_2>0$，于是 $z_2=0$。此时 $z_1=s>0$ 迫使 $w_1=0$，所以 $s=2$。唯一解是 $z=(2,0)^{\mathsf T}$、$w=(0,1)^{\mathsf T}$。同一个奇异矩阵对应这两组载荷时有不同解数。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解答 32.5。** 第二项总是 $w_2=z_2-1$，非负性及互补性迫使 $z_2=1$、$w_2=0$。于是 $w_1=z_1+3-t$，逐项求得

$$
z(t)=(\max(0,t-3),1)^{\mathsf T},\qquad
w(t)=(\max(0,3-t),0)^{\mathsf T}.
$$

当 $t\le3$，间隙支撑为 $\{2\}$；当 $t>3$，支撑为 $\{1,2\}$。恰在 $t=3$，第一坐标满足 $z_1=w_1=0$。该矩阵的主子式均为 $1$，所以对所有 $t$ 都只有这一组解。

</div>
