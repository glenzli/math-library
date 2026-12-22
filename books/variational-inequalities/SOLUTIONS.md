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
