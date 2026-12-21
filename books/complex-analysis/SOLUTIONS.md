# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1　解。** 若 $a=b$，距离等式对所有 $z$ 都成立，点集是整个复平面，可写为 $z=s+it$，其中 $s,t\in\mathbb R$。

若 $a\ne b$，令 $m=(a+b)/2$，并写
$$
w=\frac{z-m}{b-a}=s+it,\qquad s,t\in\mathbb R.
$$
因为 $z-a=(b-a)(w+1/2)$，$z-b=(b-a)(w-1/2)$，原等式除以 $|b-a|>0$ 后等价于 $|w+1/2|=|w-1/2|$。两边平方，得到
$$
(s+1/2)^2+t^2=(s-1/2)^2+t^2,
$$
即 $2s=0$。因此 $w=it$，且任意实数 $t$ 都给出一个解。所求参数式为
$$
z=\frac{a+b}{2}+it(b-a),\qquad t\in\mathbb R.
$$
这条直线经过中点 $m$，方向 $i(b-a)$ 垂直于 $b-a$，所以它是线段两端点 $a,b$ 的垂直平分线。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2　解。** 用 $|z|^2=z\bar z$ 展开。对 $h\ne0$，
$$
\begin{aligned}
F(z_0+h)-F(z_0)
&=\overline{z_0}h+z_0\bar h+h\bar h+(2-i)h,\\
\frac{F(z_0+h)-F(z_0)}h
&=2-i+\overline{z_0}+z_0\frac{\bar h}{h}+\bar h.
\end{aligned}
$$
沿非零的实增量趋于零时，$\bar h/h=1$，差商趋于 $2-i+\overline{z_0}+z_0$；沿非零的纯虚增量趋于零时，$\bar h/h=-1$，差商趋于 $2-i+\overline{z_0}-z_0$。若复导数存在，这两个极限必须相等，故 $2z_0=0$。

当 $z_0=0$ 时，对所有非零 $h$，差商都是 $2-i+\bar h$，其极限为 $2-i$。所以 $F$ 恰在原点复可微，且 $F'(0)=2-i$。任何非空开集都含有非零点：若其中取到的点是原点，则它还包含原点的某个开圆盘。故不存在使 $F$ 全纯的非空开集。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3　解。** （1）若 $f$ 全纯，Cauchy–Riemann 条件要求
$$
v_y=u_x=2x+2,\qquad v_x=-u_y=2y.
$$
令 $q(x,y)=v(x,y)-2xy-2y$，则 $q_x=q_y=0$。固定 $y$，由一元中值定理，$q(x,y)=q(0,y)$；再固定 $x=0$ 应用同一定理，得到 $q(0,y)=q(0,0)$。所以所有可能的 $v$ 都具有形式
$$
v(x,y)=2xy+2y+C,\qquad C\in\mathbb R.
$$
反过来，这些 $v$ 与给定的 $u$ 都具有连续的一阶偏导，并满足上述方程。因此 $f$ 在整个复平面上全纯，且
$$
f'(x+iy)=u_x+i v_x=2x+2+2iy=2z+2.
$$

（2）假设这样的非空开集存在，从中取一个开矩形 $I\times J$。在这个矩形上，必要条件是 $v_y=2x$、$v_x=-2y$。取定 $y_0\in J$。对每个固定的 $x\in I$，函数 $y\mapsto v(x,y)-2xy$ 的导数为零，故由一元中值定理，
$$
v(x,y)=v(x,y_0)+2x(y-y_0),\qquad y\in J.
$$
固定 $y$，对该等式取关于 $x$ 的偏导，得到
$$
-2y=-2y_0+2(y-y_0).
$$
这迫使 $y=y_0$，与 $J$ 是非空开区间矛盾。所以这样的开集不存在。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4　解。** 写 $h=s+it$。对 $h\ne0$，
$$
\operatorname{Re}H(h)=s+|h|^2\sin(1/|h|),\qquad
\operatorname{Im}H(h)=t.
$$
实部余项的绝对值至多是 $|h|^2$，除以 $|h|$ 后趋于零；虚部没有余项。所以两个分量在原点都实可微，实微分分别为 $(s,t)\mapsto s$ 和 $(s,t)\mapsto t$。在原点有 $u_x=v_y=1$、$u_y=v_x=0$，由命题 1.5 得 $H'(0)=1$。

设 $u=\operatorname{Re}H$。对 $x>0$，在实轴上有 $u(x,0)=x+x^2\sin(1/x)$，因而
$$
u_x(x,0)=1+2x\sin(1/x)-\cos(1/x).
$$
取 $x_n=1/(2\pi n)$，其中 $n$ 为正整数，则 $(x_n,0)\to(0,0)$，但 $u_x(x_n,0)=0$，而 $u_x(0,0)=1$。所以这个偏导在原点不连续。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5　解。** 当 $(x,y)\ne(0,0)$ 时，$x^4+y^2>0$，且
$$
2|x^2y|\le x^4+y^2
$$
由 $(x^2-|y|)^2\ge0$ 得到。因此 $|G(h)|\le |h|/2$，故 $G(h)\to0=G(0)$。

任取一条过原点的直线，写成 $h=t(a+ib)$，其中 $t\in\mathbb R$，$a,b\in\mathbb R$ 不全为零。若 $b=0$，则 $G(h)/h=0$。若 $b\ne0$，对 $t\ne0$ 有
$$
\frac{G(h)}h
=\frac{t^3a^2b}{t^4a^4+t^2b^2}
=\frac{ta^2b}{t^2a^4+b^2}\longrightarrow0.
$$
因此沿每一条这样的直线，差商极限都是零。

但沿 $h=t+it^2$，对 $t\ne0$，代入 $x=t$、$y=t^2$ 得
$$
\frac{G(h)}h=\frac{t^4}{t^4+t^4}=\frac12.
$$
由于这条曲线上 $h$ 也趋于零，差商不可能有一个统一的平面极限。所以 $G$ 在原点不复可微。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 取 $\gamma(t)=e^{it}$，$0\le t\le 2\pi$。有 $\beta_\pm=\gamma\circ\phi_\pm$，其中
$$
\phi_+(s)=2\pi s^3,\qquad \phi_-(s)=2\pi(1-s^3).
$$
两者都是从 $[0,1]$ 到 $[0,2\pi]$ 的 $C^1$ 满射，前者严格递增，后者严格递减。虽然它们的导数在 $s=0$ 为零，仍满足命题 2.3 的条件。因此 $\beta_+$ 保向，积分为 $2\pi i$；$\beta_-$ 反向，积分为 $-2\pi i$。

对 $\sigma$，按定义 2.2，
$$
\int_\sigma\frac{1}{z}\,dz=\int_0^1\frac{4\pi i e^{4\pi i s}}{e^{4\pi i s}}\,ds=4\pi i .
$$
若 $\sigma$ 是由 $\gamma$ 按命题 2.3 换参数得到的，这个积分只能是 $2\pi i$ 或 $-2\pi i$。所以 $\sigma$ 虽与 $\gamma$ 有相同的迹，却不是这样的换参数。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 在直线段上取 $z=(1+i)t$，$0\le t\le 1$。由定义 2.2，积分为
$$
\int_0^1(1-i)t(1+i)\,dt=\int_0^1 2t\,dt=1.
$$
折线的两段分别取 $z=t$ 和 $z=1+it$，都用 $0\le t\le 1$。积分之和为
$$
\int_0^1t\,dt+\int_0^1(1-it)i\,dt
=\frac12+\left(\frac12+i\right)=1+i.
$$
闭折线的最后一边是直线段 $0\to 1+i$ 的反向，依命题 2.3，闭折线积分为 $(1+i)-1=i$。

这不违背定理 2.9，因为 $f$ 不全纯。在任一点 $z$，以 $h\ne 0$ 为增量，$f$ 的差商为 $\overline h/h$；沿实增量取值 $1$，沿纯虚增量取值 $-1$，所以定义 2.5 要求的复极限不存在。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 曲线上 $|z|=R$，所以 $|z^{-2}|=R^{-2}$。又因为 $|\gamma'(t)|=R$，由定义 2.1，$L(\gamma)=\pi R$。命题 2.4 给出
$$
\left|\int_\gamma z^{-2}\,dz\right|\le \frac{\pi}{R}.
$$
由例 2.7 中 $1/z$ 的差商计算，$F(z)=-1/z$ 在开集 $\mathbb C\setminus\{0\}$ 上满足 $F'(z)=1/z^2$。该开集包含曲线的迹，且 $1/z^2$ 连续，故命题 2.6 给出
$$
\int_\gamma z^{-2}\,dz=F(-R)-F(R)=\frac{2}{R}.
$$
没有取到等号：$\pi>2$，例如在 $[0,\pi]$ 上积分时，$\sin t$ 的积分为 $2$，严格小于常数 $1$ 的积分 $\pi$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 记 $J(P,Q)$ 为 $f$ 沿有向线段 $P\to Q$ 的积分。对角线 $AC$ 把闭四边形分成闭三角形 $ABC$ 和 $ACD$。两者都包含在题设开集内，因此可用定理 2.9。按逆时针方向写出两式：
$$
J(A,B)+J(B,C)+J(C,A)=0,\qquad
J(A,C)+J(C,D)+J(D,A)=0.
$$
相加时，共用的对角线被走过两次，方向相反；依命题 2.3，$J(C,A)+J(A,C)=0$。剩下的等式为
$$
J(A,B)+J(B,C)=-J(C,D)-J(D,A)=J(A,D)+J(D,C).
$$
由定义 2.2 的接续可加性，这就是所求的两条折线积分相等。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 取 $T$ 的内部点 $p$，令 $H_r(z)=p+r(z-p)$，$T_r=H_r(T)$。按定义 2.8，$H_r(z)$ 的第 $j$ 个仿射坐标是 $(1-r)\lambda_j(p)+r\lambda_j(z)$。当 $0<r<1$、$z\in T$ 时，这三个坐标都严格为正，因此整个 $T_r$ 都在开集 $\operatorname{int}T$ 中。$f$ 在该开集上全纯，故定理 2.9 适用于 $T_r$。

映射 $H_r$ 把边映为边，并因 $r>0$ 保持行进方向和内部所在的一侧。若原边的参数化为 $\gamma$，新边可用 $H_r\circ\gamma$，速度为 $r\gamma'$。因此按定义 2.2，
$$
0=\int_{\partial T_r} f(w)\,dw
=\int_{\partial T} r f(H_r(z))\,dz.
$$

当 $r$ 从下方趋于 $1$ 时，$r f(H_r(z))$ 在原边界上 **一致** 趋于 $f(z)$。否则有 $\varepsilon_0>0$、$r_n\to 1$ 和边界点 $z_n$，使
$$
|r_n f(H_{r_n}(z_n))-f(z_n)|\ge\varepsilon_0
$$
对每个 $n$ 成立。某一条边上有无穷多个 $z_n$；在这条边上用 $[0,1]$ 参数化，再从对应参数中取收敛子列，就得到 $z_n$ 的一个子列趋于该边上一点 $z_\ast$。沿这个子列，$H_{r_n}(z_n)=(1-r_n)p+r_n z_n$ 也趋于 $z_\ast$。由 $f$ 在 $T$ 上的连续性，不等式左侧趋于零，矛盾。

最后，把命题 2.4 应用于原边界上的连续函数 $f-r f\circ H_r$，得
$$
\left|\int_{\partial T} f(z)\,dz\right|
\le P(T)\max_{z\in\partial T}|f(z)-r f(H_r(z))|.
$$
右侧趋于零，所以原三角形的边界积分也为零。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** $H$ 是非空开集；两个实部为正的点的任意凸组合仍有正实部，所以 $H$ 凸。$z+1$ 在 $H$ 中不为零，故 $f$ 在 $H$ 上全纯，满足定理 3.5 的条件。沿 $[1,z]$ 参数化，有
$$
F(z)=\int_0^1\frac{z-1}{(2+t(z-1))^2}\,dt
=\frac12-\frac1{z+1}.
$$
第二个等号是对 $-1/(2+t(z-1))$ 应用一元微积分基本定理。$z=1$ 时路径恒定，积分为零，公式也给出零。

由命题 3.2，所求路径积分为
$$
F(2-i)-F(1+i)=\frac1{2+i}-\frac1{3-i}
=\frac{1-3i}{10}.
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 沿从 $u$ 到 $v$ 的有向线段参数化，得到
$$
\int_{[u,v]}\bar\zeta\,d\zeta
=(v-u)\int_0^1\bigl(\bar u+t(\bar v-\bar u)\bigr)\,dt
=\frac{(\bar u+\bar v)(v-u)}2.
$$
因此三条边的积分依次为 $1/2$、$i$、$-1/2$，合计为 $i$。$g$ 连续；若它有原函数，命题 3.2 会使闭路径的积分为零，所以它在 $\mathbb C$ 上没有原函数。

同一线段公式给出 $F(z)=|z|^2/2$。在 $z$ 处的差商为
$$
\frac{F(z+h)-F(z)}h
=\frac12\left(\bar z+z\frac{\bar h}{h}+\bar h\right).
$$
当 $h$ 分别沿实轴和虚轴趋于零时，极限分别是 $(\bar z+z)/2$ 和 $(\bar z-z)/2$，在 $z\ne0$ 时不同。若 $z=0$，差商就是 $\bar h/2$，趋于零。故 $F$ 只在 $0$ 处复可导，导数为 $0$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 乘回 $2-\zeta$ 可核对
$$
\frac{1+\zeta}{2-\zeta}
=\frac12+\frac34\zeta+\frac38\zeta^2
 +\frac{3\zeta^3}{8(2-\zeta)}.
$$
除以 $\zeta^3$ 后，前三项合起来是一个二次多项式除以 $\zeta^3$。由命题 3.8，其积分是 $2\pi i$ 乘以二次项系数 $3/8$。最后一项变成 $3/[8(2-\zeta)]$，它在凸开圆盘 $|\zeta|<3/2$ 上全纯，而 $\gamma$ 在该盘内。由定理 3.5 和命题 3.2，这一项的积分为零。因此所求积分为 $3\pi i/4$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 定理 3.7 证明中的扩盘论证说明，存在 $R>r$ 使开圆盘 $|\zeta-a|<R$ 包含于 $U$。取
$$
r<\rho<\min\{R,|w-a|\}.
$$
商 $f(\zeta)/(\zeta-w)$ 在 $|\zeta-a|<\rho$ 中全纯，因为这个圆盘包含于 $U$，且不含 $w$。积分路径完全在这个凸开圆盘内，故由定理 3.5 和命题 3.2，所求积分为零。

在 $w=1$ 的例子中，路径经过 $1$，被积函数没有定义，因而不是通常曲线积分。参数化后，对 $0<t<2\pi$，
$$
\frac{ie^{it}}{e^{it}-1}
=\frac12\cot(t/2)+\frac{i}{2}.
$$
固定 $0<\delta<\pi$，实部在 $[\varepsilon,\delta]$ 上的积分等于 $\log\sin(\delta/2)-\log\sin(\varepsilon/2)$，随 $\varepsilon\to0^+$ 趋于 $+\infty$。一个端点的单侧积分已经发散，所以分别取极限的反常积分不收敛。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 固定 $|w-a|<r$。对任意 $|w-a|<\rho<r$，半径为 $\rho$ 的闭圆盘包含在 $f$ 全纯的开圆盘 $|\zeta-a|<r$ 内。由定理 3.7，
$$
2\pi i f(w)=\int_0^{2\pi}
 \frac{f(a+\rho e^{it})\,i\rho e^{it}}{a+\rho e^{it}-w}\,dt.
$$
选定 $\rho_0$，使 $|w-a|<\rho_0<r$。当 $(\rho,t)$ 在紧矩形 $[\rho_0,r]\times[0,2\pi]$ 上变化时，分母的模至少为 $\rho_0-|w-a|>0$。由 $f$ 在闭圆盘上的连续性，右端被积函数在这个矩形上连续，因而一致连续。所以 $\rho\uparrow r$ 时，它关于 $t$ 一致趋于把 $\rho$ 换成 $r$ 的被积函数。两个积分之差的模不超过 $2\pi$ 乘以被积函数之差的最大模，因而趋于零。取极限，再用半径为 $r$ 的圆周参数式，就得到式 (3.2)。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 令 $u=z-1$，则 $(3-z)(z+1)=(2-u)(2+u)=4-u^2$。当 $|u|<2$ 时，令 $q=u^2/4$，有 $|q|<1$。有限几何级数公式给出
$$
\frac{1}{4-u^2}
=\frac14\sum_{k=0}^{N}q^k+\frac14\frac{q^{N+1}}{1-q}.
$$
余项趋于零，所以
$$
f(z)=\sum_{k=0}^{\infty}\frac{(z-1)^{2k}}{4^{k+1}},\qquad |z-1|<2.
$$
因此 $c_{2k}=4^{-k-1}$，$c_{2k+1}=0$，其中 $k\ge0$。若 $|z-1|\ge2$，偶数次项的模为 $\frac14(|z-1|^2/4)^k$，不趋于零，故级数不收敛。收敛点恰为 $D(1,2)$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 当 $0<r<1$ 时，函数 $f(z)=1/(1-z)$ 在 $D(0,1)$ 上全纯，积分是定理 4.3 给出的零次项系数，故 $I(r)=f(0)=1$。

当 $r>1$ 时，改用 $1/\zeta$ 作为几何级数的公比。在 $C(0,r)$ 上，
$$
\frac{1}{\zeta(1-\zeta)}
=-\frac{1}{\zeta^2}\frac{1}{1-1/\zeta}
=-\sum_{k=0}^{\infty}\zeta^{-k-2}.
$$
由有限几何级数公式，截到第 $N$ 项后的误差不超过 $r^{-2}r^{-(N+1)}/(1-r^{-1})$，这个界在整条圆周上成立。由 (4.2)，带因子 $1/(2\pi i)$ 的积分误差至多为这个界的 $r$ 倍，趋于零。各项的幂次 $-k-2$ 都不是 $-1$，由 (4.5)，各项的圆周积分都是零。因此 $I(r)=0$。

半径大于 $1$ 时，圆盘包含 $f$ 的奇点 $1$，不满足定理 4.3 的全纯条件。半径等于 $1$ 时，奇点在积分路径上，这也正是题目排除 $r=1$ 的原因。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 由定理 4.3，$f$ 以 $0$ 为中心的展开在整个平面上表示 $f$。在半径为 $r$ 的圆周上，$M_r\le A(1+r)^m$。由命题 4.5，对任意 $r\ge1$，有
$$
|c_n|\le \frac{A(1+r)^m}{r^n}\le A2^m r^{m-n}.
$$
固定 $n>m$，令 $r\to\infty$，得 $c_n=0$。因此只剩从零次到 $m$ 次的项，结论也包括零多项式。取 $f(z)=z^m$，则 $|f(z)|\le(1+|z|)^m$，次数恰为 $m$；当 $m=0$ 时，这个例子是常数 $1$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 对任意 $z\in\mathbb C$，都有
$$
|1+f(z)|\ge \operatorname{Re}(1+f(z))\ge 1.
$$
所以 $1+f$ 是处处非零的整函数。定理 4.10 证明中对倒数求差商的论证只用到了全纯和分母非零，因此 $g=1/(1+f)$ 也是整函数。上式给出 $|g|\le1$，由定理 4.8，$g$ 是常数。由于 $g$ 不取零值，$f=1/g-1$ 也是常数。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 对任意 $w\in\mathbb C$，$p_w(z)=z^3+z-w$ 是三次多项式。由定理 4.10，它至少有一个复根。

若 $\alpha$ 是重根，则 $(z-\alpha)^2$ 整除 $p_w(z)$，求导后得到 $p_w'(\alpha)=0$。反过来，若 $p_w(\alpha)=p_w'(\alpha)=0$，先写 $p_w(z)=(z-\alpha)q(z)$。在 $\alpha$ 处求导得 $q(\alpha)=0$，故 $q$ 还能提取一个 $z-\alpha$，所以 $\alpha$ 是重根。

由 $p_w'(\alpha)=3\alpha^2+1=0$，得到 $\alpha=\pm i/\sqrt{3}$。再由 $p_w(\alpha)=0$，得到
$$
w=\alpha^3+\alpha=\frac{2\alpha}{3}
=\pm\frac{2i}{3\sqrt{3}},
$$
其中 $w$ 与 $\alpha$ 取同号。对这两组值，因为 $\alpha^2=-1/3$，有
$$
p_w(z)=(z-\alpha)^2(z+2\alpha).
$$
第三个根 $-2\alpha$ 与 $\alpha$ 不同，所以两种情形下的重数都恰为 $2$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 将 $z^2$ 代入例 5.4 的指数级数，得到

$$
F_\lambda(z)=\left(\frac12-\lambda\right)z^4+\frac{z^6}{6}
+\sum_{n=4}^{\infty}\frac{z^{2n}}{n!}.
$$

该展开在 $\mathbb C$ 上成立，$F_\lambda$ 全纯，且 $F_\lambda(0)=0$。若 $\lambda\ne1/2$，最低非零项的次数是 $4$，由命题 5.2，$0$ 是四阶零点，提出 $z^4$ 后的因子在 $0$ 的值为 $1/2-\lambda$。若 $\lambda=1/2$，四次项也消去，但六次项的系数始终为 $1/6$。因此 $0$ 是六阶零点，提出 $z^6$ 后的因子在 $0$ 的值为 $1/6$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 由定义 5.1，在以 $a$ 为中心的一个公共小圆盘内，可以写成

$$
f(z)=(z-a)^m A(z),\qquad g(z)=(z-a)^n B(z),
$$

其中 $A,B$ 全纯且 $A(a)B(a)\ne0$。于是 $fg=(z-a)^{m+n}AB$，而 $AB$ 在 $a$ 的值不为零，所以乘积的零点阶为 $m+n$。

若 $m<n$，则

$$
(f+g)(z)=(z-a)^m\bigl(A(z)+(z-a)^{n-m}B(z)\bigr).
$$

括号内是全纯函数，在 $a$ 的值为 $A(a)\ne0$，所以和的零点阶为 $m$。若 $n<m$，交换 $f$ 与 $g$ 不改变它们的和，同一分解给出零点阶为 $n$。

若 $m=n$，则 $f+g=(z-a)^m(A+B)$。保持原阶的充要条件是 $A(a)+B(a)\ne0$，也就是两个 $m$ 次展开系数之和不为零。事实上，若该值为零，由命题 5.2 应用于全纯函数 $A+B$，它要么在 $a$ 附近恒为零，要么可再提出 $(z-a)^\ell$，其中 $\ell\ge1$，且新因子在 $a$ 不为零。前一种情形中 $f+g$ 局部恒为零，后一种情形中 $f+g$ 的零点阶为 $m+\ell>m$。

例如在 $\mathbb C$ 上取 $a=0$、$f(z)=z^m$。取 $g(z)=-z^m+z^{m+1}$，则 $g$ 在 $0$ 也是 $m$ 阶，和为 $z^{m+1}$；改取 $g(z)=-z^m$，则和恒为零。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 假设 $K$ 中有无穷多个不同的零点，从中选出两两不同的零点组成序列 $(z_n)$。用复平面中紧集的序列性质：$K$ 中的每个序列都有一个子列收敛到 $K$ 内的点。因此有子列 $z_{n_j}\to b\in K$。至多有一项等于 $b$，删去该项不影响收敛。于是按定义 5.5，$b$ 是零点集合的积点。因为 $K\subset U$，这个积点在定义域内，与推论 5.7 矛盾。所以 $K$ 中的不同零点只有有限多个。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 不存在。假设有这样的 $f$，先把给出的等式改写成不含分母的关系。令

$$
H(z)=(1+z^2)f(z)-1,\qquad z\in D(0,2).
$$

$H$ 在整个圆盘上全纯，并且对每个正整数 $n$，

$$
H(1/n)=(1+1/n^2)\frac{n^2}{n^2+1}-1=0.
$$

这些零点趋于 $0\in D(0,2)$。由定理 5.6，$H$ 在这个连通开圆盘上恒为零。但 $i\in D(0,2)$，且 $H(i)=(1+i^2)f(i)-1=-1$，矛盾。这里先消去分母很重要：$1/(1+z^2)$ 并不是在整个 $D(0,2)$ 上全纯的比较函数。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 任取 $\rho>0$，假设有满足条件的全纯函数 $G$。例 5.10 的零点 $z_n=1-1/n$ 在 $D(0,1)$ 内，且当 $n$ 足够大时，$|z_n-1|=1/n<\rho$。对这些 $n$，有 $G(z_n)=F(z_n)=0$。现在积点 $1$ 在 $G$ 的定义域 $D(1,\rho)$ 内。由定理 5.6，$G$ 在这个连通开圆盘上恒为零。

另一方面，取 $w_n=1-1/(n+\tfrac12)$，其中 $n\ge1$。这些点在 $D(0,1)$ 内，也趋于 $1$，所以当 $n$ 足够大时，$w_n$ 落在两个圆盘的交集中。然而

$$
F(w_n)=\sin\!\left(\pi\left(n+\tfrac12\right)\right)=(-1)^n\ne0,
$$

这与 $F(w_n)=G(w_n)=0$ 矛盾。因此没有这样的 $G$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解**

$f$ 在 $z\ne0$ 处全纯，所以 $0$ 是孤立奇点。由指数函数的幂级数，对 $z\ne0$ 有
$$
f(z)=\frac{1}{z^2}\sum_{n=2}^{\infty}\frac{z^n}{n!}
=\sum_{k=0}^{\infty}\frac{z^k}{(k+2)!}.
$$
右边在每个非零点绝对收敛，因为原指数级数绝对收敛；在 $0$ 处只剩常数项。因而右边定义了整个复平面上的全纯函数 $F$，它在 $z\ne0$ 处等于 $f$。由定义 6.3，$0$ 可去。

幂级数的常数项等于 $F(0)$，一次项系数等于 $F'(0)$，所以
$$
F(0)=\frac{1}{2!}=\frac12,\qquad
F'(0)=\frac{1}{3!}=\frac16.
$$

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解**

令 $h(z)=zf(z)$。它在 $D^*(0,R)$ 上全纯，且
$$
|h(z)|\le C|z|^{1-\alpha}.
$$
由于 $1-\alpha\ge0$，在 $0<|z|<\min\{R,1\}$ 上，右边不超过 $C$。由定理 6.4，$h$ 在 $0$ 处有全纯延拓，记为 $H$。

若 $\alpha<1$，上式说明 $h(z)\to0$，故 $H(0)=0$。只要 $H(0)=0$，就有
$$
f(z)=\frac{H(z)}{z}=\frac{H(z)-H(0)}{z}\longrightarrow H'(0).
$$
这个有限极限保证 $f$ 局部有界，再用定理 6.4，知 $0$ 可去。

若 $\alpha=1$，仍有上述全纯延拓 $H$。当 $H(0)=0$ 时，同样由差商得到可去；当 $H(0)\ne0$ 时，$f(z)=z^{-1}H(z)$，由定义 6.6 和命题 6.7，$0$ 是一阶极点。取 $f(z)=1/z$ 即得到后一种情形的例子，它满足 $\alpha=1$、$C=1$ 的估计。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解**

若 $q(a)\ne0$，就记 $n=0$、$v=q$。若 $q(a)=0$，由于 $q$ 在圆盘内全纯且不在 $a$ 的任何邻域内恒为零，可用前文“零点的阶与全纯函数恒等定理”中的零点分解，在 $a$ 的某个小圆盘内写出
$$
q(z)=(z-a)^n v(z),
$$
其中 $n\ge1$ 是 $q$ 在 $a$ 的零点阶，$v$ 全纯且 $v(a)\ne0$。两种情形下，都可以由连续性缩小圆盘，使 $v$ 在其中没有零点。于是 $q$ 在相应的去心圆盘上没有零点，$p/q$ 在那里全纯。

若 $p$ 在 $a$ 的某个邻域内恒为零，进一步缩小圆盘后，商在去心部分恒为零，所以 $a$ 可去，补值为 $0$。

否则，按同样的零点分解（或在 $p(a)\ne0$ 时直接取 $m=0$、$u=p$），可在更小的圆盘上写成 $p(z)=(z-a)^m u(z)$，其中 $u$ 全纯且 $u(a)\ne0$。因此在去心部分，
$$
\frac{p(z)}{q(z)}=(z-a)^{m-n}\frac{u(z)}{v(z)}.
$$
这里 $u/v$ 在整个小圆盘上全纯，而且在 $a$ 处非零。

- 若 $m>n$，右式可以在 $a$ 处全纯延拓，补值为 $0$。
- 若 $m=n$，右式就是 $u/v$，故可去，补值为 $u(a)/v(a)$，即 $p,q$ 在 $a$ 处 Taylor 级数的首个非零系数之比。
- 若 $m<n$，右式满足定义 6.6 的精确表示，由命题 6.7，$a$ 是 $n-m$ 阶极点。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解**

（1）取 $f(z)=\overline z$。它在去心单位圆盘上连续，且 $|f(z)|=|z|<1$。若有全纯延拓 $F$，由连续性和 $f(z)\to0$，必有 $F(0)=0$。于是 $F$ 在原点的差商为 $\overline z/z$。沿非零实数 $z$ 趋于 $0$，差商恒为 $1$；沿非零纯虚数 $z$ 趋于 $0$，差商恒为 $-1$。因此 $F'(0)$ 不存在，排除了全纯延拓。有界和连续不能替代定理 6.4 中去心圆盘上的全纯性。

（2）取 $f(z)=\exp(-1/z^2)$。指数函数全纯，$-1/z^2$ 在 $z\ne0$ 处全纯，故它们的复合在去心单位圆盘上全纯。对非零实数 $x$，$f(x)=e^{-1/x^2}\to0$。但对非零实数 $y$，
$$
|f(iy)|=e^{1/y^2}\longrightarrow+\infty\qquad (y\to0).
$$
因此 $f$ 不在任何去心小圆盘上有界，定理 6.4 排除了全纯延拓。尽管从实轴两侧得到的是同一个有限极限，仍不能把它当作复平面中的极限。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解**

由定义 6.6，在某个小圆盘的去心部分有 $f(z)=(z-a)^{-m}g(z)$，其中 $g$ 在整个小圆盘上全纯，且 $g(a)\ne0$。因此 $g$ 正是 $(z-a)^m f(z)$ 的全纯延拓。在去心部分，
$$
H_b(z)=\frac{g(z)-b}{z-a}.
$$
取 $b=g(a)$ 时，右式是 $g$ 在 $a$ 处的差商，因而在 $z\to a$ 时趋于 $g'(a)$。这给出局部有界性；又因为 $H_b$ 在去心圆盘上全纯，由定理 6.4，它在 $a$ 处可去，补值为 $g'(a)$。

反过来，若 $H_b$ 可去，由定理 6.4，它在某个去心小圆盘上有界，故 $(z-a)H_b(z)\to0$。而 $(z-a)H_b(z)=g(z)-b\to g(a)-b$，从而 $b=g(a)$。所以这个选择是唯一的。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 令 $w=z-1$，于是 $F(z)=1/(w^2(w-2))$。当 $0<|w|<2$ 时，$|w/2|<1$，所以
$$
F(z)=-\frac{1}{2w^2}\frac{1}{1-w/2}
=-\sum_{k=0}^{\infty}\frac{w^{k-2}}{2^{k+1}}.
$$
其中 $k=1$ 的项给出 $c_{-1}=-1/4$。当 $|w|>2$ 时，$|2/w|<1$，改写为
$$
F(z)=\frac{1}{w^3}\frac{1}{1-2/w}
=\sum_{k=0}^{\infty}2^k w^{-k-3}.
$$
所有次数都不大于 $-3$，所以这一环域上的 $c_{-1}=0$。两个圆周积分分别用各自环域内的系数。由定理 7.5 的 (7.2)，
$$
\int_{C_\rho}F(z)\,dz
=2\pi i\,c_{-1}
=\begin{cases}
-\pi i/2,&0<\rho<2,\\
0,&\rho>2.
\end{cases}
$$

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 对任意正整数 $m$，在 $0<\rho<\varepsilon$ 的圆周上用定理 7.5 的系数公式：
$$
|c_{-m}|=\left|\frac{1}{2\pi i}\int_{C_\rho}f(\zeta)(\zeta-a)^{m-1}\,d\zeta\right|
\le \rho\,M\rho^{-\sigma}\rho^{m-1}
=M\rho^{m-\sigma}.
$$
左边与 $\rho$ 无关。当 $m>\sigma$ 时令 $\rho\downarrow0$，便有 $c_{-m}=0$。于是令 $p=\lfloor\sigma\rfloor$，只有 $-p,\ldots,-1$ 次项可能出现在主部中。它们若全为零，按命题 7.7，$a$ 可去；否则取其中最低的非零次数 $-q$，同一命题给出 $q$ 阶极点，且 $1\le q\le p$。特别地，$p=0$ 时只有可去的情形。

当 $p\ge1$ 时，取 $f(z)=(z-a)^{-p}$。在 $0<|z-a|<\min(1,R)$ 内，因 $p\le\sigma$，有 $|z-a|^{-p}\le |z-a|^{-\sigma}$，所以在足够小的去心圆盘内满足假设。它在 $a$ 恰有 $p$ 阶极点。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 若 $1/2<|z|<2$，则 $1/2<|1/z|<2$。将 $1/z$ 代入 $f$ 的两串展开，得到
$$
f(1/z)=c_0+\sum_{m=1}^{\infty}c_m z^{-m}
+\sum_{m=1}^{\infty}c_{-m}z^m.
$$
两串都收敛，不需要把任何一串重新排序。由 $f(1/z)=f(z)$ 和定理 7.5 的唯一性，比较 $z^m$ 的系数即得 $c_m=c_{-m}$（$m\ge1$），从而结论对所有整数成立。

若有定义在 $|z|<2$ 上的全纯延拓，它的中心 Taylor 级数在这个圆盘内收敛到延拓函数。限制到原环域，这是一个没有负幂的 Laurent 级数。由唯一性，$c_{-m}=0$（$m\ge1$），对称关系又给出 $c_m=0$，故 $f=c_0$。没有延拓假设时，$f(z)=z+1/z$ 就是非常数例子：它在环内全纯，代入 $1/z$ 两项互换。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 在 $1\le|z|\le2$ 上，两串的每项的模都不超过 $1/m^2$，所以两串都绝对且一致收敛。若 $0<|z|<1$，则第二串项的模为 $|z|^{-m}/m^2$，相邻项之比趋于 $|z|^{-1}>1$，故项不趋于零。若 $|z|>2$，第一串同理，项的模之比趋于 $|z|/2>1$。因此收敛点恰为 $1\le|z|\le2$。

令 $P(w)=\sum_{m=1}^{\infty}w^m/m^2$。在 $|w|<1$ 内，幂级数收敛并定义全纯函数。在 $1<|z|<2$ 内，$z/2$ 和 $1/z$ 都在单位圆盘内，故 $H(z)=P(z/2)+P(1/z)$ 全纯。

不能在 $2$ 附近作所求的全纯延拓。为此沿实轴取 $3/2\le x<2$。用幂级数在收敛圆内可逐项求导的性质，再用链式法则，得
$$
H'(x)=\frac{1}{x}\sum_{m=1}^{\infty}\frac{(x/2)^m}{m}
-\frac{1}{x}\sum_{m=1}^{\infty}\frac{x^{-m}}{m}.
$$
第二项的模有统一上界，因为 $x^{-1}\le2/3$，可用几何级数估计。第一项的各项为正；对任意固定的 $N$，它的前 $N$ 项之和在 $x\uparrow2$ 时趋于 $\tfrac12\sum_{m=1}^{N}1/m$。这些极限随 $N$ 无界，所以第一项趋于 $+\infty$，$H'(x)$ 也趋于 $+\infty$。若存在所求延拓，其导数在 $2$ 附近连续，并在开环域与该邻域的交集上等于 $H'$，这与上述无界行为矛盾。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 若 $F$ 是整个环域上的原函数，则沿任意环内圆周 $C_\rho$ 积分时，$\int_{C_\rho}f(\zeta)\,d\zeta=0$。这是因为沿参数曲线积分 $F'$ 得到 $F$ 的终点值减起点值，而两点相同。定理 7.5 的 (7.2) 随即给出 $c_{-1}=0$。

反过来，设 $c_{-1}=0$，令
$$
F_N(z)=\sum_{\substack{-N\le n\le N\\n\ne-1}}
\frac{c_n}{n+1}(z-a)^{n+1}.
$$
在任一闭子环 $s\le|z-a|\le t$ 上，每项的模不超过 $t|c_n(z-a)^n|$，因为 $|n+1|\ge1$。由定理 7.5 的绝对值级数估计，$F_N$ 在闭子环上一致收敛到某个函数 $F$；逐点极限给出同一个定义在整个环域上的 $F$。同时，$F_N'$ 是 $f$ 的 Laurent 部分和，因为被省去的 $c_{-1}$ 为零，所以 $F_N'$ 在每个闭子环上一致收敛到 $f$。

固定环内一点 $z_0$，令 $h$ 足够小，使线段 $[z_0,z_0+h]$ 落在同一个闭子环内。对有限和 $F_N$ 有
$$
F_N(z_0+h)-F_N(z_0)=\int_{[z_0,z_0+h]}F_N'(\zeta)\,d\zeta.
$$
由一致收敛可在等式两边取极限：右侧的积分误差不超过线段长度乘以 $|F_N'-f|$ 在该闭子环上的上界。于是对 $h\ne0$，
$$
\frac{F(z_0+h)-F(z_0)}{h}=\int_0^1 f(z_0+\lambda h)\,d\lambda.
$$
由 $f$ 在 $z_0$ 连续，右边在 $h\to0$ 时趋于 $f(z_0)$。所以 $F'(z_0)=f(z_0)$；$z_0$ 任意，故 $F$ 是整个环域上的原函数。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 指数的幂级数在全平面收敛。代入 $1/z$，并对第二个函数减去常数项再除以 $z$，得到
$$
f(z)=\sum_{n=0}^\infty \frac{z^{-n}}{n!},\qquad
g(z)=\sum_{n=1}^\infty \frac{z^{-(n+1)}}{n!}.
$$
在任意闭子环域上，$|1/z|$ 有上界，因而这些级数一致收敛。由 Laurent 展开的唯一性，它们是相应的 Laurent 级数。两者都有无穷多个非零负幂系数。若奇点可去，延拓后的 Taylor 展开不含负幂；若为 $m$ 阶极点，乘以 $z^m$ 后可全纯延拓，故负幂只能有有限项。因此两者在 $0$ 处都是本性奇点。

$f$ 的 $z^{-1}$ 系数是 $1$，$g$ 的展开从 $z^{-2}$ 开始，故留数为零。两函数在任意穿孔圆盘 $0<|z|<R$ 上全纯。取 $R>r$，由命题 8.2 得
$$
\int_{C(0,r)} f(z)\,dz=2\pi i,\qquad
\int_{C(0,r)} g(z)\,dz=0.
$$

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 约去 $z-1$ 后得到
$$
f(z)=\frac{z+1}{z(z-2)}.
$$
右端在 $1$ 附近全纯，故补值为 $f(1)=-2$。补值之后仅有 $0$ 和 $2$ 两个极点。由命题 8.6 的 $m=1$ 情形，
$$
\operatorname{Res}(f,0)=\frac{1}{-2}=-\frac12,\qquad
\operatorname{Res}(f,2)=\frac{3}{2}.
$$
当 $0<r<2$ 时，只有 $0$ 在内部，取 $U=\mathbb C\setminus\{2\}$ 即可应用定理 8.5；当 $r>2$ 时，两极点都在内部，可取 $U=\mathbb C$。因此
$$
\int_{C(0,r)} f(z)\,dz=
\begin{cases}
-\pi i,&0<r<2,\\
2\pi i,&r>2.
\end{cases}
$$
$r=1$ 属于第一种情形。虽然 $1$ 落在圆周上，补值后的函数在该点附近已经全纯。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 三角形内部由 $x>-1$、$y>-1$、$x+y<2$ 给出，其中 $z=x+iy$。因此 $1$ 在内部，$-2$ 在外部。取 $U=\mathbb C\setminus\{-2\}$，则被积函数在 $U\setminus\{1\}$ 上全纯。设
$$
g(z)=\frac{z+b}{z+2}=1+\frac{b-2}{z+2}.
$$
$g$ 在 $1$ 附近全纯，且 $g''(z)=2(b-2)/(z+2)^3$。由命题 8.6，被积函数在 $1$ 处的留数是 $g''(1)/2!=(b-2)/27$。这个计算不要求 $g(1)\ne0$，故也包括分子在 $1$ 处消掉一个因子的情形。由定理 8.5，
$$
\int_\Gamma\frac{z+b}{(z-1)^3(z+2)}\,dz=\frac{2\pi i(b-2)}{27}.
$$
积分恰在 $b=2$ 时为零。此时被积函数在 $1$ 附近等于 $(z-1)^{-3}$，所以 $1$ 仍是三阶极点。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 记 $p=\deg P$、$q=\deg Q$，$Q$ 的首项系数为 $q_0\ne0$。取 $R$ 足够大，使 $Q$ 的所有零点都在 $C(0,R)$ 内。对 $|z|=R$，当 $R\ge1$ 时，$|P(z)|\le A R^p$，其中 $A$ 可取 $P$ 的各项系数的模之和。$Q$ 的低次项的模之和除以 $R^q$ 后趋于零，所以对充分大的 $R$，
$$
|Q(z)|\ge \frac{|q_0|}{2}R^q\qquad (|z|=R).
$$
于是圆周上的 $|P(z)/Q(z)|$ 不超过 $(2A/|q_0|)R^{-2}$。圆周长为 $2\pi R$，故
$$
\left|\int_{C(0,R)}\frac{P(z)}{Q(z)}\,dz\right|
\le \frac{4\pi A}{|q_0|R}\longrightarrow 0.
$$
另一方面，$P/Q$ 在 $Q$ 的零点之外全纯，故对这些大圆可应用定理 8.5。$Q$ 的零点若可去，留数为零；其余零点就是要计入的极点。于是左侧积分始终等于全部有限极点的留数之和乘以 $2\pi i$，不随 $R$ 改变。这个常数的模趋于零，所求留数之和便为零。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 对 $0<|t|\le\pi$，利用 $e^{it}-1=2ie^{it/2}\sin(t/2)$，得到
$$
\frac{i e^{it}}{(e^{it}-1)^2}=-\frac{i}{4\sin^2(t/2)}.
$$
这次参数被积函数是偶函数。两段截断积分相加，得到
$$
-\frac i2\int_\varepsilon^\pi\frac{dt}{\sin^2(t/2)}
=-i\cot\frac{\varepsilon}{2}.
$$
由于 $\cot(\varepsilon/2)\to+\infty$，对称截断也没有有限极限。若两个单侧反常积分都收敛，它们的截断和必定收敛；因此这里同样不存在普通反常积分。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 的解答。** $Q$ 在整个复平面上全纯，零点只有 $1$ 和 $-2$，阶数分别为 $2$ 和 $3$。它们到原点的距离分别为 $1$ 和 $2$，所以三个指定的圆周上均无零点。半径为 $1/2$ 的圆盘两个零点都不包含；半径为 $3/2$ 的圆盘只包含 $1$；半径为 $3$ 的圆盘包含两者。由定理 9.4，$I_r$ 等于圆盘内按重数计的零点数，而总辐角增量是 $2\pi I_r$。因此
$$
\begin{array}{c|ccc}
r & 1/2 & 3/2 & 3\\ \hline
I_r & 0 & 2 & 5\\
\Delta\arg(Q\circ\gamma_r) & 0 & 4\pi & 10\pi
\end{array}
$$

若 $r=1$，圆周经过零点 $1$；若 $r=2$，圆周经过零点 $-2$。这两个情形下，$Q\circ\gamma_r$ 都经过原点，不能按定义 9.1 沿整条曲线取连续辐角。相应地，
$$
\frac{Q'(z)}{Q(z)}=\frac{2}{z-1}+\frac{3}{z+2}
$$
在积分路径上有极点，定理 9.4 的边界非零条件不成立。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 的解答。** 取比较函数 $Q(z)=z^2(z-1)$。在 $|z|=1/2$ 上，$|z-1|\ge 1-|z|=1/2$；在 $|z-1|=1/2$ 上，$|z|\ge1-|z-1|=1/2$。所以在两个圆周上都有
$$
|Q(z)|=|z|^2|z-1|\ge\frac18>\frac1{10}=|P(z)-Q(z)|.
$$
$Q$ 和扰动项在整个复平面上全纯。由定理 9.5，$P$ 和 $Q$ 在各个圆盘内的计数相同。$Q$ 在 $0$ 有一个二阶零点，在 $1$ 有一个一阶零点，所以两个圆盘内的计数分别为 $2$ 和 $1$。

后一个圆盘关于实轴对称，而 $P$ 的系数都是实数。若其中的零点 $\zeta$ 非实，则 $P(\overline\zeta)=\overline{P(\zeta)}=0$，而且 $\overline\zeta$ 也在这个圆盘内。这就给出了两个不同的零点，与计数为 $1$ 矛盾。因此该零点是实数，并且是单零点。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 的解答。** 方形边界由四条线段组成，可以正向分段光滑地走完一周。在边界上，至少有一个坐标的绝对值等于 $1$，所以 $|z|\ge1$；同时 $\operatorname{Re}z\le1$，故 $|e^{z-1}|=e^{\operatorname{Re}z-1}\le1$。于是
$$
|F(z)-z^3|
\le\frac{|z|}{2}+\frac14
\le\frac34|z|
<|z|^3.
$$
比较函数 $z^3$ 和扰动项都全纯于整个复平面。由定理 9.5，$F$ 在边界上无零点，而且在 $D$ 内与 $z^3$ 一样有三个零点，按重数计。再由定理 9.4，沿边界正向走一周时，$F$ 的总辐角增量为 $2\pi\cdot3=6\pi$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 的解答。** 若在某个边界点有 $f(z)=0$，由 $|g(z)|\le |f(z)|$ 得 $g(z)=0$，与 $f+g$ 在边界非零矛盾。因此 $f$ 在边界处处非零。对 $0\le t<1$ 及 $z\in\partial D$，
$$
|f(z)+tg(z)|\ge |f(z)|-t|g(z)|\ge(1-t)|f(z)|>0.
$$
$t=1$ 时，$f+g$ 在边界非零正是题设。所以 $F_t=f+tg$ 在整个同伦过程中都没有边界零点。由紧性，$|F_t(z)|$ 在 $[0,1]\times\partial D$ 上有正的最小值。于是可沿用定理 9.5 证明中的积分连续性论证：$F_t'/F_t$ 在这个紧集上连续，围道积分随 $t$ 连续；由定理 9.4，积分除以 $2\pi i$ 等于整数 $N_D(F_t)$。这个整数必须恒定，取两个端点即得结论。

若没有模长比较，可在单位圆盘取 $f(z)=z$、$g(z)=2$。$f$ 与 $f+g=z+2$ 都没有边界零点，前者在圆盘内有一个零点，后者没有。这里 $F_{1/2}(-1)=0$，所以虽然两个端点函数都避开了边界零点，直线同伦中途却没有避开。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 的解答。** 令 $M(z)=|f(z)|-|g(z)|$。它在闭圆盘上一致连续，在外圆周上的最小值
$$
m=\min_{|\zeta-c|=R}M(\zeta)
$$
严格为正。取 $0<\eta<R$，使闭圆盘内距离不超过 $\eta$ 的两点，其 $M$ 值之差的绝对值小于 $m/2$。

对满足 $R-\eta\le |z-c|\le R$ 的点，取同一半径方向上的外圆周点
$$
\zeta=c+R\frac{z-c}{|z-c|}.
$$
则 $|z-\zeta|=R-|z-c|\le\eta$，故 $M(z)>m/2$。在这一圈靠近边界的区域里，$|f(z)|\ge M(z)>0$，且 $|f(z)+g(z)|\ge M(z)>0$。两个函数都没有零点落在这里。

取 $\rho=R-\eta/2$。圆盘 $D_\rho=\{z:|z-c|<\rho\}$ 的闭包包含在开集 $D$ 内，因此 $f,g$ 在 $\overline{D_\rho}$ 的一个开邻域上全纯，而且在 $|z-c|=\rho$ 上满足 $|g|<|f|$。定理 9.5 给出 $f$ 与 $f+g$ 在 $D_\rho$ 内的零点数有限且相同。由于 $D$ 中余下的部分没有这两个函数的零点，这也就是整个 $D$ 内的计数。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 在 $|z|=1$ 上有 $|f(z)|=|2+z|\ge1$。若 $|w|<1$，则 $|(f(z)-w)-f(z)|=|w|<|f(z)|$。由 Rouché 定理，$f-w$ 和 $f$ 在单位圆盘中有相同的零点数，且都在圆周上无零点。$f$ 的三个按重数计的圆盘内零点都来自 $z^3$，因为另一个零点 $-2$ 在圆盘外。

若 $w=0$，圆盘内是一个三阶零点 $0$。若 $w\ne0$，任何解都不是 $0$，而
$$
f'(z)=z^2(6+4z)
$$
的另一个零点 $-3/2$ 在圆盘外。因此这些解处导数非零，都是单根，有三个不同的解。边界例子是 $w=-1$：$f(-1)=-1$，而 $|-1|=1$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $f$ 在闭环域的一个开邻域内全纯，且不恒定；最大模只能在边界上取得。对固定半径 $r>0$，写 $z=re^{it}$，则
$$
|f(z)|^2=r^2+r^{-2}+2\cos(2t)\le (r+r^{-1})^2.
$$
等号恰在 $t$ 是 $\pi$ 的整数倍时成立。内圆周的最大值是 $1/3+3=10/3$，外圆周的最大值是 $2+1/2=5/2$。故闭环域的最大值为 $10/3$，恰在 $z=\pm1/3$ 取得。只看外圆周会漏掉这一最大值。

最小值为零，因为 $f(z)=0$ 等价于 $z^2=-1$，两个解 $z=\pm i$ 都在环域内。它们也是所有最小点。这并不违反最小模的边界推论：本题的 $f$ 有零点，不能把 $1/f$ 当作全环域上的全纯函数。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 若 $f\equiv0$，不等式与导数结论都成立，且不在任何 $a_j$ 的点不会取等号。以下设 $f$ 不恒为零，令 $h_0=f$。逐个定义
$$
h_j=\frac{h_{j-1}}{\phi_{a_j}}\qquad(1\le j\le m),
$$
并把 $a_j$ 处的值按可去奇点补上。理由是 $\phi_{a_j}$ 在 $a_j$ 只有一个一阶零点，在圆盘内无别的零点；按题意，已去掉先前各因子后，$h_{j-1}$ 在 $a_j$ 仍至少有一阶零点。这个除法在其他点不改变零点的阶，在 $a_j$ 则把阶数降一。

归纳证明 $|h_j|\le1$。已知 $|h_{j-1}|\le1$，且 $h_{j-1}(a_j)=0$，故最大模原理排除了模为 $1$ 的内点：若有这样的点，$h_{j-1}$ 将是模为 $1$ 的常数，与它有零点矛盾。因此 $h_{j-1}$ 把圆盘送进圆盘。对它以 $a_j$ 为基点应用 Schwarz–Pick 的第一个不等式，利用 $\phi_0$ 是恒等函数，得到 $|h_{j-1}(z)|\le|\phi_{a_j}(z)|$。在 $a_j$ 外相除得 $|h_j|\le1$，在 $a_j$ 用连续性得到同一结论。归纳从 $h_0=f$ 开始。

现在 $f=h_m\prod_{j=1}^m\phi_{a_j}$，得到所求上界。若在所有已知零点以外的某点取等号，则 $|h_m|$ 在该点达到最大值 $1$，故 $h_m\equiv\lambda$、$|\lambda|=1$。也就是 $f=\lambda\prod_{j=1}^m\phi_{a_j}$；反之这样的乘积在所求不等式中处处取等号。当所有 $a_j=0$ 时，$f(z)=z^m h_m(z)$；在零点比较幂级数系数，得 $|f^{(m)}(0)|=m!|h_m(0)|\le m!$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 令 $u=\phi_a(z)\ne0$、$v=\phi_b(w)$。若有这样的 $f$，则 $H=\phi_b\circ f\circ\phi_a^{-1}$ 满足 $H(0)=0$、$H(u)=v$，由 Schwarz 引理知 $|v|\le|u|$。反过来，若 $|v|\le|u|$，令 $c=v/u$，取 $H(\zeta)=c\zeta$。它全纯且把圆盘送入圆盘，所需的 $f$ 是 $\phi_b^{-1}\circ H\circ\phi_a$。所以充要条件为 $|\phi_b(w)|\le|\phi_a(z)|$。

若 $|v|=|u|$，Schwarz 引理迫使 $H$ 是旋转，其系数只能是 $c$，解唯一。若 $|v|<|u|$，在 $H(\zeta)=c\zeta$ 之外，还可用
$$
H_\epsilon(\zeta)=\zeta\bigl(c+\epsilon(\zeta-u)\bigr)
$$
其中 $\epsilon\ne0$ 且 $|\epsilon|(1+|u|)<1-|c|$。圆盘内括号的模小于 $1$，所以 $H_\epsilon$ 也是圆盘自映射，并且 $H_\epsilon(0)=0$、$H_\epsilon(u)=v$。取不同的 $\epsilon$ 得到不同的 $f$。故可解时，解唯一恰发生在上面的等号情形。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 对 $z\in\mathbb H$，直接计算有
$$
1-|T(z)|^2=\frac{4\operatorname{Im}z}{|z+i|^2},\qquad
|T'(z)|=\frac{2}{|z+i|^2}.
$$
第一式为正，故 $T(z)\in\mathbb D$。其逆为 $T^{-1}(w)=i(1+w)/(1-w)$。对 $|w|<1$，逆的虚部是 $(1-|w|^2)/|1-w|^2>0$，所以两式确给出双全纯映射。令 $G=T\circ F\circ T^{-1}$。对 $G$ 在 $T(z)$ 处应用 Schwarz–Pick 的导数式，再由链式法则与 $T'(z)\ne0$，
$$
\frac{|T'(F(z))|\,|F'(z)|}{1-|T(F(z))|^2}
\le \frac{|T'(z)|}{1-|T(z)|^2}.
$$
代入前两式，左右两边分别成为 $|F'(z)|/(2\operatorname{Im}F(z))$ 与 $1/(2\operatorname{Im}z)$，即所求不等式。这些变换均保持等号，故在某点取等号等价于 $G$ 为圆盘自同构；通过 $T$ 共轭，这又等价于 $F$ 为 $\mathbb H$ 的自同构。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 写 $u(x,y)=\frac12\log(x^2+y^2)$。在穿孔圆盘上它为 $C^2$，且
$$
u_x=\frac{x}{x^2+y^2},\quad
u_y=\frac{y}{x^2+y^2},\quad
u_{xx}=\frac{y^2-x^2}{(x^2+y^2)^2},\quad
u_{yy}=\frac{x^2-y^2}{(x^2+y^2)^2}.
$$
所以 $\Delta u=0$。假设存在单值共轭 $v$，则必须有 $v_x=-u_y$、$v_y=u_x$。固定 $0<r<1$，取 $\gamma(t)=(r\cos t,r\sin t)$，于是
$$
\frac{d}{dt}v(\gamma(t))
=\frac{-r\sin t}{r^2}(-r\sin t)+\frac{r\cos t}{r^2}(r\cos t)=1.
$$
从 $0$ 积到 $2\pi$ 得 $v(\gamma(2\pi))-v(\gamma(0))=2\pi$，但两端是同一点，单值函数的差应为零。这就是障碍。它不妨碍在每个不含原点的小圆盘上选取共轭。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 取 $F(z)=-1+2z-i z^2$，它是全纯多项式。在圆周上，$\operatorname{Re}(2e^{it})=2\cos t$ 且 $\operatorname{Re}(-i e^{2it})=\sin(2t)$，所以 $\operatorname{Re}F$ 正好给出指定数据。由命题 11.2 和定理 11.6，它是唯一的调和解。两套坐标下分别为
$$
u(re^{i\theta})=-1+2r\cos\theta+r^2\sin(2\theta),
\qquad u(x+iy)=-1+2x+2xy.
$$
故 $u(0)=-1$，$u_x(0)=2$、$u_y(0)=0$。二次角度模式不改变圆心值和圆心的一阶导数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 在 $z=r>0$ 处，核 $p_r(t)$ 为偶函数而 $G(t)$ 为奇函数，所以它们的乘积在整个对称周期上的积分是零。

先给一个可以随位置缩小的尾项估计。若 $h=1-r$、$1/2\le r<1$、$0<|s|\le\pi$，则由 $\sin(|s|/2)\ge |s|/\pi$，
$$
1-\cos s=2\sin^2(s/2)\ge \frac{2s^2}{\pi^2},\qquad
p_r(s)\le \frac{\pi^2h}{s^2}.
$$
因此对 $0<\delta\le\pi$，
$$
\int_{\delta\le |s|\le\pi}p_r(s)\,d\mu(s)
\le\pi h\int_\delta^\pi s^{-2}\,ds\le\frac{\pi h}{\delta}.
$$
取 $\theta_+=\sqrt h$、$\delta=\sqrt h$。若 $|s|<\delta$，则 $0<\theta_+-s<2\sqrt h<\pi$，于是 $G(\theta_+-s)=1$。按总质量为 $1$ 的卷积式写出 $U(re^{i\theta_+})-1$，只有尾部可能不为零，差的绝对值至多 $2\pi\sqrt h$。故 $U(z_+(r))\to1$。同理，当 $\theta_-=-\sqrt h$ 且 $|s|<\sqrt h$ 时，$-\pi<\theta_--s<0$，故 $U(z_-(r))\to-1$。两个曲线都趋向 $1$，沿正实半径的极限却是 $0$；因此在这个边界跳点处没有从圆盘内任意趋近的极限。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 记 $h=1-r$。由上题中的余弦估计及 $2r\ge1$，
$$
p_r(s)
=\frac{h(1+r)}{h^2+2r(1-\cos s)}
\le\frac{2h}{h^2+2s^2/\pi^2}
\qquad(|s|\le\pi).
$$
从积分中减去 $G(\theta)$，再用假设中的 $L|s|$ 控制被积的函数差。用核的对称性计算
$$
\begin{aligned}
|u(re^{i\theta})-G(\theta)|
&\le L\int_{-\pi}^{\pi}|s|p_r(s)\,d\mu(s)\\
&\le \frac{2Lh}{\pi}\int_0^\pi\frac{s}{h^2+2s^2/\pi^2}\,ds
=\frac{\pi L h}{2}\log(1+2/h^2).
\end{aligned}
$$
右端不含 $\theta$，故也控制一致误差。

对题给周期函数 $G$，每个线段的斜率绝对值为 $1$，并且线段在接缝连续，故全实轴上有 Lipschitz 常数 $1$。在 $\theta=0$ 处，$G(0)=0$、$G(-s)=|s|$（$|s|\le\pi$）。由 $1-\cos s\le s^2/2$，得分母 $h^2+2r(1-\cos s)\le h^2+s^2$，而分子 $h(1+r)\ge h$，于是
$$
u(r)-G(0)\ge\frac h\pi\int_0^\pi \frac{s}{h^2+s^2}\,ds
=\frac{h}{2\pi}\log(1+\pi^2/h^2).
$$
误差除以 $h$ 的下界随 $h\downarrow0$ 发散，所以这个固定数据的误差也不是 $O(h)$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** $u(z)=P_z(0)$ 是 $(1+z)/(1-z)$ 的实部，在圆盘内调和且严格为正，$u(0)=1$。对 $0\le r<1$，
$$
u(r)=\frac{1-r^2}{(1-r)^2}=\frac{1+r}{1-r},
\qquad
u(-r)=\frac{1-r^2}{(1+r)^2}=\frac{1-r}{1+r}.
$$
因此在同一半径上，上下两个系数都能取到。若固定的是另一个方向，可以将这些例子预先旋转到该方向，仍为正调和函数，仍有相同的圆心值。由此整个函数类的统一系数不能改进。

当 $\zeta\in\mathbb T$ 且 $\zeta\ne1$ 时，$|1-r\zeta|^2\to|1-\zeta|^2>0$，$1-r^2\to0$，故 $u(r\zeta)\to0$。在 $\zeta=1$ 方向则有 $u(r)\to+\infty$。所以它和零函数有相同的几乎处处径向边界值 $0$；由于两者不同，在题目允许的较大解类中不唯一。这不和定理 11.6 矛盾，$u$ 没有连续延拓到整个闭圆盘。

</div>
