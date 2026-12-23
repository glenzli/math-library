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

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解 12.1。** 对每个非空紧集 $K\subset\mathbb D$，可选 $0<r<1$ 使 $K\subset\{|z|\le r\}$。于是 $\|f_n\|_K\le r^n\to0$。但每个 $n\ge1$ 都有 $\sup_{\mathbb D}|z|^n=1$，只需沿正半径令 $z\to1$ 即可逼近上确界，所以不是在整个域上一致收敛。

固定 $k\ge1$。当 $n\ge k$ 时，$f_n^{(k)}(z)=n(n-1)\cdots(n-k+1)z^{n-k}$，所以在 $K$ 上的模不超过 $n^k r^{n-k}$。此数随 $n\to\infty$ 趋零，因为相邻两项之比趋于 $r<1$。而在整个 $\mathbb D$ 上，
$$
\sup_{z\in\mathbb D}|f_n^{(k)}(z)|=n(n-1)\cdots(n-k+1),
$$
当 $n=k$ 时为常函数的模，当 $n>k$ 时仍可沿正半径逼近。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解 12.2。** 若 $|z|\le R$，则 $|p_n(z)|\le(1+R/n)^n\le e^R$，因为对 $t\ge0$ 有 $1+t\le e^t$。每个紧集都落在这样的闭圆盘里，故 $(p_n)$ 局部一致有界。由二项式展开，对固定 $k\ge0$ 和 $n\ge k$，
$$
p_n^{(k)}(0)=k!\binom{n}{k}n^{-k}
=\prod_{j=0}^{k-1}(1-j/n)\longrightarrow1.
$$
$k=0$ 时右边为空积，值为 $1$。

任一子列按定理 12.4 还有局部一致收敛的进一步子列，记其全纯极限为 $p$。由定理 12.2，$p^{(k)}(0)=1$ 对所有 $k\ge0$ 成立；因此 $p$ 在原点的幂级数是 $\sum_{k\ge0} z^k/k!$，也就是 $e^z$ 的幂级数。两整函数由恒等定理在整个平面上一致。若原序列不局部一致趋向 $e^z$，就有一块非空紧集 $K$、$\varepsilon>0$ 和一条子列，其在 $K$ 上与 $e^z$ 的上确界误差始终不小于 $\varepsilon$。这条子列不可能再有局部一致趋向 $e^z$ 的子列，矛盾。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解 12.3。** 记 $p(z)=(z-\tfrac12)(z+\tfrac12)$。在任一小圆的圆周 $|z\mp \tfrac12|=\tfrac14$ 上，另一个因子的模至少为 $1-\tfrac14=\tfrac34$，故 $|p(z)|\ge3/16$。又 $|z|\le3/4$，所以 $|e^z/n|\le e^{3/4}/n$。在单位圆周上，$|p(z)|=|z^2-1/4|\ge3/4$，而 $|e^z/n|\le e/n$。因此
$$
n>\max\{16 e^{3/4}/3,\;4e/3\}
$$
时，三条圆周上都满足 Rouché 定理的严格不等式。每个小圆盘内的零点数分别和 $p$ 一样，为一，故该零点简单。两个小圆盘不相交且都在 $\mathbb D$ 内；单位圆盘内总共两个零点（计重数），所以没有其他零点。

对 $z_n^+$，由 $p(z_n^+)=-e^{z_n^+}/n$ 和 $|z_n^++1/2|\ge3/4$，得到
$$
|z_n^+-1/2|\le\frac{4e^{3/4}}{3n}.
$$
对 $z_n^-$ 改用 $|z_n^--1/2|\ge3/4$，得 $|z_n^-+1/2|\le4e^{3/4}/(3n)$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解 12.4。** 由推论 12.7，$f$ 单射且全纯。记 $g=f^{-1}$；[第十章](10_open_mapping_and_schwarz_pick.md)的开映射定理保证像集开，$g$ 连续。给定 $\varepsilon>0$。对每个 $w\in L$，选 $0<r_w<\varepsilon/2$ 使 $\overline{D(g(w),r_w)}\subset\Omega$。单射性保证 $f(z)-w$ 在该圆周上的模有正的最小值 $\delta_w$。取 $w$ 在 $f(\Omega)$ 内的一个开邻域 $V_w$，使对所有 $w'\in V_w$ 都有
$$
|w'-w|<\delta_w/3,\qquad |g(w')-g(w)|<\varepsilon/2.
$$
由 $L$ 紧，有限个这样的 $V_w$ 已经覆盖 $L$。相应的有限条圆周都包含于 $\Omega$，所以存在统一的 $N$，使 $n\ge N$ 时在各圆周上都有 $|f_n-f|<\delta_w/3$。

对 $w'\in L$ 选其中一个 $V_w$ 包含它。在对应圆周上，
$$
|(f_n(z)-w')-(f(z)-w)|\le |f_n(z)-f(z)|+|w'-w|<\delta_w.
$$
由于 $f(z)-w$ 在内有零点 $g(w)$，Rouché 定理说明 $f_n(z)-w'$ 在这个小圆盘内也有零点。故 $w'\in f_n(\Omega)$，而 $f_n$ 单射使得该零点就是 $f_n^{-1}(w')$。于是
$$
|f_n^{-1}(w')-g(w')|
\le |f_n^{-1}(w')-g(w)|+|g(w)-g(w')|
<r_w+\varepsilon/2<\varepsilon
$$
对所有 $w'\in L$ 成立。先取任意一次 $\varepsilon>0$ 即得 $L$ 最终包含于各像集，再令 $\varepsilon$ 任意小即得一致收敛。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解 12.5。** 由定理 12.4 先抽出一个局部一致收敛的子列，记全纯极限为 $f$。只要某条子列局部一致收敛于 $g$，则在 $E$ 上，$f$ 与 $g$ 都逐点等于原序列规定的极限。因为 $E$ 的聚点位于域 $\Omega$ 内，恒等定理给出 $g=f$ 于 $\Omega$。若原序列不局部一致收敛于 $f$，某块紧集上便有一个始终达不到给定误差的子列；对它再用定理 12.4，却能得到局部一致收敛的进一步子列，且其极限只能是 $f$，矛盾。

对反例，在 $\mathbb D$ 上取 $f_n(z)=(-1)^n\sin(1/(1-z))$。它们都是全纯函数，在任意紧集上模由同一连续函数的模控制。对每个 $z_k=1-1/(k\pi)$（$k\ge1$），$f_n(z_k)=0$ 对所有 $n$ 成立。无限个 $z_k$ 趋于 $1\notin\mathbb D$，没有域内聚点；而在 $z=1-2/\pi\in\mathbb D$ 处，$f_n(z)$ 在 $-1$ 与 $1$ 之间交替。因此连逐点收敛都不能推出。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** 令 $u(z)=\exp(\pi z/(2h))$。当 $z\in S_h$ 时，指数的虚部在 $(-\pi/2,\pi/2)$，所以 $\operatorname{Re}u(z)>0$。反过来，每个右半平面点 $w$ 都有唯一的极坐标 $w=|w|e^{i\theta}$，其中 $-\pi/2<\theta<\pi/2$。它唯一的原像是
$$
z=\frac{2h}{\pi}\bigl(\log |w|+i\theta\bigr).
$$
因此 $u$ 全纯双射，由全纯局部逆定理知逆也全纯。再用例 13.9 中右半平面到单位圆盘的分式变换，得到
$$
F(z)=\frac{e^{\pi z/(2h)}-1}{e^{\pi z/(2h)}+1}.
$$
它满足 $F(0)=0$，而 $u(0)=1$、$u'(0)=\pi/(2h)$，分式变换在 $1$ 的导数为 $1/2$，故 $F'(0)=\pi/(4h)>0$。这就是正规化映射，$\rho_{S_h}(0)=4h/\pi$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** 令 $F_1,F_2$ 分别是 $\Omega_1,\Omega_2$ 在 $a$ 的正规化映射。$F_2\circ F_1^{-1}$ 将 $\mathbb D$ 送进 $\mathbb D$ 且固定 $0$，其导数在 $0$ 为正数 $F_2'(a)/F_1'(a)$。由 Schwarz 引理，此比值至多为 $1$。取倒数得到 $\rho_{\Omega_1}(a)\le\rho_{\Omega_2}(a)$。若取等号，$F_2\circ F_1^{-1}$ 按等号条件是旋转，其像是整个 $\mathbb D$。但这个像也就是 $F_2(\Omega_1)$；由于 $F_2$ 在 $\Omega_2$ 上双射，只有 $\Omega_1=\Omega_2$ 时才可能。两域相等时统一的正规化映射直接给出等号。

因 $\Omega$ 开且为真子集，$0<d<\infty$。开圆盘 $D(a,d)$ 包含于 $\Omega$，且它的正规化映射为 $(z-a)/d$，共形半径为 $d$。用已证单调性得 $\rho_\Omega(a)\ge d$，等号恰在 $\Omega=D(a,d)$ 时成立。若 $\Omega\subseteq D(a,R)$，同样比较上方的圆盘，得到 $\rho_\Omega(a)\le R$，等号恰在 $\Omega=D(a,R)$ 时成立。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 反设 $F:A\to\mathbb D$ 双全纯，记 $g=F^{-1}$。因 $g$ 在圆盘上处处非零，$g'/g$ 在 $\mathbb D$ 上全纯；圆盘凸，由[第三章](03_primitives_and_cauchy_formula.md)定理 3.5，它有原函数 $Q$。在 $A$ 内，
$$
(Q\circ F)'(z)
=\frac{g'(F(z))F'(z)}{g(F(z))}
=\frac{(g\circ F)'(z)}{z}=\frac1z.
$$
于是 $1/z$ 在 $A$ 内有原函数。任选 $r<s<R$，沿 $z=se^{it}$（$0\le t\le2\pi$）积分，端点公式给出 $0$，参数式直接积分却给出 $2\pi i$。矛盾排除了 $F$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解 13.4。** 记 $F_1$ 是 $\Omega_1$ 在 $a$ 的正规化映射，$F_2$ 是 $\Omega_2$ 在 $g(a)$ 的正规化映射。由于 $F_2\circ g$ 把 $a$ 送到 $0$，且其导数在 $a$ 处非零，乘以一个单位复数就得到 $\Omega_1$ 在 $a$ 处的正规化映射。由唯一性，
$$
F_1'(a)=|F_2'(g(a))g'(a)|=F_2'(g(a))|g'(a)|.
$$
取倒数并整理，便得到所求变换式。

对圆盘 $D(b,R)$，令 $A(z)=(z-b)/R$、$\alpha=A(a)$。$\phi_\alpha\circ A$ 双全纯到单位圆盘，把 $a$ 送到 $0$，且导数在 $a$ 处为 $1/[R(1-|\alpha|^2)]>0$。因此
$$
\rho_{D(b,R)}(a)=R(1-|\alpha|^2)=\frac{R^2-|a-b|^2}{R}.
$$

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** $\Omega$ 为开集且连通，因为每两点都同在某个连通的 $\Omega_n$ 中。$\Omega$ 内任一闭路的像紧，递增的开覆盖 $\{\Omega_n\}$ 因而有一个成员已经包含它的全部像。闭路在那一个 $\Omega_n$ 内可缩，故 $\Omega$ 单连通。

由练习 13.2，$\rho_{\Omega_n}(a)$ 随 $n$ 非减，且不超过 $\rho_\Omega(a)$。记 $G=F^{-1}$。任取 $0<r<1$，紧集 $G(\overline{D(0,r)})$ 被某个 $\Omega_N$ 包含。对每个 $n\ge N$，函数 $w\mapsto F_n(G(rw))$ 是固定 $0$ 的全纯圆盘自映射。由 Schwarz 引理，
$$
r\, \frac{F_n'(a)}{F'(a)}\le1,
\qquad\text{即}\qquad
\rho_{\Omega_n}(a)\ge r\,\rho_\Omega(a).
$$
令 $r\uparrow1$，得半径的极限；尤其 $F_n'(a)\to F'(a)$。

最后验证函数本身的收敛。取 $0<r_j\uparrow1$，令 $U_j=G(D(0,r_j))$。每个 $U_j$ 都包含于充分大的 $\Omega_n$，且这时 $F_n$ 在 $U_j$ 上有统一上界 $1$。从任一子列出发，在每个 $U_j$ 上丢弃有限个尚未定义的首项，再依次用定理 12.4 抽取子列。取对角子列，使其在每个 $U_j$ 内局部一致收敛。由于各 $U_j$ 递增，极限在重叠处一致，因而给出 $\Omega$ 上的全纯函数 $h$；每个紧集都被某个 $U_j$ 包含，所以这条子列在 $\Omega$ 上按题意局部一致收敛。由逐点收敛和定理 12.2，
$$
|h|\le 1,\qquad h(a)=0,\qquad h'(a)=F'(a)>0.
$$
因此 $h$ 非恒定，由最大模原理知它取值于开圆盘。推论 13.7 的等号情形给出 $h=\lambda F$，由导数相等知 $\lambda=1$。若原序列在某块紧集上不能一致趋向 $F$，便存在一条子列，在该紧集上已定义但其误差始终不小于某个 $\varepsilon>0$。按上述过程再抽取的对角子列却在这块紧集上一致收敛于 $F$，矛盾。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解 14.1。** 在 $|z|<1$ 时，几何级数的部分和趋于 $1/(1-z)$。在 $|z|\ge1$ 时，各项 $z^n$ 的模都不小于 $1$，所以级数不收敛，收敛半径是 $1$。有理函数 $1/(1-z)$ 在 $\mathbb C\setminus\{1\}$ 上全纯，沿任何留在此域内的路径，取它在各点的芽即可给出延拓；由命题 14.3 此延拓唯一。就算路径经过了收敛圆周上除 $1$ 之外的点，这个表示仍可使用。

若连续路径 $\gamma$ 初次在末端到达 $1$，并假设末端芽可由含 $1$ 的开圆盘 $B$ 上的全纯函数 $F$ 表示，那么在充分靠近末端时，$\gamma(t)$ 已在 $B$ 内但仍不等于 $1$。沿截短路径的唯一性表明，在这样的点上，$F$ 与 $1/(1-z)$ 表示同一个芽。于是 $(1-z)F(z)-1$ 在 $B$ 的非空开子集为零，由恒等定理在 $B$ 上恒零。然而它在 $1$ 的值为 $-1$，矛盾。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解 14.2。** 用 $G_t$ 表示延拓的芽族，对任意 $t$ 取代表 $f_t$。多项式复合 $z\mapsto P(z,f_t(z))$ 全纯，其在 $\gamma(t)$ 的芽不依赖代表，因为相等的芽有一块共同邻域，代表在该处相等。沿途若一组 $G_t$ 在一个参数邻域上由同一代表函数 $u$ 给出，则复合后的芽也在该处统一由 $P(z,u(z))$ 给出。这样得到的是起始零芽的一族延拓。恒零函数给出零芽的另一族延拓，由唯一性，两者沿途相等。所以每个复合芽都是零芽，即所要求的局部多项式关系成立。

同理，相等的芽求导后仍相等，且局部统一的代表 $u$ 求导后变成同一代表 $u'$。所以各 $[f_t']_{\gamma(t)}$ 满足沿路延拓的局部条件，从起始导数芽出发。命题 14.3 保证这族延拓唯一。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解 14.3。** 取例 14.7 中 $D(1,1/2)$ 上满足 $\ell(1)=0$ 的对数。对 $t\in[0,1]$，在 $D(\gamma_k(t),1/2)$ 上取
$$
v_t(z)=\exp\!\left(\pi i kt+\frac12\ell(z/\gamma_k(t))\right).
$$
令 $h_t(z)=2\pi i kt+\ell(z/\gamma_k(t))$。与例 14.7 相同，对邻近的 $s,t$，$h_t(\gamma_k(s))-2\pi i ks$ 连续、取值于 $2\pi i\mathbb Z$，并在 $s=t$ 为零；各 $h_t$ 的芽因而组成对数延拓。对芽取 $e^{h_t/2}$ 保留每个参数邻域内的统一代表，故各 $v_t$ 的芽组成平方根延拓。它在起点取值 $1$，是所给的芽，因为两个非零平方根的比在连通邻域内只能恒为 $1$ 或 $-1$。终点 $\gamma_k(1)=1$，而 $v_1(z)=e^{\pi i k}v_0(z)=(-1)^k v_0(z)$ 在 $1$ 的邻域内成立：偶数圈返回起始芽，奇数圈返回它的相反芽，负圈数也用同一个公式。

在割线域内写 $z=|z|e^{i\theta}$，$-\pi<\theta<\pi$。$\sqrt{|z|}\,e^{i\theta/2}$ 是唯一实部为正的平方根，由[第十三章](13_riemann_mapping_theorem.md)例 13.9，它作为右半平面上平方映射的逆在整个割线域上全纯。它在 $1$ 的值是 $1$，所以表示原芽。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解 14.4。** 记 $q(z)=1/(1+z^2)$，在 $\Omega$ 上全纯。给定任意连续路径，选有限圆盘链，使每段像紧包含于留在 $\Omega$ 的一个开圆盘。每个圆盘上 $q$ 有原函数。第一块的原函数加常数以匹配起始值；以后每一块都在分点处匹配前一块的值。两圆盘的交集连通，两个原函数的差导数为零，所以匹配这一点的值便使它们在交集上相等。由引理 14.4 得到所需延拓。

沿分段 $C^1$ 路径，各原函数值的增量等于 $q$ 在对应段上的积分，求和就是整条路径积分。两条题给圆周都逆时针、半径为 $1$，分别以 $i$ 和 $-i$ 为中心。对于 $\gamma_+$，函数 $1/(z+i)$ 在包含闭圆盘的开集内全纯，由 Cauchy 积分公式
$$
\int_{\gamma_+}\frac{dz}{(z-i)(z+i)}=2\pi i\frac{1}{2i}=\pi .
$$
对于 $\gamma_-$，相应的全纯因子是 $1/(z-i)$，故同样得到 $2\pi i/(-2i)=-\pi$。两条路径终点皆为 $0$。末端芽仍是 $q$ 的原函数芽，因而与起始芽的差是常数；这个常数由在 $0$ 的值之差确定，分别是 $+\pi$、$-\pi$。依次走两条闭路，积分相加为零，所以又返回起始芽。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解 14.5。** 若两个对数之一有全域代表 $F$，则相应的 $F'=1/(z-1)$ 或 $F'=1/(z+1)$ 至少在 $3$ 附近成立，由恒等定理在 $U$ 上仍成立。但正向圆周 $|z|=3$ 留在 $U$ 内，两种分式沿该圆周的积分都为 $2\pi i$，由 Cauchy 积分公式对常函数 $1$ 可得。这与 $F'$ 沿闭路积分应为零矛盾。

令 $\ell$ 为题给的对数。若 $|z|>2$，则 $|1/z|<1/2$，所以
$$
F_0(z)=\ell(1-1/z)-\ell(1+1/z)
$$
在 $U$ 上全纯，且其指数是 $(z-1)/(z+1)$。在 $3$ 附近，原给的两个对数之差有相同的指数。在实区间 $(1/2,3/2)$，$\operatorname{Im}\ell$ 连续且取值在 $2\pi\mathbb Z$，在 $1$ 处为零，故 $\ell$ 是实对数。因此 $F_0(3)=\log(2/3)-\log(4/3)=\log2-\log4$，恰是所给差芽在 $3$ 的值。两函数在 $3$ 附近的差连续，取值在 $2\pi i\mathbb Z$，且在 $3$ 为零，故表示同一个芽。$F_0$ 就是所求的全域代表。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** 在指数覆盖中，任意起点是 $x_0=\log 2+2\pi i k$（$k\in\mathbb Z$）。取 $\widetilde\gamma(t)=x_0+6\pi i t$，则其指数是 $\gamma(t)$，且起点为 $x_0$，因此由路径提升的唯一性，它就是所求的提升，端点为 $x_0+6\pi i$。

在幂覆盖中，任给 $x_0^m=2$，取 $\widetilde\gamma(t)=x_0 e^{6\pi i t/m}$。它的 $m$ 次幂是 $\gamma(t)$，所以它是唯一提升，端点为 $x_0 e^{6\pi i/m}$。每再走一次，端点就再乘相同的非零因子。总共走 $j$ 次返回起点，等价于 $e^{6\pi i j/m}=1$，即 $m$ 整除 $3j$。令 $d=\gcd(m,3)$，约掉 $d$ 后 $m/d$ 与 $3/d$ 互素，故最小正整数 $j$ 为 $m/d$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** 每个非零复数都有两个不同的平方根，至多一个是被删去的 $1$，所以 $p$ 满射到 $\mathbb C^*$。对 $z\in X$，$p'(z)=2z\ne0$，由[第十章](10_open_mapping_and_schwarz_pick.md)的全纯局部逆定理，$p$ 在每点都有全纯局部逆。

若有从 $2$ 出发的完整提升 $u(t)\in X$，因为 $u(t)^2=(2-t)^2$，连续函数 $u(t)/(2-t)$ 只取 $\pm1$。$[0,1]$ 连通，且此函数在 $0$ 处为 $1$，故它恒为 $1$。于是 $u(1)=1$，不属于 $X$，矛盾。定理 15.4 说明覆盖映射一定有从任何给定纤维点出发的完整提升，故 $p$ 不是覆盖。这里中途的局部逆并无问题，失效点正是原像路径的末端落到了被删去的点。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 函数 $g$ 处处非零，且
$$
\frac{g'(z)}{g(z)}=\frac{12}{z}-\frac{8}{z-1}.
$$
取以 $0$ 为中心、半径 $1/3$ 的正向圆周。第一项积分为 $12(2\pi i)$，第二项的被积函数在闭圆盘邻域全纯，积分为零，故绕数为 $12$。取以 $1$ 为中心的同半径正向圆周，第一项积分为零，第二项得到绕数 $-8$。这两个数不为零，所以无全域对数；若有 $m$ 次根，定理 15.7 要求 $m$ 整除 $12$ 及 $8$。因此 $m\ge2$ 只可能是 $2$ 或 $4$。

对任一可能的 $m$，两个指数 $12/m$、$8/m$ 均为整数。令 $\omega=e^{2\pi i/m}$，则
$$
h_j(z)=\omega^j\,3^{1/m}\frac{z^{12/m}}{(z-1)^{8/m}},
\qquad j=0,\ldots,m-1,
$$
给出 $m$ 个全域根，其中 $3^{1/m}$ 取正实根。任一全域根与 $h_0$ 的比连续且只取 $m$ 次单位根，在连通域 $\Omega$ 上恒为其中之一，故没有其他根。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 由[第七章](07_laurent_expansion_on_annuli.md)的 Laurent 展开，写 $g'(z)/g(z)=\sum_{n\in\mathbb Z}c_n z^n$ 于 $A$。级数在每个紧子环域上绝对一致收敛，故沿任一题给圆周可以逐项积分。除 $n=-1$ 外，每项积分为零，而 $z^{-1}$ 的积分为 $2\pi i$，因此 $k=c_{-1}$ 与圆周半径无关。

去掉 $k/z$ 后，定义
$$
Q(z)=\sum_{\substack{n\in\mathbb Z\\n\ne-1}}\frac{c_n}{n+1}z^{n+1}.
$$
在任一紧子环域上，后一级数的每项模由原对应项模乘以该子环域的外半径所控制，因为 $|z|/|n+1|\le |z|$。故它局部一致收敛，且对双侧有限部分和求导后收敛于 $g'/g-k/z$。由定理 12.2，$Q'=g'/g-k/z$。于是非零全纯函数 $g/(z^k e^Q)$ 的导数为零，因为它的对数导数是 $g'/g-k/z-Q'=0$，所以它是非零常数 $C$。取 $c\in\mathbb C$ 使 $e^c=C$，令 $L=Q+c$，便得到 $g(z)=z^k e^{L(z)}$。

由任一正向圆周的绕数，定理 15.7 要求全域对数存在时 $k=0$，全域 $m$ 次根存在时 $m$ 整除 $k$。这两个条件也分别充分：$k=0$ 时 $L$ 即对数；$m$ 整除 $k$ 时，$z^{k/m}e^{L/m}$ 即全域根。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** $S$ 恰好是 $A$ 在指数映射下的整个原像，因为 $|e^w|=e^{\operatorname{Re}w}$。所以例 15.2 中任何留在 $A$ 的均匀被覆圆盘的全部原像片都在 $S$ 内，$p:S\to A$ 仍是覆盖。$S$ 是凸域，$g(e^w)$ 在其上全纯且非零，由推论 13.3，它有全纯对数 $H$。

对 $e^{H(w)}=g(e^w)$ 求导，得 $H'(w)=(g'(e^w)/g(e^w))e^w$。沿 $S$ 内从 $w$ 到 $w+2\pi i$ 的竖线段积分，变量 $z=e^\zeta$ 把该线段送成一次正向的圆周 $|z|=e^{\operatorname{Re}w}$。其起点相位随 $w$ 而定，但沿整个圆周的积分不变。故
$$
H(w+2\pi i)-H(w)=\int_{|z|=e^{\operatorname{Re}w}}\frac{g'(z)}{g(z)}\,dz=2\pi i k.
$$

若 $J(w)=e^{H(w)/m}$ 可以写为 $h(e^w)$，则 $J(w+2\pi i)=J(w)$。根据上式，左端是 $J(w)e^{2\pi i k/m}$，而 $J$ 非零，所以必须 $m$ 整除 $k$。反过来，若整除，$J$ 具有周期 $2\pi i$。同一指数值的所有原像相差这个周期的整数倍，故可将它们共同的 $J$ 值定义为 $h$。在任一均匀被覆圆盘上，$h$ 等于 $J$ 与某张片的全纯逆的复合，因此全纯。对任意 $z=e^w\in A$，$h(z)^m=e^{H(w)}=g(z)$，所需等式成立。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** 在 $|z|\le R$ 上，因子与 $1$ 的偏差不超过 $R/[n(n+1)]$，而 $\sum_{n=1}^N1/[n(n+1)]=1-1/(N+1)$，所以定理 16.2 适用。每个因子只在 $-n(n+1)$ 有一个简单零点，且这些点互不相同，故它们正是 $P$ 的全部零点，各为一阶。每个部分乘积在 $0$ 取值 $1$，所以 $P(0)=1$。用有限乘积求导，
$$
P_N'(0)=\sum_{n=1}^N\frac1{n(n+1)}=1-\frac1{N+1}.
$$
由全纯函数局部一致收敛时的导数收敛，$P'(0)=1$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 用 $1-w^2=(1-w)(1+w)$ 逐级分解，得
$$
(1-z)\prod_{k=0}^N(1+z^{2^k})=1-z^{2^{N+1}}.
$$
在 $|z|\le r<1$ 时，部分乘积与 $1/(1-z)$ 的差的模至多为 $r^{2^{N+1}}/(1-r)$，随 $N$ 趋于无穷而趋于零。每个单位圆盘内的紧集都被某个这样的闭圆盘包含，故乘积局部一致趋于 $1/(1-z)$。这个表达式直接在 $\mathbb C\setminus\{1\}$ 上给出全纯延拓。若存在整函数 $F$ 在单位圆盘上表示该乘积，则 $(1-z)F(z)=1$ 在单位圆盘上成立，由恒等定理在整个平面上成立；代入 $z=1$ 矛盾。阻止整函数延拓的正是 $z=1$ 处的极点。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** $\sum_n |a_n|^{-3}=\sum_n n^{-3/2}<\infty$，所以引理 16.5 的固定 $p=2$ 的可求和界适用。由定理 16.2，所得乘积局部一致收敛，且零点恰是各因子唯一的零点 $a_n=\sqrt n$。这些点互不相同，故各为一阶。

对固定实数 $0<z<1$，写 $x_n=z/\sqrt n\in(0,1)$。因 $E_1(x_n)=(1-x_n)e^{x_n}>0$，实对数满足
$$
\log E_1(x_n)=-\sum_{j=2}^\infty\frac{x_n^j}{j}
\le-\frac{x_n^2}{2}=-\frac{z^2}{2n}.
$$
由调和级数发散，部分乘积在每个这样的 $z$ 处趋于零，而在 $0$ 处始终为 $1$。若在整个平面上局部一致收敛，限函数全纯且在 $(0,1)$ 上为零，恒等定理便迫使它恒零，与在 $0$ 取值 $1$ 矛盾。所以这一修正不足以得到所要求的整函数乘积。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 仅靠列出的正规化不能推出相等。取 $f(z)=z$、$g(z)=z e^{z(z-1)}$。指数因子处处非零，所以两者都恰在原点有一个简单零点；指数因子在 $0$、$1$ 的值均为 $1$，故两者在 $0$ 的导数与在 $1$ 的值都符合要求。但 $g(2)=2e^2\ne f(2)$。

若再要求 $f/g$ 有界，先在每个共同零点消去同阶的因子；因二者重数相同，所得商在各零点处都全纯可延拓。它在原定义域上的统一上界，由连续性也控制延拓后的点。所以延拓商是有界整函数，由 Liouville 定理为常数。它在 $1$ 的值为 $1$，故 $f=g$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 定理 16.2 的零点结论表明，$P$ 在 $V$ 上非零的同时，每个 $f_n$ 在 $V$ 上也非零。因此有限乘积 $P_N$ 在 $V$ 上非零，并有
$$
\frac{P_N'}{P_N}=\sum_{n=1}^N\frac{f_n'}{f_n}.
$$
固定非空紧集 $K\subset V$。$|P|$ 在 $K$ 上有严格为正的最小值；$P_N\to P$ 在 $K$ 上的一致性保证充分大的 $N$ 下 $|P_N|$ 在 $K$ 上也有统一的正下界。再由 $P_N'\to P'$ 在 $K$ 上一致，有限式左端一致趋于 $P'/P$，从而得到所求等式。

还可直接控制每一项。取 $\delta>0$ 使 $K_\delta=\{z:\operatorname{dist}(z,K)\le\delta\}$ 是包含于 $V$ 的紧集。对 $z\in K$ 用半径 $\delta$ 的 Cauchy 导数估计，得 $\sup_K|f_n'|=\sup_K|u_n'|\le\delta^{-1}\sup_{K_\delta}|u_n|$。充分大的 $n$ 下，$\sup_K|u_n|\le1/2$，所以 $\inf_K|f_n|\ge1/2$，故
$$
\sup_K\left|\frac{f_n'}{f_n}\right|\le \frac2\delta\sup_{K_\delta}|u_n|.
$$
由原假设，右端可求和。前有限项在 $K$ 上连续且分母非零，各有有限上确界，所以整个序列可求和。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 只减常数时，在 $z=1/2$ 处的第 $n$ 项为 $2^{n-1}/[n(1/2-n)]$。它的模随 $n$ 趋于无穷而不趋于零，故级数不收敛。

另一方面，$T_n(z)=-(2^n/n)/(1-z/n)$，故取 $Q_n(z)=-(2^n/n)\sum_{j=0}^n(z/n)^j$。几何级数余项给出
$$
T_n(z)-Q_n(z)=\frac{2^n(z/n)^{n+1}}{z-n}.
$$
当 $|z|\le n/4$ 时，$|z/n|\le1/4$，$|z-n|\ge3n/4$，于是
$$
|T_n(z)-Q_n(z)|
\le 2^n4^{-(n+1)}\frac4{3n}
=\frac{2^{-n}}{3n}.
$$
半径 $n/4$ 趋于无穷大，故在任意避开正整数的紧集上，尾项都由同一可求和数列控制。和函数在这些点处全纯。固定某个正整数，移开对应的 $T_n$ 后，其他项连同该项的多项式修正在其小闭圆盘上都全纯，尾项仍由相同的上界控制。于是和函数在该点减去 $T_n$ 后全纯，给出所指定的主部。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 在 $\mathbb C\setminus\mathbb Z$ 内，由命题 17.4 的局部一致收敛与定理 12.2，可对第一个恒等式逐项求两次导数。左端变为 $6\sum_{n\in\mathbb Z}(z-n)^{-4}$。右端第一次导数是 $-2\pi^3\sin^{-2}(\pi z)\cot(\pi z)$，第二次导数是
$$
4\pi^4\sin^{-2}(\pi z)\cot^2(\pi z)+2\pi^4\sin^{-4}(\pi z).
$$
利用 $\cot^2(\pi z)=\sin^{-2}(\pi z)-1$ 并除以 $6$，得到
$$
\sum_{n\in\mathbb Z}\frac1{(z-n)^4}
=\pi^4\left(\frac1{\sin^4(\pi z)}-\frac{2}{3\sin^2(\pi z)}\right).
$$
在 $z=1/2$ 处，右端为 $\pi^4/3$。左端的分母的绝对值为 $(2j+1)/2$，每个 $j\ge0$ 恰出现两次，故左端也是 $32\sum_{j\ge0}(2j+1)^{-4}$。于是奇数项的和为 $\pi^4/96$。若全和为 $S$，偶数项的和为 $S/16$，所以 $S-S/16=\pi^4/96$，即 $S=\pi^4/90$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** $\pi\cot(\pi z)$ 是 $\sin(\pi z)$ 的对数导数。正弦在每个整数处为简单零点，局部写为 $(z-n)h(z)$、$h(n)\ne0$，其对数导数的主部恰是 $1/(z-n)$。因此 $B=F-\lambda\pi\cot(\pi z)$ 在各整数处可全纯延拓，是整函数，且仍以 $1$ 为周期。

由指数式
$$
\cot(\pi z)=i\,\frac{e^{2\pi i z}+1}{e^{2\pi i z}-1},
$$
在 $\operatorname{Im}z\ge1$ 时，$|e^{2\pi i z}|\le e^{-2\pi}$；在 $\operatorname{Im}z\le-1$ 时，可同除以 $e^{2\pi i z}$，也得到分母离零一致有界。于是余切在条带的上下两端一致有界，结合 $F$ 的假设，$B$ 在这两端有界；中间闭矩形上的有界性来自延拓后的连续性。由周期性，$B$ 在全平面有界，故为常数 $c$。同一指数式给出 $\cot(\pi(x+iy))$ 在 $y\to+\infty$ 时趋于 $-i$，在 $y\to-\infty$ 时趋于 $i$，两者均对 $x$ 一致。因此 $F$ 的上方与下方极限分别为 $c-i\pi\lambda$、$c+i\pi\lambda$，相差 $-2\pi i\lambda$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 若 $G$ 亚纯，则它的 Laurent 展开求导后，$(z-a)^{-1}$ 只能来自指数为 $0$ 的一项，但常数项的导数为零。所以 $G'$ 在每个极点都没有 $(z-a)^{-1}$ 项，留数为零。

反之，假设 $f$ 的所有留数为零。它的极点集在每个闭有界圆盘只含有限点，因为任一有限点有一个不含其他极点的邻域，无穷多个极点若留在闭有界圆盘便会有聚点。若 $a$ 处的主部是 $T_a(z)=\sum_{j=2}^{m_a}c_{a,j}(z-a)^{-j}$，定义
$$
S_a(z)=\sum_{j=2}^{m_a}\frac{c_{a,j}}{1-j}(z-a)^{1-j}.
$$
这是一个合法的主部且 $S_a'=T_a$。由定理 17.2，存在平面亚纯函数 $M$，其各主部为 $S_a$，别处全纯。$M'$ 的主部恰是 $T_a$，因此 $f-M'$ 在极点处可去，并延拓为整函数 $E$。由整个平面上的全纯原函数定理（第十三章命题 13.2），存在整函数 $P$ 使 $P'=E$。$G=M+P$ 亚纯且 $G'=f$。若 $f$ 原本没有极点，可以直接取 $M=0$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 由定理 16.6，存在整函数 $P$，其零点恰是 $A$，每个零点都是一阶。固定 $a\in A$，写 $t=z-a$，$d=P'(a)\ne0$、$e=P''(a)$。由 Taylor 展开，
$$
P(a+t)=dt+\tfrac12 e t^2+O(t^3),\qquad
P(a+t)^2=d^2t^2+de t^3+O(t^4).
$$
若 $G$ 在 $a$ 处的主部为 $b_2t^{-2}+b_1t^{-1}$，则乘积 $P^2G$ 在 $a$ 可全纯延拓，局部的常数项为 $d^2 b_2$，一次项为 $d^2b_1+de b_2$；$G$ 的全纯部分在乘以 $P^2$ 后至少二阶，故不影响这两项。选择
$$
b_2=\frac{u_a}{d^2},\qquad
b_1=\frac{v_a-de b_2}{d^2}
$$
即可。对每个 $a$ 如此指定主部（若某些系数为零，就省去相应项），再由定理 17.2 取全平面上的一个 $G$。这样 $H=P^2G$ 在每个候选极点都全纯延拓，并满足 $H(a)=u_a$、$H'(a)=v_a$。

设 $H_0$ 为一个解。任一解 $H$ 都使 $H-H_0$ 在每个 $a$ 至少二阶消失（若它恒为零也满足），因此 $(H-H_0)/P^2$ 可在各零点全纯延拓为整函数。反过来，加上 $P^2$ 乘任意整函数不改变各点的值与一阶导数，故全部解为 $H_0+P^2 E$，其中 $E$ 任意整函数。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解答 18.1。** 用三个因子的对数平均相加，结果为 $2\log r+\log\max(r,1/3)+\log\max(r,1/2)$。代入 $r=1/4$ 得 $\log(1/96)$；代入 $r=1/2$ 得 $\log(1/16)$；代入 $r=3/4$ 得 $\log(81/256)$。只有第二次的圆周恰好含有零点 $-1/2$。单因子的边界均值仍是 $\log(1/2)$，所以无须修改这个公式。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 取 (18.3) 中 $r=1,s=1/2$，分子不超过 $\log16$，分母为 $\log2$，故计数至多为四。所给函数唯一零点是 $1/2$，重数为四，原点值为一，分母的零点在单位盘外。在 $|z|=1$ 上有 $|1-2z|^2=5-4\operatorname{Re}z=4|1-z/2|^2$，故比值模恒为 $2$，四次幂在圆周的模恒为 $16$。因此确实取等号。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** 写 $t=\log r$，每个函数的圆周平均可表示为 $\log|g(0)|+kt+\sum_a(t-\log|a|)_+$，其中和取其非零零点。对任意有限 $t<\log R$，此前只出现有限个非零根；充分负的 $t$ 时还没有出现这些根。故初始斜率就是原点重数 $k$，每个断点的斜率跳跃给出该半径上的总重数。相同的平均曲线强迫这些量逐一相等。取 $f(z)=z-1/2$、$g(z)=z+1/2$，二者的平均始终是 $\log\max\{r,1/2\}$，而零点角度不同，所以角度不可恢复。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解答 18.4。** 第一项提出 $2$，余下是 $\log|e^{i\theta}-1/2|$，由单因子公式其平均为零，所以答案是 $\log2$。第二项按 $u=m\theta$ 换元，在 $0$ 至 $2m\pi$ 上恰为 $m$ 个周期；每周期的平均都是 §18.1 已证明的零。有限个使 $e^{im\theta}=1$ 的角度附近都只有可积的对数奇异，因此换元后的积分和原积分都存在。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解答 18.5。** 令 $r=2s$ 并代入 (18.3)，得
$$
n_f(s)\le \frac{\log A-\log|f(0)|+B(2s)^\alpha}{\log2}.
$$
例如 $f(z)=e^{z^2}$ 的 $M_f(r)=e^{r^2}$，符合 $A=B=1,\alpha=2$ 的上界，却完全没有零点。这说明增长所给的是零点数的上界，不是下界，也不是精确计数。

</div>

[返回第十八章习题](18_jensen_formula_and_zero_counting.md#习题)

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** 每个点一重时，(19.1) 是 $\sum_{\nu\ge1}(\nu+1)^{-p}<\infty$，其收敛恰在 $p>1$。若第 $\nu$ 个点重复 $\nu$ 次，则是 $\sum_{\nu\ge1}\nu(\nu+1)^{-p}<\infty$；通过 $1/2\le\nu/(\nu+1)\le1$，这与指数 $p-1$ 的级数等价，恰在 $p>2$ 收敛。各端点取等仍为调和级数型发散，所以两处都是严格不等号。收敛时定理给出显式乘积，发散时没有所求函数。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** 对 $a=-i/3$，归一化系数 $|a|/a=i$，所以
$$
B(z)=z^2 b_{1/2}(z)b_{-i/3}(z)
=z^2\frac{(1/2-z)(1/3-iz)}{(1-z/2)(1-iz/3)} .
$$
两个分母在闭圆盘上不为零，两个分子分别在所给的非零点简单为零，在原点没有额外的零点。因此 $B$ 的零点与重数正合题意。其 $z^2$ 系数为 $b_{1/2}(0)b_{-i/3}(0)=1/6$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 将 (18.1) 用于包含这两个点的半径 $r<1$，其他零点的贡献非负，故 $\log\|f\|_\infty\ge\log(2r)+\log(3r)$。令 $r\uparrow1$，得到下界 $6$。取 $f(z)=6b_{1/2}(z)b_{-1/3}(z)$，则 $f(0)=6\cdot(1/2)(1/3)=1$。其模在盘内不超过 $6$，沿任一半径靠近圆周时模趋于 $6$，所以开盘上的上确界等于 $6$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** 若部分积在开盘上一致收敛，则它们在开盘上关于最大模范数 Cauchy。每两个有限积之差连续到闭盘，其闭盘上的上确界与稠密开盘上的上确界相同，故序列实际上在闭盘也一致 Cauchy。极限连续，且边界模仍为一。可是无限零点中每个紧的内盘只有有限项，因此存在沿序列逼近某个圆周点的零点。极限在每个此类零点为零，连续性就使它在该圆周点也为零，矛盾。因此只能保证在圆盘内部的紧集上一致收敛。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** 因为
$$
\operatorname{Re}\frac{1+z}{1-z}=\frac{1-|z|^2}{|1-z|^2}>0\quad(z\in\mathbb D),
$$
指数因子全纯、无零且模小于一，所以 $f$ 有界，并且乘法不改变任何零点重数。这一因子在原点的导数为 $-2e^{-1}$，非恒定；若 $f=cB$，则在 $B\ne0$ 的开集上指数因子等于 $c$，由恒等定理将恒等于 $c$，矛盾。故零点列不能单独决定一个有界函数。

</div>

[返回第十九章习题](19_blaschke_products_and_bounded_zero_sets.md#习题)

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解答 20.1。** $\sum_{n\ge0}(n+1)^{-3/2}<\infty$，所以定理 20.1 保证盘内全纯性及 $f\in H^2$。沿正实半径，所有项非负，$r^n$ 随 $r\uparrow1$ 增加到 $1$。故 $f(r)$ 增加到发散的 $\sum_{n\ge0}(n+1)^{-3/4}$；也可先固定任意大的有限部分和，再取足够靠近 $1$ 的 $r$。因此 $f$ 无界。定理 20.2 关心整个圆周的 $L^2$ 距离，不要求在单独的边界点 $\zeta=1$ 取得有限极限，更不要求圆周上的一致上界。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解答 20.2。** $F$ 的非负次部分是 $1+2\zeta^2$，负次部分只有 $\zeta^{-1}$。对任意 $f\in H^2$，$f^*-(1+2\zeta^2)$ 与 $\zeta^{-1}$ 正交，所以
$$
\|f^*-F\|_2^2=\|f^*-(1+2\zeta^2)\|_2^2+1.
$$
最小平方误差是 $1$，恰在 $f^*=1+2\zeta^2$ 时取到；等距双射说明对应的 $f$ 唯一，即 $1+2z^2$，最小误差为 $1$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解答 20.3。** 核 $K_{1/2}(z)=(1-z/2)^{-1}$ 的平方范数是 $\sum_{n\ge0}4^{-n}=4/3$。于是 $|f(1/2)|=|\langle f,K_{1/2}\rangle|\le2/\sqrt3$。取
$$
f(z)=\frac{\sqrt3}{2(1-z/2)}
$$
使范数为 $1$，在 $z=1/2$ 的值为 $2/\sqrt3$，确实达到上界。反过来，等号要求范数为 $1$，还要求在 Cauchy–Schwarz 中与 $K_{1/2}$ 成比例，因此所有极值函数只差一个模为一的常数因子。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解答 20.4。** 删除首项并把其他项移一格给 $S^*f=1+2z$；再乘 $z$ 得 $SS^*f=z+2z^2$。先乘 $z$ 再删首项，给 $S^*Sf=f=1+z+2z^2$。对任意 $g\in H^2$，公式 $SS^*g=g-g(0)$ 表明它保留所有非恒定系数，删去常数；常数空间与所有 $g(0)=0$ 的函数正交，故它是投向 $\{g:g(0)=0\}$ 的正交投影。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解答 20.5。** 令 $\delta=1-r$。当 $r\ge1/2$，用 (20.2) 和被积函数关于 $\theta$ 的对称性，所求平均在常数因子内等于
$$
\int_{0}^{\pi}\frac{d\theta}{\sqrt{\delta^2+\theta^2}}.
$$
在 $[0,\delta]$ 上，被积函数介于 $1/(\sqrt2\,\delta)$ 与 $1/\delta$，贡献介于 $1/\sqrt2$ 与 $1$。在 $[\delta,\pi]$ 上介于 $1/(\sqrt2\,\theta)$ 与 $1/\theta$，贡献介于 $(1/\sqrt2)\log(\pi/\delta)$ 与 $\log(\pi/\delta)$。令 $r$ 充分接近 $1$，相加就得到所要求的双边对数尺度。临界指数不仅使平均发散，还恰好把增长推到对数级。

</div>

[返回第二十章习题](20_hardy_space_and_l2_boundary_values.md#习题)

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解答 21.1。** 在圆周上 $\log w=1+\operatorname{Re}((2+3i)\zeta)$。Poisson 延拓为 $1+\operatorname{Re}((2+3i)z)$，故取虚部在原点为零的全纯原像，得到
$$
O_w(z)=\exp(1+(2+3i)z),\qquad O_w(0)=e.
$$
其模指数的实部在盘内严格介于 $1-\sqrt{13}$ 和 $1+\sqrt{13}$；沿着使 $(2+3i)z$ 为正实和负实的两个半径靠近边界，分别达到这两个端点的极限。因此最佳模下界和上界为 $e^{1-\sqrt{13}}$ 和 $e^{1+\sqrt{13}}$，但端点不在开盘内取到。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解答 21.2。** 展开 $|3+2\zeta^2|^2$ 得 $9+4+12\cos(2\theta)$。$3+2z^2$ 的根为 $\pm i\sqrt{3/2}$，在闭盘之外，且原点值为正，所以它就是规范因子。把两个系数互换仍得到同一边界模；相除得
$$
I(z)=\frac{2+3z^2}{3+2z^2}.
$$
分母在闭盘不为零，故 $I$ 有界全纯并连续到圆周；同模说明圆周上的商模恒为一。其盘内零点为 $\pm i\sqrt{2/3}$，都是简单零点。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解答 21.3。** $b_{1/2}$ 连续到圆周且圆上模为一，$S_2$ 在除 $1$ 以外的圆周点也有模一的径向极限。产品在盘内一致有界，支配收敛给出 $|f^*(e^{i\theta})|=e^{\cos\theta}$ 几乎处处。$e^z$ 及其倒数有界全纯，原点取值 $1$，边界模恰为 $e^{\cos\theta}$。由定理 21.1，$O_w=e^z$，所以内函数商为 $b_{1/2}S_2$。$S_2$ 不加零点，却使 $f/b_{1/2}=e^z S_2$ 沿正实半径趋零；其倒数无界，不能是规范外因子。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解答 21.4。** 令 $u=\log w-\log v$。两者指数的差
$$
H(z)=G_w(z)-G_v(z)=\int_{\mathbb T}\frac{\zeta+z}{\zeta-z}u(\zeta)\,dm(\zeta)
$$
的实部是 $u$ 的 Poisson 平均，故在 $[-\varepsilon,\varepsilon]$ 之内，给出 $O_w/O_v=e^H$ 的模界。若 $|z|\le R<1$，则核的模不超过 $(1+R)/(1-R)$，因此 $|H(z)|\le\varepsilon(1+R)/(1-R)$。将指数的幂级数去掉常数项后逐项取模，得 $|e^H-1|\le e^{|H|}-1$，即所需的复数误差界。这里比较的是原点取正值的因子；若任意乘上不同的相位，仅有 $u=0$ 也不能推出差为零。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解答 21.5。** 乘一个 $\zeta$ 得普通多项式 $A(z)=2z-z^2-1=-(z-1)^2$。根 $1$ 与本身互反共轭，故在 $Q$ 与 $Q^\#$ 中的重数相同，总重数二只能各分一重。取 $F(z)=1-z$，恰有 $|F(e^{i\theta})|^2=2-2\cos\theta$。若 $f$ 与其倒数都有界全纯，则盘内有 $|f(z)|\ge \delta>0$。边界模 $\sqrt p$ 小于 $\delta/2$ 的圆弧有正测度，而在该弧上 $|f_r-f^*|\ge\delta/2$ 对每个 $r<1$ 成立，这与 $L^2$ 径向收敛矛盾。因此这里的边界根不是选错因子造成的，它确实阻止了有界可逆。

</div>

[返回第二十一章习题](21_bounded_outer_functions_and_fejer_riesz.md#习题)

## 第二十二章

[返回章末习题](22_herglotz_measures_and_singular_inner_functions.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 取 $d\mu=(3+2\cos\theta)\,dm$。这个密度最小为 $1$，故正，且余弦积分为零，质量是 $3$。卷积 Poisson 核保留常数，并把 $\cos\theta$ 的两条频率 $\pm1$ 都乘上 $r$，从而 $P[\mu](re^{i\theta})=3+2r\cos\theta$。定理 22.1 保证唯一。全纯积分的实部为 $u$，虚部在零点为零，故恰是 $3+2z$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 原点处 $K=1$，所以 $S_\sigma(0)=e^{-(a+b)}$。在正半径，$-\log|S_\sigma(r)|=a(1+r)/(1-r)+b(1-r)/(1+r)$；乘 $1-r$ 后趋于 $2a$。在负半径，两个 Poisson 因子换位，$-\log|S_\sigma(-r)|=a(1-r)/(1+r)+b(1+r)/(1-r)$，所以极限为 $2b$。只有贴近的那个原子留下非零的一阶爆破系数。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 绝对连续部分的 Poisson 积分为 $2+r\cos\theta$，原子项为 $c(1-r^2)/|1-re^{i\theta}|^2$。若 $e^{i\theta}\ne1$，分母趋于正数，原子项消失，极限为 $2+\cos\theta$；在 $1$ 处原子项为 $c(1+r)/(1-r)$ 而发散。几乎处处边界密度不含 $c$，也不能从那一点的极限 $+\infty$ 判断系数大小；若同时知道总质量 $\mu(\mathbb T)$，减去边界密度平均 $2$ 即得 $c$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 有界全纯内函数的 Poisson 表示来自其 $H^2$ 边界，所以 $|I|\le1$。因无零，$u=-\log|I|\ge0$ 调和；又因倒数有界，$u$ 在盘内有一致上界。$|I^*|=1$ 使 $u(r\zeta)$ 几乎处处趋零，支配收敛给圆周平均趋零。但每个半径的平均都是 $u(0)$，因此 $u(0)=0$。非负调和函数在内点取零便恒为零（或用其 Herglotz 测度质量为零），故 $I$ 全盘模恒一，由最大模原理得常数。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 核满足 $0\le(1-r)P(r\zeta_0,\zeta)\le1+r\le2$，因为 $|\zeta-r\zeta_0|\ge1-r$。在 $\zeta=\zeta_0$ 时取值为 $1+r\to2$；其余点分母趋非零，故极限为零。有限测度上的支配收敛给 $2\mu(\{\zeta_0\})$。若 $\sigma$ 无原子，这个缩放极限在每个点都为零，却不表示 $P[\sigma]$ 本身为零：它在原点就是 $\sigma(\mathbb T)>0$。而 $S_\sigma(0)=e^{-\sigma(\mathbb T)}<1$，边界模几乎处处为一，故它不可能是常数。此缩放只测一点原子，不测连续奇异质量。

</div>

## 第二十三章

[返回章末习题](23_bounded_hardy_canonical_factorization.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** $1-z^2$ 在开盘中无根，原点取值为 $1$。圆周上的 $e^{i\theta}\mapsto e^{2i\theta}$ 保持归一弧长积分，故 $\int\log|1-e^{2i\theta}|\,dm=\int\log|1-e^{i\theta}|\,dm=0$。式（23.4）得 $\sigma(\mathbb T)=0$，所以无奇异因子；也无 Blaschke 因子，且原点为正，因而它就是规范外因子。边界零点为 $1,-1$，虽使对数在那两点为负无穷，附近却只是可积的对数型奇性，两点本身零测。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 只有盘内的 $1/3$ 是零点，所以规范 $B=b_{1/3}$；$S_\sigma$ 无零且内，故边界模为 $|1-\zeta^2|$。由上一题，规范外因子为 $1-z^2$，再由分解唯一性知给定 $a\delta_i$ 正是奇异测度。三个因子原点处分别为 $1/3,e^{-a},1$，所以 $f(0)=e^{-a}/3>0$，常数相位为一。对数边界平均为零，式（23.4）的左侧为 $\log3+a$，其中分别来自零点和原子质量。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 没有零点使 $B=1$，在原点为正使 $c=1$。正文已证明边界模 $|1-\zeta|$ 的外因子是 $1-z$，所以所有这样的函数恰为 $(1-z)S_\sigma(z)$，其中 $\sigma$ 为任意有限正奇异测度，且只有 $\sigma=0$ 的一个是规范外因子。反过来乘积确实有界无零、原点为正，边界模也符合。沿 $z=r\uparrow1$，其模至多 $1-r$，所以不可能有任何一例的倒数有界，包括外因子本身。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 内函数的对数边界模几乎处处为零，故式（23.4）变为 $-\log|f(0)|=-\log|a|+\sigma(\mathbb T)$。移项得 $\sigma(\mathbb T)=\log(|a|/|f(0)|)\ge0$，因此 $|f(0)|\le|a|$。等号等价于 $\sigma$ 的质量为零；正测度质量为零即零测度，所以等号恰发生在 $f=c\,b_a$、$|c|=1$ 时。这里 $a\ne0$ 且唯一零点不是原点，保证 $\log|f(0)|$ 有限。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 两个非负调和函数 $u_i=\log M_i-\log|h|$ 之差是常数 $c_0=\log(M_2/M_1)$，而常数 $c_0$ 的 Herglotz 测度正是 $c_0\,m$。由表示唯一性有 $\mu_2=\mu_1+c_0m$；故密度从 $g_1$ 改为 $g_2=g_1+c_0$，奇异测度保持不动。重建边界对数使用 $\log M_i-g_i$，而 $\log M_2-g_2=\log M_1-g_1$，所以规范外因子的积分和原点归一也完全不变。

</div>

## 第二十四章

[返回章末习题](24_beurling_invariant_subspaces_and_cyclic_outer_functions.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** $SM=z^{d+1}H^2$，恰好是 $M$ 中的 $z^d$ 项也为零的向量组成的子空间。单项式在 $H^2$ 中正交规范，所以 $M=\mathbb Cz^d\oplus z^{d+1}H^2$，游荡空间为 $\mathbb Cz^d$。Beurling 生成元是游荡空间的单位向量，因此形如 $c z^d$ 且 $|c|=1$；要求首个非零系数为正实数，便只能取 $c=1$。当 $d=0$ 时同样适用，生成元为一，游荡空间为常函数。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** $\psi$ 的非零系数是 $1/\sqrt2$ 与 $-1/\sqrt2$，范数平方为 $1/2+1/2=1$。$S\psi$ 的非零系数位于第一和第二阶；因此两者唯一重合的是第一阶，得
$$
\langle S\psi,\psi\rangle=(1/\sqrt2)(-1/\sqrt2)=-1/2.
$$
若 $\psi$ 是 $M\ominus SM$ 中的向量，则 $S\psi\in SM$，内积必须为零，矛盾。换成边界语言，$|\psi^*(e^{iv})|^2=1-\cos v$，这也直接给出一个非零 Fourier 系数。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 常数项是 $1$；对 $1\le j<N$，$z^j$ 项系数为 $(1-j/N)-(1-(j-1)/N)=-1/N$；$z^N$ 项只来自 $-zp_N$，系数是 $-(1-(N-1)/N)=-1/N$。所以
$$
(1-z)p_N-1=-\frac1N\sum_{j=1}^N z^j,\qquad
\|(1-z)p_N-1\|_2^2=\frac1N.
$$
要求 $N^{-1/2}\le1/20$ 等价于 $N\ge400$，故最小的整数是 $400$。这也包括 $N=1$ 的公式，中间系数范围为空而末项仍成立。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** $S_t$ 是指数函数，盘内无零；$1-z$ 的唯一零在边界，故 $f$ 无盘内零点。$S_t$ 的边界模为一几乎处处，且由 $S_t(0)=e^{-t}<1$ 知它不是模一常数。多项式倍数 $(1-z)p_N$ 在 $H^2$ 逼近一，故 $[1-z]=H^2$；乘以等距因子 $S_t$ 并取闭包给 $[f]=S_tH^2$。按 Beurling 生成元只差常数相位的唯一性，非恒定 $S_t$ 不可能生成整个 $H^2$。所求内函数可取 $S_t$ 本身，边界模几乎处处为一。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 例 24.4 说明 $[1-z]=H^2$。乘 $z^2$ 是等距，故 $[f]=z^2H^2$，其正交补由 $1,z$ 张成。写
$$
h=h(0)+h'(0)z+\bigl(h-h(0)-h'(0)z\bigr).
$$
括号内向量属于 $z^2H^2$，而对任意 $p$，$p f$ 也属于此空间。勾股定理说明 $\|h-pf\|_2^2$ 至少为 $|h(0)|^2+|h'(0)|^2$。反过来，括号内向量可由 $p f$ 逼近，因为 $[f]=z^2H^2$；故误差下确界就是此平方和的平方根。此推理不要求下确界由某个有限阶多项式实现。

</div>

## 第二十五章

[返回章末习题](25_hardy_model_spaces_and_finite_blaschke_compressions.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $K_B$ 由前三个单项式张成，于是点值核是 $k_w$ 的前三项：
$$
k_w^B(z)=1+\bar w z+\bar w^2 z^2,\qquad
\|k_w^B\|_2^2=1+|w|^2+|w|^4.
$$
压缩移位依次把 $1$ 送到 $z$、把 $z$ 送到 $z^2$、把 $z^2$ 送到零（因为 $z^3$ 正交于该空间）。用列记像得
$$
[T_B]_{(1,z,z^2)}=
\begin{pmatrix}0&0&0\\1&0&0\\0&1&0\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 利用 $K_{z b_{1/2}}=K_z\oplus z K_{b_{1/2}}$，第一向量是 $1$，第二向量是
$$
\frac{\sqrt3}{2}\frac{z}{1-z/2}.
$$
因 $\|k_{1/2}\|_2^2=(1-1/4)^{-1}=4/3$ 且乘 $z$ 等距，第二向量的模长为一；它无常数项，故与第一向量正交。两个特征向量可以取 $k_0=1$ 与 $k_{1/2}=(1-z/2)^{-1}$，它们属于 $K_B$ 因为两个核读取的点都是 $B$ 的零点。由后移公式，特征值分别是 $0$ 与 $1/2$。特征向量之间并不正交，因 $\langle k_0,k_{1/2}\rangle=k_0(1/2)=1$；这不与上面的正交规范基矛盾，后者不要求由特征向量组成。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 后移给 $T_B^*u_{a,0}=\bar a u_{a,0}$ 及 $T_B^*u_{a,1}=u_{a,0}+\bar a u_{a,1}$，所以
$$
[T_B^*]_{(u_{a,0},u_{a,1})}
=\begin{pmatrix}\bar a&1\\0&\bar a\end{pmatrix}.
$$
$\bar a$ 是唯一特征值，而减去 $\bar a I$ 的矩阵秩为一，故特征空间只有一维。不存在两个线性独立的特征向量，因此不存在把它对角化的基。这在 $a=0$ 时仍成立。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 因为 $S_t(0)=e^{-t}$ 是正实数，命题 25.1 在 $w=0$ 给出
$$
k_0^{S_t}(z)=1-e^{-t}S_t(z),\qquad
\|k_0^{S_t}\|_2^2=1-e^{-2t}>0.
$$
这个非零核属于 $K_{S_t}$。另一方面，$S_t$ 的指数表达式意味着它在盘内无零。有限积的「次数零则模型空间为零」依赖内函数是有限 Blaschke 积；单原子的奇异内函数无盘内零点，但不是模一常数。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** $0$ 是单根，$a$ 是二重根，且 $a\ne0$。对于 $T_B^*$，在 $0$ 处取长度一的链 $(1)$，后移把它送到零；在 $\bar a$ 处取长度二的有序链
$$
\left(\frac1{1-\bar a z},\ \frac{z}{(1-\bar a z)^2}\right).
$$
减去 $\bar a I$ 后第二项送到第一项，第一项送到零；由于每项代表在 $a$ 的点值或一阶导数，而这些泛函在 $BH^2$ 上均为零，所以它们确在 $K_B$。这两条链是不同特征值的广义特征链，合起来独立；其长度之和等于 $\dim K_B=3$，故已是完整的块分解。$T_B$ 取共轭特征值且块大小不变，所以特征多项式是 $\lambda(\lambda-a)^2$。幂零块长度一而 $a$ 块长度二，最小多项式必须被 $\lambda$ 及 $(\lambda-a)^2$ 整除，两因子互素，它们的乘积也确实使算子为零，因此最小多项式同样为 $\lambda(\lambda-a)^2$。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**习题 26.1 解。** 两个点和值的第一个已为零，因此 $P=\begin{pmatrix}1&1\\1&5/4\end{pmatrix}$，消去首主元得到 $5/4-1=1/4>0$。约简读数是 $g(1/2)=(1/4)/(1/2)=1/2$；选 $g\equiv1/2$，还原即 $f(z)=z/2$。两处原始数值都由代入得到，而且盘内模的上确界为 $1/2\le1$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**习题 26.2 解。** 若 $f(0)=0$，Schwarz 引理强制 $|f(1/3)|\le1/3$，不能等于 $1/2$。对应 $P=\begin{pmatrix}1&1\\1&27/32\end{pmatrix}$，二阶行列式 $27/32-1=-5/32<0$，故矩阵也显示不可行。这两个证据其实是同一个约简条件的函数式和矩阵式。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**习题 26.3 解。** 用 $a=1/2,b=1/3$，第二点 $0$ 变为 $u=-1/2$，第二值 $0$ 变为 $v=-1/3$，所以约简读数是 $g(-1/2)=2/3$。选 $g\equiv2/3$，式（26.3）给
$$
f(z)=\frac{1/3+(2/3)(z-1/2)/(1-z/2)}
           {1+(2/9)(z-1/2)/(1-z/2)}
=\frac{9z}{16-5z}.
$$
代入 $z=0$ 得零，代入 $z=1/2$ 得 $(9/2)/(27/2)=1/3$。它合乎 Schur 界，因为还原式把模小于一的函数送回圆盘。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**习题 26.4 解。** 在任一内点取模一会由最大模原理迫使 Schur 函数恒等于这个模一常数，所以第二处无论多近都不能取零。矩阵中也可见，第一对角是零、第二列的第一项却为 $(1-z_1\bar z_2)^{-1}\ne0$，违背半正定要求。若所有目标都改为 $i$，所有分子皆为零，矩阵是零，唯一解为 $f\equiv i$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**习题 26.5 解。** 删首点后，读数为 $(1/2,-1/2)\mapsto(1/4,-1/4)$，所以
$$
\widehat P=\begin{pmatrix}5/4&17/20\\17/20&5/4\end{pmatrix}.
$$
对角项是 $(1-1/16)/(1-1/4)=5/4$，非对角项是 $(1+1/16)/(1+1/4)=17/20$。两特征值是 $21/10,2/5$，都正，原矩阵按式（26.4）秩三。取 $g(\zeta)=\zeta/2$ 满足新读数，还原 $f(z)=z^2/2$，验证在两个非零节点都给 $1/8$。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**习题 27.1 解。** 设 $\gamma=\|f\|_\infty$，因 $b\ne0$ 有 $\gamma>0$。对 $f/\gamma$ 用 Schwarz 引理，$|b|/\gamma\le a$，故最小可能值不小于 $|b|/a$。$f(z)=bz/a$ 取到下界；取等时 Schwarz 引理的等号情形也迫使它为此函数。临界归一目标是 $0,ae^{i\arg b}$，故 Pick 矩阵的四个元素全是一，秩一，与唯一线性 Blaschke 因子一致。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**习题 27.2 解。** 此时 $D=cI$，$K^{-1/2}DKD^*K^{-1/2}=|c|^2I$，故 $\gamma_*=|c|$。临界矩阵 $\gamma_*^2K-|c|^2K$ 为零，次数零；唯一最优解就是 $f\equiv c$。节点数给的是矩阵最大可能秩，并不强制彼此无矛盾的同常数数据消耗非平凡因子。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**习题 27.3 解。** 对任一插值 $f$，偶部 $E(z)=(f(z)+f(-z))/2$ 仍插三点且 $\|E\|_\infty\le\|f\|_\infty$。其幂级数只含偶次，故 $E(z)=H(z^2)$，其中 $\|H\|_\infty=\|E\|_\infty$（平方映射覆盖圆盘），$H(0)=0$、$H(a^2)=b$。Schwarz 引理给 $\|f\|_\infty\ge |b|/a^2$。函数 $f(z)=bz^2/a^2$ 取到它。临界归一数据来自常数相位乘 $z^2$，Pick 元素为 $1+z_i\bar z_j$，由独立列向量 $(1,1,1)^\mathsf T$、$(0,a,-a)^\mathsf T$ 生成，其秩二而矩阵大小三。于是定理 27.1 给唯一最优解。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**习题 27.4 解。** 代入第 26 章的圆盘自同构恒等式，消去 $1-z_i\bar z_j$ 后，
$$
P_{ij}=\frac{1-|a|^2}{(1-\bar a z_i)(1-a\bar z_j)} .
$$
这是一个非零向量与其共轭转置的乘积，所以秩一。$n\ge2$ 使矩阵奇异，已给 $\phi_a$ 正是定理 27.1 保证的唯一插值；不能从各点分别选不同变换。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**习题 27.5 解。** $z/2$ 满足读数，范数 $1/2<1$；$z^2$ 也满足，且是次数二、范数一的有限积。第 26.1 题的矩阵行列式为 $1/4>0$，故秩二，任何有限积解次数至少二；$z^2$ 达到此下界。另一方面，任意有界解的最小范数由练习 27.1 是 $1/2$，其唯一取等者 $z/2$ 不是单位模边界的有限 Blaschke 积。一个优化的是允许的盘内模，一个是在固定单位模内函数类里优化次数。

</div>
