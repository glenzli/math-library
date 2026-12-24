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


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**练习 28.1 解。** 节点是 $\zeta^n=\alpha/\gamma$ 的 $n$ 个根，$D_B=n$，所以权均为 $1/n$，总质量为一。对 $\ell\ge1$，$\frac1n\sum_j\bar\zeta_j^\ell$ 在 $n\nmid\ell$ 时为零（整轮等比和），在 $\ell=kn$ 时等于 $(\gamma/\alpha)^k$。因此各项的 Herglotz 核在盘内展开后，和为
$$
1+2\sum_{k\ge1}(\gamma/\alpha)^k z^{kn}
=\frac{1+(\gamma/\alpha)z^n}{1-(\gamma/\alpha)z^n}.
$$
这就是 $H_\alpha$，其在原点没有额外的虚常数。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**练习 28.2 解。** 解方程 $B(\zeta)=\alpha$ 得 $\zeta=(a+\alpha)/(1+\bar a\alpha)$。把它代入
$$
D_B(\zeta)=\frac{1-|a|^2}{|\zeta-a|^2},\qquad
\zeta-a=\frac{\alpha(1-|a|^2)}{1+\bar a\alpha},
$$
得到 $\mu_\alpha=\frac{1-|a|^2}{|1+\bar a\alpha|^2}\delta_\zeta$。这也就是式（28.1）的总质量，因为 $B(0)=-a$。当 $a$ 为正实数时，参数 $1$ 对应点 $1$，权 $(1-a)/(1+a)$；参数 $-1$ 对应点 $-1$，权 $(1+a)/(1-a)$。一次积的度数为一不意味着原子质量为一。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**练习 28.3 解。** 方程 $z(z-a)=1-az$ 化为 $z^2=1$。已知 $B(0)=0$、$B'(0)=-a$，由式（28.4）得 $w_++w_-=1$、$w_+-w_-=-a$，解为 $w_+=(1-a)/2$、$w_-=(1+a)/2$。独立地，零点 $0,a$ 对式（28.3）的贡献分别为 $1$ 和 $(1-a^2)/|\zeta-a|^2$，所以
$$
D_B(1)=1+\frac{1+a}{1-a}=\frac{2}{1-a},\qquad
D_B(-1)=1+\frac{1-a}{1+a}=\frac{2}{1+a}.
$$
取倒数得到相同的两个权。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**练习 28.4 解。** 令 $m=2p-1$，则
$$
H(z)=p\frac{1+z}{1-z}+(1-p)\frac{1-z}{1+z}
=\frac{1+2mz+z^2}{1-z^2},\qquad
B(z)=\frac{H(z)-1}{H(z)+1}=z\,\frac{z+m}{1+mz}.
$$
当 $p\uparrow1$ 时，$m\uparrow1$，且在任意 $|z|\le r<1$ 上分母模始终至少为 $1-r$，故 $B$ 局部一致趋于 $z$。对 $p<1$ 有两个零点（$m=0$ 时重数二）；趋于极限时零点 $-m$ 走到边界 $-1$，在极限式里 $z+1$ 与 $1+z$ 消掉。测度里同一个过程表现为 $-1$ 处的权趋于零，并不与定理矛盾。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**练习 28.5 解。** 在 $1$ 的径向极限上 $S_t(r)=\exp(-t(1+r)/(1-r))\to0$，因而 $H_1(r)\to1$，式（28.2）给质量零。在 $-1$，$S_t(-1)=1$，由 $S_t'(z)/S_t(z)=-2t/(1-z)^2$ 得 $D_{S_t}(-1)=t/2$。用延拓点的原子公式知 $\mu_1(\{-1\})=2/t$。在原点 $S_t(0)=e^{-t}$，总质量 $(1+e^{-t})/(1-e^{-t})$。

对 $0<\theta<2\pi$，$(1+e^{i\theta})/(1-e^{i\theta})=i\cot(\theta/2)$，故 $S_t(e^{i\theta})=1$ 当且仅当 $t\cot(\theta/2)=2\pi k$、$k\in\mathbb Z$。这个等式每个整数各有一解；在每个解 $\zeta$ 处 $D_{S_t}(\zeta)=2t/|1-\zeta|^2>0$，质量 $|1-\zeta|^2/(2t)$。其它非 $1$ 点处延拓后的 $H_1$ 有界，故不是原子；$1$ 已单独检验。这个例子有无穷多个边界原子，虽然 $S_t$ 没有盘内零点。原因在于其延拓在 $1$ 中断，有限积的整周辐角计数并不适用。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**练习 29.1 解。** 取 $\zeta_j=e^{i(\theta+2\pi j)/n}$、$0\le j<n$。从 $f(z)=\sum_{k=0}^{n-1}c_kz^k$ 到 $\sqrt{w_j}f(\zeta_j)$ 的矩阵为 $F_{jk}=\zeta_j^k/\sqrt n$。第 $k,\ell$ 两列的内积是 $\frac1n\sum_j\zeta_j^{k-\ell}$，当 $k=\ell$ 为一，否则为零；故方阵 $F$ 酉。按列记算子像，$U_\alpha$ 在单项式基下的矩阵在次对角线上为一，右上角为 $\alpha$，其它为零（$n=1$ 时就是一阶矩阵 $[\alpha]$）。每个基向量经整整 $n$ 次移位恰好穿过一次右上角，故 $U_\alpha^n=\alpha I$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**练习 29.2 解。** 上一章给 $\zeta_+=1$ 及权 $w_+=(1-a)/2$，而 $-1$ 的指定值为零。由式（29.1）得到
$$
f(z)=\frac{1-a}{2}\frac{1-B(z)}{1-z}
=\frac{1-a}{2}\frac{1+z}{1-az}.
$$
末式在 $z=1,-1$ 分别取一、零。设 $A=(1-a)/2$，幂级数中常数项为 $A$，$z^k$ 的系数为 $A(1+a)a^{k-1}$（$k\ge1$）。平方和为
$$
A^2\left(1+\frac{(1+a)^2}{1-a^2}\right)=\frac{1-a}{2}.
$$
这与只用节点上的数据通过式（29.1）算出的值相等。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**练习 29.3 解。** 方程 $z(z-a)=-(1-az)$ 即 $z^2-2az+1=0$，节点 $\zeta_\pm=a\pm i\sqrt{1-a^2}$。令 $s=\sqrt{1-a^2}$。各有 $|\zeta_\pm-a|=s$，故 $D_B(\zeta_\pm)=2$，权各 $1/2$。由 $K_{z\phi_a}=K_z\oplus z K_{\phi_a}$，其中 $\phi_a(z)=(z-a)/(1-az)$，$1$ 与 $g(z)=z/(1-az)$ 均在空间内。因 $g(\zeta_\pm)=1/(\bar\zeta_\pm-a)=\pm i/s$，加权和为零，故 $\langle 1,g\rangle=0$。平方模的加权和是 $s^{-2}=1/(1-a^2)$，与系数 $1,a,a^2,\ldots$（从一次项起）的平方和一致。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**练习 29.4 解。** $K_B=\mathbb C k_a$，其中 $k_a(z)=(1-az)^{-1}$。$T_B^*$ 在该向量上乘 $a$，故 $T_B$ 的一阶矩阵是 $[a]$。$B(\zeta)=1$ 的唯一节点是 $1$，所以 $U_1=[1]$。$c=-a$，测度是 $\mu_1=\frac{1-a}{1+a}\delta_1$。而 $k_0^B$ 的谱测度为 $(1+a)^2\mu_1=(1-a^2)\delta_1$，总质量等于向量范数平方 $1-a^2$。将 $k_0^B$ 除以 $\sqrt{1-a^2}$ 后谱测度就是 $\delta_1$，总质量为一。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**练习 29.5 解。** 记 $L=\ker(U-T_B)$。差算子秩一，故 $\dim L=n-1$。对 $f\in L$，有 $\|T_B f\|=\|Uf\|=\|f\|$。另一方面 $zf=T_B f+\langle f,v\rangle B$ 是正交分解，$\|B\|=1$ 且乘 $z$ 等距，因此 $\|f\|^2=\|T_B f\|^2+|\langle f,v\rangle|^2$。两式相减得 $\langle f,v\rangle=0$，于是 $L\subseteq v^\perp$。由于 $v\ne0$，两者维数相同，故 $L=v^\perp$。现在定理 29.2 的分类适用，得到某个 $\alpha$ 的 $U_\alpha$。一维时两边子空间都为零，这个论证仍成立。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 若 $a\ne0$，包含 $a$ 的盒必须含其角方向、弧长至少为 $\delta=1-|a|$；以该方向为心可取长度恰为 $\delta$，所以 $[\mu]_{\mathrm C}=w/\delta$。若 $a=0$，只有整圈盒包含它，得到 $w$，也由同一公式给出。由点值范数 $\|f\mapsto f(a)\|=(1-|a|^2)^{-1/2}$，得 $\|J_\mu\|^2=w/(1-|a|^2)=[\mu]_{\mathrm C}/(1+|a|)$。所有常数均为精确值。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 若 $I$ 包含方向 $1$ 且 $\ell=m(I)$，盒中沿半径的范围为 $1-\ell\le r<1$（原点的单点不改变质量），所以
$$
 \mu(S(I))=\int_{1-\ell}^1(1-r)^\beta\,dr
           =\ell^{\beta+1}/(\beta+1).
$$
不含方向 $1$ 的真弧盒质量为零。盒比是 $\ell^\beta/(\beta+1)$；任意小的 $\ell$ 都能选到含该方向的弧。于是当 $\beta\ge0$ 时有界，且最大比由整圈给出；$-1<\beta<0$ 时小盒比无界，故不是 Carleson 测度。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 总质量 $\sum_{j\ge1}j^{-2}$ 有限。但以 $1$ 为弧心、弧长 $\ell_j=2^{-j}$ 的盒包含 $z_j$，盒比至少 $2^j/j^2$，随 $j$ 增大无界。第二十章已经证明 $f(z)=(1-z)^{-1/4}\in H^2$，而 $|f(z_j)|^2=2^{j/2}$；所以 $\int|f|^2\,d\mu=\sum_j2^{j/2}/j^2$，其项甚至不趋零。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 对非零高值点 $z$，记 $\delta=1-|z|$。所选短弧上的 $\zeta$ 满足 $|z-\zeta|\le(1+\pi\kappa)\delta<A\delta$，故在新的圆周高值集内。若该高值集不是整圈，设所选弧属于分量 $I$，则 $m(I)\ge\kappa\delta$。把每个分量以弧心为中心扩为原长的 $\kappa^{-1}$ 倍，超出整圈时直接取整圈；新盒同时包含原角方向与高度 $\delta$，所以包含相应高值点。各扩弧允许重叠，因为只用并集质量的上界，而它们的长度总和不超过 $\kappa^{-1}m(E_s)$。原点如果为高值点，由 $1<A$ 得所有圆周方向均为高值，取整圈。于是 $\mu(\{|f|>s\})\le[\mu]_{\mathrm C}\kappa^{-1}m(E_s)$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 极坐标下 $dA=2r\,dr\,dm(\zeta)$。因此
$$
 \mu(S(I))=\ell\int_{1-\ell}^1 2r\,dr
            =\ell(2\ell-\ell^2),\qquad
 \frac{\mu(S(I))}{m(I)}=2\ell-\ell^2.
$$
该比的小弧首阶为 $2\ell$，对弧心一致；整圈时质量正好为一。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 记 $\delta=1-\rho$。含方向 $1$ 的盒质量是 $\min(\ell,\delta)^{\beta+1}/(\beta+1)$。当 $\ell\le\delta$，除以 $\ell$ 后是 $\ell^\beta/(\beta+1)$，随 $\ell$ 不减；当 $\ell\ge\delta$，是 $\delta^{\beta+1}/((\beta+1)\ell)$，随 $\ell$ 不增。因此 $[\mu_\rho]_{\mathrm C}=\delta^\beta/(\beta+1)$。上一章的定量嵌入判据使尾层算子平方范数与这个量同阶；完整嵌入恰在 $\beta>0$ 时紧。$\beta=0$ 的小尾层总质量虽趋零，按最坏盒长归一后的质量却没有趋零。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 在 $L^2(dA)$ 中不同次数的单项式由角向积分彼此正交，并且
$$
 \|z^n\|_{L^2(dA)}^2=\int_0^1 2r^{2n+1}\,dr=\frac1{n+1}.
$$
这些单项式在 $H^2$ 中是标准正交基，因此 $J_\mu^*J_\mu z^n=(n+1)^{-1}z^n$。非零奇异值为 $(n+1)^{-1/2}$（$n\ge0$）。它们趋零，嵌入确为紧算子；但其平方和是调和级数，所以不是 Hilbert–Schmidt 算子。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 若含方向 $1$ 的弧长满足 $2^{-N}\le\ell<2^{-(N-1)}$，盒质量为
$$
 \sum_{j\ge N}2^{-\gamma j}
   =\frac{2^{-\gamma N}}{1-2^{-\gamma}} ,
$$
故盒比与 $\ell^{\gamma-1}$ 同阶，常数只依赖 $\gamma$。整圈的质量有限，其他方向的盒不会增加比值。由此 $\gamma\ge1$ 时有界，$\gamma>1$ 时紧；$0<\gamma<1$ 时无界。删去有限个原子后，足够小的盒仍只包含原来的远端尾列，在 $\gamma=1$ 的临界比保持不变，所以新嵌入也不紧。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 对实数 $a\in(0,1)$，
$$
 \int_0^1|k_a(r)|^2\,dr
 =(1-a^2)\int_0^1\frac{dr}{(1-ar)^2}
 =\frac{1-a^2}{a}\left(\frac1{1-a}-1\right)=1+a .
$$
它趋于二。另一方面 $\int_0^1 r^{2n}\,dr=1/(2n+1)\to0$。两组输入的 $H^2$ 范数都为一、都弱趋零，却只有径向聚焦的核把边界尾部的不紧性显露出来。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 映射 $U$ 将同一个函数的等价类分别取作 $L^2(\mu)$ 和 $L^2(\nu)$ 的等价类；由范数平方相加，它是等距的，有闭像，且伴随 $U^*$ 满足 $U^*U=I$。对任一算子 $T$ 到 $L^2(\mu+\nu)$，左乘 $U$ 或从大目标空间用 $U^*$ 拉回紧算子，给 $\|UT\|_{\mathrm{ess}}=\|T\|_{\mathrm{ess}}$。又 $UJ_{\mu+\nu}=(J_\mu,J_\nu)$，第二分量 $J_\nu$ 紧，所以这个有序对与 $(J_\mu,0)$ 之差为紧算子。最后，嵌入第一坐标和投影回第一坐标分别给出 $\|(J_\mu,0)\|_{\mathrm{ess}}$ 的上、下界，二者都等于 $\|J_\mu\|_{\mathrm{ess}}$，即得等式。

</div>

## 第三十二章　Bergman 投影的内部指数

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 展开 $(1-z\bar w)^{-2}=\sum_{n\ge0}(n+1)z^n\bar w^n$。角积分只保留 $a=b+n$；若 $a<b$，没有这样的非负 $n$，结果为零。否则令 $n=a-b$，所剩径向积分为 $\int |w|^{2a}\,\mathrm dA=1/(a+1)$，故
$$
 P(w^a\bar w^b)(z)=\frac{a-b+1}{a+1}z^{a-b}.
$$
固定 $z$ 时级数关于 $w$ 一致绝对收敛，可逐项积分。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** $q=3/2$，权指数为 $\varepsilon q=3/8$ 与 $\varepsilon p=3/4$。引理证明允许 $C_s=2((1-s)^{-1}+s^{-1})$，所以 $C_{3/8}=128/15$、$C_{3/4}=32/3$。定理的 Schur 范数因子给
$$
 \|P\|_{L^3\to L^3}\le (128/15)^{2/3}(32/3)^{1/3}.
$$
这是可计算的充分界，未使用任何关于锐常数的结论。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 令 $r=|z|>0$，由径向公式
$$
 I_0(z)=\int_0^1\frac{\mathrm du}{1-r^2+r^2u}
      =\frac{-\log(1-r^2)}{r^2}.
$$
$r=0$ 时分母恒为一，故为一，也与 $r\to0$ 的极限相同。靠近边界时 $r^{-2}\to1$，所以相对于 $\log(1/(1-r^2))$ 的比值趋于一。这说明绝对值核不满足无权的统一行积分界。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 记 $M(t)=(2\pi)^{-1}\int_0^{2\pi}|f(te^{i\theta})|^p\,\mathrm d\theta$。因为 $|f|^p$ 次调和，同心圆的均值 $M$ 不减。由极坐标，
$$
 \|f(r\,\cdot)\|_p^p=\int_0^1 2tM(rt)\,\mathrm dt
     \le\int_0^1 2tM(t)\,\mathrm dt=\|f\|_p^p.
$$
取 $p$ 次根即得。该不等式与径向压缩在 $L^p$ 中趋于原函数的证明并不冲突。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 若 $f(z)=\sum a_nz^n$，固定半径取角积分后，面积积分 $\int f(w)\bar w\,\mathrm dA=a_1\int|w|^2\,\mathrm dA=a_1/2$。故 $g(w)=2w$ 给出 $\ell(f)=a_1=f'(0)$。$g$ 全纯且有界，所以属于所有有限指数的 $A^q$。若另一个代表产生同一读数，两者的差与每个单项式配对为零，Taylor 系数全消失，故唯一。

</div>

## 第三十三章　Bergman 投影的 Bloch 端点

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 绝对值的三角不等式给 $|Pf(z)|\le\int|K(z,w)|\,\mathrm dA$。取 $f_z(w)=\overline{K(z,w)}/|K(z,w)|$，乘积处处是非负实数，故达到等号；积分值由径向公式给 (33.1)。算子有界性需要对所有输入与所有点统一，所以让 $z$ 逐步趋边，并在每一步各取一个输入，即可证明统一上界不存在。无需证明这些输入可以合并成同一个。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** $g'(z)=1/(1-z)$，且 $(1-|z|^2)/|1-z|\le1+|z|<2$。令 $z=r$ 沿正半径趋近一，恰得到 $1+r\to2$，故 $b(g)=2$。一个原像是
$$
 (1-|w|^2)\left(-2\log(1-w)+\frac{w}{1-w}\right).
$$
第一项由“边界距离乘对数”的上界而有界，第二项由加权导数上界而有界；由 (33.3) 投影正是 $g$。因此一个固定有界输入也确能得到不能在圆盘上统一有界的输出。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 角积分只保留第 $n$ 项，径向令 $t=|w|^2$，系数为
$$
 (n+1)\int_0^1 t^n(1-t)^k\,\mathrm dt
   =(n+1)\frac{n!\,k!}{(n+k+1)!}
   =\frac{(n+1)!k!}{(n+k+1)!}.
$$
积分等式可用反复分部积分或 Beta 积分。$k=0$ 时系数为一，$k=1$ 时为 $1/(n+2)$，正好分别给出重现性质与 (33.3) 的径向系数。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 因 $g(rz)=r^nz^n$，角积分得 $\ell_g(f)=\lim_{r\uparrow1}r^n a_n/(n+1)=a_n/(n+1)$。若交换问题的角色，让 $f$ 在各个单项式上试验、让代表为一般的 $g(z)=\sum b_m z^m$，同样的角积分给 $\ell_g(z^n)=\overline{b_n}/(n+1)$。所以两个代表若在所有这些测试上一致，就有逐项相等的 Taylor 系数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 令 $\zeta=1-z=\rho e^{i\alpha}$；在圆盘内 $\operatorname{Re}\zeta>0$、$|\zeta|<2$，所以 $L(z)$ 实部至少为 $\log 2$，取标准对数解析支后没有零点。$\rho\to0$ 时，虚部有界，$|L(z)|$ 与 $u=\log(4/\rho)$ 可比。于是 $|f|\asymp \rho^{-2}u^{-2}$，乘面积元 $\rho\,\mathrm d\rho\,\mathrm d\alpha$ 后，$\int_0^\epsilon \mathrm d\rho/(\rho u^2)$ 收敛，故 $f\in A^1$。另一方面 $L'(z)=1/(1-z)$，加权导数至多二，故 $L\in\mathcal B$。乘积绝对值与 $\rho^{-2}u^{-1}$ 可比；小半径时圆盘包含 $\{|\alpha|\le\pi/3\}$ 这一整束角度，于是绝对积分至少控制一个正倍的 $\int_0^\epsilon\mathrm d\rho/(\rho u)$，它发散。这与 (33.4) 的 Abel 极限存在并不矛盾。

</div>

## 第三十四章　解析 Dirichlet 能量

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 设 $f(z)=\sum a_nz^n$。内积的常数项权重为一、正频率第 $n$ 项权为 $n$。故 $K_w$ 必取常数项一、$n$ 次项 $\bar w^n/n$，此时
$$
 \langle f,K_w\rangle=a_0+\sum_{n\ge1}n a_n\,\frac{w^n}{n}=f(w).
$$
由 $K_w(w)=\|K_w\|_{\mathcal D}^2$ 得范数平方 $1+\sum_{n\ge1}|w|^{2n}/n=1-\log(1-|w|^2)$。Cauchy–Schwarz 给上界；$K_w/\sqrt{K_w(w)}$ 恰有范数一并在 $w$ 取值 $\sqrt{K_w(w)}$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 能量的级数为 $\sum_{n\ge2}1/[n\log^2(n+1)]$，由 $\int_2^\infty \mathrm dx/(x\log^2 x)<\infty$ 可知收敛。实半径各项为非负且随 $r$ 增大；任意有限和在 $r\uparrow1$ 时趋于相应的系数和。由于 $\sum_{n\ge2}1/[n\log(n+1)]$ 与发散的 $\sum1/(n\log n)$ 同阶，对每个目标高度先取足够长的有限和，再让 $r$ 足够近一即可超过它。故这是 $\mathcal D$ 中的无界函数，而不是只有不同函数的峰值在变大。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 写 $\zeta=e^{i(\theta+\tau)}$、$\eta=e^{i\theta}$。对 $\theta$ 做 Parseval 后，$-2$ 与 $3$ 的两个频率交叉项为零，常数 $b$ 完全消掉。再除以和积分掉 $|e^{i\tau}-1|^2$，负频率使用 $|e^{-2i\tau}-1|=|e^{2i\tau}-1|$，得到 $2|a|^2+3|c|^2$。这里的 $|n|$ 权来自成对差分，和 $n$ 的符号无关。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 常数系数相同，故
$$
 \|f_r-f\|_{\mathcal D}^2=\sum_{n\ge1}n|a_n|^2|r^n-1|^2 .
$$
每项趋零，且被可和的 $n|a_n|^2$ 主导。极限为零后，对 $f_r-f$ 使用 Douglas 恒等式，左侧的迹差成对积分正等于这条能量。这里不要求 $F$ 在圆周上逐点有连续代表。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 记 $\widetilde C_\varphi f=f\circ\varphi-f(\varphi(0))$。将其与 $\widetilde C_{\varphi^{-1}}$ 复合，先得到 $f-f(\varphi(0))$，再减去该函数在零点的值，于是还原 $f-f(0)=f$；反向同理。全范数上取 $f(z)=z$，原范数平方为一，由 (34.6) 新函数 $\varphi$ 的能量仍为一，但全范数平方为 $1+|\varphi(0)|^2>1$，不等距。

</div>

## 第三十五章　复合算子与二次面积判据

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 正交归一基为 $e_0=1$ 及 $e_n=z^n/\sqrt n$（$n\ge1$）。复合满足 $C_\varphi e_n=r^n e_n$，包括 $r^0=1$。截到第 $N$ 次的有限秩部分，误差范数等于 $\sup_{n>N}r^n=r^{N+1}$，由 $e_{N+1}$ 取等；因此紧。对应盖数是一张只支撑在半径 $r$ 以下的面积，也能由小窗判据核对紧性。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 除 $w=0$ 外，$n_\varphi(w)=m$，而 $\varphi(0)=0$。由 (35.1) 得 $\|C_\varphi f\|^2=|f(0)|^2+m\mathcal E(f)$，故范数 $\sqrt m$，由任何零常数项的非零函数取等。系数上，$e_n$ 被送为 $z^{mn}/\sqrt n=\sqrt m\,e_{mn}$，这些像两两正交且范数固定为 $\sqrt m$；故有界基序列的像无范数收敛子列，算子不紧，$m=1$ 的恒等也在其中。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 像盘满足 $|w-1/2|^2<1/4$，即 $r^2-r\cos\theta<0$，在 $r>0$ 时就是 $r<\cos\theta$。取小弧长参数 $0<h<1/4$，看 $|\theta|\le h/2$ 且 $1-h\le r\le1-h/2$ 的子片。它位于以一为中心的归一长度 $h$ 的边箱，且 $\cos\theta\ge1-h^2/8>1-h/2$，所以全在像盘里。其归一面积至少 $(1-h)h^2/(2\pi)\ge 3h^2/(8\pi)$。边箱比不趋零，因此 $C_\varphi$ 不紧。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 写 $t=1-x\in(0,1/2)$，则 $|w|^2<(1-t)^2+t^4\le1-t$（因为 $t+t^3<1$），故 $1-|w|\ge t/2>0$。每条竖截面是围绕实轴的区间，把 $y$ 连续缩到零即收缩到实区间，因此该域单连通。实点 $1-t$ 可向 $t=0$ 逼近，故像确实能任意靠近圆周。但边箱内 $1-|w|\le h$ 强迫 $t\le2h$，横截宽 $2t^2$ 给交集的归一面积至多 $16h^3/(3\pi)$；这个界与弧的方位无关。除以 $h^2$ 趋零，给出紧性。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 圆弧角宽为 $2\pi h$，从归一极坐标得到
$$
 \mu(S(I))=2h\int_{1-h}^1 (1-r)^\beta r\,\mathrm dr
          =2h^{\beta+2}\left(\frac1{\beta+1}-\frac{h}{\beta+2}\right).
$$
所以盒比按 $h^\beta$ 变化。$\beta>-1$ 保证测度有限；在这个范围内，$\beta\ge0$ 时有界，只有 $\beta>0$ 时紧。$\beta=0$ 的嵌入就是原面积范数，当然不能把无限维的单位球压成相对紧集。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 两个像相等当且仅当 $(w_1-w_2)(1-c/(w_1w_2))=0$。当 $|c|\le1$ 时第二因子在圆外不为零。当 $|c|>1$ 时可取 $w_1$ 为介于 $1$ 与 $|c|$ 的正实数并避开 $w_1^2=c$，再取 $w_2=c/w_1$，得两个不同的圆外原像。单叶时 (36.2) 只含 $b_1=c$，面积为 $\pi(R^2-|c|^2R^{-2})$，极限是 $\pi(1-|c|^2)$。若 $|c|=1$，单位圆上的像为旋转过的线段，但 $R>1$ 的面积仍为正。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 由平方根级数，
$$
 h(z)=z\left[1+\tfrac12 a_2z^2+
     \left(\tfrac12a_3-\tfrac18a_2^2\right)z^4+O(z^6)\right].
$$
代入 $z=1/w$ 后取倒数有 $b_1=-a_2/2$、$b_2=0$、$b_3=3a_2^2/8-a_3/2$。把 (36.1) 仅保留 $n=1,3$ 就得到结论。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 直接令 $G(w)=1/f(1/w)=w-a_3w^{-1}+O(w^{-3})$；因 $f$ 单叶且只在原点为零，$G$ 也单叶，故面积定理给 $|a_3|^2\le1$。对 $f(z)=z/(1-z^2)$，两个像相等推出 $(z_1-z_2)(1+z_1z_2)=0$，盘内第二因子不为零。它的 $a_3=1$，所以达到界。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 反解为 $z=w/(1+aw)$。因此像域由 $|w|<|1+aw|$ 描述；整理为 $(1-a^2)|w|^2-2a\operatorname{Re}w<1$，即中心为 $a/(1-a^2)$、半径为 $1/(1-a^2)$ 的圆盘。零到边界的距离为 $(1-a)/(1-a^2)=1/(1+a)$，在 $1/2$ 和 $1$ 之间，而 $|f'(0)|=1$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 两个二阶系数是 $a_2$ 与 $a_2+1/v$，各自模不超过 $2$。它们的差模为 $4$，故三角不等式取等；两个系数模都恰为 $2$，并且互为相反数。于是 $a_2=-1/(2v)$，由推论 36.2 有 $f=K_\lambda$，$\lambda=a_2/2=-1/(4v)$。这时 $v=-1/(4\lambda)$ 正是旋转后的裂缝端点。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** $K(r)=r/(1-r)^2$，$K(-r)=-r/(1+r)^2$。由 $K'(z)=(1+z)/(1-z)^3$，两导数分别为 $(1+r)/(1-r)^3$ 与 $(1-r)/(1+r)^3$，皆为正实数。故同一个函数沿正半轴取两个上界，沿负半轴取两个下界。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 右边的对数导数为 $(1-n)/r+2/(1-r)$，分子通分后线性地从负变正，最小点是 $r=(n-1)/(n+1)$。代入得
$$
 |a_n|\le\frac{(n+1)^2}{4}
       \left(\frac{n+1}{n-1}\right)^{n-1}.
$$
括号的幂趋于 $e^2$，故这个上界的主阶为 $e^2n^2/4$；这并不是单叶函数的最佳系数界。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 边界上的最小模由 (37.2) 至少为 $r/(1+r)^2$，从中心到任何模长更小的点的直线不会遇到边界，故内圆盘包含于像内。对任意 $|u|<r$，上界 $|u|/(1-|u|)^2$ 严格小于 $r/(1-r)^2$。另一方面 $f(rz)/r$ 仍归一化且单叶，四分之一只直接给 $f(\{|z|<r\})$ 的内半径至少为 $r/4$，严格弱于 $r/(1+r)^2$，因为 $r<1$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** $\xi=-1/2$，$r=1/2$，权因子 $|1+\overline a\xi|^2=9/16$。(37.3) 两端为 $(4/27)(9/16)=1/12$ 和 $12(9/16)=27/4$。前者由 $K_1$ 达到：分母 $|K_1'(1/2)|=12$。后者由 $K_{-1}$ 达到：其在 $1/2$ 的导数模为 $4/27$。两者在原点的导数模都为 $1$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** $z/j$ 全部单叶且模小于 $1$，却局部一致趋于零函数。若导数在原点固定为 $1$，Cauchy 公式保证极限也有导数 $1$，不可能常值。任取 $u$，在连通域 $\mathbb D\setminus\{u\}$ 上，$f_j(z)-f_j(u)$ 无零点并局部一致趋于 $f(z)-f(u)$；后者不恒零，Hurwitz 保证它处处非零，所以 $u$ 没有相同像的其他点。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** $|z+re^{i\theta}|^2=|z|^2+r^2+2r\operatorname{Re}(\overline z e^{i\theta})$，所以 $M_u=|z|^2+r^2$，且 $M'_r=2r$。$\Delta u=4$，盘内质量为 $4\pi r^2$；除以 $2\pi r$ 正是 $2r$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** $x>0$ 的横向斜率为 $a$，$x<0$ 的为 $-b$，所以对任意测试函数分部积分给 $\int u\Delta\varphi=(a+b)\int_{\mathbb R}\varphi(0,y)\,dy$。两个开半平面上的函数分别是仿射函数，Laplace 为零；分布质量全落在界面上，密度是两个斜率的差 $a+b$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 任取允许的圆盘，$u(z)$、$v(z)$ 分别不超过各自平均；两个平均又都不超过 $\max\{u,v\}$ 的平均。这给最大值函数的次调和性。加上 $h$ 后，从测试式看 $\int h\Delta\varphi=0$，因为光滑调和函数的 Laplace 为零；故同一测度仍表示 $\Delta(u+h)$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 取 $h(z)=2+\operatorname{Re}z$，边界上正好等于所给函数。$u-h$ 连续次调和且在边界非正；若盘内有正值，在闭盘上取得的正最大值必在内部，最大值原理迫使它为常数，与非正边值矛盾。故 $u(z)\le2+\operatorname{Re}z$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 令 $S=|f|^2+\epsilon^2$。有 $S_z=f'\overline f$、$S_{\bar z}=f\overline{f'}$、$S_{z\bar z}=|f'|^2$，所以
$$
 \Delta u_\epsilon
 =2\left(\frac{S_{z\bar z}}S-\frac{S_zS_{\bar z}}{S^2}\right)
 =\frac{2\epsilon^2|f'|^2}{(|f|^2+\epsilon^2)^2}.
$$
分母处处严格正，因而是非负的连续密度；即使在零点也只是普通函数，不额外含点质量。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 由 (39.2)，平均为 $\log\max\{r,|a|\}$。$r<|a|$ 时导数为零，$r>|a|$ 时为 $1/r$。源测度 $2\pi\delta_a$ 恰在 $r$ 越过 $|a|$ 后才被开圆盘包入，所以这之后才有 $\mu(D(0,r))/(2\pi r)=1/r$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 半径小于一时 $u=0$，大于一时 $u=\log r$ 调和。按外域的内边界法向作 Green 恒等式，$\log r$ 在边界为零、$\partial_\nu\log r=-1$，因此 $\int u\Delta\varphi=\int_{|z|=1}\varphi\,dS$。质量为零当 $t\le1$，为 $2\pi$ 当 $t>1$。又有 $u(0)=0$，(39.4) 给 $r<1$ 和 $r=1$ 的平均都为零；$r>1$ 时为 $\int_1^r dt/t=\log r$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 径向公式给 $\Delta(r^4)=12r^2+(1/r)4r^3=16r^2$，在零点也由光滑性成立。因此 $\mu(D(0,t))=\int_0^t16s^2\cdot2\pi s\,ds=8\pi t^4$，(39.4) 给 $M_u(0,r)=\frac1{2\pi}\int_0^r 8\pi t^3\,dt=r^4$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 平均为 $2\log r+\log|b|$，中心值为 $2\log|a|+\log|b|$。差即 $2\log(r/|a|)$，半径导数为 $2/r$。圆内只有重数为二的根 $a$，因此质量为 $4\pi$，和 (39.4) 给的导数一致。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 差值是积分在 $K_2\setminus K_1$ 上的对数势。对 $K_1$ 内任一小的闭子盘，所有 $\zeta\in K_2\setminus K_1$ 都离它有统一正距离；因此可对积分求导（或直接用圆平均），每个核在子盘上调和，差也调和。局部表示的势项可因所取盘而变，但两者之差由调和项补偿，盘内分布 Laplace 始终保持同一份 $\mu$。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** Poisson 延拓是 $r\overline\zeta+2r^2\zeta^2$，写成盘坐标即 $\overline z+2z^2$。它不是全纯函数；等价地，$g$ 的 $-1$ 阶 Fourier 系数是一，而解析 $H^p$ 的边界负频必须全零。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 展开 Cauchy 核后积分，只有 $k=0,2,3$ 三项匹配，得到 $f(z)=1+3z^2-z^3$。在 $r$ 圈非零系数为 $1,3r^2,-r^3$，其余为零。盘上模有统一上界五，因此圆周各有限指数的平均一致受控，属于所述各 $H^p$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 当 $r\ge1/2$，恒等式 $|1-re^{it}|^2=(1-r)^2+r|1-e^{it}|^2$ 给 $|1-re^{it}|^{-\alpha p}\le 2^{\alpha p/2}|1-e^{it}|^{-\alpha p}$；而 $|1-e^{it}|$ 在零附近与 $|t|$ 同阶。若 $\alpha p<1$，这个支配函数可积；$r<1/2$ 直接有统一上界，因此 $f\in H^p$。若 $\alpha p\ge1$，点态极限的 $p$ 次幂在零附近不可积，由 Fatou 径向积分不可能有界。给 $1<p<q$，取 $\alpha=1/q$ 即得 $H^p\setminus H^q$ 的例子。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** $U_{-a}1=(1-|a|^2)^{1/p}(1-\overline a z)^{-2/p}$，在 $z=a$ 的值为 $(1-|a|^2)^{-1/p}$，范数应为一。直接取圆周模的 $p$ 次幂，得到 $(1-|a|^2)/|1-\overline a\zeta|^2$，即以 $a$ 为观察点旋转过的 Poisson 核，其积分为一。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 由于 $F_r=r^2\zeta^2f_r$，强极限是 $\zeta^2g$。乘一个圆周单模因子不改变边界 $L^p$ 范数，所以 $\|F\|_{H^p}=\|f\|_{H^p}$，而 Fourier 系数向正方向移两格。若原来的 $g\in L^p_+$，可且仅可在 $\widehat g(0)=\widehat g(1)=0$ 时令 $h=\overline\zeta^2g\in L^p_+$；因为向负方向移两格后仍没有负频。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 近段用 $|\eta-z|\ge1-|z|=\delta$ 给 $P_z(\eta)\le2/\delta$，而弧长 $O_A(\delta)$；它于是只耗一个常数倍的平均。若 $2A2^j\delta\le|\eta-\zeta|<2A2^{j+1}\delta$，用 $|\eta-z|\ge|\eta-\zeta|/2$ 得核至多 $C_A 2^{-2j}/\delta$。把整条带归到 $\zeta$ 为中心、长 $O_A(2^j\delta)$ 的弧，得带积分至多 $C_A2^{-j}Mg(\zeta)$，所以和收敛。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 连续的 $g$ 在紧圆周上一致连续。任给 $\epsilon>0$，选一个统一弧半径 $r_0$ 使 $\eta$ 离 $\zeta$ 不到 $r_0$ 时 $|g(\eta)-g(\zeta)|\le\epsilon$；近弧积分便至多 $\epsilon$，因为 Poisson 核总积分为一。在其余点上，$\delta$ 小时用远核 $C_A\delta/r_0^2$，其误差至多 $2\|g\|_\infty C_A\delta/r_0^2$，一致趋零。这就证明统一的开口极限。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 利用 $1-|z_j|=(1-|z_j|^2)/(1+|z_j|)$，所求比值为 $|w_j+1|(1+|z_j|)/2$，随 $j$ 发散。这些点的函数值都为 $e^{-1}$。径向令 $z=r$，则 $w=(1+r)/(1-r)\to+\infty$，函数值趋零。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 差 $f-h\in H^p$，其边界值在半圆上几乎处处为零；这个集合有正测度，由边界唯一性它恒零。若只有模相等，结论不成立，例如 $f\equiv1,h(z)=z$ 在圆周上模都为一，盘内却不等。比较边界模丢失了相位信息。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 当 $|\zeta|=1$ 且 $\zeta\ne1$，$(1+\zeta)/(1-\zeta)$ 是纯虚数（实部公式的分子为零），且表达式可从盘内连续延到该点，所以 $|f^*(\zeta)|=1$。原点有 $f(0)=e^{-1}$；于是 $\log|f(0)|=-1<0=\int\log|f^*|\,dm$。在点 $1$ 的边界极限是零、对数为 $-\infty$，但这是零测度点，Lebesgue 积分不因在那里改值而变化。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 对 $e^{az}$ 有 $L_f=a$，故 $S f=-a^2/2$。对 $\log z$ 有 $L_f=-1/z$，所以 $S f=1/z^2-1/(2z^2)=1/(2z^2)$。对 $z^\gamma$，$L_f=(\gamma-1)/z$，故 $S f=-(\gamma-1)/z^2-(\gamma-1)^2/(2z^2)=(1-\gamma^2)/(2z^2)$。分支的选择不改变这些对数导数。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 由定理 42.2，$g=M\circ f$。因为 $M(0)=0$、$M'(0)=1$，其形式必为 $M(w)=w/(1+c w)$，其中 $c$ 为常数。写 $M(w)=w-cw^2+O(w^3)$，则 $g''(0)=f''(0)-2c$，所以再固定二阶导数便迫使 $c=0$，得 $g=f$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 设 $\phi(z)=(1+z)/(1-z)$。由于平方映射的 Schwarzian 是 $-3/(2w^2)$，且 $\phi'/\phi=2/(1-z^2)$，链式法则给
$$
 S K(z)=-\tfrac32(\phi'(z)/\phi(z))^2=-6/(1-z^2)^2;
$$
外侧的平移与缩放不影响它。$z=x$ 为实数时，$1-x^2$ 正，故加权的绝对值恰为六。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** $y_1=e^{\lambda z/2}$、$y_2=e^{-\lambda z/2}$ 线性无关，商是 $e^{\lambda z}$。由代入 (42.1) 或由 (42.3)，其 Schwarzian 为 $-\lambda^2/2$。任意换基是一个常数可逆矩阵，取商时变成对 $e^{\lambda z}$ 作一个分式线性变换。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 在面积定理中 $|b_1|^2=|a_2^2-a_3|^2=1$，已经耗完右边，故 $b_j=0$ 对所有 $j\ge2$。所以 $1/f(1/w)=w-a_2+(a_2^2-a_3)/w$，反解得
$$
 f(z)=\frac{z}{1-a_2z+(a_2^2-a_3)z^2}.
$$
这是等号所必需的形式；这里没有反推任意系数取到该形式就一定单叶。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** $h'=-x(1-x^2)^{-1/2}$，$h''=-(1-x^2)^{-3/2}$，正好为 $-Vh$。在严格内区间，$h$ 有正的下界，$h'$ 也有界，故 $w/h$ 在端点为零并连续；分部积分的端点项 $hh'|w/h|^2$ 真正等于零，不需要对 $\pm1$ 附近的奇性取极限。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 令 $M(z)=(z-z_1)/(1-\overline z_1 z)$，则 $M(z_1)=0$、$M(z_2)\ne0$。再乘单位复数 $\overline{M(z_2)}/|M(z_2)|$，便把第二点送到正实轴。取所得自同构的逆为 $\phi$，则 $S(f\circ\phi)=(S f\circ\phi)(\phi')^2$，因为 $S\phi=0$。自同构恒等式 $(1-|z|^2)|\phi'|=1-|\phi(z)|^2$ 使加权模与原来的在 $\phi(z)$ 处正好相同。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 若 $f(z_1)=f(z_2)$，则 $(5/2)(z_1-z_2)=2\pi i k$、$k\in\mathbb Z$。左侧的模严格小于五，故 $k=0$，得到 $z_1=z_2$。其 Schwarzian 常数为 $-(5/2)^2/2=-25/8$，加权范数在零点达到 $25/8>2$，却仍小于六。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 令 $\phi(x_\beta)=e^{2\pi/\beta}$，即
$$
 x_\beta=\frac{e^{2\pi/\beta}-1}{e^{2\pi/\beta}+1}=\tanh(\pi/\beta).
$$
它在 $(0,1)$，且 $f_\beta(x_\beta)=e^{2\pi i}=1$。当 $\beta\downarrow0$，$x_\beta\uparrow1$；重叠点往圆周移动，而不是留在任意固定的严格内盘。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 若两端都为零，乘以 $\overline w$ 分部积分给 $\int|w'|^2=\int q|w|^2$；左边实，取实部后右边即 $\int a|w|^2$，虚部 $b$ 消失。由 $a\le V$ 得 $\int|w'|^2\le\int V|w|^2$，与 (43.1) 对非零 $w$ 的严格不等式矛盾。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 展开 $H_\zeta(z)<c$ 得 $(1+c)|z|^2-2\Re(\bar\zeta z)+1-c<0$。配方后变成
$$
          \left|z-\frac{\zeta}{1+c}\right|^2
                 <\left(\frac{c}{1+c}\right)^2.
$$
所以圆心和半径分别是 $\zeta/(1+c)$、$c/(1+c)$，圆心到原点的距离加半径正好为一，最靠外的点是 $\zeta$。若 $H_\zeta(z)<c$ 且 $H_\zeta(f(z))\le\alpha H_\zeta(z)$、$\alpha\le1$，则 $H_\zeta(f(z))<c$，给正向不变性。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 若 $f(0)=0$，两边的 $H$ 都在零点取值一，(44.2) 给 $1\le\alpha$。若 $\alpha=1$，这里已经取等号，所以刚性推论说明 $f$ 是圆盘自同构。固定原点的自同构为旋转：对它和其逆分别用 Schwarz 引理得到 $|f(z)|=|z|$，再由等号情形结束。反过来旋转保持模长，故所有点的亏损比都为一。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 记 $F(w)=aw+b$。由于 $\Re F(w)>0$，$f$ 是盘内自映射；并且
$$
 \frac{1-f(z)}{1-z}
 =\frac{2}{a(1+z)+(b+1)(1-z)}\longrightarrow \frac1a .
$$
沿径向取模得到同一亏损比，因而全方向下极限有限；按角导数定理，这个下极限恰为 $1/a$。换算 Julia 不等式时，$\Re F(w)=a\Re w+\Re b$，所以有一处取等号当且仅当 $\Re b=0$，此时处处取等号。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 右半平面上的指定平方根的实部为正，且 $|W(z)|\to\infty$ 当 $z\to1$。由 $1-W^{-1}(w)=2/(w+1)$，这说明 $f(z)\to1$，甚至不需要非切向限制。沿实半径 $r\uparrow1$，$f(r)$ 为趋于一的实数，故
$$
 \frac{1-|f(r)|}{1-r}
 =\frac{2}{\sqrt{(1+r)(1-r)}+(1-r)}
 \longrightarrow+\infty .
$$
若全方向下极限为有限值，(44.3) 必使径向比值也趋于这个有限值，矛盾。因此全方向下极限是 $+\infty$，尽管边界值存在。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 由 (44.3) 已知
$$
 1-\bar\eta f(z)=\alpha(1-\bar\zeta z)+o(|z-\zeta|)
$$
在每个固定非切向区域成立。若 $|z-\zeta|\le K(1-|z|)$，则 $\Re(1-\bar\zeta z)\ge |z-\zeta|/K$。所以当 $z$ 充分靠近 $\zeta$，$\Re(1-\bar\eta f(z))\ge \alpha |z-\zeta|/(2K)$，同时 $|\eta-f(z)|\le 2\alpha |z-\zeta|$。用
$$
 1-|f(z)|^2=2\Re(1-\bar\eta f(z))-|1-\bar\eta f(z)|^2
$$
减去的项是二阶小量，故 $1-|f(z)|\ge c|z-\zeta|$，其中 $c>0$ 依赖 $\alpha,K$。这证明 $f(z)$ 非切向趋于 $\eta$。因此对 $g$ 的角展开可以沿 $f(z)$ 使用，两个一阶比值相乘，得到
$$
 \frac{1-\bar\theta\,g(f(z))}{1-\bar\zeta z}\longrightarrow\alpha\beta .
$$
尤其沿输入的径向路径也成立，因此复合映射的全方向下极限有限；再用 (44.3) 得到精确角倍率 $\alpha\beta$ 和输出角值 $\theta$。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 先将一个盘内固定点送到零。若另一个固定点对应 $b\ne0$，由于 $|g(b)|=|b|$，Schwarz 引理取等号，故 $g(z)=\omega z$，$|\omega|=1$。再由 $\omega b=b$ 知 $\omega=1$，所以原映射也是恒等。若原映射是自同构，即使只有零点固定，也能对共轭后的 $g$、$g^{-1}$ 分别使用 Schwarz 引理得到 $|g(z)|\le |z|\le |g(z)|$，于是同样得到旋转，不必要求 $\omega=1$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 函数 $g(z)/z^m$ 在零点可去。对 $0<r<1$，它在 $|z|=r$ 上的模至多 $r^{-m}$，由最大模原理盘内也如此。让 $r\uparrow1$，得 $|g(z)|\le |z|^m$。每次应用将前一步上界再取 $m$ 次幂，归纳得 $|g^{\circ n}(z)|\le |z|^{m^n}$。$g(z)=e^{i\theta}z^m$ 在模长上逐点取等号。对冻结的 $|z|<1$，这比 (45.1) 一般只保证的几何衰减更快；负对数至少按 $m^n$ 增长。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 解 $a_r=r(1+a_r)/2$，得到 $a_r=r/(2-r)$，然后 $f(a_r)=1/(2-r)$。模亏损比是
$$
 \frac{1-1/(2-r)}{1-r/(2-r)}=\frac12 .
$$
恒等式 $1-f(z)=(1-z)/2$ 给 $f^{\circ n}(z)=1-2^{-n}(1-z)$。由于角倍率 $\alpha=1/2$，(45.3) 给固定起点的 $O(2^{-n})$ 上界，实际 $|1-f^{\circ n}(z)|$ 正好是 $2^{-n}|1-z|$，所以指数相同。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** 解一阶迭代得到
$$
 w_n=a^n C-\frac{b}{a-1},\qquad C=w_0+\frac{b}{a-1}.
$$
因 $\Re C>0$，沿轨道有 $w_n/a^n\to C$，故
$$
 a^n(1-z_n)=\frac{2a^n}{w_n+1}\longrightarrow\frac2C .
$$
至于方向，由第 45.4 节的两个恒等式，
$$
 \frac{|1-z_n|}{1-|z_n|}
  =\frac{(1+|z_n|)|w_n+1|}{2\Re w_n}
  \longrightarrow \frac{|C|}{\Re C}<\infty .
$$
因此这是非切向趋近；仅知道 $|w_n|\to\infty$ 并不足以给这个方向结论，还用了 $\Re C>0$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 右半平面上的 $1/w$ 实部为正，所以 $F$ 映到右半平面；$F(w)=w$ 将要求 $1/w=0$，无解。令 $f=W^{-1}\circ F\circ W$，则
$$
 \frac{1-f(z)}{1-z}
 =\frac{2}{(1-z)(W(z)+1/W(z)+1)}\longrightarrow 1
 \qquad(z\to1).
$$
沿实半径时 $f(r)$ 也为实数并趋于一，故亏损比有有限径向极限一；由定理 44.2，角倍率即为一。对正实起点，有
$$
 w_{n+1}^2=w_n^2+2+w_n^{-2},\qquad w_n^2\ge w_0^2+2n.
$$
累加，额外的和不超过 $\sum_{k=0}^{n-1}(w_0^2+2k)^{-1}=O(\log(n+1))$，因此 $w_n^2=2n+O(\log(n+1))$。最后 $\sqrt n(1-z_n)=2\sqrt n/(w_n+1)\to\sqrt2$。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 写 $r=|z|$、$v(r)=\log(2R)-\log(R^2-r^2)$。则 $v'(r)=2r/(R^2-r^2)$，在 $r>0$ 时
$$
 v''(r)+\frac{v'(r)}r
 =\frac{2(R^2+r^2)}{(R^2-r^2)^2}+\frac2{R^2-r^2}
 =\frac{4R^2}{(R^2-r^2)^2}=\sigma_R^2.
$$
该式随 $r\downarrow0$ 趋于 $4/R^2$，与光滑径向函数在原点的 Laplace 值相同。如果比较的曲率上界换成 $-\kappa$（$\kappa>0$），径向屏障改用 $\sigma_R/\sqrt\kappa$，使 $\Delta\log(\sigma_R/\sqrt\kappa)=\kappa(\sigma_R/\sqrt\kappa)^2$，所以在中心的界从 $2/R$ 换为 $2/(\sqrt\kappa R)$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 当 $0<r<1$ 时，导数界等价于 $m r^{m-1}(1-r^2)\le1-r^{2m}$。除以 $1-r^2$，右侧为 $\sum_{k=0}^{m-1} r^{2k}$。这些项的几何平均为 $r^{m-1}$，故算术平均不小于它，所求不等式成立。$r=0$ 时，$m=1$ 取等，$m>1$ 导数为零，也成立。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** 令 $\theta_i=e^{g_i}/F$，则 $\sum_i\theta_i=1$、$\theta_i>0$。调和性消掉 $\Delta g_i$，而对 $\log F$ 两次求导给
$$
 \Delta\log F
   =\sum_i\theta_i|\nabla g_i|^2
              -\left|\sum_i\theta_i\nabla g_i\right|^2
   =\frac12\sum_{i,j}\theta_i\theta_j|\nabla g_i-\nabla g_j|^2.
$$
因此在一个点取零，当且仅当该点每一对 $\nabla g_i,\nabla g_j$ 都相等。令其中一项为常函数零，就得到正文中两项梯度与零的比较。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 写 $F=1+r^u+s^u$，$\rho=F/(r^v s^v)$，与正文同样的非负方差展开给
$$
 \frac{\Delta\log\rho}{\rho^2}
 \ge u^2\frac{(r^{u-2}+s^{u-2})r^{2v}s^{2v}}{F^4}.
$$
近 $0$ 或 $1$ 时，它从下可比于到该缺口距离的 $2v+u-2$ 次幂；指数不正，故有正下界。在无穷远，$F$ 与 $r^u$ 可比，整个下界与 $r^{4v-3u-2}$ 可比；指数不负，同样有正下界。加上剩余紧集，得到 $\Delta\log\rho\ge c\rho^2$，取 $\lambda=\sqrt c\,\rho$ 即可应用 (46.2)。给定 $u$，两条件要求 $(3u+2)/4\le v\le1-u/2$，可解当且仅当 $u\le2/5$，端点由 $v=4/5$ 实现。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 令 $h=f-a$，它全纯且处处非零。$h'/h$ 为整函数，在单连通复平面上有整原函数 $g$，并可选 $g(0)$ 使 $e^{g(0)}=h(0)$。于是 $(h e^{-g})'=0$，初值为一，故 $h=e^g$；$f$ 非常值迫使 $g$ 非常值。反过来，$a+e^g$ 不取 $a$。对任意 $b\ne a$，数列 $\log(b-a)+2\pi i k$ 给 $b-a$ 的无穷多个对数。由小 Picard，$g$ 只能漏掉至多一个值，所以必取到其中某个对数，因而 $f$ 取到 $b$。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 将 $w(\tau+h)$、$w(\tau)$ 代入 (47.1)，除以 $|h|$ 取极限，分子变成 $|w'(\tau)|$，分母趋于 $1+|w(\tau)|^2$。沿 $C^1$ 曲线，用分割和三角不等式，端点弦距不超过各小段弦长之和；当分割细化，这些和以弧长的定义或 Riemann 和收敛到 $\int |w'(\tau)|/(1+|w(\tau)|^2)\,d\tau$。对像曲线 $w=f(z(\tau))$，链式法则把这个积分写成 $\int f^\#(z(\tau))|z'(\tau)|\,d\tau$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 设紧集上 $|g|\le M$，则 $\chi(g,\infty)\ge c=1/\sqrt{1+M^2}>0$。由三角不等式，球面一致误差小于 $c/2$ 后，$\chi(f_j,\infty)\ge c/2$，所以 $|f_j|$ 也统一有界。于是
$$
 |f_j-g|=\chi(f_j,g)\sqrt{1+|f_j|^2}\sqrt{1+|g|^2}
$$
右边除了趋零的弦距其余因子均统一有界，给普通一致收敛。若 $g$ 可取 $\infty$，第一步的 $c>0$ 就不能在整个紧集上成立；只能改用局部的倒数坐标。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 用一次 Möbius 变换把三个漏值送到 $0,1,\infty$，复合函数因不取 $\infty$ 而成为平面上的整函数，又不取 $0,1$，故由小 Picard 只能常值；逆变换保常值。作为恰漏两个值的例子，$f(z)=1/(e^z-1)$ 在 $2\pi i\mathbb Z$ 有极点，可取 $\infty$；它不取 $0$，也不取 $-1$，后者会迫使 $e^z=0$。任意 $w\notin\{0,-1\}$ 的有限值，则由求 $e^z=1+1/w\ne0$ 得到，所以确实只漏这两个。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 指数函数从不为零，故漏掉的有限值是零。若 $w\ne0$，选一个复对数 $\ell$ 使 $e^\ell=w$，然后取
$$
                   z_k=\frac1{\ell+2\pi i k},\qquad k\in\mathbb Z
$$
（若某个分母为零则去掉该项）。这些原像彼此不同且 $|z_k|\to0$ 当 $|k|\to\infty$，又 $f(z_k)=w$，所以任意穿孔邻域中都会出现无穷次。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 令 $h(z)=z^m f(z)$。所给圆上的 $|h|$ 一致有界。选固定的较大圆 $|z|=r_*<r$，在其与每个较小圆 $|z|=r_j$ 之间应用最大模原理，得到整个穿孔小圆盘内的统一界，所以 $h$ 在零点可去延拓。因 $f=z^{-m}h$，其极点阶数至多 $m$，若 $m=0$ 则只可能可去。若沿指定圆的 $|h|$ 上界趋于零，连续性给 $h(0)=0$，于是 $h(z)/z$ 在零点可去，$f=z^{-(m-1)}(h/z)$，阶数上限降低一。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 有 $f(0)=0$ 时，Schwarz 引理给 $f=zg$，其中 $g=b+cz+O(z^2)$ 仍为 Schur 函数。对这两个系数，条件恰是 $|b|\le1$、$|c|\le1-|b|^2$：当 $|b|<1$ 时 $\phi_b(g)/z$ 的常数项必须为 $c/(1-|b|^2)$，反过来取该常数就能反解；当 $|b|=1$ 时只能有 $g\equiv b$，即 $c=0$。代入题给数据，$c/(1-|b|^2)=1$，尾部被强制为一。唯一解为
$$
                     f(z)=z\,\frac{3/5+z}{1+(3/5)z},
$$
次数二。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** 代入系数并展开，
$$
 g(z)=\frac{b}{d}+\left(\frac{c_2}{d}+\frac{\overline a b^2}{d^2}\right)z+O(z^2).
$$
于是先要 $|b|\le d$。若成立，前两系数可行等价于
$$
                 \left|c_2+\frac{\overline a b^2}{d}\right|
                        \le d-\frac{|b|^2}{d}.
$$
这就是圆心 $-\overline a b^2/d$、半径 $d-|b|^2/d$ 的闭圆盘；$|b|=d$ 时收成一点，超过 $d$ 时连 $b$ 都不可行，因而没有可选的 $c_2$。反向把这个条件下的 $g$ 解按 (48.2) 还原即可。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 若上界为 $M>0$，规约成 Schur 函数后首项为 $2/M$、次项为 $3/M$，必须有 $M\ge2$ 及 $3/M\le1-4/M^2$，即 $(M-4)(M+1)\ge0$。最小 $M=4$；此时归一化首项 $1/2$，Schur 约简的首项是 $(3/4)/(1-1/4)=1$，所以唯一最优为
$$
                       f(z)=4\,\frac{1/2+z}{1+z/2}.
$$
分式是圆盘自同构，故其上确界确为一，放大后确实取得 $4$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 此时 $T_n=e^{i\theta} S_n^{n-1}$，只把 $e_0$ 送到 $e^{i\theta}e_{n-1}$。所以 $T_nT_n^*$ 是最后一个坐标的正交投影，$Q_n$ 的秩为 $n-1$。定理给唯一解，核对 $e^{i\theta}z^{n-1}$ 满足数据即可。也可直接在零点连续除以 $z$：由 Schwarz 引理一步步保持 Schur 性，得到 $f=z^{n-1}g$，其中 $g(0)=e^{i\theta}$。最大模原理使 $g$ 恒等于该常数。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** $Q_2$ 两个对角元为 $3/4,1/2$，非对角元为 $-1/4$，行列式 $5/16>0$，故正定。约简得到条件 $g(0)=2/3$。分别取
$$
   g_1(z)=\frac{2/3+z}{1+(2/3)z},\qquad
   g_2(z)=2/3,\qquad
   f_i(z)=\frac{1/2+zg_i(z)}{1+zg_i(z)/2}.
$$
$f_1$ 由次数一的 $g_1$ 乘 $z$ 再作取值自同构，所以次数二。$|zg_2(z)|=2/3$ 在圆周上，取值自同构将这个紧子圆送在单位盘内部，故 $f_2$ 圆周上没有模一边界值。两者的首项为 $1/2$，一次项均为 $(1-1/4)\cdot(2/3)=1/2$。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 若 $|c|<1$，在 $a$ 用 (49.3) 除掉一阶零点，剩下的值为
$$
     \gamma=g(a)=\frac{(1-|a|^2)d}{1-|c|^2}.
$$
其中导数用 $\phi_c'(c)=1/(1-|c|^2)$、$\phi_a'(a)=1/(1-|a|^2)$。只需 $|\gamma|\le1$：必要性是 Schur 界，充分性可令 $g\equiv\gamma$ 再反解。因此允许的 $d$ 以零为中心，半径 $(1-|c|^2)/(1-|a|^2)$。在圆盘边界 $|\gamma|=1$ 时最大模原理强制 $g\equiv\gamma$，解唯一且是 $f(z)=\phi_c^{-1}(\gamma\phi_a(z))$。若 $|c|=1$，只能 $f\equiv c$、$d=0$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 除以 $z$ 得 $g(0)=1/2$、$g(1/2)=2v$。再用 Schwarz 引理，
$$
                  \left|\frac{2v-1/2}{1-v}\right|\le \frac12 .
$$
等价条件可从 $g=\phi_{1/2}^{-1}(z h(z))$ 反推，其中 $h(1/2)\in[-1,1]$ 取任意实常数。因此 $g(1/2)$ 从 $\phi_{1/2}^{-1}(-1/2)=0$ 到 $\phi_{1/2}^{-1}(1/2)=4/5$，$v\in[0,2/5]$。两端分别迫使 $h=-1,+1$，故各自唯一，解分别为 $z(1/2-z)/(1-z/2)$ 与 $z(1/2+z)/(1+z/2)$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 在 $a$ 连续除以两次 $\delta=\phi_a$。第一次所得仍在 $a$ 为零，因为原函数至少有二阶零；两次后得到 Schur 函数 $g=f/\delta^2$。因此 $g(b)=v/\delta(b)^2$ 的模必须不超过一，反向取这个常数也可行。等号时 $g$ 被强制为模一常数，原函数唯一且 Blaschke 次数二。矩阵相应有两次各减一秩的严格约简，剩余一点的模一值给零矩阵；所以原 $P$ 的秩为二，而总条件数是三。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 稳定的否定证书只需一个主子块。对列 $(0,0)$，有 $K_f(z,0)=1-f(z)$；其原点值是零，在 $b$ 取一次系数则是 $-d$。若 $P\succeq0$，零对角元迫使对应整列为零；等价地，该列与 $(b,1)$ 行列组成的二阶主子式为 $-|d|^2<0$，直接矛盾。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 因
$$
              K_{z^d}(z,w)=\sum_{r=0}^{d-1}z^r\overline w^{\,r},
$$
$P=VV^*$，其中 $V$ 的列是 $1,z,\dots,z^{d-1}$ 的全部给定局部系数。$V$ 的核由次数小于 $d$ 且在各点按指定重数消失的多项式组成，它们正是 $\prod_i(z-a_i)^{m_i}$ 的倍数，故核的维数为 $\max(d-N,0)$。于是 $\operatorname{rank}P=\operatorname{rank}V=\min(d,N)$，包括 $d=0$ 的空和。当 $d<N$，矩阵奇异且唯一解是本来的 $z^d$；当 $d\ge N$，正定数据允许自由尾部，不唯一。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1** $d(a,K)=2$ 且 $|b-a|=1$，故 $\rho=1/2$。所取近似是
$$
       \frac{1}{z-3}+\frac{1}{(z-3)^2}
                     +\frac{1}{(z-3)^3}+\frac{1}{(z-3)^4}.
$$
余项由 (50.3) 不超过 $(1/2)^4/[2(1-1/2)]=1/16$。这四项用到了同一个极点位置，阶数可以不同。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2** 两只闭圆盘互不相交，平面中的外部连通：绕开其中任意一个圆盘时，都可沿它外侧的短路继续前往远处。两盘上的常值函数可分别在互不相交的开邻域全纯定义成零和一，故推论 50.3 给统一的多项式逼近序列。若某个多项式在左闭盘都为零，恒等定理使它在整个复平面为零，因而不可能在右盘恒为一。一致逼近与精确匹配是两件事。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 在 $|z|\le r$ 看整个函数 $G(z)=zp(z)-1$。因 $G(0)=-1$，最大模原理给 $1\le\sup_{|z|=r}|G(z)|\le r\|p-1/z\|_K$。所以误差至少 $1/r$。选零多项式时，$\|1/z\|_K=1/r$，恰取该值。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** 目标极点是 $b=0$、允许极点 $a=1/3$，故
$$
                 \frac1z=\sum_{j\ge0}
                       \frac{(-1/3)^j}{(z-1/3)^{j+1}} .
$$
在单位圆上 $|z-a|\ge1-|a|=2/3$，几何比至多 $1/2$。若 $a=1/2$，则 $|b-a|=d(a,K)=1/2$，不满足严格小于；特别是在最近的 $z=1$ 处，项的比模为一，不能用同一个级数证明一致收敛。从允许极点 $1/2$ 先把 $1/4$ 的核展开：移动距离 $1/4<1/2$。再用 $1/4$ 的核的幂逼近零点的核，这次距离 $1/4<3/4$。第一步得到的是在 $1/2$ 有极点的闭代数，所以幂与第二次的统一极限仍留在其中。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 以任意 $|z|\le r$ 为中心，取半径 $R-r$ 的圆，它仍在已验误差的闭圆盘内。Cauchy 导数估计给
$$
             |f^{(j)}(z)-p^{(j)}(z)|
                           \le\frac{j!\,\varepsilon}{(R-r)^j}.
$$
若要直接控制边界导数，反例可用误差多项式 $\varepsilon(z/R)^m$：它在原盘上一直不超过 $\varepsilon$，但在 $z=R$ 的一阶导数达 $\varepsilon m/R$，没有统一上界。缩小半径不是形式上的装饰。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 将 (51.1) 平移到 $a$，再乘常数 $c$，得到 $\bar\partial\bigl(c/[\pi(z-a)]\bigr)=c\,\delta_a$。若核是两个这类项之和，分布导数为 $c_1\delta_{a_1}+c_2\delta_{a_2}$。用一个只在某个极点附近非零的测试函数即可分开核对两份点质量。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 按 (51.4)，统一误差至多 $(2/\sqrt\pi)M\sqrt{\pi r^2}=2Mr$。若删掉以 $z$ 为中心的圆盘，在该圆心
$$
        \int_{|\zeta-z|<r}\frac{dA(\zeta)}{|z-\zeta|}
                            =\int_0^{2\pi}\int_0^r d\rho\,d\theta=2\pi r .
$$
乘 $M/\pi$ 正好是 $2Mr$。这里取等的是核绝对积分的常数，并不要求某个特定 $F$ 的复相位也同时使三角不等式取等。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** 单位圆上 $\overline z=1/z$，有理表示精确且只在圆内有极点。对任一多项式 $p$，$G(z)=zp(z)-1$ 在闭圆盘全纯邻域中定义，且 $G(0)=-1$。故 $\sup_{|z|=1}|zp(z)-1|\ge1$；圆周上 $|z|=1$，这恰是 $\|p-\overline z\|$。取 $p=0$ 误差为一，所以这是最佳值。有理式允许在洞里放极点，而多项式不允许，因此两种结论相容。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 线段的平面面积为零，故先由定理 51.3 得有理逼近。它的补集连通，或直接说在平面可绕过两个端点连通上下两侧，所以每个这种有理逼近又能由多项式逼近。如果目标为实值，把复多项式 $p$ 换成 $q(z)=(p(z)+\overline{p(\overline z)})/2$；这个多项式有实系数，且对实 $x$ 有 $q(x)=\operatorname{Re}p(x)$，误差不增大。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 两圆周的并仍为零面积紧集；其补集由两个开圆盘与无界外部组成。先用 Hartogs–Rosenthal 得到有理逼近，再用 Runge 把已有极点分别搬到两个指定的内点或搬至无穷远。若不允许某个内圆盘 $D$ 放极点，取其中心 $a$，定义目标在该圆周为 $1/(z-a)$、在另一圆周为零。这是两圆周上的连续函数。任何符合限制的有理函数 $r$ 在 $D$ 和它的边界全纯，故 $(z-a)r(z)-1$ 在闭圆盘全纯邻域中，在中心等于 $-1$。最大模原理给该圆周的误差至少为一（半径为一），因此没有所求限制下的一致逼近。

</div>

## 第五十二章

[返回本章](52_analytic_capacity_and_bounded_removability.md)

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 若 $f(z)=c_1/z+O(z^{-2})$，则
$$
             g(z)=\frac{a c_1}{z-b}+O(z^{-2})
                                    =\frac{a c_1}{z}+O(z^{-2}).
$$
复合保持模不超过一和无穷远趋零；逆变换也保持这些条件。因此容量确切乘 $|a|$。旋转时 $|a|=1$，首系数只变相位，容量不变。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 若 $K=\{z_1,z_2,\ldots\}$，对任意 $\varepsilon>0$ 用圆盘 $B(z_j,\varepsilon 2^{-j-1})$ 覆盖。紧性给出有限子覆盖，其半径总和不超过整个级数的 $\varepsilon/2$。由 (52.2) 得 $\gamma(K)\le\varepsilon/2$，令 $\varepsilon$ 趋零即得。有限集也可按同一方法分配半径。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** $K\subset\overline B_R(0)$，故容量不超过 $R$。在 $|z|>R$ 取 $f(z)=R/z$，在 $|z|<r$ 取 $f(z)=0$。这分别定义在两个互不相接的补集分支上，模均不超过一，无穷远首系数为 $R$，所以 $\gamma(K)=R$。当 $r=R$ 时两个分支仍不相交，正是圆周的补集，原函数仍然合法；这里并没有要求跨圆周延拓。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 写 $\zeta=s e^{i\theta}$。若 $s<|z|$，角平均是 $1/z$，可将 $1/(z-s e^{i\theta})$ 按 $s e^{i\theta}/z$ 展开取常数项。若 $s>|z|$，改按 $z/(s e^{i\theta})$ 展开，所有项的角平均都为零。原积分绝对可积，故可忽略 $s=|z|$ 的单个半径。于是
$$
 H(z)=
 \begin{cases}
   \pi\overline z,& |z|\le R,\\
   \pi R^2/z,& |z|\ge R .
 \end{cases}
$$
两式在边界一致，$z=0$ 由角平均直接得零。全平面的模不超过 $\pi R$；在外部除以 $\pi R$ 就是 $R/z$，容量首系数确为 $R$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** $f$ 在点上直接补成 $f(0)=0$ 后全纯，而 $g=1/z$ 在零点有一阶极点，无法全纯补回。单点的零容量只保证「在这点附近有界」的全纯函数可去；$g$ 恰是这里无界的，不满足该假设。

</div>

## 第五十三章

[返回本章](53_exact_analytic_capacity_on_a_line.md)

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** 用积分先得到
$$
                         e^{H_E(z)}=\frac{z-a}{z-b}.
$$
故 $w=e^{H_E/2}$ 是这个比值的平方根，分支由 $w(\infty)=1$ 且 $\operatorname{Re}w>0$ 决定。由于
$(z-a)/(z-b)=1+(b-a)/z+O(z^{-2})$，
$w=1+(b-a)/(2z)+O(z^{-2})$；于是 $(w-1)/(w+1)$ 的首系数是 $(b-a)/4$，与 (53.2) 一致。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** 由 (53.2)，并集容量为 $\bigl[(b-a)+(d-c)\bigr]/4$。$H_E$ 是两个区间的 Cauchy 积分之和，所以
$$
          e^{H_E(z)/2}=
          \sqrt{\frac{z-a}{z-b}}\sqrt{\frac{z-c}{z-d}},
$$
两个平方根各取对应区间外、在无穷远趋一的分支。改变空隙会改变极值函数的形状，却不会改变它的首系数和容量，因为两段总长度没有变。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 中间三分的第 $n$ 阶段总长度为 $(2/3)^n$，故极限集长度零、容量零，因而可去。第二种构造的第 $n$ 步删去 $2^{n-1}$ 段，总代价为 $2^{n-1}4^{-n}$；每一步之前等长的小区间都比 $4^{-n}$ 长，因剩余总长至少 $1/2$、共有 $2^{n-1}$ 段。最终删去的总长度为 $\sum_{n\ge1}2^{n-1}4^{-n}=1/2$，剩余长度 $1/2$。所以胖 Cantor 集的容量为 $1/8$，非可去，虽也不含区间：留下各分量的长度随步数趋零，任何正长区间最终都会遇到间隙。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** 平移加旋转把任意直线送到实轴。由命题 52.1 容量不变，而线上的一维长度也不变，故照用四分之一总长度公式。在同一直线上的额外三点不改变一维长度，因此该并集容量仍等于那段线段长度的四分之一，不管点恰在线段上还是在线段外。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 由于 $E_j$ 递减且 $|E_1|_1<\infty$，测度从上连续，$|E_j|_1\downarrow|E|_1$。应用 (53.2) 得容量的同样极限。若从 $[0,1]$ 算第零阶段，第 $j$ 阶段包含 $2^j$ 段长 $3^{-j}$ 的闭区间，总长度 $(2/3)^j$，故容量精确为 $\frac14(2/3)^j$，趋到极限集的零容量。

</div>

## 第五十四章

[返回本章](54_entire_function_order_and_canonical_product_growth.md)

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 相邻项的绝对值比为 $|z|/((2n+2)(2n+1))\to0$，所以幂级数的收敛半径是无穷，且定义整函数。对 $|z|=r$，由绝对值三角不等式，
$$
 |C(z)|\le\sum_{n\ge0}\frac{r^n}{(2n)!}=\cosh\sqrt r .
$$
在 $z=-r$ 时，每个级数项都成为非负实数，因此等号成立。于是 $M_C(r)=\cosh\sqrt r$，其对数介于 $\sqrt r-\log2$ 与 $\sqrt r$ 之间。按增长阶定义，所有大于 $1/2$ 的指数都可行，而任何小于 $1/2$ 的指数均无法控制这个下界，故 $\rho(C)=1/2$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 对任意 $s>0$，$\sum_{j\ge1} |2^j|^{-s}=\sum_{j\ge1}2^{-js}<\infty$，所以收敛指数 $\lambda=0$。推论 54.3 可取 $p=0$，给出 $Q(z)=\prod_{j\ge1}(1-z/2^j)$ 为增长阶零的整函数，$Q(0)=1$。它在所有 $2^j$ 上为零，有无穷多个不同零点。非零多项式只有有限个零点，所以 $Q$ 不是多项式。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 逆幂级数成为 $\sum_{j\ge1} j^{-\alpha s}$，由积分判别法，它当且仅当 $\alpha s>1$ 时收敛。故 $\lambda=1/\alpha$，而 $p=\lfloor1/\alpha\rfloor$ 满足 $p+1>1/\alpha$。以此指数正规化，每个紧集上的远端对数级数绝对收敛。再对任意 $1/\alpha<\sigma<p+1$，计数 $n(r)=\lfloor r^{1/\alpha}\rfloor$（$r\ge1$）至多是 $r^\sigma$，故引理 54.2 给乘积的增长阶至多 $1/\alpha$。由于非零零点恰是 $j^\alpha$，定理 54.1 给增长阶至少为 $1/\alpha$，两者相等。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 所有因子 $1-1/(2j)$ 都为正。取对数并用 $\log(1-t)\le-t$ 得
$$
 \log\prod_{j=1}^N(1-\tfrac1{2j})
 \le-\frac12\sum_{j=1}^N\frac1j\longrightarrow-\infty .
$$
所以乘积在 $z=1/2$ 也趋零，尽管这不是指定的零点。加入一阶指数后每个因子为 $E_1(z/j)=(1-z/j)e^{z/j}$；固定紧集上的足够远端对数是 $O(|z|^2/j^2)$，其和绝对一致收敛。有限前端只在指定零点处为零，后段为有限解析函数的指数，永不为零。因此所需乘积在 $z=1/2$ 非零，并具有准确的零点集。这说明正规化目的不是把零点移走，而是消去导致远端对数发散的第一项。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 对 $n\ge1$，Cauchy 系数界给 $|c_n|\le e^{A+B r^\sigma}/r^n$。令 $r=(n/(B\sigma))^{1/\sigma}$，即得
$$
 |c_n|\le e^A\left(\frac{eB\sigma}{n}\right)^{n/\sigma}.
$$
反方向，在 $|z|=r$ 上每个非零次项由 $K(Dr/n^\alpha)^n$ 控制。取 $N=\lceil(2Dr)^{1/\alpha}\rceil$（对大 $r$），当 $n\ge N$ 时该上界至多 $K2^{-n}$。而把 $t\mapsto t(\log(Dr)-\alpha\log t)$ 在 $t>0$ 上最大化，一阶导数在 $t=e^{-1}(Dr)^{1/\alpha}$ 为零，二阶导数为 $-\alpha/t<0$，故全域最大值为 $\alpha e^{-1}(Dr)^{1/\alpha}$。于是其余至多 $N$ 项各自不超过 $K\exp(\alpha e^{-1}(Dr)^{1/\alpha})$。加上常数项和几何尾部，
$$
 M_f(r)\le |c_0|+KN\exp(\alpha e^{-1}(Dr)^{1/\alpha})+2K .
$$
取对数并吸收 $\log(1+N)=O(\log(1+r))$，就得 $\log^+M_f(r)\le C(1+r)^{1/\alpha}$。这个证明也显示系数条件本身就足以使级数在每个紧集上绝对收敛。

</div>

## 第五十五章

[返回本章](55_hadamard_factorization_and_avoiding_zero_circles.md)

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 无零点使 Hadamard 分解中的原点幂与正规乘积都为一，所以 $f=e^L$，其中 $L$ 为有限次多项式。若 $L$ 为常数，$f$ 是非零常函数，阶为零。若 $L$ 的次数为 $k\ge1$、首项系数为 $a_k\ne0$，则 $\operatorname{Re}L(z)\le C(1+|z|^k)$，所以 $\rho(f)\le k$。选固定角度 $\theta$ 使 $a_ke^{ik\theta}=|a_k|$，在 $z=re^{i\theta}$ 上有 $\log|f(z)|=|a_k|r^k+O(r^{k-1}+1)$。由增长定义，任何小于 $k$ 的指数不能控制此下界，所以 $\rho(f)=k$。无零点且有限正阶的情形只能有正整数阶。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 同零点同重数使商 $h=f/g$ 延拓为整函数且不为零。由推论 55.4，$h=e^{A z+B}$。在所给点 $z_0$ 有 $h(z_0)=1$，又
$$
 h'(z_0)=\frac{f'(z_0)g(z_0)-f(z_0)g'(z_0)}{g(z_0)^2}=0 .
$$
但 $h'=Ah$，所以 $A=0$。常数商在 $z_0$ 等于一，因此处处等于一，得 $f=g$。即使无法从 $h(z_0)=1$ 唯一确定 $B$ 的整对数分支，指数本身已确定。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** 对任意 $w\in\mathbb C$，有 $C(w^2)=\cos w$，由两边幂级数直接核对。复余弦的零点满足 $e^{2iw}=-1$；取模便有 $\operatorname{Im}w=0$，再得 $w=(k+\tfrac12)\pi$，$k\in\mathbb Z$。平方后两两正负重复，$C$ 的不同零点是 $a_j=\pi^2(j+\tfrac12)^2$、$j=0,1,\ldots$。这些零点都简单：在 $a_j$ 邻域取不经过零的解析平方根，导数为 $-\sin(\sqrt z)/(2\sqrt z)$，其值在 $a_j$ 非零。$C(0)=1$，第五十四章习题 54.1 又给 $C$ 的增长阶为 $1/2$。于是本章定理可取零阶正规因子，指数只为常数，并由 $z=0$ 处确定其指数值为一。因此
$$
 C(z)=\prod_{j=0}^{\infty}
       \left(1-\frac{z}{\pi^2(j+\tfrac12)^2}\right).
$$
分母倒数的绝对和有限，所以该乘积对任意固定紧集一致收敛。这里左边始终是整个复平面上的幂级数，而不是选择了某个全平面的平方根分支。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 由 $\rho(f)<1$，Hadamard 分解取 $p=0$。指数多项式次数至多零，为常数；所有正规因子又只有有限项，且每个 $E_0(z/a)$ 都是一次多项式，加上原点幂后得到非零多项式（无零点时是非零常数）。如果允许阶等于一，$e^z(z-1)$ 就是反例：它只有一个简单零点而不是多项式，最大模的上界由 $e^r(r+1)$ 给出，在正实轴的增长又证明其阶恰为一。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 反设 $f$ 非常数。固定 $z_0\in\mathbb C$，取 $F(z)=f(z)-f(z_0)$，则 $F$ 不恒为零。由 $M_F(r)\le M_f(r)+|f(z_0)|$，增添常数不提高所得正幂增长上界，故 $\rho(F)\le\rho(f)<1$。周期关系使 $z_0+k\tau$（$k\in\mathbb Z$）全为 $F$ 的零点。因为 $\tau\ne0$，这些点互不相同。对整数 $k$ 从 $1$ 取至 $\lfloor(r-|z_0|)/|\tau|\rfloor$，相应点都在半径 $r$ 内，至多一个为原点。故非零零点计数 $n_F(r)$ 对大 $r$ 至少为 $c r$，其中 $c>0$。定理 54.1 给 $\rho(F)\ge1$，矛盾。因此 $f$ 必为常数。

</div>

## 第五十六章

[返回本章](56_phragmen_lindelof_sectors_and_vertical_growth.md)

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** 在 $z=re^{i\theta}$ 有 $|e^{z^k}|=e^{r^k\cos(k\theta)}$。两条边界满足 $\theta=\pm\pi/(2k)$，故模恰为一；正实轴 $\theta=0$ 上模则为 $e^{r^k}$，没有统一界。扇形内确有 $|f(z)|\le e^{|z|^k}$，但对应增长指数是 $k=\pi/\alpha$，恰好达到临界值。任何更小的指数都无法控制正实轴的增长。因此这给出定理 56.1 若允许等号就会失败的例子，并不违背原有的严格条件。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 对 $b\in\mathbb R$，$|e^{ib(x+iy)}|=e^{-by}$，在实轴恒等于一。在半径 $r$ 的圆上最大模恰为 $e^{|b|r}$：选 $y=-r$ 或 $y=r$，视 $b$ 的正负而定。故最小非负指数型是 $|b|$（若 $b=0$ 即为零）。沿使 $-by=|b||y|$ 的虚轴方向，定理 56.3 的界精确取等。因此任何小于 $|b|$ 的系数无法给这个函数在两个半平面上的统一界。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** 取
$$
 F(z)=\exp\bigl((1-z)\log M_0+z\log M_1\bigr).
$$
这是整函数，且 $\log M_0,\log M_1$ 都是实数。在实部为 $x$ 的直线上，模恒为 $M_0^{1-x}M_1^x$，不依赖虚部。因此它在闭条带上连续有界，两条边界上的模分别为指定的 $M_0,M_1$，内部又处处达到几何平均界。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** 若 $f$ 不恒为零，任意内圆上的 $M(r)>0$；否则圆周全为零点，由恒等定理得 $f\equiv0$。在任意 $r_0\le r_a<r_b\le r_1$ 的闭子圆环上，令
$$
 H(w)=f\!\left(\exp\bigl((1-w)\log r_a+w\log r_b\bigr)\right).
$$
对实部在 $[0,1]$ 的 $w$，指数的模介于 $r_a$ 与 $r_b$，而虚部只造成角度变化，故 $H$ 有界，并连续延到两侧边界。三线定理给
$$
 M(r_a^{1-x}r_b^x)\le M(r_a)^{1-x} M(r_b)^x,\qquad 0<x<1,
$$
因为在固定实部时随 $w$ 的虚部可遍历所对应圆周上的每个点。取对数就是所求凸性。若 $f\equiv0$，则所有 $M(r)=0$，乘法形式的估计仍平凡成立；其对数恒为 $-\infty$ 而不是通常意义的实值凸函数。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** 对任意实数 $x$ 和半径 $R>0$，在圆周 $|z-x|=R$ 上有 $|\operatorname{Im}z|\le R$。由定理 56.3，模上界为 $M e^{AR}$；再由 Cauchy 导数估计，
$$
 |f^{(n)}(x)|\le n! M\,e^{AR}R^{-n}.
$$
其中 $A>0$ 时右端在 $R=n/A$ 取得最小的正半径选择，故得 $n! M(eA/n)^n$，此界不依赖实点 $x$。若 $A=0$，定理 56.3 直接给出整个复平面上的统一界 $M$，Liouville 定理便知 $f$ 为常数。

</div>

## 第五十七章

[返回本章](57_paley_wiener_fourier_support_and_sampling.md)

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1** 从常频谱 $\pi/A$ 乘区间指标函数做逆变换，
$$
 \frac1{2\pi}\int_{-A}^A e^{iz\xi}\frac{\pi}{A}\,d\xi
   =\frac{\sin(Az)}{Az}.
$$
积分在 $z=0$ 处为一。由 $L^2$ 逆变换唯一性，实轴 Fourier 变换是 $(\pi/A)1_{[-A,A]}$。于是
$$
 \|F\|_2^2=\frac1{2\pi}\,\frac{\pi^2}{A^2}\,2A
          =\frac{\pi}{A}.
$$
除原点外，$F(k\pi/A)=\sin(k\pi)/(k\pi)=0$，原点为一。这与定理 57.3 的范数公式直接相合。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**57.2** 点值泛函 $F\mapsto F(w)$ 的再生核是 $K_w$，所以其范数为 $\|K_w\|_2$。直接积分给
$$
 \|K_w\|_2^2
 =\frac1{2\pi}\int_{-A}^A e^{-2y\xi}\,d\xi
 =
 \begin{cases}
 \frac{\sinh(2Ay)}{2\pi y},&y\ne0,\\
 A/\pi,&y=0 .
 \end{cases}
$$
右边非负且只与虚部有关。用 $F=K_w/\|K_w\|_2$ 作为单位范数函数，有 $F(w)=\|K_w\|_2$，说明范数界达到。随 $y\to0$，$\sinh(2Ay)/y\to2A$，所以点值泛函的范数趋于 $\sqrt{A/\pi}$。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3** 实轴上的调制 $e^{ibx}$ 在 Fourier 变量上给出 $\widehat G(\xi)=\widehat F(\xi-b)$。题 57.1 已求出 $\widehat F$ 在整个 $[-A,A]$ 上为同一非零常数，故 $\widehat G$ 的本质支集恰是 $[b-A,b+A]$。这个区间包含在 $[-(A+|b|),A+|b|]$ 内，所以定理 57.2 保证指数型至多 $A+|b|$，或由乘积的指数界直接得到这一点。反过来，若有更小的非负指数型 $B<A+|b|$，定理 57.2 就强迫频谱在 $[-B,B]$ 外为零。但 $[b-A,b+A]$ 有一段正长度在该区间外，而那里频谱非零，矛盾。因此最小指数型恰为 $A+|b|$。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4** 令 $c=\pi/\Delta<A$，选 $B=(A-c)/2>0$，取
$$
 G(z)=\sin(cz)\frac{\sin(Bz)}{Bz}.
$$
第二因子的原点为可去奇点，故 $G$ 为整函数，其指数型至多 $c+B<A$（第一因子是两个指数的线性组合，第二因子的有限频谱已知）。在实轴上第一因子有界，第二因子平方可积，所以 $G$ 平方可积；由定理 57.2 可知 $G\in\mathrm{PW}_A$。它并不恒零，如 $G'(0)=c$。而每个 $k\Delta$ 处第一因子为 $\sin(k\pi)=0$，故其所有样值同零函数相同。这说明放宽采样间距后，不能只靠这些样值在整个 $\mathrm{PW}_A$ 中唯一恢复。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**57.5** 令 $A'=\pi/\Delta>A$。原来的频带 $[-A,A]$ 是更大频带 $[-A',A']$ 的子集，因此同一个 $F$ 自动也属于 $\mathrm{PW}_{A'}$，实轴 $L^2$ 范数没有变化。应用定理 57.3 于 $A'$，便有
$$
 \|F\|_2^2=\frac{\pi}{A'}\sum_k|F(k\pi/A')|^2
          =\Delta\sum_k|F(k\Delta)|^2
$$
以及
$$
 F(z)=\sum_{k\in\mathbb Z}F(k\Delta)
      \frac{\sin(A'(z-k\Delta))}{A'(z-k\Delta)} .
$$
按该定理收敛于实轴 $L^2$、实轴一致范数与复平面每个紧集的一致范数。扩大频带只是容纳较密网格对应的正交基，原函数在额外频率区间上的实际频谱仍为零。

</div>

## 第五十八章

[返回本章](58_elliptic_lattices_and_weierstrass_differential_equation.md)

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1** 取一闭基本平行四边形 $Q$。整函数在紧集 $Q$ 上连续，故 $|f|$ 有有限上界 $M$。任意复数 $z$ 都可通过某个格向量平移到 $Q$ 中；由双周期性 $|f(z)|\le M$，所以整函数在全平面有界。Liouville 定理给 $f$ 为常数。

若椭圆函数在基本胞内有且只有一个简单极点 $p$，可以平移基本胞使边界不经过它。其留数 $\operatorname{Res}_p f\ne0$，而双周期性使基本胞边界的两组反向对边积分两两抵消，故由留数定理必须有
$$
 0=\frac1{2\pi i}\int_{\partial Q}f(z)\,dz
  =\operatorname{Res}_p f\ne0.
$$
矛盾说明一个单极点的非零留数无法独立存在于周期胞内。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2** 根据定理 58.3 后面的缩放公式，
$$
 \wp_{2\Lambda}(2z)=\frac14\wp_\Lambda(z),\qquad
 g_2(2\Lambda)=\frac1{16}g_2(\Lambda),\qquad
 g_3(2\Lambda)=\frac1{64}g_3(\Lambda).
$$
对第一式求导时应记得左边还有变量缩放二，故 $\wp_{2\Lambda}'(2z)=\wp_\Lambda'(z)/8$。在新格三次微分方程中，导数平方具有因子 $1/64$；立方项的因子是 $(1/4)^3=1/64$；线性项的不变量因子与函数值因子相乘为 $(1/16)(1/4)=1/64$；末项 $g_3$ 的因子也为 $1/64$。四项一致，符合原来的解析恒等式。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**58.3** 方格乘以 $i$ 后仍然是同一格，按 $g_3$ 的绝对收敛定义可以重新编号，得到
$$
 g_3=140\sum_{\omega\in\Lambda\setminus\{0\}}\omega^{-6}
    =140\sum_{\eta\in\Lambda\setminus\{0\}}(i\eta)^{-6}
    =-g_3.
$$
所以 $g_3=0$。定理 58.4 给 $g_2^3-27g_3^2\ne0$，故 $g_2\ne0$。三次式成为
$$
 4x^3-g_2x=x(4x^2-g_2),
$$
其三个互异根的集合为 $\{0,\sqrt{g_2}/2,-\sqrt{g_2}/2\}$。平方根可以任意选一个分支的值，因为正负两个值均出现在根集合中。非退化性保证它们都不会与零根或彼此重合。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**58.4** 对 $a=\wp(z)$，椭圆函数 $\wp-a$ 在一个基本胞中只有一个二阶极点，所以零点总数按重数为二。因为 $\wp$ 偶，$z$ 与 $-z$ 都是零点。如果 $2z\notin\Lambda$，二者属于不同格类，已消耗全部的零点重数，所以任何 $w$ 都必须属于其中一个格类，且这两处均为简单零点。

若 $2z\in\Lambda$ 且 $z$ 不是格点，则 $-z\equiv z$，结合 $\wp'$ 的奇性与周期性得 $\wp'(z)=0$。因此 $\wp-a$ 在该格类至少二重；零点重数总数恰为二，故它在那里恰为二重，而不可能另有其他格类的零点。这时两个一般情况下不同的取值点已合并为一个二重位置。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**58.5** 将题给展开式逐项求两次导数，
$$
 \wp''(z)=6z^{-4}+2a+12bz^2+30cz^4+O(z^6).
$$
平方展开给
$$
 6\wp(z)^2-\frac{g_2}{2}
 =6z^{-4}+12a-\frac{g_2}{2}
     +12bz^2+(12c+6a^2)z^4+O(z^6).
$$
比较常数项，$2a=12a-g_2/2$，所以 $a=g_2/20$。比较 $z^4$ 项，$30c=12c+6a^2$，得 $c=a^2/3=g_2^2/1200$。在 $z^2$ 项上等式两侧自动相等，所以二阶微分方程本身并未通过这一次比较确定 $b$；一阶三次微分方程及格 Laurent 展开另行给出 $b=g_3/28$。

</div>

## 第五十九章

[返回本章](59_weierstrass_zeta_sigma_and_elliptic_function_field.md)

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**59.1** 方格满足 $i\Lambda=\Lambda$。在 zeta 的正规收敛级数中令 $\omega=i\xi$，首项为 $1/(iz)=-i/z$，其余三个分量依次满足
$$
 \frac1{iz-i\xi}+\frac1{i\xi}+\frac{iz}{(i\xi)^2}
 =-i\left(\frac1{z-\xi}+\frac1\xi+\frac z{\xi^2}\right).
$$
所以 $\zeta(iz)=-i\zeta(z)$。用基本周期增量定义，
$$
 \eta_2=\zeta(i(z+1))-\zeta(iz)=-i\eta_1.
$$
Legendre 关系在完整周期 $1,i$ 下是 $i\eta_1-\eta_2=2\pi i$。代入得 $2i\eta_1=2\pi i$，故 $\eta_1=\pi$、$\eta_2=-i\pi$。这也再次说明准周期常数与完整周期/半周期记号的规范直接有关。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**59.2** 在两个周期基元的平移下，分子负号因子成对相消，分母也有两个负号。分子与分母的指数乘子均为 $\exp(\eta_j(2z+\omega_j))$，故比例是双周期的。因 $a\notin\tfrac12\Lambda$，$a$ 与 $-a$ 的格类互异且非零；sigma 的全部简单零点为格点，所以分子在这两个格类各提供一个简单零点，分母在零格类提供二阶极点。另一方面 $\wp(z)-\wp(a)$ 具有恰相同的零极点除子（利用定理 58.4 及次数计数）。故二者相差一个非零常数。比较 $z=0$ 附近的领先项，
$$
 \frac{\sigma(z-a)\sigma(z+a)}{\sigma(z)^2}
 \sim\frac{\sigma(-a)\sigma(a)}{z^2}
 =-\frac{\sigma(a)^2}{z^2},\qquad
 \wp(z)-\wp(a)\sim z^{-2}.
$$
因此
$$
 \frac{\sigma(z-a)\sigma(z+a)}{\sigma(z)^2}
 =-\sigma(a)^2\bigl(\wp(z)-\wp(a)\bigr).
$$
这是一条不依赖任意额外比例因子的恒等式。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3** 第一种零点和与极点和之差为 $(1+i)/4$，不属于 $\mathbb Z+i\mathbb Z$，故违反定理 59.3 的必要条件，不存在这样的椭圆函数。第二种零点和为 $1/4+3/4=1$，而极点和仍为零，二者之差在格中，所以存在。可将第二个零点代表改为 $-1/4$（与 $3/4$ 相差一个周期），这样两组代表的和均为零。按定理构造
$$
 f(z)=\frac{\sigma(z-1/4)\sigma(z+1/4)}{\sigma(z)^2}.
$$
它确实是在指定格类各有简单零点并在零格类有二阶极点的椭圆函数。这里关键不是复数代表的和必须原封不动地相等，而是两组和在模格意义下相同。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**59.4** 令 $x=\wp(z)$。倍角公式给
$$
 \wp(2z)=-2x+\frac14\frac{\wp''(z)^2}{\wp'(z)^2}.
$$
由定理 58.3，$\wp''(z)=6x^2-g_2/2$、$\wp'(z)^2=4x^3-g_2x-g_3$，于是
$$
 \wp(2z)=-2x+
          \frac{(6x^2-g_2/2)^2}{4(4x^3-g_2x-g_3)}.
$$
这明确表达为 $x=\wp(z)$ 的有理函数，其系数只依赖格不变量。该推导先在 $\wp'(z)\ne0$ 的点成立；特殊分支值的情形则应按亚纯延拓理解，而不能直接把分母零的表达式当成普通有限数值。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**59.5** 由 $\wp$ 的偶性，
$$
 \wp(-z+a)+\wp(-z-a)=\wp(z-a)+\wp(z+a),
$$
故该函数为偶椭圆函数，定理 59.5 已说明它是 $\wp(z)$ 的有理函数。为了明确表达式，令 $x=\wp(z)$、$y=\wp'(z)$、$u=\wp(a)$、$v=\wp'(a)$，并记 $F(x)=4x^3-g_2x-g_3$。分别用加法公式及 $\wp(-a)=u$、$\wp'(-a)=-v$，有
$$
 \begin{aligned}
 \wp(z+a)+\wp(z-a)
 &=-2(x+u)+\frac{(y-v)^2+(y+v)^2}{4(x-u)^2}\\
 &=-2(x+u)+\frac{F(x)+F(u)}{2(x-u)^2}.
 \end{aligned}
$$
最后一步利用 $y^2=F(x)$、$v^2=F(u)$。系数仅含固定点的值 $u$ 与格不变量，得到所需有理表达式。其在特殊点处的行为由亚纯恒等式确定。

</div>

## 第六十章

[返回本章](60_jacobi_theta_quasiperiodicity_zeros_and_poisson.md)

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1** 设 $n\ge0$，在奇级数中把该项和编号 $-n-1$ 的项配对，两者的 $(n+1/2)^2$ 相同，而 $(-1)^{-n-1}=-(-1)^n$，指数中对 $z$ 的线性项则互为相反数。因此配对和为
$$
 -i(-1)^n e^{\pi i(n+1/2)^2\tau}
   \bigl(e^{2\pi i(n+1/2)z}-e^{-2\pi i(n+1/2)z}\bigr)
 =2(-1)^n e^{\pi i(n+1/2)^2\tau}\sin((2n+1)\pi z).
$$
求和即得正弦表示。原双边级数按 $\tau$ 求导每项乘以 $\pi i(n+1/2)^2$；按 $z$ 求两次导数则乘以 $-4\pi^2(n+1/2)^2$。因为 $(-4\pi^2)/(4\pi i)=\pi i$，所以系数恰为 $1/(4\pi i)$。由正规收敛，所有这些逐项操作均合法。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**60.2** 对 $\Theta$，先平移一再平移 $\tau$ 有
$$
 \Theta(z+1+\tau,\tau)
 =e^{-\pi i\tau-2\pi i(z+1)}\Theta(z+1,\tau)
 =e^{-\pi i\tau-2\pi iz}\Theta(z,\tau).
$$
若先平移 $\tau$ 再平移一，第二步的乘子为一，得到同一个结果。对奇 theta，先平移一使原函数变号；再平移 $\tau$ 时乘 $-e^{-\pi i\tau-2\pi i(z+1)}$，两个负号相消，故
$$
 \vartheta(z+1+\tau,\tau)
 =e^{-\pi i\tau-2\pi iz}\vartheta(z,\tau).
$$
若交换顺序，先产生负指数乘子，再乘以 $-1$，也得到同样的结果。相容性来自 $e^{-2\pi i}=1$，即两个平移公式的交换没有留下新的乘数。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3** 第 60.3 节用对数导数的辐角积分证明，两种 theta 函数对不含边界零点的基本胞都恰有一个零点，且按重数计。奇性给 $\vartheta(0,\tau)=0$，于是零格类已消耗该唯一零点；如果 $\vartheta_z(0,\tau)=0$，它将至少为二重零点，与总数一矛盾。因此 $\vartheta_z(0,\tau)\ne0$。同理，$\Theta$ 在 $(1+\tau)/2$ 的已验证零点占据其唯一零点类，故 $\Theta_z((1+\tau)/2,\tau)\ne0$。真正发挥作用的是围道内零点的带重数计数等式
$$
 \frac1{2\pi i}\int_{\partial Q}\frac{U'(z)}{U(z)}\,dz=1,
$$
而非仅仅比较两个函数的奇偶性。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**60.4** 对定理 60.4 取 $z=0$、$\tau=it$，有 $\sqrt{-i\tau}=\sqrt t$ 且 $\Theta(0,it)=S(t)$，所以
$$
 S(1/t)=\sqrt t\,S(t),\qquad S(t)=t^{-1/2} S(1/t).
$$
当 $t=1$ 时，这只给出恒等式 $S(1)=S(1)$，并未提供其特殊数值。若 $t\downarrow0$，则 $1/t\to\infty$；因为
$$
 0\le S(1/t)-1=2\sum_{n\ge1}e^{-\pi n^2/t}
 \le2\sum_{n\ge1}e^{-\pi n/t}
 =\frac{2e^{-\pi/t}}{1-e^{-\pi/t}},
$$
上界趋零，所以 $S(1/t)\to1$。由变换关系得 $\lim_{t\downarrow0}\sqrt t\,S(t)=1$。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5** 对偶 theta，参数增加一使第 $n$ 项多出 $e^{\pi i n^2}=(-1)^n$，因为 $n^2-n$ 为偶整数；而把 $z$ 平移 $1/2$ 恰好也多出 $e^{\pi in}=(-1)^n$。故 $\Theta(z,\tau+1)=\Theta(z+1/2,\tau)$。对于奇 theta，每项的额外因子为
$$
 e^{\pi i(n+1/2)^2}=e^{\pi i n(n+1)}e^{\pi i/4}
                  =e^{\pi i/4},
$$
因为相邻整数之积为偶整数，所以它与 $n$ 无关，整个级数统一多出此乘子。这证明 $\vartheta(z,\tau+1)=e^{\pi i/4}\vartheta(z,\tau)$。以上两式都是直接逐项比较同一整数指标所得，不需要 Fourier 变换。周期交换把 $\tau$ 改为 $-1/\tau$，会改变高斯系数的整个尺度结构，不能同样用一个逐项相位修正得来，因此第 60.4 节使用高斯 Fourier 变换与 Poisson 求和。

</div>

## 第六十一章

[返回本章](61_theta_products_sigma_and_elliptic_fourier_expansions.md)

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1** 将 $u$ 替换为 $Qu$，第一类乘积的索引由 $n$ 变为 $n+1$，第二类变为 $n-1$。由于乘积的尾部绝对趋于一，可以直接取出相应首项：
$$
 \begin{aligned}
 A(Qu)
 &=(Qu-1)\prod_{n=2}^\infty(1-Q^nu)
          (1-1/u)\prod_{n=1}^\infty(1-Q^n/u)\\
 &=-(1-1/u)\prod_{n=1}^\infty(1-Q^nu)(1-Q^n/u).
 \end{aligned}
$$
利用 $1-1/u=(u-1)/u$ 得 $A(Qu)=-A(u)/u$。因平移 $\tau$ 后 $u'=e^{2\pi i(z+\tau)}=Qu$，并且 $e^{\pi i(z+\tau)}=e^{\pi iz}e^{\pi i\tau}$，所以
$$
 P(z+\tau)=\frac{A(Qu)}{2i e^{\pi i(z+\tau)}}
   =-e^{-\pi i\tau-2\pi iz}P(z).
$$
在乘积零点处可由恒等式延拓，无需除以零因子。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2** 用 $\vartheta(z+1)=-\vartheta(z)$，给
$$
 \sigma(z+1)=-e^{(\eta_1/2)((z+1)^2-z^2)}\sigma(z)
            =-e^{\eta_1(z+1/2)}\sigma(z).
$$
对于 $\tau$ 的平移，乘子为
$$
 -\exp\left(\eta_1\tau z+\tfrac12\eta_1\tau^2
                -\pi i\tau-2\pi iz\right).
$$
Legendre 关系 $\eta_2=\eta_1\tau-2\pi i$ 给指数中 $z$ 的系数为 $\eta_2$，常数为 $(\eta_2\tau)/2$，所以
$$
 \sigma(z+\tau)=-e^{\eta_2(z+\tau/2)}\sigma(z).
$$
这与第 59.2 节的两条准周期关系完全相同。若省略 $\exp(\eta_1z^2/2)$，则奇 theta 在第一方向仅改变符号，不具有 sigma 所需的完整指数乘子；指数因子正补上两种准周期结构的差异。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**61.3** 方格 $\tau=i$ 给 $Q=e^{-2\pi}$、$\eta_1=\pi$（习题 59.1 已从旋转对称性与 Legendre 关系推导）。由定理 61.4，
$$
 \pi=\frac{\pi^2}{3}
       -8\pi^2\sum_{n\ge1}\frac{n e^{-2\pi n}}{1-e^{-2\pi n}} .
$$
所以所求级数的精确值为
$$
 \frac{\pi^2/3-\pi}{8\pi^2}
 =\frac1{24}-\frac1{8\pi}.
$$
该和为正（$\pi>3$），也符合每个级数项为正的事实。这个结果利用的是解析恒等式及格的额外旋转对称性，精确求和无需截取数千项做近似计算。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**61.4** 此处 $|Q|=e^{-2\pi t}$。由 $|\operatorname{Im}z|\le t/2$，对于每个 $n\ge1$，
$$
 |\sin(2\pi nz)|,\ |\cos(2\pi nz)|
 \le e^{2\pi n|\operatorname{Im}z|}\le e^{\pi nt}.
$$
又 $|1-Q^n|\ge1-e^{-2\pi t}$，故
$$
 \left|\frac{Q^n}{1-Q^n}\sin(2\pi nz)\right|
 \le\frac{e^{-\pi nt}}{1-e^{-2\pi t}} .
$$
因此 zeta 的 Fourier 尾和可用几何级数界定（再乘常数 $4\pi$）；从第 $N+1$ 项起的总上界为
$$
 \frac{4\pi e^{-\pi(N+1)t}}
      {(1-e^{-2\pi t})(1-e^{-\pi t})}.
$$
$\wp$ 的相应余弦级数每项多了因子 $n$（外部常数为 $8\pi^2$），因此需控制 $\sum_{n>N}n e^{-\pi nt}$。该带内的 Fourier 和收敛性是统一的，但显式余切或余割平方部分在整数点仍有极点，不能把 Fourier 尾和的上界误认为整个函数在所有点有界。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5** 固定点 $1/2$ 属于避开整数的紧集。应用命题 61.5，在该点 $\csc^2(\pi/2)=1$、$\cot(\pi/2)=0$，所以
$$
 \lim_{t\to\infty}\wp_{\Lambda_{it}}(1/2)
 =-\frac{\pi^2}3+\pi^2=\frac{2\pi^2}3,
 \qquad
 \lim_{t\to\infty}\zeta_{\Lambda_{it}}(1/2)=\frac{\pi^2}6.
$$
第二个半周期 $it/2$ 随 $t\to\infty$ 无界增长，并没有停留在某个固定紧集。命题 61.5 的一致收敛结论仅对事先固定的避整数紧集成立，因此不能直接在那个移动点代入。要计算其他半周期，可另利用 theta 或 Fourier 级数在随参数变化的带中的估计；例如其中正弦、余弦的增长也随 $t$ 改变，须重新与 $Q$ 次幂的衰减比较。

</div>

## 第六十二章

[返回本章](62_modular_lattice_equivalence_and_fundamental_domain.md)

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**62.1** 直接代入给
$$
 \gamma\tau=\frac{2i}{1+2i}
             =\frac{4+2i}{5}.
$$
其虚部为 $2/5$。而 $\operatorname{Im}\tau=2$、$|c\tau+d|^2=|1+2i|^2=5$，故命题 62.1 给的虚部为 $2/5$，与直接有理化分母的结果一致。注意该变换不只是复数的旋转或平移，而是格换基后再进行归一化所得的新参数。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**62.2** 初始参数为 $(7+i)/4$。先减二，得到 $(-1+i)/4$，虚部仍为 $1/4$，实部已进入 $[-1/2,1/2]$，但模为 $\sqrt2/4<1$。取反倒数，
$$
 -\frac1{(-1+i)/4}=2+2i.
$$
由虚部公式，虚部从 $1/4$ 增至 $(1/4)/((1+1)/16)=2$。再减二得到 $2i$，虚部保持二、实部为零、模为二，所以位于 $\mathcal F^\circ$。全部步骤都是 $SL_2(\mathbb Z)$ 的作用，因此所得代表与初始格相似。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**62.3** 两点的虚部均为二，且其模平方为 $1/4+4>1$，实部分别为 $-1/2$ 与 $1/2$，所以都在闭基本域内。又 $\tau'=\tau+1$，对应矩阵
$$
 \gamma=\begin{pmatrix}1&1\\0&1\end{pmatrix}\in SL_2(\mathbb Z),
$$
故由命题 62.1 它们代表相似格（在这个平移例子中归一格甚至相同）。两个点都处于基本域竖直边界而非严格内部，因而不满足定理 62.2 的内部唯一性前提。闭基本域代表的边界重复确实存在。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**62.4** 变换 $\tau\mapsto-1/\tau$ 固定 $i$，所以权变换给 $f(i)=i^k f(i)$。若 $i^k\ne1$，必有 $f(i)=0$。同理 $\tau\mapsto-1/(\tau+1)$ 固定 $\rho$，所以 $f(\rho)=(\rho+1)^k f(\rho)$，若因子不为一必为零。因为 $\rho+1=e^{\pi i/3}$，可分别计算：

- $k=4$ 时，$i^4=1$、$(\rho+1)^4=e^{4\pi i/3}\ne1$，故强制 $f(\rho)=0$，但 $f(i)$ 不由此强制为零。
- $k=6$ 时，$i^6=-1$、$(\rho+1)^6=1$，故强制 $f(i)=0$，但 $f(\rho)$ 不由此强制为零。
- $k=12$ 时，两个因子都为一，因此这两条固定点关系不强制任何一处取零。

这些只确定由固定点对称性强制的零点位置，并不排除特定模函数还拥有其他零点。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**62.5** 因为 $g_2=60G_4$、$g_3=140G_6$，其模权分别为四与六，所以
$$
 g_2(\gamma\tau)^3=(c\tau+d)^{12}g_2(\tau)^3,\qquad
 g_3(\gamma\tau)^2=(c\tau+d)^{12}g_3(\tau)^2 .
$$
两式相减（第二项乘以二十七），就得 $D(\gamma\tau)=(c\tau+d)^{12}D(\tau)$。故
$$
 j(\gamma\tau)=1728\frac{(c\tau+d)^{12}g_2(\tau)^3}
                            {(c\tau+d)^{12}D(\tau)}=j(\tau).
$$
因为 $\operatorname{Im}\tau>0$，若 $c\ne0$ 则 $c\tau+d$ 的虚部不为零；若 $c=0$ 则 $d=\pm1$，所以换基因子始终非零。此外定理 58.4 已证明任何非退化周期格的判别式 $D$ 非零，所以比函数在上半平面处处定义且全纯。

</div>

## 第六十三章

[返回本章](63_eisenstein_fourier_series_and_complete_j_invariant.md)

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**63.1** 左端在原点附近展开每对 $m$ 与 $-m$ 的项，得到二次项为 $6z^2/m^4$、四次项为 $10z^4/m^6$。因此命题 63.1 左端的相应系数为 $6\zeta(4)$、$10\zeta(6)$。右端用 $\sin u=u-u^3/6+u^5/120-u^7/5040+O(u^9)$ 得
$$
 \pi^2\csc^2(\pi z)=z^{-2}+\frac{\pi^2}{3}
            +\frac{\pi^4}{15}z^2+\frac{2\pi^6}{189}z^4+O(z^6).
$$
故 $\zeta(4)=\pi^4/90$、$\zeta(6)=\pi^6/945$。于是归一化系数分别为
$$
 \frac{(2\pi i)^4}{3!\,\zeta(4)}=240,\qquad
 \frac{(2\pi i)^6}{5!\,\zeta(6)}=-504.
$$
六次方的负号来自 $i^6=-1$，所以 $E_6$ 的非恒定系数所带的符号与 $E_4$ 不同。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**63.2** 正整数一只有除数一，二与三均为素数，因此
$$
 \begin{array}{c|ccc}
 N&1&2&3\\\hline
 \sigma_3(N)&1&1+2^3=9&1+3^3=28\\
 \sigma_5(N)&1&1+2^5=33&1+3^5=244
 \end{array}
$$
由定理 63.2 分别乘上 $240$ 和 $-504$，得到
$$
 \begin{aligned}
 E_4&=1+240q+2160q^2+6720q^3+O(q^4),\\
 E_6&=1-504q-16632q^2-122976q^3+O(q^4).
 \end{aligned}
$$
这与原二维格点和形成对照：Fourier 系数只需要枚举相应正整数的约数。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**63.3** 立方与平方展开至二次项给
$$
 E_4^3=1+720q+179280q^2+O(q^3),\qquad
 E_6^2=1-1008q+220752q^2+O(q^3).
$$
因此
$$
 \Delta=\frac{E_4^3-E_6^2}{1728}=q-24q^2+O(q^3).
$$
对 $\Delta=q(1-24q+O(q^2))$ 作除法，
$$
 j=q^{-1}(1+720q+O(q^2))(1+24q+O(q^2))
   =q^{-1}+744+O(q).
$$
极点阶数为一，极点系数为一，常数项为七百四十四。这里只需要前两项的判别式系数就能推出常数项，不需要求到更高阶。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**63.4** 因为 $(-b)^2=b^2$，两组不变量有相同的 $a^3-27b^2$，故
$$
 j=1728\frac{a^3}{a^3-27b^2}
$$
完全相同。取 $c=i$，则 $c^{-4}=1$、$c^{-6}=-1$，格缩放的 Weierstrass 不变量成为 $(c^{-4}a,c^{-6}b)=(a,-b)$。因此第一个格乘以 $i$ 以后，与第二个格具有完全相同的 $g_2,g_3$。由命题 63.4，两个格必相同，所以原先两个格相差一个 $90$ 度的复平面旋转，属于同一相似类。这个例子具体展示了判别式比值中 $g_3$ 的符号歧义如何通过合法的格缩放吸收。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**63.5** 当 $\tau=it$ 时，$q=e^{-2\pi t}$ 为正实数且趋零。命题 63.3 给
$$
 e^{-2\pi t}j(it)=qj(it)=1+744q+196884q^2+O(q^3)\longrightarrow1.
$$
对一般的参数，只要虚部趋无穷，$|q|=e^{-2\pi\operatorname{Im}\tau}\to0$，而 Fourier Laurent 展开给 $j(\tau)=q^{-1}+O(1)$，其中有界余项来自小圆盘上一致的全纯展开。因此 $|j(\tau)|\ge|q|^{-1}-C\to\infty$，与 $j$ 值序列有界矛盾。故基本域中的代表的虚部必须保持有界，而其实部被限制在 $[-1/2,1/2]$、虚部又至少为 $\sqrt3/2$，从而可以通过紧性取参数的收敛子列。这就是定理 63.5 满射证明所用的防止参数逃向尖点的依据。

</div>

## 第六十四章

[返回本章](64_holomorphic_modular_forms_and_eisenstein_generators.md)

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**64.1** 由 $4a+6b=k$ 的非负整数解给出相应权的单项式基：
$$
 \begin{array}{c|c|l}
 k&\dim M_k&\text{基}\\\hline
 8&1&E_4^2\\
 10&1&E_4E_6\\
 12&2&E_4^3,E_6^2\\
 14&1&E_4^2E_6
 \end{array}
$$
权十二的两个基的常数项均为一，其差为 $1728\Delta$，所以尖形式空间 $S_{12}$ 一维，可取 $\Delta$ 为基。也可用 $S_{12}=\Delta M_0=\mathbb C\Delta$ 直接得到。权十四则 $S_{14}=\Delta M_2=\{0\}$，其维数为零，没有非零生成元。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**64.2** 定理 63.2 的 Fourier 展开已说明 $E_8$ 是全纯权八模形式，尖点常数项为一。$E_4^2$ 也属于 $M_8$ 且常数项为一，而 $M_8$ 由上一章的生成定理或维数递推知是一维的。故二者必相差一个常数倍；比较尖点常数项，该倍数为一，于是 $E_8=E_4^2$。同理 $M_{10}$ 为一维，$E_{10}$ 与 $E_4E_6$ 都具有权十及尖点常数项一，因此 $E_{10}=E_4E_6$。无需计算无穷多个系数；空间一维性和常数项已唯一决定两个函数。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**64.3** 解 $4a+6b=24$，得到 $(a,b)=(6,0),(3,2),(0,4)$，所以
$$
 M_{24}=\operatorname{span}\{E_4^6,E_4^3E_6^2,E_6^4\},
 \qquad\dim M_{24}=3.
$$
由尖形式除法关系，$S_{24}=\Delta M_{12}$，而 $M_{12}$ 的一组基为 $E_4^3,E_6^2$，所以 $S_{24}$ 的维数为二，一组基是 $\Delta E_4^3,\Delta E_6^2$。仅比较常数项只说明两个模形式的差落在尖形式空间 $S_{24}$ 中，但它有非零元素。因而两函数可能有同一常数项却相差一个非零尖形式，需再比较额外的信息。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**64.4** 取 $\gamma_n=\begin{pmatrix}1&0\\n&1\end{pmatrix}$，对假设关系应用模变换得到
$$
 a+b(n\tau+1)^4 E_4(\tau)+
     c(n\tau+1)^6 E_6(\tau)=0\qquad(n\in\mathbb Z).
$$
固定任意 $\tau\in\mathbb H$，将 $x=n\tau+1$ 看成普通复变量。不同整数给不同值，故多项式
$$
 a+b E_4(\tau)x^4+c E_6(\tau)x^6
$$
有无穷多个根，只能恒为零。于是 $a=0$，$b E_4(\tau)=0$、$c E_6(\tau)=0$。此结论对每一个 $\tau$ 成立，而 $E_4,E_6$ 都不恒为零（尖点常数项为一），所以 $b=c=0$。这正体现模变换在不同权中产生不同次数的代数乘子，足以分离混合权关系。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**64.5** 假设 $f\in M_{24}$ 的前三个尖点系数为零，即 $f=O(q^3)$。因 $\Delta=q+O(q^2)$ 且在上半平面无零点，可以连续作三次除法，得到
$$
 \frac f\Delta\in S_{12},\qquad
 \frac f{\Delta^2}\in S_0,\qquad
 \frac f{\Delta^3}\in M_{-12}.
$$
其中 $S_0=0$，$M_{-12}$ 也为零，所以 $f=0$。等价地，第一次除法后还剩至少二阶尖点零点，第二次后还有至少一阶，在权零时已足以消失。

反之，取 $f_1=E_4^6$ 和 $f_2=E_4^6+\Delta^2$，二者均为权二十四模形式。因为 $\Delta^2=q^2+O(q^3)$，两个函数的常数项与一次项都相同，但二次项相差一且函数不相等。因此三个初始系数的充分条件不能无条件缩减为只比较前两个。

</div>

## 第六十五章

[返回本章](65_meromorphic_modular_functions_and_j_differential.md)

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**65.1** 由推论 65.3，$f$ 必为 $j$ 的多项式。因 $j=q^{-1}+O(1)$，若非零多项式的最高次数是 $r$，则其最高项产生非零的 $q^{-r}$ 项，所有更低次的 $j$ 幂只能产生较小的负次指数，不能消去该项。因此尖点极点阶数恰为 $r$（常数情形无极点）。至多二阶极点意味着次数不超过二，所以
$$
 f(\tau)=a j(\tau)^2+bj(\tau)+c.
$$
若尖点其实全纯，则必须 $a=b=0$。这些结论即使 $f$ 在某处取得无穷大以外的任何特殊值也不受影响，关键在于上半平面没有极点。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**65.2** 第一种表达式 $u^{-3}+2u^3$ 的两项指数均被三整除，所以由引理 65.1 可以下降，且明确为 $j^{-1}+2j$。第二种 $u^{-2}+u^3$ 含指数 $-2$，不被三整除。令 $\omega=e^{2\pi i/3}$，则
$$
 (\omega u)^{-2}+(\omega u)^3=\omega^{-2}u^{-2}+u^3
 \ne u^{-2}+u^3 .
$$
而 $j(\omega u)=j(u)$，若存在仅依赖 $j$ 的亚纯表达式，左、右两处取值必须相同，矛盾。所以第二种函数不能下降到 $j$ 坐标。这说明在分支点处，仅仅选取某一反函数分支不足以定义单值亚纯函数，必须具有纤维不变性。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**65.3** 定理 65.5 给 $j$ 在 $\rho$ 的轨道上有三阶零点，且其他地方非零。因此 $1/j$ 仅在这一轨道上有三阶极点。类似地 $j-1728$ 在 $i$ 的轨道上有二阶零点，所以 $1/(j-1728)$ 仅在这一轨道上有二阶极点。另一方面，
$$
 j=q^{-1}(1+744q+O(q^2)),
$$
因而 $1/j=q+O(q^2)$、$1/(j-1728)=q+O(q^2)$，两者在尖点均具有简单零点。可见相同尖点零点行为，并不迫使上半平面的极点阶数相同；它们分别与不同的分支轨道有关。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**65.4** 直接展开分子，
$$
 E_4^2 E_6=(1+480q+O(q^2))(1-504q+O(q^2))
          =1-24q+O(q^2).
$$
而 $\Delta=q(1-24q+O(q^2))$，故
$$
 \frac{E_4^2 E_6}{\Delta}
 =q^{-1}(1-24q+O(q^2))(1+24q+O(q^2))
 =q^{-1}+O(q).
$$
因此负一次幂的系数是一、常数系数为零。乘上 $-2\pi i$ 后，首项为 $-2\pi i q^{-1}$，而没有 $q^0$ 项，这与从 $j=q^{-1}+744+196884q+O(q^2)$ 作 $2\pi i q\, d/dq$ 得出的结构一致。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**65.5** 因 $f$ 是 $j$ 的有理函数，定理 65.2 立即给其权零、在上半平面及尖点亚纯的性质。$j$ 满射到 $\mathbb C$，所以必有某个 $\tau_0\in\mathbb H$ 满足 $j(\tau_0)=1$。根据定理 65.5，有限临界值仅为零与 $1728$，一并非临界值，故 $j'(\tau_0)\ne0$，于是分母 $j-1$ 在 $\tau_0$ 有简单零点，分子值为一，所以 $f$ 在该处具有简单极点。其所有极点恰在这一模群轨道上。

而当 $q\to0$，$1/j\to0$，故
$$
 f=\frac1{1-1/j}\longrightarrow1 .
$$
所以尖点为可去的有限值一。两个临界轨道上的 $j$ 值分别为零与 $1728$，两者都不等于一，因此这一有理组合的极点并不出现在那些轨道，也不会具有额外的二阶或三阶分支极点。

</div>

## 第六十六章

[返回本章](66_conformal_radius_and_green_regular_parts.md)

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**66.1** 共形半径的圆盘公式给出 $r_{\Omega}(1)=(9-1)/3=8/3$，最近边界距离为 $\delta_\Omega(1)=3-1=2$。二者比为
$$
 \frac{r_\Omega(1)}{\delta_\Omega(1)}=\frac43.
$$
该比在 (66.1) 的允许范围内。圆盘内非圆心处与半径固定的欧氏圆形相比，共形半径考虑了远侧可用的空间，故略大于最近边界距离。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**66.2** 对 $a\in\mathbb H$，可取映到圆盘且使 $a$ 对应零的坐标 $\phi_a(z)=(z-a)/(z-\overline a)$，其模在上半平面严格小于一。故
$$
 G_{\mathbb H}(z,a)=\log\left|\frac{z-\overline a}{z-a}\right|.
$$
相加得 $G_{\mathbb H}(z,a)+\log|z-a|=\log|z-\overline a|$，当 $z\to a$ 时极限为 $\log|a-\overline a|=\log(2\operatorname{Im}a)$，因此由正规部也读出共形半径为 $2\operatorname{Im}a$。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**66.3** 设 $h=\phi_2\circ f_1$。包含真严格时 $h$ 不是旋转，因为旋转是满射，而 $h(\mathbb D)=\phi_2(\Omega_1)$ 为圆盘真子集。Schwarz 引理的等号判据给 $|h(\zeta)|<|\zeta|$ 对任意非零的 $\zeta\in\mathbb D$ 成立。取 $\zeta=\phi_1(z)$（当 $z\ne a$ 时非零），便有 $|\phi_2(z)|<|\phi_1(z)|$。负对数是严格递减函数，故 $G_{\Omega_2}(z,a)>G_{\Omega_1}(z,a)$。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**66.4** Koebe 函数的像为 $\mathbb C\setminus(-\infty,-1/4]$，故
$$
 f(\zeta)=4c\frac{\zeta}{(1-\zeta)^2}
$$
映到题设的切开平面，且 $f(0)=0,f'(0)=4c>0$，已经标准化。于是 $r_\Omega(0)=4c$。补集最近点为 $-c$，所以 $\delta_\Omega(0)=c$。比值为四，不依赖正尺度 $c$，因此上界常数无法统一减小。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**66.5** 写 $z=x+iy$，则 $r_{\mathbb H}=2y$。因此
$$
 \Delta\log(2y)=\frac{\partial^2}{\partial y^2}\log(2y)=-\frac1{y^2}
 =-\frac4{(2y)^2}.
$$
沿虚轴的线元为 $dy/(2y)$，给定曲线的长度为
$$
 \int_{y_1}^{y_2}\frac{dy}{2y}=\frac12\log\frac{y_2}{y_1}.
$$
这里用的是负四曲率的归一化；改用负一曲率的长度元后长度加倍。这条竖直曲线的长度还是两点之间的最小长度：任何连接曲线的速度模至少为其纵坐标速度绝对值，积分至少为上述对数差。

</div>

## 第六十七章

[返回本章](67_caratheodory_kernel_convergence_and_normalized_maps.md)

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**67.1** 记 $s_n=1-1/(n+1)$，其值单调趋于一。因此由推论 67.4，核为单位圆盘，标准映射和半径为
$$
 f_n(\zeta)=s_n\zeta,\qquad r_n=s_n\longrightarrow1.
$$
逆映射 $g_n(z)=z/s_n$ 定义在半径 $s_n$ 的圆盘。任取单位圆盘内紧集 $C$，有 $\max_{z\in C}|z|<1$，故 $C$ 最终包含于定义域上，且
$$
 \sup_{z\in C}|g_n(z)-z|
 =|1/s_n-1|\max_{z\in C}|z|\longrightarrow0.
$$
这就是逆映射在变化定义域上的局部一致收敛。标准映射显然也局部一致趋向恒等。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**67.2** 任意单位圆盘内的紧集从始至终包含于所有域中。任何含零、具有最终包含性质的域也必须包含于单位圆盘，否则其一个单点紧集会无限多次落在偶数下标域之外，所以全序列核为 $\mathbb D$。偶数子列的核同为 $\mathbb D$，奇数子列核为 $2\mathbb D$。标准映射分别为 $f_{2n}(\zeta)=\zeta$ 和 $f_{2n+1}(\zeta)=2\zeta$，其极限不同。全序列既不满足核收敛的子列一致条件，也没有标准化映射的局部一致极限。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**67.3** 交集为闭右半平面 $\{\operatorname{Re}z\ge0\}$，内部为右半平面，不包含零。原点距第 $n$ 个域的边界为 $1/n$。该右半平面坐标为
$$
 f_n(\zeta)=\frac1n\left(\frac{1+\zeta}{1-\zeta}-1\right)
 =\frac{2\zeta}{n(1-\zeta)}.
$$
分式 $(1+\zeta)/(1-\zeta)$ 映到右半平面，减一后再除以 $n$ 得所需域。导数为 $r_n=2/n>0$，因此已标准化。对每个 $s<1$，$|\zeta|\le s$ 时其模不超过 $2s/[n(1-s)]\to0$，故常数极限为零。这个例子中不存在含零的非退化核，不能以非退化定理推出极限双全纯。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**67.4** 参数 $c_n=1+1/n$ 递减到一，所以去掉的射线逐渐增长，域单调递减。交集是 $\mathbb C\setminus(-\infty,-1)$，其中临界端点 $-1$ 尚保留，但属于交集的边界而非内部；内部含零分支为 $K=\mathbb C\setminus(-\infty,-1]$。由 Koebe 像域计算，
$$
 f_n(\zeta)=4c_n\frac{\zeta}{(1-\zeta)^2}
 \longrightarrow 4\frac{\zeta}{(1-\zeta)^2}.
$$
该收敛在圆盘紧子集上一致，极限将单位圆盘映到 $K$ 且已标准化，符合推论。共形半径从 $4c_n$ 收敛到四。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**67.5** 定理 67.3 给出逆映射 $g_n$ 局部一致收敛到 $g=f^{-1}$ 于 $K$，其导数由 Cauchy 积分公式也局部一致收敛。对固定 $a\in K$，最终包含性保证它最终属于所有定义域。由上一章公式，
$$
 r_{\Omega_n}(a)=\frac{1-|g_n(a)|^2}{|g_n'(a)|}
 \longrightarrow\frac{1-|g(a)|^2}{|g'(a)|}=r_K(a).
$$
分母极限非零，因为 $g$ 是双全纯映射。若 $z,a\in K$ 且不同，则 $g(z)\ne g(a)$，又有 $|g(z)|,|g(a)|<1$，故对下面非零商取对数是连续操作：
$$
 G_{\Omega_n}(z,a)
 =-\log\left|\frac{g_n(z)-g_n(a)}{1-\overline{g_n(a)}g_n(z)}\right|
 \longrightarrow
 -\log\left|\frac{g(z)-g(a)}{1-\overline{g(a)}g(z)}\right|
 =G_K(z,a).
$$
无需为每个新的观测点另做一套 Riemann 映射归一化。

</div>

## 第六十八章

[返回本章](68_extremal_length_and_conformal_rectangle_moduli.md)

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**68.1** 矩形水平、垂直极值长度分别为 $\lambda_{\rm h}=3/2,\lambda_{\rm v}=2/3$。二模与它们互为倒数，故 $\operatorname{Mod}_2(\Gamma_{\rm h})=2/3$、$\operatorname{Mod}_2(\Gamma_{\rm v})=3/2$。水平欧氏最短长度为三，取常数密度 $\rho=1/3$ 使每条水平连接曲线长度至少为一，而其面积为 $(1/9)\cdot3\cdot2=2/3$，达到最小值。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**68.2** 这些变换都可统一写为 $F(z)=a+bz$、$b\ne0$，它们双全纯，故直接由定理 68.2 得极值长度不变。或对目标密度 $\sigma$ 拉回为 $\rho(z)=|b|\sigma(a+bz)$，曲线长度按导数倍率完全对应，平方密度面积与变量替换的 $|b|^2$ 完全抵消。矩形宽高同时乘七，比例由 $a/b$ 变为 $7a/(7b)=a/b$，显然不变。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**68.3** 设限制后的子族为 $\Gamma'$，则 $\Gamma'\subset\Gamma_{\rm h}$，由单调性
$$
 \lambda_D(\Gamma')\ge\lambda_D(\Gamma_{\rm h})=a/b.
$$
不能从单调性宣布相同；事实上取常数密度一，限制后最短欧氏长度至少为 $2a$，所以它还给
$$
 \lambda_D(\Gamma')\ge\frac{(2a)^2}{ab}=4a/b>a/b.
$$
说明改变曲线族的要求可以严格提高极值长度，即使底层区域不变。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**68.4** 水平连接曲线的最短欧氏长度为一，取 $\rho=2$ 后变为二；加权面积为 $\int_D 2^2\,dA=4$。因此长度平方比为 $2^2/4=1$。取密度一时对应比值也是一，验证整体缩放长度密度不改变优化量。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**68.5** 由于映射保持标记和连接曲线族，水平极值长度在两矩形之间相同。设第二个高度为 $h$，则
$$
 \frac{10}{h}=\frac23.
$$
故 $h=15$。如果标记不保留，宽和高可能互换，对应的曲线族会改变，因而不能使用同一个比值等式。

</div>

## 第六十九章

[返回本章](69_annular_moduli_dirichlet_capacity_and_distortion.md)

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**69.1** 对数半径比为 $\log(e^3)=3$，所以
$$
 \lambda_{\rm c}=\frac3{2\pi},\qquad
 \lambda_{\rm l}=\frac{2\pi}3,\qquad
 \mathcal C(A)=\frac{2\pi}3.
$$
两个极值长度成倒数，而本题使用的二次 Dirichlet 容量恰等于连接曲线极值长度的倒数，即连接族二模。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**69.2** 半径比为四，容量极小势为
$$
 u_*(z)=\frac{\log(|z|/2)}{\log4}.
$$
当 $|z|=4$，值得 $\log2/\log4=1/2$。其梯度沿径向，模为 $1/(|z|\log4)$，因此该圆周上的梯度模为 $1/(4\log4)$。一般半径位置上的梯度按半径倒数衰减。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**69.3** 密度 $\rho=c/|z|$ 给任意连接曲线长度至少为 $c\log(R/r)$，径向线段达到。因此可行性的精确条件是 $c\log(R/r)\ge1$；最小 $c=1/\log(R/r)$。对应面积为
$$
 \int_A\frac{c^2}{|z|^2}\,dA=2\pi c^2\log(R/r)
 =\frac{2\pi}{\log(R/r)}.
$$
它恰为连接族二模，也恰等于调和势梯度能量。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**69.4** 定理 69.4 取 $K=2$、原极值长度三，直接得到
$$
 \frac32\le\lambda_{D'}(F\Gamma)\le6 .
$$
这些界只依赖局部最大奇异值与最小奇异值之比，不要求总体面积或普通曲线长度的统一缩放。由此也可取倒数得到对应的二模落在 $[1/6,2/3]$。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**69.5** 用 $s$ 表示原半径，变换后的半径为 $s^\alpha$。径向单位长度放大 $\alpha s^{\alpha-1}$；角向单位长度原为 $s\,d\theta$，变换后为 $s^\alpha\,d\theta$，故放大 $s^{\alpha-1}$。两方向正交，因此奇异值比为
$$
 K=\max(\alpha,\alpha^{-1}).
$$
变换将环域 $1<|z|<R$ 送到 $1<|z|<R^\alpha$，连接极值长度从 $\log R/(2\pi)$ 变为 $\alpha\log R/(2\pi)$。因变化因子为 $\alpha$，若 $\alpha\ge1$ 恰达到 $K$ 倍上界，若 $0<\alpha\le1$ 恰达到 $1/K$ 倍下界。对这个光滑径向例子，一般畸变比较常数已是锐的。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**70.1** 因为系数为实，$\overline{f(\bar z)}=z/(1-z)$。同时
$$
 \frac{z}{1-z}=\frac{z-|z|^2}{|1-z|^2},
 \qquad\operatorname{Im}f(z)=\frac{\operatorname{Im}z}{|1-z|^2}.
$$
在上方虚部为正，实轴处为零。直接求导 $f'(z)=(1-z)^{-2}$，所以 $f'(0)=1>0$，与引理 70.2 一致。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**70.2** $f(x)=x^3$ 对实 $x$ 为实数，且 $f'(0)=0$。沿 $z=r e^{i\pi/6}$ 有 $z^3=ir^3$；沿 $z=r e^{i\pi/2}$ 则有 $z^3=-ir^3$。两方向都在上半圆盘内，但虚部异号。所以它不满足引理 70.2 的严格上方保号条件。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**70.3** 在上半平面中，$|e^{iz}|=e^{-\operatorname{Im}z}<1$，在实轴上模为一。对下方的点，倒数反射式给出
$$
 \frac{1}{\overline{e^{i\bar z}}}
 =\frac{1}{e^{-iz}}=e^{iz}.
$$
这与原来全纯表达式一致。实点处 $f'(a)=ie^{ia}$，故 $|f'(a)|=1$，特别非零。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**70.4** 选上半平面辐角，函数把角度 $\pi$ 扩张为 $3\pi/2$，因此 $\alpha=3/2$，$H=2$，$J=\alpha H=3$。导数为 $3z^{1/2}$，所以面积由极坐标积分
$$
 \int_0^\pi\int_0^\varepsilon |3r^{1/2}|^2r\,dr\,d\theta
 =3\pi\varepsilon^3.
$$
映射单叶，因为原辐角乘 $3/2$ 后仍在小于 $2\pi$ 的区间中，径向严格递增。亦可直接算其像扇形面积：角度 $3\pi/2$，半径 $2\varepsilon^{3/2}$，得到相同的值。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**70.5** 因为 $J$ 连续且在角点非零，在足够小的上半圆盘内其模有正下界与有限上界。故所求可积性恰等价于
$$
 \int_0^\varepsilon r^{p(\alpha-1)}r\,dr<\infty
 \quad\Longleftrightarrow\quad p(\alpha-1)>-2.
$$
若 $\alpha\ge1$，对每个有限正 $p$ 成立；若 $\alpha<1$，则必须且只需 $p<2/(1-\alpha)$。等号时径向被积函数为 $r^{-1}$，故对数发散。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**71.1** 所给五个内角之和为 $(1/2+1/2+3/2+1/4+1/4)\pi=3\pi$，与 $(5-2)\pi$ 相符。导数指数分别为
$$
 -\tfrac12,\ -\tfrac12,\ \tfrac12,\ -\tfrac34,\ -\tfrac34,
$$
总和为 $-2$。凹角的指数为正，两个较尖的角指数为 $-3/4>-1$，故各边长的局部积分仍有限。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**71.2** 若 $x\in(k,1)$，只有 $x-1$ 为负，其上方辐角为 $\pi$，所以 $\arg W_k(x)=-\pi/2$。若 $x\in(-k,k)$，负因子有两个，因此 $\arg W_k(x)=-\pi$。从后一区间向右跨过 $k$ 时，辐角由 $-\pi$ 增至 $-\pi/2$，转角为正的 $\pi/2$，与矩形的外角一致。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**71.3** 在 $(1,\infty)$ 上
$$
 |W_k(x)|=\frac{1}{\sqrt{(x^2-1)(x^2-k^2)}} .
$$
取 $x=1/u$，$dx=-du/u^2$；分母变成 $u^{-2}\sqrt{(1-u^2)(1-k^2u^2)}$。因此
$$
 \int_1^\infty |W_k(x)|\,dx
 =\int_0^1\frac{du}{\sqrt{(1-u^2)(1-k^2u^2)}}=K(k),
$$
最后取 $u=\sin t$。另一方面，绝对值被积函数关于原点对称，故负外区间也贡献 $K(k)$，相加即 $2K(k)$。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**71.4** 当 $k=1/\sqrt2$ 时，其余模数 $k'=k$，所以宽高比 $A/B=2K(k)/K(k')=2$。连接左右两边的极值长度为二，连接上下两边为 $1/2$。正方形时二者均为一，故这一对称于模数和余模数的选择并不是正方形。关键在于四个预顶点安排使内段积分包含两个相等半段，而相邻段只贡献一个积分。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**71.5** 因为余模数的余模数就是原模数，
$$
 \lambda(k)\lambda(k')=
 \frac{2K(k)}{K(k')}\frac{2K(k')}{K(k)}=4.
$$
由命题 71.3，比值从零严格递增到无穷；因此 $\lambda(k_*)=1$ 有唯一解。上一题表明在 $1/\sqrt2$ 时比值为二，严格递增性要求 $k_*<1/\sqrt2$。实际上互补参数 $k_*'$ 对应宽高比为四，而非正方形。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**72.1** 这个半径区间的对数长度为
$$
 \int_{r_0e^{-N}}^{r_0}\frac{dr}{r}=N.
$$
由引理 72.1，在该区间上 $L(r)^2$ 关于 $dr/r$ 的积分不超过 $2\pi|\Omega|$。若几乎处处均有 $L(r)^2>2\pi|\Omega|/N+\varepsilon$，则积分至少为 $2\pi|\Omega|+N\varepsilon$，矛盾。因此存在正测度的半径满足所给上界，且其像截弧长度必有限。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**72.2** 将源圆弧用弧长参数 $u\in(0,b)$ 表示，其像弧总长度为某有限数 $\int_0^b |(f\circ\gamma)'(u)|du$。当两个参数都趋于同一端点零时，两像点间距离不超过其间的弧长积分，而这个积分被任意小尾区间的积分控制，故像点形成 Cauchy 极限并收敛。另一个端点同理。因像位于 $\Omega$，极限在 $\overline\Omega$。若某个极限在 $\Omega$ 内部，$f^{-1}$ 在此连续，源点会趋于圆盘内点 $f^{-1}(w)$，却实际趋于源圆周。矛盾，故极限在 $\partial\Omega$。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**72.3** 闭圆盘的外部 $\{|w-a|>\delta\}$ 是连通无界开集，与简单闭曲线不相交。Jordan 曲线定理说明补集恰有一个无界分量，所以该整个外部均包含在简单闭曲线的无界分量内。因此有界分量不能含任何闭圆盘外的点，所求成立。这并非要求曲线自身是圆或者凸曲线。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**72.4** 在上半单位圆盘写 $z=re^{i\theta}$，其中 $0<r<1$，$0<\theta<\pi$。平方后的模为 $r^2<1$，辐角为 $2\theta\in(0,2\pi)$，因此像恰是单位圆盘去掉非负实半径 $[0,1)$ 的域。在此域选择辐角 $(0,2\pi)$，平方根 $w\mapsto\sqrt{|w|}\,e^{i\arg(w)/2}$ 是单值全纯逆，故映射双全纯。原映射本来全纯于整个平面，当然连续延到闭上半圆盘。但实直径上的 $x,-x$ 对一切 $0<x\le1$ 均映到同一个 $x^2$，因此闭边界映射不单射；其中 $x<1$ 时的双重访问对应裂缝两侧。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**72.5** 由定理 72.4，边界逆映射是从紧曲线 $\partial\Omega$ 到圆周的连续映射，因而一致连续。于是 $|a_j-b_j|\to0$ 立即推出边界逆像之间距离趋于零。裂缝例子的边界不是 Jordan 曲线，且平方映射在同一裂缝点有两个边界原像。没有全局单值边界逆映射可用，也不可能要求这样的逆映射在整个边界上一一对应。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**73.1** 中心观察点的 Poisson 核为一，所以调和测度是圆周角度归一化：
$$
 \omega_{\mathbb D}^{0}(E)=\frac{1}{2\pi}\cdot\frac\pi3=\frac16.
$$
角度所处的位置不影响中心的测度值。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**73.2** $r=1/2$，命题中的两个比较系数为 $(1-r)/(1+r)=1/3$ 和 $(1+r)/(1-r)=3$。因此
$$
 \frac1{18}\le\omega_\Omega^{w_0}(E)\le\frac12 .
$$
这只依赖观察点到源圆心的模和中心测度，不需要边界集的具体位置。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**73.3** 因为 $\varphi(i)=0$，源圆盘的核为一。对实 $x$，$\varphi(x)$ 位于单位圆周，且 $|\varphi'(x)|=2/(1+x^2)$，即角度微元的绝对值。因此推回到实轴的密度为
$$
 \frac1{2\pi}\frac{2}{1+x^2}=\frac{1}{\pi(1+x^2)}.
$$
区间的测度为
$$
 \frac1\pi\int_{-1}^{1}\frac{dx}{1+x^2}
 =\frac{\arctan1-\arctan(-1)}{\pi}=\frac12.
$$

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**73.4** 参数为 $\alpha=1/2$，$C=2$，且 $p_i(0)=1/\pi$。由定理 73.4，密度为
$$
 \frac{d\omega_\Omega^{w_0}}{ds}
 \sim\frac{1/\pi}{(1/2)2^2}s=\frac{s}{2\pi}.
$$
沿一条邻边从顶点积到长度 $\varepsilon$，
$$
 \omega_\Omega^{w_0}(E_\varepsilon)
 \sim\frac1\pi\,2^{-2}\varepsilon^2=\frac{\varepsilon^2}{4\pi}.
$$
两条边合起来的首项才是 $\varepsilon^2/(2\pi)$，不能和一条边的质量混用。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**73.5** 当内角为 $\pi/3$ 时，$\alpha=1/3$，密度指数 $1/\alpha-1=2$，累计质量指数为三。所以密度趋于零，质量按长度三次方下降。当内角为 $4\pi/3$ 时，$\alpha=4/3$，密度指数为 $3/4-1=-1/4$，累计质量指数为 $3/4$。因此凹角处密度按 $s^{-1/4}$ 发散，但因指数大于负一，累计质量仍趋于零，两处均没有点原子。具体乘法常数还依赖所在域及内部观察点。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**74.1** 写 $F'(w)=1+\sum_{n\ge1}c_nw^n$。由 $\sup|F'|\le2$ 及 Cauchy 估计令半径趋于一，得 $|c_n|\le2$。因此
$$
 |F'(w)-1|\le\sum_{n\ge1}2(1/10)^n
 =\frac{2}{9}\qquad(|w|\le1/10).
$$
这比 $1/2$ 要小，因此在线段积分中可以获得严格正的下 Lipschitz 界。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**74.2** 因 $|f(z)-b|=|a||z|$，$f$ 的全像为中心 $b$、半径 $|a|$ 的开圆盘。其原点导数为 $a$，所以定理 74.3 给出的保证为 $|a|/64$。实际像圆盘的半径为该保证的六十四倍。这并不说明定理错误，只说明所证明的通用常数不是锐常数。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**74.3** 对任意中心 $w=x+iy$，分别取最接近 $x,y$ 的整数 $m,n$，则 $|x-m|,|y-n|\le1/2$，故
$$
 |w-(m+in)|\le\sqrt{(1/2)^2+(1/2)^2}=\sqrt2/2 .
$$
任意 $R>\sqrt2/2$ 的开圆盘因而包含一个格点。用定理 74.4 得 $b(f)\le64R$。对所有这样的 $R$ 成立，取下确界得到 $b(f)\le32\sqrt2$。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**74.4** 右半平面取对数后辐角部分为 $(-\pi/2,\pi/2)$，设漏值集为此水平开条带的补集。任意半径 $R>\pi/2$ 的开圆盘都与它相交（条带内点距补集至多 $\pi/2$）。于是 $b(f)\le64R$ 对所有 $R>\pi/2$ 成立，得到保证 $b(f)\le32\pi$。

直接微分得
$$
 f'(z)=\frac{2}{1-z^2},\qquad
 (1-|z|^2)|f'(z)|\le2
$$
因为 $|1-z^2|\ge1-|z|^2$。当 $z$ 为实数且 $|z|<1$ 时等号成立，故真实半范数恰为二。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**74.5** 从原点沿半径积分至 $|z|=r\le1/2$，有
$$
 |f(z)|\le3+2\int_0^r\frac{dt}{1-t^2}
 =3+\log\frac{1+r}{1-r}\le3+\log3.
$$
同一估计对任意 $r<1$ 都给出紧子圆盘上的有限统一界，因此由 Montel 定理，该族正规。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**75.1** $f'(z)=nz^{n-1}$，所以 $b(f)=\sup_{0\le r<1} n r^{n-1}(1-r^2)$。若 $n=1$，最大值在 $r=0$，为一。若 $n\ge2$，内部求导得到极值方程 $(n-1)(1-r^2)-2r^2=0$，所以
$$
 r^2=\frac{n-1}{n+1},\qquad
 b(z^n)=\frac{2n}{n+1}
           \left(\frac{n-1}{n+1}\right)^{(n-1)/2}.
$$
因为端点极限均为零且该临界半径唯一，它给出最大值。取对数，幂次部分趋于 $e^{-1}$，而前因子趋于二，故极限为 $2/e$。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**75.2** 如上一章习题计算，此函数的导数为 $2/(1-z^2)$，加权导数的上确界等于二，且 $f(0)=0$，故空间范数为二。对于所有实数 $0<r<1$，
$$
 (1-r^2)|f'(r)|=2 .
$$
令 $r\uparrow1$，仍不会趋于零。因此它属于 $\mathcal B$ 却不属于 $\mathcal B_0$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**75.3** 恒等函数的半范数为 $\sup_z(1-|z|^2)=1$。由定理 75.3，复合任一圆盘自同构不改变半范数，故 $b(f\circ\varphi_a)=1$。但 $(f\circ\varphi_a)(0)=a$，所以
$$
 \|f\circ\varphi_a\|_{\mathcal B}=|a|+1 .
$$
这在 $a\ne0$ 时大于 $f$ 的范数一。原点值依赖于坐标变换选取的基点，因此完整范数与只测斜率的半范数不同。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**75.4** 对 $n\ge2$，Cauchy 系数公式给
$$
 n|a_n|r^{n-1}(1-r^2)\le b(f)
 \qquad(0<r<1).
$$
令 $r=1-1/n$，由 $n(1-r^2)=2-1/n\ge1$ 及 $(1-1/n)^{n-1}\ge e^{-1}$，得 $|a_n|\le e\,b(f)$。一次项更直接，因为 $a_1=f'(0)$，所以 $|a_1|\le b(f)$。常数项不受半范数控制，它由完整范数中的原点值控制。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**75.5** 若空间可分，存在可数稠密集 $\{x_j:j\ge1\}$。以这些点为中心、半径 $c/3$ 的开球覆盖全空间。若一个球含有分离集合中的两个不同点，三角不等式使距离严格小于 $2c/3<c$，矛盾。因此每个球最多含其中一个元素，可数个球最多覆盖该集合中的可数个元素，与其不可数矛盾。故空间不可分。

对命题 75.5 构造的级数族，每个二进序列给出一个 Bloch 函数；不同序列的某个系数差绝对值为一，由习题 75.4 的系数界可知它们的 Bloch 距离至少为 $1/e$。二进序列不可数，故按以上一般论证整个 Bloch 空间不可分。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**76.1** 方程是 $w'=-w$，故 $\varphi_{s,t}(z)=e^{-(t-s)}z$，像域为以零为中心、半径 $e^{-(t-s)}$ 的圆盘。取 $f_t(z)=e^tz$，则 $f_t'(0)=e^t$，且 $f_t(\varphi_{s,t}(z))=e^tz e^{-(t-s)}=e^sz=f_s(z)$。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**76.2** 因 $|c(t)z|<1$，分母不为零，故给出的 $p$ 关于 $z$ 全纯并随联合变量连续。它在原点取值 $1$，且
$$
 \operatorname{Re}p(z,t)=\frac{1-|c(t)z|^2}{|1-c(t)z|^2}>0.
$$
将 $p=1+2c(t)z/(1-c(t)z)$ 在原点展开，得到一阶系数 $2c(t)$。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**76.3** 对 $z\ne0$，轨迹不会到达零，故可以令 $v=1/w$。方程 $w'=-w-\alpha w^2$ 变为 $v'=v+\alpha$，于是 $v(t)=e^{t-s}/z+\alpha(e^{t-s}-1)$。取倒数，
$$
 \varphi_{s,t}(z)=
 \frac{e^{-(t-s)}z}{1+\alpha z(1-e^{-(t-s)})}.
$$
因 $|\alpha z(1-e^{-(t-s)})|<1$，该式分母不为零；当 $z\to0$ 时趋零，和零初值的恒零解一致。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**76.4** 记正裂缝驱动的流为 $\varphi^+_{s,t}$。在负裂缝驱动下令 $v=-w$，则 $v$ 满足正裂缝的方程，从而 $\varphi^-_{s,t}(z)=-\varphi^+_{s,t}(-z)$。所以当 $\tau=t-s>0$，像域为
$$
 \mathbb D\setminus(-1,-r_\tau],\qquad
 r_\tau=\frac{1-\sqrt{1-e^{-\tau}}}{1+\sqrt{1-e^{-\tau}}}.
$$
相应的函数为 $k_-(z)=-k(-z)=z/(1-z)^2$，其像域是 $\mathbb C\setminus(-\infty,-1/4]$。因而裂缝在 $k_-$ 平面指向负实轴方向，与圆盘内的反射结果相符。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**76.5** 零初值恒为零，只需考虑 $r(t)>0$。由式（76.1）和（76.3），
$$
 r'(t)=-r(t)\operatorname{Re}p(w(t),t)
   \le-r(t)\frac{1-r(t)}{1+r(t)}.
$$
又 $(\log J)'(r)=(1+r)/(r(1-r))$，所以沿轨迹有 $d(\log J(r(t)))/dt\le-1$。积分并取指数就得 $J(r(t))\le e^{-(t-s)}J(|z|)$。由于 $r\le J(r)$，所需的统一上界是 $e^{t-s}r(t)\le J(|z|)=|z|/(1-|z|)^2$。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**77.1** 用习题 76.3 的解乘 $e^t$，令 $t\to\infty$，得到
$$
 f_s(z)=e^s\frac{z}{1+\alpha z}.
$$
在 $s=0$ 时，二阶系数为 $-\alpha$。另一方面驱动的 $b_1(t)=\alpha$ 为常数，式（77.3）给 $a_2=-\int_0^\infty \alpha e^{-t}dt=-\alpha$，两种计算一致。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**77.2** 按习题 76.2，$b_1(t)=2ce^{-\rho t}$，故
$$
 a_2=-2c\int_0^\infty e^{-(1+\rho)t}\,dt=-\frac{2c}{1+\rho}.
$$
当且仅当 $\rho=0$ 且 $|c|=1$ 时模长达到 $2$；有随时间的衰减或 $|c|<1$ 时，模长严格更小。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**77.3** 记两份驱动的一阶系数为 $b_1,\widetilde b_1$。在 $[0,T]$ 一致使式（77.3）的前段积分抵消；之后 $|b_1-\widetilde b_1|\le4$。因此
$$
 |a_2-\widetilde a_2|
 \le\int_T^\infty e^{-t}|b_1(t)-\widetilde b_1(t)|\,dt\le4e^{-T}.
$$
这只用到前段的一阶系数一致，不需要前段驱动的高阶系数一致，因此在题目所述的较弱条件下界仍成立。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**77.4** 由定理 77.2，$f_0(z)=z/(1+iz)^2=z-2iz^2+\cdots$，所以 $a_2=-2i$。若 $k(z)=z/(1+z)^2$，则 $f_0(z)=-i\,k(iz)$。输入旋转 $iz$ 不改变圆盘；输出乘 $-i$ 把 $k$ 像中的正实裂缝 $[1/4,\infty)$ 旋到负虚轴，故像域为 $\mathbb C\setminus\{-iy:y\ge1/4\}$。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**77.5** 从时间 $s$ 开始，演化的一阶系数为 $e^{-(t-s)}$，二阶系数满足 $\dot c_2=-c_2-b_1(t)e^{-2(t-s)}$ 且 $c_2(s)=0$。乘积分因子并令 $t\to\infty$，得到
$$
 d_2(s)=-\int_s^\infty e^{-(t-s)}b_1(t)\,dt.
$$
由于 $\int_s^\infty e^{-(t-s)}dt=1$，有 $|d_2(s)+L|\le\sup_{t\ge s}|b_1(t)-L|$。若 $b_1(t)\to L$，右边趋零，于是 $d_2(s)\to-L$。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

在 $-1<x<1$，删去两边等长小段后，$\log\varepsilon$ 互相抵消，故
$$
 \operatorname{pv}\int_{-1}^1\frac{dt}{t-x}
       =\log\frac{1-x}{1+x},\qquad
 C_{g,\pm}(x)=\frac1{2\pi i}\log\frac{1-x}{1+x}\ \pm\ \frac12 .
$$
当 $x>1$，密度在 $x$ 附近为零，故无跳跃，积分也不再需要主值。端点 $x=1$ 一侧有密度、另一侧没有，常数抵消失效，$\int_{-1}^{1-\varepsilon}(t-1)^{-1}dt=\log\varepsilon-\log2$ 没有有限极限。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

在 $x=0$，主值的被积函数在 $(-1,1)$ 除去一点后恒为 $1$，所以主值是 $2$。而 $g(0)=0$，无跳跃，两个边界值都为 $1/(\pi i)=-i/\pi$。无跳跃只表示相等，并不表示共同的主值项消失。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

恒等式 $t^2/(t-x)=t+x+x^2/(t-x)$ 给
$$
 \operatorname{pv}\int_{-1}^1\frac{t^2}{t-x}\,dt
       =2x+x^2\log\frac{1-x}{1+x}.
$$
边界共同主值项是这个数乘 $1/(2\pi i)$，两边各加上 $\pm x^2/2$，所以相差 $x^2$。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

按定理证明写 $g=g(x)\mathbf1_{|t-x|<r}+G$。当 $z=x+iy$，局部常数核的积分是 $2i\arctan(r/y)$，它与上边界极限 $i\pi$ 的差为 $O(y/r)$。对余项令 $s=t-x$，两个核之差的绝对值为 $y/(|s|\sqrt{s^2+y^2})$。局部再用 $|G(t)|\le M|s|^\alpha$，在 $|s|\le y$ 的积分受常数倍的 $\int_0^y s^{\alpha-1}ds$ 控制；在 $y<|s|\le r$ 则受常数倍的 $y\int_y^r s^{\alpha-2}ds$ 控制。两项都是 $O(y^\alpha)$，后者用到 $\alpha<1$。在 $|s|>r$，核差至多 $y/r^2$，故这部分为 $O(y)$。三者相加得到所求界。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

直接乘开核，得到
$$
 \begin{aligned}
 \operatorname{Re}C_g(iy)&=\frac1{2\pi}\arctan(1/y),\\
 \operatorname{Im}C_g(iy)&=-\frac1{4\pi}
                 \log\frac{1+y^2}{y^2}.
 \end{aligned}
$$
所以实部趋于 $1/4$，虚部趋于 $-\infty$。无论在零点填什么单点值，都不能消掉一侧有质量、一侧无质量造成的对数发散。不能把局部 Hölder 条件机械地换成有界但不连续。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

$m_\mu(z)=c/(t_0-z)$，所以
$$
 y\operatorname{Im}m_\mu(x+iy)=\frac{c y^2}{(t_0-x)^2+y^2}.
$$
在 $x=t_0$ 恒为 $c$，其余点趋零。区间读数若 $t_0\in(a,b)$，极限为 $c$；若 $t_0=a$，极限为 $c/2$；若在 $[a,b]$ 外，极限为零。直接将反正切公式中的 $t$ 取为 $t_0$ 也可核对这三种结论。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

在虚轴上，独立积分给
$$
 \operatorname{Im}m_\mu(iy)=\frac12\int_{-1}^1\frac{y\,dt}{t^2+y^2}
                         =\arctan(1/y).
$$
因此在实轴零点，归一化虚部趋于 $1/2$，与所给密度相符。对 $[0,2]$，端点无原子，开区间只收到 $(0,1]$ 上的质量 $1/2$，所以式（79.3）的极限为 $1/2$。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

原子贡献 $2/y$，连续密度贡献 $2\arctan(1/y)$，故
$$
       \operatorname{Im}m_\mu(iy)=\frac2y+2\arctan(1/y),
       \qquad y\operatorname{Im}m_\mu(iy)\to2 .
$$
在端点为 $0,1$ 的区间反演里，开区间 $(0,1)$ 连续质量为 $1$，原子 $2\delta_0$ 有一半计入，额外贡献 $1$，总极限为 $2$。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

记 $B=\|\varphi\|_\infty$、$L=\operatorname{Lip}\varphi$。内层 Poisson 平均与 $\varphi(t)$ 的距离，在 $|x-t|<\delta$ 的部分至多为 $L\delta$，其余部分至多为 $2B\cdot2y/(\pi\delta)$。取 $\delta=\sqrt y$，乘 $\mu(\mathbb R)$，得到式（79.5）两侧之差的绝对值不超过
$$
        \mu(\mathbb R)(L+4B/\pi)\sqrt y .
$$
此估计没有假设 $P_y$ 的绝对一阶矩有限。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

用式（79.4）沿同一列高度比较，可知 $\mu(\{x\})=\nu(\{x\})$ 对每个点成立。再在任意区间 $[a,b]$ 上积分，有相同的式（79.3）左侧；消去已经相同的两个端点半权，得 $\mu((a,b))=\nu((a,b))$。有限 Borel 测度由这些区间值唯一确定，故两者相同。

只知道几乎处处的逐点极限相同则不够。取 $\mu=\delta_0$、$\nu=\delta_1$；两份虚部在各自原子之外的逐点极限都为零，所以几乎处处相同，却不是同一测度。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

密度是偶函数，且 $(t-i)^{-1}=(t+i)/(1+t^2)$，所以奇部积分消失，留下

$$
C_h(i)=\frac1{2\pi}\int_{-1}^1\frac{(1-t^2)^2}{1+t^2}\,dt
      =\frac1{2\pi}\int_{-1}^1\!\left(t^2-3+\frac4{1+t^2}\right)dt
      =1-\frac8{3\pi}.
$$

在 $x=0$，主值项因奇对称为零，而 $h(0)=1$。故 Plemelj 两侧边界值分别为 $1/2$ 和 $-1/2$。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

任何解减去 $C_h$ 后没有跳跃，连续拼接得到整函数 $Q$，增长至多为 $O(1+|z|^m)$。对 $k>m$，在原点以半径 $R$ 应用 Cauchy 导数界，得 $|Q^{(k)}(0)|/k!\le C(1+R^m)/R^k\to0$，所以 $Q$ 的次数不超过 $m$。反过来这样的任意多项式既不改变跳跃，也满足所给增长条件。特别地，仅要求有界时还有一个常数自由度。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

由于 $h$ 为实值，取共轭时分母变成 $t-\overline z$，而 $1/(2\pi i)$ 变号，故 $C_h(\overline z)=-\overline{C_h(z)}$。指数化得到 $X(\overline z)=1/\overline{X(z)}$。取两侧边界值，$X_-=1/\overline{X_+}$ 并且 $X_+/X_-=e^h$，所以

$$
|X_+(x)|=e^{h(x)/2},\qquad |X_-(x)|=e^{-h(x)/2}.
$$

两边的模互为倒数，跳跃的全部正倍数并没有被单放到某一边的模中。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

令 $F=a(1-X)$。它在无穷远趋零，连续边界值满足

$$
F_+-G F_-=a(1-G)-a(X_+-G X_-)=a(1-G).
$$

由已归一化非齐次问题的唯一性，这就是所求解。计算中真正消失的是 $X$ 的齐次跳跃，而不是假设 $X_+$ 与 $X_-$ 自身相等。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

密度 $k=H/X_+$ 紧支撑，故可在 $|z|$ 大于支撑半径时一致展开

$$
C_k(z)=-\frac1{2\pi i z}\int k(t)\,dt+O(|z|^{-2}).
$$

又 $X(z)=1+O(1/z)$，乘它不会改变这里的 $z^{-1}$ 系数。因此该系数为零当且仅当 $\int k=0$；若非零，沿任一固定远离原点的射线，$zF(z)$ 趋向非零常数，不能有 $O(|z|^{-2})$ 的衰减。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

纯幂的因子为 $A_+=A_-=1$，绕数为二。所以所有解是

$$
F_+(z)=z^2+az+b,\qquad F_-(z)=1+a/z+b/z^2,
$$

其中 $a,b$ 任意。由内外闭域覆盖整个平面，分子根总要在某个闭域给出零点，故两侧闭域不能都无零点。不过若只要求开圆内、开圆外非零，允许零点在边界，则可以选 $P(z)=z^2-1$，它的两个零点都恰在圆周上。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

周期对数部分是 $h(t)=a e^{it}+b e^{-it}$，所以 $A_+(z)=e^{az}$、$A_-(z)=e^{-b/z}$。它们的比值在圆上为 $\exp(az+b/z)$，再乘 $z^\kappa$ 正好为 $G$。归一化齐次解存在当且仅当 $\kappa\ge0$。存在时令 $P$ 遍历次数 $\kappa$ 的首一多项式，即得到 $F_+=e^{az}P$、$F_-=e^{-b/z}z^{-\kappa}P$。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

若 $|c|<1$，$z-c=z(1-c/z)$，后一个因子在外域有解析对数且无穷远值为一。因此绕数是一，可取 $A_+=1$、$A_-=(1-c/z)^{-1}$。全部齐次解是 $F_+=z-d$、$F_-=(1-d/z)/(1-c/z)$（$d$ 任意）。若 $|c|>1$，$z-c=-c(1-z/c)$ 在内域有解析对数，绕数为零，可取 $A_+=z-c$、$A_-=1$。这里只有 $F_+=z-c,F_-=1$ 这个归一化解。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

内侧仅有非负次数。外侧归一为零后只含严格负次，再乘 $z^{-1}$ 使最高次数降到 $-2$。因此左侧不可能出现 $z^{-1}$；右侧对应的系数二构成障碍。删掉 $2z^{-1}$ 后，$Y_+=z$、$Y_-=-z^{-1}$ 满足 $Y_+-z^{-1}Y_-=z+z^{-2}$，这两个模式区间不重合，因而解唯一。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

内侧模式为 $j\ge0$，而 $z^2Y_-$ 只可有 $j\le1$ 的模式。将模式二分给内侧、模式负二分给外侧，并在共享位置零和一留自由量，得到全部解

$$
Y_+=z^2+a+bz,\qquad Y_-=a z^{-2}+b z^{-1}-z^{-4}
\quad(a,b\in\mathbb C).
$$

内侧 $(1,z)$ 与外侧 $(z^{-2},z^{-1})$ 相应配成两对齐次解：先把外侧乘上 $z^2$，再与内侧相减即消失。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

边界上 $(z-a)(\overline z-\overline a)=R^2$，所以 $S(z)=\overline a+R^2/(z-a)$。内部只有简单极点 $a$，留数 $R^2$，故 $\int_\Omega f\,dA=\pi R^2 f(a)$。对 $|z-a|>R$，将测试函数取为 $w\mapsto(z-w)^{-1}$，得到 $C_\Omega(z)=R^2/(z-a)$。Schwarz 函数的常数项不会出现在外部 Cauchy 变换，因为它不贡献留数。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

代 $f=1$ 得 $|\Omega|=\pi c$，因此 $c=|\Omega|/\pi>0$，它虽然来自复留数，却必为正实数。再代 $f(z)=z$，得 $\int_\Omega z\,dA=\pi c a$。除以面积即为 $a$，正好是平面面积重心用复数写出的坐标。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

无穷远处用几何级数，

$$
C_\Omega(z)=\frac{|\Omega|}{\pi z}
 +\frac{1}{\pi z^2}\int_\Omega w\,dA(w)+O(|z|^{-3}).
$$

一阶系数是归一化面积，二阶是归一化的一次复矩。由 $Q(z)=c_1z^{-1}+(a c_1+c_2)z^{-2}+O(|z|^{-3})$，恢复 $|\Omega|=\pi c_1$ 与 $\int_\Omega w\,dA=\pi(a c_1+c_2)$。因此双极点的二阶极部直接参与了面积重心，并不只由极点位置决定。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

圆环是半径 $R$ 和 $r$ 的两个圆盘面积的差。在 $|z|>R$，外部变换为 $(R^2-r^2)/z$。若 $f$ 仅在圆环邻域全纯，它可能在零点有极点，例如 $f(z)=1/z$，因而 $f(0)$ 甚至没有定义。实际沿每个圆周做角平均，只会取出 Laurent 展开的常数项 $a_0$，故面积积分为 $\pi(R^2-r^2)a_0$。只有当 $f$ 还全纯填过内孔时，这个 Laurent 系数才成为 $f(0)$。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

设 $|z-z_0|<\eta/2$。在 $|w-z_0|<\eta$ 的部分，分别估计两份积分的绝对值；相对 $z$ 的区域包含在半径 $2\eta$ 的球内，相对 $z_0$ 的在半径 $\eta$ 的球内。极坐标给 $\int_{B(0,r)}|w|^{-1}dA=2\pi r$，故这一部分在归一化后至多是 $6\eta$。在其余部分，$|z_0-w|\ge\eta$、$|z-w|\ge\eta/2$，两个核的差至多 $2|z-z_0|/\eta^2$，积分至多 $2|\Omega||z-z_0|/(\pi\eta^2)$。先选很小的 $\eta$，再令 $z\to z_0$，即得连续性。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

像为中心 $a_0$、半径 $|a_1|$ 的圆盘。$g(0)=a_1 f(a_0)$，只有 $k=0$ 项，故 $\int_\Omega f\,dA=\pi|a_1|^2 f(a_0)$。逆函数 $\psi(z)=(z-a_0)/a_1$，从而 $S(z)=\overline a_0+\overline a_1/\psi(z)=\overline a_0+|a_1|^2/(z-a_0)$，它的唯一留数为 $|a_1|^2$，恰给同一面积公式。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

代入 $f=1$ 和 $f(z)=z$，分别得到面积 $\pi(1+2|b|^2)$ 与一次复矩 $\pi\overline b$，故重心为 $\overline b/(1+2|b|^2)$。对 $z$ 在闭区域之外，用 $f(w)=(z-w)^{-1}$，其在 $w=0$ 的值和一阶导数分别为 $1/z$、$1/z^2$，所以

$$
C_\Omega(z)=\frac{1+2|b|^2}{z}+\frac{\overline b}{z^2}.
$$

只要 $b\ne0$，外部变换就确实含有第二阶极部。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

$\phi(u)-\phi(v)=(u-v)[1+b(u^2+uv+v^2)]$。选 $R>1$ 使 $3|b|R^2<1$，则方括号在 $|u|,|v|\le R$ 时不为零，给出所需单叶性。求积式只含 $k=0,2$，因为 $a_2=0$。又

$$
[w^2]\bigl(f(w+bw^3)(1+3bw^2)\bigr)=f''(0)/2+3b f(0).
$$

故 $\int_\Omega f\,dA=\pi[(1+3|b|^2)f(0)+\overline b f''(0)/2]$。一阶项出现在 $g$ 的一次系数里，该系数没有对应的共轭 Jacobian 模式可配。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

Taylor 展开中，含 $f^{(m-1)}(a_0)$ 的项为 $f^{(m-1)}(a_0)(\phi(w)-a_0)^{m-1}/(m-1)!$。因 $\phi(w)-a_0=a_1w+O(w^2)$ 且 $\phi'(w)=a_1+O(w)$，与 $\phi'(w)$ 的积首个幂次是 $w^{m-1}$，系数含因子 $a_1^m$。所以求积式中的系数是 $\pi\overline a_m a_1^m/(m-1)!$。$a_m\ne0$ 由次数保证，$a_1\ne0$ 由单叶性保证，故不可能消失。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

对 $k=0$，面积矩为 $\pi(1+2|b|^2)$；对 $k=1$，为 $\pi\overline b$；对 $k\ge2$，$z^k$ 在零点的值和一阶导数均为零，故全部为零。将这些矩分别放到 $C_\Omega(z)$ 的 $z^{-k-1}$ 系数中（并除以 $\pi$），在无穷远得到 $(1+2|b|^2)/z+\overline b/z^2$。该式也由题 2 直接在整个外部得到。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

角变量积分给 $\langle z^n,z^m\rangle_\alpha=0$ 当 $n\ne m$；当 $n=m$，代入 $\alpha r^2=s$ 后得 $\|z^n\|_\alpha^2=n!/\alpha^n$。记 $JF(z)=F(z/\sqrt\alpha)$，换元 $z=\sqrt\alpha\,w$ 有 $dA(z)=\alpha\,dA(w)$，所以

$$
\|JF\|_1^2=\frac1\pi\int |F(z/\sqrt\alpha)|^2e^{-|z|^2}dA(z)=\|F\|_\alpha^2.
$$

逆是 $G\mapsto G(\sqrt\alpha\,\cdot)$，因此这是满等距且保内积。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

系数为 $a^n/n!$，所以

$$
\|e^{az}\|_\alpha^2=\sum_{n\ge0}\frac{(|a|^2/\alpha)^n}{n!}=e^{|a|^2/\alpha}.
$$

选择 $w=\overline a/\alpha$ 即有 $K_w(z)=e^{az}$，用 $\|K_w\|_\alpha^2=e^{\alpha|w|^2}$ 得到同一答案。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

令 $F=\sum c_ne_n$，则 $F'(0)=\sqrt\alpha\,c_1$；上界因此是 $\sqrt\alpha\,\|F\|_\alpha$，在非零函数中只有 $c_n=0$ 对 $n\ne1$ 时取等，也就是 $F$ 是 $z$ 的非零倍数。一般点的表示向量是 $J_w(z)=\alpha z e^{\alpha z\overline w}$，因为它的 $e_n$ 系数为 $\overline{e_n'(w)}$。置 $x=\alpha|w|^2$，则

$$
\|J_w\|_\alpha^2=\sum_{n\ge1}|e_n'(w)|^2
=\alpha\sum_{j\ge0}\frac{(j+1)x^j}{j!}
=\alpha(1+x)e^x.
$$

因此该向量属于空间，系数配对给出 $F'(w)=\langle F,J_w\rangle_\alpha$。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

$u\overline v=-iab$，所以 $T_aT_{ib}=e^{i\alpha ab}T_{a+ib}$，而 $T_{ib}T_a=e^{-i\alpha ab}T_{a+ib}$。换序关系是 $T_aT_{ib}=e^{2i\alpha ab}T_{ib}T_a$。例如 $a=1$、$b=\pi/\alpha$ 都非零，但换序相位为一。此时每个乘积相对于 $T_{a+ib}$ 的相位其实是 $-1$，不应混为一谈。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

$\langle F,k_w\rangle_\alpha=e^{-\alpha|w|^2/2}F(w)$，因子处处非零。因此与所有核正交意味着函数处处为零。即使只要求实轴上的这些核，$F$ 也在整条实轴消失；实轴在复平面内有聚点，由全纯恒等定理仍有 $F=0$。有限多个实点则不能这样推，例如乘上这些点所对应的一次因子的有限乘积即可消失。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

合并两个 Gauss 因子，得

$$
\mathcal B h_0(z)=\pi^{-1/2}e^{-z^2/2}\int_{\mathbb R}e^{-x^2+\sqrt2xz}\,dx.
$$

对 $z$ 为实时，完成平方并平移实变量算出积分为 $\sqrt\pi e^{z^2/2}$。两边对 $z$ 都是整函数：积分的每一阶导数在紧集内都被一个 Gauss 权乘多项式控制。由恒等定理，公式延伸到复参数，无需让积分线离开实轴。所以 $\mathcal B h_0=1$。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

$h_1=\sqrt2 xh_0$，所以 $\partial_x h_1=\sqrt2(1-x^2)h_0$。于是 $Ah_1=h_0$、$A^\dagger h_1=(2x^2-1)h_0=\sqrt2 h_2$，其中 $H_2(x)=4x^2-2$。在整函数一侧，$\partial_z z=1$，而 $z\cdot z=z^2=\sqrt2(z^2/\sqrt{2!})$，得到相同的两个归一化系数。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

设 $e_n(z)=z^n/\sqrt{n!}$。有 $e_0'=0$、$e_n'=\sqrt n\,e_{n-1}$（$n\ge1$）以及 $ze_n=\sqrt{n+1}\,e_{n+1}$。对整函数级数可局部逐项求导，故根据上一章的范数判据

$$
\|F'\|_1^2=\sum_{n\ge1}n|c_n|^2,\qquad
\|zF\|_1^2=\sum_{n\ge0}(n+1)|c_n|^2.
$$

这里下标 $1$ 指 Gauss 参数 $\alpha=1$，不是 $L^1$ 范数。因为已有 $\sum |c_n|^2<\infty$，两者同时有限；有限时 $\|zF\|_1^2-\|F'\|_1^2=\|F\|_1^2$。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

$p=0$ 时 $\zeta=q/\sqrt2$，所以输出 $e^{qz/\sqrt2-q^2/4}$；沿实 $z$ 这是正实数。$q=0$ 时 $\zeta=-ip/\sqrt2$，输出 $e^{ipz/\sqrt2-p^2/4}$；沿实 $z$ 有固定模 $e^{-p^2/4}$，而当 $p\ne0$ 时相位随 $z$ 变化。$p=0$ 的退化情形不振荡。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

内积为 $e^{ipq/2}\int f(x)\overline{h_0(x-q)}e^{-ipx}\,dx$。固定 $q$，乘积是 $L^1$ 函数，由 Cauchy–Schwarz 控制；也是 $L^2$ 函数，因为 $h_0$ 有界。对于采用 $e^{-ipx}$ 的 Fourier 变换，Parseval 给出

$$
\frac1{2\pi}\int_\mathbb R|\langle f,U_{q,p}h_0\rangle|^2\,dp
=\int_\mathbb R |f(x)|^2|h_0(x-q)|^2\,dx.
$$

对 $q$ 积分，用 Tonelli 交换非负被积函数。内层有 $\int |h_0(x-q)|^2\,dq=\|h_0\|_2^2=1$，剩下 $\|f\|_2^2$。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

方程的指标多项式为 $r(r-1)-r+3=r^2-2r+3$，两根是 $1\pm i\sqrt2$。系数没有正次项，递推的归一化解析因子均为一，故取 $y_\pm=z^{1\pm i\sqrt2}$。逆时针绕原点一次使 $\log z$ 增加 $2\pi i$，两个乘子是 $e^{2\pi i(1\pm i\sqrt2)}=e^{\mp2\pi\sqrt2}$，一个模小于一，一个模大于一。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

$D(r)=r(r-1)+r/2=r(r-1/2)$，根为 $0,1/2$，差非整数。递推简化为 $a_n=-a_{n-1}/D(r+n)$。对 $r=0$，$D(1)=1/2$、$D(2)=3$，所以 $a_1=-2,a_2=2/3$。对 $r=1/2$，$D(3/2)=3/2$、$D(5/2)=5$，得到 $a_1=-2/3,a_2=2/15$。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

$W'=y_1y_2''-y_1''y_2$。把 $y''=-p(z)y'/z-q(z)y/z^2$ 代入，含 $q$ 的两项相消，得到 $W'=-(p(z)/z)W$。设 $H'(z)=(p(z)-p_0)/z$、$H(0)=0$，这是全纯原函数，故

$$
W=C z^{-p_0}e^{-H(z)}
$$

在固定分支上成立。由指标方程的根和关系，$r_1+r_2-1=-p_0$，与 86.4 一致；对归一化的两条 Frobenius 解，首系数给 $C=r_2-r_1$。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

在通常形式中 $Q(z)=z^{-3}$，故 $z^2 Q(z)=z^{-1}$ 无法在零点全纯延拓，不是至多正则奇异。若 $y=z^r A$ 且 $A(0)\ne0$，把方程乘 $z^3$ 后变成 $z^3y''+y=0$。第一项除去共同的 $z^r$ 后至少有一个 $z$ 因子；第二项除去 $z^r$ 后常数项是 $A(0)\ne0$。因此无法消去常数项，不存在这种解。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

指标多项式 $D(r)=r(r-1)$，所以根为 $0,1$。从 $r=0$ 开始时，第一个递推式是 $D(1)a_1=-a_0=-1$，左侧为零，不相容。用 $r=1$ 时 $D(1+n)=n(n+1)\ne0$ 对所有 $n\ge1$，故得到收敛的归一化解。被排除的是一个特定形状的纯级数，不是线性方程的第二条独立解；它可以含对数。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

$p=-1,q=0$，指标多项式为 $r(r-2)$，取 $y_1=z^2$，于是 $A=1$、$H=0$、$B=1$。$m=2$ 时 $J'=z^{-3}$，可取 $J=-z^{-2}/2$，所以 $y_2=-1/2$，基本解亦可写为 $z^2,1$。两者都单值，绕行矩阵是单位矩阵。标准形式中的 $P(z)=-1/z$ 在原点有真正的极点，因而原点不是常点；没有对数只因为留数系数 $b_2$ 为零。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

$p_0=1,q_0=0$，所以 $D(r)=r^2$ 有重根 $0$。按递推，$a_1=-1$，故 $A=1-z+O(z^2)$。$H=0$，$B=A^{-2}=1+2z+O(z^2)$，$m=0$ 时 $J'=z^{-1}+2+O(z)$。取积分常数零，$J=\log z+2z+O(z^2)$。绕行中 $y_1$ 不变，$y_2$ 变为 $y_2+2\pi i y_1$。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

$D(\lambda)=\lambda^2-1$，$r_+=1$。由于非零高次系数只有 $q_2=1$，$D(2)a_1=0$、$D(3)a_2=-1$，故 $a_1=0,a_2=-1/8$，并且奇次系数继续全零。由 $H=0$ 得 $B=A^{-2}=1+z^2/4+O(z^4)$，即 $b_2=1/4$。$m=2$ 时 $J$ 的领先项是 $-z^{-2}/2$，因此 $y_2$ 的领先项为 $-1/(2z)$。$\lambda=1$，按章节列约定，绕行矩阵为

$$
\begin{pmatrix}1&\pi i/2\\0&1\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

$r_+=1$，$D(2)=2$，$q_1=1$，所以 $a_1=-1/2$，$A(z)=1-z/2+O(z^2)$。因 $H=0$，有 $B=1+z+O(z^2)$。$m=1$，被积式 $J'=z^{-2}B$ 的留数是 $b_1=1$，不能消除对数。第二条解含 $y_1\log z$；若尝试从较小的根 $0$ 出发构造纯级数，第一步需满足 $0\cdot a_1=-1$，这正是同一个不可消除障碍。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

原来 $y_2$ 的领先项是 $-(1/m)z^{r_-}$，因此取 $\tilde y_2=-m y_2$。它的对数项为 $-m b_m y_1\log z$，Wronskian 也线性地乘 $-m$。若不缩放，只给 $J$ 加常数 $c$，则 $y_2$ 变为 $y_2+c y_1$。$J'$、降阶留数、对数系数、Wronskian 和 $z^{r_-}$ 的领先系数均不变；变化的只是另一项齐次解的系数。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

这里 $\lambda=1/2,a=1,b=0$。代入

$$
A=\frac{1}{1/2-1/4}=4,\qquad
B=\frac{2\cdot4\cdot(1/2)\cdot1}{1/2-1/8}
=\frac{32}{3}.
$$

因此归一化坐标的前几项为 $h(z)=z+4z^2+(32/3)z^3+O(z^4)$。将此代回方程的两侧，二次与三次项分别相同；能取这一实际坐标的理由来自局部一致收敛证明。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

令 $b=a/(1-\lambda)$，$h(z)=z/(1+bz)$，则

$$
h(f(z))=\frac{\lambda z}{1+(a+b\lambda)z}
=\frac{\lambda z}{1+bz}=\lambda h(z).
$$

因为 $h^{-1}(w)=w/(1-bw)$，所以在局部共轭范围内

$$
f^{\circ n}(z)=\frac{\lambda^n z}{1+b(1-\lambda^n)z}
=\frac{\lambda^n z}{1+a(1-\lambda^n)z/(1-\lambda)}.
$$

也可以将分母的系数看成 $a(1+\lambda+\cdots+\lambda^{n-1})$ 并直接归纳迭代；两种算法应得到同一个表达式。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

$g/b$ 满足零点取零、导数为一，以及同一线性化方程。所以由归一化唯一性，$g/b=h$，即 $g=bh$。非零常数 $b$ 只改变坐标的整体复尺度，不改变新坐标中的乘子 $\lambda$ 或原函数的局部迭代。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

$f'(0)=2\ne0$，逆函数定理给局部逆 $q$，$q(0)=0,q'(0)=1/2$。对 $q$ 用 88.2 得全纯可逆坐标 $h$，满足 $h(q(w))=\tfrac12 h(w)$。对充分小的 $z$ 令 $w=f(z)$，于是 $q(f(z))=z$，给出 $h(f(z))=2h(z)$。推导要求 $z,f(z)$ 都在相应的坐标邻域；正向扩张的轨道可能离开这个邻域，所以局部方程没有提供后续全局定义或行为的保证。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

若 $h'(0)=1$，则 $h$ 在零点附近单射。方程 $h(z+z^2)=h(z)$ 迫使 $z+z^2=z$ 对附近所有 $z$ 成立，不可能。另一方面设 $h(z)=h(0)+z+Az^2+O(z^3)$，则左侧二次系数为 $1+A$，右侧二次系数为 $A$，要求 $1=0$。这个例子直接展示了中性乘子时的共振障碍。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

$d=3,a=4$，线性尺度 $\beta$ 需满足 $\beta^2=4$，故只有 $\beta=2$ 或 $-2$。当 $\Phi(z)=2z$，左侧 $2\cdot4z^3=8z^3$，右侧 $(2z)^3=8z^3$；当 $\Phi(z)=-2z$，双方均为 $-8z^3$。所以两者都是正确的线性坐标，恰相差二次根单位 $-1$。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

$L(z)=\log(1+cz)=cz-c^2z^2/2+O(z^3)$，且 $L(f(z))=cz^2+O(z^3)$。从第二次迭代开始，$f^{\circ k}(z)=O(z^4)$，它们对二次项无贡献。于是

$$
U(z)=\frac{c}{2}z+\left(-\frac{c^2}{4}+\frac c4\right)z^2+O(z^3).
$$

再展开 $ze^U$，指数的二阶项多一个 $(c/2)^2/2=c^2/8$，得到

$$
\Phi(z)=z+\frac c2 z^2+\left(\frac c4-\frac{c^2}{8}\right)z^3+O(z^4).
$$

首项导数正好为一。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

记 $a z^d$ 为 $f$ 的首项，$\beta=\Phi'(0),\gamma=\Psi'(0)$。对两个共轭方程比较最低阶系数，得 $\beta^{d-1}=\gamma^{d-1}=a$，所以 $\omega=\gamma/\beta$ 满足 $\omega^{d-1}=1$。由于 $\omega^d=\omega$，将 $\Psi$ 除以 $\omega$ 仍满足同一个共轭方程，且零点导数变成 $\beta$。用相同的首项归一化将两个坐标化到 89.3 的唯一标准坐标，得 $\Psi/\omega=\Phi$。因此它们只相差该根单位乘子。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

反复代入，若第 $n$ 步是 $a^{E_n}z^{d^n}$，下一步就是 $a^{1+dE_n}z^{d^{n+1}}$，且 $E_0=0$。解整数递推 $E_n=(d^n-1)/(d-1)$，故

$$
f^{\circ n}(z)=a^{(d^n-1)/(d-1)}z^{d^n}.
$$

这里指数为非负整数，故无需选择根或对数。若取 $\beta^{d-1}=a$、$\Phi(z)=\beta z$，由幂迭代得到 $f^{\circ n}(z)=\beta^{d^n-1}z^{d^n}$；利用 $d-1$ 整除 $d^n-1$，该式与前一式完全相同且不依赖根的选择。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

假如 $h(0)=0,h'(0)=1$，它在零点附近单射。若再有 $h(f(z))=0$，因为 $h(0)=0$，就会迫使 $f(z)=0$ 在一个邻域内恒成立，与首个非零系数 $a$ 矛盾。正确的局部形式是找 $\Phi'(0)=\beta\ne0$、$\beta^{d-1}=a$ 的坐标，使 $\Phi(f(z))=\Phi(z)^d$；乘子退化时应保留第一个非零次数，而不是把非线性函数共轭成常数函数。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**解答。** 取任意 $\lambda$ 满足 $\lambda^k=-1/a$，作 $z=\lambda\zeta$。则

$$
\lambda^{-1}f(\lambda\zeta)=\zeta+a\lambda^k\zeta^{k+1}+O(\zeta^{k+2})
=\zeta-\zeta^{k+1}+O(\zeta^{k+2}).
$$

规范坐标中的吸引方向为 $\omega_j=e^{2\pi ij/k}$，所以原坐标中方向为 $\lambda\omega_j$ 的方向，其轨道首项为 $\lambda\omega_j(kn)^{-1/k}$。若换取另一个 $\lambda$，它只相差一个 $k$ 次单位根，因而方向集合不变。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**解答。** 有 $f(z)/z=1-z^2+c z^3+O(z^4)$，取负二次幂得

$$
(f(z)/z)^{-2}=1+2z^2-2c z^3+O(z^4).
$$

因此 $F(w)=w(1+2z^2-2c z^3+O(z^4))=w+1-cz+O(z^2)$。因为 $z=z_j(w)=\omega_j(2w)^{-1/2}$，在所选分支上

$$
F_j(w)-w-1=-c\,\omega_j(2w)^{-1/2}+O(|w|^{-1}).
$$

若 $c\ne0$，首个修正为 $|w|^{-1/2}$ 量级；若 $c=0$，误差为 $O(|w|^{-1})$，不能仍声称前一首项非零。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**解答。** 记 $a=\operatorname{Re}w_0>R$。由增量估计与实部界，逐项求和得

$$
|w_n-w_0-n|\le C\sum_{r=0}^{n-1}(a+r/2)^{-1/k}.
$$

函数 $s\mapsto(a+s/2)^{-1/k}$ 正且单调减，可用首项加积分从上估计此和。$k=1$ 时其积分为 $2\log(a+n/2)-2\log a$，故为对数级；$k>1$ 时其积分从零到 $n$ 为

$$
\frac{2k}{k-1}\left((a+n/2)^{1-1/k}-a^{1-1/k}\right),
$$

故为 $O(n^{1-1/k})$。两种情况除以 $n$ 都趋于零，且 $w_0/n\to0$，所以 $w_n/n\to1$。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**解答。** 若 $w=1/z$，有 $1/f_1(z)=w+1$。因此在保证各步有定义的吸引花瓣内，$w_n=w_0+n$，于是

$$
f_1^{\circ n}(z)=\frac1{1/z+n}=\frac{z}{1+nz}.
$$

对任意给定正实小 $z$，分母始终非零且 $nf_1^{\circ n}(z)=nz/(1+nz)\to1$。在其他初值上必须先保证迭代不遇到分母零点，不能仅凭代数式说所有初值都生成局部吸引轨道。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**解答。** 设局部反函数为 $g(z)$，由 $f'(0)=1$ 得 $g'(0)=1$。原关系 $f(g(z))=z$ 意味着 $g(z)-z=g(z)^{k+1}+O(g(z)^{k+2})$。又 $g(z)=z+O(z^2)$，所以 $g(z)=z+z^{k+1}+O(z^{k+2})$。令 $\lambda=e^{\pi i/k}$，因 $\lambda^k=-1$，$\lambda^{-1}g(\lambda z)=z-z^{k+1}+O(z^{k+2})$。因此 $g$ 的吸引方向为 $\lambda\omega_j=e^{(2j+1)\pi i/k}$，而 $f$ 的吸引方向为 $e^{2\pi ij/k}$，两组角度相间 $\pi/k$，交替排列。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**解答。** 令 $u=w^{-1}$，则

$$
(1-u+bu^2+O(u^3))^{-1}=1+u+(1-b)u^2+O(u^3).
$$

从而 $F(w)=w+1+c/w+O(|w|^{-2})$。在右半平面用直线路径积分计算，$\operatorname{Log}F(w)-\operatorname{Log}w=1/w+O(|w|^{-2})$。所以

$$
H_\alpha(F(w))-H_\alpha(w)-1=\frac{c-\alpha}{w}+O(|w|^{-2}).
$$

选择 $\alpha=c$ 恰消去一阶不可直接求和的尾项。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**解答。** 因 $s\mapsto(a+s/2)^{-2}$ 正且单调下降，用首项加连续积分估计离散和：

$$
\sum_{n=0}^\infty(a+n/2)^{-2}
\le a^{-2}+\int_0^\infty(a+s/2)^{-2}\,ds
=a^{-2}+2/a.
$$

从 $\operatorname{Re}F^{\circ n}(w)\ge a+n/2$（$a=\operatorname{Re}w$）及 $|E(v)|\le C/(\operatorname{Re}v)^2$，有 $|\Phi(w)-H(w)|\le C(a^{-2}+2/a)$。在 $H_R$ 中 $a>R$，这就是全域统一的 $O(1/a)$，并同时给紧集上一致收敛所需的级数控制。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**解答。** 有限和望远镜消去：

$$
H(w)+\sum_{r=0}^{n-1}E(F^{\circ r}(w))=H(F^{\circ n}(w))-n.
$$

取极限可得 $\Phi(w)$，从而

$$
\Phi(F(w))=\lim_{n\to\infty}(H(F^{\circ(n+1)}(w))-n)=\Phi(w)+1.
$$

若 $\Psi$ 也满足同一方程和规范，令 $D=\Psi-\Phi$，则 $D(F^{\circ n}(w))=D(w)$。另一方面轨道实部趋于无穷，由 $\Psi-H\to0$ 与 $\Phi-H\to0$ 得左端趋零，所以任意 $w$ 都有 $D(w)=0$。若两函数只相差一个与初值无关的规范常数，不能借这一证明断言差为零。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**解答。** 若 $|G(w)|\le C/(\operatorname{Re}w)$，当 $a=\operatorname{Re}w>2R$ 时，在圆周 $|\zeta-w|=a/2$ 上有 $\operatorname{Re}\zeta\ge a/2$，故 $|G(\zeta)|\le2C/a$。由 Cauchy 公式，

$$
|G'(w)|\le(2C/a)/(a/2)=4C/a^2.
$$

因此 $|\Phi'(w)-1|\le|c|/a+4C/a^2$。取 $R'$ 足够大使这一上界不超过 $1/2$。对半平面内任意 $v,w$，直线段也在其中，积分得

$$
|\Phi(w)-\Phi(v)-(w-v)|\le |w-v|/2.
$$

使用三角不等式与反三角不等式，便得到 $|w-v|/2\le|\Phi(w)-\Phi(v)|\le3|w-v|/2$，因此单叶。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**解答。** 展开 $f(z)=z-z^2+z^3+O(z^4)$ 得 $b=1,c=0$。此时 $F(w)=w+1$、$H(w)=w$，故 $E=0,\Phi(w)=w$（按本章的规范）。因此 $w_n=w_0+n$、$z_n=1/(n+w_0)$，直接展开为

$$
z_n=\frac1n-\frac{w_0}{n^2}+O(n^{-3}).
$$

与一般结果中取 $c=0,\Phi(w_0)=w_0$ 完全吻合。这里要求初值在吸引花瓣内以确保整个局部轨道符合构造。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**解答。** 展开 $f^2=\lambda^2z^2+2\lambda a_2z^3+O(z^4)$ 及 $f^3=\lambda^3z^3+O(z^4)$，代入 $h(f)=f+b_2f^2+b_3f^3+\cdots=\lambda h$。比较二、三次项：

$$
(\lambda^2-\lambda)b_2=-a_2,\qquad
(\lambda^3-\lambda)b_3=-a_3-2\lambda a_2b_2.
$$

若 $\lambda\ne0$（本章单位圆条件自动保证），这两式分别需要 $\lambda\ne1$ 与 $\lambda^2\ne1$ 才能无条件通过除法唯一求出系数。共振分母为零时，必须检查右端是否为零；即使满足，也不能由该阶等式唯一求出系数。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**解答。** 对给定的 $f$ 且 $\lambda$ 不是单位根，任意 $n\ge2$ 都有 $\lambda^{n-1}-1\ne0$，故 $(\lambda^n-\lambda)b_n=-a_n-B_n$ 唯一确定 $b_n$，且 $B_n$ 只含已知的低阶 $b_j$。从 $b_1=1$ 开始归纳，即得唯一形式解。若形式解在某个正半径内收敛，则在充分小的圆盘内，$f(z)$ 落在 $h$ 的收敛圆盘中且复合级数合法，形式恒等式变成解析恒等式。由于 $h'(0)=1\ne0$，逆函数定理保证它为零点附近的全纯坐标。方程 $h\circ f=\lambda h$ 正是该坐标下的线性旋转关系。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**解答。** 令 $h=z+c_2z^2+c_3z^3+O(z^4)$。二次系数的分母为 $\lambda^2-\lambda=2$，故 $c_2=-a/2$。又 $[z^3]f^2=-2a$，三次等式为

$$
(\lambda^3-\lambda)c_3=-b-c_2(-2a)=-b-a^2.
$$

因 $\lambda=-1$ 导致 $\lambda^3-\lambda=0$，所以相容条件为 $b=-a^2$。若不成立则无归一化形式解；即便相容，这一步也未给出 $c_3$ 的唯一值，还需考虑更高阶的条件。它是二阶旋转的真实共振例子。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**解答。** 定义 $h=(1/q)\sum_{j=0}^{q-1}\lambda^{-j} f^{\circ j}$。有限迭代都可将零点邻域缩小到公共定义域，因而该有限和全纯。由于 $f^{\circ j}(0)=0$，有 $h(0)=0$；链式法则给 $(f^{\circ j})'(0)=\lambda^j$，所以

$$
h'(0)=\frac1q\sum_{j=0}^{q-1}\lambda^{-j}\lambda^j=1.
$$

另一方面

$$
h(f(z))=\frac{\lambda}{q}\sum_{k=1}^{q}\lambda^{-k}f^{\circ k}(z)
=\frac{\lambda}{q}\sum_{k=0}^{q-1}\lambda^{-k}f^{\circ k}(z).
$$

这里最后一个和把 $k=q$ 项重标为 $k=0$，因为 $f^{\circ q}(z)=z$ 且 $\lambda^{-q}=1$。故得到 $h\circ f=\lambda h$，并且 $h$ 有局部全纯逆。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**解答。** 对 $\lambda=e^{2\pi i\alpha}$，$|\lambda^n-\lambda|=2|\sin(\pi(n-1)\alpha)|$。设 $s$ 为 $(n-1)\alpha$ 到最近整数的距离，则 $0\le s\le1/2$，且 $|\sin(\pi(n-1)\alpha)|=\sin(\pi s)$。函数 $\sin u$ 在 $[0,\pi/2]$ 上凹，所以高于连结端点的弦 $(2/\pi)u$；也由积分或导数界知 $\sin u\le u$。因此有 $4s\le|\lambda^n-\lambda|\le2\pi s$。若某些 $n_j$ 使该分母极小，而右端未相应减小，则求出的 $b_{n_j}$ 可能很大，导致收敛半径受损；仅分母小还不足以断言，因为分子也可能小或为零。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**解答。** 由定义

$$
q_j\alpha=\sum_{i\le j}10^{N_j-N_i}+\sum_{i>j}10^{N_j-N_i}=p_j+\text{尾项}.
$$

前和是整数；由于严格递增的整数指数满足 $N_{j+1+r}\ge N_{j+1}+r$，尾项严格正且

$$
0<\sum_{i>j}10^{N_j-N_i}
\le 10^{N_j-N_{j+1}}\sum_{r\ge0}10^{-r}
=\frac{10}{9}10^{N_j-N_{j+1}}<2\cdot10^{N_j-N_{j+1}}.
$$

由选取 $N_{j+1}$ 的不等式知尾项趋零。若 $\alpha=A/B$ 且 $A,B$ 为整数、$B>0$，则 $q_j\alpha-p_j=(q_jA-Bp_j)/B$，分子是非零整数（因为尾项严格正）。因此其模至少为 $1/B$，与趋零矛盾，故 $\alpha$ 无理。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**解答。** 用 $|e^{i\theta}-1|\le|\theta|$，以及 $e^{2\pi i p_j}=1$，可得

$$
|\lambda^{q_j+1}-\lambda|=|\lambda^{q_j}-1|
=|e^{2\pi i(q_j\alpha-p_j)}-1|
\le2\pi|q_j\alpha-p_j|
<4\pi10^{N_j-N_{j+1}}<e^{-(q_j+1)^2}.
$$

非零性来自 $\alpha$ 无理，因为若左端为零，则 $q_j\alpha$ 为整数，与 $\alpha$ 无理矛盾。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**解答。** 对 $k\ge2$，$[z^n]f^k$ 是 $k$ 个因子所取次数之和为 $n$ 的所有项之和，而每个因子的次数至少一。因此单个因子若使用次数 $n$ 的 $a_nz^n$，总次数至少 $n+k-1>n$，不可能对第 $n$ 次系数有贡献。故 $B_n$ 只依赖此前确定的系数。对任意复数 $B_n$，三角不等式给 $1=|(B_n+1)-B_n|\le |B_n+1|+|B_n|$，因此至少其中之一不小于 $1/2$。分别对应选择 $a_n=1$ 或 $a_n=0$，从而在保持 $|a_n|\le1$ 的同时避免该阶分子的绝对值太小。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**解答。** 由给定估计，

$$
\limsup_{n\to\infty}|b_n|^{1/n}
\ge\lim_{j\to\infty}(e^{n_j^2}/2)^{1/n_j}
=\lim_{j\to\infty}e^{n_j}2^{-1/n_j}=+\infty.
$$

按 Cauchy–Hadamard 公式，收敛半径为零。若存在局部全纯线性化坐标 $\widetilde h$，导数非零，则用其导数进行缩放归一化（且方程在零点保证函数值为零），得到一个 Taylor 级数。它必须满足形式 Schröder 方程；非共振条件保证归一化解唯一，所以系数就是 $b_n$。全纯坐标有正的 Taylor 收敛半径，矛盾。这证明形式方程虽有唯一解，但无这样的解析坐标。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**解答。** 若 $f(z)=\lambda z$，$h(z)=z$ 直接满足 $h(f(z))=\lambda h(z)$，每个高阶系数都为零，故无论 $\lambda$ 有多小的非零分母，该形式解也收敛。逐阶构造的 $f$ 则在相同乘子下通过选择 $a_n$ 保证递推分子 $|a_n+B_n|\ge1/2$，从而沿极小分母子列使系数至少增长如 $e^{n_j^2}/2$，级数发散。二者说明小分母只提供潜在放大机制，而实际发散还需要分子及低阶耦合项的控制；并不能根据乘子单独断言每个映射都发散。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**解答。** 对 $p(z)=2z^3-z+3$，次数三、最高次系数二，其余系数绝对值的和为 $B=4$。因此

$$
R=\max\{2,2\cdot4/2,(4/2)^{1/2}\}=4.
$$

当 $|z|=r\ge4$，由一般估计 $|p(z)|\ge2r$。若在第 $N$ 次迭代时 $|p^{\circ N}(z)|\ge4$，则归纳得 $|p^{\circ(N+k)}(z)|\ge2^k|p^{\circ N}(z)|\ge4\cdot2^k$。这是充分而非必要的逃逸判据。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**解答。** $p(2)=2$，而 $p(-2)=2$，所以存在模恰为二的有界轨道，不能将半径条件写为 $|z|\ge2$。若起始模 $r_0>2$，则只要 $r\ge r_0$，

$$
|z^2-2|\ge r^2-2\ge r(r-1)\ge r(r_0-1).
$$

由于 $r_0-1>1$，新的模仍大于 $r_0$，且归纳可知第 $n$ 步模至少 $r_0(r_0-1)^n\to\infty$。这不要求 $R_c$ 的圆周本身全是逃逸点。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**解答。** $p(z)-z$ 仍是 $d\ge2$ 次多项式，代数基本定理保证至少一个固定点，该点轨道恒定，故 $K_p$ 非空。取一般逃逸半径 $R$，有

$$
K_p=\bigcap_{n\ge0}(p^{\circ n})^{-1}(\overline B(0,R)).
$$

理由是有界轨道不会达到逃逸半径，而右侧给轨道统一上界。闭集的原像闭，且 $n=0$ 的一项已经限制整集有界，故 $K_p$ 紧。由于删去或补上有限的第零个轨道点不改变有界性，$p(z)\in K_p$ 当且仅当 $z\in K_p$，得 $p^{-1}(K_p)=K_p$。因此 $p(K_p)\subset K_p$。反向对任意 $w\in K_p$，用满射性选一个 $z$ 满足 $p(z)=w$，由原像等式知 $z\in K_p$，于是 $w\in p(K_p)$。只在证明存在原像时需要使用满射性。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**解答。** 设 $L\subset A_\infty$ 紧。对每个 $z\in L$，选 $N_z$ 使 $|p^{\circ N_z}(z)|>R$。连续性给开邻域 $U_z$，其中相同严格式成立。取有限覆盖 $U_{z_1},\ldots,U_{z_m}$，令 $N_*=\max_j N_{z_j}$。任给 $w\in L$，至少位于某个覆盖邻域，故对 $n\ge N_*$，

$$
|p^{\circ n}(w)|\ge R2^{n-N_{z_j}}\ge R2^{n-N_*}.
$$

因此局部一致逃逸成立。若边界点 $z_0$ 有正规圆盘邻域 $U$，其中必有非空开子集 $U\cap A_\infty$。序列 $(p^{\circ n})$ 的正规子列极限在该开集恒为无穷，因此在连通的 $U$ 上只能恒为无穷；而 $z_0\in K_p$，其迭代模均被 $R$ 控制，矛盾。故任何边界点都不属于 Fatou 集，按定义属于 Julia 集。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**解答。** 方程 $w+w^{-1}=5/2$ 的两个解为 $2,1/2$，取 $w=2$。由平方迭代关系

$$
p^{\circ n}(5/2)=2^{2^n}+2^{-2^n}.
$$

第一轮是 $17/4$，第二轮为 $257/16$。亦可直接代入 $p(5/2)=25/4-2=17/4$，再平方减二得 $289/16-32/16=257/16$ 核对。显式公式趋向无穷，故 $5/2\in A_\infty$，不在填充 Julia 集或 Julia 集内。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**解答。** 令 $G_n=d^{-n}\log^+|p^{\circ n}|$，则逐点有 $G_{k+1}-G_k=d^{-k-1}\Delta(p^{\circ k})$，所以对 $m>n$，

$$
|G_m-G_n|\le M\sum_{k=n}^{m-1}d^{-k-1}
\le\frac{M}{(d-1)d^n}.
$$

此界与输入点无关且随 $n\to\infty$ 趋零，因此实值函数序列逐点 Cauchy，取点态极限 $G_p$ 后同一界给出一致收敛；连续性由一致极限保持。还可直接验证 $G_n(p(z))=dG_{n+1}(z)$，两边取极限，即得 $G_p(p(z))=dG_p(z)$。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**解答。** 记 $r=|z|$。当 $r\le1$，$\log^+r=0$，且 $|p(z)|\le r^2+2\le3$，所以 $0\le\Delta(z)\le\log3$。当 $1\le r\le2$，有

$$
-2\log r\le\Delta(z)\le\log(r^2+2)-2\log r
=\log(1+2/r^2),
$$

因此 $-\log4\le\Delta(z)\le\log3$。这里 $r^2+2\ge1$，故上界中的普通对数合法。当 $r\ge2$，有 $r^2/2\le r^2-2\le|p(z)|\le r^2+2\le3r^2/2$，从而

$$
-\log2\le\Delta(z)\le\log(3/2).
$$

综上可取 $M=\log4$，对所有复数均成立。次数 $d=2$，代入截尾公式得到 $|G_p(z)-G_n(z)|\le2^{-n}\log4$。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**解答。** 令 $p(z)=a z^d$，由归纳得 $p^{\circ n}(z)=a^{(d^n-1)/(d-1)}z^{d^n}$，因为指数满足 $b_{n+1}=1+db_n$，$b_0=0$。记 $r_a=|a|^{-1/(d-1)}$，则

$$
|p^{\circ n}(z)|=r_a\left(\frac{|z|}{r_a}\right)^{d^n}.
$$

当 $|z|\le r_a$ 时轨道有界，而 $|z|>r_a$ 时模趋于无穷。因此 $K_p$ 为以零为中心、半径 $r_a$ 的闭圆盘。对 $z\ne0$，

$$
G_n(z)=\max\{0,d^{-n}\log r_a+\log(|z|/r_a)\},
$$

故 $G_p(z)=\log^+(|z|/r_a)$，在零点也以连续定义为零。当 $|z|\to\infty$，$G_p(z)=\log|z|-\log r_a=\log|z|+\log|a|/(d-1)$，完全符合一般增长常数。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**解答。** 若 $z$ 逃逸，则存在 $N$ 使 $\log^+|p^{\circ N}(z)|>M/(d-1)$。由截尾界的 $n=0$ 情形，$G_p(p^{\circ N}(z))$ 严格正；函数方程给 $G_p(z)=d^{-N}G_p(p^{\circ N}(z))>0$。对每个逃逸点取邻域，使高次迭代在其中统一具有模大于一。此时 $G_n$ 在该邻域等于 $d^{-n}\log|p^{\circ n}|$，为调和函数。一致极限具有平均值性质，故 $G_p$ 也调和。填充集合内所有迭代值有界，所以 $G_p=0$ 于 $K_p$，在其内部当然也调和。$G_p$ 连续跨过 Julia 集且在边界为零，但我们并未断言它跨越整个边界仍为调和函数；否则由非负调和函数的最小值原理会发生矛盾。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**解答。** 由 $5/2=2+2^{-1}$，取 $w=2$。全部迭代值都大于一，故对所有 $n\ge0$，

$$
G_n(5/2)=\log2+2^{-n}\log(1+2^{-2^{n+1}}).
$$

取极限得 $G_p(5/2)=\log2$。由 $0\le\log(1+s)\le s$ 对 $s\ge0$ 成立，得误差

$$
0\le G_n(5/2)-G_p(5/2)\le 2^{-n}2^{-2^{n+1}}.
$$

$p(5/2)=17/4=4+4^{-1}$，所以其逃逸函数值为 $\log4=2\log2$，确实核对 $G_p(p(5/2))=2G_p(5/2)$。这个例子的具体误差率远优于未知轨道时的统一几何界。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**解答。** 由 $P_0=0$ 开始，

$$
P_1=c,\quad P_2=c^2+c,\quad P_3=c^4+2c^3+c^2+c,\quad
P_4=(c^4+2c^3+c^2+c)^2+c.
$$

四者的次数分别为 $1,2,4,8$，首项系数都是一。若 $P_n$ 为次数 $2^{n-1}$ 的首一多项式（$n\ge1$），则 $P_n^2$ 为次数 $2^n$ 的首一多项式，之后添加一次项 $c$ 不影响最高项，因此 $P_{n+1}$ 为次数 $2^n$ 的首一多项式。归纳起点 $P_1=c$ 成立，故一般公式得到证明。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**解答。** 若 $s=|c|>2$，则 $|P_2|=|c^2+c|\ge s(s-1)>s=R_c$。对于 $r\ge r_0:=|P_2|>R_c$，有 $|z^2+c|\ge r^2-s\ge r(r-1)\ge r(r_0-1)$，其中 $r_0-1>1$，所以后续迭代趋于无穷。当 $|c|\le2$，若任一迭代模 $r_0>2$，应用同样的估计及增长因子 $r_0-1>1$ 得逃逸。若所有模均不超过二，轨道有界。因而

$$
\mathcal M=\bigcap_{n\ge1}P_n^{-1}(\overline B(0,2)).
$$

各原像由连续性为闭集，$n=1$ 的原像已经有界，故交集紧。它包含 $c=0$（轨道恒零），所以非空。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**解答。** 实不动点解 $x^2-x+c=0$，在 $c\le1/4$ 时较大的根为 $\beta=(1+\sqrt{1-4c})/2$。当 $-2\le c\le1/4$，$\beta\in[1/2,2]$，所以 $c=\beta-\beta^2\ge-\beta$。对 $|x|\le\beta$ 有 $p_c(x)\in[c,\beta^2+c]=[c,\beta]\subset[-\beta,\beta]$。从零出发因区间不变，轨道有界。

当 $c=1/4$，$\beta=1/2$，从零出发所有项在 $[0,1/2]$ 内，且 $P_{n+1}-P_n=(P_n-1/2)^2\ge0$。因此实序列单调有界，有极限 $L$；取极限有 $L=L^2+1/4$，即 $(L-1/2)^2=0$，所以 $L=1/2$。它是乘子一的固定点，并非严格吸引乘子小于一的情形。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**解答。** 对实参数 $c=1/4+\varepsilon$，有 $P_{n+1}-P_n=(P_n-1/2)^2+\varepsilon\ge\varepsilon$，从 $P_0=0$ 归纳得 $P_n\ge n\varepsilon$。取

$$
N=\left\lfloor\frac2\varepsilon\right\rfloor+1,
$$

则 $P_N\ge N\varepsilon>2$，因而第 $N$ 轮或更早就已模超过二。由 96.2，这类参数不属于集合；若 $c>2$，直接用参数模判据更快。这是保守的迭代上界，不是精确首达次数：平方项往往提高增长速度，并且 $\varepsilon\to0$ 时该估计只给粗略的 $O(\varepsilon^{-1})$ 保证。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**解答。** 在每个 $|c|\le C$ 范围，由 96.4 的对数差界，

$$
|H_{n+1}-H_n|=2^{-n}|\log^+|P_n^2+c|-2\log^+|P_n||
\le2^{-n}B_C.
$$

因此从第 $n$ 项到极限的绝对差不超过 $\sum_{j=n}^\infty2^{-j}B_C=2^{-(n-1)}B_C$，且在该参数闭圆盘上一致。利用 $p_c^{\circ(n-1)}(c)=P_n(c)$，定义直接给 $H(c)=G_{p_c}(c)$。

若 $|c|\ge3$，所有 $|P_n(c)|\ge|c|$（$n\ge1$），故对任意 $n$，$|c/P_n(c)^2|\le1/|c|\le1/3$。对 $|v|\le1/3$，$1-|v|\le|1+v|\le1+|v|$，故 $|\log|1+v||\le 2|v|$。因而对每轮差 $|H_{n+1}-H_n|\le2^{-n}(2/|c|)$。初项 $H_1=\log|c|$，对 $n\ge1$ 求和，得 $|H-\log|c||\le2/|c|$，核对无穷远的增长常数为零。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**解答。** 吸引乘子小于一保证某小圆盘 $D_0$ 上 $F^{\circ n}(z)\to a$ 且正向不变。全盆地 $\mathcal A=\bigcup_{n\ge0}(F^{\circ n})^{-1}(D_0)$ 因而开。$U$ 为含 $a$ 的分支；对其中点的 $F$ 轨道有界，按模 $q$ 的余数分组可知原 $p$ 轨道也有界，所以 $U\subset K_p$，由后者紧得到有界性。$F(U)$ 连通、包含 $a$，且仍在 $\mathcal A$ 中，故 $F(U)\subset U$。

对紧集 $K\subset U$，若 $z_n\in U$ 且 $F(z_n)\in K$，利用全平面有界性取收敛子列 $z_n\to z\in\overline U$。因为 $F(z)\in K$，从 $z$ 的下一步开始轨道趋向 $a$，所以 $z\in\mathcal A$。开集 $\mathcal A$ 中围绕 $z$ 的小圆盘与 $U$ 相交，由连通分支的极大性得 $z\in U$，这证明原像紧。由非恒定全纯映射开性，$F(U)$ 在 $U$ 中开；对 $F(z_n)$ 在 $U$ 内有极限的情形，用同样的紧性论证得极限仍在 $F(U)$，故它在 $U$ 中闭。连通性与非空性给 $F(U)=U$。全证明只需 $U$ 连通、有界，不需单连通性。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**解答。** 若 $F$ 在 $U$ 无临界点，则每个目标点的有限个原像都存在全纯局部逆。先取互不交的逆像邻域，再缩小目标邻域使局部逆均有定义。如果无法排除其它原像，可取目标点趋于中心且对应原像均不在这些既定邻域内；proper 性给收敛子列，极限必须为中心的原像，却远离所有这些开邻域，矛盾。这给出覆盖性质。复合的各 $F^{\circ n}$ 仍为覆盖映射。对 $U$ 中以 $a$ 为中心的固定小圆盘，选择经过 $a$ 的逆支 $g_n$，由提升性质存在，因为此圆盘是单连通的。每个 $g_n$ 都映到有界 $U$ 中，由 Cauchy 估计有 $|g_n'(a)|$ 一致有界。但

$$
g_n'(a)=((F^{\circ n})'(a))^{-1}=\lambda^{-n}
$$

模趋于无穷，矛盾。如果 $\lambda=0$，本来就已有临界点，无须反设。因此存在 $z_*\in U$ 满足 $F'(z_*)=0$。复合导数乘积的至少一个因子为零，故某个 $p^{\circ j}(z_*)$（$0\le j<q$）为 $p$ 临界点；因 $F^{\circ n}(z_*)\to a$，其临界点轨道按模 $q$ 的相位趋于周期中的点。这就建立了原多项式的临界轨道结论。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**解答。** 不动点条件给 $c=a-a^2$，乘子为 $\lambda=2a$，故 $c=C(\lambda)=\lambda/2-\lambda^2/4$。吸引当且仅当 $|\lambda|<1$。若 $C(\lambda)=C(\mu)$，则

$$
0=C(\lambda)-C(\mu)=\frac14(\lambda-\mu)(2-\lambda-\mu).
$$

在开单位圆盘，$|\lambda+\mu|<2$，所以第二因子非零，得 $\lambda=\mu$。于是此参数化单叶。代入三个值：

$$
C(0)=0,\qquad C(1/2)=3/16,\qquad C(-1/2)=-5/16.
$$

各乘子模严格小于一，故相应参数具有吸引不动点，并由临界点原理属于 Mandelbrot 集。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**解答。** 直接展开得 $p_c^{\circ2}(z)-z=z^4+2cz^2-z+c^2+c$。两个二次因子相乘，

$$
(z^2-z+c)(z^2+z+c+1)=z^4+2cz^2-z+c^2+c,
$$

与原式相同。第二因子的根 $a,b$ 满足 $a+b=-1,ab=c+1$，且 $p_c(a)=-1-a=b$、$p_c(b)=a$。当 $c\ne-3/4$ 时判别式 $-4c-3$ 非零，故是不同的两点，周期精确为二。乘子为 $2b\cdot2a=4(c+1)$，所以吸引恰为 $|c+1|<1/4$。在 $c=-3/4$，第二因子为 $(z+1/2)^2$，唯一根负二分之一已是不动点，故不能将其误算为精确二周期。当 $c=-1$，第二因子为 $z(z+1)$，两点零与负一相互映射，乘子为零，验证超吸引二周期。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**解答。** 若 $c$ 实而开单位圆盘内存在乘子 $\lambda$ 给 $c=C(\lambda)$，由实系数有 $C(\overline\lambda)=C(\lambda)$，再由单叶性得 $\lambda=\overline\lambda$，所以 $\lambda\in(-1,1)$ 为实。$C'(\lambda)=(1-\lambda)/2>0$，参数区间恰为 $(C(-1),C(1))=(-3/4,1/4)$。二周期圆盘的实轴截面则是 $(-5/4,-3/4)$。这两个开区间不交，只在闭包端点负四分之三相接。第96章已证明 $\mathcal M\cap\mathbb R=[-2,1/4]$，故上述两个区间未覆盖的实参数为

$$
[-2,-5/4]\ \cup\ \{-3/4,\,1/4\}.
$$

这并不意味着这些参数都不吸引：它们只是没有落入所研究的两个严格吸引周期参数区间，其更高周期、临界或其他行为需另作分析。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**解答。** $|P(z)|=|z|^3$，所以 $U_R=D(0,R^{1/3})$，为一个连通圆盘。$P$ 的唯一零点为零，重数三；$P'=3z^2$ 的唯一零点也为零，重数二。由于 $R>0$，所有半径均正则。在 $U_R$ 内，$m=3$、$b_R=2$，于是 $m-b_R=1$，与实际分支数相同。对该分支映射次数就是三，$k-1=2$ 也给出正确的临界点计数。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**解答。** $P'(z)=3z^2-3$ 的零点为 $\pm1$，二者均为单根。临界值分别为 $P(1)=-2$、$P(-1)=2$，故唯一非正则的正半径为 $2$。当 $R=1$ 时，两个临界点均不在 $U_R$ 内，故 $N_R=3-0=3$。每个分支的映射次数为正整数，其和为三，所以三个分支次数各为一。当 $R=3$ 时，两临界点都在区域内，故 $N_R=3-2=1$，唯一分支映射次数为三。作为校验，$P$ 的三个零点为 $0,\pm\sqrt3$，均为单根，恰提供两种情形下的总次数三。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**解答。** 记分支为正向光滑简单曲线 $\gamma$（正则参数）。因半径正则，$P'(\gamma(t))\ne0$，故可写 $P(\gamma(t))=Re^{i\theta(t)}$ 并有 $P'(\gamma)\gamma'=i\theta' P(\gamma)$。全纯局部微分同胚保持方向，曲线内侧被送往 $|w|<R$，所以 $\theta'>0$。在完整的一圈中，$i\theta'$ 的辩角变化为零，$P(\gamma)$ 的辩角变化为 $2\pi k$，故

$$
\Delta\arg P'(\gamma)=2\pi k-\Delta\arg\gamma'=2\pi(k-1).
$$

最后一步使用正向光滑 Jordan 曲线切向转角为 $2\pi$。由于 $P'$ 是整函数且边界上无零点，由辩值原理，$P'$ 在内区域的零点数按重数为 $(2\pi)^{-1}\Delta\arg P'(\gamma)=k-1$。此处临界点的重数是导数零点的重数，而非映射局部次数本身。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**解答。** 设 $(p^{\circ n})'(z)=0$。展开链式法则得到 $\prod_{j=0}^{n-1}p'(p^{\circ j}(z))=0$，因此至少有一个 $j<n$ 使 $c_j=p^{\circ j}(z)$ 为 $p$ 的临界点。若 $z$ 的正向轨道有界，则 $c_j$ 的轨道作为它的尾部也有界。反过来，若任一这样的 $c_j$ 的轨道有界，则 $z$ 的轨道由有限前缀和该有界尾部构成，当然有界。事实上遇到的所有临界点都具有与原轨道相同的有界性。若 $p$ 的所有临界点轨道有界，就有 $p^{\circ n}$ 的所有临界点属于 $K_p$。选取 98.3 的共同正则逃逸半径 $R$，有 $K_p\subset\{|p^{\circ n}(z)|<R\}$。应用分支计数，该开区域含 $p^{\circ n}$ 的全部 $d^n-1$ 个导数零点，故只有一个分支，其闭包 $E_n$ 连通。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**解答。** 二次族唯一有限临界点为零。$c=0$ 时零为不动点，轨道有界，故填充 Julia 集连通。$c=-2$ 时临界轨道为 $0\mapsto-2\mapsto2\mapsto2$，此后恒为二，也有界，故连通。$c=1$ 时 $0\mapsto1\mapsto2$，之后实轨道满足 $x_{n+1}=x_n^2+1$；对 $x_n\ge2$，$x_n^2+1\ge x_n+1$，故 $x_n\to+\infty$。由临界轨道判据，此时填充 Julia 集不连通。三个判定只使用临界点有界性，没有把某个有限步计算误当作永久有界的证据。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**解答。** $C=9$，所以 $R=4$、$L=1/(2\sqrt{9-4})=1/(2\sqrt5)$。若 $r=|z|\ge4$，则 $|p_{-9}(z)|=|z^2-9|\ge r^2-9$。由于 $r^2-r-9$ 在 $r\ge4$ 递增，且在 $r=4$ 处值为三，得到 $|p_{-9}(z)|\ge r+3$，一步一步迭代后模至少线性递增并逃向无穷。对于 $|w|\le4$，$g_\pm(w)^2=w+9$，故 $|g_\pm(w)|\le\sqrt{13}$。对任意 $|v|=4$，反三角不等式给出 $|v-g_\pm(w)|\ge4-\sqrt{13}>0$。因此所求距离有下界 $4-\sqrt{13}$，实际上取 $w=4$ 及同方向边界点即可达到此下界。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**解答。** 如果 $g_+(w)=g_-(v)$，对等式应用 $p_c$ 得 $w=v$，此时 $h(w)=-h(w)$，迫使 $h(w)=0$，即 $w=c$。但 $|w|\le R<C=|c|$，矛盾。故第一层两个紧集不交。对不同的长 $n$ 词 $s,t$，取首个不同符号的位置 $j$。其不同符号及以后组成的紧集分别包含于第一层两个互不相交的分支内；由于共同前缀中的每层映射 $g_\pm$ 均为单射（具有左逆 $p_c$），经过共同前缀仍旧不交。另一方面每个分支在整个 $D$ 上的 Lipschitz 常数至多 $L$，并把 $D$ 映入自身。因此合成 $g_s$ 的常数至多 $L^n$。以 $\operatorname{diam}(D)=2R$ 得 $\operatorname{diam}(D_s)\le2RL^n$。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**解答。** 对 $\omega=(s_1,s_2,\ldots)$，由题二，其前缀紧集嵌套非空且直径趋零。紧性保证交非空，而任两交中点的距离不超过所有 $2RL^n$，因此相同。定义唯一交点为 $\pi(\omega)$，它在所有 $p_c^{-n}(D)$ 内，属于 $K_c$。反之，每个 $z\in K_c$ 必位于每层恰一个词的紧集内（各词不交）；下一层紧集包含于前缀紧集，故它们确定同一无限词 $\omega$。这给出满射；若两个词不同，首个不同位置的两个前缀紧集不交，故它们的交点不同，得到单射。

在乘积拓扑中，固定长度 $n$ 前缀的柱集形成开邻域基。两个在该柱集内的词的像距离至多 $2RL^n\to0$，因此 $\pi$ 连续。符号空间紧（逐坐标抽取子列，取对角线子列即证明序列紧，且它可度量），而 $K_c$ 为 Hausdorff，故 $\pi$ 的逆连续。任一符号串的任一前缀柱集还有别的串，所以没有孤立点；任两个不同串可用一个柱集及其补集分开，这两个集都开闭，故不存在含两点的连通子集。由同胚，$K_c$ 也具有这两种性质。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**解答。** 和左移共轭的动力系统中，第 $n$ 次迭代的不动点由任意长度 $n$ 的词重复得到，所以不动点数为 $2^n$。记精确周期 $d$ 的点数为 $a_d$，则 $2^n=\sum_{d\mid n}a_d$。逐个计算：

$$
a_1=2,\quad a_2=4-2=2,\quad
a_3=8-2=6,\quad a_4=16-2-2=12.
$$

每条精确四周期轨道包含四个互异的点，且由任一点正向迭代得到同一轨道，所以这十二个点分成 $12/4=3$ 条不同的轨道。这里不能把第 4 次迭代的全部十六个不动点都算作精确四周期点。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**解答。** 由第一题 $R=4$、$L=1/(2\sqrt5)$。设前八符号为 $s=(s_1,\ldots,s_8)$，则 $z=g_s(w)$，其中 $w=\pi(\sigma^8\omega)\in D$，而近似 $z_8=g_s(0)$。因此

$$
|z-z_8|\le L^8 |w|
\le\frac{4}{(2\sqrt5)^8}
=\frac{1}{40000}.
$$

每一层的 Lipschitz 界都与所选分支正负号无关，余下符号的点 $w$ 也总在半径四的圆盘内。因此这是对所有前缀及所有其后可能符号的同一误差上界，不需要知道无限词剩余部分。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**解答。** 完整逆轨道 $E$ 包含 $a$，且 $p^{-1}(E)\subset E$。对每个 $b\in E$，$p(z)-b$ 是次数 $d$ 的多项式，按重数有 $d$ 个根；不同目标 $b$ 的原像集合不交。若 $m_z$ 表示 $z$ 处局部映射次数，则

$$
d|E|=\sum_{z\in p^{-1}(E)}m_z
=|p^{-1}(E)|+\sum_{z\in p^{-1}(E)}(m_z-1)
\le|E|+d-1.
$$

最后一步使用 $m_z-1$ 是 $p'$ 的零点重数，而导数总零点重数为 $d-1$。因 $d\ge2$、$E$ 非空，得到 $|E|=1$，所以 $E=\{a\}$。由满射及原像包含，$p^{-1}(\{a\})=\{a\}$，因而 $p(z)-a$ 只有一个根 $a$，重数必为 $d$。故 $p(z)=a+c(z-a)^d$，其中 $c\ne0$。取半径 $\varepsilon>0$ 使 $|c|\varepsilon^{d-1}<1$，则 $|z-a|<\varepsilon$ 时 $|p(z)-a|<|z-a|$，轨道始终在此圆盘且趋向 $a$，故该圆盘包含于 $K_p$，$a$ 为内点。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**解答。** 对 $p(z)=z^3-1$，$p'(z)=3z^2$ 只有临界点零（重数二）。根据上一题，例外点如果存在，应当是重数 $d-1=2$ 的临界点且为不动点，因此只能是零。但 $p(0)=-1\ne0$，所以不存在有限例外点。对 $p(z)=2+(z-2)^4$，已有 $p^{-1}(\{2\})=\{2\}$，且 $p(2)=2$，因此二的完整逆轨道只有二，它为有限例外点。由于次数四的多项式至多有一个有限例外点，二就是唯一的有限例外点。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**解答。** 任取 $z\in J_p$，以及以 $z$ 为中心的开圆盘 $U$。若 $U$ 与 $\mathcal O^-(a)$ 不相交，那么对每个 $n\ge0$，函数 $p^{\circ n}$ 都漏掉其中的所有点：一旦 $p^{\circ n}(w)=b\in\mathcal O^-(a)$，存在 $k\ge0$ 满足 $p^{\circ k}(b)=a$，故 $w\in\mathcal O^-(a)$，矛盾。因 $a$ 不是例外点，逆轨道无限，特别有两个不同的有限值。应用漏两值的 Montel 定理，迭代函数族在 $U$ 上正规，与 $z\in J_p$ 矛盾。因此每个 $z$ 的任意邻域都与逆轨道相交，即 $J_p\subset\overline{\mathcal O^-(a)}$。再若 $a\in J_p$，它必非例外（有限例外点位于 $K_p$ 内部），完全不变性又推出 $p^{-n}(\{a\})\subset J_p$ 对每个 $n$ 成立。由 $J_p$ 闭得逆轨道闭包包含于 $J_p$，两包含得到等号。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**解答。** $K_p$ 非空且有界紧，故它是平面的非空真闭子集而不会同时开，边界 $J_p$ 非空。取 $a\in J_p$，它非例外，故完整逆轨道无限，而全部逆像均包含于 $J_p$，所以 $J_p$ 无限。若存在孤立点 $z$，取开圆盘 $U$ 使 $U\cap J_p=\{z\}$。任意 $a\in J_p$ 的逆轨道在 $J_p$ 中稠密并包含于 $J_p$，所以它必在 $U$ 中遇到点 $z$，即 $p^{\circ n}(z)=a$ 对某个 $n\ge0$。这表明 $J_p\subset\mathcal O^+(z)$，反向由不变性成立。取任一原像 $w$ 满足 $p(w)=z$，完全不变性给 $w\in J_p$，所以 $w=p^{\circ k}(z)$ 对某个 $k\ge0$。于是 $p^{\circ(k+1)}(z)=z$，$z$ 为周期点，故正向轨道（即整个 $J_p$）有限，矛盾。没有孤立点的结论成立。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**解答。** $p^{\circ n}(z)=z^{3^n}$，故第 $n$ 级逆像为

$$
z_{n,k}=2^{1/3^n}\exp(2\pi i k/3^n),\qquad k=0,\ldots,3^n-1.
$$

其模为 $2^{1/3^n}>1$（逐级趋于一），相邻角间距为 $2\pi/3^n\to0$。任取单位圆点，选择各级最接近其角度的逆像，则角误差及径向误差皆趋零，从而该圆点属于逆轨道闭包。另一方面，若逆轨道点列收敛，其指标 $n$ 若有有界子列，则相应点只来自有限集，可取常值子列，极限就是已有逆轨道点；否则可取 $n\to\infty$ 子列，极限模为一。故闭包不会再包含其他点，恰为逆轨道与单位圆之并。整个逆轨道及其闭包的点模均至少一，所以零不在闭包内。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**解答。** 令 $\pi(w)=w+w^{-1}=2\cos\theta$（$w=e^{i\theta}$），$D(w)=w^2$。则

$$
p(\pi(w))=(w+w^{-1})^2-2=w^2+w^{-2}=\pi(D(w)).
$$

所以 $\pi:S^1\to[-2,2]$ 给出半共轭，且 $\pi(w)=\pi(w^{-1})$，当 $w$ 不等于 $\pm1$ 时这两个点不同，因此不是单射。另取 $\varphi(t)=2\cos(\pi t)$、$0\le t\le1$，它是严格递减连续双射，逆连续。若 $t\le1/2$，有 $p(\varphi(t))=2\cos(2\pi t)=\varphi(2t)$；若 $t\ge1/2$，利用 $\cos(2\pi t)=\cos(\pi(2-2t))$，有 $p(\varphi(t))=\varphi(2-2t)$。故 $\varphi$ 给出帐篷映射与 $p$ 在区间上真正的拓扑共轭，而不是多对一关系。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**解答。** 令 $M=2^n$，则 $p^{\circ n}(\pi(w))=\pi(w^M)$。对于非零 $v,w$，若 $v+v^{-1}=w+w^{-1}$，乘 $v$ 并因式分解得到 $(v-w)(v-w^{-1})=0$。所以所求单位圆点满足 $w^{M-1}=1$ 或 $w^{M+1}=1$。两组根的大小分别是 $M-1,M+1$，且 $\gcd(M-1,M+1)=1$，所以公共根只有一，并集大小 $2M-1$。它在取倒数下不变，唯一自反元素为一（负一不是奇数次单位根）。其他 $2M-2$ 个根两两配对，每对对应同一个区间点；由上述等式因式分解知不同组对应点不同。于是得到 $1+(2M-2)/2=M$ 个不同的 $[-2,2]$ 内根。又方程 $p^{\circ n}(z)-z=0$ 为次数 $M$ 的多项式方程，按代数基本定理已有 $M$ 个不同根，因此这些根就是全部复根且均为单根。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**解答。** 不动点方程 $z^2-z-2=0$ 的根为 $2,-1$。导数 $p'(z)=2z$，故两乘子分别为 $4,-2$。第 2 次迭代的不动点数为 $2^2=4$，减去两个原不动点，剩下两个精确二周期点。直接计算

$$
\begin{aligned}
p^{\circ2}(z)-z&=(z^2-2)^2-2-z\\
&=z^4-4z^2-z+2\\
&=(z^2-z-2)(z^2+z-1).
\end{aligned}
$$

因此精确二周期点为 $(-1+\sqrt5)/2$ 与 $(-1-\sqrt5)/2$，它们不同于原不动点。若 $z$ 为第二因子的根，则 $z^2=1-z$，故 $p(z)=-1-z$，恰为另一根。二者组成一个精确二周期轨道。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**解答。** 设 $x=2\cos\theta$，$0<\theta<\pi$，且 $p^{\circ n}(x)=x$。由角度恒等式求导得到 $(p^{\circ n})'(x)=2^n\sin(2^n\theta)/\sin\theta$。因 $2^n\theta\equiv\pm\theta\pmod{2\pi}$，故乘子为 $\pm2^n$，模严格大于一。端点二是固定点，第 $n$ 次迭代导数为 $4^n$；另一端点负二不是周期点。因此任意有限周期点在其最小周期下的乘子模均大于一。另一方面，满足 $w^{2^n-1}=1$ 的单位根按角度等间隔分布，间距趋于零。任取 $x\in[-2,2]$，选 $w$ 使 $\pi(w)=x$，并用最近角度的上述单位根 $w_n$ 逼近 $w$，由 $\pi$ 连续可得 $\pi(w_n)\to x$。而 $\pi(w_n)$ 均满足 $p^{\circ n}(\pi(w_n))=\pi(w_n)$，故周期点稠密。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**解答。** 若 $U$ 为区间中非空相对开集，则 $\pi^{-1}(U)$ 为单位圆上的非空开集，包含某段开弧 $A$（角长度 $\ell>0$）。选择 $N$ 满足 $2^N\ell>2\pi$，则单位圆上的映射 $D^{\circ N}(w)=w^{2^N}$ 将 $A$ 送满整个单位圆。因此由半共轭，

$$
p^{\circ N}(U)\supset p^{\circ N}(\pi(A))
=\pi(S^1)=[-2,2].
$$

结合区间的正向不变性即得等号。针对 $U=(-1,1)$，因 $z^2\in[0,1)$，第一步恰给 $p(U)=[-2,-1)$；在该负区间平方得到 $(1,4]$，第二步为 $p^{\circ2}(U)=(-1,2]$。二者均不等于整体 $[-2,2]$。第三步中 $(-1,2]$ 的平方覆盖 $[0,4]$（已包含 $[0,2]$），故 $p^{\circ3}(U)=[-2,2]$。所以最小合适的次数为三。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

设 $\Theta$ 在 $[0,2\pi)$ 上均匀，则 $X=2\cos\Theta$ 的分布为 $\nu$。两半圈在余弦下的像相同，故对连续 $h$，

$$
\int h\,d\nu=\frac1\pi\int_0^\pi h(2\cos t)\,dt.
$$

在 $0<t<\pi$ 内换元 $x=2\cos t$；由于 $dx=-2\sin t\,dt=-\sqrt{4-x^2}\,dt$，

$$
\int h\,d\nu=\int_{-2}^{2}\frac{h(x)}{\pi\sqrt{4-x^2}}\,dx.
$$

该反常积分取 $h=1$ 后等于 $\pi^{-1}\int_0^\pi dt=1$。端点 $\pm2$ 的角度原像各只有一个点，均匀角度测度给它们零质量，故没有端点原子。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

记单位圆均匀角度测度为 $m$。对任意连续函数 $F$，

$$
\int F(w^2)\,dm(w)=\frac1{2\pi}\int_0^{2\pi}F(e^{2it})\,dt
=\frac1{4\pi}\int_0^{4\pi}F(e^{iu})\,du=\int F\,dm.
$$

最后一步用 $2\pi$ 周期性。于是平方映射保持 $m$。令 $\pi(w)=w+w^{-1}$；直接计算 $p(\pi(w))=w^2+w^{-2}=\pi(w^2)$。因而对任意连续 $h$，

$$
\int h(p(x))\,d\nu(x)=\int h(\pi(w^2))\,dm(w)
=\int h(\pi(w))\,dm(w)=\int h\,d\nu.
$$

连续函数决定紧实区间上的有限 Borel 测度，故 $p_*\nu=\nu$。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

令 $I_j=[2\pi j/M,2\pi(j+1)/M]$。把相关积分分解后，在第 $j$ 段取 $u=M\theta-2\pi j$，

$$
\frac{1}{2\pi}\int_0^{2\pi}G(M\theta)H(\theta)d\theta
=\frac{1}{2\pi}\int_0^{2\pi}G(u)\frac1M\sum_{j=0}^{M-1}H((u+2\pi j)/M)\,du.
$$

对 $u\in[0,2\pi]$，$t_j=(u+2\pi j)/M\in I_j$。而 $\bar H=M^{-1}\sum_j (M/(2\pi))\int_{I_j}H(t)\,dt$，所以

$$
|A_MH(u)-\bar H|\le \frac1M\sum_j\frac M{2\pi}\int_{I_j}|H(t_j)-H(t)|\,dt
\le\omega_H(2\pi/M).
$$

这对所有 $u$ 同时成立，正是一致误差界。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

取 $M=2^n,G(t)=g(2\cos t),H(t)=h(2\cos t)$。半共轭把目标相关积分化为上一题的左端。减去 $\bar G\bar H$ 后，由上一题，

$$
\left|\int g(p^{\circ n}(x))h(x)\,d\nu-\int g\,d\nu\int h\,d\nu\right|
\le \|G\|_\infty\omega_H(2\pi/2^n).
$$

连续 $H$ 在圆上均匀连续，故误差趋零。若 $h$ 为 $L$-Lipschitz，则 $|H(t)-H(s)|\le 2L|t-s|$，且 $\|G\|_\infty=\|g\|_\infty$，误差至多 $4\pi L2^{-n}\|g\|_\infty$。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

以角度表示 $x=2\cos t$，余弦整周期平均为零，余弦平方整周期平均为 $1/2$。故 $\int x\,d\nu=0,\int x^2\,d\nu=2$。又 $x=2Q_1(x)$，且 $Q_1(p^{\circ n}(x))=Q_{2^n}(x)$，所以

$$
\int p^{\circ n}(x)x\,d\nu=4\int Q_{2^n} Q_1\,d\nu
=\begin{cases}2,&n=0,\\0,&n\ge1.\end{cases}
$$

原因是第一种情况下频率同为一，第二种情况下两个正频率不同，正交积分等于零。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

第 $n$ 次迭代是 $z\mapsto z^{d^n}$。对单位圆点，不动点方程等价于 $z^{d^n-1}=1$。设 $D=d^n-1$，则它们恰为 $\exp(2\pi i j/D)$，$0\le j<D$，各不相同。对连续 $h$，取 $H(t)=h(e^{it})$，其等权平均与均匀角度积分之差至多 $\omega_H(2\pi/D)$，由逐格积分比较可得。这趋于零，故弱收敛。零虽也是每次迭代的不动点，但单项式的填充 Julia 集是闭单位盘，Julia 集是其边界单位圆，零在内部而不在 Julia 集上，不能计入这里的 Julia 周期点测度。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

$M=2^n$ 为偶数，$M-1,M+1$ 为互素奇数。两组单位根仅在 $1$ 处相交。映射 $\pi(w)=w+w^{-1}$ 的纤维由方程 $w^2-xw+1=0$ 给出，因此仅可能把一对互为倒数的根合并。每组内仅 $1$ 为自倒数根，$-1$ 不在这些奇数阶根集合中。若非 $1$ 的像从不同组重复出现，则相应的两个根相同或互为倒数，从而属于两组交集，矛盾。故每个像在两组求和中恰贡献两次，像共有 $M$ 个，等权平均就是两组和除以 $2M$。两组和分别除以各自根数后，是两种趋细网格上的角度 Riemann 平均，均趋向弧正弦推前积分。其凸组合的极限仍是这一积分。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

以 $a$ 表示保留点平均，$b$ 表示被删点平均（$q=0$ 时直接结论），原平均为 $(1-q/N)a+(q/N)b$。由于 $|a|,|b|\le\|h\|_\infty$，两种平均之差不超过 $2(q/N)\|h\|_\infty$。Chebyshev 第 $n$ 次迭代具有 $2^n$ 个不同不动点；若其最小周期小于 $n$，必为真因子 $k\le\lfloor n/2\rfloor$。因而删除点数至多 $\sum_{k=1}^{\lfloor n/2\rfloor}2^k<2^{\lfloor n/2\rfloor+1}$，比例趋零。上一题给出原平均极限为 $\int h\,d\nu$，删除后误差趋零且保留集合最终非空，故精确周期等权测度仍收敛至 $\nu$。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

长度 $k$ 的任意柱集由前 $k$ 个指定符号定义，概率为 $2^{-k}$；其左移原像是两个互不相交的长度 $k+1$ 柱集的并，因此概率为 $2\cdot2^{-(k+1)}=2^{-k}$。有限柱集生成乘积 Borel $\sigma$-代数，所以左移保持公平乘积概率。经符号同胚推前即得到 $p_c$ 不变概率。第 $n$ 次迭代不动点与所有长度 $n$ 的二元词一一对应，编码为该词无限重复。指定前 $k\le n$ 位后还有 $n-k$ 个自由符号，因此恰有 $2^{n-k}$ 个点对应这个前缀，等权比例为 $2^{-k}$。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

取长度 $n$ 的每个前缀柱集，在其像中任选代表点，令 $h_n$ 在该像上恒等于代表点的 $h$ 值。每个像的直径不超过 $2RL^n$，故 $|h-h_n|\le\omega_h(2RL^n)$。上一题说明两概率 $\mu_n,\nu_c$ 对这些柱集赋予同样质量，于是 $\int h_n\,d\mu_n=\int h_n\,d\nu_c$。三角不等式给出

$$
\left|\int h\,d\mu_n-\int h\,d\nu_c\right|\le2\omega_h(2RL^n).
$$

因为 $0<L<1$ 且连续函数在紧集上一致连续，右端趋于零。若 $h$ 为 $B$-Lipschitz，右端至多 $4BRL^n$。最小周期小于 $n$ 的点数至多 $\sum_{k=1}^{\lfloor n/2\rfloor}2^k$，相对于 $2^n$ 的比例趋零，故第三题删除估计说明限制为精确周期 $n$ 后仍有同一弱极限。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

设填充 Julia 集补集的一个连通分支 $V$ 有界。因补集开放，若 $\partial V$ 有点也在补集内，围绕该点可选连通小圆盘完全落在补集中，且此盘交到 $V$，便应包含于 $V$，与该点为 $V$ 的边界点矛盾。因此 $\partial V\subseteq K_p$。逃逸半径的性质给出所有 $p^{\circ n}$ 在 $K_p$ 上的一致模上界 $R$；最大模原理对有界域 $V$ 及每个 $p^{\circ n}$ 表明 $|p^{\circ n}|\le R$ 在 $V$ 内成立，所以每个 $z\in V$ 都有有界正向轨道，属于 $K_p$，矛盾。补集没有有界分支，而每个无界分支均交到连通的外部集合 $\{|z|>R\}$，因此只能有一个分支。若 $K_p$ 进一步连通，则在 Riemann 球面上 $\Omega=(\mathbb C\setminus K_p)\cup\{\infty\}$ 的补集正是连通的 $K_p$。由球面域单连通的拓扑判据，$\Omega$ 单连通。不能去掉 $\infty$ 后还直接使用这一结论。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

$K_p$ 非空，因为多项式 $p(z)-z$ 有复零点，即某个不动点。若 $K_p=\{a\}$，由完全不变性知 $p(a)=a$ 且 $p^{-1}(a)=\{a\}$。既然 $p$ 为首一次数 $d$ 的多项式，$p(z)-a$ 的全部 $d$ 个零点按重数都等于 $a$，于是 $p(z)=a+(z-a)^d$，但此时 $a+1$ 也是不动点，矛盾。故其至少两点。对连通 $K_p$，上一题给出球面外域单连通且补集至少两点。由 Riemann 映射定理，存在到单位圆盘的共形映射，可通过圆盘自同构令 $\infty$ 映为零。取其倒数得到外圆盘映射，固定无穷远且在无穷远有简单极点；通过旋转使 Laurent 首系数为正。若有两个如此归一化的映射，则它们复合成固定无穷远的外圆盘自同构，取倒数变成固定零的圆盘自同构。Schwarz 引理及对逆的应用说明该自同构为旋转，由首系数为正强制此旋转恒等。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

适当性说明 $|B(w)|\to1$ 当 $|w|\uparrow1$ 且收敛统一于角度；否则存在趋向圆盘边界的序列而其像落在某个严格内闭圆盘，违背该闭圆盘原像的紧性。由唯一零点及重数条件，$C(w)=B(w)/w^d$ 可在零点解析延拓且整个圆盘没有零点。于是 $C$ 和 $1/C$ 均解析，并且两者的模在 $|w|\uparrow1$ 时一致趋于一。对任意固定圆盘内点，分别在越来越大的内闭圆盘上应用最大模原理，得到 $|C(w)|\le1$ 和 $|1/C(w)|\le1$。因此 $|C|=1$ 恒成立，由开映射定理 $C$ 为常数 $\eta$，且 $|\eta|=1$，即 $B(w)=\eta w^d$。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

由完全不变性，$p:\Omega\to\Omega$；该映射适当，因为球面上的紧集原像紧，且目标为 $\Omega$ 的紧子集时所有原像仍属于 $\Omega$。对外域映射 $\Phi(z)=az+a_0+O(1/z)$（$a>0$），定义

$$
B(w)=\bigl[\Phi(p(\Phi^{-1}(1/w)))\bigr]^{-1}.
$$

它是将 $p$ 经 $\Phi$ 和倒数共轭到圆盘得到的适当映射，在零点解析延拓。因 $p^{-1}(\infty)=\{\infty\}$，唯一零点为零，且无穷远的局部次数为 $d$。更明确地 $\Phi^{-1}(1/w)=1/(aw)+O(1)$，再由 $p(z)=z^d+O(z^{d-1})$，分母的首项为 $a^{1-d}w^{-d}$，故

$$
B(w)=a^{d-1}w^d+O(w^{d+1}).
$$

由第三题 $B(w)=\eta w^d$，且 $\eta$ 模为一；比较首系数得 $\eta=a^{d-1}>0$，所以 $\eta=1,a=1$。将 $w=1/\Phi(z)$ 代回 $B(w)=w^d$，得到 $\Phi(p(z))=\Phi(z)^d$，并且 $\Phi(z)=z+O(1)$。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

对 $z\in A_\infty$，$p^{\circ n}(z)\to\infty$，因此由于 $\Phi(\zeta)=\zeta+O(1)$，有 $\log|\Phi(p^{\circ n}(z))|-\log|p^{\circ n}(z)|\to0$。由共轭，

$$
\log|\Phi(z)|=d^{-n}\log|\Phi(p^{\circ n}(z))|.
$$

让 $n\to\infty$，对充分大的 $n$，$\log|p^{\circ n}(z)|=\log^+|p^{\circ n}(z)|$，故极限为 $G_p(z)$。设 $\Psi=\Phi^{-1}$，则 $\log r>0$ 的等势线为 $\Psi(\{|w|=r\})$，因为 $\Psi$ 共形且在包含该圆的邻域解析、导数非零，像为光滑 Jordan 曲线。对 $w=re^{i\theta}$，$p(\Psi(w))=\Psi(w^d)=\Psi(r^d e^{id\theta})$，故像为半径 $r^d$ 的等势线，角度在模 $2\pi$ 意义下乘以 $d$。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

归一化外域逆映射满足 $\Psi(w)=w+b_0+O(1/w)$。因此 $H(\zeta)=\Psi(1/\zeta)-1/\zeta$ 在去心圆盘解析，且在零点附近趋于 $b_0$，故延拓解析。若 $1<|w|\le2$ 而 $\Psi(w)$ 无统一模界，则有序列 $\Psi(w_n)\to\infty$（球面意义）；这会由 $\Phi(z)=z+O(1)$ 得 $|w_n|=|\Phi(\Psi(w_n))|\to\infty$，矛盾。故 $H$ 在 $1/2\le|\zeta|<1$ 上有界，结合紧的内闭圆盘上的有界性，$H$ 全圆盘有界。由有界解析函数的径向极限定理，在几乎所有圆周方向有有限径向极限。令 $\zeta=r^{-1}e^{-i\theta}$，从 $1/\zeta=re^{i\theta}$ 知 $\Psi(re^{i\theta})$ 在几乎所有 $\theta$ 上有有限径向极限。其极限不可能属于 $K_p$ 的内部（因为 $\Psi$ 的值均在外域）。若属于外域，由 $\Phi$ 连续性，$\Phi(\ell(\theta))=\lim_{r\downarrow1} re^{i\theta}=e^{i\theta}$，也不可能。因此极限属于 $\partial K_p$。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

定义 $\mu_r=(\theta\mapsto\Psi(re^{i\theta}))_*m$、$\mu=\ell_*m$，其中 $m$ 为归一均匀角度概率。对于任意有界连续函数 $h$，$h(\Psi(re^{i\theta}))\to h(\ell(\theta))$ 几乎处处，而且绝对值由 $\|h\|_\infty$ 控制。支配收敛给 $\int h\,d\mu_r\to\int h\,d\mu$，故弱收敛。设 $T(\theta)=d\theta$（模 $2\pi$），由角度积分换元并分成 $d$ 个相同周期，$T_*m=m$。因此几乎每个 $\theta$ 及其 $T\theta$ 均有径向极限，利用 $p(\Psi(re^{i\theta}))=\Psi(r^d e^{id\theta})$，令 $r\downarrow1$ 得 $p(\ell(\theta))=\ell(T\theta)$ 几乎处处。对任意有界 Borel 函数，

$$
\int h\circ p\,d\mu=\int h\circ p\circ\ell\,dm
=\int h\circ\ell\circ T\,dm=\int h\circ\ell\,dm=\int h\,d\mu.
$$

所以 $p_*\mu=\mu$。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

对字符 $G=e^{ik\theta},H=e^{i\ell\theta}$，相关积分为

$$
\int e^{i(kd^n+\ell)\theta}dm=\mathbf1_{\{kd^n+\ell=0\}}.
$$

若 $k,\ell$ 固定，除二者均零外，这一指示在充分大 $n$ 后为零（若 $k=0$ 且 $\ell\ne0$ 则一直为零；若 $k\ne0$，$|kd^n|\to\infty$）。于是由线性性对三角多项式相关的极限为常数 Fourier 项之积，即两个平均之积。对 $G,H\in L^2(m)$，取三角多项式逼近 $G_0,H_0$。用 $T_*m=m$ 和 Cauchy–Schwarz，有

$$
\left|\int(G\circ T^n)H\,dm-\int(G_0\circ T^n)H_0\,dm\right|
\le\|G-G_0\|_2\|H\|_2+\|G_0\|_2\|H-H_0\|_2.
$$

该估计与 $n$ 无关，平均值误差亦由 $L^2$ 误差控制；先取 $n\to\infty$ 再令逼近任意精确，即得一般角度混合性。对有界 Borel $g,h$ 在 $J$ 上，取 $G=g\circ\ell,H=h\circ\ell$；上一题的半共轭可以迭代（取相应的满测度集合交），从而角度混合公式恰转为目标的 $\mu$ 相关极限。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

$L_z(\zeta)=\zeta[z-\Psi(1/\zeta)]$ 在零点由展开延拓且 $L_z(0)=-1$。对 $\zeta\ne0$，$L_z(\zeta)=0$ 等价于 $\Psi(1/\zeta)=z$；由于 $z$ 在外域且 $\Psi$ 为共形双射，唯一零点 $\zeta_0=1/\Phi(z)$ 位于圆盘内，并因共形映射导数非零而为单根。令 $1<r<|\Phi(z)|$、$R=1/r$。在半径 $R$ 圆周上无零点，Jensen 公式给

$$
\int\log|L_z(Re^{i\theta})|dm=\log|-1|+\log(R/|\zeta_0|)=\log R-\log|\zeta_0|.
$$

左侧为 $\log R+\int\log|z-\Psi(re^{-i\theta})|dm$；均匀角度在反向下不变，故 $\int \log|z-\xi|d\mu_r=-\log|\zeta_0|=\log|\Phi(z)|$。当 $r\downarrow1$，若等势线不保持与 $z$ 的正距离，则某些等势线点趋向 $z$，由 $\Phi$ 连续性可得 $|\Phi(z)|=1$，矛盾。结合上一题中的外等势线一致有界性，可对固定 $z$ 的对数核在这些等势线及其径向极限上一致界定绝对值。支配收敛给 $\mu$ 的对数位势仍为 $\log|\Phi(z)|$，也即逃逸 Green 函数 $G_p(z)$。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

若 $z\in\operatorname{int}K$，$\Psi$ 的值域在 $A_\infty$，所以 $L_z$ 对 $\zeta\ne0$ 无零点，且 $L_z(0)=-1$，在整个圆盘无零点。任取 $r>1,R=1/r$，Jensen 公式说明

$$
\int\log|L_z(Re^{i\theta})|dm=\log|-1|=0.
$$

减去 $\log R$，再使用反向角度不变性，得到 $\int\log|z-\xi|\,d\mu_r(\xi)=\log r$。因为 $z$ 为内部点，存在以其为中心的正半径圆盘包含在 $K$ 内，因而 $z$ 与所有外围点保持统一正距离；取 $1<r\le2$ 时这些点也一致有界。由支配收敛及径向极限，可得 $\int\log|z-\xi|d\mu(\xi)=\lim_{r\downarrow1}\log r=0$。若 $z\in J$，外围点可能无限接近 $z$，并且对数核在 $\xi=z$ 奇异，前面的统一支配不再成立。即使对每个 $r>1$ 等势线积分公式仍然可以由无零性质得到，也不能直接将极限传入积分，需额外的奇性控制。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

对于 $0<r<1$，由 Cauchy–Schwarz，

$$
\sum_{k\ge0}|a_k|r^k
\le\left(\sum_{k\ge0}|a_k|^2\right)^{1/2}
\left(\sum_{k\ge0}r^{2k}\right)^{1/2}
=\frac{\|h\|_{H^2}}{\sqrt{1-r^2}}.
$$

因此在 $|z|\le r$ 上绝对一致收敛。对于 $r_N=e^{-c/N}$ 和 $t_j=(\vartheta+2\pi j)/N$，按每个频率的剩余类拆成 $k+\ell N$（$0\le k<N,\ell\ge0$），得

$$
h(r_Ne^{it_j})=\sum_{k=0}^{N-1}r_N^ke^{ik t_j}
\sum_{\ell\ge0}a_{k+\ell N}e^{-c\ell}e^{i\ell\vartheta}.
$$

内层记作 $A_k$。在均匀网格上，两个不同剩余类的指数函数正交，因为 $\sum_j e^{2\pi i (k-l)j/N}=0$ 当 $k\ne l$，而相同类的归一化和为一。故展开平方、按 $j$ 取均值，交叉项消失，得到 $N^{-1}\sum_j|h(r_Ne^{it_j})|^2=\sum_{k=0}^{N-1}r_N^{2k}|A_k|^2$。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

对每个剩余类 $k$，使用 Cauchy–Schwarz，分别对序列 $a_{k+\ell N}$ 和 $e^{-c\ell}e^{i\ell\vartheta}$ 求平方和：

$$
|A_k|^2\le
\left(\sum_{\ell\ge0}|a_{k+\ell N}|^2\right)\left(\sum_{\ell\ge0}e^{-2c\ell}\right)
=\frac{\sum_{\ell\ge0}|a_{k+\ell N}|^2}{1-e^{-2c}}.
$$

由 $r_N^{2k}\le1$，第一题的离散 Parseval 公式右边至多为这些界之和。每个非负整数频率恰属于一个剩余类，所以

$$
\mathcal M_N(h)\le\frac{\sum_{k\ge0}|a_k|^2}{1-e^{-2c}}
=\frac{\|h\|_{H^2}^2}{1-e^{-2c}}.
$$

常数中没有 $N$ 或 $\vartheta$，且若 $c\ge c_0>0$ 可将分母统一替换成 $1-e^{-2c_0}$。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

取 $h_N(z)=1/(1-e^{-c-i\vartheta} z^N)$。因 $c>0$，它在包含闭单位盘的邻域解析。展开几何级数可知，仅在频率 $\ell N$ 处有非零系数 $e^{-c\ell-i\ell\vartheta}$。所以

$$
\|h_N\|_{H^2}^2=\sum_{\ell\ge0}e^{-2c\ell}=\frac1{1-e^{-2c}}.
$$

网格点满足 $(r_Ne^{it_j})^N=e^{-c+i\vartheta}$，故 $h_N(r_Ne^{it_j})=(1-e^{-2c})^{-1}$ 对所有 $j$ 成立。其离散均方为 $(1-e^{-2c})^{-2}$，与范数平方之比恰为 $(1-e^{-2c})^{-1}$。因此第二题中的常数精确达到，不能在整个 Hardy 类中普遍降低。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

令 $p_L=\sum_{k=0}^L a_kz^k$，则 Hardy 函数 $h-p_L$ 的范数平方恰为 $e_L=\sum_{k>L}|a_k|^2$，并且 $e_L\to0$。由第二题，

$$
\frac1N\sum_j|(h-p_L)(r_Ne^{it_j})|^2\le\frac{e_L}{1-e^{-2c}}.
$$

在圆周边界，$h^*-p_L$ 的 Fourier 系数就是上述尾系数，Parseval 给 $\int|h^*-p_L|^2dm=e_L$。因此同一有限截断控制两种尾误差；当 $c\ge c_0>0$，离散界的常数至多 $(1-e^{-2c_0})^{-1}$，与 $N,\vartheta,c$ 都无关，故两类误差统一趋零。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

令 $M_N(h)=\mathcal M_N(h)^{1/2}$ 为归一化样本 $\ell^2$ 范数。由其三角不等式及第四题，

$$
|M_N(h)-M_N(p_L)|\le M_N(h-p_L)\le\sqrt{e_L/(1-e^{-2c})}.
$$

对固定 $L$，只要 $N>L$，多项式 $p_L$ 的不同指数均属于不同模 $N$ 剩余类，离散正交性给 $M_N(p_L)^2=\sum_{k=0}^L|a_k|^2e^{-2ck/N}$，趋于 $\sum_{k=0}^L|a_k|^2=\|p_L\|_{H^2}^2$。这公式没有旋转角，且在 $c\in[c_0,c_1]$（$0<c_0\le c_1<\infty$）上对每个固定 $k$ 的极限一致。最后 $\|p_L\|_{H^2}\to\|h\|_{H^2}$，离散尾误差又由 $c_0$ 统一控制；于是先令 $N\to\infty$ 再令 $L\to\infty$，得到 $M_N(h)\to\|h\|_{H^2}$，对上述角度和参数范围一致。由第二题，两边范数均一致有界，所以平方之后仍然一致收敛，所求成立。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

若 $p^{\circ n}(z)=z_0$ 且 $z_0$ 逃逸，完全不变性给 $z$ 也逃逸。由外域共轭，此方程等价于 $\Phi(z)^{d^n}=\Phi(z_0)=e^{c+i\vartheta}$。取 $N=d^n$，$w^N=e^{c+i\vartheta}$ 的全部根为 $w_j=e^{c/N}e^{i(\vartheta+2\pi j)/N}$，$0\le j<N$。它们互异且都在外单位圆盘内。由 $\Psi$ 共形双射，前像集合正是 $\Psi(w_j)$，点数为 $N$。对共轭公式微分，

$$
\Phi'(p^{\circ n}(z))(p^{\circ n})'(z)=N\Phi(z)^{N-1}\Phi'(z).
$$

在每个前像点，$\Phi(z)=w_j\ne0$，$\Phi'$ 在外域不为零且 $\Phi'(z_0)$ 非零，故 $(p^{\circ n})'(z)\ne0$，这些根均为单根。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

令 $H(\zeta)=\Psi(1/\zeta)-1/\zeta$，它为有界解析函数从而属于 $H^2$。以其 Taylor 截断 $H_L$ 定义 $\Psi_L(w)=w+H_L(1/w)$，故 $\Psi(w)-\Psi_L(w)=(H-H_L)(1/w)$。对前像网格 $w_{n,j}=e^{c/N} e^{it_j}$，倒数为半径 $e^{-c/N}$、旋转初相位取反的均匀内圆网格。应用第106章的统一采样界，得到

$$
\frac1N\sum_j|\Psi(w_{n,j})-\Psi_L(w_{n,j})|^2\le\frac{\sum_{k>L}|b_k|^2}{1-e^{-2c}}.
$$

几乎处处 $\ell(\theta)=e^{i\theta}+H^*(e^{-i\theta})$，因此 $\ell(\theta)-\Psi_L(e^{i\theta})=H^*(e^{-i\theta})-H_L(e^{-i\theta})$。均匀角度测度在角度反向下不变，由 Hardy 边界 Parseval 得 $\int|\ell-\Psi_L|^2dm=\sum_{k>L}|b_k|^2$。两式证明尾部均方控制。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

记 $e_L=\sum_{k>L}|b_k|^2$、$B=\|f\|_\infty$。对充分大 $n$，真实前像点落在固定闭圆盘 $|z|\le B_0$，因为 $1<R_N\le2$；边界径向极限也在此圆盘内。取 $0<\epsilon\le1$，在半径 $B_0+1$ 的闭圆盘定义 $f$ 的连续模 $\omega_f(\epsilon)$。离散前像网格上，由第二题和 Markov 不等式，近似误差大于 $\epsilon$ 的点所占比例至多 $e_L/[\epsilon^2(1-e^{-2c})]$。对误差不超过 $\epsilon$ 的点，两函数输入都处于固定的大圆盘，函数值差不超过 $\omega_f(\epsilon)$；其余点至多为 $2B$。因此

$$
\left|\int f\,d\nu_n-\frac1N\sum_j f(\Psi_L(w_{n,j}))\right|
\le\omega_f(\epsilon)+2Be_L/[\epsilon^2(1-e^{-2c})].
$$

边界角度的均方误差为 $e_L$，同样用 Markov 不等式和上述两类点划分得到 $\left|\int f(\ell)dm-\int f(\Psi_L)dm\right|\le\omega_f(\epsilon)+2Be_L/\epsilon^2$。因大误差点直接借 $f$ 的全域有界性控制，毋须证明任意阶的截断 $\Psi_L$ 在整个网格上的点值都一致有界。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

固定 $L$，有限 Laurent 多项式 $\Psi_L$ 在闭环带 $1\le|w|\le2$ 连续且一致连续，其像紧。因 $R_N\to1$，$f(\Psi_L(R_Ne^{i\theta}))$ 与 $f(\Psi_L(e^{i\theta}))$ 的差对角度一致趋零。再由连续周期函数的均匀网格 Riemann 平均收敛（每格宽 $2\pi/N$，用连续模统一控制采样角和弧平均之差），得到

$$
\frac1N\sum_j f(\Psi_L(R_Ne^{it_j}))\to\int f(\Psi_L(e^{i\theta}))dm.
$$

设 $\mu=\ell_*m$，联合第三题两个误差估计，

$$
\limsup_n\left|\int f\,d\nu_n-\int f\,d\mu\right|
\le2\omega_f(\epsilon)+\frac{2Be_L}{\epsilon^2}(1+(1-e^{-2c})^{-1}).
$$

先固定 $\epsilon$ 令 $L\to\infty$，再令 $\epsilon\to0$，得到右端任意小，故弱收敛。若目标点在固定外域紧子集中，$c=\log|\Phi(z_0)|$ 有严格正下界和有限上界，所有上述尾界可用正下界统一，$R_N\to1$ 由有限上界统一，旋转网格误差又无关初相位，所以测试函数积分的收敛也对该目标紧集一致。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

对 $z\notin[-2,2]$，方程 $w+w^{-1}=z$ 等价于二次方程 $w^2-zw+1=0$。两个根乘积为一。若有根模为一，则 $z=w+\bar w\in[-2,2]$，矛盾。故两个根恰一个模大于一、另一个小于一；因此 $\Psi(w)=w+w^{-1}$ 把外单位圆盘双射到 $\mathbb C\setminus[-2,2]$，并且导数 $1-w^{-2}$ 无零，故共形。在无穷远 $\Psi(w)=w+O(1/w)$，是标准逆映射，且 $p(\Psi(w))=\Psi(w)^2-2=w^2+w^{-2}=\Psi(w^2)$。第 $n$ 次前像点为 $R_Ne^{it_j}+R_N^{-1}e^{-it_j}$，$N=2^n$。由于 $R_N\to1$，它们与 $2\cos(t_j)$ 的差在网格上一致趋零。对有界连续测试函数即可由均匀角度 Riemann 平均得到 $2\cos\theta$ 的推前作为弱极限，它在 $[-2,2]$ 上的密度为 $(\pi\sqrt{4-x^2})^{-1}$，正是第102章推导的弧正弦测度。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

记 $R=1/r$，$L_z(\zeta)=\zeta(z-\Psi(1/\zeta))$，且 $L_z(0)=-1$。若 $z\in K$，单位圆盘内无零点；若 $z\in A_\infty$，由 $\Psi$ 共形且双射，唯一零点是 $\zeta_z=1/\Phi(z)$。对 $|\zeta|=R$，$|L_z(Re^{it})|=R|z-\Psi(re^{-it})|$，故其对数圆周平均等于 $U_{\mu_r}(z)+\log R$。

离开等势线不会有零点恰落在半径 $R$ 的圆周。若没有内部零点，Jensen 公式给平均值 $\log|L_z(0)|=0$，所以 $U_{\mu_r}(z)=-\log R=\log r$。此情形包括 $z\in K$ 以及 $1<|\Phi(z)|<r$。若 $|\Phi(z)|>r$，有 $|\zeta_z|<R$，Jensen 公式给平均值 $\log(R/|\zeta_z|)$，于是 $U_{\mu_r}(z)=-\log|\zeta_z|=\log|\Phi(z)|$。合起来等于 $\max(G(z),\log r)$。

例外等势线由 $\Psi$ 作用于半径 $r>1$ 的圆周得到，参数映射连续可微且导数有界。以长度 $O(1/N)$ 的 $N$ 个小角区间覆盖圆周，像可分别被半径 $O(1/N)$ 的圆盘覆盖，总面积 $O(1/N)\to0$。因此等势线面积为零，等式作为局部可积函数几乎处处成立；后续用面积积分的测试及圆盘平均，不会受这零测集影响。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

固定有界集 $B$ 及测度 $\nu$ 的紧支撑 $K_0$。当 $z\in B,w\in K_0$ 时，$|z-w|$ 有统一有限上界。所以在 $|z-w|\ge1$ 处，$\log|z-w|$ 的绝对值有界；若距离小于一，由平移换元，

$$
\int_{B\cap\{|z-w|<1\}}|\log|z-w||\,dA(z)
\le2\pi\int_0^1(-\log t)t\,dt<\infty.
$$

两项估计合起来与 $w$ 无关。由 Tonelli，

$$
\int_B\int|\log|z-w||d\nu(w)dA(z)<\infty,
$$

因此 $U_\nu$ 局部可积。

若 $\varphi$ 平滑紧支撑，$H_\varphi(w)$ 同样处处有限。为证明在固定 $w$ 连续，取 $\delta>0$ 小并令 $|w-w'|<\delta$。在 $|z-w|<2\delta$ 或 $|z-w'|<2\delta$ 的并集内，两个距离均小于 $3\delta$，各积分的绝对值由 $\|\varphi\|_\infty 2\pi\int_0^{3\delta}(-\log t)t\,dt$ 控制（取 $3\delta<1$），可先通过选小 $\delta$ 使其任意小。其余区域两个距离均不小于 $2\delta$，差核在 $\varphi$ 的紧支撑上一致趋零。故 $H_\varphi(w')\to H_\varphi(w)$。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

由第二题的局部绝对积分估计与 Fubini，

$$
\int U_{\mu_r}(z)\varphi(z)dA(z)=\int H_\varphi(w)d\mu_r(w).
$$

所有 $r$ 足够靠近一的等势线支撑以及极限测度支撑都包含于某共同紧集 $K_0$。$H_\varphi$ 虽在全平面可能无界，但选连续紧支撑截断 $\chi$ 且在 $K_0$ 上恒为一，则 $H_\varphi\chi$ 为有界连续函数，在每个相关测度上的积分等于原积分。由 $\mu_r\rightharpoonup\mu$，

$$
\int H_\varphi\,d\mu_r\to\int H_\varphi\,d\mu
=\int U_\mu(z)\varphi(z)dA(z).
$$

另一方面第一题给 $U_{\mu_r}=\max(G,\log r)$ 几乎处处，而后者与 $G$ 的差统一不超过 $\log r\to0$，故同一个极限等于 $\int G\varphi\,dA$。两局部可积函数对每个光滑紧支撑测试积分相等，意味着作为分布相等，由局部可积函数的分布唯一性，$U_\mu=G$ 几乎处处。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

固定 $D=|z-w|$。用极坐标对圆周对数核平均 $\log\max(t,D)$ 再积分，若 $D\ge\epsilon$，圆周平均恒为 $\log D$，圆盘平均亦为它。若 $0<D<\epsilon$，则

$$
\begin{aligned}
M_\epsilon(D)
&=\frac{2}{\epsilon^2}\left(\frac{D^2}{2}\log D+\int_D^\epsilon t\log t\,dt\right)\\
&=\log\epsilon-\frac12+\frac{D^2}{2\epsilon^2}.
\end{aligned}
$$

$D=0$ 时直接积分同样得到 $\log\epsilon-1/2$。对 $\epsilon>D$ 求导为 $1/\epsilon-D^2/\epsilon^3\ge0$，在 $\epsilon\le D$ 时恒为 $\log D$，两式在边界相等。于是 $\epsilon\downarrow0$ 时 $M_\epsilon(D)$ 单调减少至 $\log D$（$D=0$ 时为负无穷）。

由 Fubini，$U_\mu$ 在以 $z$ 为中心的圆盘上的平均为 $\int M_\epsilon(|z-w|)d\mu(w)$。因 $\mu$ 支撑紧，$0<\epsilon\le1$ 时被积函数有共同有限上界，故减去上界后应用单调收敛，得极限为 $U_\mu(z)$，允许负无穷。由第三题的几乎处处等式，这一平均也恰为 $G$ 的圆盘平均，连续性使其趋向 $G(z)$，故 $U_\mu(z)=G(z)$ 对每一点成立且为有限值。

若 $\mu$ 在某点 $z$ 有正原子，固定该 $z$ 时 $\log|z-w|$ 在原子处负无穷，且正部分有界，必使位势为负无穷，矛盾。因此 $\mu$ 无原子。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

分布恒等式 $\Delta_z\log|z-w|=2\pi\delta_w$ 给对于光滑紧支撑函数 $\varphi$，

$$
\int_{\mathbb C}\log|z-w|\Delta\varphi(z)dA(z)=2\pi\varphi(w).
$$

对 $w$ 用 $\mu$ 积分，第二题确保紧区域绝对积分可以交换，结合第四题 $U_\mu=G$，即 $\int G\Delta\varphi\,dA=2\pi\int\varphi\,d\mu$，所以 $\mu=(2\pi)^{-1}\Delta G$。

对 $p(z)=z^d$，有 $p^{\circ n}(z)=z^{d^n}$，故逃逸势 $G(z)=\log^+|z|$，填充集为闭单位圆盘。外部坐标为恒等，$\mu$ 即单位圆周均匀测度。对 $|z|>1$，圆周对数平均为 $\log|z|$；对 $|z|<1$，为零；在半径一的边界，由第四题的连续全局位势结论（或直接计算可积的对数正弦核），也是零。因此其位势正好为 $\log^+|z|$。分布 Laplace 给这函数在圆周上的面外通量为 $2\pi$ 乘归一均匀圆周测度，核对公式。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

上一章证明 $U_\mu(z)=G(z)$ 处处成立，并且 $G=0$ 在整个填充集 $K$ 上。对任意 $\nu\in\mathcal P(K)$，因为 $K$ 紧，$\log^+|z-w|$ 在 $K\times K$ 上由有限常数控制，故双重正部分积分有限。对于每个固定 $z\in K$，$\int\log|z-w|d\mu(w)=0$ 意味着内层负部分积分与正部分相等且有限。因此由 Tonelli 积分这些正负部分，其双重积分也相等且有限。两者相减得到 $\iint\log|z-w|d\nu(z)d\mu(w)=0$。特别取 $\nu=\mu$ 即 $\mathcal E(\mu)=0$，交叉能量的计算过程中没有发生未定义的 $\infty-\infty$。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

平滑核由径向概率密度 $\kappa_\epsilon=\rho_\epsilon*\check\rho_\epsilon$ 构造，它非负、总积分一、支撑于 $|u|\le2\epsilon$。在极坐标把它分成半径的概率平均，圆周对数平均为 $\log\max(|v|,r)$（距单一半径处的奇性不影响径向积分），显然不小于 $\log|v|$。若 $|v|>2\epsilon$，所有半径均小于 $|v|$，故平均恰等于 $\log|v|$。于是 $L_\epsilon(v)\ge\log|v|$，且对固定 $v\ne0$，充分小 $\epsilon$ 时等号成立。

共同紧支撑意味着在 $v=z-w$ 上，$L_\epsilon(v)$ 有统一有限上界（例如 $0<\epsilon\le1$ 时距离不超过直径加二）。三个正配对 $(\nu,\nu),(\mu,\mu),(\nu,\mu)$ 的对数能量均有限，故对角线的配对测度为零，且原始核的绝对值可积。因此新的核以公共常数加 $|\log|v||$ 作可积主控，由支配收敛，各配对下的 $L_\epsilon$ 积分趋于原能量。以 Fubini 可以把这些平滑核积分识别为两个平滑测度之间的能量（平滑密度有界且支撑紧，对数绝对积分有限）。最后作实线性组合

$$
\mathcal E(\sigma_\epsilon)
=\mathcal E(\nu_\epsilon)+\mathcal E(\mu_\epsilon)-2\mathcal E(\nu_\epsilon,\mu_\epsilon)
\longrightarrow\mathcal E(\sigma).
$$

这里 $\mathcal E(\nu,\mu)$ 记交叉对数积分，第一题已证其值为零。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

设光滑紧支撑实密度 $\sigma$ 总质量为零，支撑在半径 $R_0$ 内，位势 $U(z)=\int\log|z-w|\sigma(w)dA(w)$ 光滑，且 $\Delta U=2\pi\sigma$。当 $|z|>2R_0$，由总质量零，

$$
U(z)=\int[\log|z-w|-\log|z|]\sigma(w)dA(w).
$$

在线段 $z-tw$（$0\le t\le1$）上距离原点至少 $|z|/2$，而 $\|\nabla\log|v|\|=1/|v|$，故差的绝对值至多 $2|w|/|z|$，遂 $U(z)=O(|z|^{-1})$。同理

$$
\nabla U(z)=\int[\nabla\log|z-w|-\nabla\log|z|]\sigma(w)dA(w).
$$

由 Hessian 的范数 $O(|v|^{-2})$ 和线段积分，差的范数不超过常数乘 $|w|/|z|^2$，故 $\nabla U(z)=O(|z|^{-2})$。在圆盘上 Green 公式给

$$
\int_{|z|<R}U\Delta U\,dA
=\int_{|z|=R}U\partial_n U\,ds-\int_{|z|<R}|\nabla U|^2dA.
$$

因第一项为 $O(R^{-2})$ 且梯度平方在无穷远可积，令 $R\to\infty$，利用 $\Delta U=2\pi\sigma$，得到

$$
\mathcal E(\sigma)=\int U\sigma\,dA
=-\frac1{2\pi}\int|\nabla U|^2dA.
$$

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

设 $\mathcal E(\nu)$ 有限，$\sigma=\nu-\mu$。第一题给 $\mathcal E(\mu)=\mathcal E(\nu,\mu)=0$，故 $\mathcal E(\sigma)=\mathcal E(\nu)$。由于 $\sigma$ 总质量为零，平滑后的密度同样零质量。第三题说明 $\mathcal E(\sigma_\epsilon)\le0$，第二题取极限得 $\mathcal E(\nu)\le0$。

若 $\mathcal E(\nu)=0$，则 $\mathcal E(\sigma_\epsilon)\to0$，因此 $\int|\nabla U_\epsilon|^2dA\to0$。对固定 $\varphi\in C_c^\infty(\mathbb C)$，由 $\Delta U_\epsilon=2\pi\sigma_\epsilon$，

$$
\left|\int\varphi\,\sigma_\epsilon\,dA\right|
=\frac1{2\pi}\left|\int\nabla\varphi\cdot\nabla U_\epsilon\,dA\right|
\le\frac{\|\nabla\varphi\|_2\|\nabla U_\epsilon\|_2}{2\pi}\to0.
$$

由近似恒等核性质，同一左端（带符号的积分）趋于 $\int\varphi\,d\sigma$，故后者为零对所有测试函数成立，测度唯一性推出 $\sigma=0$，即 $\nu=\mu$。

能量为负无穷的概率当然不可能最大化，因为已有 $\mu$ 达到零。因此首一连通填充 Julia 集上的平衡测度唯一为 $\mu$，最大能量为零，容量 $\exp(0)=1$。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

令 $c\ne0$。将概率测度在 $z\mapsto cz$ 下推送至 $cK$，此操作给支撑概率的双射，而 $\log|cz-cw|=\log|c|+\log|z-w|$，故 $\mathcal E(c_\#\nu)=\log|c|+\mathcal E(\nu)$（能量负无穷也成立）。分别取上确界再指数化，得到 $\operatorname{cap}(cK)=|c|\operatorname{cap}(K)$。

对于 $p(z)=2z^3$，取 $c=\sqrt2$，则 $q(w)=c\,p(w/c)=w^3$。首一 $q$ 的填充 Julia 集是闭单位圆盘（幂次 $3^n$ 使模长大于一的点逃逸、模长不超过一的点留在闭盘），容量为一。因此原填充集为半径 $1/\sqrt2$ 的闭圆盘，其容量为 $1/\sqrt2$。也可直接观察模长迭代 $r\mapsto2r^3$，正的固定阈值是 $r=1/\sqrt2$，阈值以下轨道留在有界闭盘、以上在伸缩坐标中逃逸。所得容量与一般公式 $|a_d|^{-1/(d-1)}=2^{-1/2}$ 一致。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

全纯函数的对数模次调和，取与常数零的最大值仍次调和。因此每个 $G_n=d^{-n}\log^+|p^{\circ n}|$ 均次调和。第95章已证明 $G_n$ 全局一致收敛到连续 $G$；在每个圆盘中，次调和平均值不等式可直接对一致极限成立，因此 $G$ 仍次调和。其分布 Laplace 是正 Radon 测度，令 $\mu=(2\pi)^{-1}\Delta G$。

若 $z\in\operatorname{int}K$，则某邻域中 $G$ 恒为零；若 $z\notin K$，第95章已证 $G$ 在邻域中调和。两个开集中对任意紧支撑测试函数，Laplace 分布均为零。因此正测度在这两开集上都无质量，支撑包含于剩余闭集 $J=\partial K$。由于 $J$ 紧，Radon 测度的局部有限性给 $\mu$ 总质量有限。正性、有限性及支撑结论均不要求 $K$ 连通。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

设支撑在圆盘半径 $R_0$ 内，$\mu(\mathbb C)=m$。若 $|z|>2R_0$，线段 $z-tw$（$0\le t\le1$）距原点至少 $|z|/2$，对数模梯度的范数为距离倒数，于是

$$
|\log|z-w|-\log|z||\le2|w|/|z|\le2R_0/|z|.
$$

对 $\mu$ 积分即 $U(z)=m\log|z|+O(|z|^{-1})$。又 $U$ 局部可积且 $\Delta U=2\pi\mu$，而本章构造使 $\Delta G=2\pi\mu$，故 $G-U$ 的分布 Laplace 为零。依 Weyl 引理，有整平面调和代表 $H$ 与 $G-U$ 几乎处处相同。共同支撑外 $U,G$ 连续，故在那里逐点相同，得到

$$
H(z)=(1-m)\log|z|+c+o(1), \qquad c=\log|a_d|/(d-1).
$$

由整调和函数的平均值性质，半径 $R$ 圆周的平均恰为固定的 $H(0)$。当 $R\to\infty$，上式在圆周上一致给出平均 $(1-m)\log R+c+o(1)$。若 $m\ne1$，此式发散，矛盾，因此 $m=1$。也同时得 $H(0)=c$。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

第二题得 $m=1$，所以整调和函数 $H$ 在无穷远趋于 $c$，于是它在全平面有界（在紧集上由连续性），由调和 Liouville 定理必恒等于 $c$。因 $H$ 是 $G-U$ 的调和代表，故 $U=G-c$ 几乎处处。

对任意固定 $z$，第108章的圆盘平均公式给

$$
\frac1{\pi\epsilon^2}\int_{|v-z|<\epsilon}U(v)dA(v)
=\int M_\epsilon(|z-w|)d\mu(w)\longrightarrow U(z).
$$

最后的收敛由 $M_\epsilon$ 随 $\epsilon\downarrow0$ 单调减少到对数核及紧支撑提供统一上界而得（可对上界减核后应用单调收敛，极限允许负无穷）。左侧由几乎处处等式等于 $G-c$ 的圆盘平均，连续性使其趋于 $G(z)-c$。于是 $U(z)=G(z)-c$ 处处成立，并为有限实值。若 $\mu(\{z\})>0$，其对数位势在该点因原子上的 $\log0=-\infty$ 且正部有界会为负无穷，与有限性矛盾，故 $\mu$ 无原子。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

由第三题 $U_\mu(z)=-c$ 对每个 $z\in K$，又所有测度支撑于共同紧集时核的正部分有界，所以对于概率 $\nu\in\mathcal P(K)$，Tonelli 分别积分正负部分，给出有限交叉能量 $\mathcal E(\nu,\mu)=-c$。特别 $\mathcal E(\mu)=-c$。

若 $\mathcal E(\nu)=-\infty$，其能量严格低于 $\mu$。若有限，令 $\sigma=\nu-\mu$，总质量为零并且三个正配对的对数能量均有限，因此第109章平滑 Dirichlet 能量非正及严格等号定理适用。故

$$
0\ge\mathcal E(\sigma)
=\mathcal E(\nu)+\mathcal E(\mu)-2\mathcal E(\nu,\mu)
=\mathcal E(\nu)+c.
$$

等号当且仅当 $\sigma=0$，所以 $\nu=\mu$ 是唯一平衡概率，最大值为 $-c$。由定义，$\operatorname{cap}(K)=\exp(-c)=|a_d|^{-1/(d-1)}$。因为 $\mu$ 支撑在 $J$ 上，$J$ 上概率的最大能量至少为 $\mathcal E(\mu)=-c$，又 $\mathcal P(J)\subset\mathcal P(K)$，不可能更大，故两集合容量相等。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

$p(z)=z^2+3$ 的唯一临界点为零，轨道从 $0$ 到 $3$，再到 $12$。当实数 $t\ge3$，有 $p(t)=t^2+3\ge2t$，所以以后的实轨道至少几何增长，故临界点逃逸。由第98章的填充 Julia 集连通判据（所有有限临界点轨道均有界与填充集连通等价），$K$ 不连通。

该多项式首一、次数二，所以 $c=\log1/(2-1)=0$。由第四题即便 $K$ 不连通，仍有 $\operatorname{cap}(K)=e^0=1$，且平衡概率（Green 测度）的对数能量为 $-c=0$。这一例子恰需要本章不依赖全局共形坐标的容量证明。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

固定像点 $z_0$，令方程 $p(w)-z_0=0$ 的不同根为 $w_1,\ldots,w_k$，重数为 $m_i$。围绕各根选两两不交的闭小圆盘，边界不含任何根。对 $z$ 足够靠近 $z_0$，Rouché 定理分别保证每盘内方程 $p(w)-z=0$ 的根数按重数保持 $m_i$；总数为 $d$，故所有根均处于这些盘内。对于像点取值的共同紧集，根均在一个固定紧集内（多项式模随 $|w|\to\infty$ 趋于无穷）。任意连续测试在该根集上一致连续。当小圆盘半径趋零，每个盘内 $f$ 的变化任意小，乘以 $m_i$ 求和即可证明计重根和连续于 $z_0$。

故对于紧支撑正概率 $\lambda$，将计重根和对 $z$ 用 $\lambda$ 积分，定义了共同紧前像集上连续实函数的有界正线性泛函。由 Riesz 表示定理它对应有限正测度 $p^*\lambda$，其测试积分就是给定公式。对测试恒一函数，根数恒为 $d$，而 $\lambda$ 的总质量为一，故 $(p^*\lambda)(\mathbb C)=d$。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

因式分解给 $p(v)-z=a_d\prod_{p(w)=z}(v-w)^{m_w(z)}$，所以计重对数和等于 $\log|p(v)-z|-\log|a_d|$，允许根处出现负无穷。对固定 $v$，先取连续测试 $\log|v-w|\vee(-M)$ 并使用第一题回拉式。共同紧支撑给这些测试统一有限上界，令 $M\uparrow\infty$，减函数的单调收敛给原始对数核的积分和，故

$$
U_{p^*\lambda/d}(v)=\frac1d(U_\lambda(p(v))-\log|a_d|).
$$

令 $\lambda=\mu$，由上一章的全局位势 $U_\mu(v)=G(v)-c$ 和 $G(p(v))=dG(v)$，

$$
U_{p^*\mu/d}(v)=\frac1d(dG(v)-c-(d-1)c)=G(v)-c=U_\mu(v).
$$

取分布 Laplace，使用对任意紧支撑正测度 $\Delta U_\lambda=2\pi\lambda$，就得 $p^*\mu/d=\mu$。以 $f\circ p$ 作回拉式的测试函数，各前像均有 $p(w)=z$，计重求和为 $df(z)$，故 $\int f\circ p\,d(p^*\mu)=d\int f\,d\mu$。由回拉等式除以 $d$，得 $\int f\circ p\,d\mu=\int f\,d\mu$，即 $p_\#\mu=\mu$。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

迭代 $q_n$ 的次数为 $d^n$，首项系数满足 $a_1=a_d$ 及 $a_{n+1}=a_d a_n^d$，所以 $a_n=a_d^{1+d+\cdots+d^{n-1}}$，其归一化对数为

$$
d^{-n}\log|a_n|=\frac{\log|a_d|}{d-1}(1-d^{-n})=c(1-d^{-n}).
$$

对固定逃逸点 $z_0$，设 $\nu_n=d^{-n}\sum_{q_n(w)=z_0}m_w^{(n)}(z_0)\delta_w$。由根因子分解立得

$$
U_{\nu_n}(v)=d^{-n}\log|q_n(v)-z_0|-c(1-d^{-n}).
$$

因为每个前像 $w$ 都满足 $G(w)=d^{-n}G(z_0)>0$，其支撑包含于 $\{G\le G(z_0)\}\cap(\mathbb C\setminus K)$。由 Green 函数的无穷远增长，前一个集合紧，故概率序列一致紧。若子列弱收敛为 $\lambda$，在共同紧集上测试有界的连续 $G$，有 $\int Gd\lambda=\lim d^{-n}G(z_0)=0$。由 $G\ge0$ 和 $G=0$ 的集合恰为 $K$，$\lambda$ 支撑于 $K$。又所有 $\nu_n$ 支撑于闭集 $\mathbb C\setminus\operatorname{int}K$，极限仍在该集，所以 $\lambda$ 实际支撑于 $J=K\setminus\operatorname{int}K$。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

若 $v\in K$，则 $q_n(v)\in K$，而 $z_0\notin K$。紧性给 $0<D_-\le|q_n(v)-z_0|\le D_+<\infty$，两常数可以同时取对所有 $v\in K,n\ge1$ 有效（$D_-$ 是点到紧集距离，$D_+$ 是到 $K$ 的最大距离）。由第三题位势公式，$U_{\nu_n}(v)\to-c$ 在 $K$ 上一致成立。

从任意子列取弱收敛子列至 $\lambda$，上题给 $\lambda\in\mathcal P(K)$。固定 $v\in K$，将对数核从下截断为 $\log|v-w|\vee(-M)$。因为截断后的函数连续且在共同紧支撑上有界，它的积分按弱收敛趋于 $\lambda$ 对应的积分；又截断函数始终不小于原核，所以

$$
-c=\lim_j U_{\nu_{n_j}}(v)
\le\int(\log|v-w|\vee(-M))d\lambda(w).
$$

令 $M\to\infty$，利用统一上界与减函数的单调收敛，得到 $U_\lambda(v)\ge-c$。此式对每个 $v\in K$ 成立，配合对数核的统一正部分上界，给 $\mathcal E(\lambda)=\int U_\lambda\,d\lambda\ge-c$，且该能量有限。上一章的平衡定理说明在 $K$ 的概率中最大能量正好是 $-c$，唯一取到者为 $\mu$。因此 $\lambda=\mu$。由于任意子列都可抽取有唯一极限 $\mu$ 的进一步子列，原概率序列整体弱收敛至 $\mu$。

若 $z_0\in K$，第一步的正下界 $\operatorname{dist}(z_0,K)>0$ 消失，$q_n(v)$ 可能很靠近 $z_0$ 或恰为它，对数项在 $K$ 上就没有统一有限下界，因此不能直接沿用此证明。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

取 $p(z)=z^2+3$，$z_0=3$。实数三的轨道继续为 $12,147,\ldots$，由 $p(t)\ge2t$ 对 $t\ge3$ 知它逃逸。$n=1$ 时，

$$
p(w)-3=w^2,
$$

因此唯一前像为零，重数二，计重概率 $\nu_1=\delta_0$。$n=2$ 时，

$$
p^{\circ2}(w)-3=(w^2+3)^2,
$$

根为 $\pm i\sqrt3$，各重数二（$w^2+3$ 的两根均单根），故 $\nu_2=(2\delta_{i\sqrt3}+2\delta_{-i\sqrt3})/4$。第一步和第二步的不同根个数都小于 $d^n$，因此不能用“共有 $d^n$ 个不同前像”的连通外域论证描述这些前像。上一章的临界点判据又说明此 $K$ 不连通，正需本章计重构造；一般等分布定理的 $\nu_n$ 必按根重数除以 $d^n$ 来保证概率和位势因式分解恒等式。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

若 $p(z+\zeta)-p(z)=A\zeta^k+O(\zeta^{k+1})$、$q(p(z)+u)-q(p(z))=Bu^\ell+O(u^{\ell+1})$，$AB\ne0$，则代入得到合成的最低次非零项 $BA^\ell\zeta^{k\ell}$，故 $e_{q\circ p}(z)=e_q(p(z))e_p(z)$。次数 $d$ 的 $p'$ 有总零点重数 $d-1$；若 $e_p(z)=d$，则 $p'$ 在此点已具有重数 $d-1$，因此这种点至多一个。若 $e_{p^{\circ2}}(z)=d^2$，两个局部次数 $e_p(z),e_p(p(z))$ 必同时为 $d$，唯一性迫使 $p(z)=z$。这意味着 $p(w)-z=a_d(w-z)^d$，$z$ 为例外点，与假设矛盾。因此 $p^{\circ2}$ 的两个局部因子中至少一个不超过 $d-1$，乘积最多 $d(d-1)<d^2$。单次 $p$ 局部次数仍可能达到 $d$（只要该全次数临界点不固定），所以换成二次迭代才能在一般无例外情形确保严格指数差。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

若一致 $\delta$ 不存在，则对每个 $n$ 选 $z_n\in K$，使 $q(w)-q(z_n)$ 在半径 $1/n$ 的 $z_n$ 邻域内计重至少有 $m+1$ 个根。紧性给子列 $z_n\to z_*\in K$。在 $z_*$ 周围取固定圆盘，仅含 $q(w)-q(z_*)$ 的根 $z_*$，且边界上没有根；边界上该多项式的模有正最小值。因 $q(z_n)-q(z_*)\to0$，对充分大的 $n$ 可用 Rouché 得 $q(w)-q(z_n)$ 在此盘内根数等于 $e_q(z_*)\le m$。另一方面前述 $\ge m+1$ 个计重根都落入这固定圆盘，因为中心趋于 $z_*$、半径趋零，矛盾。根数比较是 Rouché 的计重根数；多个碰撞的根仍具有多个重数，不能以不同根的数量替代它。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

取上一题的 $\delta$，令 $r_0\le\min(1,\delta/2)$，$\kappa=1/(8D)$。给定中心 $z\in K$ 和半径 $r\le r_0$，按重数写 $q(w)-q(z)=a\prod_{\ell=1}^D(w-w_\ell)$。从 $(r/2,r)$ 中删除 $D$ 个以 $|w_\ell-z|$ 为中心、半径 $\kappa r$ 的闭区间，总删除长度不超过 $2D\kappa r=r/4<r/2$，所以存在未删除的 $t$。对 $|w-z|=t$，每个根因子模至少 $\kappa r$，而距中心至少 $\delta$ 的远根因子模还大于等于 $\delta/2$。近根个数 $k\le m$，故

$$
|q(w)-q(z)|\ge |a|(\kappa r)^k(\delta/2)^{D-k}
\ge |a|\min(\kappa,\delta/2)^D r^m.
$$

令右侧常数为 $C$。若 $|\zeta-q(z)|<Cr^m$，以 $q(w)-q(z)$ 为基准，扰动为常数 $q(z)-\zeta$，严格小于圆周上的基准模，因此由 Rouché 两多项式在盘内根数相同。基准含 $z$，故扰动亦有盘内根，且该盘包含于 $B(z,r)$。所以 $B(q(z),Cr^m)\subset q(B(z,r))$。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

缩小常数使 $C\le1,r_0\le1$，令 $r_n=C r_{n-1}^m$、$r_0'=r\le r_0$（序列初始值为 $r$）。因为 $r_n\le r_{n-1}$，每次仍在一致半径范围内；又 $q^{\circ n}(z)\in K$，归纳可将引理逐次用于前一步所得内圆盘，故 $q^{\circ n}(B(z,r))\supset B(q^{\circ n}(z),r_n)$。递推取对数，给

$$
\log r_n=m^n\log r+\frac{m^n-1}{m-1}\log C
\ge-m^n\left(|\log r|+\frac{|\log C|}{m-1}\right)
$$

（$m\ge2$）。从而 $r_n\ge e^{-Am^n}$。若该像同时落在半径 $e^{-\epsilon D^n}$ 的圆盘中，通过比较直径，$e^{-Am^n}\le e^{-\epsilon D^n}$，即 $A(m/D)^n\ge\epsilon$，当 $m<D$、$n\to\infty$ 时不可能对无限多个 $n$ 成立。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

$p(z)=z^2+1$ 的唯一临界点为零，局部次数二，其余点局部次数一。$q(z)=p^{\circ2}(z)=z^4+2z^2+2$、$q'(z)=4z(z^2+1)$，三个临界点 $0,i,-i$ 均为简单零点，故 $q$ 在三点的局部次数均为二，其余点为一。也可由乘法公式：$p(0)=1$ 非临界，$p(\pm i)=0$ 是临界而 $\pm i$ 本身非临界，均得积二。其全局次数四而最大局部次数二，严格小于四。对于 $p(z)=z^2$，零固定且完全不变，是有限例外点；$q=z^4$ 在零处局部次数四，像 $q^{\circ n}(B(0,r))=B(0,r^{4^n})$，说明这种情况下确实可能按全局次数的指数速度缩小。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

设共同支撑紧集 $M$，取任意紧区域 $E$。对固定 $\delta>0$，截断核 $K_\delta(v,w)=\log(\max(|v-w|,\delta))$ 在 $E\times M$ 上连续有界。弱收敛给每个固定 $v$ 的截断积分收敛；由于连续核在紧积上一致连续，所有截断积分作为 $v$ 的函数等度连续，用有限网可将逐点收敛升级为一致收敛。对任一概率 $\eta$，Tonelli 给截断的 $L^1(E)$ 误差至多

$$
\int_M\int_{B(w,\delta)}\log(\delta/|v-w|)dA(v)d\eta(w)
=2\pi\int_0^\delta r\log(\delta/r)dr=\frac{\pi\delta^2}{2}.
$$

极坐标积分有限，包括中心处的对数奇性。于是先固定 $\delta$ 使用一致收敛，再令 $\delta\downarrow0$ 控制两边截断误差，得到局部 $L^1$ 收敛。若 $\eta$ 有原子，位势在原子处可为负无穷，但统一面积积分界保证局部可积，不妨碍上述论证。连续截断函数随 $\delta\downarrow0$ 逐点下降，也表明未截断位势上半连续。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

记 $D=d^2$、$q=p^{\circ2}$。每个计重前像 $w$ 满足 $G(w)=D^{-n}G(a)$，故支撑于 $\{G\le G(a)\}$；$G$ 在无穷远按 $\log|z|+c$ 增长，所以这是紧集。任一弱收敛子列极限 $\lambda$ 满足 $\int G\,d\lambda=\lim_nD^{-n}G(a)=0$（限制到共同紧集测试），因 $G\ge0$ 且零集正好为 $K$，故其支撑于 $K$。$q$ 的首项系数 $a_q=a_d^{d+1}$，从而 $\log|a_q|/(D-1)=\log|a_d|/(d-1)=c$。迭代 $q^{\circ n}$ 的首项系数是 $a_q^{1+D+\cdots+D^{n-1}}$，除以 $D^n$ 后对数模为 $c(1-D^{-n})$。因式分解 $q^{\circ n}(v)-a$ 为首项系数与全部计重前像根因子的乘积，取对数模、再除以 $D^n$ 得 $u_n(v)=U_{\nu_n}(v)+c(1-D^{-n})$。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

若 $U_\lambda(v_0)+c<0$、$v_0\in K$，由上一题的局部位势性质及上半连续性，可选 $\epsilon>0,r>0$，使 $U_\lambda+c\le-\epsilon$ 在 $B(v_0,2r)$ 上成立，且 $r$ 小于一致圆盘像半径阈值。若 $\nu_{n_j}\Rightarrow\lambda$，第一、二题给 $u_{n_j}\to U_\lambda+c$ 于局部 $L^1$。$u_{n_j}$ 为多项式模对数的正倍数，是次调和函数。对 $v\in B(v_0,r)$，面积平均给

$$
u_{n_j}(v)\le
-\epsilon+\frac1{\pi r^2}\int_{B(v_0,2r)}|u_{n_j}-U_\lambda-c|\,dA.
$$

最后积分趋零，因而对充分大 $j$ 右侧至多 $-\epsilon/2$，同时对全部 $v\in B(v_0,r)$ 有效。取指数，整个像 $q^{\circ n_j}(B(v_0,r))$ 包含于半径 $e^{-\epsilon D^{n_j}/2}$ 的闭圆盘中心 $a$。然而上一章证明这个像包含半径至少 $e^{-Am^{n_j}}$ 的圆盘，$m=d(d-1)<D$，且 $A$ 与 $j$ 无关。比较直径需 $A(m/D)^{n_j}\ge\epsilon/2$，不可能充分大时成立。故极限位势在 $K$ 上不出现负偏差。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

任一弱极限 $\lambda$ 为 $K$ 上概率，上一题给 $U_\lambda\ge-c$。因 $K$ 紧，对各 $v,w\in K$ 对数核统一有界于上，故可对 $\lambda$ 积分（负部分也由位势下界和正部分有界控制），得到 $\mathcal E(\lambda)=\int U_\lambda\,d\lambda\ge-c$。第110章的能量最大值为 $-c$，唯一最大者是平衡概率 $\mu$，所以 $\lambda=\mu$。任何子列均可取弱收敛子列且极限为 $\mu$，因此偶数序列整体收敛。设不同第一层根 $b_i$ 的重数为 $m_i$，则 $p^*\delta_a=\sum_i m_i\delta_{b_i}$、$\sum_i m_i=d$。计重根重数复合相乘，从而

$$
d^{-(2n+1)}(p^{\circ(2n+1)})^*\delta_a
=\sum_i(m_i/d)D^{-n}(q^{\circ n})^*\delta_{b_i}.
$$

对全部有限目标 $b_i$，偶数次结果已经证明（这里假设 $p$ 无有限例外点）；有限凸混合亦趋于 $\mu$。所以全序列收敛，且 $\lambda$ 最终确实集中在 Julia 集边界。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

有有限例外点 $b$ 时，第100章给 $p(z)=b+a_d(z-b)^d$。选 $\alpha^{d-1}=a_d$，令 $w=\alpha(z-b)$，则新坐标中的映射为 $w^d$。目标 $a\ne b$ 对应 $A=\alpha(a-b)\ne0$，因此 $n$ 次前像在新坐标中是次数 $N=d^n$ 的根 $|A|^{1/N}e^{i(\arg A+2\pi k)/N}$（$0\le k<N$），均单根。其共同半径趋于一，相位整体偏移 $\arg A/N\to0$。对共同紧圆盘上的连续测试函数，由一致连续性，替换半径为一、偏移为零的误差趋零；随后等分角的平均趋于圆周积分（均匀 Riemann 和）。因此经验概率趋于单位圆归一化弧长。新坐标中的 Green 函数为 $\log^+|w|$，其分布 Laplace 除以 $2\pi$ 为归一化弧长；换回原坐标，$p^{\circ n}(z)=b+\alpha^{-1}w^{d^n}$ 给 $G_p(z)=\log^+|\alpha(z-b)|$，故推回测度正是原平衡概率。若 $a=b$，所有迭代前像皆为 $b$，重数为 $d^n$，经验概率恒 $\delta_b$，与支撑于非退化 Julia 圆的平衡概率不同，必须排除。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

对目标 $z_0$ 的全部不同根取两两不交小圆盘，使每个圆盘边界无根。若 $z$ 足够近 $z_0$，由 Rouché 每个盘中按重数计的根数不变，且总根数为 $d$。将盘半径取得任意小，由 $f$ 的局部连续性，根和 $\sum m_w(z)f(w)$ 便连续于 $z_0$。显然近端平均线性，非负测试的像非负，且 $\sum m_w=d$ 给 $\mathcal L1=1$、$\|\mathcal Lf\|_\infty\le\|f\|_\infty$。在每个根 $w$ 有 $g(p(w))=g(z)$，故 $\mathcal L((g\circ p)f)(z)=g(z)\mathcal Lf(z)$。进行两次平均时，每条路径的权重是两段局部次数乘积除以 $d^2$；由局部次数复合相乘，这等于两次迭代方程相应根的计重权重。归纳得到 $\mathcal L^nf(z)=d^{-n}\sum_{p^{\circ n}(w)=z}m_w^{(n)}(z)f(w)$。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

若 $\lambda$ 平衡，则对有界连续 $g$，

$$
\int (g\circ p)\,d\lambda=\int\mathcal L(g\circ p)d\lambda=\int g\,d\lambda.
$$

因这些测试函数决定概率，$p_\#\lambda=\lambda$。对 $p(z)=z^2-1$，固定点由 $a^2-a-1=0$ 给出；任取一根 $a=(1+\sqrt5)/2$。因其非零且 $p(-a)=a$，$a$ 的两个前像为 $a,-a$，皆单根。$\delta_a$ 不变，但取有界连续非负 $f$ 满足 $f(a)=0,f(-a)=1$，有 $\mathcal Lf(a)=1/2$，所以 $\int\mathcal L f\,d\delta_a\ne\int f\,d\delta_a$，它并不平衡。因而前推不变性严格弱于均匀计重前像平衡。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

若 $\lambda$ 为平衡概率，对于任一有界连续 $f$，由 $\mathcal L$ 保持有界连续函数及迭代积分等式，有 $\int f\,d\lambda=\int\mathcal L^nf\,d\lambda$。当没有有限例外点时，Brolin 定理给所有有限 $z$ 的点态极限 $\mathcal L^nf(z)\to\int f\,d\mu_p$；又各像统一被 $\|f\|_\infty$ 控制。支配收敛给 $\int f\,d\lambda=\int f\,d\mu_p$，故两个概率相同。若唯一有限例外点为 $b$，则其完全不变性给 $\mathcal L^nf(b)=f(b)$，其余有限点仍有同样的 Brolin 极限。令 $s=\lambda(\{b\})$，支配收敛得

$$
\int f\,d\lambda=s f(b)+(1-s)\int f\,d\mu_p.
$$

所以 $\lambda=s\delta_b+(1-s)\mu_p$。反向两基本概率都平衡，积分等式对凸混合仍成立。整个证明不需要支撑紧，因为所有测试有界，且逐点极限适用于全平面上的非例外点。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

$K_p$ 为有界轨道集，若 $p(z)\in K_p$ 则 $z$ 的整条轨道有界，反向显然，故 $p^{-1}(K_p)=K_p$。若 $z\in\operatorname{int}K_p$，一个开邻域在 $K_p$ 内，由非常数全纯函数的开映射性质，其像是包含 $p(z)$ 且含于 $K_p$ 的开集，故 $p(z)\in\operatorname{int}K_p$。若 $p(z)\in\operatorname{int}K_p$，这个开集的前像开且含于 $K_p$，故 $z$ 为内点。相减即 $p^{-1}(J_p)=J_p$。多项式满射，因此 $p(J_p)=J_p$。所以 $\mathcal L$ 对 $C(J_p)$ 函数可直接求前像平均；局部根和证明连续性同样适用。所有 $z\in J_p$ 都不是例外点（例外点位于填充集内部）。取 $f\in C(J_p)$ 的有界连续延拓，Brolin 定理给 $\mathcal L^nf(z)\to\int f\,d\mu_p$，由于全部前像及极限支撑于 $J_p$，结果不依赖延拓。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

设 $z=e^{i\theta}$，其 $d$ 个前像为 $e^{i(\theta+2\pi j)/d}$，$0\le j<d$。于是

$$
\mathcal Le_k(z)=e^{ik\theta/d}\,\frac1d\sum_{j=0}^{d-1}e^{2\pi ikj/d}.
$$

当 $d\mid k$，几何和为 $d$，给 $e_{k/d}(z)$；否则为零。反复应用得到若 $d^n\mid k$，$\mathcal L^ne_k=e_{k/d^n}$，否则零。任意有限三角多项式 $\sum_{|k|\le M}a_ke_k$，当 $d^n>M$ 时只有 $k=0$ 被 $d^n$ 整除，故转移算子迭代的结果恰为常数 $a_0$，即归一化弧长积分。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

由 $p_\#\mu_p=\mu_p$，$\|Uf\|_2^2=\int |f(p(z))|^2d\mu_p(z)=\int|f|^2d\mu_p$，所以 $U$ 等距并良定义于 $L^2$ 等价类。对连续 $f$，前像平均的概率权重及 Cauchy–Schwarz 给 $|\mathcal Lf|^2\le\mathcal L|f|^2$，平衡性积分给 $\|\mathcal Lf\|_2\le\|f\|_2$；连续函数在 $L^2$ 稠密，故唯一延拓为压缩算子。对连续 $f,g$，由平衡性及拉出公式，

$$
\langle Uf,g\rangle=\int(f\circ p)\overline g\,d\mu_p
=\int f\,\mathcal L(\overline g)\,d\mu_p
=\langle f,\mathcal Lg\rangle.
$$

再由稠密性和算子有界性推广到全 $L^2$，得 $\mathcal L=U^*$。因 $U$ 等距，$U^*U=I$，即 $\mathcal LU=I$。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

对连续函数 $h$，全部 Julia 点非例外，Brolin 极限给 $\mathcal L^nh(z)\to\int h$，且 $|\mathcal L^nh(z)|\le\|h\|_\infty$，由支配收敛，趋同一常数于 $L^2$。任意 $f\in L^2$ 取 $\|f-h\|_2\le\epsilon$ 的连续 $h$；由于 $\mathcal L^n$ 压缩、概率积分为范数一泛函，

$$
\|\mathcal L^n f-\textstyle\int f\|_2\le 2\epsilon+\|\mathcal L^n h-\textstyle\int h\|_2.
$$

先取 $n$ 极限再令 $\epsilon$ 小，得到所有 $L^2$ 函数的强收敛。由第一题，$\langle f,U^ng\rangle=\langle\mathcal L^nf,g\rangle\to(\int f)\overline{(\int g)}$，即混合性。对集合指标取 $f=\mathbf1_A,g=\mathbf1_B$，得 $\mu_p(A\cap p^{-n}(B))\to\mu_p(A)\mu_p(B)$。若 $A$ 在 $p$ 下不变模零集，则取 $B=A$ 使左边恒为 $\mu_p(A)$，故 $\mu_p(A)=\mu_p(A)^2$，即遍历性。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

令 $\mathcal B_n$ 由 $p^{-n}(B)$（$B$ 为 Borel 集）及零集生成。任一 $U^nf=f\circ p^{\circ n}$ 是 $\mathcal B_n$ 可测。反向所有生成的非零集类的指标函数都可写成 $U^n\mathbf1_B$（原像族是 $\sigma$ 代数，加入零集并不改变 $L^2$ 等价类），其线性组合在 $L^2(\mathcal B_n)$ 中稠密。由于等距 $U^n$ 的像闭，得 $\mathcal H_n=U^nL^2=L^2(\mathcal B_n)$。由第一题 $\mathcal L^n=(U^n)^*$、$\mathcal L^n U^n=I$，因此 $Q_n=U^n\mathcal L^n$ 自伴，且 $Q_n^2=U^n(\mathcal L^n U^n)\mathcal L^n=Q_n$。它的值域包含于 $\mathcal H_n$，而它作用于 $U^nf$ 给自身，故像正好为 $\mathcal H_n$。因此它是该闭子空间的正交投影，也就是 $L^2$ 条件期望。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

由强收敛结论、$U$ 等距且保常数，

$$
\|Q_nf-\int f\|_2=\|U^n(\mathcal L^nf-\int f)\|_2
=\|\mathcal L^nf-\int f\|_2\longrightarrow0.
$$

若 $A\in\bigcap_n\mathcal B_n$，则其指标在全部 $\mathcal H_n$ 上，故 $Q_n\mathbf1_A=\mathbf1_A$，取极限得 $\mathbf1_A=\mu_p(A)$ 于 $L^2$；因指标只取零一，概率也只能为零或一。故尾部平凡。一般递减的闭子空间 $\mathcal H_n$ 的正交投影 $Q_n$ 满足 $Q_nQ_m=Q_mQ_n=Q_m$ 当 $m\ge n$（因 $\mathcal H_m\subset\mathcal H_n$），继而

$$
\|Q_nf-Q_mf\|^2=\|Q_nf\|^2-\|Q_mf\|^2.
$$

投影范数单调且非负，故此差趋零，$Q_nf$ 是 Cauchy 列，收敛到 $q$。对固定 $n$，充分晚的像均属于闭子空间 $\mathcal H_n$，故 $q$ 属于所有子空间的交。每个交内向量 $v$ 都满足 $\langle f-Q_nf,v\rangle=0$，取极限 $f-q$ 与交正交，所以 $q$ 恰为交上的正交投影。在当前测度体系中，已知它等于常数积分。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

幂映射满足 $U^ne_k=e_{d^nk}$；第114章证明 $\mathcal L^ne_k=e_{k/d^n}$ 当 $d^n\mid k$，否则为零。因此 $Q_ne_k=e_k$ 若 $d^n\mid k$，否则零。对于 $f\in L^2(\mathbb T)$、Fourier 系数 $(a_k)_{k\in\mathbb Z}$，由 Parseval（及算子有界延拓）得到

$$
\|\mathcal L^nf-a_0\|_2^2
=\sum_{\substack{k\ne0\\d^n\mid k}}|a_k|^2
\le\sum_{|k|\ge d^n}|a_k|^2\to0.
$$

平方和收敛使尾部趋零，且 $a_0=\int f$。从而直接验证转移算子的强收敛。相同式子也是 $Q_nf$ 的非零频率能量，吻合投影只保留可由第 $n$ 次幂映射观测到的频率之解释。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

令 $R=|a|^{-1/(d-1)}$，则 $|p(z)|/R=(|z|/R)^d$。迭代后 $|p^{\circ n}(z)|=R(|z|/R)^{d^n}$，故填充 Julia 集为闭圆盘 $|z|\le R$，Julia 集为其圆周。由逃逸 Green 函数定义，

$$
G(z)=\log^+(|z|/R).
$$

圆周上 Green 平衡测度为归一化均匀角测度（圆外位势为 $\log|z|$，圆内为 $\log R$）。圆周的导数模为 $d|a|R^{d-1}=d$，故 $\chi_\mu(p)=\log d$。唯一临界点零按重数计 $d-1$ 次，$G(0)=0$；临界高度公式亦恰给 $\log d$。最高次系数改变了半径，却恰好不改变在相应平衡测度下的导数模。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

记 $x_k=p^{\circ k}(0)$，则 $x_1=c\ge2$，$x_{k+1}=x_k^2+c\ge x_k^2$。归纳得 $x_k\ge c^{2^{k-1}}\to\infty$。对 $k\ge1$，

$$
2^{-k-1}\log x_{k+1}
=2^{-k}\log x_k+2^{-k-1}\log(1+c/x_k^2).
$$

从 $k=1$ 开始累加，再令 $k\to\infty$，得

$$
G(0)=\tfrac12\log c+\sum_{k=1}^\infty 2^{-k-1}\log(1+c/x_k^2).
$$

每项非负；因 $x_k\ge c$，对数至多 $\log(1+1/c)$，而系数和为 $1/2$。故题设区间成立。临界点仅零，指数区间为

$$
\log2+\tfrac12\log c\le\chi_\mu(p)
\le\log2+\tfrac12\log c+\tfrac12\log(1+1/c).
$$

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

链式恒等式给 $(p^{\circ m})'=\prod_{j=0}^{m-1}(p'\circ p^{\circ j})$。将 $p'$ 按计重临界点 $c$ 分解，则每个 $j,c$ 的因子为常数乘 $p^{\circ j}(z)-c$。这个多项式有 $d^j$ 个计重根 $w$；对每个根，由 Green 函数动力关系 $G(p^{\circ j}(w))=d^jG(w)$ 得 $G(w)=d^{-j}G(c)$。故该因子的全部零点高度之和为 $G(c)$，对 $c$ 及 $j$ 求和，得到 $m\sum_cG(c)$。若某点同时为多个因子的根，乘积的零点阶数是各因子的阶数之和，这正是按因子加和时的重数。因此没有漏算，也不能将共有根去重再求和。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

首先 $\log|p'|$ 由全局位势可积，而且 $\mu$ 无原子。每个迭代导数的零点是有限集，平衡测度赋零质量，在其他点链式法则给

$$
\log|(p^{\circ m})'|=\sum_{j=0}^{m-1}\log|p'|\circ p^{\circ j}.
$$

每个右侧函数因不变性仍可积，且积分等于 $\int\log|p'|d\mu$。故左侧几乎处处等于可积函数，积分为 $m\int\log|p'|d\mu$。零点处的真实对数为负无穷，但它们是零测集，不影响 $L^1$ 等价类以及积分；所以无需无临界点假设。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

令 $H(z)=\log^-|p'(z)|$。其非负且可积。对 $\eta>0$，由尾积分公式和尾函数非增性，

$$
\sum_{n\ge1}\mu(H>\eta n)
\le \eta^{-1}\int_0^\infty\mu(H>t)\,dt
=\eta^{-1}\int H\,d\mu<\infty.
$$

不变性给事件 $H(p^{\circ n}(z))>\eta n$ 的概率仍是 $\mu(H>\eta n)$，故第一 Borel–Cantelli 引理给几乎处处的有限次发生。这相当于题设的导数小值事件。取可数多个 $\eta\downarrow0$ 得 $n^{-1}\log^-|p'(p^{\circ n}(z))|\to0$。这控制单步导数在长轨道时刻不会极端指数小，而 Lyapunov 指数则控制整个链式乘积的长期平均；前者来自可积性，不需要遍历性，后者需借遍历定理确定平均，两者不能互相替代。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

初始 $n=1$，将 $B=J$ 代入平衡性式，得到 $\mu(A_{i_0})=1/d$。对任意 $n\ge2$，定义尾词集

$$
B=A_{i_1}\cap p^{-1}(A_{i_2})\cap\cdots\cap p^{-(n-2)}(A_{i_{n-1}}).
$$

由归纳假设 $\mu(B)=d^{-(n-1)}$。全词集正是 $A_{i_0}\cap p^{-1}(B)$，故 $\mu$ 质量 $d^{-1}\mu(B)=d^{-n}$。含有零标签 $A_0$ 的任意有限词属于若干零测集原像的并，由不变性质量为零。因此长度 $n$ 的分割有 $d^n$ 个等概率非零原子，其 Shannon 熵为 $-d^n d^{-n}\log(d^{-n})=n\log d$，每步熵率为 $\log d$。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

令 $f_j=p^{\circ j}$，$f_0(z)=z$。由 Cauchy–Riemann 方程，$z=x+iy$ 时参数向量 $\partial_x\Phi_n=(f_j'(z))_j$、$\partial_y\Phi_n=(i f_j'(z))_j$，它们在实欧氏内积下正交且平方长度同为

$$
g(z)=\sum_{j=0}^{n-1}|f_j'(z)|^2\ge1.
$$

故诱导度量为 $g(dx^2+dy^2)$，面积元为 $g\,dxdy$。该二维共形度量的 Laplace 算子为 $g^{-1}\Delta_{x,y}$；由于 $f_j$ 全纯，$\Delta_{x,y}|f_j(z)-f_j(z_0)|^2=4|f_j'(z)|^2$。相加再除以 $g$，就得到 $\Delta_{\Gamma_n}|Z-Z_0|^2=4$。这条恒等式并不随环境维数 $n$ 改变。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

$p^{\circ j}(z)=z^{d^j}$，导数平方模为 $d^{2j}|z|^{2(d^j-1)}$。因此参数闭圆盘上的第 $j$ 项面积为

$$
\int_0^{2\pi}\int_0^1d^{2j}r^{2d^j-2}r\,dr\,d\theta
=\pi d^j.
$$

全部项相加为 $\pi(d^n-1)/(d-1)$。当 $j=0$，即恒等函数面积 $\pi$，亦由公式涵盖。对于 $R'=1$，所有迭代都留在单位盘的参数区域恰为单位盘，因此正文面积上界的右端在这个例子中精确达到。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

令 $S$ 是按基数最大、两两 Bowen 距离至少 $\varepsilon$ 的点集。若某点 $z$ 不在任何中心的开 Bowen 球内，则 $d_n(z,w)\ge\varepsilon$ 对所有 $w\in S$，因而可将 $z$ 加入 $S$，与基数最大矛盾。故开球覆盖。按中心任意固定编号，将所有点赋给包含它的第一个球，得到 Borel 中心编号。

设两点有同一中心和同一零掩码。由三角不等式，$d_n(z,w)<2\varepsilon$。在零掩码为一的位置，两点都属于 $K_0$，标签相同；在零掩码为零的位置，它们都属于某个 $K_i$、$i\ge1$。如果属于不同非空紧集，距离至少为两紧集间距，大于 $2\varepsilon$，矛盾。所以每个位置的标签一致，轨迹词完全确定。掩码因此只用于解开剩余集标签与非零标签的潜在冲突。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

令 $\mathcal P^{(n)}=\bigvee_{j=0}^{n-1}p^{-j}\mathcal P$，$\mathcal Q^{(n)}$ 类似。有限分割的熵链式法则和条件化只减熵给

$$
\begin{aligned}
H(\mathcal P^{(n)})&\le H(\mathcal Q^{(n)})+
H(\mathcal P^{(n)}\mid\mathcal Q^{(n)})\\
&\le H(\mathcal Q^{(n)})+
\sum_{j=0}^{n-1}H(p^{-j}\mathcal P\mid p^{-j}\mathcal Q)\\
&=H(\mathcal Q^{(n)})+nH(\mathcal P\mid\mathcal Q)
\le H(\mathcal Q^{(n)})+n\delta\log m.
\end{aligned}
$$

最后一项因为 $\mathcal Q$ 的正标签已知道 $\mathcal P$ 标签，而在零标签上最多还有 $m$ 种可能。除以 $n$ 取极限即第一条熵率不等式。中心与掩码对 $\mathcal Q$ 词的编码给 $H(\mathcal Q^{(n)})\le\log s_n(\varepsilon)+nH_2(\delta)$；代入几何上界 $s_n(\varepsilon)\le C_\varepsilon d^n$，得到 $h_\mu(p,\mathcal P)\le\log d+H_2(\delta)+\delta\log m$。取 $\delta\downarrow0$，对所有有限分割成立，从而 $h_\mu(p)\le\log d$。逆分支标签只需提供一个熵率为 $\log d$ 的分割以达下界，不必证明它生成整个 Borel 信息。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

由 $0<h\le1$，$n=\lfloor\log(1/h)/\log L\rfloor\ge0$，并有 $L^nh\le1$。基例 $|w-x|=h$。若 $|p^{\circ j}(w)-p^{\circ j}(x)|\le L^jh\le1$ 对 $j<n$ 继承成立，且 $p^{\circ j}(x)\in K\subset\{|z|\le R\}$，则 $p^{\circ j}(w)$ 在半径 $R+1$ 的圆盘中。连接两点的线段亦在圆盘内，故应用 Lipschitz 常数 $L$ 后下一步距离至多 $L^{j+1}h\le1$。归纳成立到第 $n$ 步。又 $n>\log(1/h)/\log L-1$，因此

$$
d^{-n}\le d\exp[-(\log d)\log(1/h)/\log L]=d h^\alpha.
$$

这样使用 $G(p^{\circ n}(w))$ 的紧集上界是合法的。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

$p^{\circ n}(z)=z^{d^n}$，所以 $G(z)=\log^+|z|$。实函数 $s\mapsto\log^+s$ 在 $s\ge0$ 上 Lipschitz 常数为一：当 $s\le1$ 为零，当 $s>1$ 导数为 $1/s\le1$，跨越一时用分段连续和相同上界。再由反向三角不等式 $||z|-|w||\le|z-w|$，得 $|G(z)-G(w)|\le|z-w|$ 对所有 $z,w$ 成立。另一方面，正文使用半径 $R+1$ 上的 $p'$ 界，取 $R=1$，最小的该导数上界为 $d\,2^{d-1}$，由此得到的 $\alpha=\log d/\log(d\,2^{d-1})<1$。保守轨道估计仍正确，但本例的最佳 Lipschitz 正则性明显更强。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

对 $0<D<r$，令 $s=D/r$，则

$$
M_r(D)-\log D=-\log s-\frac12+\frac{s^2}{2}.
$$

其导数 $s-1/s<0$ 在 $(0,1)$ 成立，在 $s=1$ 值为零，因此差核非负。进一步 $s\le1/2$ 时，直接用 $-\log s\ge\log2$ 和 $s^2/2\ge0$ 给下界 $\log2-1/2>0$。当 $D\ge r$ 差核为零。由圆盘平均恒等式，在 $z\in J$ 处有

$$
(\log2-\tfrac12)\mu(B(z,r/2))
\le\frac1{\pi r^2}\int_{B(z,r)}G(w)dA(w)-G(z)\le C r^\alpha.
$$

重标半径并对一般中心使用支撑交点和双倍半径，就得统一球质量界。若 $z\in J$ 的某开邻域中 $\mu$ 质量为零，缩小为圆盘则 $\Delta G=0$ 在其中，Weyl 引理和连续性给调和性。由 $G\ge0,G(z)=0$ 及强最小原理，$G$ 在盘中恒为零；但 $z$ 为填充集边界，任意盘包含 $G>0$ 的逃逸点，矛盾。故平衡测度支撑为全部 $J$。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

令 $(E_i)$ 为集合 $E$ 的一个可数覆盖，$\operatorname{diam}E_i=d_i\le\delta\le1/2$。若 $d_i>0$，选 $z_i\in E_i$，有 $E_i\subset B(z_i,2d_i)$，故由质量界 $\mu^*(E_i)\le C_8(2d_i)^\alpha$。若 $d_i=0$ 且非空，$E_i$ 是单点，其测度为零（也可用质量界令半径趋零），空集同样零。因此由外测度次可加性，

$$
\mu(E)\le\sum_i\mu^*(E_i)\le 2^\alpha C_8\sum_i d_i^\alpha.
$$

取全部允许覆盖的下确界，再令 $\delta\downarrow0$，得 Hausdorff $\alpha$ 阶测度至少 $\mu(E)/(2^\alpha C_8)>0$（采用直径幂和的规范化）。故 $\dim_H E\ge\alpha$。对 $E=J$ 有 $\mu(J)=1$，得到相同下界。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

对任意 $D>0$，

$$
D^{-s}\le1+s\int_0^1r^{-s-1}\mathbf1_{\{D<r\}}\,dr.
$$

当 $D<1$ 时右侧等于 $1+s\int_D^1r^{-s-1}dr=D^{-s}$，当 $D\ge1$ 时右侧等于一而左侧不超过一。$D=0$ 时两端都为无穷，也可按扩展值理解。代入 $D=|z-w|$ 并用 Tonelli，

$$
\int|z-w|^{-s}d\mu(w)\le1+s\int_0^1r^{-s-1}\mu(B(z,r))dr
\le1+sC_8\int_0^1r^{\alpha-s-1}dr.
$$

当 $s<\alpha$ 时，值为 $1+sC_8/(\alpha-s)$，再对 $z$ 积分即可控制能量。若 $s\ge\alpha$，最后一个粗上界积分发散，只说明这一估计不能证明有限性，并不说明真实球质量不可能比 $r^\alpha$ 小、更不能单凭它推断实际 Riesz 能量发散。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

若 $a$ 为周期 $m$ 点，轨道有限，故 $a\in K$。反设 $a$ 在 $K$ 内部，则有 $\rho>0$ 使闭圆盘 $\overline B(a,\rho)\subset K$。由于 $K$ 紧且正向不变，存在 $R$ 使 $|p^{\circ mn}(z)|\le R$ 对所有 $z$ 在盘内和所有 $n\ge1$ 成立。Cauchy 导数估计给 $|(p^{\circ mn})'(a)|\le R/\rho$。但链式法则和 $p^{\circ m}(a)=a$ 给该导数等于 $\lambda^n$，排斥性 $|\lambda|>1$ 使其无界，矛盾。因此 $a\notin\operatorname{int}K$ 而属于 $K$，必为 Julia 点。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

设 $q$ 在 $V$ 单叶全纯且导数无零，$B\subset q(V)$ 为 Borel 集。取 $F=\mathbf1_{(q|_V)^{-1}(B)}$，则对每个目标点 $w$，

$$
\sum_{q(z)=w}\operatorname{mult}_z(q-w)F(z)=\mathbf1_B(w),
$$

因为目标在 $B$ 时恰有一个非临界逆像在指定分支内，否则没有。用平衡关系对 $w$ 积分，左侧等于 $D\int F\,d\mu$，右侧为 $\mu(B)$，故得缩放。对 Koenigs 域，$q$ 从 $V_{s/|\lambda|}$ 单叶映到 $V_s$ 且无临界点，故 $\mu(V_{s/|\lambda|})=D^{-1}\mu(V_s)$。从 $s=s_0$ 起归纳，便得到 $\mu(V_{s_0|\lambda|^{-n}})=D^{-n}\mu(V_{s_0})$。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

令 $\kappa=\log D/\log|\lambda|$。对于 $0<s\le s_0$，取 $n$ 满足 $s_0|\lambda|^{-n-1}<s\le s_0|\lambda|^{-n}$，则有

$$
D^{-n-1}\mu(V_{s_0})\le\mu(V_s)\le D^{-n}\mu(V_{s_0}).
$$

同时 $D^{-n-1}<(s/s_0)^\kappa\le D^{-n}$，故 $\mu(V_s)$ 夹于两个固定正倍数的 $s^\kappa$ 之间。圆盘包含给 $V_{r/C}\subset B(a,r)\subset V_{r/c}$（取足够小半径），故有正常数 $C_1,C_2$ 使 $C_1 r^\kappa\le\mu(B(a,r))\le C_2r^\kappa$。取对数，得到 $\log\mu(B(a,r))=\kappa\log r+O(1)$，除以 $\log r\to-\infty$ 即得极限 $\kappa$。此证法只将归一化质量夹在两个正常数之间，允许在两侧之间振荡，所以未确定其单点极限。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

不动点解 $a=a^2-c$。正根

$$
a=\frac{1+\sqrt{1+4c}}2>2\quad(c>2).
$$

其乘子 $p'(a)=2a=1+\sqrt{1+4c}>4$，故为排斥不动点且处于 Julia 集。应用本章公式，局部维数为

$$
\kappa(a)=\frac{\log2}{\log(1+\sqrt{1+4c})}<\frac{\log2}{\log4}=\frac12.
$$

当 $c\downarrow2$ 时，此点的局部维数从下面趋于 $1/2$，与 Chebyshev 模型 $z^2-2$ 的端点相符。这里没有求整个 Julia 集的 Hausdorff 维数。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

对 $z\in V_{s_0|\lambda|^{-n}}$，逆分支迭代给 $z=f^{\circ n}(w)$、$w\in V_{s_0}$，且 $G(z)=D^{-n}G(w)\le D^{-n}\sup_{V_{s_0}}G$。选择与 $|\phi(z)|$ 相当的基本离散尺度并使用 $|\phi(z)|\asymp|z-a|$，得到 $G(z)\le C|z-a|^\kappa$。

因 Julia 点 $a$ 是填充集的边界，取 $w\in V_{s_0}\setminus K$，故 $G(w)>0$。沿 $z_n=f^{\circ n}(w)$，有 $|z_n-a|\asymp|\lambda|^{-n}$，以及 $G(z_n)=D^{-n}G(w)$。因此对任意 $\eta>0$，

$$
\frac{G(z_n)}{|z_n-a|^{\kappa+\eta}}
\ge C'|\lambda|^{n\eta}\to\infty.
$$

从而不能将增长指数提高到 $\kappa+\eta$。此证明比较的是 $G(z)-G(a)=G(z)$ 与到固定点的距离，而邻域 Hölder 连续要求对任意邻域内两点 $z,w$ 用 $|z-w|^\kappa$ 控制函数差；后者明显更强（若 $\kappa>1$，在连通开域上这种 Hölder 界甚至强迫函数常值），所以不能将两者混同。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

此时 $F(z)=z^{d^m}$，在 $|z|=1$ 上 $|F'(z)|=d^m$，可取 $\lambda=d^m>1$。且所有点均有 $|(p^{\circ n})'(z)|=d^n$，所以 $\chi(z)=\log d$。由第120.4节，$\log\mu(B(z,r))/\log r\to\log d/\log d=1$ 对每个 Julia 点成立。这也与均匀圆周角测度一致。

</div>
<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

取 $q\in(1/\lambda,1)$。由连续性和紧性，存在 $J$ 的开邻域 $W$ 使 $|F'|>1/q$。每个 $a\in J$ 取 $U_a\subset W$ 让 $F|_{U_a}$ 共形双射到开像；再取较小 $V_a$ 使紧闭包在 $U_a$ 中。用有限个 $V_{a_i}$ 覆盖 $J$。对每个 $i$，$F(\overline{V_{a_i}})$ 是 $F(U_{a_i})$ 内的紧集，其到补集距离为正；若补集空，可用任意正数作为下界。取全部这些正下界的最小值并令 $2\delta$ 严格小于它。任取 $z\in J$，有 $z\in V_{a_i}$，于是 $B(Fz,2\delta)\subset F(U_{a_i})$，可用该全纯逆定义 $h_z$。链式法则给逆导数模小于 $q$。沿圆盘内直线段从 $Fz$ 积分到任意 $w$，有 $|h_z(w)-z|\le q|w-Fz|<2q\delta$，即所需圆盘包含。

</div>
<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

取 $k=2$，因为 $\lambda^2=4$。对于 $n\ge3$，第120.3节的上下界成为

$$
\frac1{10}4^{-(n+2)}=\frac{4^{-n}}{160}
\le\mu(B(x,r_n))\le4^{-(n-2)}=16\cdot4^{-n}.
$$

取对数得 $-\log160\le \log\mu(B(x,r_n))+n\log4\le\log16$。两侧都是常数，既与 $n$ 无关也与 Julia 集上的点无关。

</div>
<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

因为 $F'(z)=(p^{\circ m})'(z)$ 在 $J$ 上非零，其链式乘积的第一因子 $p'(z)$ 也非零。由紧性和完全不变性，存在 $0<L\le U<\infty$ 使 $L\le|p'(z)|\le U$ 对所有 $z\in J$ 成立。写 $N=mn+j$、$0\le j<m$，链式法则给

$$
\log|(p^{\circ N})'(x)|-\log|(p^{\circ mn})'(x)|
=\sum_{k=mn}^{mn+j-1}\log|p'(p^{\circ k}(x))|.
$$

此差绝对值至多 $m\max(|\log L|,|\log U|)$。因 $mn/N\to1$，若子序列 $1/(mn)\log|(p^{\circ mn})'|$ 有极限，则完整归一化增长也趋同一值。

</div>
<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

令 $A_n=n^{-1}\log|(F^{\circ n})'(x)|$，其值介于 $\log\lambda>0$ 与 $\log M$。由第120.3节，对 $r_{n+1}<r\le r_n$，

$$
\frac{\log\mu(B(x,r))}{\log r}
=\frac{n\log D+O(1)}{nA_n+O(1)}=\frac{\log D}{A_n}+O(n^{-1}),
$$

其中分母统一远离零且 $A_n$ 有统一界。反之每个 $r_n$ 都可取作考察尺度，所以连续半径的上下极限分别等于离散序列 $\log D/A_n$ 的上下极限，即

$$
\underline d_\mu(x)=\frac{\log D}{\limsup A_n},\qquad
\overline d_\mu(x)=\frac{\log D}{\liminf A_n}.
$$

量的是指定测度的球质量衰减指数；集合 Hausdorff 维数则由小直径覆盖的代价决定，既不使用指定测度，也不只看一个点。因此无理由把两种量默认等同。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

若 $x_n\to x$，对任意 $y\in B(x,r)$ 有 $|x-y|<r$，故充分大的 $n$ 满足 $y\in B(x_n,r)$。因此 $\mathbf1_{B(x,r)}(y)\le\liminf_n\mathbf1_{B(x_n,r)}(y)$，Fatou 引理给 $\nu(B(x,r))\le\liminf_n\nu(B(x_n,r))$，即下半连续。若幂界对全部有理 $0<q<r_0$ 成立，取有理 $q_k\uparrow r<r_0$。因为 $B(x,q_k)\uparrow B(x,r)$，测度从下连续，两条幂界取极限即可得到实半径版本。

</div>
<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

取 $0<r<2r_0$ 且令 $E$ 内 $r$-分离的点极大。因 $E$ 有界，任何这样的点集都是有限的（半径 $r/2$ 不交圆盘面积受一个大圆盘控制），故可以逐次贪心构造极大点集。它们的 $r/2$ 开球不交，每个由假设有质量至少 $C(r/2)^\alpha$，故点数 $N\le C^{-1}(2/r)^\alpha$。若某点不在任一半径 $r$ 开球内，能加入点集且仍 $r$-分离，违背极大性。因此由这些半径 $r$ 圆盘覆盖 $E$。

</div>
<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

$\beta=(1+\sqrt{13})/2$ 严格小于 $5/2$，所以 $3-\beta>1/2$。如正文，对 $z\in J$ 有 $|z|^2\ge3-\beta$，于是

$$
|p'(z)|=2|z|\ge2\sqrt{3-\beta}>\sqrt2>1 .
$$

且 $0\mapsto-3$，$3>\beta$ 保证其后轨道逃逸。故唯一临界点的 $G(0)>0$，本章精确维数公式给 $\dim_H\mu=\log2/(\log2+G(0))<1$。

</div>
<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

因为 $A^{-1}(B(Ax,r))=B(x,r/|a|)$，有 $(A_\#\nu)(B(Ax,r))=\nu(B(x,r/|a|))$。若原点局部维数为 $s$，则

$$
\frac{\log (A_\#\nu)(B(Ax,r))}{\log r}
=\frac{\log\nu(B(x,r/|a|))}{\log(r/|a|)}\,
\frac{\log(r/|a|)}{\log r}\longrightarrow s.
$$

满测点集经推前仍满测，所以精确维数保持。第116章说明共轭多项式的 Green 测度为此推前，且导数模在相应点相同，故一致膨胀保持，其测度维数也不变。

</div>
<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

第120章每个 $x\in E_\ell$ 的局部维数是 $s=\log d/\ell>0$。对任意 $\epsilon>0$，按阈值把 $E_\ell$ 分解为各点在 $0<r<1/j$ 有 $\mu(B(x,r))\ge r^{s+\epsilon}$ 的集合，可由第121.3节的分离圆盘覆盖证明每一集合维数不超过 $s+\epsilon$。可数并保持上界，令 $\epsilon\to0$ 得 $\dim_HE_\ell\le s$。若 $\ell=\chi_\mu$，Birkhoff 定理及第116章说明 $E_\ell$ 满测。它为 Borel，因为 Lyapunov 指数由 Julia 集上连续函数 $m^{-1}\log|(p^{\circ m})'|$ 的逐点极限定义，在一致膨胀下导数非零。由 $\dim_H\mu=s$ 的定义得 $\dim_HE_\ell\ge s$，故等号成立。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

$\beta=(1+\sqrt{13})/2$、$a=\sqrt{(5-\sqrt{13})/2}$。因 $\sqrt{13}<4$，有 $a^2>1/2$，所以 $q=1/(2a)<1/\sqrt2<1$。对 $|z|\le\beta$，$|3+z|\ge3-\beta=a^2>0$，且 $\operatorname{Re}(3+z)>0$，故可用解析主平方根定义两分支；其导数模不超过 $q$。线段 $z_1$ 到 $z_2$ 留在闭圆盘 $D$ 中，积分得 $|f_\pm(z_1)-f_\pm(z_2)|\le q|z_1-z_2|$，这证明了复圆盘上的收缩性。又 $|f_\pm(z)|\le\sqrt{3+\beta}=\beta$，故映入自身。

</div>
<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

设 $z\in K$，其轨道全部在 $D$。在每个 $p^{\circ j}(z)$ 的两个逆像中，$p^{\circ(j-1)}(z)$ 必为相应的 $f_{\omega_j}(p^{\circ j}(z))$，故递归确定一个符号串 $\omega$。因为复圆盘收缩，

$$
|z-f_{\omega_1\cdots\omega_n}(0)|\le q^n |p^{\circ n}(z)|\le\beta q^n\longrightarrow0.
$$

近似点为实数且落在相应嵌套区间，因区间直径趋零，极限就是 $x_\omega$。仅在实区间内证明收缩，只能够得到实编码点形成一个不变紧集，不能排除填充集还含反复迭代不逃逸的非实点。本题的复圆盘统一收缩是从任意复填充点逼近实点的必要证明步骤。

</div>
<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

若两个不同串的前 $n$ 符号相同而下一符号不同，则两编码点处于 $f_w(I_+)$ 与 $f_w(I_-)$，二者不交（$f_w$ 单射且一级区间不交），故单射。任意 $z\in K=J$ 有编码由第122章证明，所以满射。前 $n$ 符号相同的点距离不超过 $2\beta q^n$，说明连续。符号空间紧、目标 Hausdorff，连续双射为同胚。再由逆分支恒等式 $p\circ f_{\omega_1}=I$，取嵌套极限得 $p(x_\omega)=x_{\mathrm{shift}\omega}$，即动力共轭。Green 测度在长度三的圆柱上的质量为 $2^{-3}=1/8$，所以指定 $+,-,+$ 的概率为 $1/8$。

</div>
<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

每个 $\log|f_\pm'|$ 的导数绝对值至多 $L_0=1/[2(c-\beta)]$。对复合逆分支，

$$
\log|f_w'(x)|=\sum_{j=1}^n\log|f_{w_j}'(f_{w_{j+1}\cdots w_n}(x))|.
$$

每个末尾复合的 Lipschitz 常数至多 $q^{n-j}$。故在两点取差的绝对值至多 $L_0|x-y|\sum_{j=1}^nq^{n-j}\le 2\beta L_0/(1-q)$。几何级数求和的常数与 $n$ 无关，这正是反复复合也不会累积成无界相对畸变的原因。

</div>
<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

一级间隙长度为 $2a$，父区间 $I$ 长度 $2\beta$，故比例为 $g=a/\beta$。对任意父字 $w$，在父区间内删除的间隙是 $f_w((-a,a))$，其相对于父区间的长度比例为

$$
\frac{\int_{-a}^a |f_w'|}{\int_{-\beta}^\beta |f_w'|}
\ge\frac{2a\inf_I|f_w'|}{2\beta\sup_I|f_w'|}\ge g/C.
$$

所以 $|I_{w+}|+|I_{w-}|\le(1-g/C)|I_w|$。对第 $n$ 层所有父字求和并归纳得 $\sum_{|w|=n}|I_w|\le 2\beta(1-g/C)^n$，指数趋零。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

对任意长度 $n$ 的 $w$ 和长度 $m$ 的 $v$，$C^{-1} l_wl_v\le l_{wv}\le C l_wl_v$；取 $s$ 次幂并对两字独立求和（每个长度 $n+m$ 的字恰有唯一分解）得到 $C^{-s}Z_n Z_m\le Z_{n+m}\le C^s Z_n Z_m$。记 $a_n=\log Z_n$、$K=s\log C$，则 $a_n+K$ 次可加，$a_n-K$ 超可加。若直接证明，对固定 $n$，将任意大整数写为 $mn+j$（$0\le j<n$），迭代次可加式并除以整数，得上极限至多 $(a_n+K)/n$；超可加给下极限至少 $(a_n-K)/n$。两者相差至多 $2K/n$ 对任意 $n$ 成立，令 $n\to\infty$ 得极限存在（粗收缩界已保证有限）。固定 $n$ 再取重复字长 $mn$ 的上述界，或直接用两个极限不等式，即得 $P$ 的夹界。

</div>
<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

此时 $r_-=1/(1+\sqrt{13})$，$q=1/(2\sqrt{(5-\sqrt{13})/2})$，所以

$$
\frac{\log2}{\log(1+\sqrt{13})}\le s_*\le
\frac{\log2}{\log\big(2\sqrt{(5-\sqrt{13})/2}\big)}.
$$

因为 $a^2=(5-\sqrt{13})/2<1$（$\sqrt{13}>3$），$2a<2$，故右端粗上界大于一。真正的 $P(1)\le\log(1-g/C)<0$ 来自正间隙的统一比例删除。结合 $P(0)>0$ 和严格递减性，$s_*<1$。

</div>
<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

利用第123.1节夹界，若

$$
\log Z_n(s)-s\log C>0,
$$

则 $P(s)>0$，故 $s<s_*$；若 $\log Z_n(s)+s\log C<0$，则 $P(s)<0$，故 $s>s_*$。等价地 $Z_n(s)>C^s$ 确定前者而 $Z_n(s)<C^{-s}$ 确定后者。当两个条件均不成立时，该层数据不足以由此夹界作确定判断，不应根据 $Z_n(s)$ 略大或略小于一擅自判定。误差宽度为 $2s\log C/n$。

</div>
<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

由于 $r<2\beta$，空字还未满足停止条件。任一无限串在长度充分大时圆柱直径至多 $2\beta q^n<r$，所以必首次停止，且停止层数有统一上界，从而停止字集合有限。首次停止的性质排除了两个不同停止字互为前缀；不同字在第一次分歧处落入不交子区间，之后仍不交。设停止字 $wv$ 的末符号 $v$ 长度一、父字 $w$，有 $|I_w|>r$ 且 $|I_{wv}|\le r$。准乘法性给 $|I_{wv}|\ge C^{-1}l_v |I_w|\ge C^{-1}r_-|I_w|>\kappa r$。任意半径 $r$ 平面圆盘的实轴交集长度至多 $2r$；相交的停止区间因长度至多 $r$，都位于将其两端各扩展 $r$ 的区间内（若实轴交集为空则没有相交者）。所有这些不交区间总长度至多 $4r$，每个长度至少 $\kappa r$，故数目不超过 $4/\kappa$。

</div>
<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

等比情形每个字长 $n$ 的归一化长度为 $a_0^n$，所以 $Z_n(s)=2^n a_0^{ns}$、压力 $P(s)=\log2+s\log a_0$。唯一零点暨集合维数为 $s_*=\log2/\log(1/a_0)$。等概率符号测度的第 $n$ 层质量 $2^{-n}=a_0^{ns_*}$。由停止区间论证有小球质量上界 $C r^{s_*}$；任意点的编码圆柱取足够小的层使其长度首次小于 $r/2$，该圆柱包含在以该点为中心的半径 $r$ 圆盘内，而其长度仍至少为 $a_0r/2$。它的质量因此至少是常数倍 $r^{s_*}$，所以每点的局部维数均为 $s_*$。在非等比情形里相同层数的圆柱几何长度可不同，普通符号概率与几何压力概率未必相同，因此不能把一个固定收缩比的公式直接用于整个集合。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

对 $n=|w|\le N$，$\eta_N([w])=\sum_{|v|=N-n}l_{wv}^s/Z_N(s)$。准乘法给

$$
C^{-s}l_w^s \frac{Z_{N-n}(s)}{Z_N(s)}
\le\eta_N([w])\le C^s l_w^s\frac{Z_{N-n}(s)}{Z_N(s)} .
$$

长度和的双边界使比值在 $C^{-2s}e^{-nP}$ 到 $C^{2s}e^{-nP}$ 之间，因此整体常数为 $C^{3s}$。弱极限 $\eta$ 保持此界。对移位 $k$，有 $(\sigma^k)_*\eta([w])=\sum_{|v|=k}\eta([vw])$，故上界为

$$
C^{3s}e^{-(n+k)P}\sum_{|v|=k}l_{vw}^s
\le C^{4s}e^{-(n+k)P} l_w^s Z_k
\le C^{5s}e^{-nP} l_w^s .
$$

下界同理得到 $C^{-5s}e^{-nP}l_w^s$。这里对整个前缀 $v$ 只用一次准乘法性，而不是对每个符号逐次使用畸变因子；$Z_k$ 的指数因子抵消 $e^{-kP}$，所以常数不随 $k$ 增长。

</div>
<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

当 $s=0$，由所有 $l_w>0$，$Z_n(0)=2^n$，$P(0)=\log2$，常数 $D=C^{5s}=1$，双边界重合为 $\nu_0([w])=2^{-|w|}$。这是公平 Bernoulli 圆柱概率，唯一决定一个 Borel 概率。对每个 $w$，

$$
\nu_0(\sigma^{-1}[w])=\nu_0([+w])+\nu_0([-w])=2\cdot2^{-(|w|+1)}=\nu_0([w]).
$$

由圆柱生成 Borel 集，$\nu_0$ 已不变，所以不必依赖额外移位平均。

</div>
<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

对 $|u|=n,|v|=m$，求和中间词 $a$（$|a|=k$），

$$
\begin{aligned}
\nu_s([u]\cap\sigma^{-(n+k)}[v])
&\le D e^{-(n+k+m)P}\sum_{|a|=k}l_{uav}^s\\
&\le D C^{2s}e^{-(n+k+m)P}l_u^s l_v^s Z_k(s)\\
&\le D C^{3s} e^{-(n+m)P}l_u^s l_v^s\\
&\le D^3 C^{3s}\nu_s([u])\nu_s([v]).
\end{aligned}
$$

最后一步使用 Gibbs 下界。这与正文下界合起来将相关事件概率比较于两个概率的乘积，但常数一般不是1，也不随 $k$ 增大而改善。因此不等式允许相关比值长期偏离1；它足以建立遍历性（没有两个不变正质量互斥事件），却不能单独证明 $\nu_s(A\cap\sigma^{-k}B)\to\nu_s(A)\nu_s(B)$。

</div>
<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

给定 $0<r<2\beta$，沿每条无限编码取首个满足 $|I_w|\le r$ 的前缀。因为每个 $n$ 层区间长度 $\le2\beta q^n$，停止层有统一上界，所以停止字集合有限；其词互不为前缀，故对应区间互不交叠且覆盖 $J$。父字长度大于 $r$，子字长度与父字之比至少 $C^{-1}r_-=\kappa$。因此每个区间长度满足 $\kappa r<|I_w|\le r$。

球与实轴相交于长度至多 $2r$ 的区间，所有被其碰到的停止区间都包含在往两端各扩展 $r$ 的区间中，总长度至多 $4r$。不交性及各长度大于 $\kappa r$ 限制其数量至多 $4/\kappa$。Gibbs 上界使每个区间的质量不超过 $D(r/(2\beta))^{s_*}$，于是给球质量上界。

反过来，$x\in J$ 必属于一个停止区间，整个区间包含于 $\overline B(x,r)$，其长度超过 $\kappa r$，由 Gibbs 下界，$\nu_*(\overline B(x,r))\ge D^{-1}(\kappa r/(2\beta))^{s_*}$。若是开球，使用尺度 $r/2$ 的停止区间，因为该区间包含于 $\overline B(x,r/2)\subset B(x,r)$，下界仅再乘 $2^{-s_*}$。

</div>
<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

任意非空开集包含某个圆柱 $[w]$。由 Gibbs 下界，$\nu_s([w])>0$，所以 $\nu_s$ 有完整支撑。

更进一步，对任意词 $w$ 和单个符号 $i$，Gibbs 双边界与准乘法给

$$
\frac{\nu_s([wi])}{\nu_s([w])}
\ge D^{-2} e^{-P(s)} C^{-s}l_i^s
\ge D^{-2}e^{-P(s)}C^{-s}r_-^s=:\delta>0 .
$$

两种单符号扩张的质量相加为 $\nu_s([w])$，故每种扩张的比例也不超过 $1-\delta$，必有 $\delta\le1/2$。沿任意无限词 $\omega$ 的前 $n$ 个坐标连续应用上界，得 $\nu_s([\omega_1\cdots\omega_n])\le(1-\delta)^n\to0$。由概率对递减集合的连续性，单点 $\{\omega\}$ 质量为零。此证明对 $s=0$ 也成立，对 $s>0$ 不受压力符号影响。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

对 $\omega\in[w]$ 记 $x=\pi_{\rm cod}(\omega)$。由 $f_w(p^n x)=x$ 及导数链式法则，$|f_w'(p^n x)|=\exp(-\sum_{j=0}^{n-1}\phi(\sigma^j\omega))$。而 $l_w=(2\beta)^{-1}\int_I|f_w'(y)|dy$。畸变界使平均值与指定点值的比介于 $C^{-1},C$，所以取负对数，误差不超过 $\log C$。对 $\omega$ 以公平 Bernoulli 概率积分，左侧圆柱常数的期望为 $-\sum_w2^{-n}\log l_w$，右侧和的期望为 $n\chi$，即平均长度等式。

由 $Z_n(s)=2^n\sum_w2^{-n}e^{s\log l_w}$ 及指数函数凸性，

$$
\log Z_n(s)\ge n\log2+s\sum_w 2^{-n}\log l_w\ge n(\log2-s\chi)-s\log C.
$$

除以 $n$ 取极限得到压力下界。这里有限层 Jensen 的严格性本身不必意味着严格压力下界，因为其差值除以 $n$ 可能趋零，这正是正文需要相对熵判据之处。

</div>
<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

若有限指标组 $A$ 的 $p,q$ 总质量分别为 $a,b$（$b>0$），则用权重 $q_i/b$ 对凸函数 $t\log t$ 作 Jensen 得

$$
\sum_{i\in A}p_i\log(p_i/q_i)
=b\sum_{i\in A}(q_i/b)(p_i/q_i)\log(p_i/q_i)
\ge a\log(a/b).
$$

同样对补集应用，得到 $K_n\ge a\log(a/b)+(1-a)\log((1-a)/(1-b))\ge a\log(1/b)-\log2$。若 $K_n\le M$，则 $a\le(M+\log2)/\log(1/b)$。从有限圆柱并推广到开集、再用外正则性，即为正文引理。

仅有 $K_n/n\to0$ 并不能在一般逻辑上保证 $(K_n)$ 有界，例如一个非负数列可按 $\sqrt n$ 增长。这时上述右侧分子若随层数无限增长，就不能在任意有限圆柱并上给统一的绝对连续性估计。正文的特殊信息是 $K_n=n(P-\log2+s\chi)+O(1)$，正因这个可控余项，增长率为零才真的给有界性。

</div>
<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

若 $\nu_s=\mu$ 且 $s>0$，那么对于所有长度 $n$ 的词 $w$，

$$
D^{-1} e^{-nP}l_w^s\le 2^{-n}\le D e^{-nP}l_w^s,
$$

故 $|-\log l_w/n-(\log2-P)/s|\le(\log D)/(sn)$。对固定点对应的词 $+^n,-^n$，畸变公式给

$$
\left|-\log l_{+^n}/n-\log(2\beta)\right|\le\log C/n,\quad
\left|-\log l_{-^n}/n-\log(2(\beta-1))\right|\le\log C/n .
$$

两边分别取极限，均应等于 $(\log2-P)/s$，但 $\beta>\beta-1>0$，其对数不同，矛盾。因此任何 $s>0$ 的 Gibbs 概率都不能是公平 Bernoulli 概率。

</div>
<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

已知 $\chi>0$，令 $d_G=(\log2)/\chi$。第123章压力夹界给

$$
P(d_G)\ge \frac{\log Z_n(d_G)-d_G\log C}{n}.
$$

因此若有限层计算证明 $\log Z_n(d_G)>d_G\log C$，即 $Z_n(d_G)>C^{d_G}$，就有 $P(d_G)>0$，从而压力零点严格大于 $d_G$。如果只知道 $\chi$ 的可靠下界 $\chi_{\rm lo}>0$，可取 $s_{\rm hi}=\log2/\chi_{\rm lo}\ge d_G$，再验证 $\log Z_n(s_{\rm hi})>s_{\rm hi}\log C$，同样给严格证书。数值验证时需以区间下界计算左侧，以区间上界控制右侧。

由本章定理 $P(d_G)>0$，且 $\log Z_n(d_G)\ge nP(d_G)-d_G\log C$。当 $nP(d_G)>2d_G\log C$ 时，证书条件必成立。因此即使不知道何时首次出现，它在充分大层数必出现（若用 $s_{\rm hi}$ 替代，还需该上界足够接近 $d_G$，保证 $P(s_{\rm hi})>0$）。

</div>
<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

对固定相似缩放比例 $a,b$，复合圆柱长度比为沿词的比例乘积，因此 $Z_n(s)=(a^s+b^s)^n$，$P(s)=\log(a^s+b^s)$。公平 Bernoulli 测度的平均对数膨胀指数 $\chi=-(\log a+\log b)/2$。若 $a=b$，则 $P(s)=\log2+s\log a=\log2-s\chi$，其零点为 $\log2/\chi$，与公平测度局部维数一致。

若 $a\ne b$、$s>0$，指数函数严格凸，

$$
\frac{a^s+b^s}{2}>\exp\left(\frac{s}2(\log a+\log b)\right).
$$

取对数并乘回二的因子，得 $P(s)>\log2-s\chi$。于是 $P(\log2/\chi)>0$，严格递减性给其零点大于公平测度维数。零点位于 $(0,1)$，因为 $P(0)=\log2>0$ 而 $a+b<1$ 使 $P(1)<0$。在相似模型中有限层 Jensen 差恰为线性增长项，而非线性逆分支系统的长度只准乘法，需要正文的精确论证。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

当 $s<0$，长度准乘法式 $C^{-1}l_wl_v\le l_{wv}\le C l_wl_v$ 在取 $s$ 次幂后不等号反向，即

$$
C^{-|s|} l_w^s l_v^s\le l_{wv}^s\le C^{|s|}l_w^s l_v^s.
$$

对两个词集求和得长度和准乘法性。且 $r_-^n\le l_w\le q^n$，故 $2^nq^{ns}\le Z_n(s)\le2^n r_-^{ns}$，归一化对数有有限界。对 $\log Z_n$ 加减 $|s|\log C$ 使用次可加及超可加引理，得到压力存在及 $C^{-|s|}e^{nP(s)}\le Z_n(s)\le C^{|s|}e^{nP(s)}$。

在第124章有限层概率构造中，对某圆柱的质量先用长度准乘法常数 $C^{|s|}$，再用两个长度和之比的常数 $C^{2|s|}$，总常数为 $C^{3|s|}$。用不变平均时，再乘一次准乘法常数及一次长度和常数，得到 $D_s=C^{5|s|}$ 比较界。遍历性的相关下界仅使用这些正的统一常数，也不需要 $s$ 为正。

</div>
<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

设长度 $n+m$ 的联合圆柱分布为 $p_{uv}=\eta([uv])$，边际 $p_u=\eta([u]),q_v=\eta(\sigma^{-n}[v])$。不变性给 $q_v=\eta([v])$。对联合分布与乘积边际分布的相对熵应用非负性，得

$$
-\mathsf H_{n+m}+\mathsf H_n+\mathsf H_m
=\sum_{u,v}p_{uv}\log\frac{p_{uv}}{p_uq_v}\ge0.
$$

故 $\mathsf H_n$ 次可加，$h=\inf_{n\ge1}\mathsf H_n/n$。每层圆柱为开闭集，概率弱收敛时其质量连续，函数 $x\mapsto-x\log x$ 在 $[0,1]$ 连续（约定零值为零），因此每个 $\mathsf H_n$ 连续。连续函数的下确界为上半连续函数，故 $h$ 上半连续。

公平分布每条长度 $n$ 的词概率 $2^{-n}$，熵为 $n\log2$，熵率为 $\log2$。对任意一层分布，与 $2^n$ 项均匀分布的相对熵非负给 $\mathsf H_n\le n\log2$，故任意不变概率的熵率均不超过 $\log2$。

</div>
<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

由 Gibbs 界写 $\log\nu_s([w])=-nP(s)+s\log l_w+\epsilon_w$，其中 $|\epsilon_w|\le\log D_s$。于是

$$
K_n(\eta\mid\nu_s)=-\mathsf H_n(\eta)+nP(s)-s\sum_w\eta([w])\log l_w-\sum_w\eta([w])\epsilon_w.
$$

积分长度与 Lyapunov 和的比较，利用 $\eta$ 不变性，得到 $|-\sum_w\eta([w])\log l_w-n\chi_\eta|\le\log C$。因此

$$
\big|K_n+\mathsf H_n-n(P(s)+s\chi_\eta)\big|\le\log D_s+|s|\log C.
$$

若 $\eta$ 最大化，则 $P(s)+s\chi_\eta=h(\eta)$。又 $\mathsf H_n\ge n h(\eta)$，故 $K_n\le\log D_s+|s|\log C$ 对所有 $n$ 一致。应用第125章有界有限层相对熵的绝对连续引理，得到 $\eta\ll\nu_s$，再由不变性和 $\nu_s$ 遍历性得 $\eta=\nu_s$。若仅使用 $\mathsf H_n/n\to h$，只能推出 $K_n/n\to0$，一般不足以给绝对连续；次可加性产生的额外单边不等式正是此步要点。

</div>
<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

首先 $P$ 是仿射函数 $h(\eta)-s\chi_\eta$ 的最大值，因 $\chi_\eta$ 有界而连续。若 $s_j\to s$，任取 $\nu_{s_j}$ 弱收敛子列，极限 $\eta$ 不变；由熵率上半连续性及 Lyapunov 指数连续，$h(\eta)-s\chi_\eta\ge\limsup_j P(s_j)=P(s)$，所以唯一性迫使 $\eta=\nu_s$。弱紧性给 $\nu_{s_j}\to\nu_s$，从而 $\chi_{\nu_s}$ 连续。对 $t>s$，分别在参数 $t$ 用 $\nu_s$ 作比较、在参数 $s$ 用 $\nu_t$ 作比较，得到

$$
-\chi_{\nu_s}\le (P(t)-P(s))/(t-s)\le-\chi_{\nu_t}.
$$

令 $t\downarrow s$ 得右导数，反向同样得左导数。因此 $P'(s)=-\chi_{\nu_s}$。

若 $s_1<s_2$ 之间某内点取得凸性的线段等号，令该内点为 $(1-\lambda)s_1+\lambda s_2$，$0<\lambda<1$，并令 $\eta$ 为此内点平衡概率。仿射函数 $h(\eta)-s\chi_\eta$ 在两个端点不超过压力；其中间值等于压力线性插值，故两端必须同时取等号。由唯一性 $\eta=\nu_{s_1}=\nu_{s_2}$。

对这个共同概率的同一圆柱分别使用两条 Gibbs 对数比较式，相减得 $(s_2-s_1)\log l_w-n(P(s_2)-P(s_1))$ 的绝对值有与 $n,w$ 无关的界，故对各个词序列 $-\log l_w/n$ 一致趋于 $-(P(s_2)-P(s_1))/(s_2-s_1)$。然而全正和全负固定词的极限分别为 $\log(2\beta)$、$\log(2(\beta-1))$，严格不同，矛盾。故压力严格凸。

</div>
<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

不变概率集合弱紧、$\chi_\eta$ 连续，故 $a_\pm$ 均达到。两个固定点的 Dirac 概率指数不同，保证 $a_-<a_+$。令 $\eta_-$ 达到最小指数，对 $s>0$，

$$
s(\chi_{\nu_s}-a_-)\le h(\nu_s)-h(\eta_-)\le\log2,
$$

故 $s\to+\infty$ 时 $\chi_{\nu_s}\to a_-$。同理取最大指数测度，对 $s<0$ 有 $|s|(a_+-\chi_{\nu_s})\le\log2$，故趋于另一端。严格凸且可微的压力的导数严格递增（如果在两个参数相等，凸性使中间恒定，产生仿射段），所以 $-\!P'(s)=\chi_{\nu_s}$ 连续严格递减。结合两端极限，每个内部值唯一取得，且有限参数不可能等于端点。

这里的端点是所有不变概率上 Lyapunov 指数的极值。证明只利用极值存在、熵有界及固定点产生不同指数，没有证明极值必须由某个固定点、周期点或非周期测度取得；确定这些端点的优化测度是另一个问题。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

固定 $x\in J$ 的长度 $n$ 前缀 $w$。若 $y\in J\setminus I_w$，它与 $x$ 的编码首次分歧在某长度 $k<n$ 的共同前缀 $v$ 之后；二者落入 $I_v$ 两个不同的第一级子区间，中间距离至少 $(g/C)|I_v|\ge(g/C)|I_w|$。取 $\zeta=g/(2C)$，所以半径 $\zeta L_n$ 的闭球只与 $I_w$ 内的 Julia 点相交。反向，$x$ 本身在 $I_w$ 内，该区间直径为 $L_n$，故整个区间包含在半径 $2L_n$ 的开球内。

由准乘法性，$L_{n+1}\ge \kappa L_n$，$\kappa=C^{-1}r_-$，且 $L_{n+j}\le C q^j L_n$。对任意小 $r$ 选首层相邻尺度，使 $\zeta L_{n+1}<r\le\zeta L_n$。选一个仅依赖常数的整数 $j$ 使 $2Cq^j\le\zeta\kappa$，则

$$
2L_{n+j}\le2Cq^jL_n\le\zeta\kappa L_n\le\zeta L_{n+1}<r.
$$

所以 $I_{\omega|_{n+j}}\cap J$ 包含在 $B(x,r)$ 内，而该球的 Julia 点包含在 $I_{\omega|_n}$ 中。$j$ 固定且与 $x,r$ 无关，故任意概率的球质量由相差至多 $j$ 层的圆柱质量夹住。另有 $r$ 与 $L_n$ 比值介于 $\zeta\kappa$ 与 $\zeta$，故对数只相差统一常数。

</div>
<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

若编码 $\omega$ 的 Lyapunov 时间平均收敛到 $a$，构造轨道经验概率 $\eta_n=n^{-1}\sum_{j=0}^{n-1}\delta_{\sigma^j\omega}$。紧度量空间上的概率弱紧，故任取弱收敛子列，记其极限 $\eta$。对任意连续函数 $f$，

$$
\int(f\circ\sigma-f)d\eta_n=\frac{f(\sigma^n\omega)-f(\omega)}{n}\longrightarrow0
$$

因 $f$ 有界。又 $\sigma$ 连续，故对该子列取弱极限知 $\int f\circ\sigma\,d\eta=\int f\,d\eta$，所以 $\eta$ 不变。由 $\phi$ 连续，

$$
\chi_\eta=\int\phi\,d\eta
=\lim_j \frac1{n_j}\sum_{k=0}^{n_j-1}\phi(\sigma^k\omega)=a.
$$

按 $a_-,a_+$ 的定义便有 $a_-\le a\le a_+$。此证明不要求轨道经验概率本身整体收敛，任何弱聚点都给同一 Lyapunov 指数。

</div>
<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

若 $w\in\mathcal W_n(a,\epsilon)$，则 $|\log l_w+na|\le n\epsilon$。乘上任意实数 $s$ 时，统一得到 $s\log l_w\ge -nsa-n|s|\epsilon$，从而

$$
\#\mathcal W_n(a,\epsilon)e^{-n(sa+|s|\epsilon)}
\le\sum_{w\in\mathcal W_n}l_w^s\le Z_n(s)
\le C^{|s|}e^{nP(s)}.
$$

故词数不超过 $C^{|s|}e^{n(P(s)+sa+|s|\epsilon)}$。当 $s<0$，乘不等式会颠倒方向，使用 $s\epsilon$ 而非 $|s|\epsilon$ 会给出一般错误的下界。

每个这样的区间长度不超过 $2\beta e^{-n(a-\epsilon)}$。对任意 $t>(P(s)+sa)/a$ 且 $t>0$，选择足够小 $\epsilon>0$，则 $P(s)+sa+|s|\epsilon-t(a-\epsilon)<0$，因此这些区间的 $t$ 次覆盖代价至多

$$
(2\beta)^t C^{|s|}e^{n(P(s)+sa+|s|\epsilon-t(a-\epsilon))}\longrightarrow0.
$$

对每个固定起始层 $N$，这些区间覆盖从该层起一直符合长度窗口的点；水平集包含于这些集合的可数并。最大区间直径趋零，故水平集的 $t$ 维 Hausdorff 测度为零，令 $t$ 下降即得维数上界。

</div>
<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

$P(s)+sa$ 的导数为 $P'(s)+a=a-\chi_{\nu_s}$。指数参数函数 $\chi_{\nu_s}$ 连续严格递减，由 $a_+$ 变化至 $a_-$。因此给定内部 $a$，导数在唯一参数 $s(a)$ 处为零，在其左负右正，故该处是唯一全局最小点。

取 $a=\chi_{\nu_0}$，有 $s(a)=0$，$P(0)=\log2$，所以

$$
\dim_HJ(\chi_{\nu_0})=\frac{\log2}{\chi_{\nu_0}}=d_G.
$$

这是公平 Green 概率典型的 Lyapunov 水平集。取 $a=\chi_{\nu_{s_*}}$，有 $s(a)=s_*,P(s_*)=0$，于是 $\dim_H J(\chi_{\nu_{s_*}})=s_*=\dim_HJ$。两者不同，且 $s_*>0$ 意味着 $\chi_{\nu_{s_*}}<\chi_{\nu_0}$；第125章也已证明 $s_*>d_G$。

</div>
<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

两个相似分支的长度比例为 $u,v$，故压力 $P(s)=\log(u^s+v^s)$。令 $+$ 的长期频率为 $\vartheta$，则该点的 Lyapunov 指数是 $a=-\vartheta\log u-(1-\vartheta)\log v>0$。取 Bernoulli 概率以权重 $\vartheta,1-\vartheta$ 给符号赋值，由大数定律，频率水平集有满质量。其典型 $\log$ 圆柱质量除以 $-n$ 趋于 $h=-\vartheta\log\vartheta-(1-\vartheta)\log(1-\vartheta)$，长度对数除以 $-n$ 趋于 $a$。由于分支分离且比例固定，球圆柱比较成立如本章，所以该测度精确维数为 $h/a$，给水平集维数下界。

取 $s=\log(\vartheta/(1-\vartheta))/\log(u/v)$，则 $\vartheta=u^s/(u^s+v^s)$，$1-\vartheta=v^s/(u^s+v^s)$。因此

$$
P(s)+sa=-\vartheta\log\vartheta-(1-\vartheta)\log(1-\vartheta)=h.
$$

第127.3节的压力型覆盖上界也适用于相似分支（其长度为精确乘积），故频率水平集的维数至多 $h/a$。结合下界，

$$
\dim_H J_\vartheta=
\frac{-\vartheta\log\vartheta-(1-\vartheta)\log(1-\vartheta)}
{-\vartheta\log u-(1-\vartheta)\log v}.
$$

这个 $s$ 满足 $-\!P'(s)=a$，正是 Legendre 公式中的唯一参数。在此常比例模型中平衡概率可显式求出，与非线性 Cantor Julia 需要 Gibbs 圆柱构造的情形形成对照。

</div>

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

$\mathcal I$ 弱紧，$\chi_\eta$ 连续且在不变概率的凸集上仿射。由于两端取到，任意中间指数的纤维是非空紧集。熵率上半连续，所以纤维上最大值达到。若 $a_j\to a$，取最大化者 $\eta_j$ 的一个沿 $H(a_j)$ 上极限的弱收敛子列，极限不变测度 $\eta$ 满足 $\chi_\eta=a$，于是 $\limsup H(a_j)\le h(\eta)\le H(a)$。对两个最大化者的凸组合，圆柱熵的凹性给熵率不小于两者熵率的同权重组合，且指数也线性混合。因此 $H$ 凹。

压力变分原理先按指数纤维取最大值，得 $P(s)=\max_a(H(a)-sa)$。对于 $s>0$，令 $a_s=\chi_{\nu_s}, h_s=h(\nu_s)=H(a_s)$，则

$$
H(a_-)\le P(s)+sa_-=h_s-s(a_s-a_-)\le h_s.
$$

根据 $a_s\to a_-$ 及上半连续性，$\limsup h_s\le H(a_-)$，所以压力组合和 $h_s$ 均趋于 $H(a_-)$。当 $s<0$ 则用 $H(a_+)\le P(s)+sa_+=h_s-|s|(a_+-a_s)\le h_s$，同理得两者趋于 $H(a_+)$。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

给定有限 $s$ 与精度 $\epsilon>0$，取 $\delta=\epsilon/[4(1+|s|)]$。由遍历性和统一有界畸变，

$$
\nu_s\{\omega:|-\log l_{\omega|_m}/m-a_s|\le\delta\}\to1.
$$

对应的词集合充分大时概率至少一半。对每个词使用 Gibbs 界，得到 $|-\log\nu_s([w])/m-h_s|\le |s|\delta+\log D_s/m$。选 $m$ 足够大时此误差至多 $\epsilon/2$，所以

$$
\tfrac12e^{m(h_s-\epsilon/2)}\le|\mathcal W|\le e^{m(h_s+\epsilon/2)}.
$$

再令 $m\epsilon/2\ge\log2$，即得计数量级双侧估计；长度误差 $\delta$ 比 $\epsilon$ 小，故长度要求也成立。对于无界参数，$D_s$ 可随 $|s|$ 急速增大，所需的 $\delta$ 也相应缩小。必须为每个参数单独使用其遍历极限、选足够大的 $m$，不能把单个 $s$ 的充分大尺度当作一切参数的统一尺度。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

一个前缀由若干完整块和至多一个部分块组成。重复使用准乘性，前缀长度的负对数与各块负对数和的绝对差至多 $(|\mathcal B_n|+1)\log C$。因为 $m_j\to\infty$，任意 $M$ 固定后只存在有限个阶段具有 $m_j<M$，这些阶段的总块数是固定的；其余完整块的数量不超过 $n/M$，故 $|\mathcal B_n|/n\to0$。类似地，固定足够晚的阶段后所有 $\epsilon_j$ 至多任意小的 $\epsilon$，而更早的总目标误差为固定数，因此 $\sum_{B\in\mathcal B_n}\epsilon_{j(B)}m_{j(B)}=o(n)$。

若当前阶段为 $j$，当前部分块长度不超过 $m_j$。由于 $n\ge N_{j-1}\ge(j-1)m_j$，它的长度除以 $n$ 趋零，故由 $\phi$ 有界和畸变界，它的负对数贡献也是 $o(n)$。由此得到长度式。对于乘积概率，每个完整块贡献 $\log|\mathcal W_j|$ 的负对数，而部分块的质量介于 $1/|\mathcal W_j|$ 与1，故其负对数介于0和 $m_j\log2=o(n)$。加起来得到概率式，误差估计全部与实际词无关。

如果没有类似 $m_j/N_{j-1}\to0$ 的控制，可能刚进入后一阶段时当前块远长于此前全部长度；那么只知道整块良好，并不控制其内部前缀，当前证明就无法宣称部分块贡献为 $o(n)$。也可以设计其他足够强的前缀控制，但这里采用长度安排解决该问题。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

对任一端点 $a_*$ 选择有限参数向对应无穷方向趋近，上一题的极限给 $a_j\to a_*$、$h_j\to H(a_*)$。选择典型块并按受控拼接引理构造紧非空集合 $E$ 和乘积概率 $\vartheta$。完成块总长度为 $n-o(n)$；固定有限阶段在长度 $n$ 中所占比例趋零，故以块长加权的平均目标指数趋于 $a_*$，加权熵趋于 $H(a_*)$。结合统一误差，每个编码点的真实指数为 $a_*$ 且质量负对数除以 $n$ 趋于 $H(a_*)$。因此 $J(a_*)$ 非空，并由球圆柱比较得到该集合上的拼接概率的精确维数 $H(a_*)/a_*$，作为其 Hausdorff 维数下界。

反之第127章的通用压力水平集上界给 $\dim_H J(a_*)\le(P(s)+sa_*)/a_*$ 对每个有限 $s$ 成立。按对应无穷方向取极限，得到 $H(a_*)/a_*$ 的上界，匹配下界。内部公式已知，且 $H$ 在内部由 $P(s(a))+s(a)a$ 连续，在端点由熵极限连续，因 $a_->0$，其除以 $a$ 的维数谱在整个闭区间连续。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

由于 $J\subset[-\beta,\beta]$，逐点 $\log|p'(x)|=\log(2|x|)\le\log(2\beta)$。点 $\beta$ 为正固定点，所以对应 Dirac 不变概率达到该上界，最大指数恰为 $\log(2\beta)$。

如有不变概率达到最大指数，非负连续差 $\log(2\beta)-\log(2|x|)$ 的积分为零，故它必须支撑在其零集 $\{-\beta,\beta\}$。在该集合上多项式把两个点都送到 $\beta$，不变性因此要求测度为 $\delta_\beta$。固定点概率每个有限层圆柱熵为零，故 $H(a_+)=0$，由端点维数公式得 $\dim_H J(a_+)=0$。这个证明只排除了其他最大化不变概率；个别非周期轨道可以具有同一时间平均，即使经验概率趋于固定点概率也不代表每个时刻就是固定点，因此集合唯一性不能由该论证推出。

</div>

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

设有界序列 $(v_n)$ 的上下极限为 $a,b$，且 $|v_{n+1}-v_n|\to0$。端点都是聚点，区间外的数不是聚点。若 $a<c<b$，则序列在 $c$ 的两侧均有无穷多个指标。选择无穷多对越来越晚的指标，前一点小于 $c$、后一点大于 $c$。在每对之间取第一个不小于 $c$ 的指标 $j$，则 $v_{j-1}<c\le v_j$，故 $0\le v_j-c\le |v_j-v_{j-1}|\to0$。所以 $c$ 也是聚点，证明了整个区间。

对 Lyapunov 时间平均，由 $\phi$ 有界，

$$
|A_{n+1}-A_n|=|\phi(\sigma^n\omega)-A_n|/(n+1)
\le2\|\phi\|_\infty/(n+1)\to0.
$$

所有聚点又由经验轨道概率的不变弱聚点表示为某不变概率的指数，故都在 $[a_-,a_+]$ 内。应用上述一般事实即可。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

固定 $a$ 和 $s$。有子列平均趋于 $a$ 的点，对任意 $\epsilon>0$ 存在无穷多个足够长的前缀 $w$ 满足 $e^{-n(a+\epsilon)}\le l_w\le e^{-n(a-\epsilon)}$。由 $l_w^s\ge e^{-n(sa+|s|\epsilon)}$ 及压力上界，合格词个数至多 $C^{|s|}e^{n(P(s)+sa+|s|\epsilon)}$。取 $t>(P(s)+sa)/a$，将 $\epsilon$ 缩小至使 $\delta=t(a-\epsilon)-(P(s)+sa+|s|\epsilon)>0$，每层 $t$ 次直径代价至多常数乘 $e^{-n\delta}$。

仅有子列趋于 $a$ 时，不能任意选一个充分大的层覆盖所有点，因为每点合格层可能不同。但对每个 $N$，所有 $n\ge N$ 的合格圆柱之并仍覆盖该集合，代价为几何尾和 $O(e^{-N\delta})$，趋零，最大直径也趋零。普通收敛水平集在从某层起全合格的子集上可逐个单层覆盖；本题则需把可能出现的各层相加。两种方法最终均给 $\dim_H L(a)\le(P(s)+sa)/a$，再对 $s$ 取下确界得到 $D(a)$。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

全部 $m_j$ 与词集合可在选阶段重复次数之前确定。已知 $N_{j-1}$、$m_j,m_{j+1}$ 时，取充分大的整数 $r_j$ 使 $N_j=N_{j-1}+r_jm_j$ 同时不小于 $jN_{j-1}$ 和 $jm_{j+1}$，不存在上界限制。后者保证下一阶段的部分块误差为 $o(n)$，前者保证在第 $j$ 阶段结束时此前全部块的长度比例不超过 $1/j$。

因此由拼接引理，在 $N_j$ 时平均长度指数与当前 $a_j$ 的差不超过统一常数乘此前比例再加 $o(1)$，趋零；奇数和偶数阶段端点分别趋到 $a,b$。对任意长度 $n$，完整块总长为 $n-o(n)$，晚期全部目标指数均处于 $[a-\epsilon,b+\epsilon]$，早期有限阶段贡献除以 $n$ 趋零。因此所有聚点都在 $[a,b]$，而两端均被实现。相邻平均差趋零又迫使全部中间值也是聚点。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

记 $d_0=\min(D(a),D(b))$。任意 $\epsilon>0$，对充分晚的阶段，$h_j\ge(d_0-\epsilon)a_j$。由拼接概率的块质量对数式与长度对数式，固定早期阶段仅贡献与 $n$ 无关的误差。因此

$$
-\log\vartheta([\omega|_n])
\ge(d_0-\epsilon)(-\log l_{\omega|_n})+o(n).
$$

长度对数分母至少年平均正下界乘 $n$（差一个统一常数），故比值下极限至少 $d_0-\epsilon$，令 $\epsilon\downarrow0$ 得 $d_0$。球圆柱比较给 $\vartheta(B(x,r))\le\vartheta([\omega|_n])$，并有 $-\log r=-\log l_{\omega|_n}+O(1)$，故球局部下维数亦至少 $d_0$。

若 $d_0>0$，取 $t\in(0,d_0)$，点态下界说明每个构造集合中的点自某足够小的半径起都有 $\vartheta(B(x,r))\le r^t$。按统一半径阈值分类为可数并（可以先用有理半径的 Borel 条件，利用开球半径从下逼近延拓），因此某一类 $A$ 有正概率。对于 $A$ 的任意充分小覆盖 $\{U_i\}$，选取与 $A$ 相交的每个 $U_i$ 的一点为中心，用半径 $2\operatorname{diam} U_i$ 的球包住该覆盖元；零直径单点由点质量为零处理。球质量上界说明 $\vartheta(A)\le2^t\sum_i(\operatorname{diam} U_i)^t$。取下确界，得 $\mathcal H^t(A)>0$，所以维数至少 $t$；趋向 $d_0$ 即得完整下界。若 $d_0=0$，非空性已保证维数不小于零。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

在零压力的内部指数 $a_{s_*}$ 上，$D(a_{s_*})=\dim_H J=s_*$。由 $D$ 连续，任意 $\epsilon>0$ 可选两个不同内部指数 $a,b$ 都接近这一点，使 $D(a),D(b)>s_*-\epsilon$。精确区间谱给 $E(a,b)$ 维数至少 $s_*-\epsilon$，且因 $a<b$，集合中的点的平均不收敛，故 $E(a,b)\subset E_{\rm irr}$。因此不规则集合维数至少 $s_*-\epsilon$，随 $\epsilon\downarrow0$ 得 $s_*$，而它是整个 Julia 集的子集以给相反上界。

对于任意 Gibbs 遍历概率 $\nu_s$，Birkhoff 定理给时间平均几乎处处收敛至 $\int\phi\,d\nu_s$，因此不规则集合概率为零。Hausdorff 维数衡量的是点集可用小尺度覆盖的复杂度，不是某个概率给它分配的质量。一个集合可以维数很大却在特定概率下没有质量，本例由精确区间谱和遍历定理同时严格证明这两个性质。

</div>

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

令 $\omega,\eta$ 的公共前缀长度为 $n$。逆分支的共同收缩率 $\theta<1$ 给出编码点距离不超过 $2\beta\theta^n$。在编码点上 $|x|\ge a_0>0$，因此
$$
|\log |2x|-\log|2y||\le a_0^{-1}||x|-|y||\le a_0^{-1}|x-y|.
$$
取 $C_\phi=2\beta/a_0$ 即有 Lipschitz 性。若 $w$ 长 $n$，则移位 $j<n$ 后两个词的公共前缀至少增加了 $n-j$ 个位置，故
$$
|\phi_n(w\omega)-\phi_n(w\eta)|\le C_\phi d_\theta(\omega,\eta)\sum_{j=0}^{n-1}\theta^{n-j}
\le \frac{C_\phi\theta}{1-\theta}d_\theta(\omega,\eta).
$$
常数独立于 $n,w$。

</div>
<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

记 $\lambda=e^{P(s)}$，$H_n=\lambda^{-n}\mathcal L_s^n1$。由有界失真及配分函数估计，存在 $c,C>0$ 使 $c\le H_n\le C$ 对所有 $n$ 成立。上一题保证每个权重的比值位于 $[e^{-M d},e^{M d}]$，其中 $M=|s|C_\phi\theta/(1-\theta)$、$d=d_\theta(\omega,\eta)$。加和后的比值同样在此区间内，故 $\operatorname{Lip}(H_n)\le CM e^M$。Cesàro 平均 $h_N=N^{-1}\sum_{n=0}^{N-1}H_n$ 保留这些界。紧空间上 Arzelà–Ascoli 给出一致收敛子列，限制函数 $h$ 严格正且 Lipschitz。由于 $\lambda^{-1}\mathcal L_s H_n=H_{n+1}$，
$$
\lambda^{-1}\mathcal L_s h_N-h_N=N^{-1}(H_N-H_0)\to0
$$
一致成立。算子在一致范数下有界，取极限得 $\mathcal L_s h=\lambda h$。

</div>
<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

分配匹配标签 $i$ 的质量 $\min(p_i(\omega),p_i(\eta))$，剩余的两边质量互补地配对，即得到正确边缘的耦合。匹配率至少 $2c$，不匹配率恰为 $|p_+(\omega)-p_+(\eta)|\le L_p d_\theta$。设 $D=\min(1,A d_\theta)$，选 $A$ 使 $\kappa=\theta+L_p/A<1$。当 $D<1$ 时，匹配后距离为 $\theta D$，不匹配后最多为 $1$，故条件期望不超过 $\theta D+L_p D/A=\kappa D$。当 $D=1$ 时，一步后期望至多 $1$。每一步均不增加期望距离；连续 $K$ 步匹配的概率至少 $(2c)^K$，在此事件上 $D_K\le A\theta^K\le1/2$，其中 $K$ 取足够大。因此若初始 $D=1$，有 $\mathbb E D_K\le1-(2c)^K/2$；若初始 $D<1$，先收缩一步再利用非扩张性得 $\mathbb E D_K\le\kappa D$。统一收缩率为 $\kappa_0=\max(\kappa,1-(2c)^K/2)<1$。

</div>
<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

对耦合过程迭代 $K$ 步估计并处理余数，得
$$
|\mathcal P^n f(\omega)-\mathcal P^n f(\eta)|\le \operatorname{Lip}_D(f)\kappa_0^{\lfloor n/K\rfloor}D(\omega,\eta).
$$
Feller 性和紧致性使任意初始概率的 Cesàro 平均具有不变弱极限 $\pi$。将上式对不变 $\eta$ 积分，得一致范数误差小于同一常数；结合 Lipschitz 半范数控制和 $d_\theta\le D\le A d_\theta$，得到 $\|\mathcal P^n f-\pi(f)\|_{\mathcal B}\le C\gamma^n\|f\|_{\mathcal B}$，$\gamma=\kappa_0^{1/K}<1$。任意其他不变概率积分此极限，必须与 $\pi$ 在 Lipschitz 函数上相等；此类函数一致稠密，因此概率唯一。令 $\Pi f=\pi(f)1$，$N=\mathcal P-\Pi$，则 $\Pi N=N\Pi=0$，$N^n=\mathcal P^n-\Pi$（$n\ge1$）。因 $\|N^n\|\le C\gamma^n$，级数 $\sum_{n\ge0}z^{-n-1}N^n$ 给出 $|z|>\gamma$ 的逆 $(zI-N)^{-1}$。在常数与 $\ker\pi$ 的直和中，$\mathcal P$ 分别为恒等与谱半径不超过 $\gamma$ 的部分，故特征值 $1$ 代数简单且孤立。

</div>
<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

对于有界可测函数 $f$，$\mathcal P(f\circ\sigma)=f$，不变性给出 $\sigma_*\pi=\pi$。固定长 $n$ 的词 $w$，逐步相乘归一化转移权重得到
$$
\mathcal P^n 1_{[w]}(\omega)=\lambda^{-n}e^{-s\phi_n(w\omega)}\frac{h(w\omega)}{h(\omega)}.
$$
积分即为 $\pi([w])$，因此全支撑，且由 $h$ 的正上下界、失真界得 $\pi([w])\asymp \lambda^{-n}l_w^s$。对每个圆柱取代表点，利用统一变差亦得 $-\log\pi([w])=nP(s)+s\phi_n(\xi)+O(1)$，$\xi\in[w]$。积分并除以 $n$，得熵率 $h(\pi)=P(s)+s\pi(\phi)$；所以 $\pi$ 达到变分等式，由第126章的唯一性 $\pi=\nu_s$。另外 $\mathcal P^n((g\circ\sigma^n)f)=g\mathcal P^nf$，积分后从谱隙估计得相关差至多 $C\gamma^n\|g\|_\infty\|f\|_{\mathcal B}$。

</div>

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

乘积的 Lipschitz 半范数至多为 $\|f\|_\infty\operatorname{Lip}(g)+\|g\|_\infty\operatorname{Lip}(f)$，故 $\|fg\|_{\mathcal B}\le\|f\|_{\mathcal B}\|g\|_{\mathcal B}$。Banach 代数中的指数级数在 $z$ 的任意紧集上一致绝对收敛，$\mathcal L_z f=\mathcal L_0(e^{-z\phi}f)$ 遂是解析算子族。令 $\ell(f)=\nu_s(f/h_s)$，固定基点 $(s,h_s,\lambda)$；归一条件 $\ell(h)=1$ 下，关于 $(h,\lambda)$ 的微分将 $(u,b)$ 送到 $((\mathcal L_s-\lambda)u-bh_s,\ell(u))$。给定右端 $(v,c)$，应用 $\ell\mathcal L_s=\lambda\ell$ 得 $b=-\ell(v)$；余下解为
$$
u=ch_s+(\mathcal L_s-\lambda)^{-1}_{\ker\ell}(v-\ell(v)h_s).
$$
逆存在且有界，因为乘以 $h_s$ 将 $\lambda^{-1}\mathcal L_s$ 共轭为有谱隙的 $\mathcal P$，在 $\ker\nu_s$ 上采用 Neumann 级数。因此微分是有界同构，可应用解析隐函数定理。

</div>
<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

由共轭对称和隐函数解的局部唯一性，实参数处新特征值与特征函数均实。解析依赖蕴含一致连续性，故缩小邻域可保证特征函数 $\widehat h$ 具有正下界 $m$、有限上界 $M$，亦有特征值 $\widehat\lambda>0$。由 $m\le\widehat h\le M$、算子正性，
$$
\frac{m}{M}\widehat\lambda^n\le \mathcal L_t^n1\le\frac{M}{m}\widehat\lambda^n.
$$
两边取对数除以 $n$，利用配分函数增长率即知 $\log\widehat\lambda=P(t)$。若没有正下界，不可把 $\widehat h$ 与常数函数作双向比较；其他特征值的增长率也未必等于总质量增长率。正特征值的对数在实邻域解析，基点任意，因此压力全实轴实解析。

</div>
<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

记 $\overline\phi=\nu(\phi)$、$g=\phi-\overline\phi$，归一方程为 $\mathcal P_t k_t=\zeta(t)k_t$，$\nu(k_t)=1$、$k_0=1$、$\zeta(0)=1$。一次微分给出 $-\mathcal P\phi+\mathcal P k'_0=\zeta'(0)+k'_0$；积分得 $\zeta'=-\overline\phi$。故 $(I-\mathcal P)k'_0=-\mathcal P g$，结合 $\nu(k'_0)=0$ 得 $k'_0=-u$，$u=\sum_{n\ge1}\mathcal P^n g$ 在 Lipschitz 范数收敛。二次微分为
$$
\mathcal P\phi^2-2\mathcal P(\phi k'_0)+\mathcal Pk''_0
=\zeta''(0)+2\zeta'(0)k'_0+k''_0.
$$
积分并消去归一化导数得 $\zeta''=\nu(\phi^2)+2\nu(\phi u)$。因此
$$
P''(s)=(\log\zeta)''(0)=\nu(g^2)+2\sum_{n\ge1}\nu(g\mathcal P^n g).
$$
前章移位积分恒等式也给出 $\nu(g\mathcal P^n g)=\nu(g(g\circ\sigma^n))$；谱隙保证绝对收敛。

</div>
<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

平稳性使 $\nu((\sum_{j=0}^{n-1}g\circ\sigma^j)^2)/n=\nu(g^2)+2\sum_{k=1}^{n-1}(1-k/n)\nu(g\mathcal P^k g)$，由绝对收敛取极限即为 $P''(s)$。设 $m_0=g+u-u\circ\sigma$，则 $\mathcal Pm_0=\mathcal Pg+\mathcal Pu-u=0$。对 $j<k$，平稳性和 $\mathcal P^{k-j}m_0=0$ 给出 $\nu((m_0\circ\sigma^j)(m_0\circ\sigma^k))=0$，所以其部分和平方期望恰为 $n\nu(m_0^2)$。两种部分和相差 $-u+u\circ\sigma^n$，一致有界；Cauchy–Schwarz 控制交叉项为 $O(\sqrt n)$。除以 $n$ 取极限便得到 $P''(s)=\nu(m_0^2)$。若零，则 $m_0$ 几乎处处零；因其连续且 $\nu$ 全支撑，任一非零点将产生一个有正测度的邻域，矛盾。故余边界等式 $g=u\circ\sigma-u$ 处处成立。

</div>
<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

若某实参数有 $P''=0$，上一题给出连续余边界 $\phi-\overline\phi=u\circ\sigma-u$。在两个常值符号序列上右边都为零，故对应固定点的势均应等于 $\overline\phi$。然而两个固定点的导数模分别为 $2\beta$、$2(\beta-1)$，其对数不同。因此对每个实数 $s$ 都有 $P''(s)>0$。记 $a=-P'(s)$；它严格递减、实解析，且在可达内部区间的逆 $s(a)$ 实解析，满足 $s'=-1/P''(s(a))$。熵函数微分得
$$
H'(a)=P'(s(a))s'(a)+s'(a)a+s(a)=s(a),
\qquad H''(a)=-1/P''(s(a))<0.
$$
由于 $a>0$，$D(a)=H(a)/a$ 实解析；其曲率不能仅由 $H''<0$ 判定。

</div>

## 第一百三十二章

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

每个非零极点在 $n(t,f)-n(0,f)$ 中从 $t=|b|$ 开始贡献其重数，积分 $dt/t$ 得 $\log(r/|b|)$，再加原点极阶 $n(0,f)\log r$ 就是计数。对零点同理。若 $f(z)=cz^\ell(1+O(z))$ 于原点，除去原点及闭盘内非零零极点，写成 $f=z^\ell h\prod_j(1-z/a_j)/\prod_k(1-z/b_k)$，$h$ 全纯无零且 $h(0)=c$。$\log|h|$ 圆平均为 $\log|c|$；当 $|a|<r$ 时平均 $\log|1-z/a|=\log(r/|a|)$，这是提出 $r/|a|$ 后对剩余因子使用调和均值。边界 $|a|=r$ 的平均为零，可由 $\rho\uparrow1$ 时 $\log|1-\rho e^{i\theta}|$ 的支配收敛（近零处绝对值由 $C+|\log|\theta||$ 控制）得到。于是对数平均为 $\log|c|+\ell\log r+\sum_j\log(r/|a_j|)-\sum_k\log(r/|b_k|)$，恰等于 $\log|c|+N(r,1/f)-N(r,f)$。

</div>
<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

圆周上 $\log^+|f|-\log^+|1/f|=\log|f|$，将其积分并由 Jensen 公式，得到
$$
m(r,f)-m(r,1/f)=\log|c|+N(r,1/f)-N(r,f).
$$
移项即 $T(r,f)-T(r,1/f)=\log|c|$。若 $f=z^{-m}$ 且整数 $m\ge1$，$r\ge1$ 时 $m(r,f)=0,N(r,f)=m\log r$；倒数 $z^m$ 无极点且 $m(r,1/f)=m\log r$。两特征相等，原点首 Laurent 系数 $c=1$，右侧为零，吻合。

</div>
<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

$f-a$ 与 $f$ 具有同样的极点数据，因而 $N(r,f-a)=N(r,f)$。由三角不等式，
$$
\max(1,|w-a|)\le(1+|a|)\max(1,|w|),
$$
反向把 $w$ 写成 $(w-a)+a$，得到对数邻近项差的绝对值至多 $\log(1+|a|)$。故 $|T(r,f-a)-T(r,f)|\le\log(1+|a|)$。设 $c_a$ 为 $f-a$ 在原点的首非零 Laurent 系数，倒数恒等式给 $T(r,1/(f-a))=T(r,f-a)-\log|c_a|$。因此 $m(r,a;f)+N(r,a;f)=T(r,f)+e_a(r)$，其中 $|e_a(r)|\le\log(1+|a|)+|\log|c_a||$。这一界对所有半径一致。

</div>
<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

每点的极阶计数对于乘积不超过两极阶和，对函数和不超过两极阶最大值，故 $N(r,fg),N(r,f+g)\le N(r,f)+N(r,g)$，因为各计数权在 $r\ge1$ 时非负。圆周上 $\log^+|fg|\le\log^+|f|+\log^+|g|$、$\log^+|f+g|\le\log 2+\log^+|f|+\log^+|g|$，积分相加给两条特征界。商用 $f\cdot1/g$，再用 $T(1/g)=T(g)-\log|c_g|\le T(g)+|\log|c_g||$ 即得。若 $\alpha=|\alpha|e^{i\varphi}$，则 $e^{\alpha z}$ 无极点，圆周邻近项为 $|\alpha|r\max(0,\cos(\theta+\varphi))$ 的平均，余弦正部的周期积分为 $2$，故 $T(r,e^{\alpha z})=|\alpha|r/\pi$。

</div>
<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

设 $P,Q$ 互素，次数分别 $p,q$，每个分母零点均为极点，故总有限极阶为 $q$。对于超过所有极点模的 $r$，各非零极点贡献 $m_b(\log r-\log|b|)$，原点贡献 $m_0\log r$，所以 $N=q\log r+O(1)$。圆周上首项近似 $R(z)=(a_p/b_q)z^{p-q}(1+O(1/r))$ 一致成立，因此 $\log^+|R|=(p-q)_+\log r+O(1)$ 一致，得特征 $T=\max(p,q)\log r+O(1)$。所给函数分母根为 $\pm\sqrt2$，分子在这些点分别为 $\pm2\sqrt2+1$，均不为零，互素。因此 $p=3,q=2$，特征首项为 $3\log r$。

</div>

## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

若 $g=1/f$，普通非零点有 $|g'|=|f'|/|f|^2$，$1+|g|^2=(1+|f|^2)/|f|^2$，故商相同。用 $\partial_{\bar z}\bar f=\overline{f'}$，$\partial_z f=f'$，可算出
$$
\partial_z\partial_{\bar z}\tfrac12\log(1+f\bar f)
=\frac12\,\frac{f'\overline{f'}}{(1+|f|^2)^2}.
$$
乘 $4$ 得 $2(f^\#)^2$。极点 $b$ 附近若 $g=(z-b)^m h$、$h$ 全纯无零，则 $u=\tfrac12\log(1+|g|^2)-m\log|z-b|-\log|h|$。第一项普通 Laplace 为 $2(g^\#)^2$，末项调和，$\Delta\log|z-b|=2\pi\delta_b$ 分布成立。因此合并所有极点得 $\Delta u=2(f^\#)^2dA-2\pi\sum_bm_b\delta_b$，其中连续球面导数的定义在倒数图下一致。

</div>
<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

原点有限且圆周无极点时，$v=u+\sum_{|b|<r}m_b\log|z-b|$ 在闭圆盘附近光滑，Laplace 为 $2(f^\#)^2$。由散度定理 $2\pi tM_v'(t)=\int_{|z|<t}\Delta v\,dA$，积分 $t$ 得 $M_v(r)-v(0)=T_A(r,f)$。补回对数项，因其圆平均 $\log r$、原点值 $\log|b|$，得 $M_u(r)+N(r,f)-u(0)=T_A(r,f)$。经过极点的圆周，只需在小环带附近把相关有限个对数奇性减掉，剩余圆平均连续；对数项平均 $\log\max(r,|b|)$ 本身连续，故等式延续。由于 $0\le u-\log^+|f|\le\tfrac12\log2$，得 $0\le T_A+u(0)-T\le\tfrac12\log2$。若原点极点，换成 $1/f$，球面导数及 $T_A$ 不变，上一章倒数特征相差固定常数，故一般地 $T_A-T=O_f(1)$。

</div>
<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

当 $T(r,f)\le C\log r$（大 $r$）时，对固定 $R\ge1$，有 $n(R,f)\log(r/R)\le N(r,f)\le C\log r$，因为 $r>R$ 时每个 $|b|\le R$ 的极点贡献至少 $\log(r/R)$。除以 $\log r$ 取 $r\to\infty$ 得 $n(R,f)\le C$，因此全部极点有限。作 $Q=\prod_b(z-b)^{m_b}$，整函数 $g=Qf$ 满足 $m(r,g)\le m(r,Q)+m(r,f)=O(\log r)$。连续次调和函数 $\log^+|g|$ 由半径 $2r$ 上的 Poisson 积分支配；$|z|\le r$ 的 Poisson 核至多 $3$，故 $\log^+|g(z)|\le3m(2r,g)=O(\log r)$。所以最大模 $O(r^D)$ 对某 $D$ 成立。对任何整数 $n>D$，其 Taylor 系数由 Cauchy 界为 $O(r^{D-n})\to0$，所以只有有限非零系数，$g$ 是多项式，$f=g/Q$ 有理。

</div>
<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

若总球面面积有限，即 $A_f(t)\le C$，则 $T_A(r)=\int_0^1 A_f(t)dt/t+\int_1^r A_f(t)dt/t=O(\log r)$，由上一题有理。反向有理函数特征为 $O(\log r)$，所以 $T_A=O(\log r)$，其非减面积满足 $A_f(R)\log(r/R)\le T_A(r)$，令 $r\to\infty$ 给 $A_f(R)$ 一致有界。若有理函数 $R=P/Q$ 度数 $d$，排除有限个临界值和 $R(\infty)$ 后，各普通目标都有恰 $d$ 个相异有限原像。局部共形逆支换元使 $\int (R^\#)^2$ 等于普通目标球面密度积分的 $d$ 倍，排除有限目标点及临界原像不影响积分。极坐标算
$$
d\int_{\mathbb C}(1+|w|^2)^{-2}dA(w)=2\pi d\int_0^\infty r/(1+r^2)^2dr=\pi d.
$$
因此归一化总面积 $A_R(\infty)=d$。

</div>
<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

由定义与连续面积，$(d/ds)T_A(e^s,f)=A_f(e^s)$，右侧非减，故函数凸。超越函数不可能有有限总面积，于是 $A_f(r)\to\infty$，给任意 $C>0$ 选 $R$ 使 $A_f(R)>C$，则 $T_A(r)\ge C\log(r/R)$ 对 $r>R$。除 $\log r$ 取下极限至少 $C$，由 $C$ 任意及特征有界差，得到 $T/\log r\to\infty$。对 $f=z^d$，
$$
A_f(r)=2d^2\int_0^r\frac{t^{2d-1}}{(1+t^{2d})^2}dt
=d\,\frac{r^{2d}}{1+r^{2d}}.
$$
因此 $T_A(r)=d\int_0^r t^{2d-1}/(1+t^{2d})dt=\tfrac12\log(1+r^{2d})$，$A_f(\infty)=d$。$r\ge1$ 时 $T(r,z^d)=d\log r$，相差 $\tfrac12\log(1+r^{-2d})$，介于零与 $\tfrac12\log 2$，与第133.3节归一化完全吻合。

</div>

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

定义 $B_{a,R}=R(z-a)/(R^2-\bar az)$。分母零点若存在，其模为 $R^2/|a|>R$，故盘内非零；当 $|z|=R$ 时，分子模平方 $R^2(R^2-2\operatorname{Re}(z\bar a)+|a|^2)$ 恰等于分母模平方，故圆周模一。将 $f$ 除去盘内零点的相应 Blaschke 因子、乘上极点因子，得全纯无零 $h=f\prod B_b/\prod B_a$，且 $|h|=|f|$ 于圆周。对 $\log|h|$ 调用调和 Poisson 公式，再写 $\log|f|=\log|h|+\sum\log|B_a|-\sum\log|B_b|$，即得 Poisson–Jensen。重复列出因子自动计重，$a=0$ 的因子 $z/R$ 也同样成立。

</div>
<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

由于 $h$ 在圆盘内非零且域单连通，存在全纯对数，实部是 $\log|h|$。Schwarz 积分 $\int (Re^{i\theta}+z)/(Re^{i\theta}-z)\log|f(Re^{i\theta})|d\theta/(2\pi)$ 的实部为同一 Poisson 积分，所以它与全纯对数差纯虚常数。微分得 $h'/h$ 的积分核为 $2Re^{i\theta}/(Re^{i\theta}-z)^2$。再由 $f=h\prod B_a/\prod B_b$，取对数导数，零点因子相加、极点因子相减，且 $B_a'/B_a=1/(z-a)+\bar a/(R^2-\bar az)$。在 $|z|=r<R$ 时，$|Re^{i\theta}-z|\ge R-r$，核模至多 $2R/(R-r)^2$；因 $|a|<R$，校正项模 $\le R/(R^2-Rr)=1/(R-r)$。

</div>
<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

旋转变量后令 $\rho=|a|/r$，提出 $r^{-\delta}$。若 $\rho<1/2$ 或 $\rho>2$，$|e^{i\theta}-\rho|\ge1/2$；若 $1/2\le\rho\le2$，模平方 $(1-\rho)^2+4\rho\sin^2(\theta/2)\ge2\sin^2(\theta/2)$，积分由常数倍 $\int_0^{2\pi}|\sin(\theta/2)|^{-\delta}d\theta$ 控制。近端点的幂函数可积正因 $0<\delta<1$，统一估计成立。当 $\delta=1$、$a=r$ 时，近 $\theta=0$ 有核模倒数约为 $1/(r|\theta|)$，积分发散。对非负 $u$，$\log^+u\le \delta^{-1}\log(1+u^\delta)$；由于归一化圆周测度总质量一，凹函数 $\log$ 的 Jensen 上界为 $\delta^{-1}\log(1+\int u^\delta)$，即所需。

</div>
<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

设 $T(r,f)=O(r^\sigma)$、$\sigma>0$。任意大 $r$ 选 $R\in(2r,3r)$ 无零极点圆周，紧环中仅有限禁止半径。倒数特征恒等式给 $L_R=m(R,f)+m(R,1/f)\le2T(R,f)+O(1)=O(r^\sigma)$。$R$ 内每个零极点在半径 $6r$ 的相应计数中贡献至少 $\log2$，所以总数 $M_R$ 也 $O(r^\sigma)$。根据第二题公式，圆周 $|z|=r$ 上
$$
|f'/f(z)|\le (6L_R+M_R)/r+\sum_j|z-c_j|^{-1}.
$$
固定 $0<\delta<1$，由 $(\sum u_j)^\delta\le\sum u_j^\delta$ 及第三题均匀核界，圆周平均的 $\delta$ 次幂不超过 $[(6L_R+M_R)/r]^\delta+C_\delta M_R r^{-\delta}$，总为 $O_f(1+r^\sigma)$。取对数 Jensen 上界即 $m(r,f'/f)=O_f(\log r)$。全部常量仅依赖函数的阶与固定 $\delta$，$R$ 的选择范围统一；即使 $r$ 穿过零极点，分数矩估计仍有限，故结论对所有充分大 $r$ 成立。

</div>
<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

由第132章平移特征界 $T(r,f-a)\le T(r,f)+\log(1+|a|)$，所以 $f-a$ 非恒定有限阶。上一题应用于 $f-a$，其导数为 $f'$，直接得 $m(r,f'/(f-a))=O_{f,a}(\log r)$。对 $f=e^{z^d}$，无极点且 $\log|f(re^{i\theta})|=r^d\cos(d\theta)$，正部在一周积分仍为 $2r^d$、故 $T=r^d/\pi$。对数导数恰为 $d z^{d-1}$，在 $r\ge1$ 时 $m=\log d+(d-1)\log r$，与引理量级相符。

</div>

## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

取 $0<\delta<1$ 且 $2\delta$ 小于所有不同目标之间的距离。则在任何普通值 $w$ 处最多一个 $|w-a_k|<\delta$，其他邻近项各自最多 $\log(1/\delta)$。若存在近目标，使用
$$
\log^+\frac1{|f-a_k|}\le\log^+\frac1{|f'|}+\log^+\left|\frac{f'}{f-a_k}\right|;
$$
若不存在则所有项均有界。所以逐点的总和不超过 $q\log(1/\delta)+\log^+(1/|f'|)+\sum_j\log^+|f'/(f-a_j)|$。排除零极点等有限角度集合不影响圆周积分。由第134章，每个目标的对数导数邻近为 $O(\log r)$，故 $\sum_jm_j(r)\le m(r,1/f')+O(\log r)$。

</div>
<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

$f$ 的极点阶 $m$ 对应 Laurent 主项 $cz^{-m}$（局部中心），导数主项 $-mc z^{-m-1}$，阶增加一；全纯点不会产生极点。所以每个极点对导数组积分计数贡献原来的权重加一份，得 $N(r,f')=N(r,f)+\overline N(r,f)$。又 $m(r,f')\le m(r,f)+m(r,f'/f)\le m(r,f)+O(\log r)$，故 $T(r,f')\le T(r,f)+\overline N(r,f)+O(\log r)$。设 $f'$ 原点首非零 Laurent 系数为 $c'$，倒数特征等式给 $m(r,1/f')=T(r,f')-N(r,1/f')-\log|c'|$。代入上一题的联合上界，得 $\sum_jm_j\le T+\bar N(r,f)-N(r,1/f')+O(\log r)$。

</div>
<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

逐目标第一基本定理给 $\sum_j(m_j+N_j)=qT+O(1)$。结合上一题，移项得
$$
(q-1)T\le\sum_j N_j+\overline N(r,f)-N(r,1/f')+O(\log r).
$$
若 $f(z_0)=a_j$ 的重数为 $m$，则局部 $f(z)-a_j=c(z-z_0)^m+\cdots$，导数零阶 $m-1$。它贡献 $N_j-\overline N_j$ 相应的积分权；不同目标的原像不交，故全部这些贡献累积不超过 $N(r,1/f')$。即使 $z_0=0$，上述权也只是 $\log r$ 而非 $\log(r/|z_0|)$，按规定且当 $r\ge1$ 仍非负，重数比较照常成立。所以代入得到 $(q-1)T\le\sum_j\overline N_j+\overline N(r,f)+O(\log r)$。

</div>
<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

超越亚纯函数有 $T/\log r\to\infty$。若遗漏三值且含 $\infty$，取两有限漏值使用第二基本定理，右端计数均零，得 $T=O(\log r)$，矛盾；若三值全有限，则以 $q=3$ 得 $2T\le\overline N(r,f)+O(\log r)\le T+O(\log r)$，同样矛盾。对任意有限目标组，加入 $\infty$ 后若总数少于三结论显然。否则应用第二基本定理除以 $T$，误差趋零，取上极限并用 $\overline N\le N$ 与有限和上极限不等式，得
$$
q-1\le\sum_{j=1}^{q+1}\limsup N(r,a_j;f)/T
=q+1-\sum_{j=1}^{q+1}\delta(a_j;f).
$$
所以总亏值最多二。若额外加入 $\infty$，删除该非负项不增加和。每个 $\delta\ge1/n$ 的目标至多 $2n$ 个，正亏值目标是这些集合的可数并。对于有理函数，$T$ 恰为 $d\log r+O(1)$，不能断定 $O(\log r)/T\to0$，故不可照搬该渐近推导。

</div>
<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

对于 $a\ne0$，选 $\log a=\alpha+i\beta$，全部原像为 $\alpha+i(\beta+2\pi k)$，$k\in\mathbb Z$。当 $t>|\alpha|$，闭盘条件等价于 $|\beta+2\pi k|\le\sqrt{t^2-\alpha^2}$，该区间内格点数为 $\sqrt{t^2-\alpha^2}/\pi+O(1)=t/\pi+O_a(1)$；每个根简单，因为 $e^{z_k}=a\ne0$。对 $t\ge1$ 的计数积分加上在半径一处固定的常量，得
$$
N(r,a;f)=N(1,a;f)+\int_1^r n(t,a;f)\frac{dt}{t}
=r/\pi+O_a(\log r).
$$
由 $T(r,e^z)=r/\pi$，故每个 $a\ne0,\infty$ 的亏值为零；零和无穷均漏取、计数恒零，亏值各为一。它们的和等于二，恰用尽亏值总和界。

</div>

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

在任一位置，$fg$ 极阶不超过 $f,g$ 极阶之和，且 $\log^+|fg|\le\log^+|f|+\log^+|g|$，故两部分相加得 $T(r,fg)\le T(r,f)+T(r,g)$。加固定常数 $a$ 不改变极阶，$|f+a|\le(1+|a|)\max(1,|f|)$ 给邻近函数上差至多 $\log(1+|a|)$，反向使用 $f=(f+a)-a$ 得有界差。乘非零常数同理；倒数由第132章 $T(r,1/f)=T(r,f)+O_f(1)$。若 $M(w)=(aw+b)/(cw+d)$ 且 $ad-bc\ne0$，当 $c=0$ 为仿射，当 $c\ne0$ 分解为 $a/c+(bc-ad)/(c^2(w+d/c))$，故总特征差有界。局部重数可在目标附近选球面全纯坐标表达；可逆 Möbius 在任何点的局部坐标导数不为零，复合不改变局部零阶，包含无穷处取倒数坐标，所以原像重数保持。

</div>
<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

$h'/h$ 为整函数，在单连通平面有整原函数 $G$，选择常数使 $e^{G(0)}=h(0)$，则 $he^{-G}$ 导数零且初值一，故 $h=e^G$。令 $u(\theta)=\operatorname{Re}G(re^{i\theta})$，因为 $h$ 无极点，$\frac1{2\pi}\int u^+=T(r,h)$；均值性质又给 $\frac1{2\pi}\int u=\operatorname{Re}G(0)$。所以 $\frac1{2\pi}\int |u|=2T(r,h)-\operatorname{Re}G(0)$。若 $G=\sum c_kz^k$，在圆周对实部取 $k$ 次正 Fourier 系数（$k\ge1$），得到 $c_kr^k/2$。因此 $|c_k|\le2r^{-k}(2T(r,h)-\operatorname{Re}G(0))=O(r^{\rho-k})$。对 $k>\rho$ 令 $r\to\infty$ 得 $c_k=0$。故 $G$ 为多项式，不需要最大模增长的先验界。

</div>
<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

将两个有限原像球面值 $a,b$ 经 Möbius 变换分别送至 $0,\infty$，所得 $F=M\circ f$ 仍有限阶，且零点和极点皆有限。取非零有理函数 $R$ 使其有限零极点的位置和重数恰与 $F$ 一致，则 $h=F/R$ 延拓为无零整函数，并有 $T(r,h)\le T(r,F)+T(r,1/R)=O(r^\rho)$（有理因子提供 $O(\log r)$，可增大 $\rho>0$）。上题给 $h=e^P$；若 $P$ 常数，则 $F$ 及 $f$ 都为有理，矛盾。所以 $P$ 非常数。反之 $Re^P$ 的零和极来自 $R$，均有限；其特征具有本章明确正整数阶的增长，故超越，经逆 Möbius 恢复目标。若两个值都遗漏，则 $F$ 既无零也无极点，直接由上题得 $F=e^P$，$f=M^{-1}(e^P)$，常数因子可并入指数常数。

</div>
<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

有理因子 $R=(z+1)/(z-2)$ 的唯一零点为 $-1$、唯一极点为 $2$，指数不产生零极点，所以 $0,\infty$ 的原像分别就是这两个简单点。$P(z)=3iz^2+z$，最高次 $d=2$、$|c|=3$。对大圆有理因子对数为 $O(\log r)$，多项式实部主项为 $r^2\operatorname{Re}(3ie^{2i\theta})$，误差 $O(r)$。正部的平均乘 $r^2$ 为 $3r^2/\pi$，极点计数 $O(\log r)$。故
$$
T(r,F)=3r^2/\pi+O(r+\log r).
$$
对每个有限非零目标 $w$，第二基本定理取 $0,w,\infty$，得到 $\overline N(r,w;F)\ge T(r,F)-O_w(\log r)$；第一基本定理给 $N(r,w;F)\le T(r,F)+O_w(1)$。因 $\overline N\le N$，二者均为 $3r^2/\pi+O_w(r+\log r)$，其它亏值均零。

</div>
<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

整函数已遗漏 $\infty$，故 $a,\infty$ 为两个不同有限原像球面值。直接令 $F=f-a$，它有有限零点且无极点。选择对应有限零点的多项式 $Q$（若无零点则 $Q=1$），则 $F/Q$ 为无零整函数，由有限阶特征及上题论证得 $f-a=Qe^P$，$P$ 为非常数多项式（否则 $f$ 为多项式）。设其次数 $d\ge1$，最高系数 $c\ne0$，本章增长公式给 $T(r,f-a)=|c|r^d/\pi+O(r^{d-1}+\log r)$。因平移不改特征首项，$f$ 的 Nevanlinna 阶为正整数 $d$。

</div>

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

定义 $\overline\delta(a;f)=1-\limsup_{r\to\infty}\overline N(r,a;f)/T(r,f)$。由 $0\le\overline N\le N\le T+O(1)$ 及 $T\to\infty$，知 $0\le\delta(a;f)\le\overline\delta(a;f)\le1$。若所有原像的局部重数 $m_z\ge m$，每个原像的积分计数权为非负（原点是 $\log r$，其他盘内点为 $\log(r/|z|)$），截断权为原来的 $1/m_z$，故 $\overline N\le N/m$。除以 $T$ 取上极限，得到 $\overline\delta(a;f)\ge1-1/m$。遗漏值的截断计数恒零，故截断亏值一，与 $1/\infty=0$ 的约定相容。

</div>
<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

取 $q+1$ 个不同球面目标含无穷，$q\ge2$。第二基本定理给 $(q-1)T\le\sum_i\overline N_i+O(\log r)$，超越性给误差相对于 $T$ 趋零。除以 $T$ 取上极限并用有限和上极限上界，得 $q-1\le\sum_i(1-\overline\delta_i)$，故 $\sum_i\overline\delta_i\le2$。若有限集合不含无穷，可先加入并最终去掉非负项；少于三项时由每项至多一即可。整函数遗漏 $\infty$，已耗去一；每个有原像完全分歧值的下界 $1/2$，因而最多再有两个。$\cos z$ 是有限阶超越整函数（$|\cos z|\le e^{|z|}$ 且不是多项式），有 $\cos z-1=-2\sin^2(z/2)$、$\cos z+1=2\cos^2(z/2)$，两组零点都简单后平方成二重，因此 $\pm1$ 是有原像完全分歧值。与无穷的贡献一加两个至少半，正好达到二，给出锐例。

</div>
<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

将平移晶格点与平铺平面的半开基本格胞配对。若所有点到自己格胞内位置的距离至多 $C$，中心位于半径 $R$ 盘内的格胞之并包含半径 $\max(0,R-C)$ 的圆盘，并包含在半径 $R+C$ 的盘内（允许忽略零面积边界）。每胞面积均 $A_\Lambda$，计数乘面积夹在两个盘面积间；展开给 $\pi R^2/A_\Lambda+O_\Lambda(R+1)$。若 $f$ 每基本域极阶总和为 $D$，辩值原理给任意目标原像的重数和同为 $D$，不计重数则为 $r(a)$。分别按有限原像类的晶格平移估计并求和，得 $n(t,a)=\pi Dt^2/A_\Lambda+O_a(t+1)$ 与 $\overline n(t,a)=\pi r(a)t^2/A_\Lambda+O_a(t+1)$。对 $t\in[1,R]$ 除以 $t$ 积分，初始区间及原点贡献至多 $O(\log R+1)$，得 $N(R,a)=\pi DR^2/(2A_\Lambda)+O_a(R+\log R)$ 与相应截断的 $r(a)$ 首项。

</div>
<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

球面导数平方 $(f^\#)^2$ 连续周期，故一致有界。在基本域内，对除去有限临界值、无穷及边界像之外的球面点，恰有 $D$ 个简单原像，由局部换元每处原像贡献同一个球面面积元，故一个格胞内 $\int(f^\#)^2dA=\pi D$（球面规范的总面积为 $\pi$）。被排除的目标集合面积零；除离散临界点外，局部微分同胚拉回也为零面积，故不影响等式。半径 $R$ 圆盘内整格胞数为 $\pi R^2/A_\Lambda+O(R+1)$、部分格胞仅在固定宽度边界环带且为 $O(R+1)$，因密度有界，得到归一化球面积 $A_f(R)=\pi DR^2/A_\Lambda+O(R+1)$。积分至 $R$ 并用第133章 $T=T_A+O(1)$，得 $T(R,f)=\pi DR^2/(2A_\Lambda)+O(R+\log R)$。上一题的两种计数各除以此式，普通比值趋一、截断比值趋 $r(a)/D$，故 $\delta(a)=0,\overline\delta(a)=1-r(a)/D$。

</div>
<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

在有限原像 $z$，$f-a$ 的零阶 $m$ 意味着 $f'$ 在此零阶 $m-1$；在极点阶 $m$，$f'$ 有极阶 $m+1$。模格点求所有极阶总和得 $D+r(\infty)$；双周期辩值原理使其等于所有零阶总和。这些零阶恰为各有限目标的重数缺损 $\sum_{a\in\mathbb C}(D-r(a))$，而无穷目标还有缺损 $D-r(\infty)$。合并得总缺损 $2D$，仅有限个非零项。由上一题将每项除以 $D$ 即得截断亏值总和二。Weierstrass $\wp$ 的每格有二阶极点一处、$D=2$，且三个半周期有限值 $e_i$ 互异、各仅一处二重原像，因此 $r(e_i)=r(\infty)=1$，四个各截断亏值 $1/2$。其余目标有两个简单原像模格点，截断亏值零；所有普通亏值也零。

</div>

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

设 $R=P/Q$ 互素、$d=\max(\deg P,\deg Q)$。对有限 $b$，$P-bQ$ 为非零多项式，有限零点均有 $Q\ne0$，故根阶就是原像局部重数；其阶数和为该多项式次数。反转为 $\widetilde P(\zeta)-b\widetilde Q(\zeta)=\zeta^d(P(1/\zeta)-bQ(1/\zeta))$，在零的阶为 $d-\deg(P-bQ)$。若此阶正，$\widetilde Q(0)\ne0$（否则两反转多项式同时零），所以该阶恰是无穷原像局部重数；若阶零则无穷不是原像。因此总数为 $d$。当 $b=\infty$，使用 $1/R=Q/P$，同理用 $Q$ 与反转 $\widetilde Q$ 计算极阶，总数也为 $d$。

</div>
<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

在有限处，因为 $P,Q$ 无公共零点，$v_R=\tfrac12\log(|P|^2+|Q|^2)-\frac d2\log(1+|w|^2)$ 光滑。置 $\zeta=1/w$，两个对数中同样的 $-d\log|\zeta|$ 相消，得到 $v_R(1/\zeta)=\tfrac12\log(|\widetilde P|^2+|\widetilde Q|^2)-\frac d2\log(1+|\zeta|^2)$，在零也光滑，因为两反转多项式不同时消失。球面紧，故全局有界。在 $Q\ne0$ 处第一项等于 $\log|Q|+\tfrac12\log(1+|R|^2)$；$\log|Q|$ 调和，另一项由第133章的 Laplace 计算等于 $2(R^\#)^2$。在 $Q=0$ 处改用 $P\ne0$，写 $\log|P|+\tfrac12\log(1+|1/R|^2)$，倒数球面导数不改，结论同样成立。扣除 $\frac d2\Delta\log(1+|w|^2)=2d/(1+|w|^2)^2$，得到所需公式。

</div>
<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

令 $g=R\circ f$。在 $f$ 非极点处对 $v_R\circ f$ 用全纯复合 Laplace 规则，得 $\Delta(v_R\circ f)=|f'|^2(\Delta v_R)(f)=2(g^\#)^2-2d(f^\#)^2$；极点附近用 $1/f$ 与光滑球面势函数延拓，公式处处成立。对全平面光滑函数 $v_R\circ f$ 应用 Green 圆盘均值式，得到
$$
\frac1{2\pi}\int_0^{2\pi}v_R(f(re^{i\theta}))d\theta-v_R(f(0))=T_A(r,g)-dT_A(r,f).
$$
因 $v_R$ 有界，右端模不超过 $2\|v_R\|_\infty$，无异常半径。由第133章的 $T=T_A+O(1)$，立刻推出 $T(r,g)=dT(r,f)+O(1)$。

</div>
<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

若 $f$ 超越，第133章 $T(r,f)/\log r\to\infty$，前题给 $T(r,g)/\log r=dT(r,f)/\log r+O(1/\log r)\to\infty$，所以 $g$ 也超越。且 $T(r,g)/T(r,f)\to d>0$，故 $\log T(r,g)=\log T(r,f)+\log d+o(1)$，除以 $\log r$ 取上极限给两者阶相同。若 $R(w)=w^d$，则 $\log^+|f^d|=d\log^+|f|$，每个极点极阶都乘 $d$，包括原点极阶，所以 $m,N$ 都准确乘 $d$，$T(r,f^d)=dT(r,f)$ 精确成立。

</div>
<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

记 $F_b=R^{-1}(b)$，$f(z_0)=a\in F_b$。选 $a,b$ 附近的全纯坐标（无穷点用倒数坐标），$f$ 在 $z_0$ 的局部首项为 $c(z-z_0)^k$，$R$ 在 $a$ 附近的局部首项为 $c' u^{e_a}$，故复合首项阶为 $ke_a$。对于不同 $a\in F_b$，原像集合不交，正好并成 $g^{-1}(b)$。将局部重数乘法按积分计数权求和（原点权 $\log r$ 也照样乘重数）得到 $N(r,b;g)=\sum_{a\in F_b}e_a N(r,a;f)$。而截断时每处原像只按一次计数，$ke_a$ 与 $k$ 都被截为一，所以 $\overline N(r,b;g)=\sum_{a\in F_b}\overline N(r,a;f)$。

</div>

## 第一百三十九章

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

$g=R\circ f$ 满足 $T(r,g)=dT(r,f)+O(1)$，且每个归一计数比值有界。令 $F_b=R^{-1}(b)$。由计重传递式除以 $T(r,g)$ 并对有限和取上极限，
$$
1-\delta(b;g)\le \frac1d\sum_{a\in F_b}e_a(1-\delta(a;f)).
$$
因 $\sum e_a=d$，即得 $\delta(b;g)\ge d^{-1}\sum e_a\delta(a;f)$。截断式没有 $e_a$，所以 $1-\overline\delta(b;g)\le d^{-1}\sum_{a\in F_b}(1-\overline\delta(a;f))$，移项得 $\overline\delta(b;g)\ge(d-|F_b|)/d+d^{-1}\sum_{a\in F_b}\overline\delta(a;f)$。若所使用的每个归一计数在有限纤维内都具有普通极限，就可将上极限改为极限且有限和相加，故相应传递不等式成为等号。仅知道各自上极限一般不足以保证它们同时达到。

</div>
<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

有理函数 $R'(w)$ 非恒零，它的有限零极点及无穷点的带符号阶数和为零；微分 $dw$ 在无穷处 $\zeta=1/w$ 中写成 $-\zeta^{-2}d\zeta$，因此 $dR=R'dw$ 的阶数和为 $-2$。对任何局部点 $a$，若 $R(a)$ 有限且首项局部阶为 $e_a$，则 $dR$ 系数阶为 $e_a-1$；若 $R(a)=\infty$，则系数阶为 $-e_a-1=(e_a-1)-2e_a$。由极点计重总数 $d$，求和得
$$
-2=\sum_a(e_a-1)-2\sum_{R(a)=\infty}e_a=\sum_a(e_a-1)-2d.
$$
所以总分歧为 $2d-2$，并且分组纤维后为 $\sum_b(d-|F_b|)$。只有有限个局部重数大于一的点，因此此和有限。

</div>
<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

由截断传递不等式对有限组目标求和，取包含全部分歧目标及任意有限源目标的像，之后取非负和的上确界，得到
$$
\sum_b\overline\delta(b;g)\ge(2d-2)/d+d^{-1}\sum_a\overline\delta(a;f).
$$
若原总和为二，右端为二。因复合保持有限阶超越性，第137章对 $g$ 的预算上界亦为二，所以 $g$ 恰耗尽预算。若某单一纤维的截断传递不等式严格（差为某个正数），在上述有限求和中总包括这个目标，再取上确界，会使左边总和至少二加该正数，矛盾。故每个纤维都达到截断传递等号（这里不自动推出普通亏值传递等号）。

</div>
<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

$f=e^z$ 的 $T=r/\pi$。对于 $a=0,\infty$，普通与截断计数都为零；任意其他 $a$ 的两种计数都是 $r/\pi+O_a(\log r)$，其归一比值都有极限一。令 $F_b=R^{-1}(b)$、$E_b=F_b\cap\{0,\infty\}$。因此计重传递式的普通归一计数极限为 $(d-\sum_{a\in E_b}e_a)/d$，截断为 $(|F_b|-|E_b|)/d$。故
$$
\delta(b;R(e^z))=\frac{\sum_{a\in E_b}e_a}{d},\qquad
\overline\delta(b;R(e^z))=\frac{d-|F_b|+|E_b|}{d}.
$$
因为 $\sum_b(d-|F_b|)=2d-2,\ \sum_b|E_b|=2$，正截断亏值的总和为 $[(2d-2)+2]/d=2$，且只有有限个正项。

</div>
<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

$R(w)=(w-1)^2/(w+1)^2$ 的次数二。它在 $1$ 有二重零点，在 $-1$ 有二重极点，因此两个分歧点的重数均二，目标 $0,\infty$；总分歧 $2d-2=2$ 已用尽，故没有其它分歧点。$R(0)=1,R(\infty)=1$，并且两个源点在该纤维都简单（例如 $R(w)=1-4w/(w+1)^2$，在 $w=0$ 或倒数坐标零处与一的差皆一阶）。因此目标一的两个原像恰为两个遗漏源点。由上一题，$R(e^z)$ 的普通亏值只有 $\delta(1)=2/2=1$ 为正；截断亏值对 $b=1$ 为一，对 $b=0,\infty$ 各 $(2-1)/2=1/2$，其余为零。总截断亏值二，与预算吻合。

</div>
