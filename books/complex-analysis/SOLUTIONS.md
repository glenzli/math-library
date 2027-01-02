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
该曲线上 $h$ 也趋于零，但差商极限与沿直线所得的极限不同。因此 $G$ 在原点不可复微。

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
上述估计为严格不等式。事实上，$\pi>2$：在 $[0,\pi]$ 上，$\sin t$ 的积分为 $2$，严格小于常数 $1$ 的积分 $\pi$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 记 $J(P,Q)$ 为 $f$ 沿有向线段 $P\to Q$ 的积分。对角线 $AC$ 把闭四边形分成闭三角形 $ABC$ 和 $ACD$。两者都包含在题设开集内，因此可用定理 2.9。按逆时针方向写出两式：
$$
J(A,B)+J(B,C)+J(C,A)=0,\qquad
J(A,C)+J(C,D)+J(D,A)=0.
$$
将两式相加。公共对角线在两个边界中的方向相反；由命题 2.3，$J(C,A)+J(A,C)=0$。故
$$
J(A,B)+J(B,C)=-J(C,D)-J(D,A)=J(A,D)+J(D,C).
$$
由定义 2.2 的接续可加性，这就是所求的两条折线积分相等。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 取 $T$ 的内部点 $p$，令 $H_r(z)=p+r(z-p)$，$T_r=H_r(T)$。按定义 2.8，$H_r(z)$ 的第 $j$ 个仿射坐标是 $(1-r)\lambda_j(p)+r\lambda_j(z)$。当 $0<r<1$、$z\in T$ 时，这三个坐标都严格为正，因此整个 $T_r$ 都在开集 $\operatorname{int}T$ 中。$f$ 在该开集上全纯，故定理 2.9 适用于 $T_r$。

映射 $H_r$ 将边映为边，并因 $r>0$ 而保持三角形边界的定向。若原边以 $\gamma$ 参数化，则对应新边可用 $H_r\circ\gamma$ 参数化，其速度为 $r\gamma'$。由定义 2.2，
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
第二个等号由对 $-1/(2+t(z-1))$ 应用一元微积分基本定理得到。当 $z=1$ 时，路径为常值，所得表达式也给出零。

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

**练习 3.3 解。** 对下式两端同乘 $2-\zeta$ 即可验证该分解：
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
固定 $0<\delta<\pi$。在 $[\varepsilon,\delta]$ 上，实部的积分为 $\log\sin(\delta/2)-\log\sin(\varepsilon/2)$，当 $\varepsilon\to0^+$ 时趋于 $+\infty$。因此，一个端点的单侧积分已发散，按两侧分别取极限定义的反常积分不收敛。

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

当半径大于 $1$ 时，闭圆盘含有 $f$ 的奇点 $1$，故定理 4.3 的全纯性假设不成立。当半径等于 $1$ 时，奇点在积分路径上，因此题设排除了 $r=1$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 由定理 4.3，$f$ 以 $0$ 为中心的展开在整个平面上表示 $f$。在半径为 $r$ 的圆周上，$M_r\le A(1+r)^m$。由命题 4.5，对任意 $r\ge1$，有
$$
|c_n|\le \frac{A(1+r)^m}{r^n}\le A2^m r^{m-n}.
$$
固定 $n>m$ 并令 $r\to\infty$，得到 $c_n=0$。故展开只含次数不超过 $m$ 的项，结论也包括零多项式。取 $f(z)=z^m$，则 $|f(z)|\le(1+|z|)^m$，其次数恰为 $m$；当 $m=0$ 时，这个例子是常数 $1$。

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

**练习 5.4 解答。** 不存在。反设存在满足条件的全纯函数 $f$。为消去给定关系式中的分母，定义

$$
H(z)=(1+z^2)f(z)-1,\qquad z\in D(0,2).
$$

$H$ 在整个圆盘上全纯，并且对每个正整数 $n$，

$$
H(1/n)=(1+1/n^2)\frac{n^2}{n^2+1}-1=0.
$$

这些零点趋于 $0\in D(0,2)$。由定理 5.6，$H$ 在此连通开圆盘上恒为零。但是 $i\in D(0,2)$，且 $H(i)=(1+i^2)f(i)-1=-1$，矛盾。消去分母是为了得到在整个圆盘上全纯的比较函数：$1/(1+z^2)$ 不在整个 $D(0,2)$ 上全纯。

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

若 $\alpha<1$，由上式有 $h(z)\to0$，故 $H(0)=0$。在 $H(0)=0$ 的情形下，有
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
因此，$f$ 在任意去心邻域上均无界，由定理 6.4 可知不存在全纯延拓。仅由实轴两个方向上的同一有限极限，不能推出复变量极限存在。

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
外部环域的 Laurent 级数只含次数不大于 $-3$ 的项，故该环域内的 $c_{-1}=0$。对两圆周分别使用其所在环域的系数，并由定理 7.5 的 (7.2) 得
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

若存在定义在 $|z|<2$ 上的全纯延拓，其中心 Taylor 级数在该圆盘内收敛到延拓函数。将其限制于原环域，即得到主部为零的 Laurent 展开。由唯一性，$c_{-m}=0$（$m\ge1$），再由系数的对称关系，$c_m=0$，故 $f=c_0$。若不要求全纯延拓，则 $f(z)=z+1/z$ 是非常数的例子；它在环域内全纯，代入 $1/z$ 后两个项互换。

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

**练习 7.5 解。** 若 $F$ 是整个环域上的原函数，则对环域内任意圆周 $C_\rho$ 有 $\int_{C_\rho}f(\zeta)\,d\zeta=0$。事实上，沿参数曲线积分 $F'$ 等于 $F$ 的端点值之差，闭曲线的两个端点重合。由定理 7.5 的 (7.2) 得 $c_{-1}=0$。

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
特别地，$r=1$ 仍属于第一种情形。虽然 $1$ 位于积分圆周上，但补值后的函数已在该点的邻域内全纯。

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
由于参数被积函数为偶函数，将两段截断积分相加可得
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

后一个圆盘关于实轴对称，且 $P$ 的系数均为实数。若其中的零点 $\zeta$ 非实，则 $P(\overline\zeta)=\overline{P(\zeta)}=0$，且 $\overline\zeta$ 也属于该圆盘。于是圆盘内存在两个不同的零点，与重数之和为 $1$ 矛盾。因此该零点为实数，且为单零点。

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

若去掉模长比较条件，可在单位圆盘取 $f(z)=z$、$g(z)=2$。$f$ 与 $f+g=z+2$ 均无边界零点，但前者在圆盘内有一个零点，后者没有。此时 $F_{1/2}(-1)=0$，表明即使两个端点函数没有边界零点，直线同伦过程中仍可能出现边界零点。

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
等号成立当且仅当 $t$ 为 $\pi$ 的整数倍。内圆周上的最大值为 $1/3+3=10/3$，外圆周上的最大值为 $2+1/2=5/2$。故闭环域上的最大值为 $10/3$，恰在 $z=\pm1/3$ 处取得。仅在外圆周上考察将遗漏该最大值。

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
对等式自 $0$ 积分至 $2\pi$，得到 $v(\gamma(2\pi))-v(\gamma(0))=2\pi$。但是两个端点对应同一平面点，单值函数的取值之差应为零，矛盾。这一非零周期并不妨碍在不含原点的小圆盘内选取局部调和共轭。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 取 $F(z)=-1+2z-i z^2$，它是全纯多项式。在圆周上，$\operatorname{Re}(2e^{it})=2\cos t$ 且 $\operatorname{Re}(-i e^{2it})=\sin(2t)$，所以 $\operatorname{Re}F$ 正好给出指定数据。由命题 11.2 和定理 11.6，它是唯一的调和解。两套坐标下分别为
$$
u(re^{i\theta})=-1+2r\cos\theta+r^2\sin(2\theta),
\qquad u(x+iy)=-1+2x+2xy.
$$
由此得到 $u(0)=-1$，$u_x(0)=2$、$u_y(0)=0$。二次 Fourier 模式对圆心值与圆心的一阶导数均无贡献。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 在 $z=r>0$ 处，核 $p_r(t)$ 为偶函数而 $G(t)$ 为奇函数，所以它们的乘积在整个对称周期上的积分是零。

首先估计 Poisson 核在远离观察方向的积分质量。若 $h=1-r$、$1/2\le r<1$ 且 $0<|s|\le\pi$，则由 $\sin(|s|/2)\ge |s|/\pi$，得到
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

对题设周期函数 $G$，各线性段的斜率绝对值均为 $1$，且各段在接点连续，故其在全实轴上的 Lipschitz 常数可取 $1$。当 $\theta=0$ 时，$G(0)=0$、$G(-s)=|s|$（$|s|\le\pi$）。由 $1-\cos s\le s^2/2$，得分母 $h^2+2r(1-\cos s)\le h^2+s^2$，而分子 $h(1+r)\ge h$，因此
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
其中 $n=k$ 时导函数为常数，其模等于上确界；当 $n>k$ 时，可沿正实半径趋于单位圆周以逼近该上确界。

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
对所有 $w'\in L$ 均成立。取一次固定的 $\varepsilon>0$ 即得 $L$ 最终包含于各像集；再由该估计对任意 $\varepsilon$ 均可成立，得到逆映射的一致收敛。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解 12.5。** 由定理 12.4 先抽出一个局部一致收敛的子列，记全纯极限为 $f$。只要某条子列局部一致收敛于 $g$，则在 $E$ 上，$f$ 与 $g$ 都逐点等于原序列规定的极限。因为 $E$ 的聚点位于域 $\Omega$ 内，恒等定理给出 $g=f$ 于 $\Omega$。若原序列不局部一致收敛于 $f$，某块紧集上便有一个始终达不到给定误差的子列；对它再用定理 12.4，却能得到局部一致收敛的进一步子列，且其极限只能是 $f$，矛盾。

对反例，在 $\mathbb D$ 上取 $f_n(z)=(-1)^n\sin(1/(1-z))$。它们都是全纯函数，在任意紧集上模由同一连续函数的模控制。对每个 $z_k=1-1/(k\pi)$（$k\ge1$），$f_n(z_k)=0$ 对所有 $n$ 成立。无限个 $z_k$ 趋于 $1\notin\mathbb D$，没有域内聚点；而在 $z=1-2/\pi\in\mathbb D$ 处，$f_n(z)$ 在 $-1$ 与 $1$ 之间交替。因此连逐点收敛都不能推出。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** 令 $u(z)=\exp(\pi z/(2h))$。当 $z\in S_h$ 时，指数函数的自变量的虚部位于 $(-\pi/2,\pi/2)$，故 $\operatorname{Re}u(z)>0$。反之，右半平面的任意点 $w$ 都可唯一写为 $w=|w|e^{i\theta}$，其中 $-\pi/2<\theta<\pi/2$。其唯一原像为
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

由于 $\Omega$ 为开真子集，$0<d<\infty$。圆盘 $D(a,d)$ 包含于 $\Omega$，其正规化映射为 $(z-a)/d$，共形半径为 $d$。由已证的单调性，$\rho_\Omega(a)\ge d$，等号成立当且仅当 $\Omega=D(a,d)$。若 $\Omega\subseteq D(a,R)$，与该包含原域的圆盘比较，得到 $\rho_\Omega(a)\le R$，等号成立当且仅当 $\Omega=D(a,R)$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 反设 $F:A\to\mathbb D$ 双全纯，记 $g=F^{-1}$。因 $g$ 在圆盘上处处非零，$g'/g$ 在 $\mathbb D$ 上全纯；圆盘凸，由[第三章](03_primitives_and_cauchy_formula.md)定理 3.5，它有原函数 $Q$。在 $A$ 内，
$$
(Q\circ F)'(z)
=\frac{g'(F(z))F'(z)}{g(F(z))}
=\frac{(g\circ F)'(z)}{z}=\frac1z.
$$
由此知 $1/z$ 在 $A$ 上存在原函数。任取 $r<s<R$，沿正向圆周 $z=se^{it}$（$0\le t\le2\pi$）积分。由原函数端点公式，积分为 $0$；由参数式直接计算，该积分为 $2\pi i$，矛盾。因此不存在 $F$。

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

**解 14.1。** 当 $|z|<1$ 时，几何级数的部分和收敛于 $1/(1-z)$。当 $|z|\ge1$ 时，各项 $z^n$ 的模均不小于 $1$，故级数发散，收敛半径为 $1$。有理函数 $1/(1-z)$ 在 $\mathbb C\setminus\{1\}$ 上全纯，沿任意包含在此域内的路径，取其在各点所表示的芽即给出延拓；由命题 14.3，该延拓唯一。即使路径经过收敛圆周上除 $1$ 以外的点，此全纯代表仍然有效。

若连续路径 $\gamma$ 初次在末端到达 $1$，并假设末端芽可由含 $1$ 的开圆盘 $B$ 上的全纯函数 $F$ 表示，那么在充分靠近末端时，$\gamma(t)$ 已在 $B$ 内但仍不等于 $1$。沿截短路径的唯一性表明，在这样的点上，$F$ 与 $1/(1-z)$ 表示同一个芽。于是 $(1-z)F(z)-1$ 在 $B$ 的非空开子集为零，由恒等定理在 $B$ 上恒零。然而它在 $1$ 的值为 $-1$，矛盾。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解 14.2。** 用 $G_t$ 表示延拓的芽族，对任意 $t$ 取代表 $f_t$。多项式复合 $z\mapsto P(z,f_t(z))$ 全纯，其在 $\gamma(t)$ 的芽不依赖代表，因为相等的芽有一块共同邻域，代表在该处相等。沿途若一组 $G_t$ 在一个参数邻域上由同一代表函数 $u$ 给出，则复合后的芽也在该处统一由 $P(z,u(z))$ 给出。这样得到的是起始零芽的一族延拓。恒零函数给出零芽的另一族延拓，由唯一性，两者沿途相等。所以每个复合芽都是零芽，即所要求的局部多项式关系成立。

同理，若两个芽相等，对其求导所得到的芽亦相等。在原延拓的每个参数邻域上，若统一代表为 $u$，求导后的统一代表即为 $u'$。因此 $[f_t']_{\gamma(t)}$ 组成从起始导数芽出发的解析延拓，并由命题 14.3 确定其唯一性。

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
对 $\gamma_-$，相应的全纯因子为 $1/(z-i)$，由同一公式得到积分 $2\pi i/(-2i)=-\pi$。两条路径的终点均为 $0$。由于末端芽仍为 $q$ 的原函数芽，它们与初始芽之差为常数；该常数由 $0$ 处的值之差决定，分别等于 $+\pi$、$-\pi$。依次接续两条闭路后，总积分为零，故返回初始芽。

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

在幂覆盖下，任取 $x_0^m=2$，令 $\widetilde\gamma(t)=x_0 e^{6\pi i t/m}$。其 $m$ 次幂为 $\gamma(t)$，故为唯一提升，端点为 $x_0 e^{6\pi i/m}$。每重复一次闭路，提升端点再乘以同一非零因子。共重复 $j$ 次后返回起点，当且仅当 $e^{6\pi i j/m}=1$，即 $m$ 整除 $3j$。令 $d=\gcd(m,3)$，约去 $d$ 后，$m/d$ 与 $3/d$ 互素，故满足条件的最小正整数 $j$ 为 $m/d$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** 每个非零复数都有两个不同的平方根，至多一个是被删去的 $1$，所以 $p$ 满射到 $\mathbb C^*$。对 $z\in X$，$p'(z)=2z\ne0$，由[第十章](10_open_mapping_and_schwarz_pick.md)的全纯局部逆定理，$p$ 在每点都有全纯局部逆。

反设存在从 $2$ 出发的完整提升 $u(t)\in X$。由 $u(t)^2=(2-t)^2$，连续函数 $u(t)/(2-t)$ 只取 $\pm1$。由于 $[0,1]$ 连通，且该函数在 $0$ 处取值 $1$，它必恒为 $1$。故 $u(1)=1$，而该点不属于 $X$，矛盾。由定理 15.4，覆盖映射的任意路径均可从指定纤维点完整提升，故 $p$ 不是覆盖映射。其局部逆在定义域中仍存在，但所需提升的端点为已从定义域中删除的点。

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
当 $|z|\le r<1$ 时，部分乘积与 $1/(1-z)$ 之差的模不超过 $r^{2^{N+1}}/(1-r)$，且随 $N$ 趋于无穷而趋于零。任意单位圆盘内的紧集均包含于某个这样的闭圆盘，故乘积局部一致收敛于 $1/(1-z)$。该表达式在 $\mathbb C\setminus\{1\}$ 上即为全纯延拓。若存在整函数 $F$ 在单位圆盘上表示该乘积，则关系 $(1-z)F(z)=1$ 在单位圆盘上成立，继而由恒等定理在全平面成立。但代入 $z=1$ 得到矛盾。因此 $z=1$ 处的极点阻止了整函数延拓。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** $\sum_n |a_n|^{-3}=\sum_n n^{-3/2}<\infty$，所以引理 16.5 的固定 $p=2$ 的可求和界适用。由定理 16.2，所得乘积局部一致收敛，且零点恰是各因子唯一的零点 $a_n=\sqrt n$。这些点互不相同，故各为一阶。

对固定实数 $0<z<1$，写 $x_n=z/\sqrt n\in(0,1)$。因 $E_1(x_n)=(1-x_n)e^{x_n}>0$，实对数满足
$$
\log E_1(x_n)=-\sum_{j=2}^\infty\frac{x_n^j}{j}
\le-\frac{x_n^2}{2}=-\frac{z^2}{2n}.
$$
由调和级数发散知，部分乘积在每个这样的 $z$ 处收敛于零，但在 $0$ 处始终取值 $1$。若在全平面上局部一致收敛，极限必为整函数，且在 $(0,1)$ 上取零值，由恒等定理可知它恒为零，与其在 $0$ 处取值 $1$ 矛盾。故该修正因子不能保证所求的局部一致收敛。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 给定的正规化条件不足以推出两函数相等。取 $f(z)=z$、$g(z)=z e^{z(z-1)}$。由于指数因子处处非零，两函数均恰在原点有一个简单零点；又因指数因子在 $0$ 和 $1$ 的取值均为 $1$，故两函数在 $0$ 处的导数与 $1$ 处的值均满足题设。但 $g(2)=2e^2\ne f(2)$，因此两函数不同。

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
由于半径 $n/4$ 趋于无穷大，在任意避开正整数的紧集上，级数的尾项均由同一可求和数列控制，故和函数在这些点所在的开集上全纯。固定一个正整数，分离对应的 $T_n$ 后，其余各项连同该项的多项式修正在该点的一个小闭圆盘上全纯，且尾项仍由相同上界控制。因此和函数在该点减去 $T_n$ 后可全纯延拓，恰具有指定的主部。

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

**解答 18.1。** 由线性因子的对数平均公式，所求平均为 $2\log r+\log\max(r,1/3)+\log\max(r,1/2)$。当 $r=1/4$ 时为 $\log(1/96)$；当 $r=1/2$ 时为 $\log(1/16)$；当 $r=3/4$ 时为 $\log(81/256)$。仅第二个圆周含有零点 $-1/2$。由单因子公式的边界情形，该因子的圆周平均仍为 $\log(1/2)$，故上述计算在此情形同样成立。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 取 (18.3) 中 $r=1,s=1/2$，分子不超过 $\log16$，分母为 $\log2$，故计数至多为四。所给函数唯一零点是 $1/2$，重数为四，原点值为一，分母的零点在单位盘外。在 $|z|=1$ 上有 $|1-2z|^2=5-4\operatorname{Re}z=4|1-z/2|^2$，故比值模恒为 $2$，四次幂在圆周的模恒为 $16$。因此确实取等号。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** 令 $t=\log r$。各函数的圆周对数平均均可写为 $\log|g(0)|+kt+\sum_a(t-\log|a|)_+$，其中对全部非零零点按重数求和。对任一有限的 $t<\log R$，在对应半径以内只有有限个非零零点；当 $t$ 充分小时，和式的前部没有非零零点贡献。因而其初始斜率等于原点零点重数 $k$，每个断点处的斜率跳跃等于相应半径上的总重数。若两个平均函数相等，则初始斜率及各个断点的斜率跳跃均相等。任选 $0<d<R$（若 $R=+\infty$，任选有限的 $d>0$），取 $f(z)=z-d$、$g(z)=z+d$，二者的平均均为 $\log\max\{r,d\}$，而零点角度不同，表明圆周平均不能确定零点角度。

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

**解答 19.1。** 当各点均为简单零点时，(19.1) 化为 $\sum_{\nu\ge1}(\nu+1)^{-p}<\infty$，收敛的充要条件为 $p>1$。若第 $\nu$ 个点的重数为 $\nu$，则要求 $\sum_{\nu\ge1}\nu(\nu+1)^{-p}<\infty$；利用 $1/2\le\nu/(\nu+1)\le1$，由比较判别法知其收敛性等价于指数为 $p-1$ 的正项级数，故充要条件为 $p>2$。两个临界指数对应的级数均为发散的调和级数型。收敛时定理给出相应乘积，发散时由必要性可知所求函数不存在。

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

**解答 19.4。** 反设部分乘积在开圆盘上一致收敛，则它们关于开盘的最大模范数满足 Cauchy 条件。每两个有限乘积之差都连续至闭圆盘，其在闭盘上的模上确界与在稠密开盘上的模上确界相同，故原序列在闭盘上一致 Cauchy。所得极限连续，且圆周上的模恒为一。另一方面，每个紧的内圆盘仅含有限个列内零点，故无限零点列必有一子列趋于某个圆周点；极限函数在该子列各点均为零，由连续性，在该圆周点的值也必须为零，矛盾。因此无穷乘积只能保证在圆盘内的紧集上一致收敛，而不能在整个单位圆盘上一致收敛。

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

**解答 20.4。** 由伴随移位的系数公式，$S^*f=1+2z$；再乘以 $z$，得 $SS^*f=z+2z^2$。若先乘 $z$ 再应用伴随移位，得到 $S^*Sf=f=1+z+2z^2$。对任意 $g\in H^2$，等式 $SS^*g=g-g(0)$ 表明该算子保留非恒定项而去除常数项。常数子空间与所有满足 $g(0)=0$ 的函数正交，故该算子即为投向 $\{g:g(0)=0\}$ 的正交投影。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解答 20.5。** 令 $\delta=1-r$。当 $r\ge1/2$，用 (20.2) 和被积函数关于 $\theta$ 的对称性，所求平均在常数因子内等于
$$
\int_{0}^{\pi}\frac{d\theta}{\sqrt{\delta^2+\theta^2}}.
$$
在 $[0,\delta]$ 上，被积函数介于 $1/(\sqrt2\,\delta)$ 与 $1/\delta$ 之间，因而该区间的积分介于 $1/\sqrt2$ 与 $1$ 之间。在 $[\delta,\pi]$ 上，被积函数介于 $1/(\sqrt2\,\theta)$ 与 $1/\theta$ 之间，故该区间的积分介于 $(1/\sqrt2)\log(\pi/\delta)$ 与 $\log(\pi/\delta)$ 之间。当 $r$ 充分接近 $1$ 时，两段估计相加，即得所求的双边对数增长估计。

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

**解答 21.3。** $b_{1/2}$ 连续至圆周且具有单位圆周模，$S_2$ 在除 $1$ 以外的圆周点也具有模为一的径向极限。由于乘积在盘内有界，由支配收敛得 $|f^*(e^{i\theta})|=e^{\cos\theta}$ 几乎处处成立。函数 $e^z$ 及其倒数均有界全纯，在原点取值 $1$，且具有边界模 $e^{\cos\theta}$。由定理 21.1，规范外因子为 $O_w=e^z$，相应内函数商为 $b_{1/2}S_2$。因子 $S_2$ 不产生零点，却使 $f/b_{1/2}=e^z S_2$ 沿正实半径趋于零；故该商的倒数无界，不是规范外因子。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解答 21.4。** 令 $u=\log w-\log v$。两者指数的差
$$
H(z)=G_w(z)-G_v(z)=\int_{\mathbb T}\frac{\zeta+z}{\zeta-z}u(\zeta)\,dm(\zeta)
$$
的实部是 $u$ 的 Poisson 平均，故在 $[-\varepsilon,\varepsilon]$ 之内，给出 $O_w/O_v=e^H$ 的模界。若 $|z|\le R<1$，则核的模不超过 $(1+R)/(1-R)$，因此 $|H(z)|\le\varepsilon(1+R)/(1-R)$。将指数的幂级数去掉常数项后逐项取模，得 $|e^H-1|\le e^{|H|}-1$，即所需的复数误差界。这里比较的是原点取正值的因子；若任意乘上不同的相位，仅有 $u=0$ 也不能推出差为零。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解答 21.5。** 乘以 $\zeta$ 得普通多项式 $A(z)=2z-z^2-1=-(z-1)^2$。根 $1$ 与其互反共轭重合，故在 $Q$ 和 $Q^\#$ 中具有相同重数；总重数为二，因此各分配一重。取 $F(z)=1-z$，即有 $|F(e^{i\theta})|^2=2-2\cos\theta$。若 $f$ 及其倒数均有界全纯，盘内存在 $|f(z)|\ge \delta>0$。边界模 $\sqrt p$ 小于 $\delta/2$ 的圆弧具有正测度，并且在该弧上 $|f_r-f^*|\ge\delta/2$ 对任意 $r<1$ 均成立，这与 $L^2$ 径向收敛矛盾。故圆周上的根本身已排除了有界可逆的因子。

</div>

[返回第二十一章习题](21_bounded_outer_functions_and_fejer_riesz.md#习题)

## 第二十二章

[返回章末习题](22_herglotz_measures_and_singular_inner_functions.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 取 $d\mu=(3+2\cos\theta)\,dm$。密度的最小值为 $1$，故其为正密度；余弦的圆周积分为零，故测度总质量为 $3$。Poisson 核的卷积保留常数项，并将 $\cos\theta$ 的两项 Fourier 频率 $\pm1$ 均乘以因子 $r$，故 $P[\mu](re^{i\theta})=3+2r\cos\theta$。由定理 22.1，该表示唯一。相应的全纯积分以 $u$ 为实部，且虚部在原点为零，故等于 $3+2z$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 原点处 $K=1$，所以 $S_\sigma(0)=e^{-(a+b)}$。在正实半径上，$-\log|S_\sigma(r)|=a(1+r)/(1-r)+b(1-r)/(1+r)$；乘以 $1-r$ 后，其极限为 $2a$。在负实半径上，两 Poisson 因子互换，$-\log|S_\sigma(-r)|=a(1-r)/(1+r)+b(1+r)/(1-r)$，故相应的极限为 $2b$。因此，只有趋近的边界点处的原子对该一阶缩放极限具有非零贡献。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 绝对连续部分的 Poisson 积分为 $2+r\cos\theta$，原子部分的 Poisson 积分为 $c(1-r^2)/|1-re^{i\theta}|^2$。若 $e^{i\theta}\ne1$，分母趋于正数，原子项趋于零，径向极限为 $2+\cos\theta$；在 $1$ 处，原子项为 $c(1+r)/(1-r)$，故发散至无穷。几乎处处的边界密度与 $c$ 无关，且单点极限 $+\infty$ 也无法确定其质量；若另知总质量 $\mu(\mathbb T)$，则减去边界密度平均值 $2$ 即得 $c$。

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

**解。** 由于没有盘内零点，规范 Blaschke 因子为 $B=1$，又因原点取正值，常数因子为 $c=1$。正文已证明边界模 $|1-\zeta|$ 的规范外因子为 $1-z$，故全部所求函数恰为 $(1-z)S_\sigma(z)$，其中 $\sigma$ 为任意有限正奇异测度，且仅 $\sigma=0$ 对应规范外因子。反之，每个这样的乘积均有界无零，原点取正值，并具有给定边界模。沿正实半径 $z=r\uparrow1$，其模不超过 $1-r$，故这一类函数均无有界倒数，包括规范外因子本身。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 内函数的对数边界模几乎处处为零，故式（23.4）变为 $-\log|f(0)|=-\log|a|+\sigma(\mathbb T)$。移项得 $\sigma(\mathbb T)=\log(|a|/|f(0)|)\ge0$，因此 $|f(0)|\le|a|$。等号等价于 $\sigma$ 的质量为零；正测度质量为零即零测度，所以等号恰发生在 $f=c\,b_a$、$|c|=1$ 时。这里 $a\ne0$ 且唯一零点不是原点，保证 $\log|f(0)|$ 有限。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 两个非负调和函数 $u_i=\log M_i-\log|h|$ 之差等于常数 $c_0=\log(M_2/M_1)$，而常值函数 $c_0$ 的 Herglotz 测度为 $c_0\,m$。由表示唯一性，$\mu_2=\mu_1+c_0m$；故绝对连续密度由 $g_1$ 变为 $g_2=g_1+c_0$，奇异部分不变。边界对数模由 $\log M_i-g_i$ 确定，而 $\log M_2-g_2=\log M_1-g_1$，故规范外因子的积分表示与原点归一化条件均不变。

</div>

## 第二十四章

[返回章末习题](24_beurling_invariant_subspaces_and_cyclic_outer_functions.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 由定义，$SM=z^{d+1}H^2$，恰为 $M$ 中 $z^d$ 项系数为零的子空间。由于单项式构成 $H^2$ 的规范正交基，故 $M=\mathbb Cz^d\oplus z^{d+1}H^2$，相应游荡空间为 $\mathbb Cz^d$。Beurling 生成元为游荡空间的单位向量，故形如 $c z^d$ 且 $|c|=1$。首个非零 Taylor 系数为正实数的要求唯一确定 $c=1$。当 $d=0$ 时，生成元为一，游荡空间为常函数子空间。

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
括号内向量属于 $z^2H^2$；对于任意 $p$，函数 $p f$ 也属于该空间。由勾股等式，$\|h-pf\|_2^2$ 不小于 $|h(0)|^2+|h'(0)|^2$。反之，括号内的向量可由 $p f$ 作任意精度的范数逼近，因为 $[f]=z^2H^2$，故所求误差下确界等于上述平方和的平方根。该下确界未必由某个有限阶多项式取到。

</div>

## 第二十五章

[返回章末习题](25_hardy_model_spaces_and_finite_blaschke_compressions.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $K_B$ 由前三个单项式张成，于是点值核是 $k_w$ 的前三项：
$$
k_w^B(z)=1+\bar w z+\bar w^2 z^2,\qquad
\|k_w^B\|_2^2=1+|w|^2+|w|^4.
$$
压缩移位依次将 $1$ 映为 $z$，将 $z$ 映为 $z^2$，将 $z^2$ 映为零（因为 $z^3$ 正交于该空间）。以各基向量的像的坐标为矩阵的列，得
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
由 $\|k_{1/2}\|_2^2=(1-1/4)^{-1}=4/3$ 且乘 $z$ 等距，可知第二向量的范数为一；它的常数项为零，故与第一向量正交。两个特征向量可取 $k_0=1$ 与 $k_{1/2}=(1-z/2)^{-1}$，它们属于 $K_B$，因为相应的再生核所对应的点均为 $B$ 的零点。由后移公式，特征值分别为 $0$ 与 $1/2$。由于 $\langle k_0,k_{1/2}\rangle=k_0(1/2)=1$，这两个特征向量不正交；这与上述正交规范基的存在不矛盾，因为正交规范基不要求由特征向量组成。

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
这个非零核属于 $K_{S_t}$。另一方面，由 $S_t$ 的指数表示知其在圆盘内无零点。有限积的次数为零蕴含其模型空间为零，这依赖于内函数为有限 Blaschke 积的假设；单原子奇异内函数虽无盘内零点，却不是模一常数。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** $0$ 为单根，$a$ 为二重根，且 $a\ne0$。对于 $T_B^*$，在 $0$ 对应的广义特征空间取长度一的链 $(1)$，后移将其映为零；在 $\bar a$ 处取长度二的有序链
$$
\left(\frac1{1-\bar a z},\ \frac{z}{(1-\bar a z)^2}\right).
$$
减去 $\bar a I$ 后，第二项映为第一项，第一项映为零。由于各项分别表示在 $a$ 处的点值或一阶导数泛函，而这些泛函在 $BH^2$ 上均为零，故它们属于 $K_B$。两条链对应不同特征值，合起来线性独立；其总长度等于 $\dim K_B=3$，故给出完整的 Jordan 块分解。取伴随得 $T_B$ 的特征值共轭且块大小不变，故其特征多项式为 $\lambda(\lambda-a)^2$。幂零块长度为一、$a$ 对应块长度为二，最小多项式必须被 $\lambda$ 及 $(\lambda-a)^2$ 整除；两因子互素，且其乘积确为零化多项式，因此最小多项式同样为 $\lambda(\lambda-a)^2$。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**习题 26.1 解。** 两个点和值的第一个已为零，因此 $P=\begin{pmatrix}1&1\\1&5/4\end{pmatrix}$，消去首主元得到 $5/4-1=1/4>0$。约简读数是 $g(1/2)=(1/4)/(1/2)=1/2$；选 $g\equiv1/2$，还原即 $f(z)=z/2$。两处原始数值都由代入得到，而且盘内模的上确界为 $1/2\le1$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**习题 26.2 解。** 若 $f(0)=0$，由 Schwarz 引理知 $|f(1/3)|\le1/3$，故不能取值 $1/2$。相应的 $P=\begin{pmatrix}1&1\\1&27/32\end{pmatrix}$，其二阶行列式为 $27/32-1=-5/32<0$，因此由矩阵判据也知不存在解。两种证明分别通过函数性质及矩阵条件给出同一不可解性结论。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**习题 26.3 解。** 用 $a=1/2,b=1/3$，第二点 $0$ 变为 $u=-1/2$，第二值 $0$ 变为 $v=-1/3$，所以约简读数是 $g(-1/2)=2/3$。选 $g\equiv2/3$，式（26.3）给
$$
f(z)=\frac{1/3+(2/3)(z-1/2)/(1-z/2)}
           {1+(2/9)(z-1/2)/(1-z/2)}
=\frac{9z}{16-5z}.
$$
代入 $z=0$ 得零，代入 $z=1/2$ 得 $(9/2)/(27/2)=1/3$。由还原公式可知该函数将圆盘映入圆盘，故满足 Schur 条件。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**习题 26.4 解。** 在任一内点取模一会由最大模原理迫使 Schur 函数恒等于这个模一常数，所以第二处无论多近都不能取零。矩阵中也可见，第一对角是零、第二列的第一项却为 $(1-z_1\bar z_2)^{-1}\ne0$，违背半正定要求。若所有目标都改为 $i$，所有分子皆为零，矩阵是零，唯一解为 $f\equiv i$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**习题 26.5 解。** 消去首个插值条件后，约简数据为 $(1/2,-1/2)\mapsto(1/4,-1/4)$，故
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

**习题 27.2 解。** 此时 $D=cI$，$K^{-1/2}DKD^*K^{-1/2}=|c|^2I$，故 $\gamma_*=|c|$。临界矩阵 $\gamma_*^2K-|c|^2K$ 为零，次数为零；唯一最优解是 $f\equiv c$。节点数仅给出矩阵可能具有的最大秩，相同的常数数据并不需要非平凡 Blaschke 因子。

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

**习题 27.5 解。** $z/2$ 满足插值条件，范数为 $1/2<1$；$z^2$ 也满足条件，且为次数二、范数一的有限积。第 26.1 题的矩阵行列式为 $1/4>0$，故矩阵秩为二，任何有限积插值的次数至少为二；$z^2$ 达到此下界。另一方面，由练习 27.1 知任意有界插值函数的最小范数为 $1/2$，唯一达到下界的函数 $z/2$ 不是具有单位圆周模的有限 Blaschke 积。前一问题在所有有界全纯插值函数中极小化范数，后一问题则在有限 Blaschke 积类中极小化次数。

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
当 $p\uparrow1$ 时，$m\uparrow1$，且在任意 $|z|\le r<1$ 上分母模始终至少为 $1-r$，故 $B$ 局部一致收敛于 $z$。对 $p<1$，有两个零点（$m=0$ 时为二重根）；取极限时零点 $-m$ 趋于边界点 $-1$，极限式中的因子 $z+1$ 与 $1+z$ 相消。在测度表述中，此过程表现为 $-1$ 处原子质量趋于零，因此次数在此极限中减少。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**练习 28.5 解。** 在 $1$ 的径向极限上 $S_t(r)=\exp(-t(1+r)/(1-r))\to0$，因而 $H_1(r)\to1$，式（28.2）给质量零。在 $-1$，$S_t(-1)=1$，由 $S_t'(z)/S_t(z)=-2t/(1-z)^2$ 得 $D_{S_t}(-1)=t/2$。用延拓点的原子公式知 $\mu_1(\{-1\})=2/t$。在原点 $S_t(0)=e^{-t}$，总质量 $(1+e^{-t})/(1-e^{-t})$。

对 $0<\theta<2\pi$，$(1+e^{i\theta})/(1-e^{i\theta})=i\cot(\theta/2)$，故 $S_t(e^{i\theta})=1$ 当且仅当 $t\cot(\theta/2)=2\pi k$、$k\in\mathbb Z$。该方程对每个整数恰有一个解；在每个解 $\zeta$ 处，$D_{S_t}(\zeta)=2t/|1-\zeta|^2>0$，原子质量为 $|1-\zeta|^2/(2t)$。其余非 $1$ 点处的延拓函数 $H_1$ 有界，故不为原子；点 $1$ 已单独检验。尽管 $S_t$ 没有盘内零点，其 Clark 测度却具有无穷多个边界原子。这是因为该函数不能在点 $1$ 处全纯延拓，有限积情形的整周辐角计数不再适用。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**练习 29.1 解。** 取 $\zeta_j=e^{i(\theta+2\pi j)/n}$、$0\le j<n$。由 $f(z)=\sum_{k=0}^{n-1}c_kz^k$ 到 $\sqrt{w_j}f(\zeta_j)$ 的线性变换矩阵为 $F_{jk}=\zeta_j^k/\sqrt n$。第 $k,\ell$ 两列的内积为 $\frac1n\sum_j\zeta_j^{k-\ell}$，当 $k=\ell$ 时为一，否则为零，故方阵 $F$ 为酉矩阵。以基向量的像的坐标为列，$U_\alpha$ 在单项式基下的矩阵在主对角线下方的第一条副对角线上为一，右上角为 $\alpha$，其余元素为零（$n=1$ 时为一阶矩阵 $[\alpha]$）。每个基向量经过 $n$ 次循环移位恰好发生一次带单位相位因子的循环返回，故 $U_\alpha^n=\alpha I$。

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
这与利用式（29.1）由节点处的函数值直接求得的范数平方一致。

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

**30.1** 若 $a\ne0$，包含 $a$ 的盒必须含其角方向，且弧长至少为 $\delta=1-|a|$；以该方向为弧心可以选取长度恰为 $\delta$ 的弧，故 $[\mu]_{\mathrm C}=w/\delta$。若 $a=0$，只有整圆对应的盒包含它，此时所得常数为 $w$，仍符合上述公式。由点值泛函的范数 $\|f\mapsto f(a)\|=(1-|a|^2)^{-1/2}$ 得 $\|J_\mu\|^2=w/(1-|a|^2)=[\mu]_{\mathrm C}/(1+|a|)$。以上均为精确值。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 若 $I$ 包含方向 $1$ 且 $\ell=m(I)$，盒中沿半径的范围为 $1-\ell\le r<1$（原点的单点不改变质量），所以
$$
 \mu(S(I))=\int_{1-\ell}^1(1-r)^\beta\,dr
           =\ell^{\beta+1}/(\beta+1).
$$
不含方向 $1$ 的真弧所对应的盒质量为零。盒质量与弧长之比为 $\ell^\beta/(\beta+1)$，且任意小的 $\ell$ 均可取含该方向的弧。于是当 $\beta\ge0$ 时有界，最大比值在整圆处达到；当 $-1<\beta<0$ 时该比值无界，故不是 Carleson 测度。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 总质量 $\sum_{j\ge1}j^{-2}$ 有限。但以 $1$ 为弧心、弧长 $\ell_j=2^{-j}$ 的盒包含 $z_j$，盒比至少 $2^j/j^2$，随 $j$ 增大无界。第二十章已经证明 $f(z)=(1-z)^{-1/4}\in H^2$，而 $|f(z_j)|^2=2^{j/2}$；所以 $\int|f|^2\,d\mu=\sum_j2^{j/2}/j^2$，其项甚至不趋零。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 对非零高值点 $z$，记 $\delta=1-|z|$。所选短弧上的 $\zeta$ 满足 $|z-\zeta|\le(1+\pi\kappa)\delta<A\delta$，故属于新的圆周上水平集。若该集合不是整圆，设所选弧包含于连通分量 $I$，则 $m(I)\ge\kappa\delta$。将各分量以弧心为中心扩张至原长的 $\kappa^{-1}$ 倍，若所得长度超过整圆，则取整圆；新盒同时包含原角方向与高度 $\delta$，因而包含相应的盘内高值点。扩张后的弧可相互重叠，因为此处仅需对并集质量作上界估计，且其长度总和不超过 $\kappa^{-1}m(E_s)$。若原点为高值点，则由 $1<A$ 知所有圆周方向均为高值方向，此时取整圆。故 $\mu(\{|f|>s\})\le[\mu]_{\mathrm C}\kappa^{-1}m(E_s)$。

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

**31.1** 记 $\delta=1-\rho$。含方向 $1$ 的弧所对应的盒质量为 $\min(\ell,\delta)^{\beta+1}/(\beta+1)$。当 $\ell\le\delta$ 时，除以 $\ell$ 得 $\ell^\beta/(\beta+1)$，此量随 $\ell$ 单调不减；当 $\ell\ge\delta$ 时，所得比值为 $\delta^{\beta+1}/((\beta+1)\ell)$，随 $\ell$ 单调不增。因此 $[\mu_\rho]_{\mathrm C}=\delta^\beta/(\beta+1)$。由上一章的定量嵌入判据，尾部嵌入算子的平方范数与此量同阶；完整嵌入恰在 $\beta>0$ 时紧。当 $\beta=0$ 时，尾部测度的总质量虽然趋零，盒质量与弧长之比的上确界却不趋零。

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
所以盒比与 $\ell^{\gamma-1}$ 同阶，比较常数仅依赖于 $\gamma$。整圆的质量有限，其余方向的盒不会增大该比值。因此 $\gamma\ge1$ 时嵌入有界，$\gamma>1$ 时紧；$0<\gamma<1$ 时无界。删除有限个原子后，充分小的盒仍包含与原测度相同的尾部点列，在 $\gamma=1$ 的临界情形下比值不变，故所得嵌入仍不紧。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 对实数 $a\in(0,1)$，
$$
 \int_0^1|k_a(r)|^2\,dr
 =(1-a^2)\int_0^1\frac{dr}{(1-ar)^2}
 =\frac{1-a^2}{a}\left(\frac1{1-a}-1\right)=1+a .
$$
其极限为二。另一方面，$\int_0^1 r^{2n}\,dr=1/(2n+1)\to0$。这两类输入的 $H^2$ 范数均为一，且均弱收敛到零，但只有此处的归一化核族给出了边界尾部嵌入不紧的证据。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 映射 $U$ 将同一函数的等价类分别映为 $L^2(\mu)$ 和 $L^2(\nu)$ 中的等价类。由范数平方相加可知其为具有闭像的等距算子，且伴随算子 $U^*$ 满足 $U^*U=I$。对任意有界算子 $T$，若其目标空间为 $L^2(\mu+\nu)$，则通过左乘 $U$ 或利用 $U^*$ 将大目标空间中的紧算子拉回，可得 $\|UT\|_{\mathrm{ess}}=\|T\|_{\mathrm{ess}}$。又 $UJ_{\mu+\nu}=(J_\mu,J_\nu)$，第二分量 $J_\nu$ 为紧算子，所以该有序对与 $(J_\mu,0)$ 之差为紧算子。最后，通过到第一坐标的嵌入及第一坐标投影，分别得到 $\|(J_\mu,0)\|_{\mathrm{ess}}$ 的上界和下界，二者均为 $\|J_\mu\|_{\mathrm{ess}}$，从而得到所求等式。

</div>

## 第三十二章　Bergman 投影的内部指数

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 展开 $(1-z\bar w)^{-2}=\sum_{n\ge0}(n+1)z^n\bar w^n$。由角积分的正交性，只有满足 $a=b+n$ 的项保留；若 $a<b$，不存在满足条件的非负整数 $n$，投影为零。否则令 $n=a-b$，余下的径向积分为 $\int |w|^{2a}\,\mathrm dA=1/(a+1)$，因此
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
当 $r=0$ 时，被积函数为一，故其积分值为一，也等于 $r\to0$ 时的极限。当趋于边界时，$r^{-2}\to1$，故与 $\log(1/(1-r^2))$ 的比值趋于一。因此该绝对值核不具有无权的一致行积分上界。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 记 $M(t)=(2\pi)^{-1}\int_0^{2\pi}|f(te^{i\theta})|^p\,\mathrm d\theta$。因为 $|f|^p$ 次调和，同心圆的均值 $M$ 不减。由极坐标，
$$
 \|f(r\,\cdot)\|_p^p=\int_0^1 2tM(rt)\,\mathrm dt
     \le\int_0^1 2tM(t)\,\mathrm dt=\|f\|_p^p.
$$
取 $p$ 次根即得所求范数不等式。此估计与径向压缩在 $L^p$ 中的收敛性相容。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 若 $f(z)=\sum a_nz^n$，则固定半径作角积分后，面积积分满足 $\int f(w)\bar w\,\mathrm dA=a_1\int|w|^2\,\mathrm dA=a_1/2$。故 $g(w)=2w$ 给出 $\ell(f)=a_1=f'(0)$。$g$ 全纯且有界，因此属于任意有限指数的 $A^q$。若另一个代表确定相同泛函，则二者之差与每个单项式的配对均为零，其 Taylor 系数全部为零，故表示唯一。

</div>

## 第三十三章　Bergman 投影的 Bloch 端点

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 由积分的三角不等式得 $|Pf(z)|\le\int|K(z,w)|\,\mathrm dA$。取 $f_z(w)=\overline{K(z,w)}/|K(z,w)|$，此时核与输入的乘积处处为非负实数，故达到等号；由径向积分公式得 (33.1)。有界算子要求对全部输入和全部内点存在统一估计，因此令 $z$ 逐渐趋于边界，并分别选取对应的输入，即可证明不存在一致上界，而无需同一个固定的取等输入。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** $g'(z)=1/(1-z)$，且 $(1-|z|^2)/|1-z|\le1+|z|<2$。令 $z=r$ 沿正半径趋近一，恰得到 $1+r\to2$，故 $b(g)=2$。一个原像是
$$
 (1-|w|^2)\left(-2\log(1-w)+\frac{w}{1-w}\right).
$$
由边界距离与对数增长的乘积有界可知第一项有界，由加权导数估计可知第二项有界；由 (33.3) 得其投影恰为 $g$。所以确实存在一个固定的有界输入，使所得投影函数在整个单位圆盘上无界。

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

**33.4** 由于 $g(rz)=r^nz^n$，角积分给出 $\ell_g(f)=\lim_{r\uparrow1}r^n a_n/(n+1)=a_n/(n+1)$。若改为取 $f$ 为各单项式，表示函数为一般的 $g(z)=\sum b_m z^m$，相同的角积分给出 $\ell_g(z^n)=\overline{b_n}/(n+1)$。因此，若两个代表在所有单项式上的配对一致，则其 Taylor 系数逐项相同。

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

**解 34.2。** 能量级数为 $\sum_{n\ge2}1/[n\log^2(n+1)]$，由 $\int_2^\infty \mathrm dx/(x\log^2 x)<\infty$ 可知其收敛。实半径上的各项非负且随 $r$ 单调增加；在 $r\uparrow1$ 时，任意有限部分和趋向相应的系数和。由于 $\sum_{n\ge2}1/[n\log(n+1)]$ 与发散级数 $\sum1/(n\log n)$ 同阶，对于任意给定上界，先选取充分长的有限和，再令 $r$ 充分接近一，所得值即可超过该上界。因此这是 $\mathcal D$ 中的一个无界函数。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 写 $\zeta=e^{i(\theta+\tau)}$、$\eta=e^{i\theta}$。对 $\theta$ 应用 Parseval 恒等式，$-2$ 与 $3$ 两个频率的交叉项为零，常数项 $b$ 相消。再除以 $|e^{i\tau}-1|^2$ 并积分；负频率利用 $|e^{-2i\tau}-1|=|e^{2i\tau}-1|$，得到 $2|a|^2+3|c|^2$。因此相应的 $|n|$ 权重由成对差分产生，而与 $n$ 的符号无关。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 常数系数相同，故
$$
 \|f_r-f\|_{\mathcal D}^2=\sum_{n\ge1}n|a_n|^2|r^n-1|^2 .
$$
各项均趋于零，并被可和序列 $n|a_n|^2$ 控制。由控制收敛定理知能量趋零；对 $f_r-f$ 应用 Douglas 恒等式，可知边界迹之差的成对积分等于相应能量。此处不要求 $F$ 具有圆周上的连续代表。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 记 $\widetilde C_\varphi f=f\circ\varphi-f(\varphi(0))$。将其与 $\widetilde C_{\varphi^{-1}}$ 复合，先得到 $f-f(\varphi(0))$，再减去该函数在零点的值，于是还原 $f-f(0)=f$；反向同理。全范数上取 $f(z)=z$，原范数平方为一，由 (34.6) 新函数 $\varphi$ 的能量仍为一，但全范数平方为 $1+|\varphi(0)|^2>1$，不等距。

</div>

## 第三十五章　复合算子与二次面积判据

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 正交规范基为 $e_0=1$ 与 $e_n=z^n/\sqrt n$（$n\ge1$）。有 $C_\varphi e_n=r^n e_n$，包括 $r^0=1$。保留至第 $N$ 次基向量的有限秩截断，其误差范数等于 $\sup_{n>N}r^n=r^{N+1}$，并由 $e_{N+1}$ 达到，因而该算子为紧算子。相应计数测度仅支撑在半径 $r$ 以下的区域，由小盒判据亦可验证紧性。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 除 $w=0$ 外，有 $n_\varphi(w)=m$，且 $\varphi(0)=0$。由 (35.1) 得 $\|C_\varphi f\|^2=|f(0)|^2+m\mathcal E(f)$，故算子范数为 $\sqrt m$，由任一零常数项的非零函数达到。从系数表示看，$e_n$ 映为 $z^{mn}/\sqrt n=\sqrt m\,e_{mn}$，这些像两两正交且范数恒为 $\sqrt m$；故有界基序列的像没有范数收敛子列，算子不紧，其中也包括 $m=1$ 的恒等算子。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 像盘满足 $|w-1/2|^2<1/4$，即 $r^2-r\cos\theta<0$，在 $r>0$ 时就是 $r<\cos\theta$。取小弧长参数 $0<h<1/4$，看 $|\theta|\le h/2$ 且 $1-h\le r\le1-h/2$ 的子片。它位于以一为中心的归一长度 $h$ 的边箱，且 $\cos\theta\ge1-h^2/8>1-h/2$，所以全在像盘里。其归一面积至少 $(1-h)h^2/(2\pi)\ge 3h^2/(8\pi)$。边箱比不趋零，因此 $C_\varphi$ 不紧。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 写 $t=1-x\in(0,1/2)$，则 $|w|^2<(1-t)^2+t^4\le1-t$（因为 $t+t^3<1$），故 $1-|w|\ge t/2>0$。每个竖直截面均为关于实轴对称的区间，将 $y$ 连续变形至零即可使该域形变收缩到相应的实区间，因而该域单连通。实点 $1-t$ 可在趋于 $t=0$ 时任意接近圆周。但是，边箱内的条件 $1-|w|\le h$ 蕴含 $t\le2h$，由截面宽度 $2t^2$ 得交集的归一化面积至多为 $16h^3/(3\pi)$，且此估计与弧的方位无关。除以 $h^2$ 后趋于零，故相应复合算子紧。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 圆弧角宽为 $2\pi h$，从归一极坐标得到
$$
 \mu(S(I))=2h\int_{1-h}^1 (1-r)^\beta r\,\mathrm dr
          =2h^{\beta+2}\left(\frac1{\beta+1}-\frac{h}{\beta+2}\right).
$$
因此盒质量的归一化比值与 $h^\beta$ 同阶。$\beta>-1$ 保证测度有限；在此范围内，$\beta\ge0$ 时嵌入有界，而仅 $\beta>0$ 时紧。当 $\beta=0$ 时，嵌入保持原面积范数；由于空间为无穷维，其单位球不相对紧。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 两个像相等当且仅当 $(w_1-w_2)(1-c/(w_1w_2))=0$。当 $|c|\le1$ 时，第二因子在圆外不为零。当 $|c|>1$ 时，可取 $w_1$ 为介于 $1$ 与 $|c|$ 之间的正实数，且避开 $w_1^2=c$，再取 $w_2=c/w_1$，即得两个不同的圆外原像。因此在单叶情形，(36.2) 仅含 $b_1=c$，面积为 $\pi(R^2-|c|^2R^{-2})$，其极限为 $\pi(1-|c|^2)$。若 $|c|=1$，单位圆周的像为经过旋转的线段，而 $R>1$ 对应的面积仍严格为正。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 由平方根级数，
$$
 h(z)=z\left[1+\tfrac12 a_2z^2+
     \left(\tfrac12a_3-\tfrac18a_2^2\right)z^4+O(z^6)\right].
$$
代入 $z=1/w$ 后取倒数，得到 $b_1=-a_2/2$、$b_2=0$、$b_3=3a_2^2/8-a_3/2$。在 (36.1) 中仅保留 $n=1,3$ 的项，即得所求不等式。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 直接令 $G(w)=1/f(1/w)=w-a_3w^{-1}+O(w^{-3})$；因 $f$ 单叶且只在原点为零，$G$ 也单叶，故面积定理给 $|a_3|^2\le1$。对 $f(z)=z/(1-z^2)$，两个像相等推出 $(z_1-z_2)(1+z_1z_2)=0$，盘内第二因子不为零。它的 $a_3=1$，所以达到界。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 反解为 $z=w/(1+aw)$。因此像域由 $|w|<|1+aw|$ 描述；整理为 $(1-a^2)|w|^2-2a\operatorname{Re}w<1$，即中心为 $a/(1-a^2)$、半径为 $1/(1-a^2)$ 的圆盘。零到边界的距离为 $(1-a)/(1-a^2)=1/(1+a)$，在 $1/2$ 和 $1$ 之间，而 $|f'(0)|=1$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 两个归一化函数的二阶系数分别为 $a_2$ 与 $a_2+1/v$，其模均不超过 $2$。两系数之差的模为 $4$，故三角不等式必须取等；两个系数的模均恰为 $2$，且互为相反数。于是 $a_2=-1/(2v)$，由推论 36.2 知 $f=K_\lambda$，其中 $\lambda=a_2/2=-1/(4v)$。此时 $v=-1/(4\lambda)$ 恰为相应旋转裂缝的端点。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** $K(r)=r/(1-r)^2$，$K(-r)=-r/(1+r)^2$。由 $K'(z)=(1+z)/(1-z)^3$ 可知，两处导数的值分别为 $(1+r)/(1-r)^3$ 与 $(1-r)/(1+r)^3$，均为正实数。因此同一函数在正实半轴上同时达到两个上界，在负实半轴上同时达到两个下界。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 右端表达式的对数导数为 $(1-n)/r+2/(1-r)$，通分后分子为一次函数，经过唯一零点由负变正，故最小值在 $r=(n-1)/(n+1)$ 处达到。代入得到
$$
 |a_n|\le\frac{(n+1)^2}{4}
       \left(\frac{n+1}{n-1}\right)^{n-1}.
$$
括号内的幂趋于 $e^2$，因此该上界的首阶渐近量为 $e^2n^2/4$。这并非单叶函数的最佳系数界。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 由 (37.2)，像域边界上各点的最小模至少为 $r/(1+r)^2$，从中心到模长更小的任意点的线段均不会与边界相交，故对应内圆盘包含于像域。对任意 $|u|<r$，上界 $|u|/(1-|u|)^2$ 严格小于 $r/(1-r)^2$。另一方面，$f(rz)/r$ 仍为归一化单叶函数，直接应用四分之一定理只得到 $f(\{|z|<r\})$ 的内半径至少为 $r/4$，严格弱于 $r/(1+r)^2$，因为 $r<1$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** $\xi=-1/2$，$r=1/2$，权因子 $|1+\overline a\xi|^2=9/16$。(37.3) 两端为 $(4/27)(9/16)=1/12$ 和 $12(9/16)=27/4$。前者由 $K_1$ 达到：分母 $|K_1'(1/2)|=12$。后者由 $K_{-1}$ 达到：其在 $1/2$ 的导数模为 $4/27$。两者在原点的导数模都为 $1$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 函数 $z/j$ 均单叶且模小于 $1$，但局部一致收敛于零函数。若规定原点处的导数为 $1$，则由 Cauchy 积分公式可知极限函数也在原点具有导数 $1$，故不为常数。任取 $u$，在连通区域 $\mathbb D\setminus\{u\}$ 上，$f_j(z)-f_j(u)$ 无零点并局部一致收敛于 $f(z)-f(u)$；后者不恒为零，由 Hurwitz 定理可知其处处非零，因此极限函数在 $u$ 之外的点不取同一像值。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** $|z+re^{i\theta}|^2=|z|^2+r^2+2r\operatorname{Re}(\overline z e^{i\theta})$，所以 $M_u=|z|^2+r^2$，且 $M'_r=2r$。$\Delta u=4$，盘内质量为 $4\pi r^2$；除以 $2\pi r$ 正是 $2r$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 在 $x>0$ 的半平面内，横向导数为 $a$；在 $x<0$ 的半平面内，横向导数为 $-b$。因此对任意测试函数分部积分得 $\int u\Delta\varphi=(a+b)\int_{\mathbb R}\varphi(0,y)\,dy$。两个开半平面中的函数分别为仿射函数，其 Laplace 算子均为零；分布测度集中在界面上，密度为两侧导数的跳跃量 $a+b$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 任取满足条件的圆盘，$u(z)$、$v(z)$ 分别不超过各自的圆周平均，而两个平均值均不超过 $\max\{u,v\}$ 的圆周平均。由此得到最大值函数的次调和性。加上 $h$ 后，由测试式及调和函数的光滑性和 Laplace 算子为零，可知 $\int h\Delta\varphi=0$，故相同的测度仍表示 $\Delta(u+h)$。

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
分母处处严格为正，因此所得函数为非负连续密度；在零点处也不产生额外的点质量。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 由 (39.2) 得平均值为 $\log\max\{r,|a|\}$。当 $r<|a|$ 时导数为零，当 $r>|a|$ 时导数为 $1/r$。源测度 $2\pi\delta_a$ 在 $r$ 超过 $|a|$ 后才落在开圆盘内部，故此后有 $\mu(D(0,r))/(2\pi r)=1/r$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 当半径小于一时，$u=0$；半径大于一时，$u=\log r$ 为调和函数。按照外域内边界的外法向应用 Green 恒等式，$\log r$ 在边界上为零，而 $\partial_\nu\log r=-1$，因此 $\int u\Delta\varphi=\int_{|z|=1}\varphi\,dS$。当 $t\le1$ 时，开圆盘内的质量为零；质量为 $2\pi$ 当且仅当 $t>1$。由于 $u(0)=0$，(39.4) 给出 $r<1$ 和 $r=1$ 时的平均值均为零；当 $r>1$ 时，平均值为 $\int_1^r dt/t=\log r$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 径向公式给 $\Delta(r^4)=12r^2+(1/r)4r^3=16r^2$，在零点也由光滑性成立。因此 $\mu(D(0,t))=\int_0^t16s^2\cdot2\pi s\,ds=8\pi t^4$，(39.4) 给 $M_u(0,r)=\frac1{2\pi}\int_0^r 8\pi t^3\,dt=r^4$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 平均为 $2\log r+\log|b|$，中心值为 $2\log|a|+\log|b|$。差即 $2\log(r/|a|)$，半径导数为 $2/r$。圆内只有重数为二的根 $a$，因此质量为 $4\pi$，和 39.3 节经零点分解所得的离散 Jensen 公式的导数一致；此处 $\log|f|$ 在 $a$ 存在对数奇点，不能直接调用要求连续的推论 39.3。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 两个势函数之差为在 $K_2\setminus K_1$ 上积分的对数势。对 $K_1$ 内任意紧含的小闭圆盘，全部 $\zeta\in K_2\setminus K_1$ 均与该小圆盘具有一致正距离。因此可以对积分求导，也可以直接应用圆周平均值性质；由每个核在子盘上调和可知所得差函数调和。局部表示的势函数可以依赖于截断圆盘的选取，但其差可由相应调和项补偿，内部的分布 Laplace 算子始终等于同一个 $\mu$。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** Poisson 延拓为 $r\overline\zeta+2r^2\zeta^2$，在圆盘坐标下即 $\overline z+2z^2$，不是全纯函数。等价地，$g$ 的 $-1$ 阶 Fourier 系数为一，而解析 $H^p$ 空间的边界函数的负频率系数必全部为零。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 展开 Cauchy 核后积分，由正交性可知仅 $k=0,2,3$ 三项匹配，得 $f(z)=1+3z^2-z^3$。在半径为 $r$ 的圆周上，非零系数分别为 $1,3r^2,-r^3$，其余为零。该函数在圆盘内的模具有一致上界五，故各有限指数的圆周平均均一致有界，属于所述各 $H^p$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 当 $r\ge1/2$，恒等式 $|1-re^{it}|^2=(1-r)^2+r|1-e^{it}|^2$ 给 $|1-re^{it}|^{-\alpha p}\le 2^{\alpha p/2}|1-e^{it}|^{-\alpha p}$；而 $|1-e^{it}|$ 在零附近与 $|t|$ 同阶。若 $\alpha p<1$，这个支配函数可积；$r<1/2$ 直接有统一上界，因此 $f\in H^p$。若 $\alpha p\ge1$，点态极限的 $p$ 次幂在零附近不可积，由 Fatou 径向积分不可能有界。给 $1<p<q$，取 $\alpha=1/q$ 即得 $H^p\setminus H^q$ 的例子。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** $U_{-a}1=(1-|a|^2)^{1/p}(1-\overline a z)^{-2/p}$，在 $z=a$ 处的值为 $(1-|a|^2)^{-1/p}$，且范数为一。直接计算其圆周边界模的 $p$ 次幂，得到 $(1-|a|^2)/|1-\overline a\zeta|^2$，即以 $a$ 为内点参数的 Poisson 核，其积分为一。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 由于 $F_r=r^2\zeta^2f_r$，其强极限为 $\zeta^2g$。乘以圆周上的单位模因子不改变边界 $L^p$ 范数，故 $\|F\|_{H^p}=\|f\|_{H^p}$，而 Fourier 系数向正频率方向移两项。若原边界函数 $g\in L^p_+$，则当且仅当 $\widehat g(0)=\widehat g(1)=0$ 时，方可取 $h=\overline\zeta^2g\in L^p_+$，因为此时向负频率方向移动两项后仍无负频率系数。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 近端利用 $|\eta-z|\ge1-|z|=\delta$ 得 $P_z(\eta)\le2/\delta$，而相应弧长为 $O_A(\delta)$，因此该部分的积分至多为相应弧平均的一个常数倍。若 $2A2^j\delta\le|\eta-\zeta|<2A2^{j+1}\delta$，由 $|\eta-z|\ge|\eta-\zeta|/2$ 得核至多为 $C_A 2^{-2j}/\delta$。将该环带包含于以 $\zeta$ 为中心、弧长为 $O_A(2^j\delta)$ 的弧中，得环带积分至多为 $C_A2^{-j}Mg(\zeta)$，故所得级数收敛。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 连续函数 $g$ 在紧圆周上一致连续。任给 $\epsilon>0$，可选统一弧半径 $r_0$，使 $\eta$ 到 $\zeta$ 的距离小于 $r_0$ 时有 $|g(\eta)-g(\zeta)|\le\epsilon$。因为 Poisson 核积分为一，近弧上的误差积分至多为 $\epsilon$。在其余点上，当 $\delta$ 充分小时，利用远端核上界 $C_A\delta/r_0^2$，得其误差至多为 $2\|g\|_\infty C_A\delta/r_0^2$，且一致趋于零。这证明了固定开口内的非切向收敛对圆周点一致成立。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 利用 $1-|z_j|=(1-|z_j|^2)/(1+|z_j|)$，所求比值为 $|w_j+1|(1+|z_j|)/2$，随 $j$ 发散。这些点的函数值都为 $e^{-1}$。径向令 $z=r$，则 $w=(1+r)/(1-r)\to+\infty$，函数值趋零。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 差函数 $f-h\in H^p$ 的边界值在半圆上几乎处处为零；该集合具有正测度，由边界唯一性知其恒为零。若仅知边界模相同，结论不成立。例如 $f\equiv1,h(z)=z$ 在圆周上的模均为一，但在盘内并不相等，故边界模不能唯一确定函数。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 当 $|\zeta|=1$ 且 $\zeta\ne1$，$(1+\zeta)/(1-\zeta)$ 是纯虚数（实部公式的分子为零），且表达式可从盘内连续延到该点，所以 $|f^*(\zeta)|=1$。原点有 $f(0)=e^{-1}$；于是 $\log|f(0)|=-1<0=\int\log|f^*|\,dm$。在点 $1$ 的非切向极限是零、对数为 $-\infty$，但这是零测度点，Lebesgue 积分不因在那里改值而变化。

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
外侧的平移和缩放不影响 Schwarzian 导数。当 $z=x$ 为实数时，$1-x^2$ 为正，因此加权绝对值恒等于六。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** $y_1=e^{\lambda z/2}$、$y_2=e^{-\lambda z/2}$ 线性无关，商是 $e^{\lambda z}$。由代入 (42.1) 或由 (42.3)，其 Schwarzian 为 $-\lambda^2/2$。任意换基是一个常数可逆矩阵，取商时变成对 $e^{\lambda z}$ 作一个分式线性变换。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 面积定理中已有 $|b_1|^2=|a_2^2-a_3|^2=1$，因而其余非负项均为零，即 $b_j=0$ 对所有 $j\ge2$ 成立。故 $1/f(1/w)=w-a_2+(a_2^2-a_3)/w$，反解可得
$$
 f(z)=\frac{z}{1-a_2z+(a_2^2-a_3)z^2}.
$$
这是等号所必需的形式；这里没有反推任意系数取到该形式就一定单叶。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 有 $h'=-x(1-x^2)^{-1/2}$、$h''=-(1-x^2)^{-3/2}$，后者恰等于 $-Vh$。在严格内区间上，$h$ 具有正的下界且 $h'$ 有界，因此 $w/h$ 连续且在端点为零。分部积分的端点项 $hh'|w/h|^2$ 恰为零，无须在 $\pm1$ 的奇性附近取极限。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 令 $M(z)=(z-z_1)/(1-\overline z_1 z)$，则 $M(z_1)=0$、$M(z_2)\ne0$。再乘单位复数 $\overline{M(z_2)}/|M(z_2)|$，即将第二点映至正实半轴。取所得自同构的逆为 $\phi$。由 $S(f\circ\phi)=(S f\circ\phi)(\phi')^2$，因为 $S\phi=0$，再利用圆盘自同构恒等式 $(1-|z|^2)|\phi'|=1-|\phi(z)|^2$，可知复合函数的加权模等于原函数在 $\phi(z)$ 处的相应加权模。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 若 $f(z_1)=f(z_2)$，则 $(5/2)(z_1-z_2)=2\pi i k$、$k\in\mathbb Z$。左侧的模严格小于五，故 $k=0$，得到 $z_1=z_2$。其 Schwarzian 常数为 $-(5/2)^2/2=-25/8$，加权范数在零点达到 $25/8>2$，却仍小于六。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 令 $\phi(x_\beta)=e^{2\pi/\beta}$，即
$$
 x_\beta=\frac{e^{2\pi/\beta}-1}{e^{2\pi/\beta}+1}=\tanh(\pi/\beta).
$$
该点属于 $(0,1)$，且 $f_\beta(x_\beta)=e^{2\pi i}=1$。当 $\beta\downarrow0$ 时，$x_\beta\uparrow1$，故这一重合原像趋于圆周，并最终离开任意固定的严格内圆盘。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 若两端均为零，乘以 $\overline w$ 并分部积分可得 $\int|w'|^2=\int q|w|^2$。由于左端为实数，对两侧取实部后右端变为 $\int a|w|^2$，虚部 $b$ 消去。由 $a\le V$ 得 $\int|w'|^2\le\int V|w|^2$，与 (43.1) 对非零 $w$ 所给出的严格不等式矛盾。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 展开 $H_\zeta(z)<c$ 得 $(1+c)|z|^2-2\Re(\bar\zeta z)+1-c<0$。配方后变成
$$
          \left|z-\frac{\zeta}{1+c}\right|^2
                 <\left(\frac{c}{1+c}\right)^2.
$$
故圆心与半径分别为 $\zeta/(1+c)$、$c/(1+c)$。圆心到原点的距离与半径之和恰为一，切点为 $\zeta$。若 $H_\zeta(z)<c$ 且 $H_\zeta(f(z))\le\alpha H_\zeta(z)$、$\alpha\le1$，则 $H_\zeta(f(z))<c$，从而得到正向不变性。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 若 $f(0)=0$，(44.2) 两侧的 $H$ 函数在原点均取值一，故由 (44.2) 得 $1\le\alpha$。若 $\alpha=1$，该处已取得等号，因此由刚性推论知 $f$ 为圆盘自同构。固定原点的自同构必为旋转：分别对映射及逆映射应用 Schwarz 引理，得到 $|f(z)|=|z|$，然后利用其等号条件。反之，旋转保持模长，因此各点处的模亏损比均等于一。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 记 $F(w)=aw+b$。由于 $\Re F(w)>0$，$f$ 是盘内自映射；并且
$$
 \frac{1-f(z)}{1-z}
 =\frac{2}{a(1+z)+(b+1)(1-z)}\longrightarrow \frac1a .
$$
沿径向取模亏损比亦得到同一极限，因此全方向下极限有限。由角导数定理可知该下极限恰为 $1/a$。将 Julia 不等式变换到半平面后，$\Re F(w)=a\Re w+\Re b$，故某点取等号当且仅当 $\Re b=0$，此时处处取等号。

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
在每个固定非切向区域内成立。若 $|z-\zeta|\le K(1-|z|)$，则有 $\Re(1-\bar\zeta z)\ge |z-\zeta|/K$。所以当 $z$ 充分接近 $\zeta$ 时，$\Re(1-\bar\eta f(z))\ge \alpha |z-\zeta|/(2K)$，且 $|\eta-f(z)|\le 2\alpha |z-\zeta|$。由恒等式
$$
 1-|f(z)|^2=2\Re(1-\bar\eta f(z))-|1-\bar\eta f(z)|^2
$$
减去的项是二阶小量，故 $1-|f(z)|\ge c|z-\zeta|$，其中 $c>0$ 依赖 $\alpha,K$。这证明 $f(z)$ 非切向趋于 $\eta$。因此对 $g$ 的角展开可以沿 $f(z)$ 使用，两个一阶比值相乘，得到
$$
 \frac{1-\bar\theta\,g(f(z))}{1-\bar\zeta z}\longrightarrow\alpha\beta .
$$
特别地，该极限沿输入的径向路径也成立，因此复合映射的全方向下极限有限；再应用 (44.3)，得到其精确角倍率为 $\alpha\beta$，非切向值为 $\theta$。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 首先将一个盘内固定点变换到原点。若另一个固定点对应 $b\ne0$，则 $|g(b)|=|b|$，故 Schwarz 引理取得等号，因而 $g(z)=\omega z$，其中 $|\omega|=1$。再由 $\omega b=b$ 可知 $\omega=1$，故原映射也是恒等映射。若原映射为自同构，则即使仅要求原点固定，也可分别对共轭映射 $g$ 及其逆 $g^{-1}$ 应用 Schwarz 引理，得到 $|g(z)|\le |z|\le |g(z)|$，故仍为旋转，不要求 $\omega=1$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 函数 $g(z)/z^m$ 在零点可去。对 $0<r<1$，它在 $|z|=r$ 上的模至多 $r^{-m}$，由最大模原理盘内也如此。让 $r\uparrow1$，得 $|g(z)|\le |z|^m$。每次应用将前一步上界再取 $m$ 次幂，归纳得 $|g^{\circ n}(z)|\le |z|^{m^n}$。$g(z)=e^{i\theta}z^m$ 在模长上逐点取等号。对固定的 $0<|z|<1$，这比 (45.1) 一般只保证的几何衰减更快；取扩展值约定 $-\log 0=+\infty$，有 $-\log|g^{\circ n}(z)|\ge m^n(-\log|z|)$。起点 $z=0$ 则一直固定。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 解 $a_r=r(1+a_r)/2$，得到 $a_r=r/(2-r)$，然后 $f(a_r)=1/(2-r)$。模亏损比是
$$
 \frac{1-1/(2-r)}{1-r/(2-r)}=\frac12 .
$$
由恒等式 $1-f(z)=(1-z)/2$ 得 $f^{\circ n}(z)=1-2^{-n}(1-z)$。因为角倍率 $\alpha=1/2$，式 (45.3) 给出固定初值对应的 $O(2^{-n})$ 上界，而实际距离 $|1-f^{\circ n}(z)|$ 恰为 $2^{-n}|1-z|$，故所得估计具有正确的指数。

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
因此该轨道非切向趋近边界点。仅由 $|w_n|\to\infty$ 不能推出这种趋近类型，此处还利用了 $\Re C>0$。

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
将上述等式累加，额外的非负项之和不超过 $\sum_{k=0}^{n-1}(w_0^2+2k)^{-1}=O(\log(n+1))$，故 $w_n^2=2n+O(\log(n+1))$。最后有 $\sqrt n(1-z_n)=2\sqrt n/(w_n+1)\to\sqrt2$。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 写 $r=|z|$、$v(r)=\log(2R)-\log(R^2-r^2)$。则 $v'(r)=2r/(R^2-r^2)$，在 $r>0$ 时
$$
 v''(r)+\frac{v'(r)}r
 =\frac{2(R^2+r^2)}{(R^2-r^2)^2}+\frac2{R^2-r^2}
 =\frac{4R^2}{(R^2-r^2)^2}=\sigma_R^2.
$$
当 $r\downarrow0$ 时，该式趋于 $4/R^2$，与光滑径向函数在原点的 Laplace 值一致。若比较的曲率上界改为 $-\kappa$（$\kappa>0$），则相应的径向比较密度为 $\sigma_R/\sqrt\kappa$，满足 $\Delta\log(\sigma_R/\sqrt\kappa)=\kappa(\sigma_R/\sqrt\kappa)^2$，故中心处的估计由 $2/R$ 变为 $2/(\sqrt\kappa R)$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 当 $0<r<1$ 时，导数界等价于 $m r^{m-1}(1-r^2)\le1-r^{2m}$。除以 $1-r^2$，右侧为 $\sum_{k=0}^{m-1} r^{2k}$。这些项的几何平均为 $r^{m-1}$，故算术平均不小于它，所求不等式成立。$r=0$ 时，$m=1$ 取等，$m>1$ 导数为零，也成立。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** 令 $\theta_i=e^{g_i}/F$，则 $\sum_i\theta_i=1$、$\theta_i>0$。利用调和性使各项 $\Delta g_i$ 为零，对 $\log F$ 求二阶导数并整理，得到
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
在趋近 $0$ 或 $1$ 时，上述下界与到相应删除点的距离的 $2v+u-2$ 次幂同阶；由于指数非正，得到正的下界。在无穷远处，$F$ 与 $r^u$ 同阶，整个下界与 $r^{4v-3u-2}$ 同阶；指数非负，故同样具有正下界。结合其余紧集上的下界，得到 $\Delta\log\rho\ge c\rho^2$，取 $\lambda=\sqrt c\,\rho$ 即可应用 (46.2)。对给定的 $u$，两个条件等价于 $(3u+2)/4\le v\le1-u/2$，存在符合条件的指数当且仅当 $u\le2/5$，其上界在 $v=4/5$ 时达到。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 令 $h=f-a$，它全纯且处处非零。$h'/h$ 为整函数，在单连通复平面上有整原函数 $g$，并可选 $g(0)$ 使 $e^{g(0)}=h(0)$。于是 $(h e^{-g})'=0$，初值为一，故 $h=e^g$；$f$ 非常值迫使 $g$ 非常值。反过来，$a+e^g$ 不取 $a$。对任意 $b\ne a$，数列 $\log(b-a)+2\pi i k$ 给 $b-a$ 的无穷多个对数。由小 Picard，$g$ 只能漏掉至多一个值，所以必取到其中某个对数，因而 $f$ 取到 $b$。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 将 $w(\tau+h)$、$w(\tau)$ 代入 (47.1)，除以 $|h|$ 后取极限，分子趋于 $|w'(\tau)|$，分母趋于 $1+|w(\tau)|^2$。沿 $C^1$ 曲线，由分割与三角不等式知端点弦距不超过各小段弦长之和。令分割细化，由弧长定义或 Riemann 和可知，这些和趋于 $\int |w'(\tau)|/(1+|w(\tau)|^2)\,d\tau$。对像曲线 $w=f(z(\tau))$，应用链式法则将积分写成 $\int f^\#(z(\tau))|z'(\tau)|\,d\tau$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 设紧集上 $|g|\le M$，则 $\chi(g,\infty)\ge c=1/\sqrt{1+M^2}>0$。由三角不等式，球面一致误差小于 $c/2$ 后，$\chi(f_j,\infty)\ge c/2$，所以 $|f_j|$ 也统一有界。于是
$$
 |f_j-g|=\chi(f_j,g)\sqrt{1+|f_j|^2}\sqrt{1+|g|^2}
$$
右边除了趋零的弦距其余因子均统一有界，给普通一致收敛。若 $g$ 可取 $\infty$，第一步的 $c>0$ 就不能在整个紧集上成立；只能改用局部的倒数坐标。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 对输出作 Möbius 变换，将三个漏值映至 $0,1,\infty$。复合函数不取 $\infty$，因而为整函数；又不取 $0,1$，由小 Picard 定理知其只能为常值，逆变换后仍为常值。恰漏掉两个值的例子为 $f(z)=1/(e^z-1)$，它在 $2\pi i\mathbb Z$ 处有极点，因而取值 $\infty$；但不取 $0$ 或 $-1$，因为取后者将迫使 $e^z=0$。对任意 $w\notin\{0,-1\}$ 的有限值，方程 $e^z=1+1/w\ne0$ 有解，故其恰漏掉所述两个值。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 指数函数从不为零，故漏掉的有限值是零。若 $w\ne0$，选一个复对数 $\ell$ 使 $e^\ell=w$，然后取
$$
                   z_k=\frac1{\ell+2\pi i k},\qquad k\in\mathbb Z
$$
（若某个分母为零则去掉该项）。这些原像彼此不同且 $|z_k|\to0$ 当 $|k|\to\infty$，又 $f(z_k)=w$，所以任意穿孔邻域中都会出现无穷次。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 令 $h(z)=z^m f(z)$，则在给定的一列圆周上，$|h|$ 一致有界。固定一个较大的圆周 $|z|=r_*<r$，在其与每个较小的圆周 $|z|=r_j$ 之间应用最大模原理，得到整个穿孔内圆盘上的一致上界，因而 $h$ 在零点具有全纯延拓。由 $f=z^{-m}h$ 可知其极点阶数至多为 $m$；若 $m=0$，则奇点可去。若在指定的一列圆周上 $|h|$ 的上界趋于零，由延拓的连续性得 $h(0)=0$，所以 $h(z)/z$ 在零点可去。由 $f=z^{-(m-1)}(h/z)$ 可知极点阶数上限降低一。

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
因此可行集合为圆心 $-\overline a b^2/d$、半径 $d-|b|^2/d$ 的闭圆盘。当 $|b|=d$ 时，该圆盘退化为单点；当超过 $d$ 时，第二个系数 $b$ 本身就不可行，故不存在可选的 $c_2$。反之，只需将满足上述条件的 $g$ 按式 (48.2) 还原即可。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 若允许的范数上界为 $M>0$，归一化为 Schur 函数后其前两项系数分别为 $2/M$ 与 $3/M$，故必须满足 $M\ge2$ 及 $3/M\le1-4/M^2$，等价于 $(M-4)(M+1)\ge0$。最小值为 $M=4$。此时归一化首项为 $1/2$，Schur 约简的首项为 $(3/4)/(1-1/4)=1$，因此唯一最优解为
$$
                       f(z)=4\,\frac{1/2+z}{1+z/2}.
$$
分式是圆盘自同构，故其上确界确为一，放大后确实取得 $4$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 此时 $T_n=e^{i\theta} S_n^{n-1}$，其作用仅将 $e_0$ 映为 $e^{i\theta}e_{n-1}$，其余基向量均映为零。因此 $T_nT_n^*$ 为到最后一个坐标的正交投影，$Q_n$ 的秩为 $n-1$。由定理知解唯一，而 $e^{i\theta}z^{n-1}$ 满足给定数据，故即为所求函数。也可直接在原点反复除以因子 $z$，由 Schwarz 引理逐次保持 Schur 条件，得到 $f=z^{n-1}g$，其中 $g(0)=e^{i\theta}$。最后由最大模原理知 $g$ 必恒等于该常数。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** $Q_2$ 两个对角元为 $3/4,1/2$，非对角元为 $-1/4$，行列式 $5/16>0$，故正定。约简得到条件 $g(0)=2/3$。分别取
$$
   g_1(z)=\frac{2/3+z}{1+(2/3)z},\qquad
   g_2(z)=2/3,\qquad
   f_i(z)=\frac{1/2+zg_i(z)}{1+zg_i(z)/2}.
$$
由于 $f_1$ 由次数一的 $g_1$ 乘以因子 $z$ 再作取值自同构而得到，故其次数为二。由于 $|zg_2(z)|=2/3$ 在圆周上成立，取值自同构将该紧子圆映至单位圆盘内部，故 $f_2$ 在圆周上不取模一值。两者的常数项均为 $1/2$，一次项系数均为 $(1-1/4)\cdot(2/3)=1/2$。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 若 $|c|<1$，在 $a$ 用 (49.3) 除掉一阶零点，剩下的值为
$$
     \gamma=g(a)=\frac{(1-|a|^2)d}{1-|c|^2}.
$$
这里利用导数公式 $\phi_c'(c)=1/(1-|c|^2)$、$\phi_a'(a)=1/(1-|a|^2)$。剩余数据的可行性恰为 $|\gamma|\le1$：由 Schur 条件得到必要性；反之，取 $g\equiv\gamma$ 并反解可知充分性。故全部允许的 $d$ 构成以零为中心、以 $(1-|c|^2)/(1-|a|^2)$ 为半径的闭圆盘。在圆盘边界上有 $|\gamma|=1$，由最大模原理必有 $g\equiv\gamma$，因而解唯一且为 $f(z)=\phi_c^{-1}(\gamma\phi_a(z))$。若 $|c|=1$，则仅可取 $f\equiv c$、$d=0$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 除以 $z$ 得 Schur 函数 $g$，其中 $g(0)=1/2$、$g(1/2)=2v$。必要条件 $|2v|\le1$ 保证下面分母 $1-v$ 非零。再用 Schwarz 引理，
$$
                  \left|\frac{2v-1/2}{1-v}\right|\le \frac12 .
$$
充分性可由 $g=\phi_{1/2}^{-1}(z h(z))$ 反向构造：令 $h(1/2)\in[-1,1]$ 取任意实常数。于是 $g(1/2)$ 的取值区间从 $\phi_{1/2}^{-1}(-1/2)=0$ 至 $\phi_{1/2}^{-1}(1/2)=4/5$，故 $v\in[0,2/5]$。两个端点分别强制 $h=-1,+1$，因此各自具有唯一解，依次为 $z(1/2-z)/(1-z/2)$ 与 $z(1/2+z)/(1+z/2)$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 在 $a$ 处连续两次除以 $\delta=\phi_a$。第一次约简所得函数仍在 $a$ 处取零，因为原函数在此处至少有二阶零点；两次约简后得到 Schur 函数 $g=f/\delta^2$。因此 $g(b)=v/\delta(b)^2$ 的模必须不超过一；反之，取此常数为尾函数即可满足条件。当不等式取等号时，最大模原理强制 $g$ 为模一常函数，故原函数唯一，且其 Blaschke 次数为二。对应矩阵经两次约简后秩各减少一，剩余一个模一指定值给出零矩阵。故原矩阵 $P$ 的秩为二，全部条件数为三。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 按 (49.2) 的编号规则取 $a_1=0,a_2=b$，考察第 $(1,0)$ 列。其对应的有限核系数由形式表达式 $K_f(z,0)=1-f(z)$ 给出，并不要求存在全局 Schur 解。于是 $P_{(1,0),(1,0)}=0$，且 $P_{(2,1),(1,0)}=-d$。若 $P\succeq0$，零对角元迫使相应整列为零；而 $d\ne0$，矛盾。等价地，由 $(1,0)$、$(2,1)$ 两个索引构成的二阶主子式为 $-|d|^2<0$。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 因
$$
              K_{z^d}(z,w)=\sum_{r=0}^{d-1}z^r\overline w^{\,r},
$$
$P=VV^*$，其中 $V$ 的各列是 $1,z,\dots,z^{d-1}$ 在给定节点处的全部指定阶数的局部系数向量。$V$ 的核对应于次数小于 $d$、且在各节点按指定重数取零的多项式，这些多项式恰好是 $\prod_i(z-a_i)^{m_i}$ 的倍数，因此核的维数为 $\max(d-N,0)$。从而 $\operatorname{rank}P=\operatorname{rank}V=\min(d,N)$，包括 $d=0$ 的空和情形。当 $d<N$ 时，矩阵奇异且唯一解为原函数 $z^d$；当 $d\ge N$ 时，矩阵正定并允许自由尾函数，故解不唯一。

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

**50.2** 两个闭圆盘互不相交，其平面补集连通：连接补集中两点的路径若遇到圆盘，可在其外侧作绕行，使路径仍留在补集中。两个圆盘上的常值函数分别在互不相交的开邻域内全纯地定义为零和一，由推论 50.3 可得到统一的多项式逼近序列。若某个多项式在左闭圆盘上恒为零，由恒等定理知其在整个复平面上恒为零，故不可能在右闭圆盘上恒为一。因此一致逼近不要求存在精确匹配的多项式。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 在 $|z|\le r$ 上考虑整函数 $G(z)=zp(z)-1$。由于 $G(0)=-1$，由最大模原理得 $1\le\sup_{|z|=r}|G(z)|\le r\|p-1/z\|_K$。因此一致逼近误差不能小于 $1/r$。取零多项式时有 $\|1/z\|_K=1/r$，恰好达到该下界。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** 目标极点是 $b=0$、允许极点 $a=1/3$，故
$$
                 \frac1z=\sum_{j\ge0}
                       \frac{(-1/3)^j}{(z-1/3)^{j+1}} .
$$
在单位圆上 $|z-a|\ge1-|a|=2/3$，几何比至多 $1/2$。若 $a=1/2$，则 $|b-a|=d(a,K)=1/2$，不满足严格小于；特别是在最近点 $z=1$ 处，各项之比为 $-1$，通项为 $2(-1)^j$，并不趋于零。因此这一个几何级数甚至在该点也不收敛，不能据此证明一致收敛。从允许极点 $1/2$ 先把 $1/4$ 的核展开：移动距离 $1/4<1/2$。再用 $1/4$ 的核的幂逼近零点的核，这次距离 $1/4<3/4$。第一步得到的是在 $1/2$ 有极点的闭代数，所以幂与第二次的统一极限仍留在其中。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 以任意 $|z|\le r$ 为中心，取半径 $R-r$ 的圆，它仍在已验误差的闭圆盘内。Cauchy 导数估计给
$$
             |f^{(j)}(z)-p^{(j)}(z)|
                           \le\frac{j!\,\varepsilon}{(R-r)^j}.
$$
若直接控制边界处的导数，则可考虑误差多项式 $\varepsilon(z/R)^m$：其在原闭圆盘上的模始终不超过 $\varepsilon$，但在 $z=R$ 处的一阶导数的模为 $\varepsilon m/R$，故不存在统一的导数误差上界。这也说明通常需要缩小所考察的圆盘半径。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 将 (51.1) 平移至 $a$，再乘以常数 $c$，得到 $\bar\partial\bigl(c/[\pi(z-a)]\bigr)=c\,\delta_a$。若核为上述两类项之和，则其分布导数为 $c_1\delta_{a_1}+c_2\delta_{a_2}$。取仅在某个极点邻域内非零的测试函数，可以分别检验两个点质量。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 按 (51.4)，统一误差至多 $(2/\sqrt\pi)M\sqrt{\pi r^2}=2Mr$。若删掉以 $z$ 为中心的圆盘，在该圆心
$$
        \int_{|\zeta-z|<r}\frac{dA(\zeta)}{|z-\zeta|}
                            =\int_0^{2\pi}\int_0^r d\rho\,d\theta=2\pi r .
$$
乘以因子 $M/\pi$ 即得 $2Mr$。这里取得等号的是核的绝对积分估计，并不要求某个具体 $F$ 的复相位能够同时使三角不等式取得等号。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** 在单位圆周上，$\overline z=1/z$，因此存在精确的有理表示，且其极点位于圆盘内部。对任意多项式 $p$，函数 $G(z)=zp(z)-1$ 在整个闭圆盘的邻域内全纯，且 $G(0)=-1$。故由最大模原理得 $\sup_{|z|=1}|zp(z)-1|\ge1$；圆周上 $|z|=1$，因此该上确界恰等于 $\|p-\overline z\|$。取 $p=0$ 时误差为一，达到最佳值。有理表示允许在有界补集分支内设置极点，而多项式不允许有限极点，故两结论相容。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 该线段的平面面积为零，由定理 51.3 可得有理一致逼近。线段的平面补集连通（可以绕过端点连接其两侧），故每个有理近似又可由多项式一致逼近。若被逼近的函数为实值，将复多项式 $p$ 替换为 $q(z)=(p(z)+\overline{p(\overline z)})/2$；所得多项式具有实系数，且对实数 $x$ 有 $q(x)=\operatorname{Re}p(x)$，因此误差不增大。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 两个圆周的并集仍为零面积紧集，其补集由两个开圆盘及无界外部组成。首先利用 Hartogs–Rosenthal 定理得到有理逼近，再用 Runge 定理分别将其有限极点移至两个指定内点或移至无穷远。若禁止在某个开圆盘 $D$ 内设置极点，取该盘中心为 $a$，定义目标函数在其圆周上为 $1/(z-a)$，在另一圆周上为零，即得两圆周上的连续函数。任何符合限制的有理函数 $r$ 均在 $D$ 及其边界上全纯，因此 $(z-a)r(z)-1$ 在闭圆盘的邻域内全纯，且在中心取值 $-1$。由最大模原理知其在对应单位圆周上的误差至少为一，所以不存在满足该极点限制的一致逼近。

</div>

## 第五十二章

[返回本章](52_analytic_capacity_and_bounded_removability.md)

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 若 $f(z)=c_1/z+O(z^{-2})$，则
$$
             g(z)=\frac{a c_1}{z-b}+O(z^{-2})
                                    =\frac{a c_1}{z}+O(z^{-2}).
$$
复合保持单位模上界及无穷远归零条件，且逆变换同样保持这些条件，故容量恰乘以 $|a|$。在旋转情形下 $|a|=1$，首系数仅改变相位，因此容量不变。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 若 $K=\{z_1,z_2,\ldots\}$，对任意 $\varepsilon>0$ 取圆盘 $B(z_j,\varepsilon 2^{-j-1})$ 作为开覆盖。由紧性可选取有限子覆盖，其半径总和不超过整个级数的和 $\varepsilon/2$。由 (52.2) 得 $\gamma(K)\le\varepsilon/2$，令 $\varepsilon$ 趋于零即得。对有限集也可用同样方法指定半径。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** 由 $K\subset\overline B_R(0)$ 知容量不超过 $R$。在 $|z|>R$ 上取 $f(z)=R/z$，在 $|z|<r$ 上取 $f(z)=0$。上述两个函数分别定义在补集的不同连通分支上，其模均不超过一，且无穷远首系数为 $R$，故 $\gamma(K)=R$。当 $r=R$ 时，两个分支仍互不相交，此时补集即为圆周的补集，因此相同函数仍满足容量定义；无须要求其跨圆周作全纯延拓。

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
两式在边界上相等，$z=0$ 处的积分可由角平均直接得到零。该函数在全平面上的模至多为 $\pi R$；在外部除以 $\pi R$ 后即得 $R/z$，其无穷远首系数恰为 $R$。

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
两个平方根分别取在对应区间的补集上且在无穷远处趋于一的分支。改变两段之间的间隙会改变极值函数的具体形式，但由于总长度不变，其首系数与容量均不改变。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 中间三分 Cantor 集的第 $n$ 阶段总长度为 $(2/3)^n$，故极限集的一维长度为零、解析容量为零，因而可去。第二个构造在第 $n$ 步删去 $2^{n-1}$ 个开区间，其长度总和为 $2^{n-1}4^{-n}$。每步删除前所剩的各等长小闭区间均比 $4^{-n}$ 长，因为所剩总长度至少为 $1/2$，共有 $2^{n-1}$ 个这样的区间。因此删除的总长度为 $\sum_{n\ge1}2^{n-1}4^{-n}=1/2$，所剩长度为 $1/2$。故胖 Cantor 集的解析容量等于 $1/8$，不是有界全纯函数的可去集。它也不含正长区间，因为其有限阶段的各个连通分量长度随步数趋于零。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** 通过平移与旋转，可将任意直线映至实轴。由命题 52.1 知解析容量在此变换下不变，一维长度也不变，故容量仍为总长度的四分之一。位于同一直线上的额外三个点不改变一维长度，无论它们位于线段内还是线段外，该并集的容量均为线段长度的四分之一。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 由于 $E_j$ 递减且 $|E_1|_1<\infty$，由测度的从上连续性知 $|E_j|_1\downarrow|E|_1$。应用 (53.2)，得到容量的对应极限。若以 $[0,1]$ 为第零阶段，则第 $j$ 阶段包含 $2^j$ 个长度为 $3^{-j}$ 的闭区间，总长度为 $(2/3)^j$，故解析容量恰为 $\frac14(2/3)^j$，并趋于极限集的零容量。

</div>

## 第五十四章

[返回本章](54_entire_function_order_and_canonical_product_growth.md)

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 相邻项的绝对值比为 $|z|/((2n+2)(2n+1))\to0$，所以幂级数的收敛半径是无穷，且定义整函数。对 $|z|=r$，由绝对值三角不等式，
$$
 |C(z)|\le\sum_{n\ge0}\frac{r^n}{(2n)!}=\cosh\sqrt r .
$$
当 $z=-r$ 时，级数的每一项均为非负实数，故上界取得等号。因此 $M_C(r)=\cosh\sqrt r$，其对数在 $\sqrt r-\log2$ 与 $\sqrt r$ 之间。由增长阶的定义知所有大于 $1/2$ 的指数均满足增长界，而任何小于 $1/2$ 的指数均不能控制该下界，故 $\rho(C)=1/2$。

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
因此即使 $z=1/2$ 不在指定零点列中，零阶乘积在该点也趋于零。采用一阶指数正规化后，因子变为 $E_1(z/j)=(1-z/j)e^{z/j}$；在固定紧集上，充分远端的对数项为 $O(|z|^2/j^2)$，其级数绝对一致收敛。有限个前部因子恰在指定零点处为零，后部乘积为解析函数的指数，不取零值。因此所得正规乘积在 $z=1/2$ 处非零，且具有指定的零点集。正规化的作用是消去可能导致远端对数级数发散的第一项，而不改变零点。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 对 $n\ge1$，Cauchy 系数界给 $|c_n|\le e^{A+B r^\sigma}/r^n$。令 $r=(n/(B\sigma))^{1/\sigma}$，即得
$$
 |c_n|\le e^A\left(\frac{eB\sigma}{n}\right)^{n/\sigma}.
$$
反之，在圆周 $|z|=r$ 上，每个非常数项的模由 $K(Dr/n^\alpha)^n$ 控制。取 $N=\lceil(2Dr)^{1/\alpha}\rceil$（对充分大的 $r$）；当 $n\ge N$ 时，该上界至多为 $K2^{-n}$。对其余项，将 $t\mapsto t(\log(Dr)-\alpha\log t)$ 在 $t>0$ 上极大化。一阶导数在 $t=e^{-1}(Dr)^{1/\alpha}$ 处为零，二阶导数为 $-\alpha/t<0$，故全域最大值为 $\alpha e^{-1}(Dr)^{1/\alpha}$。因此其余至多 $N$ 项各自不超过 $K\exp(\alpha e^{-1}(Dr)^{1/\alpha})$。加上常数项与几何级数尾部，得到
$$
 M_f(r)\le |c_0|+KN\exp(\alpha e^{-1}(Dr)^{1/\alpha})+2K .
$$
取对数，并将 $\log(1+N)=O(\log(1+r))$ 吸收至增长主项中，得到 $\log^+M_f(r)\le C(1+r)^{1/\alpha}$。同一估计还说明，该系数条件本身便保证级数在每个紧集上绝对一致收敛。

</div>

## 第五十五章

[返回本章](55_hadamard_factorization_and_avoiding_zero_circles.md)

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 由无零点性，Hadamard 分解中的原点幂与正规乘积均为一，故 $f=e^L$，其中 $L$ 为多项式。若 $L$ 为常数，则 $f$ 为非零常数函数，增长阶为零。若 $L$ 的次数为 $k\ge1$，首项系数为 $a_k\ne0$，则 $\operatorname{Re}L(z)\le C(1+|z|^k)$，从而 $\rho(f)\le k$。取固定角度 $\theta$ 满足 $a_ke^{ik\theta}=|a_k|$，则在 $z=re^{i\theta}$ 上有 $\log|f(z)|=|a_k|r^k+O(r^{k-1}+1)$。根据增长阶的定义，任一小于 $k$ 的指数均不能控制此增长下界，故 $\rho(f)=k$。因此，无零点、有限且正的增长阶必为正整数。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 同零点同重数使商 $h=f/g$ 延拓为整函数且不为零。由推论 55.4，$h=e^{A z+B}$。在所给点 $z_0$ 有 $h(z_0)=1$，又
$$
 h'(z_0)=\frac{f'(z_0)g(z_0)-f(z_0)g'(z_0)}{g(z_0)^2}=0 .
$$
但 $h'=Ah$，所以 $A=0$。常数商在 $z_0$ 等于一，因此处处等于一，得 $f=g$。即使无法从 $h(z_0)=1$ 唯一确定 $B$ 的整对数分支，指数本身已确定。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** 对任意 $w\in\mathbb C$，有 $C(w^2)=\cos w$，由两边幂级数直接核对。复余弦的零点满足 $e^{2iw}=-1$；取模便有 $\operatorname{Im}w=0$，再得 $w=(k+\tfrac12)\pi$，$k\in\mathbb Z$。平方后两两正负重复，$C$ 的不同零点是 $a_j=\pi^2(j+\tfrac12)^2$、$j=0,1,\ldots$。这些零点都简单：在 $a_j$ 的一个不含原点的小圆盘内取解析平方根，导数为 $-\sin(\sqrt z)/(2\sqrt z)$，其值在 $a_j$ 非零。$C(0)=1$，第五十四章习题 54.1 又给 $C$ 的增长阶为 $1/2$。于是本章定理可取零阶正规因子，指数只为常数，并由 $z=0$ 处确定其指数值为一。因此
$$
 C(z)=\prod_{j=0}^{\infty}
       \left(1-\frac{z}{\pi^2(j+\tfrac12)^2}\right).
$$
分母倒数的绝对和有限，故乘积在任意固定紧集上一致收敛。左端是定义于整个复平面的幂级数，并不依赖全局平方根分支的选择。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 由 $\rho(f)<1$，在 Hadamard 分解中可取 $p=0$。指数多项式次数至多为零，因而指数因子为常数；正规因子又仅有有限项，且各 $E_0(z/a)$ 均为一次多项式，再乘原点幂即得非零多项式（无零点时为非零常数）。若允许增长阶等于一，则 $e^z(z-1)$ 为反例：它仅有一个简单零点，但并非多项式。最大模上界为 $e^r(r+1)$，结合正实轴的增长即可证明其阶恰为一。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 反设 $f$ 非常数。固定 $z_0\in\mathbb C$，令 $F(z)=f(z)-f(z_0)$，则 $F$ 不恒为零。由 $M_F(r)\le M_f(r)+|f(z_0)|$ 知加常数不改变所得正幂增长上界，故 $\rho(F)\le\rho(f)<1$。由周期性，$z_0+k\tau$（$k\in\mathbb Z$）均为 $F$ 的零点；因 $\tau\ne0$，诸点彼此不同。取整数 $k$ 自 $1$ 至 $\lfloor(r-|z_0|)/|\tau|\rfloor$，相应零点均在半径 $r$ 的闭圆盘内，至多一个为原点。因此非零零点计数 $n_F(r)$ 对充分大的 $r$ 至少为 $c r$，其中 $c>0$。由定理 54.1 知 $\rho(F)\ge1$，矛盾，故 $f$ 为常数。

</div>

## 第五十六章

[返回本章](56_phragmen_lindelof_sectors_and_vertical_growth.md)

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** 在 $z=re^{i\theta}$ 处，有 $|e^{z^k}|=e^{r^k\cos(k\theta)}$。两条边界满足 $\theta=\pm\pi/(2k)$，其模恒为一；在正实轴 $\theta=0$ 上模为 $e^{r^k}$，无统一上界。扇形内确有 $|f(z)|\le e^{|z|^k}$，但增长指数为 $k=\pi/\alpha$，恰达临界值。任一更小的指数均不足以控制正实轴上的增长。因此本例证明定理 56.1 的严格增长条件一般不能放宽为非严格条件。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 对 $b\in\mathbb R$，有 $|e^{ib(x+iy)}|=e^{-by}$，故在实轴上恒等于一。半径为 $r$ 的圆周上的最大模恰为 $e^{|b|r}$：选取 $y=-r$ 或 $y=r$，视 $b$ 的符号而定。所以最小非负指数型为 $|b|$（若 $b=0$，即为零）。在满足 $-by=|b||y|$ 的虚轴方向上，定理 56.3 的估计取等，故任何小于 $|b|$ 的系数均不能对两个半平面给出统一的竖直增长估计。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** 取
$$
 F(z)=\exp\bigl((1-z)\log M_0+z\log M_1\bigr).
$$
这是整函数，且 $\log M_0,\log M_1$ 都是实数。在实部为 $x$ 的直线上，模恒为 $M_0^{1-x}M_1^x$，不依赖虚部。因此它在闭条带上连续有界，两条边界上的模分别为指定的 $M_0,M_1$，内部又处处达到几何平均界。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** 若 $f$ 不恒为零，对任意 $r_0<r<r_1$ 有 $M(r)>0$；否则该圆周全为零点，由恒等定理得 $f\equiv0$。在任意 $r_0\le r_a<r_b\le r_1$ 的闭子圆环上，令
$$
 H(w)=f\!\left(\exp\bigl((1-w)\log r_a+w\log r_b\bigr)\right).
$$
对实部处于 $[0,1]$ 的 $w$，指数的模介于 $r_a$ 与 $r_b$ 之间，虚部仅影响辐角，故 $H$ 有界且连续延拓至两侧边界。应用三线定理得
$$
 M(r_a^{1-x}r_b^x)\le M(r_a)^{1-x} M(r_b)^x,\qquad 0<x<1,
$$
因为在固定实部时随 $w$ 的虚部可遍历所对应圆周上的每个点。若 $r_a=r_0$ 或 $r_b=r_1$ 且相应的边界最大模为零，上式会强迫任一内圆最大模为零，与 $f$ 不恒零矛盾；所以此时边界最大模也为正。取对数就是所求凸性。若 $f\equiv0$，则所有 $M(r)=0$，乘法形式的估计仍平凡成立；其对数恒为 $-\infty$ 而不是通常意义的实值凸函数。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** 对任意实数 $x$ 和半径 $R>0$，在圆周 $|z-x|=R$ 上有 $|\operatorname{Im}z|\le R$。由定理 56.3，模上界为 $M e^{AR}$；再由 Cauchy 导数估计，
$$
 |f^{(n)}(x)|\le n! M\,e^{AR}R^{-n}.
$$
当 $A>0$ 时，右端在 $R=n/A$ 处达到关于正半径的最小值，故得到上界 $n! M(eA/n)^n$，且与实点 $x$ 无关。若 $A=0$，由定理 56.3 得整个复平面上的统一模界 $M$，因此根据 Liouville 定理，$f$ 为常数。

</div>

## 第五十七章

[返回本章](57_paley_wiener_fourier_support_and_sampling.md)

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1** 对常频谱 $\pi/A$ 与区间示性函数之积作 Fourier 逆变换，得到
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
右端非负且只依赖虚部。取 $F=K_w/\|K_w\|_2$，其范数为一，且 $F(w)=\|K_w\|_2$，故泛函范数上界可达。当 $y\to0$ 时，$\sinh(2Ay)/y\to2A$，所以点值泛函的范数趋于 $\sqrt{A/\pi}$。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3** 实轴上的调制 $e^{ibx}$ 在 Fourier 变量上给出 $\widehat G(\xi)=\widehat F(\xi-b)$。题 57.1 已求出 $\widehat F$ 在整个 $[-A,A]$ 上为同一非零常数，故 $\widehat G$ 的本质支集恰是 $[b-A,b+A]$。这个区间包含在 $[-(A+|b|),A+|b|]$ 内，所以定理 57.2 保证指数型至多 $A+|b|$，或由乘积的指数界直接得到这一点。反过来，若有更小的非负指数型 $B<A+|b|$，定理 57.2 就强迫频谱在 $[-B,B]$ 外为零。但 $[b-A,b+A]$ 有一段正长度在该区间外，而那里频谱非零，矛盾。因此最小指数型恰为 $A+|b|$。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4** 令 $c=\pi/\Delta<A$，选 $B=(A-c)/2>0$，取
$$
 G(z)=\sin(cz)\frac{\sin(Bz)}{Bz}.
$$
第二因子在原点具有可去奇点，故 $G$ 为整函数，且其指数型至多为 $c+B<A$（第一因子为两个指数函数的线性组合，第二因子的有限频谱已知）。在实轴上第一因子有界，第二因子平方可积，故 $G$ 平方可积。由定理 57.2 知 $G\in\mathrm{PW}_A$。由于 $G'(0)=c$，该函数不恒为零。各 $k\Delta$ 处第一因子均为 $\sin(k\pi)=0$，所以其样值与零函数相同。因此增加采样间距后，不能仅凭这些样值唯一恢复一般的 $\mathrm{PW}_A$ 函数。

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
依据该定理，此级数在实轴 $L^2$ 范数、实轴一致范数和复平面任意紧集的一致范数下收敛。扩大频带仅为采用较密采样网格所对应的正交展开，原函数在新增频率区间上的实际频谱仍为零。

</div>

## 第五十八章

[返回本章](58_elliptic_lattices_and_weierstrass_differential_equation.md)

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1** 取闭基本平行四边形 $Q$。由紧性及连续性，在 $Q$ 上函数的模 $|f|$ 具有有限上界 $M$。任意复数 $z$ 均可经格平移进入 $Q$。由双周期性知 $|f(z)|\le M$，故整函数在全平面有界。Liouville 定理蕴含 $f$ 为常数。

若椭圆函数在基本胞内有且只有一个简单极点 $p$，可以平移基本胞使边界不经过它。其留数 $\operatorname{Res}_p f\ne0$，而双周期性使基本胞边界的两组反向对边积分两两抵消，故由留数定理必须有
$$
 0=\frac1{2\pi i}\int_{\partial Q}f(z)\,dz
  =\operatorname{Res}_p f\ne0.
$$
所得矛盾证明椭圆函数在基本胞中不可能仅有一个简单极点。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2** 根据定理 58.3 后面的缩放公式，
$$
 \wp_{2\Lambda}(2z)=\frac14\wp_\Lambda(z),\qquad
 g_2(2\Lambda)=\frac1{16}g_2(\Lambda),\qquad
 g_3(2\Lambda)=\frac1{64}g_3(\Lambda).
$$
第一式对变量求导时，左端另有链式法则产生的因子二，故 $\wp_{2\Lambda}'(2z)=\wp_\Lambda'(z)/8$。新格的微分方程中，导数平方项具有因子 $1/64$；立方项具有因子 $(1/4)^3=1/64$；线性项的格不变量因子与函数值因子相乘为 $(1/16)(1/4)=1/64$；常数项 $g_3$ 的因子也是 $1/64$。故四项具有相同的缩放因子。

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

**58.4** 令 $a=\wp(z)$。椭圆函数 $\wp-a$ 在基本胞内只有一个二阶极点，故其零点总数按重数计为二。由 $\wp$ 的偶性，$z$ 与 $-z$ 均为零点。若 $2z\notin\Lambda$，二者分属不同格类，且零点总重数恰为二，因此任一 $w$ 必属于其中一个格类，并且两处均为简单零点。

若 $2z\in\Lambda$ 且 $z$ 不属于格，则 $-z\equiv z$。根据 $\wp'$ 的奇性及周期性，$\wp'(z)=0$。故 $\wp-a$ 在该格类上的零点重数至少为二；由总重数恰为二知零点恰为二重，且不存在其他零点类。因此通常不同的两个原像格类在此重合，形成一个二重零点。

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
Legendre 关系在完整周期 $1,i$ 的记法下为 $i\eta_1-\eta_2=2\pi i$。代入得 $2i\eta_1=2\pi i$，故 $\eta_1=\pi$、$\eta_2=-i\pi$。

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
所求比例常数由原点处的主部比较唯一确定。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3** 第一组指定零点之和与极点之和的差为 $(1+i)/4$，不属于 $\mathbb Z+i\mathbb Z$，故不满足定理 59.3 的必要条件，不存在所求函数。第二组零点之和为 $1/4+3/4=1$，极点之和仍为零，因而二者之差属于格，所求函数存在。将第二个零点的代表改取 $-1/4$（与 $3/4$ 相差一个周期），则两组代表的和均为零。由定理可构造
$$
 f(z)=\frac{\sigma(z-1/4)\sigma(z+1/4)}{\sigma(z)^2}.
$$
该椭圆函数在指定的两个格类上各有一个简单零点，并在零格类上具有二阶极点。此处成立的条件是两组和模格相等，而非固定复数代表的和必须相等。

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
这明确表达为 $x=\wp(z)$ 的有理函数，其系数只依赖格不变量。该推导先在 $z\notin\Lambda$ 且 $\wp'(z)\ne0$ 的点成立；特殊分支值的情形则应按亚纯延拓理解，而不能直接把分母零的表达式当成普通有限数值。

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
最后一步利用微分方程 $y^2=F(x)$、$v^2=F(u)$。所得有理式的系数仅含固定点值 $u$ 和格不变量；特殊点处的等式按亚纯延拓理解。

</div>

## 第六十章

[返回本章](60_jacobi_theta_quasiperiodicity_zeros_and_poisson.md)

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1** 对 $n\ge0$，在奇级数中配对该项与编号为 $-n-1$ 的项。二者的 $(n+1/2)^2$ 相同，且 $(-1)^{-n-1}=-(-1)^n$，指数中关于 $z$ 的线性项互为相反数，故两项之和为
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
交换平移顺序时，先乘相应的负指数乘子，再乘以 $-1$，结果相同。因此乘子的相容性来自恒等式 $e^{-2\pi i}=1$。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3** 第 60.2 节用对数导数的辐角积分证明，两种 theta 函数对不含边界零点的基本胞都恰有一个零点，且按重数计。奇性给 $\vartheta(0,\tau)=0$，于是零格类已消耗该唯一零点；如果 $\vartheta_z(0,\tau)=0$，它将至少为二重零点，与总数一矛盾。因此 $\vartheta_z(0,\tau)\ne0$。同理，$\Theta$ 在 $(1+\tau)/2$ 的已验证零点占据其唯一零点类，故 $\Theta_z((1+\tau)/2,\tau)\ne0$。真正发挥作用的是围道内零点的带重数计数等式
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
当 $t=1$ 时，仅得到恒等式 $S(1)=S(1)$，不能单独据此确定其特殊值。当 $t\downarrow0$ 时，$1/t\to\infty$，又因
$$
 0\le S(1/t)-1=2\sum_{n\ge1}e^{-\pi n^2/t}
 \le2\sum_{n\ge1}e^{-\pi n/t}
 =\frac{2e^{-\pi/t}}{1-e^{-\pi/t}},
$$
该上界趋于零，故 $S(1/t)\to1$。再由变换关系得 $\lim_{t\downarrow0}\sqrt t\,S(t)=1$。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5** 对偶 theta，参数增加一使第 $n$ 项多出 $e^{\pi i n^2}=(-1)^n$，因为 $n^2-n$ 为偶整数；而把 $z$ 平移 $1/2$ 恰好也多出 $e^{\pi in}=(-1)^n$。故 $\Theta(z,\tau+1)=\Theta(z+1/2,\tau)$。对于奇 theta，每项的额外因子为
$$
 e^{\pi i(n+1/2)^2}=e^{\pi i n(n+1)}e^{\pi i/4}
                  =e^{\pi i/4},
$$
因为相邻整数之积为偶整数，所以它与 $n$ 无关，整个级数统一多出此乘子。这证明 $\vartheta(z,\tau+1)=e^{\pi i/4}\vartheta(z,\tau)$。以上两式都是直接逐项比较同一整数指标所得，不需要 Fourier 变换。周期交换把 $\tau$ 改为 $-1/\tau$，会改变高斯系数的整个尺度结构，不能同样用一个逐项相位修正得来，因此第 60.3 节的定理 60.4 使用高斯 Fourier 变换与 Poisson 求和。

</div>

## 第六十一章

[返回本章](61_theta_products_sigma_and_elliptic_fourier_expansions.md)

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1** 将 $u$ 替换为 $Qu$，第一类乘积指标由 $n$ 变为 $n+1$，第二类变为 $n-1$。由于两个无穷乘积均正规收敛，可分别提取相应首项并变换指标：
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
在乘积为零的位置，由恒等式延拓，毋须除以任何值为零的因子。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2** 由 $\vartheta(z+1)=-\vartheta(z)$，得到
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
这与第 59.2 节的两条准周期关系完全相同。若 $\eta_1\ne0$，省略 $\exp(\eta_1z^2/2)$ 后，奇 theta 在第一方向仅改变符号，不具有 sigma 所需的非恒定指数乘子。在 $\eta_1=0$ 的特殊情形，该指数因子恒为一，此时 Legendre 关系给 $\eta_2=-2\pi i$，两个准周期乘子本已一致。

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
所得值为正（$\pi>3$），与级数各项的正性一致。所求精确值由上述解析恒等式及方格的旋转对称性确定。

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
因此 zeta 的 Fourier 级数余项可由相应几何级数估计（另乘常数 $4\pi$）；从第 $N+1$ 项开始的余项绝对值总和不超过
$$
 \frac{4\pi e^{-\pi(N+1)t}}
      {(1-e^{-2\pi t})(1-e^{-\pi t})}.
$$
$\wp$ 的相应余弦级数各项另有因子 $n$（外部常数为 $8\pi^2$），故需估计 $\sum_{n>N}n e^{-\pi nt}$。这里的 Fourier 级数在指定带内一致收敛，但显式余切项或余割平方项仍在整数点处有极点，故余项估计并非整个函数在带内的统一有界估计。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5** 固定点 $1/2$ 属于避开整数的紧集。应用命题 61.5，在该点 $\csc^2(\pi/2)=1$、$\cot(\pi/2)=0$，所以
$$
 \lim_{t\to\infty}\wp_{\Lambda_{it}}(1/2)
 =-\frac{\pi^2}3+\pi^2=\frac{2\pi^2}3,
 \qquad
 \lim_{t\to\infty}\zeta_{\Lambda_{it}}(1/2)=\frac{\pi^2}6.
$$
第二个半周期 $it/2$ 当 $t\to\infty$ 时不属于任何事先固定的紧集，而命题 61.5 的一致收敛结论只适用于固定且不含整数点的紧集，故不能直接代入该移动点。可另行研究 theta 或 Fourier 级数在随参数变化的水平带内的估计，其中正弦与余弦因子的增长亦随 $t$ 变化，须与 $Q$ 的幂次衰减联合估计。

</div>

## 第六十二章

[返回本章](62_modular_lattice_equivalence_and_fundamental_domain.md)

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**62.1** 直接代入给
$$
 \gamma\tau=\frac{2i}{1+2i}
             =\frac{4+2i}{5}.
$$
其虚部为 $2/5$。另由 $\operatorname{Im}\tau=2$、$|c\tau+d|^2=|1+2i|^2=5$，代入命题 62.1 的虚部公式亦得 $2/5$，与直接有理化分母的结果一致。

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
因此由命题 62.1 知两者代表相似格，在此整数平移情形下，两个归一格实际上相同。两参数均属于基本域的竖直边界而非严格内部，所以不满足定理 62.2 的内部唯一性前提。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**62.4** 变换 $\tau\mapsto-1/\tau$ 固定 $i$，所以权变换给 $f(i)=i^k f(i)$。若 $i^k\ne1$，必有 $f(i)=0$。同理 $\tau\mapsto-1/(\tau+1)$ 固定 $\rho$，所以 $f(\rho)=(\rho+1)^k f(\rho)$，若因子不为一必为零。因为 $\rho+1=e^{\pi i/3}$，可分别计算：

- $k=4$ 时，$i^4=1$、$(\rho+1)^4=e^{4\pi i/3}\ne1$，故强制 $f(\rho)=0$，但 $f(i)$ 不由此强制为零。
- $k=6$ 时，$i^6=-1$、$(\rho+1)^6=1$，故强制 $f(i)=0$，但 $f(\rho)$ 不由此强制为零。
- $k=12$ 时，两个因子都为一，因此这两条固定点关系不强制任何一处取零。

这些条件仅确定由固定点的旋转对称性所强制的零点，不排除特定模形式具有其他零点。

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
因 $i^6=-1$，$E_6$ 的非常数项的系数符号与 $E_4$ 相反。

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
相应 Fourier 系数由各正整数的除数幂和计算，无须直接求和二维格点级数。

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
故尖点极点阶数为一，极点系数为一，常数项为七百四十四。上述计算只需判别式的前两个非零 Fourier 系数。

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
一般而言，若虚部趋于无穷，则 $|q|=e^{-2\pi\operatorname{Im}\tau}\to0$，而 Laurent 展开给出 $j(\tau)=q^{-1}+O(1)$，其中余项在小圆盘内一致有界。于是 $|j(\tau)|\ge|q|^{-1}-C\to\infty$，与 $j$ 值序列有界矛盾。故基本域内代表的虚部有界，而实部属于 $[-1/2,1/2]$、虚部至少为 $\sqrt3/2$，因此代表构成的序列具有域内收敛子列。这正是定理 63.5 满射性证明的紧性依据。

</div>

## 第六十四章

[返回本章](64_holomorphic_modular_forms_and_eisenstein_generators.md)

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**64.1** 由方程 $4a+6b=k$ 的全部非负整数解，可列出相应权空间的单项式基：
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

**64.2** 命题 62.3 的格点和变换式给出 $E_8$ 的权八变换律和上半平面全纯性，定理 63.2 的 Fourier 展开给出尖点全纯性及常数项一，故 $E_8\in M_8$。$E_4^2$ 也属于 $M_8$ 且常数项为一，而 $M_8$ 由本章的生成定理或维数递推知是一维的。故二者必相差一个常数倍；比较尖点常数项，该倍数为一，于是 $E_8=E_4^2$。同理 $M_{10}$ 为一维，$E_{10}$ 与 $E_4E_6$ 都具有权十及尖点常数项一，因此 $E_{10}=E_4E_6$。无需计算无穷多个系数；空间一维性和常数项已唯一决定两个函数。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**64.3** 解 $4a+6b=24$，得到 $(a,b)=(6,0),(3,2),(0,4)$，所以
$$
 M_{24}=\operatorname{span}\{E_4^6,E_4^3E_6^2,E_6^4\},
 \qquad\dim M_{24}=3.
$$
由尖形式的除法关系，$S_{24}=\Delta M_{12}$，而 $M_{12}$ 的一组基为 $E_4^3,E_6^2$，故 $S_{24}$ 的维数为二，可取基 $\Delta E_4^3,\Delta E_6^2$。两个模形式具有相同常数项，只能推出其差属于尖形式空间 $S_{24}$，而该空间非零，因此还需额外的系数信息才能确定二者相等。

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
具有无穷多个根，故恒为零。因此 $a=0$，$b E_4(\tau)=0$、$c E_6(\tau)=0$。由于这些等式对于任一 $\tau$ 均成立，而 $E_4,E_6$ 均不恒为零（尖点常数项为一），知 $b=c=0$。不同权的模变换因子具有不同次数，因而可通过普通多项式的系数唯一性分离不同权的关系。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**64.5** 假设 $f\in M_{24}$ 的前三个尖点系数为零，即 $f=O(q^3)$。因 $\Delta=q+O(q^2)$ 且在上半平面无零点，可以连续作三次除法，得到
$$
 \frac f\Delta\in S_{12},\qquad
 \frac f{\Delta^2}\in S_0,\qquad
 \frac f{\Delta^3}\in M_{-12}.
$$
其中 $S_0=0$，$M_{-12}$ 也为零，故 $f=0$。事实上，作两次除法后仍具有至少一阶尖点零点，而权零尖形式空间已为零，足以推出结论。

反之，取 $f_1=E_4^6$ 和 $f_2=E_4^6+\Delta^2$，二者均为权二十四模形式。因为 $\Delta^2=q^2+O(q^3)$，两个函数的常数项与一次项都相同，但二次项相差一且函数不相等。因此三个初始系数的充分条件不能无条件缩减为只比较前两个。

</div>

## 第六十五章

[返回本章](65_meromorphic_modular_functions_and_j_differential.md)

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**65.1** 由推论 65.3，$f$ 必为 $j$ 的多项式。因 $j=q^{-1}+O(1)$，若非零多项式的最高次数是 $r$，则其最高项产生非零的 $q^{-r}$ 项，所有更低次的 $j$ 幂只能产生较小的负次指数，不能消去该项。因此尖点极点阶数恰为 $r$（常数情形无极点）。至多二阶极点意味着次数不超过二，所以
$$
 f(\tau)=a j(\tau)^2+bj(\tau)+c.
$$
若尖点处全纯，则须有 $a=b=0$，因此 $f$ 为常数。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**65.2** 第一种表达式 $u^{-3}+2u^3$ 的两项指数均被三整除，所以由引理 65.1 可以下降，且明确为 $j^{-1}+2j$。第二种 $u^{-2}+u^3$ 含指数 $-2$，不被三整除。令 $\omega=e^{2\pi i/3}$，则
$$
 (\omega u)^{-2}+(\omega u)^3=\omega^{-2}u^{-2}+u^3
 \ne u^{-2}+u^3 .
$$
又 $j(\omega u)=j(u)$。若存在仅依赖 $j$ 的亚纯表达式，则上述两处的值必须相同，矛盾。因此第二种函数不能下降为 $j$ 的亚纯函数。分支点处的单值亚纯下降须满足纤维不变性，而不能仅选择一个局部反函数分支。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**65.3** 定理 65.5 给 $j$ 在 $\rho$ 的轨道上有三阶零点，且其他地方非零。因此 $1/j$ 仅在这一轨道上有三阶极点。类似地 $j-1728$ 在 $i$ 的轨道上有二阶零点，所以 $1/(j-1728)$ 仅在这一轨道上有二阶极点。另一方面，
$$
 j=q^{-1}(1+744q+O(q^2)),
$$
故 $1/j=q+O(q^2)$、$1/(j-1728)=q+O(q^2)$，两者在尖点均具有简单零点。两个函数的尖点消失阶数相同，但其有限极点分别对应不同的分支轨道及极点阶数。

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
因此负一次幂的系数为一，常数项为零。乘以 $-2\pi i$ 后所得首项为 $-2\pi i q^{-1}$，且无 $q^0$ 项，与对 $j=q^{-1}+744+196884q+O(q^2)$ 应用 $2\pi i q\, d/dq$ 所得的展开一致。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**65.5** 因 $f$ 是 $j$ 的有理函数，定理 65.2 立即给其权零、在上半平面及尖点亚纯的性质。$j$ 满射到 $\mathbb C$，所以必有某个 $\tau_0\in\mathbb H$ 满足 $j(\tau_0)=1$。根据定理 65.5，有限临界值仅为零与 $1728$，一并非临界值，故 $j'(\tau_0)\ne0$，于是分母 $j-1$ 在 $\tau_0$ 有简单零点，分子值为一，所以 $f$ 在该处具有简单极点。其所有极点恰在这一模群轨道上。

而当 $q\to0$，$1/j\to0$，故
$$
 f=\frac1{1-1/j}\longrightarrow1 .
$$
故尖点处奇点可去，延拓值为一。两个临界值轨道上的 $j$ 值分别为零和 $1728$，均不等于一。因此该有理模函数不在这些轨道上具有极点，也不产生二阶或三阶分支极点。

</div>

## 第六十六章

[返回本章](66_conformal_radius_and_green_regular_parts.md)

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**66.1** 共形半径的圆盘公式给出 $r_{\Omega}(1)=(9-1)/3=8/3$，最近边界距离为 $\delta_\Omega(1)=3-1=2$。二者比为
$$
 \frac{r_\Omega(1)}{\delta_\Omega(1)}=\frac43.
$$
该比值满足 (66.1) 的双边估计，且由于基点不是圆心，共形半径严格大于最近边界距离。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**66.2** 对 $a\in\mathbb H$，可取映到圆盘且使 $a$ 对应零的坐标 $\phi_a(z)=(z-a)/(z-\overline a)$，其模在上半平面严格小于一。故
$$
 G_{\mathbb H}(z,a)=\log\left|\frac{z-\overline a}{z-a}\right|.
$$
相加得 $G_{\mathbb H}(z,a)+\log|z-a|=\log|z-\overline a|$，当 $z\to a$ 时极限为 $\log|a-\overline a|=\log(2\operatorname{Im}a)$，因此由正规部也读出共形半径为 $2\operatorname{Im}a$。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**66.3** 令 $h=\phi_2\circ f_1$。在严格包含关系下，$h$ 不是旋转，因为旋转为满射，而 $h(\mathbb D)=\phi_2(\Omega_1)$ 为圆盘的真子集。由 Schwarz 引理的等号判据可知，$|h(\zeta)|<|\zeta|$ 对任意非零 $\zeta\in\mathbb D$ 成立。取 $\zeta=\phi_1(z)$（当 $z\ne a$ 时非零），得到 $|\phi_2(z)|<|\phi_1(z)|$。负对数严格递减，故 $G_{\Omega_2}(z,a)>G_{\Omega_1}(z,a)$。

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
此处采用曲率为负四的度量归一化；若采用曲率为负一的长度元，则长度加倍。该竖直曲线亦使两点之间的长度最小，因为任意连接两点的分段光滑曲线的速度模不小于纵坐标速度的绝对值，相应加权积分至少为上述对数差。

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
故逆映射在变化的定义域上局部一致收敛于恒等映射，标准化映射也局部一致收敛于恒等映射。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**67.2** 单位圆盘内的每个紧集均包含于所有域。任何包含原点且具有最终包含性质的域，也必包含于单位圆盘；否则其某个单点紧集将无限多次不属于偶数下标的域。因此全序列核为 $\mathbb D$，偶数子列的核同为 $\mathbb D$，奇数子列的核则为 $2\mathbb D$。标准化映射分别为 $f_{2n}(\zeta)=\zeta$ 和 $f_{2n+1}(\zeta)=2\zeta$，故两种子列的映射极限不同。全序列既不满足核收敛的子列一致性条件，也不存在标准化映射的局部一致极限。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**67.3** 交集为闭右半平面 $\{\operatorname{Re}z\ge0\}$，其内部是开右半平面，不包含原点。原点到第 $n$ 个域的边界的距离为 $1/n$，相应的半平面坐标为
$$
 f_n(\zeta)=\frac1n\left(\frac{1+\zeta}{1-\zeta}-1\right)
 =\frac{2\zeta}{n(1-\zeta)}.
$$
分式 $(1+\zeta)/(1-\zeta)$ 将圆盘双全纯映到右半平面，减一后再除以 $n$ 得题设定义域。由 $r_n=2/n>0$，可知该映射已标准化。对于任一 $s<1$，当 $|\zeta|\le s$ 时其模不超过 $2s/[n(1-s)]\to0$，故局部一致极限为常数零。此例不存在包含原点的非退化核，不能应用非退化核收敛定理获得双全纯极限。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**67.4** 参数 $c_n=1+1/n$ 递减到一，所以去掉的射线逐渐增长，域单调递减。交集是 $\mathbb C\setminus(-\infty,-1)$，其中临界端点 $-1$ 尚保留，但属于交集的边界而非内部；内部含零分支为 $K=\mathbb C\setminus(-\infty,-1]$。由 Koebe 像域计算，
$$
 f_n(\zeta)=4c_n\frac{\zeta}{(1-\zeta)^2}
 \longrightarrow 4\frac{\zeta}{(1-\zeta)^2}.
$$
上述收敛在单位圆盘紧子集上一致成立；极限映射将单位圆盘双全纯映到 $K$ 并满足标准化条件。共形半径由 $4c_n$ 收敛至四。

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
上述结论可直接从同一组标准化逆映射导出，无须对每个新的基点重新归一化 Riemann 映射。

</div>

## 第六十八章

[返回本章](68_extremal_length_and_conformal_rectangle_moduli.md)

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**68.1** 矩形水平、垂直极值长度分别为 $\lambda_{\rm h}=3/2,\lambda_{\rm v}=2/3$。二模与它们互为倒数，故 $\operatorname{Mod}_2(\Gamma_{\rm h})=2/3$、$\operatorname{Mod}_2(\Gamma_{\rm v})=3/2$。水平欧氏最短长度为三，取常数密度 $\rho=1/3$ 使每条水平连接曲线长度至少为一，而其面积为 $(1/9)\cdot3\cdot2=2/3$，达到最小值。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**68.2** 这些变换均可写为 $F(z)=a+bz$、$b\ne0$，因此为双全纯映射，由定理 68.2 得极值长度不变。也可将目标域上的密度 $\sigma$ 拉回为 $\rho(z)=|b|\sigma(a+bz)$，从而加权长度相等，且密度平方的缩放因子与面积变量替换中的 $|b|^2$ 正好抵消。宽高均乘七后，比例由 $a/b$ 变为 $7a/(7b)=a/b$，故极值长度不变。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**68.3** 设限制后的子族为 $\Gamma'$，则 $\Gamma'\subset\Gamma_{\rm h}$，由单调性
$$
 \lambda_D(\Gamma')\ge\lambda_D(\Gamma_{\rm h})=a/b.
$$
由单调性本身不能推出等号。事实上，取常数密度一，则限制后的曲线族的最短欧氏长度至少为 $2a$，因而可进一步得到
$$
 \lambda_D(\Gamma')\ge\frac{(2a)^2}{ab}=4a/b>a/b.
$$
所以即使定义域不变，仅缩小曲线族也可能使极值长度严格增加。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**68.4** 水平连接曲线族的最短欧氏长度为一。取 $\rho=2$ 后相应最短加权长度为二，加权面积为 $\int_D 2^2\,dA=4$，所以比值为 $2^2/4=1$。密度一所对应的比值亦为一，说明整体缩放长度密度不改变该比值。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**68.5** 由于映射保持标记和连接曲线族，水平极值长度在两矩形之间相同。设第二个高度为 $h$，则
$$
 \frac{10}{h}=\frac23.
$$
故 $h=15$。若不保留标记，则宽、高可能互换，所对应的连接曲线族亦会改变，因而不能直接使用同一比值等式。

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
两个极值长度互为倒数，而此处的 Dirichlet 容量等于连接曲线族极值长度的倒数，即其二模。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**69.2** 半径比为四，容量极小势为
$$
 u_*(z)=\frac{\log(|z|/2)}{\log4}.
$$
当 $|z|=4$ 时，势函数值为 $\log2/\log4=1/2$。其梯度方向为径向，模为 $1/(|z|\log4)$，故在该圆周上的梯度模为 $1/(4\log4)$。一般地，梯度模与半径成反比。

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
这些界由局部最大奇异值与最小奇异值之比控制，并不要求面积或普通曲线长度在全域中按同一因子缩放。取倒数可得对应的二模属于区间 $[1/6,2/3]$。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**69.5** 用 $s$ 表示原半径，变换后的半径为 $s^\alpha$。径向单位长度放大 $\alpha s^{\alpha-1}$；角向单位长度原为 $s\,d\theta$，变换后为 $s^\alpha\,d\theta$，故放大 $s^{\alpha-1}$。两方向正交，因此奇异值比为
$$
 K=\max(\alpha,\alpha^{-1}).
$$
该变换将环域 $1<|z|<R$ 映至环域 $1<|z|<R^\alpha$。连接曲线族的极值长度由 $\log R/(2\pi)$ 变为 $\alpha\log R/(2\pi)$。因变化因子为 $\alpha$，故当 $\alpha\ge1$ 时达到 $K$ 倍上界，当 $0<\alpha\le1$ 时达到 $1/K$ 倍下界。因此该光滑径向变换说明畸变比较的常数是最优的。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**70.1** 因为系数为实，$\overline{f(\bar z)}=z/(1-z)$。同时
$$
 \frac{z}{1-z}=\frac{z-|z|^2}{|1-z|^2},
 \qquad\operatorname{Im}f(z)=\frac{\operatorname{Im}z}{|1-z|^2}.
$$
上半圆盘内虚部为正，而实轴上虚部为零。求导得 $f'(z)=(1-z)^{-2}$，故 $f'(0)=1>0$，与引理 70.2 的结论一致。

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
所得反射延拓与原全纯表达式相同。实点处 $f'(a)=ie^{ia}$，所以 $|f'(a)|=1$，特别地导数非零。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**70.4** 选上半平面辐角，函数把角度 $\pi$ 扩张为 $3\pi/2$，因此 $\alpha=3/2$，$H=2$，$J=\alpha H=3$。导数为 $3z^{1/2}$，所以面积由极坐标积分
$$
 \int_0^\pi\int_0^\varepsilon |3r^{1/2}|^2r\,dr\,d\theta
 =3\pi\varepsilon^3.
$$
该映射单叶，因为辐角乘以 $3/2$ 后所得辐角区间长度仍小于 $2\pi$，且半径严格递增。也可直接计算像扇形的面积，其张角为 $3\pi/2$，半径为 $2\varepsilon^{3/2}$，所得结果相同。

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
其总和为 $-2$。凹角处的指数为正，两个较小内角所对应的指数为 $-3/4>-1$，故各角点处的边长积分均局部有限。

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
最后取代换 $u=\sin t$。因被积函数的绝对值关于原点对称，负外区间的积分亦为 $K(k)$，故总长度为 $2K(k)$。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**71.4** 当 $k=1/\sqrt2$ 时，余模数 $k'=k$，故宽高比 $A/B=2K(k)/K(k')=2$。连接左右边与连接上下边的极值长度分别为二和 $1/2$。正方形时二者均为一，故该模数参数不对应正方形。其原因是上述预顶点安排下，内段积分为两个相等半段积分之和，而相邻段仅对应一个完全椭圆积分。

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

**72.3** 闭圆盘的外部 $\{|w-a|>\delta\}$ 为连通无界开集，且不与给定简单闭曲线相交。由 Jordan 曲线定理，补集恰有一个无界分量，故圆盘外部包含于该无界分量内。因此有界分量不含任何闭圆盘外部的点，即得结论。此证明不要求原闭曲线为圆或凸曲线。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**72.4** 在上半单位圆盘写 $z=re^{i\theta}$，其中 $0<r<1$，$0<\theta<\pi$。平方后的模为 $r^2<1$，辐角为 $2\theta\in(0,2\pi)$，因此像恰是单位圆盘去掉非负实半径 $[0,1)$ 的域。在此域选择辐角 $(0,2\pi)$，平方根 $w\mapsto\sqrt{|w|}\,e^{i\arg(w)/2}$ 是单值全纯逆，故映射双全纯。原映射本来全纯于整个平面，当然连续延到闭上半圆盘。但实直径上的 $x,-x$ 对一切 $0<x\le1$ 均映到同一个 $x^2$，因此闭边界映射不单射；其中 $x<1$ 时的双重访问对应裂缝两侧。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**72.5** 由定理 72.4，边界逆映射是定义在紧曲线 $\partial\Omega$ 上且值域为圆周的连续映射，故一致连续。因此由 $|a_j-b_j|\to0$ 得相应边界逆像的距离趋于零。割线圆盘的边界不是 Jordan 曲线，且平方映射在同一个割线点上具有两个不同的边界原像，故不存在覆盖整个边界的一一对应的单值边界逆映射。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**73.1** 中心观察点的 Poisson 核为一，所以调和测度是圆周角度归一化：
$$
 \omega_{\mathbb D}^{0}(E)=\frac{1}{2\pi}\cdot\frac\pi3=\frac16.
$$
中心调和测度只依赖圆弧的角长度，与其在圆周上的位置无关。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**73.2** $r=1/2$，命题中的两个比较系数为 $(1-r)/(1+r)=1/3$ 和 $(1+r)/(1-r)=3$。因此
$$
 \frac1{18}\le\omega_\Omega^{w_0}(E)\le\frac12 .
$$
该估计仅依赖基点在源圆盘中的模长以及该集合的中心调和测度，不需要确定边界集的具体位置。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**73.3** 由于 $\varphi(i)=0$，圆盘 Poisson 核恒为一。对于实数 $x$，像点 $\varphi(x)$ 位于单位圆周上，且 $|\varphi'(x)|=2/(1+x^2)$，该值为角度微元与实轴长度微元之比。因此实轴上的调和测度密度为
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
两条邻边各自至顶点弧长不超过给定长度时，合计质量的首项为 $\varepsilon^2/(2\pi)$，即单条邻边质量首项的两倍。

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
因该上界小于 $1/2$，沿线段积分可进一步得到严格正的距离放大下界。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**74.2** 由 $|f(z)-b|=|a||z|$，知 $f$ 的像为以 $b$ 为中心、半径为 $|a|$ 的开圆盘。其原点处导数等于 $a$，故定理 74.3 给出的通用半径下界为 $|a|/64$，本例实际像半径为该下界的六十四倍。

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
同样的估计对任一 $r<1$ 都给出相应紧子圆盘上的统一有限上界。由 Montel 定理，该函数族正规。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**75.1** $f'(z)=nz^{n-1}$，所以 $b(f)=\sup_{0\le r<1} n r^{n-1}(1-r^2)$。若 $n=1$，最大值在 $r=0$，为一。若 $n\ge2$，内部求导得到极值方程 $(n-1)(1-r^2)-2r^2=0$，所以
$$
 r^2=\frac{n-1}{n+1},\qquad
 b(z^n)=\frac{2n}{n+1}
           \left(\frac{n-1}{n+1}\right)^{(n-1)/2}.
$$
由于两端点的函数值或极限均为零，而内部临界半径唯一，故该处取得最大值。取相应幂次项的对数求极限，知该幂次项趋于 $e^{-1}$，而前因子趋于二。因此半范数极限为 $2/e$。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**75.2** 如上一章习题计算，此函数的导数为 $2/(1-z^2)$，加权导数的上确界等于二，且 $f(0)=0$，故空间范数为二。对于所有实数 $0<r<1$，
$$
 (1-r^2)|f'(r)|=2 .
$$
令 $r\uparrow1$，上述加权导数不趋于零。因此该函数属于 $\mathcal B$，但不属于 $\mathcal B_0$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**75.3** 恒等函数的半范数为 $\sup_z(1-|z|^2)=1$。由定理 75.3，复合任一圆盘自同构不改变半范数，故 $b(f\circ\varphi_a)=1$。但 $(f\circ\varphi_a)(0)=a$，所以
$$
 \|f\circ\varphi_a\|_{\mathcal B}=|a|+1 .
$$
当 $a\ne0$ 时，该范数严格大于 $f$ 的范数一。由于原点值取决于所选自同构将原点映至何处，完整范数一般不具备半范数的自同构不变性。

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

**75.5** 反设空间可分，取可数稠密集 $\{x_j:j\ge1\}$。以其各点为中心且半径为 $c/3$ 的开球覆盖全空间。若某一开球包含分离集合内的两个不同点，由三角不等式知二者距离严格小于 $2c/3<c$，矛盾。因而每个开球至多包含该集合中的一个点，可数个开球只能覆盖其中可数个点，与该集合不可数矛盾。故原空间不可分。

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
由 $p=1+2c(t)z/(1-c(t)z)$ 在原点的 Taylor 展开，得到其一阶系数为 $2c(t)$。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**76.3** 对 $z\ne0$，轨迹不会到达零，故可以令 $v=1/w$。方程 $w'=-w-\alpha w^2$ 变为 $v'=v+\alpha$，于是 $v(t)=e^{t-s}/z+\alpha(e^{t-s}-1)$。取倒数，
$$
 \varphi_{s,t}(z)=
 \frac{e^{-(t-s)}z}{1+\alpha z(1-e^{-(t-s)})}.
$$
由于 $|\alpha z(1-e^{-(t-s)})|<1$，分母不为零。当 $z\to0$ 时，该表达式趋于零，与零初始值所对应的恒零解相同。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**76.4** 记正裂缝驱动的流为 $\varphi^+_{s,t}$。在负裂缝驱动下令 $v=-w$，则 $v$ 满足正裂缝的方程，从而 $\varphi^-_{s,t}(z)=-\varphi^+_{s,t}(-z)$。所以当 $\tau=t-s>0$，像域为
$$
 \mathbb D\setminus(-1,-r_\tau],\qquad
 r_\tau=\frac{1-\sqrt{1-e^{-\tau}}}{1+\sqrt{1-e^{-\tau}}}.
$$
相应函数为 $k_-(z)=-k(-z)=z/(1-z)^2$，其像域为 $\mathbb C\setminus(-\infty,-1/4]$。故在 $k_-$ 平面中，裂缝从负实轴上的指定点向负实轴无穷远方向延伸，与圆盘中的反射关系一致。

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
当 $s=0$ 时，所得函数的二阶系数为 $-\alpha$。驱动的一阶系数 $b_1(t)=\alpha$ 为常数，代入式（77.3）得 $a_2=-\int_0^\infty \alpha e^{-t}dt=-\alpha$，与显式解的计算一致。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**77.2** 按习题 76.2，$b_1(t)=2ce^{-\rho t}$，故
$$
 a_2=-2c\int_0^\infty e^{-(1+\rho)t}\,dt=-\frac{2c}{1+\rho}.
$$
当且仅当 $\rho=0$ 且 $|c|=1$ 时，所得模长等于 $2$。若驱动系数随时间衰减，或 $|c|<1$，其模长严格小于二。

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

**77.4** 由定理 77.2 得 $f_0(z)=z/(1+iz)^2=z-2iz^2+\cdots$，故 $a_2=-2i$。令 $k(z)=z/(1+z)^2$，则 $f_0(z)=-i\,k(iz)$。输入旋转 $iz$ 将圆盘映到自身；输出乘以 $-i$ 将 $k$ 的像域中删去的正实裂缝 $[1/4,\infty)$ 旋转至负虚轴，故相应像域为 $\mathbb C\setminus\{-iy:y\ge1/4\}$。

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
当 $x>1$ 时，密度在 $x$ 的邻域内为零，故跳跃为零，积分亦无需取主值。端点 $x=1$ 处，点的两侧密度不同，局部奇核不再相消，且 $\int_{-1}^{1-\varepsilon}(t-1)^{-1}dt=\log\varepsilon-\log2$ 不存在有限极限。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

当 $x=0$ 时，主值被积函数在 $(-1,1)$ 中除去原点后恒为 $1$，故主值等于 $2$。由于 $g(0)=0$，跳跃为零，两个边界值均为 $1/(\pi i)=-i/\pi$。因此跳跃为零仅表明两个边界值相等，并不蕴含共同的主值项为零。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

恒等式 $t^2/(t-x)=t+x+x^2/(t-x)$ 给
$$
 \operatorname{pv}\int_{-1}^1\frac{t^2}{t-x}\,dt
       =2x+x^2\log\frac{1-x}{1+x}.
$$
共同的主值项为上述结果乘以 $1/(2\pi i)$，上下两侧的边界值分别再加 $\pm x^2/2$，故两侧的差为 $x^2$。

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
故实部趋于 $1/4$，虚部趋于 $-\infty$。无论如何指定密度在原点处的单点值，均不能消除两侧密度不连续所导致的对数发散。因此，局部有界性本身不足以替代定理中的局部 Hölder 条件。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

$m_\mu(z)=c/(t_0-z)$，所以
$$
 y\operatorname{Im}m_\mu(x+iy)=\frac{c y^2}{(t_0-x)^2+y^2}.
$$
当 $x=t_0$ 时，上式恒为 $c$，其余各点的极限为零。在区间反演中，若 $t_0\in(a,b)$，则极限为 $c$；若 $t_0=a$，则极限为 $c/2$；若原子位于 $[a,b]$ 之外，则极限为零。这些结果也可由反正切公式中将 $t$ 取为 $t_0$ 直接验证。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

在虚轴上，独立积分给
$$
 \operatorname{Im}m_\mu(iy)=\frac12\int_{-1}^1\frac{y\,dt}{t^2+y^2}
                         =\arctan(1/y).
$$
故在实轴上的原点处，归一化虚部趋于 $1/2$，与该点的密度相符。对于 $[0,2]$，两个端点均无原子，且开区间中仅有 $(0,1]$ 部分的测度质量 $1/2$，所以式（79.3）的极限为 $1/2$。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

原子贡献 $2/y$，连续密度贡献 $2\arctan(1/y)$，故
$$
       \operatorname{Im}m_\mu(iy)=\frac2y+2\arctan(1/y),
       \qquad y\operatorname{Im}m_\mu(iy)\to2 .
$$
区间反演的两个端点为 $0,1$，开区间 $(0,1)$ 上的连续部分的质量为 $1$；端点原子 $2\delta_0$ 计入半权，贡献 $1$，故总极限为 $2$。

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

仅知道几乎处处的逐点极限相等不足以确定测度。例如取 $\mu=\delta_0$、$\nu=\delta_1$，两者对应的虚部在各自原子之外逐点趋于零，因而几乎处处极限相同，但测度不同。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

密度为偶函数，且 $(t-i)^{-1}=(t+i)/(1+t^2)$，因此积分中奇函数部分为零，剩余项给出

$$
C_h(i)=\frac1{2\pi}\int_{-1}^1\frac{(1-t^2)^2}{1+t^2}\,dt
      =\frac1{2\pi}\int_{-1}^1\!\left(t^2-3+\frac4{1+t^2}\right)dt
      =1-\frac8{3\pi}.
$$

当 $x=0$ 时，被积函数奇对称，故主值项为零，且 $h(0)=1$。根据 Plemelj 公式，两侧的边界值分别为 $1/2$ 和 $-1/2$。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

任一解减去 $C_h$ 后均无跳跃，连续拼合得到整函数 $Q$，其增长满足 $O(1+|z|^m)$。对 $k>m$，在以原点为中心、半径为 $R$ 的圆周上应用 Cauchy 导数估计，得 $|Q^{(k)}(0)|/k!\le C(1+R^m)/R^k\to0$，故 $Q$ 为次数至多 $m$ 的多项式。反之，任意此类多项式的加入既不改变跳跃也保持给定的增长条件。特别地，仅给定有界性时，还有一个任意常数的自由度。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

由于 $h$ 为实值，取共轭时分母变成 $t-\overline z$，而 $1/(2\pi i)$ 变号，故 $C_h(\overline z)=-\overline{C_h(z)}$。指数化得到 $X(\overline z)=1/\overline{X(z)}$。取两侧边界值，$X_-=1/\overline{X_+}$ 并且 $X_+/X_-=e^h$，所以

$$
|X_+(x)|=e^{h(x)/2},\qquad |X_-(x)|=e^{-h(x)/2}.
$$

两侧边界值的模互为倒数，因而乘法跳跃中给定的正实因子可由这两个边界模的比值实现。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

令 $F=a(1-X)$。它在无穷远趋零，连续边界值满足

$$
F_+-G F_-=a(1-G)-a(X_+-G X_-)=a(1-G).
$$

任意两个归一化解的差除以 $X$ 后无跳跃，由连续拼接与 Liouville 定理恒为零，故这就是唯一解；本题的直接构造并不需要额外假设 $h,H$ 都是 $C_c^2$ 函数。计算中真正消失的是 $X$ 的齐次跳跃，而不是假设 $X_+$ 与 $X_-$ 自身相等。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

密度 $k=H/X_+$ 紧支撑，故可在 $|z|$ 大于支撑半径时一致展开

$$
C_k(z)=-\frac1{2\pi i z}\int k(t)\,dt+O(|z|^{-2}).
$$

又因 $X(z)=1+O(1/z)$，相乘不改变 $z^{-1}$ 项的系数。故该系数为零当且仅当 $\int k=0$；反之，若其非零，则沿任一固定方向趋于无穷远时，$zF(z)$ 趋于非零常数，故不可能满足 $O(|z|^{-2})$ 衰减条件。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

纯幂的因子为 $A_+=A_-=1$，绕数为二。所以所有解是

$$
F_+(z)=z^2+az+b,\qquad F_-(z)=1+a/z+b/z^2,
$$

其中 $a,b$ 为任意复数。分子多项式的每个根均属于内外两闭域中的至少一个，故两侧边界值不能同时在各自闭域内全部非零。若仅要求在各自开域内不为零，允许边界零点，可取 $P(z)=z^2-1$，此时两个根均位于单位圆周上。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

周期对数部分是 $h(t)=a e^{it}+b e^{-it}$，所以 $A_+(z)=e^{az}$、$A_-(z)=e^{-b/z}$。它们的比值在圆上为 $\exp(az+b/z)$，再乘 $z^\kappa$ 正好为 $G$。归一化齐次解存在当且仅当 $\kappa\ge0$。存在时令 $P$ 遍历次数 $\kappa$ 的首一多项式，即得到 $F_+=e^{az}P$、$F_-=e^{-b/z}z^{-\kappa}P$。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

若 $|c|<1$，$z-c=z(1-c/z)$，后一个因子在外域有解析对数且无穷远值为一。因此绕数是一，可取 $A_+=1$、$A_-=(1-c/z)^{-1}$。全部齐次解是 $F_+=z-d$、$F_-=(1-d/z)/(1-c/z)$（$d$ 任意）。若 $|c|>1$，$z-c=-c(1-z/c)$ 在内域有解析对数，绕数为零，可取 $A_+=z-c$、$A_-=1$。这里只有 $F_+=z-c,F_-=1$ 这个归一化解。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

内侧仅含非负次数的模式。外侧函数在无穷远归一为零后，仅能含严格负次数的模式，再乘以 $z^{-1}$ 后，其最高次数降为 $-2$。故方程左侧不可能含 $z^{-1}$ 模式，而右侧该模式的系数二不为零，故无解。删去 $2z^{-1}$ 后，取 $Y_+=z$、$Y_-=-z^{-1}$ 可验证 $Y_+-z^{-1}Y_-=z+z^{-2}$；两类模式互不重合，故该解唯一。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

内侧模式为 $j\ge0$，而 $z^2Y_-$ 只可有 $j\le1$ 的模式。将模式二分给内侧、模式负二分给外侧，并在共享位置零和一留自由量，得到全部解

$$
Y_+=z^2+a+bz,\qquad Y_-=a z^{-2}+b z^{-1}-z^{-4}
\quad(a,b\in\mathbb C).
$$

两个齐次自由度分别由内侧模式 $(1,z)$ 与外侧模式 $(z^{-2},z^{-1})$ 配对形成：外侧乘以 $z^2$ 后再与相应内侧项相减，恰好相消。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

边界上 $(z-a)(\overline z-\overline a)=R^2$，所以 $S(z)=\overline a+R^2/(z-a)$。内部只有简单极点 $a$，留数 $R^2$，故 $\int_\Omega f\,dA=\pi R^2 f(a)$。对 $|z-a|>R$，将测试函数取为 $w\mapsto(z-w)^{-1}$，得到 $C_\Omega(z)=R^2/(z-a)$。Schwarz 函数的常数项不会出现在外部 Cauchy 变换，因为它不贡献留数。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

取 $f=1$ 得 $|\Omega|=\pi c$，故 $c=|\Omega|/\pi>0$。该留数必为正实数，且等于归一化面积。再取 $f(z)=z$，得到 $\int_\Omega z\,dA=\pi c a$。除以面积即得 $a$，因此该极点为面积重心的复坐标。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

无穷远处用几何级数，

$$
C_\Omega(z)=\frac{|\Omega|}{\pi z}
 +\frac{1}{\pi z^2}\int_\Omega w\,dA(w)+O(|z|^{-3}).
$$

首项系数为归一化面积，第二项系数为归一化的一次复矩。由 $Q(z)=c_1z^{-1}+(a c_1+c_2)z^{-2}+O(|z|^{-3})$，可恢复 $|\Omega|=\pi c_1$ 及 $\int_\Omega w\,dA=\pi(a c_1+c_2)$。因此二阶极部系数亦参与面积重心的确定。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

圆环是半径 $R$ 和 $r$ 的两个圆盘面积的差。在 $|z|>R$，外部变换为 $(R^2-r^2)/z$。若 $f$ 仅在圆环邻域全纯，它可能在零点有极点，例如 $f(z)=1/z$，因而 $f(0)$ 甚至没有定义。实际沿每个圆周做角平均，只会取出 Laurent 展开的常数项 $a_0$，故面积积分为 $\pi(R^2-r^2)a_0$。若 $f$ 还全纯填过内孔，这个 Laurent 系数就等于 $f(0)$；没有填孔的假设，一般不能把该系数替换为 $f(0)$。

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

当 $b\ne0$ 时，外部变换的有理表示具有非零的二阶主部系数。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

$\phi(u)-\phi(v)=(u-v)[1+b(u^2+uv+v^2)]$。选 $R>1$ 使 $3|b|R^2<1$，则方括号在 $|u|,|v|\le R$ 时不为零，给出所需单叶性。求积式只含 $k=0,2$，因为 $a_2=0$。又

$$
[w^2]\bigl(f(w+bw^3)(1+3bw^2)\bigr)=f''(0)/2+3b f(0).
$$

于是 $\int_\Omega f\,dA=\pi[(1+3|b|^2)f(0)+\overline b f''(0)/2]$。一阶导数项仅出现在 $g$ 的一次 Taylor 系数中，而共轭 Jacobian 因子不具有对应的角频率模式，故在求积式中该项消失。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

Taylor 展开中，含 $f^{(m-1)}(a_0)$ 的项为 $f^{(m-1)}(a_0)(\phi(w)-a_0)^{m-1}/(m-1)!$。因 $\phi(w)-a_0=a_1w+O(w^2)$ 且 $\phi'(w)=a_1+O(w)$，与 $\phi'(w)$ 的积首个幂次是 $w^{m-1}$，系数含因子 $a_1^m$。所以求积式中的系数是 $\pi\overline a_m a_1^m/(m-1)!$。$a_m\ne0$ 由次数保证，$a_1\ne0$ 由单叶性保证，故不可能消失。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

当 $k=0$ 时，面积矩为 $\pi(1+2|b|^2)$；当 $k=1$ 时，为 $\pi\overline b$；当 $k\ge2$ 时，$z^k$ 在原点的值及一阶导数均为零，故相应矩全为零。将这些面积矩作为 $C_\Omega(z)$ 的 $z^{-k-1}$ 系数（另除以 $\pi$），得到无穷远处展开式 $(1+2|b|^2)/z+\overline b/z^2$。该有理表示亦可由习题83.2的计算得到，并在整个外部成立。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

角变量积分给 $\langle z^n,z^m\rangle_\alpha=0$ 当 $n\ne m$；当 $n=m$，代入 $\alpha r^2=s$ 后得 $\|z^n\|_\alpha^2=n!/\alpha^n$。记 $JF(z)=F(z/\sqrt\alpha)$，换元 $z=\sqrt\alpha\,w$ 有 $dA(z)=\alpha\,dA(w)$，所以

$$
\|JF\|_1^2=\frac1\pi\int |F(z/\sqrt\alpha)|^2e^{-|z|^2}dA(z)=\|F\|_\alpha^2.
$$

逆映射为 $G\mapsto G(\sqrt\alpha\,\cdot)$，故此映射为满的线性等距映射，并保持 Hilbert 空间内积。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

系数为 $a^n/n!$，所以

$$
\|e^{az}\|_\alpha^2=\sum_{n\ge0}\frac{(|a|^2/\alpha)^n}{n!}=e^{|a|^2/\alpha}.
$$

取 $w=\overline a/\alpha$，相应再生核便为 $K_w(z)=e^{az}$；由核范数公式 $\|K_w\|_\alpha^2=e^{\alpha|w|^2}$ 亦可得到上述结果。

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

由 $u\overline v=-iab$ 得 $T_aT_{ib}=e^{i\alpha ab}T_{a+ib}$，且 $T_{ib}T_a=e^{-i\alpha ab}T_{a+ib}$。故交换关系为 $T_aT_{ib}=e^{2i\alpha ab}T_{ib}T_a$。例如取 $a=1$、$b=\pi/\alpha$，二者均非零，而交换相位为一。此时两个复合算子相对 $T_{a+ib}$ 的乘子却均为 $-1$，须区分复合乘子与交换相位。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

由 $\langle F,k_w\rangle_\alpha=e^{-\alpha|w|^2/2}F(w)$ 且右侧指数因子处处非零，知与所有归一化再生核正交意味着函数处处为零。即使仅与实轴上所有此类核正交，亦可推出 $F$ 在整个实轴上消失；因实轴在复平面内具有聚点，由全纯函数恒等定理知 $F=0$。若只要求有限多个实点评价为零，则不足以推出此结论，例如以这些点为根的非零多项式即可满足相应条件。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

合并两个 Gauss 因子，得

$$
\mathcal B h_0(z)=\pi^{-1/2}e^{-z^2/2}\int_{\mathbb R}e^{-x^2+\sqrt2xz}\,dx.
$$

对实参数 $z$，配方后平移实变量，得到积分值 $\sqrt\pi e^{z^2/2}$。等式两端关于 $z$ 均为整函数：积分的任意固定阶导数在紧集上均由 Gauss 权乘多项式给出可积支配。由恒等定理，等式对全部复参数成立，且无须移动实轴积分路径。因此 $\mathcal B h_0=1$。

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

当 $p=0$ 时，$\zeta=q/\sqrt2$，故变换结果为 $e^{qz/\sqrt2-q^2/4}$；当 $z$ 取实值时，该函数取正实值。当 $q=0$ 时，$\zeta=-ip/\sqrt2$，变换结果为 $e^{ipz/\sqrt2-p^2/4}$；当 $z$ 取实值时，其模恒为 $e^{-p^2/4}$，且当 $p\ne0$ 时，相位随 $z$ 变化。若 $p=0$，则无振荡。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

内积为 $e^{ipq/2}\int f(x)\overline{h_0(x-q)}e^{-ipx}\,dx$。固定 $q$，由 Cauchy–Schwarz 不等式知乘积函数属于 $L^1$，该乘积亦属于 $L^2$，因为 $h_0$ 有界。在采用 $e^{-ipx}$ 的 Fourier 变换归一化下，Parseval 恒等式给出

$$
\frac1{2\pi}\int_\mathbb R|\langle f,U_{q,p}h_0\rangle|^2\,dp
=\int_\mathbb R |f(x)|^2|h_0(x-q)|^2\,dx.
$$

再对 $q$ 积分，由 Tonelli 定理交换非负函数的积分次序。内层积分为 $\int |h_0(x-q)|^2\,dq=\|h_0\|_2^2=1$，故所得值为 $\|f\|_2^2$。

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

该式在固定的对数分支上成立。根据指标方程的根与系数关系，$r_1+r_2-1=-p_0$，与 86.4 所得首项一致。对归一化的两支 Frobenius 解，比较首项系数得 $C=r_2-r_1$。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

在通常形式中 $Q(z)=z^{-3}$，故 $z^2 Q(z)=z^{-1}$ 无法在零点全纯延拓，不是至多正则奇异。若 $y=z^r A$ 且 $A(0)\ne0$，把方程乘 $z^3$ 后变成 $z^3y''+y=0$。第一项除去共同的 $z^r$ 后至少有一个 $z$ 因子；第二项除去 $z^r$ 后常数项是 $A(0)\ne0$。因此无法消去常数项，不存在这种解。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

指标多项式为 $D(r)=r(r-1)$，其根为 $0,1$。由 $r=0$ 开始递推时，第一个递推式为 $D(1)a_1=-a_0=-1$，其左端为零，故不相容。取 $r=1$ 时，有 $D(1+n)=n(n+1)\ne0$ 对所有 $n\ge1$ 成立，因而得到收敛的归一化解。递推的不相容仅排除该形式的纯 Frobenius 解，不排除第二个独立解；后者可能含对数项。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

因 $p=-1,q=0$，指标多项式为 $r(r-2)$，取 $y_1=z^2$，有 $A=1$、$H=0$、$B=1$。$m=2$ 时 $J'=z^{-3}$，可取 $J=-z^{-2}/2$，从而 $y_2=-1/2$；基本解也可选为 $z^2,1$。两者均单值，绕行矩阵为单位矩阵。标准形式中的系数 $P(z)=-1/z$ 在原点有极点，因而原点并非常点；由于留数系数 $b_2$ 为零，对数项消失。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

$p_0=1,q_0=0$，所以 $D(r)=r^2$ 有重根 $0$。按递推，$a_1=-1$，故 $A=1-z+O(z^2)$。$H=0$，$B=A^{-2}=1+2z+O(z^2)$，$m=0$ 时 $J'=z^{-1}+2+O(z)$。取积分常数零，$J=\log z+2z+O(z^2)$。绕行中 $y_1$ 不变，$y_2$ 变为 $y_2+2\pi i y_1$。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

$D(\lambda)=\lambda^2-1$，$r_+=1$。由于非零正次系数只有 $q_2=1$，故 $D(2)a_1=0$、$D(3)a_2=-1$，得 $a_1=0,a_2=-1/8$，此后奇次系数均为零。由 $H=0$ 得 $B=A^{-2}=1+z^2/4+O(z^4)$，即 $b_2=1/4$。当 $m=2$ 时，$J$ 的首项为 $-z^{-2}/2$，故 $y_2$ 的首项为 $-1/(2z)$。由于 $\lambda=1$，按本章规定的矩阵列约定，绕行矩阵为

$$
\begin{pmatrix}1&\pi i/2\\0&1\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

$r_+=1$，$D(2)=2$，$q_1=1$，故 $a_1=-1/2$，$A(z)=1-z/2+O(z^2)$。因 $H=0$，有 $B=1+z+O(z^2)$。$m=1$ 时，被积式 $J'=z^{-2}B$ 的留数为 $b_1=1$，故对数项不能消失。第二个解含 $y_1\log z$；从较小根 $0$ 出发构造纯 Frobenius 级数时，第一阶所需条件 $0\cdot a_1=-1$ 不成立，正对应于上述非零留数。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

原解 $y_2$ 的首项为 $-(1/m)z^{r_-}$，故令 $\tilde y_2=-m y_2$。其对数项为 $-m b_m y_1\log z$，Wronskian 也乘以因子 $-m$。若不作缩放，仅将 $J$ 改变一个积分常数 $c$，则 $y_2$ 变为 $y_2+c y_1$。此时 $J'$、降阶被积式的留数、对数系数、Wronskian 及 $z^{r_-}$ 的首项系数均保持不变，变化的仅是第一支齐次解的系数。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

这里 $\lambda=1/2,a=1,b=0$。代入

$$
A=\frac{1}{1/2-1/4}=4,\qquad
B=\frac{2\cdot4\cdot(1/2)\cdot1}{1/2-1/8}
=\frac{32}{3}.
$$

故归一化坐标的展开为 $h(z)=z+4z^2+(32/3)z^3+O(z^4)$。将该式代回共轭方程，可核对二次项与三次项一致。实际全纯坐标的存在性由前文的局部一致收敛证明保证。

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

分母中的系数亦可表示为 $a(1+\lambda+\cdots+\lambda^{n-1})$，并由关于迭代次数的归纳法直接证明同一公式。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

$g/b$ 满足零点取零、导数为一，以及同一线性化方程。所以由归一化唯一性，$g/b=h$，即 $g=bh$。非零常数 $b$ 只改变坐标的整体复尺度，不改变新坐标中的乘子 $\lambda$ 或原函数的局部迭代。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

$f'(0)=2\ne0$，逆函数定理给局部逆 $q$，$q(0)=0,q'(0)=1/2$。对 $q$ 用 88.2 得全纯可逆坐标 $h$，满足 $h(q(w))=\tfrac12 h(w)$。对充分小的 $z$ 令 $w=f(z)$，于是 $q(f(z))=z$，给出 $h(f(z))=2h(z)$。推导要求 $z,f(z)$ 都在相应的坐标邻域；正向扩张的轨道可能离开这个邻域，所以局部方程没有提供后续全局定义或行为的保证。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

由 $h'(0)=1$ 知 $h$ 在原点附近单射。方程 $h(z+z^2)=h(z)$ 将推出 $z+z^2=z$ 对原点邻域内所有 $z$ 成立，矛盾。另一方面，设 $h(z)=h(0)+z+Az^2+O(z^3)$，则方程左端的二次项系数为 $1+A$，右端为 $A$，从而要求 $1=0$。这体现了中性乘子情形下的共振障碍。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

$d=3,a=4$，线性尺度 $\beta$ 需满足 $\beta^2=4$，故只有 $\beta=2$ 或 $-2$。当 $\Phi(z)=2z$，左侧 $2\cdot4z^3=8z^3$，右侧 $(2z)^3=8z^3$；当 $\Phi(z)=-2z$，双方均为 $-8z^3$。所以两者都是正确的线性坐标，恰相差二次根单位 $-1$。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

$L(z)=\log(1+cz)=cz-c^2z^2/2+O(z^3)$，且 $L(f(z))=cz^2+O(z^3)$。从第二次迭代开始，$f^{\circ k}(z)=O(z^4)$。在充分小的正向不变圆盘上有 $|f(z)|\le c_0|z|$（$c_0<1$），且 $L(z)=O(z)$，故当 $k\ge2$ 时，$|L(f^{\circ k}(z))|\le C c_0^{k-2}|f^{\circ 2}(z)|=O(c_0^{k-2}|z|^4)$，其中常数对 $k$ 一致。由带权几何估计，整个余级数为 $O(z^4)$，不贡献二次项。于是

$$
U(z)=\frac{c}{2}z+\left(-\frac{c^2}{4}+\frac c4\right)z^2+O(z^3).
$$

将 $ze^U$ 展开，由指数函数展开产生的额外二次系数为 $(c/2)^2/2=c^2/8$，故

$$
\Phi(z)=z+\frac c2 z^2+\left(\frac c4-\frac{c^2}{8}\right)z^3+O(z^4).
$$

所得坐标在原点的导数为一。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

记 $a z^d$ 为 $f$ 的首项，$\beta=\Phi'(0),\gamma=\Psi'(0)$，两者均非零。将共轭方程在零点求导，又因 $f'(0)=0$、$d\ge2$，得到 $\Phi(0)=\Psi(0)=0$。对两个共轭方程比较最低阶系数，得 $\beta^{d-1}=\gamma^{d-1}=a$，所以 $\omega=\gamma/\beta$ 满足 $\omega^{d-1}=1$。由于 $\omega^d=\omega$，将 $\Psi$ 除以 $\omega$ 仍满足同一个共轭方程，且零点导数变成 $\beta$。用相同的首项归一化将两个坐标化到 89.3 的唯一标准坐标，得 $\Psi/\omega=\Phi$。因此它们只相差该根单位乘子。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

递推计算可知，若第 $n$ 次迭代为 $a^{E_n}z^{d^n}$，则下一次迭代为 $a^{1+dE_n}z^{d^{n+1}}$，且 $E_0=0$。解相应整数递推得 $E_n=(d^n-1)/(d-1)$，故

$$
f^{\circ n}(z)=a^{(d^n-1)/(d-1)}z^{d^n}.
$$

指数为非负整数，因而无需选择根或对数分支。若取 $\beta^{d-1}=a$、$\Phi(z)=\beta z$，由共轭关系得 $f^{\circ n}(z)=\beta^{d^n-1}z^{d^n}$。因 $d-1$ 整除 $d^n-1$，该式与前式相同且不依赖所选根。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

假如 $h'(0)=1$，则它在零点附近单射。若再有 $h(f(z))=0$，令 $z=0$ 即知 $h(0)=0$。因此就会迫使 $f(z)=0$ 在一个邻域内恒成立，与首个非零系数 $a$ 矛盾。正确的局部形式是找 $\Phi'(0)=\beta\ne0$、$\beta^{d-1}=a$ 的坐标，使 $\Phi(f(z))=\Phi(z)^d$；乘子退化时应保留第一个非零次数，而不是把非线性函数共轭成常数函数。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**解答。** 取任意 $\lambda$ 满足 $\lambda^k=-1/a$，作 $z=\lambda\zeta$。则

$$
\lambda^{-1}f(\lambda\zeta)=\zeta+a\lambda^k\zeta^{k+1}+O(\zeta^{k+2})
=\zeta-\zeta^{k+1}+O(\zeta^{k+2}).
$$

归一化坐标中的吸引方向为 $\omega_j=e^{2\pi ij/k}$，故原坐标中的吸引方向由 $\lambda\omega_j$ 确定，轨道的首项渐近式为 $\lambda\omega_j(kn)^{-1/k}$。另选 $\lambda$ 时仅相差一个 $k$ 次单位根，故方向集合不变。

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

若 $c\ne0$，首个修正项的量级为 $|w|^{-1/2}$；若 $c=0$，则误差为 $O(|w|^{-1})$，上述首项消失。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**解答。** 记 $a=\operatorname{Re}w_0>R$。由增量估计与实部界，逐项求和得

$$
|w_n-w_0-n|\le C\sum_{r=0}^{n-1}(a+r/2)^{-1/k}.
$$

函数 $s\mapsto(a+s/2)^{-1/k}$ 非负且单调递减，故可由首项与积分的和从上估计该级数。当 $k=1$ 时，相应积分为 $2\log(a+n/2)-2\log a$，故为对数阶；当 $k>1$ 时，从零至 $n$ 的积分为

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

对任意固定的充分小的正实数 $z$，分母始终非零，且 $nf_1^{\circ n}(z)=nz/(1+nz)\to1$。对其他初值须先检查迭代的定义域，单凭该代数表达式不能断言所有轨道均是局部吸引轨道。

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

由此 $F(w)=w+1+c/w+O(|w|^{-2})$。在右半平面沿两点间的线段积分，得 $\operatorname{Log}F(w)-\operatorname{Log}w=1/w+O(|w|^{-2})$。因而

$$
H_\alpha(F(w))-H_\alpha(w)-1=\frac{c-\alpha}{w}+O(|w|^{-2}).
$$

取 $\alpha=c$ 恰好消除一阶倒数型余项。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**解答。** 因 $s\mapsto(a+s/2)^{-2}$ 正且单调下降，用首项加连续积分估计离散和：

$$
\sum_{n=0}^\infty(a+n/2)^{-2}
\le a^{-2}+\int_0^\infty(a+s/2)^{-2}\,ds
=a^{-2}+2/a.
$$

由 $\operatorname{Re}F^{\circ n}(w)\ge a+n/2$（$a=\operatorname{Re}w$）及 $|E(v)|\le C/(\operatorname{Re}v)^2$，得到 $|\Phi(w)-H(w)|\le C(a^{-2}+2/a)$。因 $H_R$ 中 $a>R$，该估计即全域统一的 $O(1/a)$ 上界，同时给出级数在紧集上一致收敛所需的控制。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**解答。** 对有限和应用望远镜恒等式：

$$
H(w)+\sum_{r=0}^{n-1}E(F^{\circ r}(w))=H(F^{\circ n}(w))-n.
$$

取极限可得 $\Phi(w)$，从而

$$
\Phi(F(w))=\lim_{n\to\infty}(H(F^{\circ(n+1)}(w))-n)=\Phi(w)+1.
$$

设 $\Psi$ 满足同一 Abel 方程及归一化条件，记 $D=\Psi-\Phi$，则 $D(F^{\circ n}(w))=D(w)$。又因轨道实部趋于无穷，由 $\Psi-H\to0$ 与 $\Phi-H\to0$ 知左端趋于零，故任意 $w$ 均有 $D(w)=0$。若允许不同的渐近归一化常数，则上述证明不能推出两函数相等。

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

当 $\lambda\ne0$ 时（本章的单位圆条件保证该式），要通过除法唯一确定上述两个系数，分别须满足 $\lambda\ne1$ 与 $\lambda^2\ne1$。若共振使分母为零，则须检验右端是否为零；即使满足相容条件，该阶等式也不能唯一确定相应系数。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**解答。** 对给定的 $f$ 且 $\lambda$ 不是单位根，任意 $n\ge2$ 都有 $\lambda^{n-1}-1\ne0$，故 $(\lambda^n-\lambda)b_n=-a_n-B_n$ 唯一确定 $b_n$，且 $B_n$ 只含已知的低阶 $b_j$。从 $b_1=1$ 开始归纳，即得唯一形式解。若形式解在某个正半径内收敛，则在充分小的圆盘内，$f(z)$ 落在 $h$ 的收敛圆盘中且复合级数合法，形式恒等式变成解析恒等式。由于 $h'(0)=1\ne0$，逆函数定理保证它为零点附近的全纯坐标。方程 $h\circ f=\lambda h$ 正是该坐标下的线性旋转关系。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**解答。** 令 $h=z+c_2z^2+c_3z^3+O(z^4)$。二次系数的分母为 $\lambda^2-\lambda=2$，故 $c_2=-a/2$。又 $[z^3]f^2=-2a$，三次等式为

$$
(\lambda^3-\lambda)c_3=-b-c_2(-2a)=-b-a^2.
$$

因 $\lambda=-1$，有 $\lambda^3-\lambda=0$，故相容条件为 $b=-a^2$。若该条件不成立，则不存在归一化形式解；即使相容，本阶方程也不唯一确定 $c_3$，仍须检查更高阶的相容条件。该例给出二阶旋转乘子的共振障碍。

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

最后一个求和式中，将 $k=q$ 的项改记为 $k=0$ 的项，这是因为 $f^{\circ q}(z)=z$ 且 $\lambda^{-q}=1$。故 $h\circ f=\lambda h$，且 $h$ 在原点附近具有全纯逆。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**解答。** 对 $\lambda=e^{2\pi i\alpha}$，有 $|\lambda^n-\lambda|=2|\sin(\pi(n-1)\alpha)|$。设 $s$ 为 $(n-1)\alpha$ 到最近整数的距离，则 $0\le s\le1/2$，且 $|\sin(\pi(n-1)\alpha)|=\sin(\pi s)$。由于函数 $\sin u$ 在 $[0,\pi/2]$ 上为凹函数，其值不低于端点连线 $(2/\pi)u$；又由导数或积分估计有 $\sin u\le u$。因此 $4s\le|\lambda^n-\lambda|\le2\pi s$。若存在使分母极小的 $n_j$，且右端分子未相应减小，则 $b_{n_j}$ 可能迅速增长，影响级数的收敛性；但仅有小分母尚不足以确定收敛性，因为分子也可能趋小或为零。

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

由 $N_{j+1}$ 的选择条件可知尾项趋于零。若 $\alpha=A/B$ 且 $A,B$ 为整数、$B>0$，则 $q_j\alpha-p_j=(q_jA-Bp_j)/B$ 的分子为非零整数（因尾项严格为正）。因此该差的模至少为 $1/B$，与其趋零矛盾，故 $\alpha$ 无理。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**解答。** 用 $|e^{i\theta}-1|\le|\theta|$，以及 $e^{2\pi i p_j}=1$，可得

$$
|\lambda^{q_j+1}-\lambda|=|\lambda^{q_j}-1|
=|e^{2\pi i(q_j\alpha-p_j)}-1|
\le2\pi|q_j\alpha-p_j|
<4\pi10^{N_j-N_{j+1}}<e^{-(q_j+1)^2}.
$$

严格正性来自 $\alpha$ 的无理性；若左端为零，则 $q_j\alpha$ 为整数，与 $\alpha$ 无理矛盾。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**解答。** 当 $k\ge2$ 时，$[z^n]f^k$ 由 $k$ 个因子的次数和为 $n$ 的各乘积项相加得到，且每个因子的次数至少为一。若某因子取次数 $n$ 的项 $a_nz^n$，则总次数至少为 $n+k-1>n$，故不会贡献第 $n$ 次系数。因此 $B_n$ 只依赖此前确定的系数。对任意复数 $B_n$，由三角不等式有 $1=|(B_n+1)-B_n|\le |B_n+1|+|B_n|$，故两个模至少有一个不小于 $1/2$。分别选取相应的 $a_n=1$ 或 $a_n=0$，即可在保持 $|a_n|\le1$ 的同时，使本阶递推分子的绝对值具有所需下界。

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

**解答。** 若 $f(z)=\lambda z$，则 $h(z)=z$ 满足 $h(f(z))=\lambda h(z)$，全部高阶系数均为零。因此无论 $\lambda$ 对应的非零分母多小，形式解均收敛。本章逐阶构造的 $f$ 在相同乘子下选取 $a_n$，使递推分子满足 $|a_n+B_n|\ge1/2$，从而沿分母极小的子列使系数至少以 $e^{n_j^2}/2$ 的速度增长，导致级数发散。这说明发散性不仅取决于小分母，还取决于分子及低阶递推项，不能仅由乘子断言全部映射的形式坐标均发散。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**解答。** 对 $p(z)=2z^3-z+3$，次数三、最高次系数二，其余系数绝对值的和为 $B=4$。因此

$$
R=\max\{2,2\cdot4/2,(4/2)^{1/2}\}=4.
$$

当 $|z|=r\ge4$，由一般估计 $|p(z)|\ge2r$。若在第 $N$ 次迭代时 $|p^{\circ N}(z)|\ge4$，则归纳得 $|p^{\circ(N+k)}(z)|\ge2^k|p^{\circ N}(z)|\ge4\cdot2^k$。在给定时刻满足此不等式，是随后必逃逸的充分条件，而不是该时刻判定最终逃逸的必要条件。若允许存在某个未知时刻 $N$，则轨道逃逸当且仅当存在该时刻使 $|p^{\circ N}(z)|\ge4$。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**解答。** $p(2)=2$，而 $p(-2)=2$，所以存在模恰为二的有界轨道，不能将半径条件写为 $|z|\ge2$。若起始模 $r_0>2$，则只要 $r\ge r_0$，

$$
|z^2-2|\ge r^2-2\ge r(r-1)\ge r(r_0-1).
$$

由于 $r_0-1>1$，新的模仍大于 $r_0$，且由归纳得第 $n$ 次迭代点的模至少为 $r_0(r_0-1)^n\to\infty$。无需假设 $R_c$ 的整个边界圆周均由逃逸点组成。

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

第一次迭代的值为 $17/4$，第二次为 $257/16$。直接代入亦有 $p(5/2)=25/4-2=17/4$，再平方减二得到 $289/16-32/16=257/16$。由显式公式可知迭代趋于无穷，故 $5/2\in A_\infty$，从而既不属于填充 Julia 集，也不属于 Julia 集。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**解答。** 令 $G_n=d^{-n}\log^+|p^{\circ n}|$，则逐点有 $G_{k+1}-G_k=d^{-k-1}\Delta(p^{\circ k})$，所以对 $m>n$，

$$
|G_m-G_n|\le M\sum_{k=n}^{m-1}d^{-k-1}
\le\frac{M}{(d-1)d^n}.
$$

该界与输入点无关，且随 $n\to\infty$ 趋于零。因此实值函数序列逐点为 Cauchy 序列，并在取点态极限 $G_p$ 后由同一界得到一致收敛，故极限函数连续。直接由定义可验证 $G_n(p(z))=dG_{n+1}(z)$，两端取极限即得 $G_p(p(z))=dG_p(z)$。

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

**解答。** 若 $z$ 逃逸，则存在 $N$ 使 $\log^+|p^{\circ N}(z)|>M/(d-1)$。由截尾界的 $n=0$ 情形，$G_p(p^{\circ N}(z))$ 严格正；函数方程给 $G_p(z)=d^{-N}G_p(p^{\circ N}(z))>0$。对每个逃逸点取邻域，使高次迭代在其中统一具有模大于一。此时 $G_n$ 在该邻域等于 $d^{-n}\log|p^{\circ n}|$，为调和函数。一致极限具有平均值性质，故 $G_p$ 也调和。填充集合内所有迭代值有界，所以 $G_p=0$ 于 $K_p$，在其内部当然也调和。$G_p$ 连续跨过 Julia 集且在边界为零，事实上，$G_p$ 不可能在任一 Julia 集边界点的连通小圆盘邻域内调和：它在该点取零且非负，若调和则由最小值原理在该圆盘内恒为零，与每个边界点邻域均包含正值的逃逸点矛盾。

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

由于 $p(5/2)=17/4=4+4^{-1}$，其逃逸函数值为 $\log4=2\log2$，与 $G_p(p(5/2))=2G_p(5/2)$ 一致。该初值对应的截断误差估计明显优于不预设轨道行为时的统一几何上界。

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

各原像由连续性均为闭集，$n=1$ 的原像已经有界，故其交为紧集。又因其包含 $c=0$（临界轨道恒为零），故非空。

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

则 $P_N\ge N\varepsilon>2$，故至迟在第 $N$ 次迭代时，轨道点的模已超过二。由 96.2，该参数不属于集合；若 $c>2$，参数模的判据已足够。此为迭代次数的保守上界而非精确首次超越次数，因为平方项可能增大轨道增量，并且当 $\varepsilon\to0$ 时该估计仅提供 $O(\varepsilon^{-1})$ 的上界。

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

**解答。** 吸引乘子的模小于一，故存在正向不变的小圆盘 $D_0$，其内各点满足 $F^{\circ n}(z)\to a$。因此整个吸引盆地 $\mathcal A=\bigcup_{n\ge0}(F^{\circ n})^{-1}(D_0)$ 为开集。令 $U$ 为含 $a$ 的连通分支；其中各点的 $F$ 轨道有界，将迭代次数按模 $q$ 的余数分组可知原 $p$ 轨道亦有界，故 $U\subset K_p$，由后者的紧性得盆地分支有界。因 $F(U)$ 连通、包含 $a$，且包含于 $\mathcal A$，故 $F(U)\subset U$。

对紧集 $K\subset U$，若 $z_n\in U$ 且 $F(z_n)\in K$，由盆地分支的有界性可取收敛子列 $z_n\to z\in\overline U$。因 $F(z)\in K$，从 $z$ 的下一步开始，其轨道趋向 $a$，故 $z\in\mathcal A$。由于开集 $\mathcal A$ 中以 $z$ 为中心的充分小圆盘与 $U$ 相交，按连通分支的极大性知 $z\in U$，于是所取紧集的原像亦紧。由非恒定全纯映射的开性，$F(U)$ 在 $U$ 中开；若 $F(z_n)$ 在 $U$ 内有极限，则由相同的紧性论证知极限仍属于 $F(U)$，故其在 $U$ 中相对闭。由连通性与非空性得 $F(U)=U$。证明仅需 $U$ 连通、有界，无须单连通。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**解答。** 若 $F$ 在 $U$ 无临界点，则每个目标点的有限个原像都存在全纯局部逆。先取互不交的逆像邻域，再缩小目标邻域使局部逆均有定义。如果无法排除其它原像，可取目标点趋于中心且对应原像均不在这些既定邻域内；proper 性给收敛子列，极限必须为中心的原像，却远离所有这些开邻域，矛盾。这给出覆盖性质。复合的各 $F^{\circ n}$ 仍为覆盖映射。对 $U$ 中以 $a$ 为中心的固定小圆盘，选择经过 $a$ 的逆支 $g_n$，由提升性质存在，因为此圆盘是单连通的。每个 $g_n$ 都映到有界 $U$ 中，由 Cauchy 估计有 $|g_n'(a)|$ 一致有界。但

$$
g_n'(a)=((F^{\circ n})'(a))^{-1}=\lambda^{-n}
$$

模趋于无穷，矛盾。在上述无临界点反设下必有 $\lambda\ne0$；若 $\lambda=0$，则 $a$ 本身已经是 $F$ 的临界点，无须使用该逆支论证。因此存在 $z_*\in U$ 满足 $F'(z_*)=0$。复合导数乘积的至少一个因子为零，故某个 $p^{\circ j}(z_*)$（$0\le j<q$）为 $p$ 临界点；因 $F^{\circ n}(z_*)\to a$，其临界点轨道按模 $q$ 的相位趋于周期中的点。这就建立了原多项式的临界轨道结论。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**解答。** 不动点条件给 $c=a-a^2$，乘子为 $\lambda=2a$，故 $c=C(\lambda)=\lambda/2-\lambda^2/4$。吸引当且仅当 $|\lambda|<1$。若 $C(\lambda)=C(\mu)$，则

$$
0=C(\lambda)-C(\mu)=\frac14(\lambda-\mu)(2-\lambda-\mu).
$$

在开单位圆盘内有 $|\lambda+\mu|<2$，故第二因子非零，得到 $\lambda=\mu$。由此知参数映射单叶。分别代入三个乘子，得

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

这些剩余参数仅未被所研究的两种严格吸引周期参数区间覆盖，而不能据此排除其具有其它吸引周期；其高阶周期、临界轨道或其他动力学行为须另行分析。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**解答。** $|P(z)|=|z|^3$，所以 $U_R=D(0,R^{1/3})$，为一个连通圆盘。$P$ 的唯一零点为零，重数三；$P'=3z^2$ 的唯一零点也为零，重数二。由于 $R>0$，所有半径均正则。在 $U_R$ 内，$m=3$、$b_R=2$，于是 $m-b_R=1$，与实际分支数相同。对该分支映射次数就是三，$k-1=2$ 也给出正确的临界点计数。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**解答。** $P'(z)=3z^2-3$ 的零点为 $\pm1$，二者均为单根。临界值分别为 $P(1)=-2$、$P(-1)=2$，故唯一非正则的正半径为 $2$。当 $R=1$ 时，两个临界点均不在 $U_R$ 内，故 $N_R=3-0=3$。每个分支的映射次数为正整数，其和为三，所以三个分支次数各为一。当 $R=3$ 时，两临界点都在区域内，故 $N_R=3-2=1$，唯一分支映射次数为三。作为校验，$P$ 的三个零点为 $0,\pm\sqrt3$，均为单根，恰提供两种情形下的总次数三。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**解答。** 记该分支为正向光滑简单闭曲线 $\gamma$，并取正则参数。由于半径正则，有 $P'(\gamma(t))\ne0$，故可写 $P(\gamma(t))=Re^{i\theta(t)}$，且 $P'(\gamma)\gamma'=i\theta' P(\gamma)$。全纯局部微分同胚保持方向，曲线内侧映入 $|w|<R$，故 $\theta'>0$。沿完整闭曲线，$i\theta'$ 的辐角变化为零，$P(\gamma)$ 的辐角变化为 $2\pi k$，因此

$$
\Delta\arg P'(\gamma)=2\pi k-\Delta\arg\gamma'=2\pi(k-1).
$$

最后一步由正向光滑 Jordan 曲线的切向总转角为 $2\pi$ 得到。因 $P'$ 为整函数且边界上无零点，由辐角原理知 $P'$ 在所围区域内的零点数（按重数）为 $(2\pi)^{-1}\Delta\arg P'(\gamma)=k-1$。此处临界点重数是导数零点的重数，而非映射的局部次数。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**解答。** 设 $(p^{\circ n})'(z)=0$。展开链式法则得到 $\prod_{j=0}^{n-1}p'(p^{\circ j}(z))=0$，因此至少有一个 $j<n$ 使 $c_j=p^{\circ j}(z)$ 为 $p$ 的临界点。若 $z$ 的正向轨道有界，则 $c_j$ 的轨道作为它的尾部也有界。反过来，若任一这样的 $c_j$ 的轨道有界，则 $z$ 的轨道由有限前缀和该有界尾部构成，当然有界。事实上遇到的所有临界点都具有与原轨道相同的有界性。若只考察 $(p^{\circ n})^{\circ k}(z)=p^{\circ kn}(z)$，该子轨道有界当且仅当整个 $p$ 轨道有界：整条轨道由此子轨道及其在 $p^{\circ j}$（$0\le j<n$）下的有限多个像构成，而多项式把有界集映成有界集。若 $p$ 的所有临界点轨道有界，就有 $p^{\circ n}$ 的所有临界点属于 $K_p$。选取 98.3 的共同正则逃逸半径 $R$，有 $K_p\subset\{|p^{\circ n}(z)|<R\}$。应用分支计数，该开区域含 $p^{\circ n}$ 的全部 $d^n-1$ 个导数零点，故只有一个分支，其闭包 $E_n$ 连通。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**解答。** 二次族的唯一有限临界点为零。当 $c=0$ 时，零为不动点，轨道有界，故填充 Julia 集连通。当 $c=-2$ 时，临界轨道为 $0\mapsto-2\mapsto2\mapsto2$，此后恒为二，故亦连通。当 $c=1$ 时，有 $0\mapsto1\mapsto2$，此后实轨道满足 $x_{n+1}=x_n^2+1$；对 $x_n\ge2$，有 $x_n^2+1\ge x_n+1$，故 $x_n\to+\infty$，由临界轨道判据知填充 Julia 集不连通。上述判定分别基于永久有界性的证明或严格逃逸估计。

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

每条精确四周期轨道恰含四个不同的点，且从其中任一点开始正向迭代均得到同一周期轨道。因此十二个点分成 $12/4=3$ 条互不相同的轨道。第四次迭代的不动点数还包含周期为四的真因数的点，故不等于精确四周期点数。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**解答。** 由第一题 $R=4$、$L=1/(2\sqrt5)$。设前八符号为 $s=(s_1,\ldots,s_8)$，则 $z=g_s(w)$，其中 $w=\pi(\sigma^8\omega)\in D$，而近似 $z_8=g_s(0)$。因此

$$
|z-z_8|\le L^8 |w|
\le\frac{4}{(2\sqrt5)^8}
=\frac{1}{40000}.
$$

每层的 Lipschitz 常数与逆分支的符号无关，且余下符号所对应的点 $w$ 始终位于半径四的圆盘内。因而该误差界对全部前缀及所有可能的后续符号一致成立，无须知道无限词的剩余部分。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**解答。** 完整逆轨道 $E$ 包含 $a$，且 $p^{-1}(E)\subset E$。对每个 $b\in E$，$p(z)-b$ 是次数 $d$ 的多项式，按重数有 $d$ 个根；不同目标 $b$ 的原像集合不交。若 $m_z$ 表示 $z$ 处局部映射次数，则

$$
d|E|=\sum_{z\in p^{-1}(E)}m_z
=|p^{-1}(E)|+\sum_{z\in p^{-1}(E)}(m_z-1)
\le|E|+d-1.
$$

最后一步使用 $m_z-1$ 是 $p'$ 的零点重数，而导数总零点重数为 $d-1$。因 $d\ge2$、$E$ 非空，得到 $|E|=1$，所以 $E=\{a\}$。由满射及原像包含，$p^{-1}(\{a\})=\{a\}$，因而 $p(z)-a$ 只有一个根 $a$，重数必为 $d$。故 $p(z)=a+c(z-a)^d$，其中 $c\ne0$。取半径 $\varepsilon>0$ 使 $|c|\varepsilon^{d-1}<1$，则 $|z-a|<\varepsilon$ 时 $|p(z)-a|\le |c|\varepsilon^{d-1}|z-a|$，这个固定收缩因子小于一，轨道始终在此圆盘且趋向 $a$，故该圆盘包含于 $K_p$，$a$ 为内点。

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

各逆像的模为 $2^{1/3^n}>1$（随层数增加趋于一），相邻角间距为 $2\pi/3^n\to0$。任取单位圆点，各层选取辐角最接近该点的逆像，则角距离及径向距离均趋于零，故该圆点属于逆轨道闭包。另一方面，若逆轨道中的一个点列收敛，其层指标 $n$ 若具有有界子列，则相应点仅来自某个有限集合，存在常值子列，极限为已有逆轨道点；否则可取指标 $n\to\infty$ 的子列，极限模为一。因此闭包恰为完整逆轨道与单位圆的并。该闭包内所有点的模均不小于一，故不包含零。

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

**解答。** 不动点方程 $z^2-z-2=0$ 的根为 $2,-1$。因 $p'(z)=2z$，两不动点的乘子分别为 $4,-2$。第二次迭代的不动点数为 $2^2=4$，扣除两个原映射的不动点，得到两个精确二周期点。直接计算，

$$
\begin{aligned}
p^{\circ2}(z)-z&=(z^2-2)^2-2-z\\
&=z^4-4z^2-z+2\\
&=(z^2-z-2)(z^2+z-1).
\end{aligned}
$$

所以两个精确二周期点为 $(-1+\sqrt5)/2$ 与 $(-1-\sqrt5)/2$，均不同于原映射的不动点。若 $z$ 为第二因子的根，则 $z^2=1-z$，故 $p(z)=-1-z$，恰为另一根。因此二者构成一个精确二周期轨道。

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

设随机变量 $\Theta$ 在 $[0,2\pi)$ 上均匀分布，则 $X=2\cos\Theta$ 的分布为 $\nu$。两半圆在余弦映射下的贡献相同，故对任意连续函数 $h$，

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

上界与 $u$ 无关，故为一致误差界。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

取 $M=2^n,G(t)=g(2\cos t),H(t)=h(2\cos t)$。半共轭把目标相关积分化为上一题的左端。减去 $\bar G\bar H$ 后，由上一题，

$$
\left|\int g(p^{\circ n}(x))h(x)\,d\nu-\int g\,d\nu\int h\,d\nu\right|
\le \|G\|_\infty\omega_H(2\pi/2^n).
$$

因连续函数 $H$ 在圆周上均匀连续，故误差趋于零。若 $h$ 为 $L$-Lipschitz 函数，则 $|H(t)-H(s)|\le 2L|t-s|$，且 $\|G\|_\infty=\|g\|_\infty$，相应误差至多为 $4\pi L2^{-n}\|g\|_\infty$。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

以角度表示 $x=2\cos t$，余弦整周期平均为零，余弦平方整周期平均为 $1/2$。故 $\int x\,d\nu=0,\int x^2\,d\nu=2$。又 $x=2Q_1(x)$，且 $Q_1(p^{\circ n}(x))=Q_{2^n}(x)$，所以

$$
\int p^{\circ n}(x)x\,d\nu=4\int Q_{2^n} Q_1\,d\nu
=\begin{cases}2,&n=0,\\0,&n\ge1.\end{cases}
$$

在第一种情形下两频率均为一，第二种情形下两正整数频率不同，故由正交关系得到零值。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

第 $n$ 次迭代为 $z\mapsto z^{d^n}$。在单位圆上，不动点方程等价于 $z^{d^n-1}=1$。令 $D=d^n-1$，这些点恰为 $\exp(2\pi i j/D)$，其中 $0\le j<D$，且互不相同。对连续函数 $h$，令 $H(t)=h(e^{it})$，逐段比较采样平均与均匀角度积分可知，二者之差的模不超过 $\omega_H(2\pi/D)$，该界趋于零，故弱收敛。零虽为每次迭代的不动点，但单项式的填充 Julia 集为闭单位圆盘，Julia 集为其边界单位圆，零属于填充集内部而非 Julia 集，故不计入该周期点测度。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

$M=2^n$ 为偶数，$M-1,M+1$ 为互素奇数。两组单位根仅在 $1$ 处相交。映射 $\pi(w)=w+w^{-1}$ 的纤维由方程 $w^2-xw+1=0$ 给出，因此仅可能把一对互为倒数的根合并。每组内仅 $1$ 为自倒数根，$-1$ 不在这些奇数阶根集合中。若非 $1$ 的像从不同组重复出现，则相应的两个根相同或互为倒数，从而属于两组交集，矛盾。故每个像在两组求和中恰贡献两次，像共有 $M$ 个，等权平均就是两组和除以 $2M$。两组和分别除以各自根数后，是两种趋细网格上的角度 Riemann 平均，均趋向弧正弦推前积分。其凸组合的极限仍是这一积分。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

令 $a$ 表示保留点的平均，$b$ 表示删除点的平均（当 $q=0$ 时结论直接成立）。原平均等于 $(1-q/N)a+(q/N)b$。因 $|a|,|b|\le\|h\|_\infty$，两平均之差的模不超过 $2(q/N)\|h\|_\infty$。Chebyshev 第 $n$ 次迭代具有 $2^n$ 个不同的不动点；若某点的最小周期小于 $n$，则必为真因数 $k\le\lfloor n/2\rfloor$。故删除点数至多为 $\sum_{k=1}^{\lfloor n/2\rfloor}2^k<2^{\lfloor n/2\rfloor+1}$，所占比例趋于零。由上一题，原平均的极限为 $\int h\,d\nu$，而删除操作的误差趋零、保留集合最终非空，故精确周期点等权测度仍弱收敛至 $\nu$。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

长度为 $k$ 的任意柱集由前 $k$ 个指定符号确定，概率为 $2^{-k}$。其左移原像恰由两个互不相交的长度为 $k+1$ 的柱集构成，故原像概率为 $2\cdot2^{-(k+1)}=2^{-k}$。有限柱集生成乘积 Borel $\sigma$-代数，因此公平乘积概率在左移下保持不变。通过符号同胚推前即得 $p_c$ 的不变概率。第 $n$ 次迭代的不动点与长度为 $n$ 的所有二元词一一对应，其编码由该词循环重复得到。固定前 $k\le n$ 位后，尚有 $n-k$ 个自由符号，故恰有 $2^{n-k}$ 个点具有此前缀，其等权测度为 $2^{-k}$。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

取长度 $n$ 的每个前缀柱集，在其像中任选代表点，令 $h_n$ 在该像上恒等于代表点的 $h$ 值。每个像的直径不超过 $2RL^n$，故 $|h-h_n|\le\omega_h(2RL^n)$。上一题说明两概率 $\mu_n,\nu_c$ 对这些柱集赋予同样质量，于是 $\int h_n\,d\mu_n=\int h_n\,d\nu_c$。三角不等式给出

$$
\left|\int h\,d\mu_n-\int h\,d\nu_c\right|\le2\omega_h(2RL^n).
$$

由 $0<L<1$ 及连续函数在紧集上的一致连续性知右端趋于零。若 $h$ 为 $B$-Lipschitz 函数，则该界至多为 $4BRL^n$。最小周期小于 $n$ 的点数至多为 $\sum_{k=1}^{\lfloor n/2\rfloor}2^k$，相对于 $2^n$ 的比例趋于零，故由第三题的删除估计知，仅保留精确周期 $n$ 的点后仍得到相同的弱极限。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

设填充 Julia 集补集的一个连通分支 $V$ 有界。因补集开放，若 $\partial V$ 有点也在补集内，围绕该点可选连通小圆盘完全落在补集中，且此盘交到 $V$，便应包含于 $V$，与该点为 $V$ 的边界点矛盾。因此 $\partial V\subseteq K_p$。逃逸半径的性质给出所有 $p^{\circ n}$ 在 $K_p$ 上的一致模上界 $R$；最大模原理对有界域 $V$ 及每个 $p^{\circ n}$ 表明 $|p^{\circ n}|\le R$ 在 $V$ 内成立，所以每个 $z\in V$ 都有有界正向轨道，属于 $K_p$，矛盾。补集没有有界分支，而每个无界分支均交到连通的外部集合 $\{|z|>R\}$，因此只能有一个分支。若 $K_p$ 进一步连通，则在 Riemann 球面上 $\Omega=(\mathbb C\setminus K_p)\cup\{\infty\}$ 的补集正是连通的 $K_p$。由球面域单连通的拓扑判据，$\Omega$ 单连通。不能去掉 $\infty$ 后还直接使用这一结论。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

$K_p$ 非空，因为多项式 $p(z)-z$ 有复零点，即某个不动点。若 $K_p=\{a\}$，由完全不变性知 $p(a)=a$ 且 $p^{-1}(a)=\{a\}$。既然 $p$ 为首一次数 $d$ 的多项式，$p(z)-a$ 的全部 $d$ 个零点按重数都等于 $a$，于是 $p(z)=a+(z-a)^d$，但此时 $a+1$ 也是不动点，矛盾。故其至少两点。对连通 $K_p$，上一题给出球面外域单连通且补集至少两点。由 Riemann 映射定理，存在到单位圆盘的共形映射，可通过圆盘自同构令 $\infty$ 映为零。取其倒数得到外圆盘映射，固定无穷远且在无穷远有简单极点；通过旋转使 Laurent 首系数为正。若有两个如此归一化的映射，则它们复合成固定无穷远的外圆盘自同构，取倒数变成固定零的圆盘自同构。Schwarz 引理及对逆的应用说明该自同构为旋转，由首系数为正强制此旋转恒等。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

固有性表明 $|B(w)|\to1$ 当 $|w|\uparrow1$，且对角度一致；否则存在趋近圆盘边界的序列，而其像始终位于某个严格内闭圆盘内，与该闭圆盘原像的紧性矛盾。由唯一零点及重数条件，$C(w)=B(w)/w^d$ 可在原点全纯延拓，且在圆盘内无零点。故 $C$ 和 $1/C$ 均为全纯函数，且其模当 $|w|\uparrow1$ 时一致趋于一。对于任意固定的圆盘内点，分别在逐渐增大的闭子圆盘上应用最大模原理，得 $|C(w)|\le1$ 和 $|1/C(w)|\le1$。因此 $|C|=1$，由开映射定理知 $C$ 为常数 $\eta$，其中 $|\eta|=1$，即 $B(w)=\eta w^d$。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

由完全不变性，$p:\Omega\to\Omega$；该映射适当，因为球面上的紧集原像紧，且目标为 $\Omega$ 的紧子集时所有原像仍属于 $\Omega$。对外域映射 $\Phi(z)=az+a_0+O(1/z)$（$a>0$），定义

$$
B(w)=\bigl[\Phi(p(\Phi^{-1}(1/w)))\bigr]^{-1}.
$$

该映射由 $p$ 经 $\Phi$ 及倒数映射共轭得到，是圆盘的固有自映射，且在原点全纯延拓。因 $p^{-1}(\infty)=\{\infty\}$，其唯一零点为零，而原多项式在无穷远处的局部次数为 $d$。更具体地，由 $\Phi^{-1}(1/w)=1/(aw)+O(1)$ 及 $p(z)=z^d+O(z^{d-1})$，可得分母首项为 $a^{1-d}w^{-d}$，故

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

令 $n\to\infty$，由于充分大的 $n$ 满足 $\log|p^{\circ n}(z)|=\log^+|p^{\circ n}(z)|$，所得极限即为 $G_p(z)$。令 $\Psi=\Phi^{-1}$，则等势值 $\log r>0$ 的等势线为 $\Psi(\{|w|=r\})$。因 $\Psi$ 在该圆周的开邻域内共形，且导数非零，其像为光滑 Jordan 曲线。对 $w=re^{i\theta}$，有 $p(\Psi(w))=\Psi(w^d)=\Psi(r^d e^{id\theta})$，故像为半径 $r^d$ 的等势线，角度在模 $2\pi$ 意义下乘以 $d$。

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

该上界与 $n$ 无关，边缘平均值的误差亦由 $L^2$ 范数控制。先令 $n\to\infty$，再令逼近误差趋零，即得一般角度混合性。对有界 Borel 函数 $g,h$ 定义于 $J$ 上，令 $G=g\circ\ell,H=h\circ\ell$；上一题的半共轭关系在相应满测度集的交集上可重复迭代，因此角度混合公式转化为所求的 $\mu$ 相关极限。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

$L_z(\zeta)=\zeta[z-\Psi(1/\zeta)]$ 在零点由展开延拓且 $L_z(0)=-1$。对 $\zeta\ne0$，$L_z(\zeta)=0$ 等价于 $\Psi(1/\zeta)=z$；由于 $z$ 在外域且 $\Psi$ 为共形双射，唯一零点 $\zeta_0=1/\Phi(z)$ 位于圆盘内，并因共形映射导数非零而为单根。令 $1<r<|\Phi(z)|$、$R=1/r$。在半径 $R$ 圆周上无零点，Jensen 公式给

$$
\int\log|L_z(Re^{i\theta})|dm=\log|-1|+\log(R/|\zeta_0|)=\log R-\log|\zeta_0|.
$$

左侧为 $\log R+\int\log|z-\Psi(re^{-i\theta})|dm$；均匀角度在反向下不变，故 $\int \log|z-\xi|d\mu_r=-\log|\zeta_0|=\log|\Phi(z)|$。当 $r\downarrow1$，若等势线不保持与 $z$ 的正距离，则某些等势线点趋向 $z$，由 $\Phi$ 连续性可得 $|\Phi(z)|=1$，矛盾。结合第一题中的外等势线一致有界性，可对固定 $z$ 的对数核在这些等势线及其径向极限上一致界定绝对值。支配收敛给 $\mu$ 的对数位势仍为 $\log|\Phi(z)|$，也即逃逸 Green 函数 $G_p(z)$。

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

记内层级数为 $A_k$。在均匀网格上，不同剩余类对应的指数函数彼此正交，这是因为$\sum_j e^{2\pi i (k-l)j/N}=0$ 当 $k\ne l$ 时成立，而相同剩余类的归一化和为一。展开模平方后按 $j$ 取平均，各交叉项消失，得 $N^{-1}\sum_j|h(r_Ne^{it_j})|^2=\sum_{k=0}^{N-1}r_N^{2k}|A_k|^2$。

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

该常数与 $N$ 和 $\vartheta$ 无关，且在 $c\ge c_0>0$ 时，可将分母统一替换为 $1-e^{-2c_0}$。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

取 $h_N(z)=1/(1-e^{-c-i\vartheta} z^N)$。因 $c>0$，它在包含闭单位盘的邻域解析。展开几何级数可知，仅在频率 $\ell N$ 处有非零系数 $e^{-c\ell-i\ell\vartheta}$。所以

$$
\|h_N\|_{H^2}^2=\sum_{\ell\ge0}e^{-2c\ell}=\frac1{1-e^{-2c}}.
$$

网格点满足 $(r_Ne^{it_j})^N=e^{-c+i\vartheta}$，因此 $h_N(r_Ne^{it_j})=(1-e^{-2c})^{-1}$ 对所有 $j$ 成立。其离散均方为 $(1-e^{-2c})^{-2}$，与 Hardy 范数平方之比恰为 $(1-e^{-2c})^{-1}$。故第二题中的常数可以达到，不能对整个 Hardy 类统一减小。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

令 $p_L=\sum_{k=0}^L a_kz^k$，则 Hardy 函数 $h-p_L$ 的范数平方恰为 $e_L=\sum_{k>L}|a_k|^2$，并且 $e_L\to0$。由第二题，

$$
\frac1N\sum_j|(h-p_L)(r_Ne^{it_j})|^2\le\frac{e_L}{1-e^{-2c}}.
$$

在圆周上，$h^*-p_L$ 的 Fourier 系数恰为上述尾系数，由 Parseval 恒等式得 $\int|h^*-p_L|^2dm=e_L$。故同一有限截断可同时控制两种尾误差。当 $c\ge c_0>0$ 时，离散界的常数至多为 $(1-e^{-2c_0})^{-1}$，与 $N,\vartheta,c$ 均无关，两种误差均可由选择截断次数统一减小。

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

几乎处处有 $\ell(\theta)=e^{i\theta}+H^*(e^{-i\theta})$，故 $\ell(\theta)-\Psi_L(e^{i\theta})=H^*(e^{-i\theta})-H_L(e^{-i\theta})$。因均匀角度测度在角度反向下保持不变，由 Hardy 边界 Parseval 恒等式得 $\int|\ell-\Psi_L|^2dm=\sum_{k>L}|b_k|^2$。以上两式给出离散与连续两种尾部均方估计。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

记 $e_L=\sum_{k>L}|b_k|^2$、$B=\|f\|_\infty$。对充分大 $n$，真实前像点落在固定闭圆盘 $|z|\le B_0$，因为 $1<R_N\le2$；边界径向极限也在此圆盘内。取 $0<\epsilon\le1$，在半径 $B_0+1$ 的闭圆盘定义 $f$ 的连续模 $\omega_f(\epsilon)$。离散前像网格上，由第二题和 Markov 不等式，近似误差大于 $\epsilon$ 的点所占比例至多 $e_L/[\epsilon^2(1-e^{-2c})]$。对误差不超过 $\epsilon$ 的点，两函数输入都处于固定的大圆盘，函数值差不超过 $\omega_f(\epsilon)$；其余点至多为 $2B$。因此

$$
\left|\int f\,d\nu_n-\frac1N\sum_j f(\Psi_L(w_{n,j}))\right|
\le\omega_f(\epsilon)+2Be_L/[\epsilon^2(1-e^{-2c})].
$$

边界角度的均方误差为 $e_L$。同样应用 Markov 不等式，并按近似误差的大小将积分区域划分为两部分，得 $\left|\int f(\ell)dm-\int f(\Psi_L)dm\right|\le\omega_f(\epsilon)+2Be_L/\epsilon^2$。对近似误差较大的点，直接由 $f$ 的全域有界性控制，因此无须证明任意阶截断 $\Psi_L$ 在全部网格点上的统一模界。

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

例外等势线由 $\Psi$ 作用于半径为 $r>1$ 的圆周得到，参数映射连续可微且导数有界。将圆周分成长度为 $O(1/N)$ 的 $N$ 个小角区间，各区间的像可分别包含于半径为 $O(1/N)$ 的小圆盘内，总面积为 $O(1/N)\to0$，故该等势线面积为零。所得等式作为局部可积函数的几乎处处恒等式已经足够进行后续面积积分测试及圆盘平均。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

固定有界集 $B$ 及测度 $\nu$ 的紧支撑 $K_0$。当 $z\in B,w\in K_0$ 时，$|z-w|$ 有统一有限上界。所以在 $|z-w|\ge1$ 处，$\log|z-w|$ 的绝对值有界；若距离小于一，由平移换元，

$$
\int_{B\cap\{|z-w|<1\}}|\log|z-w||\,dA(z)
\le2\pi\int_0^1(-\log t)t\,dt<\infty.
$$

将两部分积分估计相加，所得上界与 $w$ 无关。由 Tonelli 定理得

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

当 $r$ 充分接近一时，相应等势线测度的支撑及极限测度的支撑均包含于某个共同紧集 $K_0$。函数 $H_\varphi$ 在整个平面上可能无界，但可选取连续紧支撑截断 $\chi$，使其在 $K_0$ 上恒为一。则 $H_\varphi\chi$ 有界连续，且在各相关测度下的积分均与原积分相同。由 $\mu_r\rightharpoonup\mu$，

$$
\int H_\varphi\,d\mu_r\to\int H_\varphi\,d\mu
=\int U_\mu(z)\varphi(z)dA(z).
$$

另一方面，由第一题有 $U_{\mu_r}=\max(G,\log r)$ 几乎处处，而后者与 $G$ 的差一致不超过 $\log r\to0$，故该极限也等于 $\int G\varphi\,dA$。两个局部可积函数对任意光滑紧支撑测试函数的积分相同，故二者作为分布相等；由局部可积函数所定义分布的唯一性，知 $U_\mu=G$ 几乎处处成立。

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

由 Fubini，$U_\mu$ 在以 $z$ 为中心的圆盘上的平均为 $\int M_\epsilon(|z-w|)d\mu(w)$。因 $\mu$ 支撑紧，$0<\epsilon\le1$ 时被积函数有共同有限上界 $C_z$，对非负且随 $\epsilon\downarrow0$ 单调递增的 $C_z-M_\epsilon(|z-w|)$ 应用单调收敛，得原积分极限为 $U_\mu(z)$，允许负无穷。由第三题的几乎处处等式，这一平均也恰为 $G$ 的圆盘平均，连续性使其趋向 $G(z)$，故 $U_\mu(z)=G(z)$ 对每一点成立且为有限值。

若 $\mu$ 在点 $z$ 处具有正原子，则固定点 $z$ 时，对数核 $\log|z-w|$ 在原子处取值为负无穷，且其正部分有界，故位势必为负无穷，矛盾。因此 $\mu$ 无原子。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

分布恒等式 $\Delta_z\log|z-w|=2\pi\delta_w$ 给对于光滑紧支撑函数 $\varphi$，

$$
\int_{\mathbb C}\log|z-w|\Delta\varphi(z)dA(z)=2\pi\varphi(w).
$$

对 $w$ 用 $\mu$ 积分，第二题确保紧区域绝对积分可以交换，结合第四题 $U_\mu=G$，即 $\int G\Delta\varphi\,dA=2\pi\int\varphi\,d\mu$，所以 $\mu=(2\pi)^{-1}\Delta G$。

对 $p(z)=z^d$，有 $p^{\circ n}(z)=z^{d^n}$，故逃逸势 $G(z)=\log^+|z|$，填充集为闭单位圆盘。外部坐标为恒等，$\mu$ 即单位圆周均匀测度。对 $|z|>1$，圆周对数平均为 $\log|z|$；对 $|z|<1$，为零；若 $|z|=1$，由角度平移不变性，只须计算 $z=1$ 的位势。对 $1/2\le s<1$，Jensen 公式给 $\int\log|1-se^{it}|\,dm(t)=0$。又有 $|1-se^{it}|^2=(1-s)^2+4s\sin^2(t/2)\ge2\sin^2(t/2)$，且模不超过二。因此正部分有常数上界，负部分由可积的对数正弦核及常数支配；令 $s\uparrow1$ 由支配收敛知边界对数平均为零。因此其位势正好为 $\log^+|z|$。独立核对分布 Laplace：对圆盘外域应用 Green 公式，取足够大外圆使测试函数及其导数均为零。在内边界 $|z|=1$ 上，对外域的外法向指向圆心，函数 $\log|z|$ 的外法向导数为 $-1$ 且函数值为零，故 $\int\log^+|z|\Delta\varphi\,dA=\int_{|z|=1}\varphi\,ds=2\pi\int\varphi\,dm$，精确符合所给分布公式。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

上一章证明 $U_\mu(z)=G(z)$ 处处成立，并且 $G=0$ 在整个填充集 $K$ 上。对任意 $\nu\in\mathcal P(K)$，因为 $K$ 紧，$\log^+|z-w|$ 在 $K\times K$ 上由有限常数控制，故双重正部分积分有限。对于每个固定 $z\in K$，$\int\log|z-w|d\mu(w)=0$ 意味着内层负部分积分与正部分相等且有限。因此由 Tonelli 积分这些正负部分，其双重积分也相等且有限。两者相减得到 $\iint\log|z-w|d\nu(z)d\mu(w)=0$。特别取 $\nu=\mu$ 即 $\mathcal E(\mu)=0$，交叉能量的计算过程中没有发生未定义的 $\infty-\infty$。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

平滑核由径向概率密度 $\kappa_\epsilon=\rho_\epsilon*\check\rho_\epsilon$ 构造，它非负、总积分一、支撑于 $|u|\le2\epsilon$。在极坐标把它分成半径的概率平均，圆周对数平均为 $\log\max(|v|,r)$（距单一半径处的奇性不影响径向积分），显然不小于 $\log|v|$。若 $|v|>2\epsilon$，所有半径均小于 $|v|$，故平均恰等于 $\log|v|$。于是 $L_\epsilon(v)\ge\log|v|$，且对固定 $v\ne0$，充分小 $\epsilon$ 时等号成立。

对共同紧支撑中的差变量 $v=z-w$，核 $L_\epsilon(v)$ 具有统一有限上界（例如当 $0<\epsilon\le1$ 时，相关距离至多为支撑直径加二）。三种正测度配对 $(\nu,\nu),(\mu,\mu),(\nu,\mu)$ 的对数能量均为有限值，故对角线配对质量为零，且原对数核绝对可积。因此可取统一常数与 $|\log|v||$ 之和作为可积支配，由支配收敛定理知各配对下 $L_\epsilon$ 的积分均趋于原能量。由 Fubini 定理，平滑核积分恰等于对应两个平滑测度的能量（平滑密度紧支撑且有界，对数核绝对可积）。最后取实线性组合，得

$$
\mathcal E(\sigma_\epsilon)
=\mathcal E(\nu_\epsilon)+\mathcal E(\mu_\epsilon)-2\mathcal E(\nu_\epsilon,\mu_\epsilon)
\longrightarrow\mathcal E(\sigma).
$$

这里 $\mathcal E(\nu,\mu)$ 表示交叉对数能量，其值已由第一题证明为零。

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

利用 Hessian 的范数估计 $O(|v|^{-2})$ 及线段积分公式，知差的范数不超过某常数与 $|w|/|z|^2$ 的乘积，故 $\nabla U(z)=O(|z|^{-2})$。对圆盘应用 Green 公式，得到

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

依据近似恒等核的性质，左端的原积分（保留符号）趋于 $\int\varphi\,d\sigma$，因而对全部测试函数该积分均为零。由测度唯一性得 $\sigma=0$，即 $\nu=\mu$。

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

对 $\mu$ 积分，即得 $U(z)=m\log|z|+O(|z|^{-1})$。又 $U$ 局部可积且 $\Delta U=2\pi\mu$，由本章构造另有 $\Delta G=2\pi\mu$，故 $G-U$ 的分布 Laplace 为零。依 Weyl 引理得整平面调和函数 $H$，在几乎处处意义下等于 $G-U$。在共同支撑之外，$U,G$ 都连续，所以相应等式在那里逐点成立。于是

$$
H(z)=(1-m)\log|z|+c+o(1), \qquad c=\log|a_d|/(d-1).
$$

由整调和函数的平均值性质，半径为 $R$ 的圆周平均恒等于 $H(0)$。当 $R\to\infty$ 时，上式在该圆周上具有一致渐近估计，故平均值等于 $(1-m)\log R+c+o(1)$。若 $m\ne1$，则该量发散，与平均值恒定矛盾。因而 $m=1$，并得 $H(0)=c$。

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

若 $\mathcal E(\nu)=-\infty$，则其能量严格小于 $\mu$ 的能量。若其有限，取 $\sigma=\nu-\mu$，则该实符号测度总质量为零，且三个正测度配对的对数能量均有限，故可应用第109章的平滑 Dirichlet 能量非正定理及等号唯一性结论。因而

$$
0\ge\mathcal E(\sigma)
=\mathcal E(\nu)+\mathcal E(\mu)-2\mathcal E(\nu,\mu)
=\mathcal E(\nu)+c.
$$

等号当且仅当 $\sigma=0$，所以 $\nu=\mu$ 是唯一平衡概率，最大值为 $-c$。由定义，$\operatorname{cap}(K)=\exp(-c)=|a_d|^{-1/(d-1)}$。因为 $\mu$ 支撑在 $J$ 上，$J$ 上概率的最大能量至少为 $\mathcal E(\mu)=-c$，又 $\mathcal P(J)\subset\mathcal P(K)$，不可能更大，故两集合容量相等。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

$p(z)=z^2+3$ 的唯一临界点为零，轨道从 $0$ 到 $3$，再到 $12$。当实数 $t\ge3$，有 $p(t)=t^2+3\ge2t$，所以以后的实轨道至少几何增长，故临界点逃逸。由第98章的填充 Julia 集连通判据（所有有限临界点轨道均有界与填充集连通等价），$K$ 不连通。

该多项式首一且次数为二，故 $c=\log1/(2-1)=0$。由第四题，即使 $K$ 不连通，也有 $\operatorname{cap}(K)=e^0=1$，且平衡概率（Green 测度）的对数能量为 $-c=0$。该例说明，无须全局共形坐标即可确定不连通填充集的容量。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

固定像点 $z_0$，令方程 $p(w)-z_0=0$ 的不同根为 $w_1,\ldots,w_k$，重数为 $m_i$。围绕各根选两两不交的闭小圆盘，边界不含任何根。对 $z$ 足够靠近 $z_0$，Rouché 定理分别保证每盘内方程 $p(w)-z=0$ 的根数按重数保持 $m_i$；总数为 $d$，故所有根均处于这些盘内。对于像点取值的共同紧集，根均在一个固定紧集内（多项式模随 $|w|\to\infty$ 趋于无穷）。任意连续测试在该根集上一致连续。当小圆盘半径趋零，每个盘内 $f$ 的变化任意小，乘以 $m_i$ 求和即可证明计重根和连续于 $z_0$。

因此对紧支撑正概率测度 $\lambda$，将计重根和关于变量 $z$ 以 $\lambda$ 积分，得到共同紧前像集上连续实函数的有界正线性泛函。由 Riesz 表示定理知其对应于有限正测度 $p^*\lambda$，并满足所给测试积分公式。取恒等于一的测试函数，计重根数恒为 $d$，而 $\lambda$ 的总质量为一，故 $(p^*\lambda)(\mathbb C)=d$。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

因式分解给 $p(v)-z=a_d\prod_{p(w)=z}(v-w)^{m_w(z)}$，所以计重对数和等于 $\log|p(v)-z|-\log|a_d|$，允许根处出现负无穷。对固定 $v$，先取连续测试 $\log|v-w|\vee(-M)$ 并使用第一题回拉式。共同紧支撑给这些测试统一有限上界，令 $M\uparrow\infty$，对上界减去截断测试所得非负递增函数应用单调收敛，得到原始对数核的积分和，故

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

迭代 $q_n$ 的次数为 $d^n$，首项系数满足 $A_1=a_d$ 及 $A_{n+1}=a_d A_n^d$，所以 $A_n=a_d^{1+d+\cdots+d^{n-1}}$，其归一化对数为

$$
d^{-n}\log|A_n|=\frac{\log|a_d|}{d-1}(1-d^{-n})=c(1-d^{-n}).
$$

对固定逃逸点 $z_0$，设 $\nu_n=d^{-n}\sum_{q_n(w)=z_0}m_w^{(n)}(z_0)\delta_w$。由根因子分解立得

$$
U_{\nu_n}(v)=d^{-n}\log|q_n(v)-z_0|-c(1-d^{-n}).
$$

因为每个前像 $w$ 都满足 $G(w)=d^{-n}G(z_0)>0$，其支撑包含于 $\{G\le G(z_0)\}\cap(\mathbb C\setminus K)$。由 Green 函数的无穷远增长，前一个集合紧，故概率序列一致紧。若子列弱收敛为 $\lambda$，在共同紧集上测试有界的连续 $G$，有 $\int Gd\lambda=\lim d^{-n}G(z_0)=0$。由 $G\ge0$ 和 $G=0$ 的集合恰为 $K$，$\lambda$ 支撑于 $K$。又所有 $\nu_n$ 支撑于闭集 $\mathbb C\setminus\operatorname{int}K$，极限仍在该集，所以 $\lambda$ 实际支撑于 $J=K\setminus\operatorname{int}K$。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

若 $v\in K$，则 $q_n(v)\in K$，而 $z_0\notin K$。由紧性存在常数 $0<D_-\le|q_n(v)-z_0|\le D_+<\infty$，且两常数对任意 $v\in K,n\ge1$ 一致有效（$D_-$ 为目标点到紧集的距离，$D_+$ 为目标点到 $K$ 的最大距离）。利用第三题的位势公式得 $U_{\nu_n}(v)\to-c$ 在 $K$ 上一致成立。

从任意子列取弱收敛子列至 $\lambda$，上题给 $\lambda\in\mathcal P(K)$。固定 $v\in K$，将对数核从下截断为 $\log|v-w|\vee(-M)$。因为截断后的函数连续且在共同紧支撑上有界，它的积分按弱收敛趋于 $\lambda$ 对应的积分；又截断函数始终不小于原核，所以

$$
-c=\lim_j U_{\nu_{n_j}}(v)
\le\int(\log|v-w|\vee(-M))d\lambda(w).
$$

令 $M\to\infty$，截断核具有统一有限上界。由该上界减去截断核，所得非负函数单调递增，故由单调收敛得到 $U_\lambda(v)\ge-c$。此式对每个 $v\in K$ 成立，配合对数核的统一正部分上界，给 $\mathcal E(\lambda)=\int U_\lambda\,d\lambda\ge-c$，且该能量有限。上一章的平衡定理说明在 $K$ 的概率中最大能量正好是 $-c$，唯一取到者为 $\mu$。因此 $\lambda=\mu$。由于任意子列都可抽取有唯一极限 $\mu$ 的进一步子列，原概率序列整体弱收敛至 $\mu$。

若 $z_0\in K$，则第一步使用的严格正下界 $\operatorname{dist}(z_0,K)>0$ 不成立。迭代点 $q_n(v)$ 可能任意接近 $z_0$，甚至恰等于该目标点，故对数项在 $K$ 上不再具有统一有限下界，不能直接应用上述论证。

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

根为 $\pm i\sqrt3$，各具重数二（因 $w^2+3$ 的两根均为单根），故 $\nu_2=(2\delta_{i\sqrt3}+2\delta_{-i\sqrt3})/4$。第一、二步的不同根数均小于 $d^n$，因此不能用连通外域情形的“存在 $d^n$ 个不同前像”的计数描述这些前像。又由上一章的临界轨道判据，此填充集 $K$ 不连通，故需采用计重构造。一般等分布定理中的 $\nu_n$ 必须以根重数为权，并以 $d^n$ 归一化，才能保证其为概率测度且满足对数位势的因式分解恒等式。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

若 $p(z+\zeta)-p(z)=A\zeta^k+O(\zeta^{k+1})$、$q(p(z)+u)-q(p(z))=Bu^\ell+O(u^{\ell+1})$，$AB\ne0$，则代入得到合成的最低次非零项 $BA^\ell\zeta^{k\ell}$，故 $e_{q\circ p}(z)=e_q(p(z))e_p(z)$。次数为 $d$ 的多项式 $p$ 的导函数 $p'$ 次数为 $d-1$，其总零点重数为 $d-1$；若 $e_p(z)=d$，则 $p'$ 在此点已具有重数 $d-1$，因此这种点至多一个。若 $e_{p^{\circ2}}(z)=d^2$，两个局部次数 $e_p(z),e_p(p(z))$ 必同时为 $d$，唯一性迫使 $p(z)=z$。这意味着 $p(w)-z=a_d(w-z)^d$，$z$ 为例外点，与假设矛盾。因此 $p^{\circ2}$ 的两个局部因子中至少一个不超过 $d-1$，乘积最多 $d(d-1)<d^2$。单次 $p$ 局部次数仍可能达到 $d$（只要该全次数临界点不固定），所以换成二次迭代才能在一般无例外情形确保严格指数差。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

若不存在统一的 $\delta$，则可对每个 $n$ 选取 $z_n\in K$，使方程 $q(w)-q(z_n)$ 在半径为 $1/n$、以 $z_n$ 为中心的圆盘内计重至少有 $m+1$ 个根。由紧性可取子列 $z_n\to z_*\in K$。在 $z_*$ 周围取固定圆盘，使其仅包含 $q(w)-q(z_*)$ 的根 $z_*$ 且边界上无根。该边界上多项式的模具有严格正下界。因 $q(z_n)-q(z_*)\to0$，Rouché 定理表明充分大的 $n$ 时 $q(w)-q(z_n)$ 在该圆盘中的计重根数为 $e_q(z_*)\le m$。然而上述 $\ge m+1$ 个计重根因中心趋于 $z_*$、半径趋于零而全位于该圆盘内，矛盾。这里的根数为 Rouché 定理给出的计重根数；发生零点合并时不能以不同根的数目替代。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

取上一题的 $\delta$，令 $r_0\le\min(1,\delta/2)$，$\kappa=1/(8D)$。给定中心 $z\in K$ 和半径 $r\le r_0$，按重数写 $q(w)-q(z)=a\prod_{\ell=1}^D(w-w_\ell)$。从 $(r/2,r)$ 中删除 $D$ 个以 $|w_\ell-z|$ 为中心、半径 $\kappa r$ 的闭区间，总删除长度不超过 $2D\kappa r=r/4<r/2$，所以存在未删除的 $t$。对 $|w-z|=t$，每个根因子模至少 $\kappa r$，而距中心至少 $\delta$ 的远根因子模还大于等于 $\delta/2$。近根个数 $k\le m$，故

$$
|q(w)-q(z)|\ge |a|(\kappa r)^k(\delta/2)^{D-k}
\ge |a|\min(\kappa,\delta/2)^D r^m.
$$

记上一估计中的正常数为 $C$。若 $|\zeta-q(z)|<Cr^m$，则将 $q(w)-q(z)$ 作常数扰动 $q(z)-\zeta$，其扰动模严格小于圆周上原多项式的模。故由 Rouché 定理知两多项式在圆盘内的计重根数相同。原多项式具有根 $z$，故扰动后的多项式亦在盘内有根，而此圆盘包含于 $B(z,r)$，因此 $B(q(z),Cr^m)\subset q(B(z,r))$。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

缩小常数使 $C\le1,r_0\le1$，令 $s_0=r\le r_0$、$s_n=Cs_{n-1}^m$（$n\ge1$）。因为 $s_n\le s_{n-1}$，每次仍在一致半径范围内；又 $q^{\circ n}(z)\in K$，归纳可将引理逐次用于前一步所得内圆盘，故 $q^{\circ n}(B(z,r))\supset B(q^{\circ n}(z),s_n)$。递推取对数，给

$$
\log s_n=m^n\log r+\frac{m^n-1}{m-1}\log C
\ge-m^n\left(|\log r|+\frac{|\log C|}{m-1}\right)
$$

（$m\ge2$）。从而 $s_n\ge e^{-Am^n}$。若该像同时落在半径 $e^{-\epsilon D^n}$ 的圆盘中，通过比较直径，$e^{-Am^n}\le e^{-\epsilon D^n}$，即 $A(m/D)^n\ge\epsilon$，当 $m<D$、$n\to\infty$ 时不可能对无限多个 $n$ 成立。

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

上述极坐标积分包含中心对数奇性，但仍为有限值。因此先固定 $\delta$ 应用截断位势的一致收敛，再令 $\delta\downarrow0$ 使两端的截断误差趋于零，得到局部 $L^1$ 收敛。若 $\eta$ 有原子，则其位势可能在原子处取负无穷，但上述统一面积积分界仍保证局部可积性，故论证不受影响。截断函数当 $\delta\downarrow0$ 时逐点递减，亦表明未截断的位势为上半连续函数。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

记 $D=d^2$、$q=p^{\circ2}$。每个计重前像 $w$ 满足 $G(w)=D^{-n}G(a)$，故支撑于 $\{G\le G(a)\}$；$G$ 在无穷远按 $\log|z|+c$ 增长，所以这是紧集。任一弱收敛子列极限 $\lambda$ 满足 $\int G\,d\lambda=\lim_nD^{-n}G(a)=0$（限制到共同紧集测试），因 $G\ge0$ 且零集正好为 $K$，故其支撑于 $K$。$q$ 的首项系数 $a_q=a_d^{d+1}$，从而 $\log|a_q|/(D-1)=\log|a_d|/(d-1)=c$。迭代 $q^{\circ n}$ 的首项系数是 $a_q^{1+D+\cdots+D^{n-1}}$，除以 $D^n$ 后对数模为 $c(1-D^{-n})$。因式分解 $q^{\circ n}(v)-a$ 为首项系数与全部计重前像根因子的乘积，取对数模、再除以 $D^n$ 得 $u_n(v)=U_{\nu_n}(v)+c(1-D^{-n})$。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

若 $U_\lambda(v_0)+c<0$、$v_0\in K$，由第一题的局部位势性质及上半连续性，可选 $\epsilon>0,r>0$，使 $U_\lambda+c\le-\epsilon$ 在 $B(v_0,2r)$ 上成立，且 $r$ 小于一致圆盘像半径阈值。若 $\nu_{n_j}\Rightarrow\lambda$，第一、二题给 $u_{n_j}\to U_\lambda+c$ 于局部 $L^1$。$u_{n_j}$ 为多项式模对数的正倍数，是次调和函数。对 $v\in B(v_0,r)$，面积平均给

$$
u_{n_j}(v)\le
-\epsilon+\frac1{\pi r^2}\int_{B(v_0,2r)}|u_{n_j}-U_\lambda-c|\,dA.
$$

由于最后一项积分趋于零，故当 $j$ 充分大时，右端至多为 $-\epsilon/2$，且对所有 $v\in B(v_0,r)$ 一致成立。取指数可知整个像 $q^{\circ n_j}(B(v_0,r))$ 包含于半径为 $e^{-\epsilon D^{n_j}/2}$、中心为 $a$ 的闭圆盘。另一方面，上一章已证明这个像至少含一个半径为 $e^{-Am^{n_j}}$ 的圆盘，其中 $m=d(d-1)<D$，且常数 $A$ 与 $j$ 无关。比较直径得到 $A(m/D)^{n_j}\ge\epsilon/2$，充分大时不可能成立。由此排除了极限位势在 $K$ 上的严格负偏差。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

任一弱极限 $\lambda$ 为 $K$ 上概率，上一题给 $U_\lambda\ge-c$。因 $K$ 紧，对各 $v,w\in K$ 对数核统一有界于上，故可对 $\lambda$ 积分（负部分也由位势下界和正部分有界控制），得到 $\mathcal E(\lambda)=\int U_\lambda\,d\lambda\ge-c$。第110章的能量最大值为 $-c$，唯一最大者是平衡概率 $\mu$，所以 $\lambda=\mu$。任何子列均可取弱收敛子列且极限为 $\mu$，因此偶数序列整体收敛。设不同第一层根 $b_i$ 的重数为 $m_i$，则 $p^*\delta_a=\sum_i m_i\delta_{b_i}$、$\sum_i m_i=d$。计重根重数复合相乘，从而

$$
d^{-(2n+1)}(p^{\circ(2n+1)})^*\delta_a
=\sum_i(m_i/d)D^{-n}(q^{\circ n})^*\delta_{b_i}.
$$

对所有有限目标 $b_i$，偶数次迭代的前像等分布结论均已证明（此处假定 $p$ 无有限例外点）。这些概率测度的有限凸组合亦趋于 $\mu$。因此整个序列弱收敛，且所得极限测度 $\lambda$ 支撑于 Julia 边界。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

有有限例外点 $b$ 时，第100章给 $p(z)=b+a_d(z-b)^d$。选 $\alpha^{d-1}=a_d$，令 $w=\alpha(z-b)$，则新坐标中的映射为 $w^d$。目标 $a\ne b$ 对应 $A=\alpha(a-b)\ne0$，因此 $n$ 次前像在新坐标中是次数 $N=d^n$ 的根 $|A|^{1/N}e^{i(\arg A+2\pi k)/N}$（$0\le k<N$），均单根。其共同半径趋于一，相位整体偏移 $\arg A/N\to0$。对共同紧圆盘上的连续测试函数，由一致连续性，替换半径为一、偏移为零的误差趋零；随后等分角的平均趋于圆周积分（均匀 Riemann 和）。因此经验概率趋于单位圆归一化弧长。新坐标中的 Green 函数为 $\log^+|w|$，其分布 Laplace 除以 $2\pi$ 为归一化弧长；换回原坐标，$p^{\circ n}(z)=b+\alpha^{-1}w^{d^n}$ 给 $G_p(z)=\log^+|\alpha(z-b)|$，且仿射共轭将原填充集映为闭单位圆盘。由对数能量中的平移不变性及线性缩放公式，任一概率的变换前后能量相差相同常数 $\log|\alpha|$，因此单位圆归一化弧长之逆像测度恰为原填充集上的唯一平衡概率。若 $a=b$，所有迭代前像皆为 $b$，重数为 $d^n$，经验概率恒 $\delta_b$，与支撑于非退化 Julia 圆的平衡概率不同，必须排除。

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

由有界连续测试函数确定概率测度的唯一性，得 $p_\#\lambda=\lambda$。对于 $p(z)=z^2-1$，不动点方程为 $a^2-a-1=0$，例如取根 $a=(1+\sqrt5)/2$。该根非零，且 $p(-a)=a$，故 $a$ 的两个前像为 $a,-a$，且均为单根。$\delta_a$ 为不变概率，但取有界连续非负函数 $f$ 满足 $f(a)=0,f(-a)=1$，则 $\mathcal Lf(a)=1/2$，从而 $\int\mathcal L f\,d\delta_a\ne\int f\,d\delta_a$，所以它不是平衡概率。因此前推不变性严格弱于计重前像平均的平衡性。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

若 $\lambda$ 为平衡概率，对于任一有界连续 $f$，由 $\mathcal L$ 保持有界连续函数及迭代积分等式，有 $\int f\,d\lambda=\int\mathcal L^nf\,d\lambda$。当没有有限例外点时，Brolin 定理给所有有限 $z$ 的点态极限 $\mathcal L^nf(z)\to\int f\,d\mu_p$；又各像统一被 $\|f\|_\infty$ 控制。支配收敛给 $\int f\,d\lambda=\int f\,d\mu_p$，故两个概率相同。若唯一有限例外点为 $b$，则其完全不变性给 $\mathcal L^nf(b)=f(b)$，其余有限点仍有同样的 Brolin 极限。令 $s=\lambda(\{b\})$，支配收敛得

$$
\int f\,d\lambda=s f(b)+(1-s)\int f\,d\mu_p.
$$

故 $\lambda=s\delta_b+(1-s)\mu_p$。反之，两种基本概率均满足平衡积分关系，其凸组合也满足该关系。由于测试函数有界且逐点极限对全平面上的有限非例外点成立，证明不需要假定测度具有紧支撑。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

$K_p$ 为有界轨道集，若 $p(z)\in K_p$ 则 $z$ 的整条轨道有界，反向显然，故 $p^{-1}(K_p)=K_p$。若 $z\in\operatorname{int}K_p$，一个开邻域在 $K_p$ 内，由非常数全纯函数的开映射性质，其像是包含 $p(z)$ 且含于 $K_p$ 的开集，故 $p(z)\in\operatorname{int}K_p$。若 $p(z)\in\operatorname{int}K_p$，这个开集的前像开且含于 $K_p$，故 $z$ 为内点。相减即 $p^{-1}(J_p)=J_p$。多项式满射，因此 $p(J_p)=J_p$。所以 $\mathcal L$ 对 $C(J_p)$ 函数可直接求前像平均；局部根和证明连续性同样适用。所有 $z\in J_p$ 都不是例外点（例外点位于填充集内部）。取 $f\in C(J_p)$ 的有界连续延拓，Brolin 定理给 $\mathcal L^nf(z)\to\int f\,d\mu_p$，由于全部前像及极限支撑于 $J_p$，结果不依赖延拓。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

设 $z=e^{i\theta}$，其 $d$ 个前像为 $e^{i(\theta+2\pi j)/d}$，$0\le j<d$。于是

$$
\mathcal Le_k(z)=e^{ik\theta/d}\,\frac1d\sum_{j=0}^{d-1}e^{2\pi ikj/d}.
$$

若 $d\mid k$，几何和为 $d$，得到 $e_{k/d}(z)$；否则该和为零。反复应用得，当 $d^n\mid k$ 时，$\mathcal L^ne_k=e_{k/d^n}$，否则为零。对任意有限三角多项式 $\sum_{|k|\le M}a_ke_k$，若 $d^n>M$，则只有整数频率 $k=0$ 可被 $d^n$ 整除。因此其转移算子迭代结果恒为常数 $a_0$，即该三角多项式关于归一化弧长测度的积分。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

由 $p_\#\mu_p=\mu_p$，有 $\|Uf\|_2^2=\int |f(p(z))|^2d\mu_p(z)=\int|f|^2d\mu_p$，故 $U$ 为等距算子，且在 $L^2$ 等价类上定义良好。对连续 $f$，由原像平均的概率权重及 Cauchy–Schwarz 不等式，$|\mathcal Lf|^2\le\mathcal L|f|^2$；再应用平衡关系积分，得 $\|\mathcal Lf\|_2\le\|f\|_2$。连续函数在 $L^2$ 中稠密，故该算子唯一延拓为压缩算子。对连续函数 $f,g$，由平衡关系及乘法恒等式，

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

先令 $n$ 趋于无穷，再令 $\epsilon$ 趋零，得到所有 $L^2$ 函数的强收敛结论。由第一题，$\langle f,U^ng\rangle=\langle\mathcal L^nf,g\rangle\to(\int f)\overline{(\int g)}$，即混合性。取集合的指标函数 $f=\mathbf1_A,g=\mathbf1_B$，得 $\mu_p(A\cap p^{-n}(B))\to\mu_p(A)\mu_p(B)$。若 $A$ 在 $p$ 下模零集不变，则取 $B=A$ 时左侧恒为 $\mu_p(A)$，故 $\mu_p(A)=\mu_p(A)^2$，即遍历性。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

令 $\mathcal B_n$ 由 $p^{-n}(B)$（$B$ 为 Borel 集）及环境完成测度空间中的所有零测集生成。任一 $U^nf=f\circ p^{\circ n}$ 是 $\mathcal B_n$ 可测。反向所有原像生成事件的指标函数都可写成 $U^n\mathbf1_B$（原像族是 $\sigma$ 代数，加入零集并不改变 $L^2$ 等价类），其线性组合在 $L^2(\mathcal B_n)$ 中稠密。由于等距 $U^n$ 的像闭，得 $\mathcal H_n=U^nL^2=L^2(\mathcal B_n)$。由第一题 $\mathcal L^n=(U^n)^*$、$\mathcal L^n U^n=I$，因此 $Q_n=U^n\mathcal L^n$ 自伴，且 $Q_n^2=U^n(\mathcal L^n U^n)\mathcal L^n=Q_n$。它的值域包含于 $\mathcal H_n$，而它作用于 $U^nf$ 给自身，故像正好为 $\mathcal H_n$。因此它是该闭子空间的正交投影，也就是 $L^2$ 条件期望。

上述稠密性可进一步由如下事实直接验证：与某个 Borel 原像事件仅差环境零测集的事件族构成 $\sigma$ 代数（原像与补、可数并相容），包含原像代数和全部环境零测集，且本身包含于 $\mathcal B_n$。故每个 $\mathcal B_n$ 事件模零集均等于一个 Borel 原像事件。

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

投影范数单调非增且非负，故此差趋零，$Q_nf$ 为 Cauchy 序列，收敛于 $q$。固定 $n$，充分晚的投影值均属于闭子空间 $\mathcal H_n$，故 $q$ 属于全部子空间的交集。交集中的任一向量 $v$ 均满足 $\langle f-Q_nf,v\rangle=0$，取极限可知 $f-q$ 与交集正交，故 $q$ 即交集上的正交投影。在当前测度空间中，该投影等于常数积分。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

幂映射满足 $U^ne_k=e_{d^nk}$；第114章证明 $\mathcal L^ne_k=e_{k/d^n}$ 当 $d^n\mid k$，否则为零。因此 $Q_ne_k=e_k$ 若 $d^n\mid k$，否则零。对于 $f\in L^2(\mathbb T)$、Fourier 系数 $(a_k)_{k\in\mathbb Z}$，由 Parseval（及算子有界延拓）得到

$$
\|\mathcal L^nf-a_0\|_2^2
=\sum_{\substack{k\ne0\\d^n\mid k}}|a_k|^2
\le\sum_{|k|\ge d^n}|a_k|^2\to0.
$$

Fourier 系数的平方可和性保证级数尾项之和趋零，且 $a_0=\int f$。由此直接得到转移算子的强收敛结论。同一表达式也是 $Q_nf$ 的非零频率能量，反映了投影仅保留由第 $n$ 次幂映射确定的频率。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

令 $R=|a|^{-1/(d-1)}$，则 $|p(z)|/R=(|z|/R)^d$。迭代后 $|p^{\circ n}(z)|=R(|z|/R)^{d^n}$，故填充 Julia 集为闭圆盘 $|z|\le R$，Julia 集为其圆周。由逃逸 Green 函数定义，

$$
G(z)=\log^+(|z|/R).
$$

圆周上的 Green 平衡测度是归一化均匀角测度（圆外位势为 $\log|z|$，圆内为 $\log R$）。圆周上的导数模为 $d|a|R^{d-1}=d$，故 $\chi_\mu(p)=\log d$。唯一临界点零的重数为 $d-1$，且 $G(0)=0$；临界高度公式亦给出 $\log d$。最高次系数改变了填充集半径，但不改变在相应平衡测度下的圆周导数模。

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

级数的每一项均非负。由 $x_k\ge c$，各对数项至多为 $\log(1+1/c)$，且系数之和为 $1/2$，故得到题设区间。由于唯一临界点为零，相应 Lyapunov 指数满足

$$
\log2+\tfrac12\log c\le\chi_\mu(p)
\le\log2+\tfrac12\log c+\tfrac12\log(1+1/c).
$$

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

由链式法则得 $(p^{\circ m})'=\prod_{j=0}^{m-1}(p'\circ p^{\circ j})$。将 $p'$ 按计重临界点 $c$ 分解，则每个 $j,c$ 对应的因子为常数乘以 $p^{\circ j}(z)-c$。该多项式具有 $d^j$ 个计重根 $w$；由 Green 函数动力关系 $G(p^{\circ j}(w))=d^jG(w)$ 可得 $G(w)=d^{-j}G(c)$。因此该因子的全部根的高度之和为 $G(c)$，对全部 $c$ 及 $j$ 求和即得 $m\sum_cG(c)$。若同一点为多个因子的根，则乘积在该点的零点阶数等于各因子零点阶数之和，故上述逐因子求和已正确处理重数。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

首先 $\log|p'|$ 由全局位势可积，而且 $\mu$ 无原子。每个迭代导数的零点是有限集，平衡测度赋零质量，在其他点链式法则给

$$
\log|(p^{\circ m})'|=\sum_{j=0}^{m-1}\log|p'|\circ p^{\circ j}.
$$

由不变性，右侧各函数仍可积，且其积分均为 $\int\log|p'|d\mu$。故左侧几乎处处等于可积函数，积分为 $m\int\log|p'|d\mu$。零点处的对数取负无穷，但这些点构成零测集，不影响 $L^1$ 等价类及积分，因此无需假设无临界点。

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

由归纳假设，$\mu(B)=d^{-(n-1)}$。完整词集为 $A_{i_0}\cap p^{-1}(B)$，故其 $\mu$ 质量为 $d^{-1}\mu(B)=d^{-n}$。任何包含零标签 $A_0$ 的有限词均包含于若干零测集原像的并，由不变性知其质量为零。因此长度 $n$ 的分割有 $d^n$ 个等概率的正测度原子，Shannon 熵为 $-d^n d^{-n}\log(d^{-n})=n\log d$，熵率为 $\log d$。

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

各项相加得到 $\pi(d^n-1)/(d-1)$。当 $j=0$ 时，恒等映射对应的面积为 $\pi$，亦包含在该公式中。若 $R'=1$，所有迭代均位于单位盘内的参数区域恰为单位盘，故在此例中正文面积上界取等号。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

令 $S$ 是按基数最大、两两 Bowen 距离至少 $\varepsilon$ 的点集。若某点 $z$ 不在任何中心的开 Bowen 球内，则 $d_n(z,w)\ge\varepsilon$ 对所有 $w\in S$，因而可将 $z$ 加入 $S$，与基数最大矛盾。故开球覆盖。按中心任意固定编号，将所有点赋给包含它的第一个球，得到 Borel 中心编号。

设两点具有相同中心和相同零标签掩码。由三角不等式，$d_n(z,w)<2\varepsilon$。在掩码为一的位置，两点均属于 $K_0$，标签相同；在掩码为零的位置，两点均属于某个 $K_i$、$i\ge1$。若属于不同非空紧集，则相应迭代点的距离至少为两紧集之间的距离，大于 $2\varepsilon$，矛盾。因此各位置的标签一致，轨迹词由中心编号和零标签掩码共同确定。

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

因此可以在上述固定紧集内对 $G(p^{\circ n}(w))$ 使用统一上界。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

由 $p^{\circ n}(z)=z^{d^n}$ 可知 $G(z)=\log^+|z|$。实函数 $s\mapsto\log^+s$ 在 $s\ge0$ 上的 Lipschitz 常数为一：当 $s\le1$ 时恒为零，当 $s>1$ 时导数为 $1/s\le1$，跨越分界点时由分段估计得到同一上界。再由反向三角不等式 $||z|-|w||\le|z-w|$，得 $|G(z)-G(w)|\le|z-w|$ 对所有 $z,w$ 成立。另一方面，正文在半径 $R+1$ 的圆盘上估计 $p'$；取 $R=1$，相应导数的最小上界为 $d\,2^{d-1}$，由此所得指数 $\alpha=\log d/\log(d\,2^{d-1})<1$ 小于该例精确的 Lipschitz 正则性指数。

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

重标半径并对一般中心使用支撑交点和双倍半径；对剩余直到一的较大半径用总质量一增大常数，就得所需的统一球质量界。若 $z\in J$ 的某开邻域中 $\mu$ 质量为零，缩小为圆盘则 $\Delta G=0$ 在其中，Weyl 引理和连续性给调和性。由 $G\ge0,G(z)=0$ 及强最小原理，$G$ 在盘中恒为零；但 $z$ 为填充集边界，任意盘包含 $G>0$ 的逃逸点，矛盾。故平衡测度支撑为全部 $J$。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

令 $(E_i)$ 为集合 $E$ 的一个可数覆盖，$\operatorname{diam}E_i=d_i\le\delta\le1/2$。若 $d_i>0$，选 $z_i\in E_i$，有 $E_i\subset B(z_i,2d_i)$，故由质量界 $\mu^*(E_i)\le C_8(2d_i)^\alpha$。若 $d_i=0$ 且非空，$E_i$ 是单点，其测度为零（也可用质量界令半径趋零），空集同样零。因此由外测度次可加性，

$$
\mu(E)\le\sum_i\mu^*(E_i)\le 2^\alpha C_8\sum_i d_i^\alpha.
$$

对全部允许的覆盖取下确界，再令 $\delta\downarrow0$，可得 Hausdorff $\alpha$ 阶测度至少为 $\mu(E)/(2^\alpha C_8)>0$（采用直径幂和的规范化）。故 $\dim_H E\ge\alpha$。取 $E=J$ 时 $\mu(J)=1$，得到相同下界。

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

当 $s<\alpha$ 时，所得上界为 $1+sC_8/(\alpha-s)$，再对 $z$ 积分即得能量界。若 $s\ge\alpha$，上述上界积分发散，只表明该估计不能建立能量有限性；实际球质量可能具有比 $r^\alpha$ 更快的衰减率，因此不能据此断言实际 Riesz 能量发散。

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

同时 $D^{-n-1}<(s/s_0)^\kappa\le D^{-n}$，故 $\mu(V_s)$ 具有 $s^\kappa$ 的固定正倍数上下界。圆盘包含给出 $V_{r/C}\subset B(a,r)\subset V_{r/c}$（半径充分小时），故存在正常数 $C_1,C_2$ 使 $C_1 r^\kappa\le\mu(B(a,r))\le C_2r^\kappa$。取对数，得到 $\log\mu(B(a,r))=\kappa\log r+O(1)$；除以 $\log r\to-\infty$ 即得极限 $\kappa$。双边估计仅表明归一化质量在两个正常数之间，允许振荡，故不能确定归一化质量本身的极限。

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

当 $c\downarrow2$ 时，此点的局部维数从下方趋于 $1/2$，与 Chebyshev 模型 $z^2-2$ 的端点相符。上述结论仅涉及该点的局部测度维数，并未确定整个 Julia 集的 Hausdorff 维数。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

对 $z\in V_{s_0|\lambda|^{-n}}$，逆分支迭代给 $z=f^{\circ n}(w)$、$w\in V_{s_0}$，且 $G(z)=D^{-n}G(w)\le D^{-n}\sup_{V_{s_0}}G$。选择与 $|\phi(z)|$ 相当的基本离散尺度并使用 $|\phi(z)|\asymp|z-a|$，得到 $G(z)\le C|z-a|^\kappa$。

因 Julia 点 $a$ 是填充集的边界，取 $w\in V_{s_0}\setminus K$，故 $G(w)>0$。沿 $z_n=f^{\circ n}(w)$，有 $|z_n-a|\asymp|\lambda|^{-n}$，以及 $G(z_n)=D^{-n}G(w)$。因此对任意 $\eta>0$，

$$
\frac{G(z_n)}{|z_n-a|^{\kappa+\eta}}
\ge C'|\lambda|^{n\eta}\to\infty.
$$

因此增长指数不能提高至 $\kappa+\eta$。上述证明比较的是 $G(z)-G(a)=G(z)$ 与到固定点的距离；邻域上的 Hölder 连续性则要求对任意两点 $z,w$，用 $|z-w|^\kappa$ 控制函数值之差。后者为更强的条件（当 $\kappa>1$ 时，在连通开域上的此类 Hölder 估计甚至意味着函数恒定），故两者不可混同。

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

取对数可得 $-\log160\le \log\mu(B(x,r_n))+n\log4\le\log16$。两侧界均与 $n$ 及 Julia 集上的具体点无关。

</div>
<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

因为 $F'(z)=(p^{\circ m})'(z)$ 在 $J$ 上非零，其链式乘积的第一因子 $p'(z)$ 也非零。由紧性和完全不变性，存在 $0<L\le U<\infty$ 使 $L\le|p'(z)|\le U$ 对所有 $z\in J$ 成立。写 $N=mn+j$、$0\le j<m$，链式法则给

$$
\log|(p^{\circ N})'(x)|-\log|(p^{\circ mn})'(x)|
=\sum_{k=mn}^{mn+j-1}\log|p'(p^{\circ k}(x))|.
$$

该差的绝对值至多为 $m\max(|\log L|,|\log U|)$。由于 $mn/N\to1$，若子序列 $1/(mn)\log|(p^{\circ mn})'|$ 存在极限，则完整的归一化增长序列亦趋于同一极限。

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

上述量刻画指定测度的球质量衰减指数；集合的 Hausdorff 维数则由任意小直径覆盖的代价确定，不依赖所选测度，也不是仅在一个点处计算的量。因此这两种维数一般不能等同。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

若 $x_n\to x$，对任意 $y\in B(x,r)$ 有 $|x-y|<r$，故对充分大的 $n$，有 $y\in B(x_n,r)$。于是 $\mathbf1_{B(x,r)}(y)\le\liminf_n\mathbf1_{B(x_n,r)}(y)$。由 Fatou 引理，$\nu(B(x,r))\le\liminf_n\nu(B(x_n,r))$，即下半连续性。若两条幂界对全部有理半径 $0<q<r_0$ 成立，取有理数列 $q_k\uparrow r<r_0$。由 $B(x,q_k)\uparrow B(x,r)$ 和测度对递增集合的连续性，两条幂界取极限即得任意实半径的结论。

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

由于 $A^{-1}(B(Ax,r))=B(x,r/|a|)$，有 $(A_\#\nu)(B(Ax,r))=\nu(B(x,r/|a|))$。若原空间中对应点的局部维数为 $s$，则

$$
\frac{\log (A_\#\nu)(B(Ax,r))}{\log r}
=\frac{\log\nu(B(x,r/|a|))}{\log(r/|a|)}\,
\frac{\log(r/|a|)}{\log r}\longrightarrow s.
$$

原满测点集的像在推前测度下仍为满测集，故精确维数保持。第116章表明共轭多项式的 Green 测度为此推前，且导数模在对应点相同，因而一致膨胀性和测度维数均保持。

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

上述近似点均为实数，并位于相应嵌套区间中；区间直径趋零，故极限即为 $x_\omega$。若只在实区间内建立收缩性，仅能构造由实编码点组成的不变紧集，而不能排除非实填充点。本题利用复圆盘上的统一收缩性，证明任意复填充点均可由实点逼近。

</div>
<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

若两个不同串的前 $n$ 符号相同而下一符号不同，则两编码点处于 $f_w(I_+)$ 与 $f_w(I_-)$，二者不交（$f_w$ 单射且一级区间不交），故单射。任意 $z\in K=J$ 有编码由第122章证明，所以满射。前 $n$ 符号相同的点距离不超过 $2\beta q^n$，说明连续。符号空间紧、目标 Hausdorff，连续双射为同胚。再由逆分支恒等式 $p\circ f_{\omega_1}=\operatorname{id}_{I}$（限制于实区间 $I$），取嵌套极限得 $p(x_\omega)=x_{\mathrm{shift}\omega}$，即动力共轭。Green 测度在长度三的圆柱上的质量为 $2^{-3}=1/8$，所以指定 $+,-,+$ 的概率为 $1/8$。

</div>
<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

每个 $\log|f_\pm'|$ 的导数绝对值至多 $L_0=1/[2(c-\beta)]$。对复合逆分支，

$$
\log|f_w'(x)|=\sum_{j=1}^n\log|f_{w_j}'(f_{w_{j+1}\cdots w_n}(x))|.
$$

各尾部复合映射的 Lipschitz 常数至多为 $q^{n-j}$，故两点处上述对数导数之差的绝对值不超过 $L_0|x-y|\sum_{j=1}^nq^{n-j}\le 2\beta L_0/(1-q)$。几何级数的上界与 $n$ 无关，因此复合逆分支的相对畸变具有统一上界。

</div>
<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

一级间隙长度为 $2a$，父区间 $I$ 长度 $2\beta$，故比例为 $g=a/\beta$。对任意父字 $w$，在父区间内删除的间隙是 $f_w((-a,a))$，其相对于父区间的长度比例为

$$
\frac{\int_{-a}^a |f_w'|}{\int_{-\beta}^\beta |f_w'|}
\ge\frac{2a\inf_I|f_w'|}{2\beta\sup_I|f_w'|}\ge g/C.
$$

因此 $|I_{w+}|+|I_{w-}|\le(1-g/C)|I_w|$。对第 $n$ 层各父字求和并归纳，得 $\sum_{|w|=n}|I_w|\le 2\beta(1-g/C)^n$，故总长度以指数速率趋零。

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

由 $a^2=(5-\sqrt{13})/2<1$（$\sqrt{13}>3$），知 $2a<2$，故右端粗上界大于一。而 $P(1)\le\log(1-g/C)<0$ 来自间隙长度的统一正比例下界。再由 $P(0)>0$ 和严格递减性，得 $s_*<1$。

</div>
<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

利用第123.1节夹界，若

$$
\log Z_n(s)-s\log C>0,
$$

则 $P(s)>0$，故 $s<s_*$；若 $\log Z_n(s)+s\log C<0$，则 $P(s)<0$，故 $s>s_*$。等价地，$Z_n(s)>C^s$ 蕴含前者，$Z_n(s)<C^{-s}$ 蕴含后者。若两个充分条件均不成立，则该层数据不足以通过此估计作出确定判断，不能仅凭 $Z_n(s)$ 与一的大小关系判定。上述压力估计区间宽度为 $2s\log C/n$。若采用数值计算，为确认前一充分条件，应以 $\log Z_n(s)$ 的可靠下界与 $s\log C$ 的可靠上界作比较；为确认后一充分条件，则应以 $\log Z_n(s)+s\log C$ 的可靠上界严格小于零作判定。未经误差控制的近似值不能作为严格证书。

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

下界的推导类似，得到 $C^{-5s}e^{-nP}l_w^s$。这里对整个前缀 $v$ 仅应用一次准乘法性，而不是逐符号引入畸变因子；$Z_k$ 的指数因子与 $e^{-kP}$ 抵消，因此比较常数与 $k$ 无关。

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

最后一步使用 Gibbs 下界。结合正文的相关下界可知，交事件的概率与两个边际概率的乘积具有统一的双边比较，但比较常数一般不等于1，且不随 $k$ 增大而趋近于1。因此这些不等式仍允许相关比值长期偏离1。相关下界足以证明遍历性（不存在两个不相交的正质量不变事件），但不能单独推出混合性 $\nu_s(A\cap\sigma^{-k}B)\to\nu_s(A)\nu_s(B)$。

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

两个单符号扩张的质量之和为 $\nu_s([w])$，故各扩张所占比例也不超过 $1-\delta$，且必有 $\delta\le1/2$。沿任一无限词 $\omega$ 的前 $n$ 个符号迭代应用上界，得 $\nu_s([\omega_1\cdots\omega_n])\le(1-\delta)^n\to0$。由概率测度对递减集合的连续性，单点 $\{\omega\}$ 的质量为零。该证明对 $s=0$ 同样成立；对 $s>0$ 则不受压力符号的影响。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

对 $\omega\in[w]$ 记 $x=\pi_{\rm cod}(\omega)$。由 $f_w(p^n x)=x$ 及导数链式法则，$|f_w'(p^n x)|=\exp(-\sum_{j=0}^{n-1}\phi(\sigma^j\omega))$。而 $l_w=(2\beta)^{-1}\int_I|f_w'(y)|dy$。畸变界使平均值与指定点值的比介于 $C^{-1},C$，所以取负对数，误差不超过 $\log C$。对 $\omega$ 以公平 Bernoulli 概率积分，左侧圆柱常数的期望为 $-\sum_w2^{-n}\log l_w$，右侧和的期望为 $n\chi$，即平均长度等式。

由 $Z_n(s)=2^n\sum_w2^{-n}e^{s\log l_w}$ 及指数函数凸性，

$$
\log Z_n(s)\ge n\log2+s\sum_w 2^{-n}\log l_w\ge n(\log2-s\chi)-s\log C.
$$

除以 $n$ 并取极限，得到压力下界。有限层 Jensen 不等式为严格不等式，并不保证取压力极限后仍严格，因为两端差值除以 $n$ 后可能趋零。正文由相对熵判据解决这一问题。

</div>
<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

若有限指标组 $A$ 的 $p,q$ 总质量分别为 $a,b$（$b>0$），则用权重 $q_i/b$ 对凸函数 $t\log t$ 作 Jensen 得

$$
\sum_{i\in A}p_i\log(p_i/q_i)
=b\sum_{i\in A}(q_i/b)(p_i/q_i)\log(p_i/q_i)
\ge a\log(a/b).
$$

同样对补集应用，得到 $K_n\ge a\log(a/b)+(1-a)\log((1-a)/(1-b))\ge a\log(1/b)-\log2$。若 $K_n\le M$，则 $a\le(M+\log2)/\log(1/b)$。从有限圆柱并推广到开集、再用外正则性，即为正文引理。

仅有 $K_n/n\to0$ 并不能在一般逻辑上保证 $(K_n)$ 有界，即使对圆柱相对熵也如此。例如令 $\nu$ 为公平 Bernoulli 概率，$\rho$ 为按坐标独立的概率，其中平方数编号 $1,4,9,\ldots$ 的符号恒为正，其余坐标公平。长度 $n$ 的分布在 $2^{n-\lfloor\sqrt n\rfloor}$ 个允许词上均匀，故 $K_n(\rho\mid\nu)=\lfloor\sqrt n\rfloor\log2$，满足 $K_n/n\to0$ 却无界。所有平方数编号的符号均为正的闭集在 $\rho$ 下质量为一，而在 $\nu$ 下的质量为 $\lim_{m\to\infty}2^{-m}=0$，故 $\rho\not\ll\nu$。这里构造的 $\rho$ 不要求移位不变，正符合绝对连续引理的一般前提。这时上述右侧分子若随层数无限增长，就不能在任意有限圆柱并上给统一的绝对连续性估计。正文的特殊信息是 $K_n=n(P-\log2+s\chi)+O(1)$，正因这个可控余项，增长率为零才真的给有界性。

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

分别取极限，二者均应等于 $(\log2-P)/s$；然而 $\beta>\beta-1>0$，相应乘子模的对数不同，矛盾。因此任何 $s>0$ 对应的 Gibbs 概率均不可能是公平 Bernoulli 概率。

</div>
<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

已知 $\chi>0$，令 $d_G=(\log2)/\chi$。第123章压力夹界给

$$
P(d_G)\ge \frac{\log Z_n(d_G)-d_G\log C}{n}.
$$

因此若由有限层计算证得 $\log Z_n(d_G)>d_G\log C$，即 $Z_n(d_G)>C^{d_G}$，则 $P(d_G)>0$，从而压力零点严格大于 $d_G$。若仅知 $\chi$ 的可靠下界 $\chi_{\rm lo}>0$，可取 $s_{\rm hi}=\log2/\chi_{\rm lo}\ge d_G$，再验证 $\log Z_n(s_{\rm hi})>s_{\rm hi}\log C$，同样得到严格判据。数值检验应以区间下界估计左侧，以区间上界控制右侧。

由本章定理知 $P(d_G)>0$，且 $\log Z_n(d_G)\ge nP(d_G)-d_G\log C$。当 $nP(d_G)>2d_G\log C$ 时，判据的条件必成立。因此该条件在充分大的层数必成立（若用 $s_{\rm hi}$ 替代，则还需该上界充分接近 $d_G$，使 $P(s_{\rm hi})>0$）。

</div>
<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

对固定相似缩放比例 $a,b$，复合圆柱长度比为沿词的比例乘积，因此 $Z_n(s)=(a^s+b^s)^n$，$P(s)=\log(a^s+b^s)$。公平 Bernoulli 测度的平均对数膨胀指数 $\chi=-(\log a+\log b)/2$。记公平 Bernoulli 概率在相似系统极限集上的推前测度为 $\mu_{\rm sim}$。为验证该测度的维数确为 $\log2/\chi$，记原区间长度为 $L>0$，两一级像之间的距离为 $g L>0$。沿固定编码点的各级圆柱，令其长度为 $L_n$，质量为 $2^{-n}$；相应收缩比 $L_{n+1}/L_n$ 在 $\min(a,b)$ 与 $\max(a,b)$ 之间。由独立公平符号的大数定律，几乎处处有 $-\log L_n/n\to\chi$。给定该编码点 $x$，第 $n$ 层中其他任何圆柱从首次不同符号处即与该点所在圆柱分离，其间距离至少为 $g L_n$，因为共同前缀的区间长度不小于 $L_n$。故 $B(x,gL_n)$ 的质量不超过 $2^{-n}$，而 $B(x,2L_n)$ 包含该点的整个长为 $L_n$ 的圆柱，质量至少为 $2^{-n}$。对任意充分小半径 $r$，分别取与 $r$ 相邻的尺度 $gL_n$ 和 $2L_m$ 作质量夹逼；因相邻长度比具有严格正常数下界及小于一的上界，所选 $n,m\to\infty$ 时 $\log r=\log L_n+O(1)=\log L_m+O(1)$。上述对数长度极限与质量夹逼给几乎处处 $\log\mu_{\rm sim}(B(x,r))/\log r\to\log2/\chi$。由第121章的精确维数判据，公平测度的 Hausdorff 维数即为此值。若 $a=b$，则 $P(s)=\log2+s\log a=\log2-s\chi$，其零点为 $\log2/\chi$，与公平测度局部维数一致。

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

在第124章的有限层概率构造中，对圆柱质量应用一次准乘法常数 $C^{|s|}$，再用两长度和之比的比较常数 $C^{2|s|}$，故总比较常数为 $C^{3|s|}$。在移位平均中，再乘一次准乘法常数及一次长度和比较常数，得 $D_s=C^{5|s|}$。证明遍历性所用的相关下界只依赖这些统一正的比较常数，因而不要求 $s$ 为正。

</div>
<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

设长度 $n+m$ 的联合圆柱分布为 $p_{uv}=\eta([uv])$，边际 $p_u=\eta([u]),q_v=\eta(\sigma^{-n}[v])$。不变性给 $q_v=\eta([v])$。对联合分布与乘积边际分布的相对熵应用非负性，得

$$
-\mathsf H_{n+m}+\mathsf H_n+\mathsf H_m
=\sum_{u,v}p_{uv}\log\frac{p_{uv}}{p_uq_v}\ge0.
$$

因此 $\mathsf H_n$ 次可加，且 $h=\inf_{n\ge1}\mathsf H_n/n$。各层圆柱均为开闭集，故概率弱收敛时其质量连续。由函数 $x\mapsto-x\log x$ 在 $[0,1]$ 上连续（约定零值为零），可知每个 $\mathsf H_n$ 连续。连续函数族的下确界为上半连续函数，故 $h$ 上半连续。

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

若 $\eta$ 为最大化者，则 $P(s)+s\chi_\eta=h(\eta)$。又 $\mathsf H_n\ge n h(\eta)$，故 $K_n\le\log D_s+|s|\log C$ 对全部 $n$ 一致成立。应用第125章的有界有限层相对熵绝对连续引理，得到 $\eta\ll\nu_s$，再由两测度的不变性及 $\nu_s$ 的遍历性得 $\eta=\nu_s$。若仅使用 $\mathsf H_n/n\to h$，则只能得出 $K_n/n\to0$，通常不足以推出绝对连续性；此处关键是由次可加性得到的单边不等式。

</div>
<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

首先 $P$ 是仿射函数 $h(\eta)-s\chi_\eta$ 的最大值，因 $\chi_\eta$ 有界而连续。若 $s_j\to s$，任取 $\nu_{s_j}$ 的弱收敛子列（仍记为 $j$），极限 $\eta$ 不变；由熵率上半连续性及 Lyapunov 指数连续，$h(\eta)-s\chi_\eta\ge\limsup_j P(s_j)=P(s)$，所以唯一性迫使 $\eta=\nu_s$。弱紧性给 $\nu_{s_j}\to\nu_s$，从而 $\chi_{\nu_s}$ 连续。对 $t>s$，分别在参数 $t$ 用 $\nu_s$ 作比较、在参数 $s$ 用 $\nu_t$ 作比较，得到

$$
-\chi_{\nu_s}\le (P(t)-P(s))/(t-s)\le-\chi_{\nu_t}.
$$

令 $t\downarrow s$ 得右导数，反向同样得左导数。因此 $P'(s)=-\chi_{\nu_s}$。

若 $s_1<s_2$ 之间某内点处凸性不等式取得等号，记该内点为 $(1-\lambda)s_1+\lambda s_2$，$0<\lambda<1$，并令 $\eta$ 为此内点的平衡概率。仿射函数 $h(\eta)-s\chi_\eta$ 在两个端点均不超过压力；中间值等于压力的线性插值要求两端同时取等号。由唯一性得 $\eta=\nu_{s_1}=\nu_{s_2}$。

对该共同概率的同一圆柱分别应用两条 Gibbs 对数比较式，取差得 $(s_2-s_1)\log l_w-n(P(s_2)-P(s_1))$ 的绝对值具有与 $n,w$ 无关的界。因此对各词序列，$-\log l_w/n$ 一致收敛至 $-(P(s_2)-P(s_1))/(s_2-s_1)$。但全正和全负固定词的极限分别为 $\log(2\beta)$、$\log(2(\beta-1))$，两者严格不同，矛盾。故压力严格凸。

</div>
<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

不变概率集合弱紧，且 $\chi_\eta$ 连续，故 $a_\pm$ 均可取到。两个不动点对应的 Dirac 概率具有不同指数，因而 $a_-<a_+$。取达到最小指数的概率 $\eta_-$，对于 $s>0$，

$$
s(\chi_{\nu_s}-a_-)\le h(\nu_s)-h(\eta_-)\le\log2,
$$

故 $s\to+\infty$ 时 $\chi_{\nu_s}\to a_-$。同理取最大指数测度，对 $s<0$ 有 $|s|(a_+-\chi_{\nu_s})\le\log2$，故趋于另一端。严格凸且可微的压力的导数严格递增（如果在两个参数相等，凸性使中间恒定，产生仿射段），所以 $-\!P'(s)=\chi_{\nu_s}$ 连续严格递减。结合两端极限，每个内部值唯一取得，且有限参数不可能等于端点。

此处端点定义为所有不变概率上的 Lyapunov 指数极值。论证仅利用极值的存在性、熵的有界性及两个不动点指数不同的事实，并未证明极值必由某一特定不动点、周期轨道或非周期测度取到；确定端点处的最优测度尚需进一步论证。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

固定 $x\in J$ 的长度 $n$ 前缀 $w$。若 $y\in J\setminus I_w$，它与 $x$ 的编码首次分歧在某长度 $k<n$ 的共同前缀 $v$ 之后；二者落入 $I_v$ 两个不同的第一级子区间，中间距离至少 $(g/C)|I_v|\ge(g/C)|I_w|$。取 $\zeta=g/(2C)$，所以半径 $\zeta L_n$ 的闭球只与 $I_w$ 内的 Julia 点相交。反向，$x$ 本身在 $I_w$ 内，该区间直径为 $L_n$，故整个区间包含在半径 $2L_n$ 的开球内。

由准乘法性，$L_{n+1}\ge \kappa L_n$，$\kappa=C^{-1}r_-$，且 $L_{n+j}\le C q^j L_n$。对任意小 $r$ 选首层相邻尺度，使 $\zeta L_{n+1}<r\le\zeta L_n$。选一个仅依赖常数的整数 $j$ 使 $2Cq^j\le\zeta\kappa$，则

$$
2L_{n+j}\le2Cq^jL_n\le\zeta\kappa L_n\le\zeta L_{n+1}<r.
$$

因此 $I_{\omega|_{n+j}}\cap J$ 包含于 $B(x,r)$，而该球中的 Julia 点属于 $I_{\omega|_n}$。整数 $j$ 固定且与 $x,r$ 无关，故任一概率的球质量均夹在层数相差至多 $j$ 的相应圆柱质量之间。又 $r$ 与 $L_n$ 的比值介于 $\zeta\kappa$ 与 $\zeta$，故二者对数之差一致有界。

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

由 $a_-,a_+$ 的定义，得到 $a_-\le a\le a_+$。此证明不要求经验概率序列整体收敛，其任一弱聚点均给出相同 Lyapunov 指数。

</div>
<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

若 $w\in\mathcal W_n(a,\epsilon)$，则 $|\log l_w+na|\le n\epsilon$。乘上任意实数 $s$ 时，统一得到 $s\log l_w\ge -nsa-n|s|\epsilon$，从而

$$
\#\mathcal W_n(a,\epsilon)e^{-n(sa+|s|\epsilon)}
\le\sum_{w\in\mathcal W_n}l_w^s\le Z_n(s)
\le C^{|s|}e^{nP(s)}.
$$

因此词数不超过 $C^{|s|}e^{n(P(s)+sa+|s|\epsilon)}$。当 $s<0$ 时，乘以该参数使原不等式反向；若采用误差项 $s\epsilon$ 而非 $|s|\epsilon$，所得下界一般不成立。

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

这即公平 Green 概率具有满测度的 Lyapunov 水平集。再取 $a=\chi_{\nu_{s_*}}$，则 $s(a)=s_*,P(s_*)=0$，故 $\dim_H J(\chi_{\nu_{s_*}})=s_*=\dim_HJ$。两种指数不同，由 $s_*>0$ 可知 $\chi_{\nu_{s_*}}<\chi_{\nu_0}$；第125章还证明了 $s_*>d_G$。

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

参数 $s$ 满足 $-\!P'(s)=a$，即 Legendre 公式中的唯一参数。与非线性 Cantor Julia 系统不同，此固定比例模型中的平衡概率可由显式 Bernoulli 权重确定。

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

再取 $m\epsilon/2\ge\log2$，即得词数双边指数估计；由于长度误差 $\delta$ 小于 $\epsilon$，故长度条件亦成立。当参数序列无界时，$D_s$ 可以随 $|s|$ 增大而增长，所需的 $\delta$ 也相应缩小。因此须对每个参数分别利用其遍历极限、选取充分大的 $m$，而不能假定给定单一参数 $s$ 的阈值对所有参数一致适用。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

一个前缀由若干完整块和至多一个部分块组成。重复使用准乘性，前缀长度的负对数与各块负对数和的绝对差至多 $(|\mathcal B_n|+1)\log C$。因为 $m_j\to\infty$，任意 $M$ 固定后只存在有限个阶段具有 $m_j<M$，这些阶段的总块数是固定的；其余完整块的数量不超过 $n/M$，故 $|\mathcal B_n|/n\to0$。类似地，固定足够晚的阶段后所有 $\epsilon_j$ 至多任意小的 $\epsilon$，而更早的总目标误差为固定数，因此 $\sum_{B\in\mathcal B_n}\epsilon_{j(B)}m_{j(B)}=o(n)$。

若当前阶段为 $j$，当前部分块长度不超过 $m_j$。由于 $n\ge N_{j-1}\ge(j-1)m_j$，它的长度除以 $n$ 趋零，故由 $\phi$ 有界和畸变界，它的负对数贡献也是 $o(n)$。由此得到长度式。对于乘积概率，每个完整块贡献 $\log|\mathcal W_j|$ 的负对数，而部分块的质量介于 $1/|\mathcal W_j|$ 与1，故其负对数介于0和 $m_j\log2=o(n)$。加起来得到概率式，误差估计全部与实际词无关。

若不施加类似 $m_j/N_{j-1}\to0$ 的控制，则可能在进入新阶段时，当前块长远大于此前总长度。整块的良好指数并不能控制块内任意前缀，故不能由上述论证推出部分块的贡献为 $o(n)$。其他足够强的前缀控制亦可用于此步，但本构造采用块长与阶段长度的比较条件。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

对任一端点 $a_*$ 选择有限参数向对应无穷方向趋近，第128.1节的端点极限给 $a_j\to a_*$、$h_j\to H(a_*)$。选择典型块并按受控拼接引理构造紧非空集合 $E$ 和乘积概率 $\vartheta$。完成块总长度为 $n-o(n)$；固定有限阶段在长度 $n$ 中所占比例趋零，故以块长加权的平均目标指数趋于 $a_*$，加权熵趋于 $H(a_*)$。结合统一误差，每个编码点的真实指数为 $a_*$ 且质量负对数除以 $n$ 趋于 $H(a_*)$。因此 $J(a_*)$ 非空，并由球圆柱比较得到该集合上的拼接概率的精确维数 $H(a_*)/a_*$，作为其 Hausdorff 维数下界。

反之第127章的通用压力水平集上界给 $\dim_H J(a_*)\le(P(s)+sa_*)/a_*$ 对每个有限 $s$ 成立。按对应无穷方向取极限，得到 $H(a_*)/a_*$ 的上界，匹配下界。内部公式已知，且 $H$ 在内部由 $P(s(a))+s(a)a$ 连续，在端点由熵极限连续，因 $a_->0$，其除以 $a$ 的维数谱在整个闭区间连续。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

由于 $J\subset[-\beta,\beta]$，逐点 $\log|p'(x)|=\log(2|x|)\le\log(2\beta)$。点 $\beta$ 为正固定点，所以对应 Dirac 不变概率达到该上界，最大指数恰为 $\log(2\beta)$。

若某不变概率达到最大指数，则非负连续函数 $\log(2\beta)-\log(2|x|)$ 的积分为零，故概率支撑于其零点集 $\{-\beta,\beta\}$。多项式将两点均映至 $\beta$，不变性因此要求概率为 $\delta_\beta$。该固定点概率各有限层圆柱熵均为零，故 $H(a_+)=0$，由端点维数公式得 $\dim_H J(a_+)=0$。该证明建立的是最大化不变概率的唯一性，而非水平集的唯一点性质；非周期轨道的经验概率也可能趋于固定点概率。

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

若仅有子列趋于 $a$，则无法选定统一层数来覆盖全部点，因为各点合格层可能不同。但对每个 $N$，全部 $n\ge N$ 的合格圆柱之并仍覆盖该集合，其总代价为几何级数尾和 $O(e^{-N\delta})$，趋于零，最大直径亦趋零。普通收敛水平集可在从某层开始全部合格的各子集上逐层覆盖；本题则需对全部可能的合格层求和。两种方法均给出 $\dim_H L(a)\le(P(s)+sa)/a$，再对 $s$ 取下确界得到 $D(a)$。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

全部 $m_j$ 与相应词集合可先于各阶段的重复次数确定。已知 $N_{j-1}$、$m_j,m_{j+1}$ 时，取充分大的整数 $r_j$，使 $N_j=N_{j-1}+r_jm_j$ 同时不小于 $jN_{j-1}$ 和 $jm_{j+1}$。后者保证下一阶段的部分块误差为 $o(n)$，前者保证在第 $j$ 阶段结束时此前完整块的总长度比例不超过 $1/j$。

因此由拼接引理，在 $N_j$ 时平均长度指数与当前 $a_j$ 的差不超过统一常数乘此前比例再加 $o(1)$，趋零；奇数和偶数阶段端点分别趋到 $a,b$。对任意长度 $n$，完整块总长为 $n-o(n)$，晚期全部目标指数均处于 $[a-\epsilon,b+\epsilon]$，早期有限阶段贡献除以 $n$ 趋零。因此所有聚点都在 $[a,b]$，而两端均被实现。相邻平均差趋零又迫使全部中间值也是聚点。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

记 $d_0=\min(D(a),D(b))$。任意 $\epsilon>0$，对充分晚的阶段，$h_j\ge(d_0-\epsilon)a_j$。由拼接概率的块质量对数式与长度对数式，固定早期阶段仅贡献与 $n$ 无关的误差。因此

$$
-\log\vartheta([\omega|_n])
\ge(d_0-\epsilon)(-\log l_{\omega|_n})+o(n).
$$

由 $a_j\ge a_->0$，长度对数分母至少为 $a_-n+o(n)$，故比值下极限至少 $d_0-\epsilon$，令 $\epsilon\downarrow0$ 得 $d_0$。球圆柱比较给 $\vartheta(B(x,r))\le\vartheta([\omega|_n])$，并有 $-\log r=-\log l_{\omega|_n}+O(1)$，故球局部下维数亦至少 $d_0$。

若 $d_0>0$，取 $t\in(0,d_0)$，点态下界说明每个构造集合中的点自某足够小的半径起都有 $\vartheta(B(x,r))\le r^t$。按统一半径阈值分类为可数并（可以先用有理半径的 Borel 条件，利用开球半径从下逼近延拓），因此某一类 $A$ 有正概率。对于 $A$ 的任意充分小覆盖 $\{U_i\}$，选取与 $A$ 相交的每个 $U_i$ 的一点为中心，用半径 $2\operatorname{diam} U_i$ 的球包住该覆盖元；零直径单点由点质量为零处理。对任意这类可数覆盖，因 $A\cap U_i$ 未必可测，应使用外测度：$\vartheta(A)\le\sum_i\vartheta^*(A\cap U_i)\le2^t\sum_i(\operatorname{diam}U_i)^t$。取下确界，得 $\mathcal H^t(A)>0$，所以维数至少 $t$；趋向 $d_0$ 即得完整下界。若 $d_0=0$，非空性已保证维数不小于零。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

在零压力的内部指数 $a_{s_*}$ 上，$D(a_{s_*})=\dim_H J=s_*$。由 $D$ 连续，任意 $\epsilon>0$ 可选两个不同内部指数 $a,b$ 都接近这一点，使 $D(a),D(b)>s_*-\epsilon$。精确区间谱给 $E(a,b)$ 维数至少 $s_*-\epsilon$，且因 $a<b$，集合中的点的平均不收敛，故 $E(a,b)\subset E_{\rm irr}$。因此不规则集合维数至少 $s_*-\epsilon$，随 $\epsilon\downarrow0$ 得 $s_*$，而它是整个 Julia 集的子集以给相反上界。

对任意 Gibbs 遍历概率 $\nu_s$，Birkhoff 定理给出时间平均几乎处处收敛于 $\int\phi\,d\nu_s$，故不规则集合为零测集。Hausdorff 维数由小尺度覆盖的代价决定，并不等同于指定概率测度的质量。本例的精确区间谱及遍历定理分别建立了上述两个结论，二者相容。

</div>

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

令 $\omega,\eta$ 的公共前缀长度为 $n$。逆分支的共同收缩率 $\theta<1$ 给出编码点距离不超过 $2\beta\theta^n$。在编码点上 $|x|\ge a_0=\sqrt{c-\beta}>0$，因此
$$
|\log |2x|-\log|2y||\le a_0^{-1}||x|-|y||\le a_0^{-1}|x-y|.
$$
取 $C_\phi=2\beta/a_0$ 即有 Lipschitz 性。若 $w$ 长 $n$，则移位 $j<n$ 后两个词的公共前缀至少增加了 $n-j$ 个位置，故
$$
|\phi_n(w\omega)-\phi_n(w\eta)|\le C_\phi d_\theta(\omega,\eta)\sum_{j=0}^{n-1}\theta^{n-j}
\le \frac{C_\phi\theta}{1-\theta}d_\theta(\omega,\eta).
$$
上述估计的比较常数与 $n,w$ 无关。

</div>
<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

记 $\lambda=e^{P(s)}$，$H_n=\lambda^{-n}\mathcal L_s^n1$。由有界失真及配分函数估计，存在 $c,C>0$ 使 $c\le H_n\le C$ 对所有 $n$ 成立。上一题保证每个权重的比值位于 $[e^{-M d},e^{M d}]$，其中 $M=|s|C_\phi\theta/(1-\theta)$、$d=d_\theta(\omega,\eta)$。加和后的比值同样在此区间内，故 $\operatorname{Lip}(H_n)\le CM e^M$。Cesàro 平均 $h_N=N^{-1}\sum_{n=0}^{N-1}H_n$ 保留这些界。紧空间上 Arzelà–Ascoli 给出一致收敛子列，限制函数 $h$ 严格正且 Lipschitz。由于 $\lambda^{-1}\mathcal L_s H_n=H_{n+1}$，
$$
\lambda^{-1}\mathcal L_s h_N-h_N=N^{-1}(H_N-H_0)\to0
$$
该收敛关于状态一致成立。由算子在一致范数下的有界性，取极限得到 $\mathcal L_s h=\lambda h$。

</div>
<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

分配匹配标签 $i$ 的质量 $\min(p_i(\omega),p_i(\eta))$，剩余的两边质量互补地配对，即得到正确边缘的耦合。令 $b_s=\min_{\omega,i}p_i(\omega)>0$，匹配率至少 $2b_s$，不匹配率恰为 $|p_+(\omega)-p_+(\eta)|\le L_p d_\theta$。设 $D=\min(1,A d_\theta)$，选 $A$ 使 $\kappa=\theta+L_p/A<1$。当 $D<1$ 时，匹配后距离为 $\theta D$，不匹配后最多为 $1$，故条件期望不超过 $\theta D+L_p D/A=\kappa D$。当 $D=1$ 时，一步后期望至多 $1$。每一步均不增加期望距离；连续 $K$ 步匹配的概率至少 $(2b_s)^K$，在此事件上 $D_K\le A\theta^K\le1/2$，其中 $K$ 取足够大。因此若初始 $D=1$，有 $\mathbb E D_K\le1-(2b_s)^K/2$；若初始 $D<1$，先收缩一步再利用非扩张性得 $\mathbb E D_K\le\kappa D$。统一收缩率为 $\kappa_0=\max(\kappa,1-(2b_s)^K/2)<1$。

</div>
<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

对耦合过程迭代 $K$ 步估计并处理余数，得
$$
|\mathcal P^n f(\omega)-\mathcal P^n f(\eta)|\le \operatorname{Lip}_D(f)\kappa_0^{\lfloor n/K\rfloor}D(\omega,\eta).
$$
Feller 性和紧致性使任意初始概率的 Cesàro 平均具有不变弱极限 $\pi$。将上式对不变 $\eta$ 积分，得一致范数误差小于同一常数；结合 Lipschitz 半范数控制和 $d_\theta\le D\le A d_\theta$，得到 $\|\mathcal P^n f-\pi(f)\|_{\mathcal B}\le C\gamma^n\|f\|_{\mathcal B}$，$\gamma=\kappa_0^{1/K}<1$。任意其他不变概率积分此极限，必须与 $\pi$ 在 Lipschitz 函数上相等；此类函数一致稠密，因此概率唯一。令 $\Pi f=\pi(f)1$，$N=\mathcal P-\Pi$，则 $\Pi N=N\Pi=0$，$N^n=\mathcal P^n-\Pi$（$n\ge1$）。因 $\|N^n\|\le C\gamma^n$，级数 $\sum_{n\ge0}z^{-n-1}N^n$ 给出 $|z|>\gamma$ 的逆 $(zI-N)^{-1}$。在常数与 $\ker\pi$ 的直和中，$\mathcal P$ 分别为恒等与谱半径不超过 $\gamma$ 的部分，故特征值 $1$ 代数简单且孤立。

</div>
<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

有限分支公式定义了 $\mathcal P$ 在有界 Borel 函数上的作用，而且 $\pi$ 的不变积分等式由单调类定理从连续函数延拓到这类函数。对于有界 Borel 函数 $f$，$\mathcal P(f\circ\sigma)=f$，不变性给出 $\sigma_*\pi=\pi$。固定长 $n$ 的词 $w$，逐步相乘归一化转移权重得到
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
记 $M_{h_s}$ 为乘以 $h_s$ 的算子。因 $\lambda^{-1}\mathcal L_s=M_{h_s}\mathcal PM_{h_s}^{-1}$，且在 $\ker\nu_s$ 上 $\sum_{n\ge0}\mathcal P^n$ 按算子范数收敛，故所需逆明确为 $-\lambda^{-1}M_{h_s}(\sum_{n\ge0}\mathcal P^n)M_{h_s}^{-1}$，定义域限制于 $\ker\ell$，并且有界。因此微分是有界同构，可应用解析隐函数定理。

</div>
<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

由共轭对称和隐函数解的局部唯一性，实参数处新特征值与特征函数均实。解析依赖蕴含一致连续性，故缩小邻域可保证特征函数 $\widehat h$ 具有正下界 $m$、有限上界 $M$，亦有特征值 $\widehat\lambda>0$。由 $m\le\widehat h\le M$、算子正性，
$$
\frac{m}{M}\widehat\lambda^n\le \mathcal L_t^n1\le\frac{M}{m}\widehat\lambda^n.
$$
两端取对数、除以 $n$，并利用配分函数增长率可得 $\log\widehat\lambda=P(t)$。严格正下界用于将 $\widehat h$ 与常数函数作双向比较；任意其他特征值的增长率未必等于总质量增长率。正特征值的对数在相应实参数邻域内解析，且基点可任意选取，故压力在整个实轴上实解析。

</div>
<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

记 $\overline\phi=\nu(\phi)$、$g=\phi-\overline\phi$，归一方程为 $\mathcal P_t k_t=\zeta(t)k_t$，$\nu(k_t)=1$、$k_0=1$、$\zeta(0)=1$。一次微分给出 $-\mathcal P\phi+\mathcal P k'_0=\zeta'(0)+k'_0$；在 $t=0$ 处积分得 $\zeta'(0)=-\overline\phi$。故 $(I-\mathcal P)k'_0=-\mathcal P g$，结合 $\nu(k'_0)=0$ 得 $k'_0=-u$，$u=\sum_{n\ge1}\mathcal P^n g$ 在 Lipschitz 范数收敛。二次微分为
$$
\mathcal P\phi^2-2\mathcal P(\phi k'_0)+\mathcal Pk''_0
=\zeta''(0)+2\zeta'(0)k'_0+k''_0.
$$
在 $t=0$ 处积分并消去归一化导数得 $\zeta''(0)=\nu(\phi^2)+2\nu(\phi u)$。因此
$$
P''(s)=(\log\zeta)''(0)=\nu(g^2)+2\sum_{n\ge1}\nu(g\mathcal P^n g).
$$
上一章的移位积分恒等式表明 $\nu(g\mathcal P^n g)=\nu(g(g\circ\sigma^n))$，而谱隙保证相应相关级数绝对收敛。

</div>
<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

平稳性使 $\nu((\sum_{j=0}^{n-1}g\circ\sigma^j)^2)/n=\nu(g^2)+2\sum_{k=1}^{n-1}(1-k/n)\nu(g\mathcal P^k g)$，由绝对收敛取极限即为 $P''(s)$。因 $g$ 以及 $u=\sum_{n\ge1}\mathcal P^n g$ 都为实值，设实值函数 $m_0=g+u-u\circ\sigma$，则 $\mathcal Pm_0=\mathcal Pg+\mathcal Pu-u=0$。对 $j<k$，平稳性和 $\mathcal P^{k-j}m_0=0$ 给出 $\nu((m_0\circ\sigma^j)(m_0\circ\sigma^k))=0$，所以其部分和平方期望恰为 $n\nu(m_0^2)$。两种部分和相差 $-u+u\circ\sigma^n$，一致有界；Cauchy–Schwarz 控制交叉项为 $O(\sqrt n)$。除以 $n$ 取极限便得到 $P''(s)=\nu(m_0^2)$。若零，则 $m_0$ 几乎处处零；因其连续且 $\nu$ 全支撑，任一非零点将产生一个有正测度的邻域，矛盾。故余边界等式 $g=u\circ\sigma-u$ 处处成立。

</div>
<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

若某实参数有 $P''=0$，上一题给出连续余边界 $\phi-\overline\phi=u\circ\sigma-u$。在两个常值符号序列上右边都为零，故对应固定点的势均应等于 $\overline\phi$。然而两个固定点的导数模分别为 $2\beta$、$2(\beta-1)$，其对数不同。因此对每个实数 $s$ 都有 $P''(s)>0$。记 $a=-P'(s)$；它严格递减、实解析，且在可达内部区间的逆 $s(a)$ 实解析，满足 $s'=-1/P''(s(a))$。熵函数微分得
$$
H'(a)=P'(s(a))s'(a)+s'(a)a+s(a)=s(a),
\qquad H''(a)=-1/P''(s(a))<0.
$$
由于 $a>0$，$D(a)=H(a)/a$ 在内部实解析；但不能仅由 $H''<0$ 确定其二阶导数的符号。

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
移项即得 $T(r,f)-T(r,1/f)=\log|c|$。若 $f=z^{-m}$ 且整数 $m\ge1$，则当 $r\ge1$ 时，$m(r,f)=0,N(r,f)=m\log r$；倒数 $z^m$ 无极点，且 $m(r,1/f)=m\log r$。两特征相等，而原点首 Laurent 系数为 $c=1$，故右端为零，直接验证了恒等式。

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

当 $T(r,f)\le C\log r$（大 $r$）时，对固定 $R\ge1$，有 $n(R,f)\log(r/R)\le N(r,f)\le C\log r$，因为 $r>R$ 时每个非零的 $|b|\le R$ 的极点贡献至少 $\log(r/R)$，原点极点的单个计重贡献为 $\log r\ge\log(r/R)$（$R\ge1$）。除以 $\log r$ 取 $r\to\infty$ 得 $n(R,f)\le C$，因此全部极点有限。作 $Q=\prod_b(z-b)^{m_b}$，整函数 $g=Qf$ 满足 $m(r,g)\le m(r,Q)+m(r,f)=O(\log r)$。连续次调和函数 $\log^+|g|$ 由半径 $2r$ 上的 Poisson 积分支配；$|z|\le r$ 的 Poisson 核至多 $3$，故 $\log^+|g(z)|\le3m(2r,g)=O(\log r)$。所以最大模 $O(r^D)$ 对某 $D$ 成立。对任何整数 $n>D$，其 Taylor 系数由 Cauchy 界为 $O(r^{D-n})\to0$，所以只有有限非零系数，$g$ 是多项式，$f=g/Q$ 有理。

</div>
<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

若总球面面积有限，即 $A_f(t)\le C$，则 $T_A(r)=\int_0^1 A_f(t)dt/t+\int_1^r A_f(t)dt/t=O(\log r)$，由上一题有理。反向有理函数特征为 $O(\log r)$，所以 $T_A=O(\log r)$，其非减面积满足 $A_f(R)\log(r/R)\le T_A(r)$，令 $r\to\infty$ 给 $A_f(R)$ 一致有界。若有理函数 $R=P/Q$ 度数 $d$，排除有限个临界值和 $R(\infty)$ 后，各普通目标都有恰 $d$ 个相异有限原像。局部共形逆支换元使 $\int (R^\#)^2$ 等于普通目标球面密度积分的 $d$ 倍，排除有限目标点及临界原像不影响积分。极坐标算
$$
d\int_{\mathbb C}(1+|w|^2)^{-2}dA(w)=2\pi d\int_0^\infty r/(1+r^2)^2dr=\pi d.
$$
因此归一化球面总面积满足 $A_R(\infty)=d$。

</div>
<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

由定义与连续面积，$(d/ds)T_A(e^s,f)=A_f(e^s)$，右侧非减，故函数凸。超越函数不可能有有限总面积，于是 $A_f(r)\to\infty$，给任意 $C>0$ 选 $R$ 使 $A_f(R)>C$，则 $T_A(r)\ge C\log(r/R)$ 对 $r>R$。除 $\log r$ 取下极限至少 $C$，由 $C$ 任意及特征有界差，得到 $T/\log r\to\infty$。对 $f=z^d$，
$$
A_f(r)=2d^2\int_0^r\frac{t^{2d-1}}{(1+t^{2d})^2}dt
=d\,\frac{r^{2d}}{1+r^{2d}}.
$$
所以 $T_A(r)=d\int_0^r t^{2d-1}/(1+t^{2d})dt=\tfrac12\log(1+r^{2d})$，且 $A_f(\infty)=d$。当 $r\ge1$ 时，$T(r,z^d)=d\log r$，两种特征相差 $\tfrac12\log(1+r^{-2d})$，介于零与 $\tfrac12\log 2$ 之间，与第133.3节的归一化公式一致。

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
固定 $0<\delta<1$，由次可加性 $(\sum u_j)^\delta\le\sum u_j^\delta$ 和第三题的统一核估计，圆周平均的 $\delta$ 次幂不超过 $[(6L_R+M_R)/r]^\delta+C_\delta M_R r^{-\delta}$，其量级为 $O_f(1+r^\sigma)$。应用对数 Jensen 界即得 $m(r,f'/f)=O_f(\log r)$。固定 $\delta$ 后所有常数可关于 $R$ 在选定范围内一致选取；即使 $r$ 对应圆周经过零极点，分数矩仍有限，故估计对所有充分大的 $r$ 成立。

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

$f$ 在极点 $b$ 的阶数 $m$ 对应局部 Laurent 主项 $c(z-b)^{-m}$，导数主项 $-mc(z-b)^{-m-1}$，阶增加一；全纯点不会产生极点。所以每个极点对导数组积分计数贡献原来的权重加一份，得 $N(r,f')=N(r,f)+\overline N(r,f)$。又 $m(r,f')\le m(r,f)+m(r,f'/f)\le m(r,f)+O(\log r)$，故 $T(r,f')\le T(r,f)+\overline N(r,f)+O(\log r)$。设 $f'$ 原点首非零 Laurent 系数为 $c'$，倒数特征等式给 $m(r,1/f')=T(r,f')-N(r,1/f')-\log|c'|$。代入上一题的联合上界，得 $\sum_jm_j\le T+\bar N(r,f)-N(r,1/f')+O(\log r)$。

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
由 $T(r,e^z)=r/\pi$ 可知，任意 $a\ne0,\infty$ 对应的亏值为零。零和无穷远均为遗漏值，其计数函数恒为零，亏值均为一。因此亏值之和等于二，即达到亏值总和上界。

</div>

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

在任一位置，$fg$ 极阶不超过 $f,g$ 极阶之和，且 $\log^+|fg|\le\log^+|f|+\log^+|g|$，故两部分相加得 $T(r,fg)\le T(r,f)+T(r,g)$。加固定常数 $a$ 不改变极阶，$|f+a|\le(1+|a|)\max(1,|f|)$ 给邻近函数上差至多 $\log(1+|a|)$，反向使用 $f=(f+a)-a$ 得有界差。乘非零常数同理；倒数由第132章 $T(r,1/f)=T(r,f)+O_f(1)$。若 $M(w)=(aw+b)/(cw+d)$ 且 $ad-bc\ne0$，当 $c=0$ 为仿射，当 $c\ne0$ 分解为 $a/c+(bc-ad)/(c^2(w+d/c))$，故总特征差有界。局部重数可在目标附近选球面全纯坐标表达；可逆 Möbius 在任何点的局部坐标导数不为零，复合不改变局部零阶，包含无穷处取倒数坐标，所以原像重数保持。

</div>
<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

$h'/h$ 为整函数，在单连通平面具有整原函数 $G$。选取积分常数使 $e^{G(0)}=h(0)$，则 $he^{-G}$ 导数恒为零且原点取值为一，故 $h=e^G$。令 $u(\theta)=\operatorname{Re}G(re^{i\theta})$，因 $h$ 无极点，$\frac1{2\pi}\int u^+=T(r,h)$；由调和均值性质，$\frac1{2\pi}\int u=\operatorname{Re}G(0)$。因此 $\frac1{2\pi}\int |u|=2T(r,h)-\operatorname{Re}G(0)$。若 $G=\sum c_kz^k$，对圆周上的实部计算第 $k$ 个正 Fourier 系数（$k\ge1$），得到 $c_kr^k/2$。故 $|c_k|\le2r^{-k}(2T(r,h)-\operatorname{Re}G(0))=O(r^{\rho-k})$。当 $k>\rho$，令 $r\to\infty$ 得 $c_k=0$，故 $G$ 为多项式，不需要最大模的先验增长界。

</div>
<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

将两个有限原像球面值 $a,b$ 经 Möbius 变换分别送至 $0,\infty$，所得 $F=M\circ f$ 仍有限阶，且零点和极点皆有限。取非零有理函数 $R$ 使其有限零极点的位置和重数恰与 $F$ 一致，则 $h=F/R$ 延拓为无零整函数，并有 $T(r,h)\le T(r,F)+T(r,1/R)=O(r^\rho)$（有理因子提供 $O(\log r)$，可增大 $\rho>0$）。上题给 $h=e^P$；若 $P$ 常数，则 $F$ 及 $f$ 都为有理，矛盾。所以 $P$ 非常数。反之 $Re^P$ 的零和极来自 $R$，均有限；其特征具有本章明确正整数阶的增长，故为有限阶超越亚纯函数；经逆 Möbius 变换恢复目标。由136.4中其他目标的计数渐近，其余目标的原像均无限，故这样的有限原像目标恰有两个。若两个值都遗漏，则 $F$ 既无零也无极点，直接由上题得 $F=e^P$，$f=M^{-1}(e^P)$，常数因子可并入指数常数。

</div>
<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

有理因子 $R=(z+1)/(z-2)$ 的唯一零点为 $-1$、唯一极点为 $2$，指数不产生零极点，所以 $0,\infty$ 的原像分别就是这两个简单点。$P(z)=3iz^2+z$，最高次 $d=2$、$|c|=3$。对大圆有理因子对数为 $O(\log r)$，多项式实部主项为 $r^2\operatorname{Re}(3ie^{2i\theta})$，误差 $O(r)$。正部的平均乘 $r^2$ 为 $3r^2/\pi$，极点计数 $O(\log r)$。故
$$
T(r,F)=3r^2/\pi+O(r+\log r).
$$
对每个有限非零目标 $w$，将第二基本定理应用于 $0,w,\infty$，得 $\overline N(r,w;F)\ge T(r,F)-O_w(\log r)$；由第一基本定理，$N(r,w;F)\le T(r,F)+O_w(1)$。结合 $\overline N\le N$，知两种积分计数均为 $3r^2/\pi+O_w(r+\log r)$，故其他目标的亏值均为零。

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

以平移晶格点为标记，使其与平铺平面的半开基本格胞一一对应。若各标记点至所在格胞所有位置的距离不超过 $C$，则标记点位于半径 $R$ 圆盘内的格胞并包含半径 $\max(0,R-C)$ 的圆盘，且包含于半径 $R+C$ 的圆盘内（可忽略零面积边界）。各格胞面积均为 $A_\Lambda$，故点数乘以面积位于两圆盘面积之间；展开即得 $\pi R^2/A_\Lambda+O_\Lambda(R+1)$。若 $f$ 的每个基本域的极点总阶数为 $D$，则由辐角原理，任意目标值的计重原像数均为 $D$，不同原像数则为 $r(a)$。分别对各模格原像类应用晶格点估计后求和，得到 $n(t,a)=\pi Dt^2/A_\Lambda+O_a(t+1)$ 及 $\overline n(t,a)=\pi r(a)t^2/A_\Lambda+O_a(t+1)$。在 $t\in[1,R]$ 上除以 $t$ 积分，初始区间及原点计数项至多为 $O(\log R+1)$，得 $N(R,a)=\pi DR^2/(2A_\Lambda)+O_a(R+\log R)$，以及截断计数对应的 $r(a)$ 首项。

</div>
<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

球面导数平方 $(f^\#)^2$ 连续周期，故一致有界。在基本域内，对除去有限临界值、无穷及边界像之外的球面点，恰有 $D$ 个简单原像，由局部换元每处原像贡献同一个球面面积元，故一个格胞内 $\int(f^\#)^2dA=\pi D$（球面规范的总面积为 $\pi$）。被排除的目标集合面积零；除离散临界点外，局部微分同胚拉回也为零面积，故不影响等式。半径 $R$ 圆盘内整格胞数为 $\pi R^2/A_\Lambda+O(R+1)$、部分格胞仅在固定宽度边界环带且为 $O(R+1)$，因密度有界，得到归一化球面积 $A_f(R)=\pi DR^2/A_\Lambda+O(R+1)$。积分至 $R$ 并用第133章 $T=T_A+O(1)$，得 $T(R,f)=\pi DR^2/(2A_\Lambda)+O(R+\log R)$。上一题的两种计数各除以此式，普通比值趋一、截断比值趋 $r(a)/D$，故 $\delta(a)=0,\overline\delta(a)=1-r(a)/D$。

</div>
<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

在取有限值的原像点 $z$，若 $f-a$ 的零阶为 $m$，则 $f'$ 的零阶为 $m-1$；在阶数为 $m$ 的极点处，$f'$ 的极阶为 $m+1$。按模格求所有极阶之和，得 $D+r(\infty)$；由双周期辐角原理，该数等于全部零阶之和。这些零阶之和即各有限目标的重数缺损总和 $\sum_{a\in\mathbb C}(D-r(a))$，而无穷远目标还具有缺损 $D-r(\infty)$。合计总缺损为 $2D$，其中仅有限个非零项。依上一题的截断亏值公式，将各项除以 $D$ 即得总和二。Weierstrass $\wp$ 在每个格胞内有一个二阶极点，故 $D=2$；三个半周期有限值 $e_i$ 互不相同，每个均仅有一个二重原像模格类，因此 $r(e_i)=r(\infty)=1$，这四个目标的截断亏值均为 $1/2$。其余目标均具有两个简单原像模格类，截断亏值为零；全部普通亏值亦为零。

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
由于 $v_R$ 有界，右端绝对值不超过 $2\|v_R\|_\infty$，且无异常半径。由第133章的关系 $T=T_A+O(1)$，立即得到 $T(r,g)=dT(r,f)+O(1)$。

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
由 $\sum e_a=d$，即得 $\delta(b;g)\ge d^{-1}\sum e_a\delta(a;f)$。截断计数的传递式不含重数因子 $e_a$，故 $1-\overline\delta(b;g)\le d^{-1}\sum_{a\in F_b}(1-\overline\delta(a;f))$，移项得到 $\overline\delta(b;g)\ge(d-|F_b|)/d+d^{-1}\sum_{a\in F_b}\overline\delta(a;f)$。若有限纤维内各相应归一化计数均存在通常极限，有限和的极限等于各项极限之和，故相应不等式成为等式。仅知各项上极限一般不足以推出等号。由于 $f$ 超越，$T(r,f)\to\infty$，故复合特征中的有界误差在取归一化上极限时消失。

</div>
<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

有理函数 $R'(w)$ 非恒零，它的有限零极点及无穷点的带符号阶数和为零；微分 $dw$ 在无穷处 $\zeta=1/w$ 中写成 $-\zeta^{-2}d\zeta$，因此 $dR=R'dw$ 的阶数和为 $-2$。对任何局部点 $a$，若 $R(a)$ 有限且首项局部阶为 $e_a$，则 $dR$ 系数阶为 $e_a-1$；若 $R(a)=\infty$，则系数阶为 $-e_a-1=(e_a-1)-2e_a$。由极点计重总数 $d$，求和得
$$
-2=\sum_a(e_a-1)-2\sum_{R(a)=\infty}e_a=\sum_a(e_a-1)-2d.
$$
所以总分歧数为 $2d-2$，按纤维分组亦等于 $\sum_b(d-|F_b|)$。仅有限个点的局部次数大于一，故此和仅含有限个非零项。

</div>
<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

由截断传递不等式对有限组目标求和，取包含全部分歧目标及任意有限源目标的像，之后取非负和的上确界，得到
$$
\sum_b\overline\delta(b;g)\ge(2d-2)/d+d^{-1}\sum_a\overline\delta(a;f).
$$
若原函数的总截断亏值为二，则右端等于二。由于复合保持有限阶超越性，第137章给出 $g$ 的总截断亏值至多为二，故 $g$ 的总截断亏值恰为二。若某个纤维的传递不等式为严格不等式，则在上述有限和中总纳入该目标值，再取上确界，使左端至少比二大一个正量，矛盾。因此各纤维的截断亏值传递不等式均为等式，但普通亏值传递未必由此成为等式。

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

## 第一百四十章

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

设 $f_n\to f$ 局部一致球面收敛。每点 $z_0$ 的极限值 $f(z_0)$ 有一球面坐标图；由 $f$ 连续，在足够小闭盘内极限像位于该图紧子集，充分大指标的 $f_n$ 像也位于此图内。用相同坐标表示为全纯函数 $F_n,F$，则紧图子集上坐标连续且一致连续，故普通复值意义下一致收敛。由 Cauchy 公式，$F$ 全纯且 $F_n'\to F'$ 在稍小盘上一致。因此球面全纯性保留。若全局极限非恒 $\infty$，连通性及局部坐标的恒等定理保证其极点孤立。

球面导数为 $|F_n'|$ 乘以球面线元在这个局部坐标中的连续密度，该密度在图的紧子集上一致连续。导数和密度两因子均在稍小盘一致收敛，因此球面导数也一致收敛。任取紧集用有限个小圆盘覆盖即可。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

若族正规而有紧集 $K$ 上球面导数无统一界，可取 $f_n,z_n\in K$ 使 $f_n^\#(z_n)\to\infty$。正规性给局部一致球面收敛子列，由第1题导数在 $K$ 一致收敛，故有界，矛盾。

反之，若球面导数在每个紧集上一致有界，则任取紧集 $K$，可取仍包含于定义域的紧邻域 $K'$. 当 $z,w\in K$ 充分接近时，其连接线段包含于 $K'$，故
$$
d_{\mathrm{sph}}(f(z),f(w))\le\sup_{K',f\in\mathcal F}f^\#\,|z-w|.
$$
由此族在 $K$ 上等度连续；球面紧致保证逐点相对紧致。Arzelà–Ascoli 给一致收敛子列，对紧集穷竭作对角提取得局部一致极限。第1题保证为全纯球面映射，故族正规。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

若在 $z_0$ 不正规，对任意够小的 $r_n\downarrow0$，内盘 $r_n/2$ 的导数上界不能有限，否则 Marty 判据给该邻域正规。因此可选 $w_n,f_n$ 使 $|w_n-z_0|<r_n/2$、$r_nf_n^\#(w_n)>2n$。闭盘上函数 $(r_n-|z-z_0|)f_n^\#(z)$ 连续，边界零，在 $w_n$ 处大于 $n$，故最大点 $z_n$ 位于内部。置 $d_n=r_n-|z_n-z_0|$、$M_n=d_nf_n^\#(z_n)>n$、$\rho_n=d_n/M_n=1/f_n^\#(z_n)$。于是 $z_n\to z_0,\rho_n\to0$。

当 $|\zeta|<M_n$，有 $|z_n+\rho_n\zeta-z_0|\le|z_n-z_0|+\rho_n|\zeta|<r_n$，所以缩放 $g_n(\zeta)=f_n(z_n+\rho_n\zeta)$ 有定义。加权极大性与链式法则给
$$
g_n^\#(\zeta)=\rho_nf_n^\#(z_n+\rho_n\zeta)\le
\frac{\rho_nM_n}{r_n-|z_n+\rho_n\zeta-z_0|}
\le (1-|\zeta|/M_n)^{-1}.
$$
而 $g_n^\#(0)=1$ 恰成立。由于 $d_n\le r_n$、$M_n>n$，还有 $\rho_n<r_n/n\to0$，且定义域半径 $M_n$ 趋于无穷。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

固定整数 $R>0$，当 $M_n>2(R+1)$ 时，$g_n$ 在半径 $R+1$ 圆盘有定义，该盘内球面导数有统一界二。Marty 给在半径 $R$ 闭盘上的一致收敛子列；对整数 $R$ 逐步取子列再对角抽取，得到整个复平面上的局部一致球面极限 $g$。由第1题导数局部一致收敛，$g^\#(0)=1$ 且对固定 $\zeta$ 由 $(1-|\zeta|/M_n)^{-1}\to1$ 得 $g^\#(\zeta)\le1$，故 $g$ 非恒定。

反之，设由 $z_n\to z_0,\rho_n\to0^+$ 得到的重新标度函数列局部一致球面收敛到非恒定极限。若原族在 $z_0$ 的某邻域正规，则可从 $f_n$ 提取在 $z_0$ 的某邻域内局部一致球面收敛的子列，极限为连续球面映射 $f$。在紧 $\zeta$ 集上，$z_n+\rho_n\zeta\to z_0$ 一致成立，故所提取子列的重新标度函数收敛至常值 $f(z_0)$，与非恒定极限矛盾。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

$f_n^\#(z)=2n^2|z|/(1+n^4|z|^4)$，在原点恒零。令 $a=3^{-1/4}$，则函数 $t\mapsto 2t/(1+t^4)$ 在 $t=a$ 达全局最大值（导数为 $2(1-3t^4)/(1+t^4)^2$），故在 $z_n=a/n$ 处 $f_n^\#(z_n)=2na/(1+a^4)\to\infty$，Marty 判据排除原点附近的正规性。取
$$
c=(1+a^4)/(2a),\qquad \rho_n=c/n,\qquad
g_n(\zeta)=(a+c\zeta)^2.
$$
所得统一极限是 $g(\zeta)=(a+c\zeta)^2$；其球面导数为 $2c|a+c\zeta|/(1+|a+c\zeta|^4)$，由最大值定义处处不超过 $2ca/(1+a^4)=1$，并在缩放原点 $\zeta=0$ 取得一。

</div>

## 第一百四十一章

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

若 $g^\#\le M$，则归一化面积 $A_g(r)\le M^2\pi r^2/\pi=M^2r^2$。积分得
$$
T_A(r,g)\le M^2\int_0^r t\,dt=M^2r^2/2.
$$
两类特征函数相差有界量，故 $T(r,g)=O(r^2+1)$，增长阶至多为二。若 $g$ 为超越亚纯函数，第133章给出 $T(r,g)/\log r\to\infty$，故 $O(\log r)/T(r,g)\to0$。有理函数具有对数级特征增长，须改用其精确次数和分歧公式。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

若非恒定极限 $f$ 取得 $a$ 于 $z_0$，取小闭盘令该点为其中唯一原像，并取球面局部坐标，使盘内的像位于紧坐标图子集。充分大指标的像及变化目标 $a_n$ 也在此图内。记普通复坐标表示为 $F_n,F,b_n,b$，则 $F_n-b_n$ 一致趋向 $F-b$，后者在边界无零。Rouché 定理使大指标下的零点总重数等于 $F-b$ 的零阶 $e\ge1$。若 $m<\infty$，每个零点至少 $m$ 重，故 $e\ge m$；若 $m=\infty$，每个 $F_n-b_n$ 无零，这与 $e\ge1$ 矛盾，所以极限遗漏该值。坐标取倒数亦可处理球面无穷远值。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

逐个原像计数，若每个重数至少 $m_j$，截断计数至多原计数的 $1/m_j$，故由第一基本定理
$$
\overline N(r,a_j;g)\le N(r,a_j;g)/m_j\le(T(r,g)+O(1))/m_j .
$$
遗漏时取 $1/m_j=0$，对应普通及截断计数均为零。对有限重数下界，逐点比较能积分是由于 $r\ge1$ 时原点和非原点的积分计数权均非负。若给定 $q$ 个目标含 $\infty$，第135章第二基本定理直接给 $(q-2)T\le\sum_j\overline N_j+O(\log r)$；若不含 $\infty$，对 $q$ 个有限值应用同章公式得到 $(q-1)T\le\sum_j\overline N_j+\overline N(r,g)+O(\log r)$，利用 $\overline N(r,g)\le T$ 即得相同不等式。合并并除以 $T$；有限阶超越情形下 $O(\log r)/T\to0$，所以 $q-2\le\sum_j1/m_j$，即 $S\le2$。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

非常值有理映射次数 $d$，每个目标的球面原像总重数 $d$，分歧总和 $2d-2$。若 $g(\infty)$ 不在目标组内，所有目标的原像均有限；每个目标原像数 $\le d/m_j$。故目标原像的分歧总贡献 $\ge dS$，从而 $S\le2-2/d<2$。若该情形有遗漏目标，则其所有球面原像均在有限处，直接矛盾，也可视为预算不可能实现。

若 $g(\infty)=a_\ell$，记源点无穷远的局部次数 $e\ge1$，该目标有限原像总重数为 $d-e$，故有限原像分歧至少 $(d-e)(1-1/m_\ell)$。加上无穷远分歧 $e-1$ 及其他目标贡献，
$$
2d-2\ge dS-e(1-1/m_\ell)+e-1=dS+e/m_\ell-1 .
$$
由 $e/m_\ell\ge0$，得到 $S\le2-1/d<2$。当 $m_\ell=\infty$ 时，有限点上无该值原像，计重次数公式推出 $e=d$，同一不等式仍成立。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

若在某点的任意邻域均不正规，Zalcman 引理给出仿射重新标度极限 $g$，它非恒定且 $g^\#\le1$。球面紧致性保证有限组目标经进一步抽取子列具有共同极限 $a_j$；一致分离条件保证这些极限互异。仿射重新标度不改变原像局部次数，第2题保证极限继承全部重数下界。若 $g$ 为超越亚纯函数，由第1题知其为有限阶，第3题推出 $S\le2$；若 $g$ 为有理函数，则第4题推出 $S<2$，均与 $S>2$ 矛盾。故原族正规。

当 $S=2$ 时，非退化 Weierstrass $\wp$ 的三个半周期值和 $\infty$ 共有四个不同分歧值，其每个原像二重。因此 $f_n(z)=\wp(nz)$ 具有固定目标组，重数限制 $m_j=2$，$S=4/2=2$。选择 $\wp^\#(w)>0$ 的点（非恒定保证存在），则 $f_n^\#(w/n)=n\wp^\#(w)\to\infty$；点趋零，由 Marty 判据族在零附近不正规。这证明严格阈值不能一般放宽。

</div>

## 第一百四十二章

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

反设不存在该统一上界，选取 $f_n$、$|z_n|\le r$ 使 $|f_n(z_n)|\to\infty$，且各 $|f_n(0)|\le A$。由遗漏三个球面值的正规性判据，提取局部一致球面收敛子列，极限 $g$ 为亚纯函数或恒等于 $\infty$ 的映射。因原点值有界，极限不可能恒等于 $\infty$。若极限 $g$ 有极点，取充分小的闭盘，使 $g$ 在该盘上的像远离零且 $1/g$ 在盘内有孤立零点；各 $1/f_n$ 全纯无零点，且普通局部一致趋于 $1/g$，与 Hurwitz 定理矛盾。因而极限取值有限且全纯。在闭 $r$ 盘上极限有界，球面一致收敛等价于通常度量下一致收敛，故该子列的 $f_n$ 的模有统一上界，与选取方式矛盾。从而上界 $M(A,r)$ 存在。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

单位盘单连通且 $f$ 不取零，故 $f'/f$ 有全纯原函数，与原点选定的对数相加可得 $g$ 使 $e^g=f$。定义 $F_n=e^{g/n}$，其 $n$ 次幂为 $f$，从不取零或一。选 $n=\max(1,\lceil\log^+|f(0)|\rceil)$，此时根函数的原点模若大于一，则其对数不超过一；无论何种情况，均有 $|F_n(0)|\le e$ 且 $n\le1+\log^+|f(0)|$。由第1题
$$
\sup_{|z|\le r}|F_n(z)|\le M(e,r).
$$
故 $\log^+|f(z)|=n\log^+|F_n(z)|\le(1+\log^+|f(0)|)\log M(e,r)$，得到所求正对数界。因 $1/f$ 也是全纯且遗漏零、一，对它应用同一估计得到 $(-\log|f(z)|)_+\le C_r(1+(-\log|f(0)|)_+)$；取这与正对数的较大值即得 $|\log|f(z)||\le C_r(1+|\log|f(0)||)$。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

选 $n=\max(1,\lceil|\log|f(0)||\rceil)$，根函数 $F_n$ 满足 $e^{-1}\le|F_n(0)|\le e$，由第1题知半单位盘上的模至多 $M(e,1/2)$。Cauchy 给 $|F_n'(0)|\le2M(e,1/2)$。从 $f=F_n^n$ 得
$$
|f'(0)|=n|f(0)|\,|F_n'(0)/F_n(0)|
\le2eM(e,1/2)|f(0)|(1+|\log|f(0)||).
$$
对 $1-f$ 也给同一常数，取两界最小。任取 $z$，以 $\psi_z(w)=(z+w)/(1+\overline zw)$ 复合，$f\circ\psi_z$ 同样遗漏零、一，且 $(f\circ\psi_z)'(0)=(1-|z|^2)f'(z)$，所以在原点所得双界推广到所有盘内点。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

令 $g(w)=(f(Rw)-a_0)/(a_1-a_0)$，它在单位盘全纯且遗漏零、一，初值 $g(0)=(a-a_0)/(a_1-a_0)=\alpha$、导数 $g'(0)=Rb/(a_1-a_0)$。由第3题原点估计，
$$
R\le\frac{C|a_1-a_0|}{|b|}
\min\{|\alpha|(1+|\log|\alpha||),|1-\alpha|(1+|\log|1-\alpha||)\}.
$$
也可将 $C|a_1-a_0||\alpha|$ 及第二项的对应系数分别化为 $C|a-a_0|$ 与 $C|a_1-a|$。由 $b\ne0$ 且 $a$ 不等于任一遗漏值，右端为有限量；故不可能延拓至超过该上界的圆盘并同时遗漏给定两值。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

给定一个遗漏点 $a_0$、初值 $a\ne a_0$、导数 $b\ne0$，整函数
$$
f(z)=a_0+(a-a_0)e^{bz/(a-a_0)}
$$
满足 $f(0)=a,f'(0)=b$，且全平面不取 $a_0$，所以不存在单个遗漏值下同样的有限半径上限。

若整函数同时漏去两个相异值，对输出作非退化仿射变换归一为漏零、一的整函数 $g$，并在任一 $z_0$ 考察 $w\mapsto g(z_0+Rw)$。第3题在原点给 $R|g'(z_0)|\le C|g(z_0)|(1+|\log|g(z_0)||)$，右端不依赖 $R$，令 $R\to\infty$ 得 $g'(z_0)=0$，所以原函数也满足 $f'(z_0)=0$。$z_0$ 任意，故 $f$ 常值。此论证通过统一漏值族根归一化导数界重新获得小 Picard 结论。

</div>

## 第一百四十三章

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

设全平面非恒定亚纯函数 $G$ 满足固定目标值的原像重数下界且 $S>2$，选取 $w$ 使 $G^\#(w)>0$。考虑 $G_n(z)=G(nz)$，自变量的仿射变换为双全纯映射，故保持重数下界。由第141章原函数族正规。但 $G_n^\#(w/n)=nG^\#(w)\to\infty$ 且 $w/n\to0$，与 Marty 判据矛盾。若非恒定 $g$ 定义于 $\mathbb C^\times$，则令 $G(w)=g(e^w)$。因指数映射处处局部双全纯且满射到穿孔平面，$G$ 在全平面亚纯、非恒定且继承重数限制，与上述结论矛盾。故穿孔平面上的这类函数也必为常值。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

任意 $r_n\downarrow0$，$f(r_n\zeta)$ 最终在每个固定环带上有定义且保持重数约束。由第141章在逐个相对紧环带上抽取再对角，得到 $\mathbb C^\times$ 上局部一致球面极限 $g$；若非常值，Rouché 重数保留证明给相同限制，第1题排除。所以存在常量极限子列。若 $\omega(r)\not\to0$，取 $r_n$ 使 $\omega(r_n)\ge\epsilon>0$。上述子列在单位圆上一致趋常量，其像直径趋零，矛盾。

若 $|z|f^\#(z)$ 不趋零，存在 $z_n\to0$ 使该量下界 $\epsilon>0$，置 $r_n=|z_n|$，必要时抽取子列使它单调下降至零，则缩放函数 $f_n$ 在 $\zeta=z_n/r_n$ 的球面导数为 $r_n f^\#(z_n)\ge\epsilon$。抽取常量极限子列后，由第140章球面导数局部一致收敛，在整个单位圆应趋零，矛盾。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

取 $r_0$ 使所有 $r\le r_0$ 的球面圆周振荡 $\le1/16$。施保持球面线元的 Möbius 旋转 $M$ 将 $f(r_0)$ 送到零，令 $h=M\circ f$。由从零的球面距离为 $\arctan|w|$，外圆 $|h|\le\tan(1/16)<1/8$。

若向内某圆有 $|h|\ge1/2$，在外圆与该圆形成的闭环上，连续函数 $\arctan|h|$ 的圆周最大值连续，取最大半径 $r_1$ 使该最大值为 $\arctan(1/2)$。则 $r_1\le|z|\le r_0$ 上 $|h|\le1/2$，无极点，故全纯。因 $h$ 在该闭圆环的邻域全纯且圆环不含零点，$h(z)/z$ 在该邻域全纯，由 Cauchy 定理可知该闭环的圆周平均 $c=(2\pi i)^{-1}\int_{|z|=r}h(z)\,dz/z$ 保持常数，由外圆知 $|c|<1/8$。内圆任意两像值模不超过 $1/2$，于是
$$
|h(z)-h(w)|\le(5/4)\chi(h(z),h(w))
\le(5/4)(1/16)=5/64 .
$$
对 $w$ 的圆周参数取平均，得到 $|h(z)-c|\le5/64$，于是 $|h(z)|<13/64<1/2$，与阈值条件矛盾。故整个内穿孔盘无极点且有界，$h$ 可全纯延拓，逆球面旋转给出原函数 $f$ 的亚纯延拓。圆周平均不变性只能用于不含极点的圆环，故前面的阈值论证不可省略。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

若穿孔盘亚纯函数有互异固定目标及 $S>2$ 的重数限制，第2题推出所有小圆球面振荡趋零，第3题给原点亚纯延拓。其逆否命题即本性亚纯奇点处任何固定局部重数组合均须 $S\le2$。若在某穿孔邻域内三个不同球面值各只有有限个原像，缩小内盘避开三组有限点即可完全遗漏三值；相应 $m_j=\infty$，预算 $S=3>2$，矛盾。对本性奇点，因此至多两个值不是每个穿孔邻域都有无穷多原像。同样，两个遗漏值再加第三个全部原像至少二重的值给 $S=1+1+1/2=5/2$，故也不可能在本性奇点的穿孔邻域同时成立。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

$f(z)=e^{1/z}$ 从不取零，且在穿孔盘处处有限，故漏掉零与无穷，预算二。Laurent 展开 $\sum_{n\ge0}z^{-n}/n!$ 含无限多个非零负幂，故零点是本性奇点。对 $f(z)=\wp(1/z)$，$\wp$ 的三个有限半周期值与无穷远四个分歧值各原像二重；$1/z$ 在穿孔盘处处局部双全纯，保留重数，故预算 $4(1-1/2)=2$。取不同非零格点 $\lambda_n$ 趋无穷，$z_n=1/\lambda_n\to0$ 是极点；若固定 $a\notin\Lambda$，$z_n'=1/(a+\lambda_n)\to0$ 且函数值恒为有限 $\wp(a)$。原点既不能全纯可去（极点累积）也不能为极点（有限值序列），所以不可亚纯延拓。两个例子分别说明漏值和有限分歧重数导致的预算等号均不能阻止本性奇点。

</div>

## 第一百四十四章

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

由于非零齐次多项式的非零因子均可取为齐次多项式（其最低及最高齐次次数分别相加），故只需检验齐次公因子。齐次形式 $F=Y^dP(X/Y),G=Y^dQ(X/Y)$ 互素：如果一个齐次公因子在 $Y=1$ 后不为常数，就违反 $P,Q$ 在 $K[w]$ 上的互素性；如果去齐次后为非零常数，该齐次形式只是某次 $Y$ 的常数倍，但 $F,G$ 不同时被 $Y$ 整除，因为其至少一个有 $X^d$ 项。$\dim_K\mathcal H_j=j+1$，故 Sylvester 线性映射 $(U,V)\mapsto UF+VG$ 的两边维数同为 $2d$。若像为零，则由互素性 $G\mid U$，而 $\deg U=d-1<d$，所以 $U=0$ 进而 $V=0$，映射是同构。设其矩阵 $M$ 的行列式 $\mathcal R\ne0$。用 $\operatorname{adj}M$ 作用于 $X^{2d-1}$、$Y^{2d-1}$ 的系数向量，得到相应系数对 $(U_1,V_1),(U_2,V_2)$，因 $M\operatorname{adj}M=\mathcal RI$，有
$$
U_1F+V_1G=\mathcal RX^{2d-1},\quad
U_2F+V_2G=\mathcal RY^{2d-1}.
$$
各形式的齐次次数均为 $d-1$，其系数是原系数的线性组合构成的矩阵的 $(2d-1)$ 阶余子式，故为原系数的次数至多 $2d-1$ 的多项式；结式则是次数至多 $2d$ 的多项式。该构造不引入结式分母，因而局部系数的极点阶数具有只依赖于原系数极点阶数和固定次数的上界。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

在避开系数、结式及非恒零项的相应孤立奇点的普通基点（允许 $P(f)\equiv0$），$W=\max(1,|f|)$、$M_c=\max(1,|c_1|,\ldots,|c_M|)$。由于每个 $P(f),Q(f)$ 至多 $d+1$ 项，绝对值 $\le(d+1)M_cW^d$。用上题的两恒等式代 $X=f,Y=1$，每个 $U_i,V_i$ 的绝对值 $\le C_d M_c^{2d-1}W^{d-1}$，选择 $X$ 或 $Y$ 中绝对值等于 $W$ 的恒等式，得
$$
|\mathcal R|W^{2d-1}\le C_d M_c^{2d-1}W^{d-1}\max(|P(f)|,|Q(f)|).
$$
两界取对数得到
$$
-(2d-1)\log M_c-\log^+|1/\mathcal R|-O(1)
\le\log\max(|P(f)|,|Q(f)|)-d\log W\le\log M_c+\log(d+1).
$$
由于 $\log M_c\le\sum_\ell\log^+|c_\ell|$，取圆周均值给误差上界 $C_d\sum_\ell m(r,c_\ell)+m(r,1/\mathcal R)+O(1)$。结式是原系数多项式，其特征由第132章加法乘法及倒数估计控制，因此均值误差为 $O(\sum_\ell T(r,c_\ell)+1)$。圆周上的奇点仅有限个，非零亚纯函数在其局部 Laurent 首项为 $c(z-\zeta)^k$，对数奇性由常数加 $|k|\,|\log|\theta-\theta_0||$ 控制而可积。即使 $P(f)\equiv0$，最大值由非零的 $Q(f)$ 提供，仍有相同结论。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

设 $\ell_\zeta=\min(\operatorname{ord}_\zeta P(f),\operatorname{ord}_\zeta Q(f))$。$h$ 的极阶为 $\operatorname{ord}_\zeta Q(f)-\ell_\zeta$，故 $N(r,h)=\mathfrak N_r(\operatorname{ord}Q(f)-\ell)$。圆周上 $\log^+|h|=\log\max(|P(f)|,|Q(f)|)-\log|Q(f)|$，Jensen 公式给 $\langle\log|Q(f)|\rangle_r=\log|q_0|+\mathfrak N_r(\operatorname{ord}Q(f))$，二者抵消得到
$$
T(r,h)=\langle\log\max(|P(f)|,|Q(f)|)\rangle_r-\log|q_0|-\mathfrak N_r(\ell).
$$
局部令 $t=z-\zeta$、$m_\zeta=\min(0,\operatorname{ord}_\zeta f)$，置 $(X,Y)=(t^{-m_\zeta}f,t^{-m_\zeta})$，两者全纯且至少一项非零。设 $L_\zeta=\ell_\zeta-dm_\zeta$，齐次性给这是 $\min(\operatorname{ord}F(X,Y),\operatorname{ord}G(X,Y))$。原系数极阶最大值 $b_\zeta$ 保证 $L_\zeta\ge-b_\zeta$。伴随形式系数由次数界知极阶最多 $(2d-1)b_\zeta$，用非零坐标对应的 Bézout 恒等式，左侧赋值 $\operatorname{ord}_\zeta\mathcal R$，右侧至少 $L_\zeta-(2d-1)b_\zeta$，所以
$$
-b_\zeta\le L_\zeta\le\operatorname{ord}_\zeta\mathcal R+(2d-1)b_\zeta .
$$
因此 $|L_\zeta|\le|\operatorname{ord}_\zeta\mathcal R|+2d b_\zeta$。由于 $r\ge1$ 时所有权重非负，其绝对加权和至多为 $N(r,\mathcal R)+N(r,1/\mathcal R)+2d\sum_\ell N(r,c_\ell)$，由特征函数的加法、乘法和倒数估计知为 $O(H_c(r)+1)$。特别地，$L$ 的支集包含于结式零极点及原系数极点之中，因而局部有限。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

由第2题，圆周项为 $dm(r,f)+O(H_c(r)+1)$。由第3题，$\mathfrak N_r(\ell)=d\mathfrak N_r(m)+O(H_c(r)+1)$，其中  $\mathfrak N_r(m)=-N(r,f)$。将二式代入特征函数的共同赋值恒等式，将常数 $\log|q_0|$ 吸收到 $O(1)$ 内，得到
$$
T(r,P(f)/Q(f))=d(m(r,f)+N(r,f))+O(H_c(r)+1)=dT(r,f)+O(H_c(r)+1).
$$
若 $P(f)\equiv0,Q(f)\not\equiv0$，则 $h\equiv0$，$\ell=\operatorname{ord}Q(f)$、圆周项为 $\langle\log|Q(f)|\rangle_r$，故同一账本由 Jensen 精确给零；不需除以恒零函数。系数域互素性不可省去：取 $P(w)=w(w+1),Q(w)=w+1$，若误用形式次数二，会预测 $T(r,f)=2T(r,f)+O(1)$，而实际比值 $f$，对 $f=e^z$ 显然不成立。应先在系数域约分成 $w,1$ 再用次数一的公式。结式在未约分情况下也恒为零，不能提供下界。这里对零函数按第132章取 $T(r,0)=0$ 及 $\log^+0=0$；因而前述等式适用于分子恒零而分母不恒零的情形。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

对任一非零基点有理系数 $c_\ell(z)$，第132章有 $T(r,c_\ell)=\deg(c_\ell)\log r+O(1)$（常数函数只是 $O(1)$），有限和 $H_c(r)=O(\log r)$。于是前题给
$$
T(r,P(f)/Q(f))=dT(r,f)+O(\log r).
$$
若存在非零 $P\in\mathbb C(z)[w]$ 使 $P(f)=0$，若 $\deg_wP=0$ 则其非零基点系数不可能恒零；故 $d=\deg_wP\ge1$。令 $Q=1$，自然互素，且 $P(f)/Q=0$ 的特征为零，得 $0=dT(r,f)+O(\log r)$。因 $T(r,f)\ge0$，推出 $T(r,f)=O(\log r)$，第133章有理性判据遂说明 $f$ 必为有理函数，与超越性矛盾。这个结论并不要求 $f$ 有限阶。

</div>

## 第一百四十五章

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

在 $f$ 的极点 $\zeta$，若首项 $a(z-\zeta)^{-m}$，则 $f'$ 首项 $-ma(z-\zeta)^{-m-1}$，极阶增加一；在其余点全纯性保持。故 $N(r,f')=N(r,f)+\overline N(r,f)$。有限阶对数导数引理给 $m(r,f'/f)=O(\log r)$，而 $f'=f(f'/f)$，由乘积邻近界得到 $m(r,f')\le m(r,f)+O(\log r)$。相加即
$$
T(r,f')\le T(r,f)+\overline N(r,f)+O(\log r).
$$
因 $f$ 非恒定，方程分子不可能恒为零。若 $f'=P(z,f)/Q(z,f)$ 且 $d=\max(\deg_wP,\deg_wQ)\ge1$，第144章有理系数版本给 $T(r,f')=dT(r,f)+O(\log r)$，所以 $(d-1)T(r,f)\le\overline N(r,f)+O(\log r)\le T(r,f)+O(\log r)$。若 $d\ge3$，则 $T(r,f)=O(\log r)$，由第133章判据 $f$ 有理。若 $f$ 整函数，则 $\overline N=0$，$d\ge2$ 已导致同样矛盾。若 $d=0$，右边仅为基点有理函数，$f'$ 有理。因亚纯导数在每个有限极点的留数为零，其有理部分分式没有简单极点项，逐项积分为有理函数，加上多项式积分可构造有理原函数，与 $f$ 相差常数。故次数零也不可能产生超越解。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

$d=2$ 时前题给 $T(r,f)-\overline N(r,f)=O(\log r)$，左边为 $m(r,f)+N(r,f)-\overline N(r,f)$，两项非负。若只有有限个极点，则 $\overline N=O(\log r)$，故 $T=O(\log r)$ 与超越性矛盾。若存在无穷多个多重极点，任取 $M$ 个（可避免原点），每个对 $N-\overline N$ 的贡献至少为 $\log(r/|\zeta_j|)$，因此
$$
\liminf_{r\to\infty}\frac{N(r,f)-\overline N(r,f)}{\log r}\ge M.
$$
由 $M$ 的任意性，与 $O(\log r)$ 矛盾，故多重极点只有有限个。取极点 $\zeta$，避开全部基点系数极点以及 $P,Q$ 最高次项系数零点；因例外点有限且极点无限，此点必存在。设极点阶数为 $m\ge1$、$p=\deg_wP,q=\deg_wQ$，则 $P(z,f)$、$Q(z,f)$ 的有符号极点阶数分别为 $mp,mq$（次数为零时取零）。由 $f'$ 与比值的极点阶数相同，得到 $m+1=m(p-q)$。所以 $p-q$ 是大于一且至多为二的整数，从而 $p-q=2,m=1$。由 $d=2$ 得 $p=2,q=0$，排除了依赖 $w$ 的非平凡分母。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

当 $d=q=1$，基点有理系数长除把右端写成 $a(z)+b(z)/(f-c(z))$，$b\ne0$ 由互素性保证。若 $f$ 在避开系数极点及首项零点的普通点有阶 $m$ 的极点，则方程极阶要求 $m+1=m(p-q)$，可是 $p\le1,q=1$，不可能，故 $f$ 极点有限。$g=f-c$ 也仅有限极点；在避开这些极点、$a,b,c$ 极点及 $b$ 零点的其余点，$g$ 零点会导致方程右端出现极点而左端全纯，故 $g$ 零点也有限。又 $T(r,g)\le T(r,f)+T(r,c)+O(1)$，所以 $g$ 有限阶。

对数导数 $h=g'/g$ 只有有限简单极点，因为在 $g=t^\ell v$ 的局部表达中 $h=\ell/t+v'/v$。其计数为 $O(\log r)$，邻近项由有限阶对数导数引理也为 $O(\log r)$，故 $T(r,h)=O(\log r)$，推得 $h$ 基点有理。代入 $f'=g'+c'=hg+c'=a+b/g$ 得 $hg^2+(c'-a)g-b=0$。非零常数项 $-b$ 保证系数多项式不恒零。如果其余系数全零，方程直接矛盾；否则第144章表明亚纯 $g$ 满足非零基点有理系数多项式方程便必有理。于是 $f=g+c$ 有理，矛盾。故次数一允许的只有对 $w$ 的一次多项式，这与次数二结论合并即 Riccati 必要分类。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

在 $a_2$ 全纯非零、$f$ 全纯的单连通小域内，取 $y=\exp(-\int a_2f)$，则 $f=-y'/(a_2y)$。微分得
$$
f'=-\frac{y''}{a_2y}+\frac1{a_2}\left(\frac{y'}y\right)^2+\frac{a_2'}{a_2^2}\frac{y'}y .
$$
Riccati 方程的右端为 $(y'/y)^2/a_2-(a_1/a_2)y'/y+a_0$。平方项相消，乘以 $a_2y$，整理得到 $y''-(a_1+a_2'/a_2)y'+a_2a_0y=0$。反之，若 $y$ 是此线性方程的不恒为零的解，在 $y\ne0$ 处逆推上述等式，即得 $-y'/(a_2y)$ 满足 Riccati 方程。在系数全纯的点，若 $y(\zeta)=y'(\zeta)=0$，由初值唯一性有 $y\equiv0$，故非零解的零点简单。若 $y=t v$、$v(\zeta)\ne0$，则 $y'/y=1/t+v'/v$，且 $1/a_2$ 在 $\zeta$ 处全纯非零。因此 $f$ 有简单极点，留数为 $-1/a_2(\zeta)$。以上为普通点处的局部结论，系数奇点另需讨论。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

$\tan z=-i(e^{2iz}-1)/(e^{2iz}+1)$ 是指数的固定 Möbius 变换，因此第132、138章给 $T(r,\tan z)=2r/\pi+O(1)$，属有限阶超越亚纯函数。微分恒等式 $(\tan z)'=1+\tan^2z$ 展示次数二 Riccati 方程；$e^z$ 无极点、$T(r,e^z)=r/\pi$ 且 $(e^z)'=e^z$，故展示次数一的整函数分支。对 $f'=(f^2+1)/(f-2)$，分子分母在 $\mathbb C(z)[w]$ 中互素（分母根二使分子为五），总次数二。题2证明次数二的有限阶超越亚纯解必须对应 $p=2,q=0$，这里 $p=2,q=1$，不可能。等价地，若存在此解，必有普通极点阶 $m$，方程两侧极阶分别为 $m+1$ 和 $m(2-1)=m$，直接矛盾。结论只排除了所述有限阶超越亚纯解，并不宣称无任何局部解或已处理所有无穷阶情形。

</div>

## 第一百四十六章

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

第145章对有限阶非恒定亚纯 $f$ 给 $T(r,f')\le T(r,f)+\overline N(r,f)+O(\log r)\le2T(r,f)+O(\log r)$，所以 $f'$ 仍有限阶。超越 $f$ 的任何固定阶导数都不可能恒定，否则从局部积分得到多项式再用亚纯恒等原理全平面一致，矛盾。归纳可得每个 $f^{(j)}$ 均非恒定有限阶。由第134章，
$$
m(r,f^{(j+1)}/f^{(j)})=O_j(\log r).
$$
有限乘积 $\prod_{j=0}^{k-1} f^{(j+1)}/f^{(j)}$ 在亚纯意义下约分为 $f^{(k)}/f$。利用 $m(r,uv)\le m(r,u)+m(r,v)$，得 $m(r,f^{(k)}/f)\le\sum_{j=0}^{k-1}m(r,f^{(j+1)}/f^{(j)})=O_k(\log r)$。有限阶的一阶对数导数引理在所有充分大半径上统一成立，故此处有限项的余项估计也统一成立；由于 $k$ 固定，不要求常数关于 $k$ 一致。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

对 $M_\alpha[f]=\prod_{j=0}^k(f^{(j)})^{\alpha_j}$，记 $d_\alpha=\sum_j\alpha_j,\ell_\alpha=\sum_j j\alpha_j$。有分解
$$
M_\alpha[f]=f^{d_\alpha}\prod_{j\ge1}(f^{(j)}/f)^{\alpha_j}.
$$
故邻近函数 $m(r,c_\alpha M_\alpha)\le d_\alpha m(r,f)+m(r,c_\alpha)+O(\log r)$。对有限和用 $\log^+|\sum_\alpha w_\alpha|\le\log(\#\text{项})+\sum_\alpha\log^+|w_\alpha|$ 会重复计算多个 $d_\alpha$；这里改用共同因子：逐点在任意非奇点，
$$
|P[f]|\le \max(1,|f|)^{d(P)}\sum_\alpha |c_\alpha|\prod_{j\ge1}|f^{(j)}/f|^{\alpha_j}.
$$
再估计剩余和的对数正部并用题1，得到 $m(r,P[f])\le d(P)m(r,f)+\sum_\alpha m(r,c_\alpha)+O(\log r)$。

若 $f$ 在点 $\zeta$ 有极阶 $m\ge1$，$f^{(j)}$ 极阶 $m+j$，单项式极阶 $d_\alpha m+\ell_\alpha$。乘系数后的极阶最多再加该系数极阶；整体和的极阶不超过各项最大值，因此局部由 $d(P)m+\ell(P)+\sum_\alpha \operatorname{poleord}_\zeta c_\alpha$ 控制。若 $f$ 在此全纯，则每个导数全纯，极点仅来自系数，局部界无需前两项。在 $r\ge1$ 时，原点权 $\log r$ 与非原点权 $\log(r/|\zeta|)$ 均非负，故将这些局部数按 $N$ 的权加总，得 $N(r,P[f])\le d(P)N(r,f)+\ell(P)\overline N(r,f)+\sum_\alpha N(r,c_\alpha)$。次数控制极阶中 $m$ 的系数，导数权重控制每个极点增出的阶数，两者不同。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

设 $f^nP[f]=Q[f]$ 且 $d(Q)\le n$。圆周上非奇点划成 $D_0:|f|\le1$ 与 $D_1:|f|>1$。在 $D_0$，因 $d_\alpha\ge0$，原表达式中每个 $P$ 项满足
$$
|c_\alpha M_\alpha[f]|\le |c_\alpha|\prod_{j\ge1}|f^{(j)}/f|^{\alpha_j}.
$$
在 $D_1$ 上采用表示式 $P[f]=Q[f]/f^n$，各 $Q$ 的单项式的函数幂因子 $|f|^{d_\beta-n}\le1$，故亦由相应系数和高阶对数导数之积控制。对有限和取对数正部，再以系数及对数导数的对数正部之和给出上界。由于该上界非负，各部分积分均可扩大到整个圆周；由第1题，得
$$
m(r,P[f])\le\sum_{\alpha}m(r,c_\alpha)+\sum_\beta m(r,b_\beta)+O(\log r).
$$
若系数有理，则所有系数邻近项均 $O(\log r)$，故 $m(r,P[f])=O(\log r)$。这不意味着其极点计数很小。如果 $f$ 只有有限多个极点，其导数也只在这些点有极点，结合有理系数的有限极点知 $P[f]$ 仅有限极点且各阶有限，故 $N(r,P[f])=O(\log r)$。此时才有 $T(r,P[f])=O(\log r)$，由第133章有理性判据得 $P[f]$ 有理。若 $P[f]\equiv0$，有理性及邻近结论直接成立。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

若 $n=1$，右端次数至多零就是基点有理函数，直接使 $f$ 有理。若 $n\ge2$，假设 $f^n=Q[f]$、$d(Q)\le n-1$，写成 $f^{n-1}P[f]=Q[f]$，其中 $P[f]=f$。应用题3的 Clunie 型估计（指数取 $n-1$），得 $m(r,f)=O(\log r)$。有限极点假设给 $N(r,f)=O(\log r)$，所以 $T(r,f)=O(\log r)$。第133章判据说明 $f$ 为有理函数，与超越性矛盾。整函数无极点，当然满足仅有限极点的假设，故同样被排除。若存在无穷多个极点，不能直接从 $m(r,f)=O(\log r)$ 推出有理性；这一点在下一题中反而用于证明解必有无穷极点。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

设 $f^{(k)}+f^n=a(z)$，$n\ge2,k\ge1,a$ 有理，并假设有限阶超越亚纯解存在。因 $f^n=a-f^{(k)}$ 的右端微分次数至多一，不超过 $n-1$，题4说明 $f$ 的极点不能有限。故存在避开 $a$ 有限极点的 $f$ 极点。若其极阶 $m\ge1$，则 $f^{(k)}$ 极阶为 $m+k$（首系数为 $(-1)^k m(m+1)\cdots(m+k-1)$ 乘原首系数，非零），$f^n$ 极阶为 $mn$。二者的最高阶若不同，无法相消，右端全纯便矛盾。故 $m+k=mn$，即 $m=k/(n-1)$ 必为正整数，所以 $n-1\mid k$。若局部主项为 $c(z-\zeta)^{-m}$，其最高极阶系数相消还给 $c^{n-1}=(-1)^{k+1}m(m+1)\cdots(m+k-1)$，在 $n=k=2$ 时为 $c=-6$。对 $n=3,k=1$ 整除不成立，无有限阶全平面超越亚纯解。取 $f=-6\wp$，由 $\wp''=6\wp^2-g_2/2$ 得 $f''+f^2=-36\wp^2+3g_2+36\wp^2=3g_2$，此为 $n=2,k=2$ 的方程，有实际椭圆函数解；其普通极点二阶，正好 $m=k/(n-1)=2$。非退化椭圆函数有限阶且有无穷极点，故必要条件实际允许这种情形。

</div>

## 第一百四十七章

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

若 $f$ 极点无限，对任意整数 $M$ 固定至少 $M$ 个计数极点（若重数计入同样可以），在大 $r$ 时各贡献 $\log r-\log|\zeta|$（原点项为其重数乘 $\log r$），故 $\liminf T(r,f)/\log r\ge\liminf N(r,f)/\log r\ge M$。$M$ 任意，结论成立。

若仅有有限个极点，取非零多项式 $p$ 消去全部极点，使 $g=pf$ 为超越整函数。由 $T(r,g)\le T(r,f)+O(\log r)$，只需证明 $T(r,g)/\log r\to\infty$。整函数的 $\log^+|g|$ 次调和，由 Poisson 上界在 $|z|=r/2$ 处有 $\log^+|g(z)|\le3m(r,g)=3T(r,g)$，其中核的最大值为 $(r+|z|)/(r-|z|)=3$。记 $g=\sum a_n z^n$，若 $a_n\ne0$，Cauchy 估计给出 $M_g(r/2)\ge|a_n|(r/2)^n$，故 $3T(r,g)\ge n\log(r/2)+\log|a_n|$。超越性意味着非零系数的次数无上界；除以 $\log r$ 取下极限至少为 $n/3$，再由 $n$ 可任意大得结论，利用乘法增长界回推 $f$ 即可。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

记 $g=f-a$，则每个导数 $f^{(j)}=a^{(j)}+g^{(j)}$。在微分多项式变量中逐项用二项式展开，选择每个因子的 $a^{(j)}$ 部分所得零阶总项恰为 $P(z,a,a',\ldots)=P[a]$；其余每项至少有一个 $g^{(j)}$ 因子，因此方程变为
$$
0=P[a]+\sum_{d_\alpha\ge1}b_\alpha(z)\prod_{j=0}^k(g^{(j)})^{\alpha_j}.
$$
系数 $b_\alpha$ 由原有理系数、整数二项系数和 $a^{(j)}$ 的有限和积构成，全为基点有理函数。$g$ 是超越亚纯函数而非恒零，且假设 $P[a]\not\equiv0$，可在亚纯意义除以 $gP[a]$。将每项分解为 $g^{d_\alpha}\prod_{j\ge1}(g^{(j)}/g)^{\alpha_j}$，得到
$$
1/g=-\sum_{d_\alpha\ge1}(b_\alpha/P[a])g^{d_\alpha-1}\prod_{j\ge1}(g^{(j)}/g)^{\alpha_j}.
$$
由于 $P[a]$ 由有理系数以及有理函数的各阶导数经有限代数运算得到，故商的各系数仍有理。若展开后非常数项全为零，则原等式化为 $P[a]=0$，与假设矛盾。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

由第132章算术界，$g=f-a$ 仍有限阶、超越。$m(r,1/g)$ 只在 $|g|\le1$ 的圆周部分有贡献；在这里题2的每项包含的幂 $g^{d_\alpha-1}$ 模至多一，因为 $d_\alpha\ge1$。因此对数正部可由固定常数、所有系数 $b_\alpha/P[a]$ 与对应对数导数 $g^{(j)}/g$ 的对数正部之和控制。扩大非负积分到整圆周，系数均有理，其邻近项 $O(\log r)$；第146章对有限阶超越 $g$ 给高阶对数导数邻近 $O(\log r)$，故
$$
m(r,1/g)=O(\log r).
$$
再由加法特征界双向使用，$T(r,g)=T(r,f)+O(\log r)$，倒数界给 $T(r,1/g)=T(r,f)+O(\log r)$。减去 $m(r,1/g)$ 得 $N(r,1/(f-a))=T(r,f)+O(\log r)$。题1表明主特征远大于 $\log r$，所以比值趋一，$\delta(a;f)=0$；若零点有限，则计数仅 $O(\log r)$，与主阶矛盾，故差函数 $f-a$ 有无穷多个不同零点（非恒零亚纯函数的单点零阶有限）；这正是这里约定的移动目标原像。若 $P[a]\equiv0$，展开无非零常数项，题2除以 $P[a]$ 的步骤不合法，因而此估计无法用来断言该目标也无亏值。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

设 $a$ 为非恒定有理函数。若在无穷远有极阶 $m\ge1$，写 $a(z)=cz^m+\cdots,c\ne0$，则 $a'$ 的首项次数 $m-1$，$1+a^2$ 的首项次数 $2m$，不可能相等。若无穷远为普通有限值，$a(z)\to b$、$a'\to0$，故 $b^2+1=0$，$b=\pm i$。因非恒定，$a=b+cz^{-m}+O(z^{-m-1})$，其中 $m\ge1,c\ne0$。则 $a'=-mc z^{-m-1}+O(z^{-m-2})$；$1+a^2=2bc z^{-m}+O(z^{-m-1})$，$b\ne0$，仍然首项次序不符。故有理解只能为 $a\equiv\pm i$，这两个确实满足方程。

$\tan z$ 为指数的固定 Möbius 复合，有限阶且满足 $f'=1+f^2$。题3对任意有理移动目标 $a$ 除 $\pm i$ 外都适用，故 $N(r,1/(\tan z-a))=T(r,\tan z)+O(\log r)$，亏值零。由 $\tan z=-i(e^{2iz}-1)/(e^{2iz}+1)$，若有限值等于 $i$，交叉相乘给 $e^{2iz}=0$，不可能；若等于 $-i$，则会给 $-1=1$。所以 $\pm i$ 全部省略，固定目标亏值均一。其他任何有理目标不是方程解，故都不可能有正亏值。这里的有限常值及有理移动目标不包括球面无穷远值；后者须根据极点积分计数另行判定。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

$f=e^z/(1+e^z)$，微分得 $f'=e^z/(1+e^z)^2=f(1-f)$，由 Möbius 复合增长定律知有限阶。$f=0$ 要求 $e^z=0$，$f=1$ 要求 $e^z=1+e^z$，皆不可能；分母为零时是极点而非有限值。对有理目标 $a$，若要成为方程解则满足 $a'=a-a^2$。若在无穷远有极阶 $m\ge1$，导数次数 $m-1$ 与右端主项 $-a^2$ 的次数 $2m$ 冲突。若无穷远为有限值 $b$，需 $b-b^2=0$，即 $b=0$ 或 $1$；非恒定则 $a=b+cz^{-m}+\cdots,c\ne0,m\ge1$。此时右端首项为 $(1-2b)c z^{-m}$，系数非零；左端首项为 $-mc z^{-m-1}$，仍冲突。故有理解仅常数 $0,1$，题3使所有其他有理目标的亏值为零并具有计数主阶。一般引理只在 $P[a]\ne0$ 时提供零亏值；若 $a$ 是解，仅表示引理无法给界，不能反推正亏值。例如 $\sin z$ 满足 $f''+f=0$，常值 $a=0$ 是该方程的一解，但 $\sin z$ 有无穷零点 $k\pi$。第132章计数及 $T(r,\sin z)\sim2r/\pi$（可由指数表达与有理复合定律得到：$\sin z=(e^{iz}-e^{-iz})/(2i)$ 是 $e^{iz}$ 的二次有理复合），使 $N(r,1/\sin z)\sim2r/\pi$，故零目标亏值仍为零。这给必要条件不充分的明确反例。

</div>

## 第一百四十八章

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

令 $q=|c|$。球面导数的平移变换给
$$
A_{f_c}(t)=\frac1\pi\int_{|w-c|<t}(f^\#(w))^2 dA(w)
\le A_f(t+q).
$$
选 $t_0>0$ 使 $q/t_0\le\eta$，则对 $r>t_0$，
$$
T_A(r,f_c)\le T_A(t_0,f_c)+\int_{t_0+q}^{r+q} A_f(s)\frac{ds}{s-q}
\le T_A(t_0,f_c)+(1+\eta)T_A(r+q,f).
$$
末式由 $s/(s-q)\le1+\eta$ 以及面积非负得到。第133章的 $T_A(r,f)=T(r,f)+O(1)$ 既适用于原亚纯函数也适用于其平移，因此 $T(r,f_c)\le(1+\eta)T(r+q,f)+O_{f,c,\eta}(1)$。再将 $f_c$ 平移 $-c$，得到 $T(r,f)\le(1+\eta)T(r+q,f_c)+O(1)$。乘法常数、加法常数和半径的固定平移均不改变 $\limsup\log^+T/\log r$，故两个不等式分别给出两个方向的增长阶比较，从而阶数相同。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

三角不等式给 $|z+c-a|/|z-a|\le1+q/|z-a|$，也给倒数 $\le1+q/|z+c-a|$。故绝对对数差至多这两个正对数之和。对 $0<\alpha<1$，不等式 $\log(1+t)\le C_\alpha t^\alpha$ 成立，因为 $t\in[0,1]$ 可用 $\log(1+t)\le t$，$t\ge1$ 可用 $\log(1+t)\le\log2+\log t\le\log 2+(t^\alpha-1)/\alpha$。所以
$$
|\log|z+c-a|-\log|z-a||\le C_\alpha q^\alpha(|z-a|^{-\alpha}+|z-(a-c)|^{-\alpha}).
$$
第134章的圆周分数阶矩估计对任意复中心一致成立，两项的平均各至多为 $C_\alpha' r^{-\alpha}$，故得结论。即使某奇点位于圆周上，剔除相应的有限点后，其余部分由可积的分数阶幂函数控制，绝对平均仍为有限值。条件 $\alpha<1$ 保证该可积性；若采用倒距离的一次幂，在圆周的奇点处可能积分发散。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

取 $r>2q+2$，选择 $R\in(2r,3r)$ 使圆周不经过零极点，沿 $|z|=r$ 和 $z+c$ 应用第134章 Poisson–Jensen。边界核的复导数为 $2Re^{i\varphi}/(Re^{i\varphi}-z)^2$，在线段 $[z,z+c]$ 上模不超过 $2R/(R-r-q)^2\le C/r$，故边界积分差绝对值至多
$$
\frac{Cq}{r}\big(m(R,f)+m(R,1/f)\big)\le\frac{C'q}{r}(T(4r,f)+1).
$$
这里用第一基本定理和第133章特征与单调面积特征之差有界。每个 Blaschke 项，差中 $\log R$ 抵消，$\log|z-a|$ 的差由第二题控制圆平均 $O((q/r)^\alpha)$；$\log|R^2-\bar az|$ 的解析对数导数模在线段上受 $|a|/(R^2-|a|(r+q))\le1/(R-r-q)$ 控制，故绝对差为 $O(q/r)$。盘内每个非零零极点 $|a|<R<3r$ 在半径 $4r$ 的相应积分计数中贡献至少 $\log(4/3)$ 乘重数，原点的重数乘 $\log(4r)$ 也满足同一下界。两个计数总和由第一基本定理受 $C(T(4r,f)+1)$ 控制。圆平均所有项之后，$\log^+|f(z+c)/f(z)|$ 至多绝对对数差，因此
$$
m(r,f(z+c)/f(z))\le C_{f,c,\alpha}(T(4r,f)+1)(r^{-\alpha}+r^{-1}),
$$
由 $r^{-1}$ 可吸收于 $r^{-\alpha}$，得到所求估计。对 $\log|z-a|$ 只估计端点差，因此连接两个端点的线段经过普通零极点并不影响估计；边界积分核与反射项在整条线段上均为解析函数。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

有限阶 $\rho$ 表明对任意 $\epsilon>0$ 足够大的 $r$ 有 $T(4r,f)+1=O(r^{\rho+\epsilon/2})$。选择 $0<\alpha<1$ 且 $1-\alpha<\epsilon/2$，上一题便给 $m(r,f_c/f)=O(r^{\rho+\epsilon/2-\alpha})=O(r^{\rho-1+\epsilon})$。若 $\rho<1$，选 $0<\epsilon<1-\rho$，幂指数为负，故邻近函数趋零。每个充分大的最终半径 $r$ 均可独立选取中间半径 $R\in(2r,3r)$，离散的零极点只排除可数个 $R$，且边界核、反射项、计数的上界统一于所有这些 $R$，所以无需为最终半径设置例外集。即使最终圆周 $|z|=r$ 含零极点，第二题也保证涉及的对数差可积。若增长不规则，不能仅凭阶数上界将式子除以真实 $T(r,f)$ 后对所有 $r$ 声称趋零。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

$n\ge2$ 时 $(z+c)^n-z^n=nc z^{n-1}+\sum_{k=0}^{n-2}\binom nk c^{n-k}z^k$。在 $|z|=r$ 上，余下部分一致为 $O(r^{n-2})$。用 $|\max(u,0)-\max(v,0)|\le|u-v|$，
$$
m(r,f_c/f)=nc r^{n-1}\frac1{2\pi}\int_0^{2\pi}(\cos((n-1)\theta))_+d\theta+O(r^{n-2})
=\frac{nc}{\pi}r^{n-1}+O(r^{n-2}).
$$
该积分等于 $1/\pi$，因为非零整数频率在整圆周上完成整数次周期，余弦正部的单周期积分为二。整函数 $f=e^{z^n}$ 无极点，故 $T(r,f)=r^n\int(\cos(n\theta))_+d\theta/(2\pi)=r^n/\pi$，增长阶为 $\rho=n$。因此固定正实平移的邻近函数一般不能保证为比 $r^{\rho-1}$ 更低的量级。当 $n=1$ 时，商 $e^c$ 为常数，$m=c$，与 $r^0$ 的量级一致；而纯虚平移的邻近函数可恒为零。

</div>

## 第一百四十九章

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

当 $d\ge1$，第144章给 $T(r,R(z,f(z)))=dT(r,f)+O(\log r)$；当 $d=0$，复合函数本身为有理函数，同一式子直接成立。因此由方程及上一章平移特征比较，对于任意 $\eta>0$，
$$
dT(r,f)\le(1+\eta)T(r+|c|,f)+O(\log r).
$$
若 $d\ge2$，选 $\eta$ 使 $d/(1+\eta)>1$，再选 $1<\kappa<d/(1+\eta)$。超越性给 $T(r,f)/\log r\to\infty$，故对充分大 $r$，$dT(r,f)-O(\log r)\ge(1+\eta)\kappa T(r,f)$，于是 $T(r+|c|,f)\ge\kappa T(r,f)$。选 $r_0$ 大且 $T(r_0,f)>0$，逐次应用得到 $T(r_0+k|c|,f)\ge\kappa^k T(r_0,f)$。因 $|c|>0$，半径线性增长而特征至少指数增长，违反有限阶的多项式上界。故 $d\le1$。若 $d=0$，$R(z,f(z))$ 与 $f$ 无关且为有理函数，平移回来 $f(z)=R(z-c)$ 也有理，排除超越解；因此必要条件为 $d=1$。这个论证不证明任意次数一方程都存在有限阶超越解。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

写 $R_j=f(z+c_j)/f(z)$，各个 $m(r,R_j)=O(r^{\rho-1+\varepsilon})$。零差分多项式的邻近估计直接成立（总次数约定为零）；若 $P$ 非零且总次数为 $d_P$，
$$
|P(z,f)|\le \max(1,|f(z)|)^{d_P}
\sum_\gamma |a_\gamma(z)|\prod_j |R_j(z)|^{\gamma_j}.
$$
作用 $\log^+$，第一因子贡献 $d_Pm(r,f)$，剩余有限和可由项数对数、各有理系数的正对数及移位商次数乘正对数的和支配；积分得 $O(S_\varepsilon)$。若 $P(z,f)\equiv0$，Clunie 型结论直接成立。否则由恒等式 $f^nP=Q$，在 $|f|\le1$ 的圆周部分直接估计 $P=\sum_\gamma a_\gamma f^{|\gamma|}\prod R_j^{\gamma_j}$，显式 $f$ 幂全部模至多一；在 $|f|>1$ 部分，用 $P=\sum_\gamma b_\gamma f^{|\gamma|-n}\prod R_j^{\gamma_j}$，$d_Q\le n$ 保证显式幂仍模至多一。因此两部分的 $\log^+|P|$ 积分都受有限有理系数及移位商的正对数平均控制，合计 $m(r,P)=O(S_\varepsilon)$。所用分式在排除孤立奇点的圆周外合法，圆周上的有限个奇点是零测集，对积分不产生额外项。这里并未对 $P,Q$ 的完整特征作同样结论，极点计数另需控制。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

若 $n=1$，则 $d_Q<1$ 蕴含 $Q$ 为有理函数，直接排除超越函数 $f$。若 $n\ge2$，将方程写为 $f^{n-1}P=Q$，其中 $P=f$。由 $d_Q\le n-1$，第2题 Clunie 型估计给出 $m(r,f)=O(r^{\rho-1+\varepsilon}+\log r)$。若 $f$ 仅有有限个极点，则 $N(r,f)=O(\log r)$，从而 $T(r,f)=O(S_\varepsilon(r))$。对于 $\rho>0$，选取 $0<\varepsilon<\min\{1/4,\rho/2\}$。由增长阶的定义，存在 $r_k\to\infty$，使 $T(r_k,f)\ge r_k^{\rho-\varepsilon}$；在此序列上，
$$
\frac{S_\varepsilon(r_k)}{T(r_k,f)}
\le r_k^{-1+2\varepsilon}+\frac{\log r_k}{r_k^{\rho-\varepsilon}}\to0,
$$
与 $T(r_k,f)=O(S_\varepsilon(r_k))$ 矛盾。若 $\rho=0$，取 $\varepsilon<1$，所得上界为 $O(\log r)$，与超越亚纯函数满足 $T/\log r\to\infty$ 矛盾。因此该类方程的有限阶超越亚纯解必有无穷多个极点。由于平移改变极点的位置，本证明不涉及微分方程那样的同点极点阶数必要条件。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

令 $g=f-a$，由特征的加法界及 $a$ 有理，双向 $T(r,g)=T(r,f)+O(\log r)$，故 $g$ 超越且阶数同为 $\rho$。在所有平移项中用 $f(z+c_j)=a(z+c_j)+g(z+c_j)$，按多项式逐项二项式展开，常项正为 $P(z,a)$，其余为 $\sum_{|\beta|\ge1}b_\beta(z)\prod_j g(z+c_j)^{\beta_j}$，系数仍有理。若 $P(z,a)\not\equiv0$，由方程，在 $0<|g|\le1$ 部分，
$$
1/g=-\sum_{|\beta|\ge1}\frac{b_\beta}{P(z,a)}
g^{|\beta|-1}\prod_j(g(z+c_j)/g(z))^{\beta_j}.
$$
幂模不超过一，有理系数与移位商的正对数积分合计为 $O(S_\varepsilon(r))$；在 $|g|>1$ 处，$1/g$ 的正对数是零。因此 $m(r,1/g)=O(S_\varepsilon)$。第一基本定理给 $N(r,1/g)=T(r,f)+O(\log r)-m(r,1/g)$。若阶为零，误差对所有大半径都是 $O(\log r)=o(T)$；若阶正，采用第三题的增长子序列，误差比仍趋零。在该子序列计数比趋一，而因 $m\ge0$ 和特征比较，全部半径的计数比上极限至多一。故 $\limsup N(r,1/g)/T(r,f)=1$，即 $\delta(a,f)=0$。若差函数仅有有限个不同零点，则积分计数仅为 $O(\log r)$，从超越增长下界得该比值趋零，矛盾。因此此类移动目标有无穷多个不同原像。证明只依赖亏值的上极限定义，未错误地将增长子序列的相对误差推广到全半径。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

$f=e^z$ 在 $c>0$ 处满足 $f(z+c)-e^c f(z)=0$。目标 $a$ 满足同一方程当且仅当 $a(z+c)=e^c a(z)$。若有理 $a\not\equiv0$，在无穷远以 $A z^m$ 为首项，故 $a(z+c)/a(z)\to1$，与 $e^c>1$ 矛盾。因此只有零有理目标满足该方程，所有非零有理移动目标由第四题得到零亏值；零被 $f$ 完全遗漏，$N(r,1/f)=0$，故亏值一。对于 $f=\sin z$，它满足周期方程 $f(z+2\pi)-f(z)=0$，且目标零也满足。该函数零点为 $\pi k$ 且均简单，计数 $n(t,1/f)=2t/\pi+O(1)$，积分得到 $N(r,1/f)=2r/\pi+O(\log r)$（原点零点项为 $\log r$，包含在误差内）。又 $\sin z=R(e^{iz})$，$R(w)=(w^2-1)/(2iw)$ 次数二，第138章得 $T(r,\sin z)=2T(r,e^{iz})+O(1)=2r/\pi+O(1)$，故 $\delta(0,\sin)=0$。这明确显示同一方程的有理解只是正亏值成为可能的必要条件，不是正亏值的充分条件。

</div>

## 第一百五十章

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

函数 $h(\zeta)=g(\zeta)e^{-2\pi i n\zeta}$ 为整函数且以 $1$ 为周期。对顶点 $iy_1,1+iy_1,1+iy_2,iy_2$ 所构成的矩形应用 Cauchy 积分定理。由于周期性，两条竖边的被积函数相同且方向相反，积分相消；其余两条水平边的积分之和为相应积分在高度 $y_1,y_2$ 处的差值。因其差为零，积分与高度无关。条件 $n$ 为整数保证乘积函数的周期性，从而使竖边积分相消。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

令 $\zeta=z/(2i)$、$g(\zeta)=f(2i\zeta)$。在基本带 $0\le\operatorname{Re}\zeta\le1$ 内有 $|g(\zeta)|\le C'(1+|\operatorname{Im}\zeta|)^3e^{8|\operatorname{Im}\zeta|}$。于是允许整数频率满足 $|n|\le8/(2\pi)<2$，只能是 $-1,0,1$。所以

$$
f(z)=a_{-1}e^{-\pi z}+a_0+a_1e^{\pi z}.
$$

例如 $f(z)=e^{\pi z}$，确有周期 $2i$，且 $|f(z)|\le e^{\pi |z|}\le e^{4|z|}$。该例实现最高允许的正频率。

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

上半平面有界意味着 $A_+=0$；下半平面增长给 $A_-=5\pi$。由系数公式，允许频率为 $0\le n\le 5/2$，故仅 $n=0,1,2$。所以存在复数 $a_0,a_1,a_2$，使

$$
g(\zeta)=a_0+a_1e^{2\pi i\zeta}+a_2e^{4\pi i\zeta}.
$$

反向对于任意这样的系数，上半平面的指数项模均不超过 $1$，下半平面至多 $e^{4\pi y}$，故满足原假设。若 $a_2=0$ 则次数进一步降低。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

对 $y\ge0$，每项模至多 $e^{-2|n|^3}\exp(-2|n|^3+2\pi|n|y)$。函数 $-2t^3+2\pi ty$ 在 $t\ge0$ 的最大值由导数 $-6t^2+2\pi y=0$ 求得，最优 $t=\sqrt{\pi y/3}$（$y=0$ 时也是端点）。代回得到 $4(\pi y/3)^{3/2}$。因此

$$
M_{\pm y}\le\left(\sum_{n\in\mathbb Z}e^{-2|n|^3}\right)\exp(4(\pi/3)^{3/2}y^{3/2}).
$$

前一求和有限，故所需增长上界成立，指数常数可取 $4(\pi/3)^{3/2}$。对于任意紧集 $|\operatorname{Im}\zeta|\le Y$，将 $Y$ 代入上述逐项估计即可取得与 $\zeta$ 无关的可求和上界，故级数在紧集上正规收敛。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

对每个 $p>1$，有 $e^n\ge b_p n^p$ 对所有 $n\ge1$ 成立，其中 $b_p=\inf_{n\ge1}e^n/n^p>0$（比值趋无穷，有限首项为正）。故正文反向命题说明级数正规收敛且增长阶至多 $p/(p-1)$。令 $p\to\infty$ 得阶不超过 $1$。另一方面，在 $\zeta=-iy$ 上所有项非负，任给 $m\ge1$，

$$
g(-iy)\ge e^{-e^m+2\pi my},\qquad
\liminf_{y\to\infty}\frac{\log g(-iy)}y\ge2\pi m.
$$

取 $m=1$ 得增长阶至少为 $1$；由 $m$ 的任意性，沿虚轴的对数增长与 $y$ 的比趋于无穷，所以不为有限指数型。由于所有正频率的系数非零，其频谱为无限集。

</div>

## 第一百五十一章

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

取周期 $c=\pi$、$E(z)=e^{2iz}$，则 $\cot z=R(E(z))$，其中 $R(w)=i(w+1)/(w-1)$ 是一次 Möbius 变换。故 $T(r,\cot z)=2r/\pi+O(1)$。两个端点的像为 $R(0)=-i$、$R(\infty)=i$，局部重数各为 $1$，故两值均被遗漏，普通与截断亏值皆为 $1$。其他每个目标值均有唯一的穿孔平面单重原像，两种亏值皆为零。特别地，极点对应 $w=1$ 的一个完整周期轨道，因此无穷远值不是遗漏值。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

因 $T(r,f)=o(r)$，当然满足线性增长上界。分类定理给出 $f(z)=R(e^{2\pi i z/c})$，其中 $R$ 非恒定、次数 $d\ge1$，且

$$
\lim_{r\to\infty}T(r,f)/r=2d/|c|\ge2/|c|>0.
$$

这与 $o(r)$ 矛盾。假设中的非恒定性不可忽略，常数函数具有有界特征，且可以具有任意非零周期。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

$R$ 次数为 $2$，$R(0)=0$，$R(\infty)=1$。在零点 $R(w)=w^2+O(w^4)$，在无穷点 $1-R(w)=1/(w^2+1)$ 的倒数坐标展开为二阶，所以端点局部重数均为 $2$。故 $0,1$ 都被 $R(e^z)$ 完全遗漏，两种亏值皆为 $1$。任何有限 $a\ne0,1$ 的原像满足 $(1-a)w^2=a$，得到两个不同的非零有限根，均为单重；无穷目标原像为 $\pm i$，也都是简单极点。所有其他目标的两种亏值都为零。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

由分类定理 $T(r,f)=2dr+O(1)$，比较给定上界得 $2d\le7$，所以整数 $d\le3$。取

$$
f(z)=\frac1{(e^{2\pi iz}-1)(e^{2\pi iz}-2)(e^{2\pi iz}-3)}.
$$

其指数变量中的有理函数次数为 $3$（分子常数与分母互素），故 $T(r,f)=6r+O(1)$。三个极点轨道分别是

$$
z=k+\frac{\log j}{2\pi i},\qquad k\in\mathbb Z,\quad j=1,2,3,
$$

所有极点为简单极点，且三个轨道的虚部不同、互不相交。具体地，指数映射在原像处的导数为 $2\pi i j\ne0$，三个分母因子的根两两不同，故局部零点阶均为一。每个轨道的特征积分计数贡献为 $2r+O(\log r)$，三轨道的极点计数首项为 $6r$。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

设 $a=R(0)$、$b=R(\infty)$，$a\ne b$。选 Möbius 变换 $L$ 满足 $L(a)=0$、$L(b)=\infty$，令 $S=L\circ R$。由于指数映射满射到穿孔平面，遗漏条件等价于 $S$ 在 $\mathbb C^\times$ 无零点、无极点，而 $S(0)=0$、$S(\infty)=\infty$。故此有理函数的零点均在 $0$，极点均在 $\infty$；记次数为 $d$，则零点及极点总重数各为 $d$。由有理函数因式分解，$S(w)=Cw^d$，其中 $C\ne0$，所以 $R(w)=L^{-1}(Cw^d)=M(w^d)$，其中 $M$ 为 Möbius 变换。反之，$w^d$ 在穿孔平面上遍历非零有限值，且 $M$ 为球面上的单射，故 $M(w^d)$ 在穿孔平面恰遗漏 $M(0),M(\infty)$ 两个不同值；与指数映射复合后仍恰遗漏两值。

</div>

## 第一百五十二章

<div data-mb-solution="ch152-ex01-answer" data-mb-for="ch152-ex01">

取 $c=2\pi i$、$\mu=2$，选择 $L_\mu=\log2$，则 $a=\log2/(2\pi i)$、$b=1$。全部线性特征亚纯解为

$$
f(z)=e^{(\log2)z/(2\pi i)}R(e^z),
$$

其中 $R$ 为非零有理函数；允许零解时亦可取 $R=0$。由 $e^{z+2\pi i}=e^z$ 可直接验证乘子为 $2$。若要求整函数，则 $R$ 在穿孔平面无极点，故为 Laurent 多项式，整函数解即有限指数和 $\sum_n A_n e^{((\log2)/(2\pi i)+n)z}$。改变对数分支只会重新编号整数频率。

</div>

<div data-mb-solution="ch152-ex02-answer" data-mb-for="ch152-ex02">

三个指数分别为 $a=1,2,0$。当 $\cos\theta\ge0$，最大增长率为 $2\cos\theta$；当 $\cos\theta<0$，常数项的增长率 $0$ 最大。因此

$$
\lim_{r\to\infty}\frac{T(r,f)}r
=\frac1{2\pi}\int_{\cos\theta\ge0}2\cos\theta\,d\theta
=\frac2\pi.
$$

在主导指数切换角度 $\theta=\pm\pi/2$，指数项可能相消，但有限个角度构成零测集，不影响积分极限；正文给出的统一对数正部上界确保可应用支配收敛定理。

</div>

<div data-mb-solution="ch152-ex03-answer" data-mb-for="ch152-ex03">

令 $Q=Az^3+Bz^2+Cz$，则

$$
Q(z+1)-Q(z)=3Az^2+(3A+2B)z+(A+B+C).
$$

匹配 $z^2$ 得 $A=1/3,B=-1/2,C=1/6$。所以可取 $Q(z)=z(z-1)(2z-1)/6$，其他多项式特解与之相差常数。任一亚纯解与此特解相减为 $1$ 周期；在线性特征条件下前章分类给

$$
f(z)=\frac{z(z-1)(2z-1)}6+R(e^{2\pi iz}),
$$

其中 $R$ 为任意有理函数，包括零函数。若进一步要求整，则 $R$ 为 Laurent 多项式。

</div>

<div data-mb-solution="ch152-ex04-answer" data-mb-for="ch152-ex04">

若 $Q$ 是非零多项式，设次数 $m$、首项系数 $A\ne0$。$Q(z+c)-\mu Q(z)$ 在 $\mu\ne1$ 时仍有首项 $(1-\mu)Az^m\ne0$，所以不可能恒零。若 $\mu=1$ 且 $m\ge1$，其最高项为 $m c A z^{m-1}\ne0$，仍不可能恒零；唯有 $m=0$ 的常数使差消失。零多项式两种情形均是解。因此对固定非零多项式非齐次项，$\mu\ne1$ 时任何两个多项式特解相同，$\mu=1$ 时任何两个多项式特解相差常数。

</div>

<div data-mb-solution="ch152-ex05-answer" data-mb-for="ch152-ex05">

$o(r)$ 当然蕴涵 $O(r)$，故由整 Floquet 分类写成有限个不同指数的和。非恒定意味着其中至少一个非零系数对应非零指数 $a_j$。在一段非空角区间上 $\operatorname{Re}(a_j e^{i\theta})>0$，于是增长指示函数 $H$ 在该区间为正。正文的首项积分给 $\lim T(r,f)/r>0$，与 $o(r)$ 矛盾。因此只能是常函数。若非零常函数 $f=C$，等式 $C=\mu C$ 强制 $\mu=1$；反过来 $\mu=1$ 的任意常函数均满足零阶增长条件。

</div>

## 第一百五十三章

<div data-mb-solution="ch153-ex01-answer" data-mb-for="ch153-ex01">

取平移的基本平行四边形 $Q$，其边上不经过零极点。由 $f(z+\omega_j)=\mu_jf(z)$ 求导并相除，得 $f'(z+\omega_j)/f(z+\omega_j)=f'(z)/f(z)$，所以对数导数严格周期。在边界上，两对相反边可分别由相应周期平移配对，积分方向相反，故

$$
\int_{\partial Q}\frac{f'(z)}{f(z)}\,dz=0.
$$

由辩值原理，该积分除以 $2\pi i$ 等于 $Q$ 内的计重零点数与计重极点数之差，故二者相等。改变基本域代表仅改变相应格类的代表点，不改变计重总数。

</div>

<div data-mb-solution="ch153-ex02-answer" data-mb-for="ch153-ex02">

两乘子均单位模，若有非零整解则由整解分类它为 $C e^{az}$，并要求 $\operatorname{Re}a=\operatorname{Re}(ia)=0$，故 $a=0$。但 $e^a=1\ne-1$，矛盾。求除子条件时取 $L_1=i\pi,L_2=0$，则

$$
\frac{\omega_1L_2-\omega_2L_1}{2\pi i}
=\frac{0-i(i\pi)}{2\pi i}
=-\frac i2 .
$$

因此零点和减去极点和必须属于 $-i/2+\mathbb Z+i\mathbb Z$，等价于格类 $i/2+\Lambda$。该格类非零，故可取相差 $i/2$ 的一个极点代表及一个零点代表，由重构定理构造相应亚纯函数，但不能实现空除子。

</div>

<div data-mb-solution="ch153-ex03-answer" data-mb-for="ch153-ex03">

当 $\mu_1=\mu_2=1$ 可取 $L_1=L_2=0$，重构的必要充分条件恰为 $S\equiv0\pmod{\Lambda}$。若此条件成立，选整数 $k_1,k_2$ 使 $-S=k_1\omega_2-k_2\omega_1$，再取 $a=(2\pi i k_1+\eta_1 S)/\omega_1$。由 Legendre 关系可同时满足 $a\omega_j-\eta_jS=2\pi i k_j$，于是

$$
f(z)=e^{az}\prod_\ell\frac{\sigma(z-a_\ell)}{\sigma(z-b_\ell)}
$$

两个基周期乘子均为一、除子如给定。若改变零极点代表，每项只增减格元素，$S$ 的模格类不变；相应调整整数 $k_j$ 即仍可解。新旧重构拥有相同格除子及乘子，由重构唯一性只差非零常数。

</div>

<div data-mb-solution="ch153-ex04-answer" data-mb-for="ch153-ex04">

当 $r$ 充分大且 $||p|-r|<r_0$，有 $|p|\ge r/2$。设 $\vartheta$ 为相差最小的角度（绝对值不超过 $\pi$），由余弦恒等式与 $\sin(|\vartheta|/2)\ge |\vartheta|/\pi$，有

$$
|re^{i\theta}-p|\ge\frac{\sqrt2}{\pi}r|\vartheta|.
$$

取 $A=\pi r_0/\sqrt2$，则对数正部积分不超过 $2\int_0^{A/r}\log(A/(r\vartheta))\,d\vartheta$，对大半径 $A/r<\pi$。换元 $\vartheta=(A/r)s$，得到

$$
\frac{2A}{r}\int_0^1-\log s\,ds=\frac{2A}r .
$$

积分在 $s=0$ 处仅具有可积的对数奇性。即使 $|p|=r$，积分圆周实际经过极点，同一有限上界仍成立，故不必排除此类半径。另外，邻近圆周的极点和为 $O(r)$ 项：以各极点为中心取固定半径的不交圆盘，这些圆盘均落在固定宽度的环带中，由面积比较即得 $O(r+1)$ 个的上界。

</div>

<div data-mb-solution="ch153-ex05-answer" data-mb-for="ch153-ex05">

格胞面积 $A_\Lambda=\operatorname{Im}(\overline1\,i)=1$，极点总阶 $D_f=3$，故

$$
T(r,f)=\frac{3\pi}{2}r^2+O(r+\log r).
$$

这表明增长阶为二。若没有极点，度数平衡说明也无零点，整解分类得到 $f=C e^{az}$。其特征 $T(r,f)=|a|r/\pi+O(1)$（$a=0$ 为有界特征），最高可能增长阶是一，并且实际能否达到阶一取决于两乘子是否存在共同的非零指数 $a$。所以有无格极点导致线性与二次特征的不同。

</div>

## 第一百五十四章

<div data-mb-solution="ch154-ex01-answer" data-mb-for="ch154-ex01">

两种平移次序分别给

$$
\begin{aligned}
f(z+1+\tau)&=\mu_2 e^{-\pi im\tau-2\pi im(z+1)}\mu_1 f(z),\\
f(z+\tau+1)&=\mu_1\mu_2 e^{-\pi im\tau-2\pi imz}f(z).
\end{aligned}
$$

取一个不为零的函数值，消去非零乘子，得到 $e^{-2\pi im}=1$。若 $m=u+iv$，取绝对值有 $e^{2\pi v}=1$，故 $v=0$；再比较辐角得 $u\in\mathbb Z$。整数性时两个平移代数相容，但负整数阶是否有整函数仍须用零点计数判定。实际上 $\ell=f'/f$ 的边界积分为 $2\pi i m$；当 $m<0$ 时与整函数非负的计重零点数矛盾。

</div>

<div data-mb-solution="ch154-ex02-answer" data-mb-for="ch154-ex02">

取 $a=0$、$\kappa=1$，代入 $m=2$ 得

$$
f_0(z)=\sum_{k\in\mathbb Z}e^{2\pi i\tau k^2}e^{4\pi ikz},\qquad
f_1(z)=\sum_{k\in\mathbb Z}e^{\pi i\tau(2k^2+2k)}e^{2\pi i(1+2k)z}.
$$

在任一紧集上，两级数的各项模均有形如 $C e^{-2\pi(\operatorname{Im}\tau)k^2+C'|k|}$ 的上界，故均正规收敛。两者的频率分别为 $2k$ 与 $1+2k$；若 $\alpha f_0+\beta f_1=0$，比较频率零的系数得 $\alpha=0$，比较频率一的系数得 $\beta=0$。二者系数均满足 $c_{j+2}=e^{2\pi i\tau(1+j)}c_j$，故具有二阶准周期条件。由维数定理知它们构成整个二阶空间的一组基。

</div>

<div data-mb-solution="ch154-ex03-answer" data-mb-for="ch154-ex03">

逆递推为 $c_{q-m}=\kappa e^{-\pi i\tau(2q-m)}c_q$。首次取 $q=r$，得到 $c_{r-m}=\kappa e^{\pi i\tau(m-2r)}c_r$，正是闭式在 $k=-1$ 的代入。若闭式在 $k=-n$ 成立，其中 $n\ge0$，将 $q=r-mn$ 代入逆递推，指数增加 $m(2n+1)-2r$，于是

$$
c_{r-m(n+1)}=c_r\kappa^{n+1}e^{\pi i\tau(m(n+1)^2-2r(n+1))}.
$$

归纳证明全部负下标；正下标用向前递推。因此闭式对所有整数 $k$ 成立。在紧集上，$\kappa^{-k}$ 的绝对值至多 $e^{|\log|\kappa||\,|k|}$，其他线性指数亦至多增加 $C|k|$，而二次项绝对值为 $e^{-\pi m(\operatorname{Im}\tau)k^2}$。正阶 $m$ 时 Gaussian 衰减支配所有线性增长，结论不依赖 $\kappa$ 是否为单位模。

</div>

<div data-mb-solution="ch154-ex04-answer" data-mb-for="ch154-ex04">

对非零 $f$ 取 $\ell=f'/f$。求导可得 $\ell(z+1)=\ell(z)$、$\ell(z+\tau)=\ell(z)-2\pi im$。选择边界无零点的基本平行四边形，因 $\operatorname{Im}\tau>0$，按照 $z_*\to z_*+1\to z_*+1+\tau\to z_*+\tau\to z_*$ 的顺序即为逆时针方向。右边积分经平移 $-1$ 变为 $\int_{z_*}^{z_*+\tau}\ell(z)\,dz$，抵消左边负向积分。上下两边的合计为

$$
\int_{z_*}^{z_*+1}\ell(z)\,dz-\int_{z_*}^{z_*+1}\ell(z+\tau)\,dz=2\pi im.
$$

由辩值原理，基本域内的计重零点数等于边界积分除以 $2\pi i$（因为 $f$ 无极点），故恰为 $m$。格平移保持零点阶数，因此任何边界不经过零点的基本域均有相同的计重零点数。

</div>

<div data-mb-solution="ch154-ex05-answer" data-mb-for="ch154-ex05">

在 $z_0=(1+\tau)/2$，级数的第 $k$ 项化为 $(-1)^k e^{\pi i\tau k(k+1)}$，第 $-k-1$ 项为 $(-1)^{-k-1}e^{\pi i\tau k(k+1)}=-(-1)^k e^{\pi i\tau k(k+1)}$。两两抵消；因绝对收敛，重排合法，故 $\theta(z_0)=0$。其频率零系数为一，函数非恒零，且由准周期关系处处是标准一阶空间的函数。选择以 $z_0$ 为内点且边界无零点的基本域，上一题计数为一。因此已知零点重数只能为一；若另有不同模格的零，则同一基本域内至少出现两次计重零点，矛盾。全部零点即为 $z_0+\Lambda$。

</div>

## 第一百五十五章

<div data-mb-solution="ch155-ex01-answer" data-mb-for="ch155-ex01">

每个因子 $\theta(z-a_j+z_0)$ 平移一保持不变。平移 $\tau$ 时，其额外因子为

$$
e^{-\pi i\tau-2\pi i(z-a_j+z_0)}
=e^{2\pi i(a_j-z_0)}e^{-\pi i\tau-2\pi iz}.
$$

乘遍 $m$ 个因子得到 $e^{2\pi iS}e^{-\pi im\tau-2\pi imz}$，其中 $S=\sum_j(a_j-z_0)$。若某点重复，相应因子也重复，公式仍成立，且零点阶按重复次数累计。

</div>

<div data-mb-solution="ch155-ex02-answer" data-mb-for="ch155-ex02">

标准三阶空间的除子平衡条件为 $a+b+c\equiv3z_0\pmod\Lambda$，故

$$
c\equiv3z_0-a-b\equiv z_0-a-b\pmod\Lambda,
$$

末式使用了 $2z_0=1+\tau\in\Lambda$。这既是必要条件，也是充分条件：以此格类选取代表 $c$ 后，由除子重构定理得到一个非零函数，其完整零点列表恰为所给三项。若指定二重零点 $a$，令 $b=a$，得 $c\equiv z_0-2a$；若该点也与 $a$ 模格等价，则重构函数在 $a$ 处的零点阶数为三。等价地，当 $3a\equiv z_0\pmod\Lambda$ 时，这个指定的二重零点实际成为三重零点。

</div>

<div data-mb-solution="ch155-ex03-answer" data-mb-for="ch155-ex03">

令节点为 $a,b$，评价映射 $\mathcal E(f)=(f(a),f'(a),f(b))$，重数分别为 $2,1$，总数 $r=3<4=m$。取

$$
Q_3(z)=\theta(z-a+z_0)^2\theta(z-b+z_0),\qquad S_3=2a+b-3z_0.
$$

评价核中的函数可被 $Q_3$ 整除，商属于 $\mathcal V_1(\mu_1,\mu_2 e^{-2\pi iS_3})$；反之，其中任一函数乘以 $Q_3$ 后亦满足三项零 jet 条件。商空间维数为一，原空间维数为四，故评价秩为三，即目标空间维数。因而任意三个复数数据均有插值解 $f_*$，全部解构成 $f_*+\ker\mathcal E$ 的一维仿射空间。

</div>

<div data-mb-solution="ch155-ex04-answer" data-mb-for="ch155-ex04">

平衡成立时，取完整简单零点列表为 $a_1,\ldots,a_m$ 的非零 $F_0$，其导数 $F_0'(a_j)$ 不为零。对任意同空间 $f$，$f/F_0$ 的两个准周期因子相消，故它是椭圆函数。局部 Taylor 展开给 $F_0(z)=F_0'(a_j)(z-a_j)+O((z-a_j)^2)$、$f(z)=f(a_j)+O(z-a_j)$，于是每处留数为 $f(a_j)/F_0'(a_j)$。以无边界极点的基本域积分时，由双周期性对边两两相消，留数定理给

$$
\sum_j\frac{f(a_j)}{F_0'(a_j)}=0.
$$

这是非平凡线性条件，故数据的相容超平面在 $\mathbb C^m$ 中维数为 $m-1$。又评价核由 $F_0$ 张成，秩亦为 $m-1$。像包含于该超平面且二者同维，故相等，所得条件亦充分，全部插值解彼此相差 $cF_0$。

</div>

<div data-mb-solution="ch155-ex05-answer" data-mb-for="ch155-ex05">

标准二阶空间的临界条件是两个零点之和属于 $\Lambda$。对 $0,\tau/2$，二者模格不同，且 $\tau/2\notin\Lambda$：若 $\tau/2=n+k\tau$，取虚部得 $k=1/2$，不是整数。因此核维数零，评价映射为二维复线性同构，任意二值都唯一可插值。对 $a,-a$ 模格互异时，两点和为零，恰为平衡。核维数一、评价秩一，任意两值并不一定相容；相容当且仅当 $v_1/F_0'(a)+v_2/F_0'(-a)=0$，并且一旦相容便有一维解族。

若要求在同一代表点 $a$ 处指定函数值及一阶导数，应采用一个重数二的合流评价节点，而非重复计入同一个函数值。此时零点除子平衡条件为 $2a-2z_0\in\Lambda$，即 $2a\in\Lambda$。条件成立时，jet 映射的秩为一，数据满足一条线性相容条件时解集为一维仿射空间；否则秩为二，任意两个 jet 数据有唯一解。特别地，若原来两点 $a,-a$ 模格相同，则自动满足 $2a\in\Lambda$，故合流评价仍为平衡情形。

</div>

## 第一百五十六章

<div data-mb-solution="ch156-ex01-answer" data-mb-for="ch156-ex01">

每个基函数满足 $f_j(z+1)=\mu_1f_j(z)$ 及 $f_j(z+\tau)=\mu_2e^{-\pi im\tau-2\pi imz}f_j(z)$。两个平移中所有坐标都乘相同非零因子，射影坐标不变，继而任意格平移也不变。对 $m\ge2$，在任意 $a$ 处指定一个函数值的评价映射，次数 $r=1<m$，第155章证明其秩一且满射。特别有 $F\in\mathcal V_m$ 满足 $F(a)=1$，若所有基函数在 $a$ 消失，其任何线性组合也消失，矛盾。因此无公共零点，可以在每个点附近选择一个非零基函数作分母得到全纯比值，射影映射在全环面全纯定义。

</div>

<div data-mb-solution="ch156-ex02-answer" data-mb-for="ch156-ex02">

若 $m\ge3$，两个不同模格点 $a,b$ 的总 jet 评价数二小于 $m$，故评价映射 $(F(a),F(b))$ 具有满秩二。因此存在函数在两点分别取值 $0,1$。若 $\Phi_m(a)=\Phi_m(b)$，则两非零评价向量成比例，任何基函数的线性组合在 $a$ 为零必在 $b$ 为零，矛盾。因此映射为单射。对于同一点 $a$，jet 评价 $(F(a),F'(a))$ 亦满秩二，可选 $h_0,h_1$ 使其 jet 分别为 $(1,0),(0,1)$。在局部射影图中 $h_1/h_0$ 于 $a$ 的导数为一，故映射微分非零。复环面紧且射影空间 Hausdorff，连续单射到其像为同胚（闭集的紧像为闭集）。非零微分使局部像具有全纯逆坐标，而拓扑同胚性保证全局像的拓扑与局部像相容，故为全纯嵌入。

</div>

<div data-mb-solution="ch156-ex03-answer" data-mb-for="ch156-ex03">

二阶空间维数二，在固定 $a$ 的一点评价秩一，所以其核由非零函数 $F_a$ 张成。按第155章除子平衡，$F_a$ 的两个零点（计重）必满足和为 $S_2=2z_0+(L_2-\tau L_1)/(2\pi i)$ 模格，故另一零点为 $S_2-a$。目标 $\mathbb P^1$ 上指定点 $\Phi_2(a)$ 的一维线性方程 $c_0w_0+c_1w_1=0$ 拉回的函数 $c_0f_0+c_1f_1$ 恰属于该一维核，于是其零点恰为这一纤维。故纤维为 $a,S_2-a$，若重合则计重二。若射影映射恒定，某非零线性形式在其全部像恒零，便给基函数全局线性关系，矛盾。因此全纯非恒定，紧像闭且开，覆盖连通的 Riemann 球。每个目标纤维都由一个非零二阶函数的全部零点得到，总重数必为二，由此证明双覆盖结构。

</div>

<div data-mb-solution="ch156-ex04-answer" data-mb-for="ch156-ex04">

令 $s_2$ 为 $S_2$ 的代表，$2a-s_2$ 必是格矢 $p+q\tau$，$p,q\in\mathbb Z$。故全部格类可表示为 $a=(s_2+j+k\tau)/2$，$j,k\in\{0,1\}$。若两代表模格相同，则 $(j-j')/2, (k-k')/2$ 都是整数（因 $1,\tau$ 实线性独立），故差均零，恰四点。对任意 $a$，取在 $a$ 非零的 $G$，并令 $F_a$ 为消失核的非零元素；$F_a/G$ 是目标局部坐标的拉回，在 $a$ 的零阶等于 $F_a$ 的零阶。若 $a\ne S_2-a$ 模格，$F_a$ 有两个互异零点，各简单，映射未分歧；若固定点，余下零点与已知点重合，$F_a$ 有二重零，故局部次数恰二，即简单分歧。若两个不同固定点的像相同，纤维同时在两个点各计重二，总重数至少四，违背上一题。故四个分歧值彼此不同。固定点处局部次数为二、分歧重数为一；其局部拉回坐标可写为 $t^2v(t)$，$v(0)\ne0$，取局部全纯平方根后变换坐标即可写成平方映射。

</div>

<div data-mb-solution="ch156-ex05-answer" data-mb-for="ch156-ex05">

任意射影超平面由 $c_0w_0+\cdots+c_{m-1}w_{m-1}=0$ 定义，其中系数不全为零。其拉回为函数 $F=\sum_j c_j f_j$ 的零点；由基函数线性无关，$F$ 非恒零。第154章知其每基本域计重零点数恰为 $m$。在任何原像点附近，选取不消失的基坐标 $G$，则超平面的局部拉回方程为 $F/G$，由分母不消失知消失阶等于 $F$ 的零点阶。故交点重数总和为 $m$。若两个不同点均有二阶接触（消失阶至少为二），交点重数总和至少为四，故 $m\ge4$，三阶嵌入中不可能出现。这只是必要条件；给定两点的接触条件是否能实现仍须考察合流评价映射的秩。

</div>

## 第一百五十七章

<div data-mb-solution="ch157-ex01-answer" data-mb-for="ch157-ex01">

令 $s_3$ 是 $S_3$ 的任意复代表。条件 $3a-S_3=0$ 模格等价于 $3a-s_3=p+q\tau$ 对某整数 $p,q$，模格取代表后给

$$
a=\frac{s_3+j+k\tau}{3}\pmod\Lambda,\qquad j,k\in\{0,1,2\}.
$$

若两个解的代表模格相同，由 $1,\tau$ 的实线性无关性，$(j-j')/3,(k-k')/3$ 均为整数；然而各分子绝对值至多二，故只能分别相等。反之，任意格矢系数对三取模均给出其中之一，故恰有九个点。对任意满足条件的 $a$，除子 $(a,a,a)$ 满足平衡条件 $3a=S_3$。由第155章的除子平衡充要性，存在非零 $F_0\in\mathcal V_3$，且唯一到非零常数倍，其唯一零点格类为 $a$，重数三。

</div>

<div data-mb-solution="ch157-ex02-answer" data-mb-for="ch157-ex02">

$\wp(z-a)$、$\wp'(z-a)$ 分别在 $a+\Lambda$ 有二阶和三阶极点，无其他格类的极点。$F_0$ 在这些点有三重零，故 $Z=F_0,X=F_0\wp,Y=F_0\wp'$ 均整；$\wp,\wp'$ 严格双周期，故它们仍有 $F_0$ 的准周期乘子。若线性组合恒零，除以 $F_0$ 后先比较 $\wp',\wp$ 在 $a$ 的三阶、二阶 Laurent 主项，再比较常数项，逐级推出系数为零。空间维数三，所以构成基。由 $\wp'^2=4\wp^3-g_2\wp-g_3$，乘以 $F_0^3$ 得

$$
Y^2Z=4X^3-g_2XZ^2-g_3Z^3,
$$

在非零 $F_0$ 处直接成立，且整函数恒等式延续至零点。在 $w=z-a$ 接近零时 $F_0=cw^3+O(w^4)$、$\wp=w^{-2}+O(w^2)$、$\wp'=-2w^{-3}+O(w)$，故 $Z\to0,X\to0,Y\to-2c\ne0$，坐标为 $[0:1:0]$。将 $Z=0$ 代入三次方程也必有 $X=0$，故确为唯一无穷远点。

</div>

<div data-mb-solution="ch157-ex03-answer" data-mb-for="ch157-ex03">

$\wp$ 为偶椭圆函数，$\wp'$ 为奇椭圆函数。在三个模格非零半周期 $\omega$ 处 $\omega\equiv-\omega$，故 $\wp'(\omega)=\wp'(-\omega)=-\wp'(\omega)$，其值为零。导数 $\wp'$ 的唯一极点格类为零、极点阶三，通过基本域边界的对数导数积分相消知零极点总重数相等。因此这三个零点全为简单零，且无其他零。由微分方程，$e_\omega=\wp(\omega)$ 是三次多项式 $P(x)$ 的根。若两个半周期对应同一值 $e$，$\wp-e$ 在二者都至少二重零，总重数至少四；其唯一极点却只有二阶，矛盾。因此三值互异，$P$ 无重根。仿射方程 $y^2-P(x)=0$ 的梯度为 $(-P'(x),2y)$，若两项零且位于曲线上，则 $y=0,P(x)=P'(x)=0$，与无重根矛盾。无穷远点 $[0:1:0]$ 处齐次多项式 $Y^2Z-4X^3+g_2XZ^2+g_3Z^3$ 的 $Z$ 偏导为一，故非奇异。全曲线平滑得证。

</div>

<div data-mb-solution="ch157-ex04-answer" data-mb-for="ch157-ex04">

非恒定椭圆函数 $\wp:E\to\mathbb P^1$ 为全纯映射，在极点邻域使用倒数坐标，故其像开；由 $E$ 紧致、$\mathbb P^1$ Hausdorff，像也为闭集，故由连通性知映射满射。任取仿射点 $(x_*,y_*)$ 满足 $y_*^2=P(x_*)$，可取 $w\not\equiv0$ 使 $\wp(w)=x_*$。微分方程给 $\wp'(w)^2=y_*^2$，于是 $\wp'(w)$ 为 $y_*$ 或 $-y_*$；若符号不符，则取 $-w$，由 $\wp$ 偶、$\wp'$ 奇，第一坐标不变、第二坐标变号。若 $y_*=0$，两种取值相同。因此 $z=a+w$ 在三阶嵌入中的仿射坐标恰为所给点。无穷远点为 $z=a$ 的像；再由第156章已证明此映射为嵌入，得到环面与该非奇异三次曲线的全纯同构。

</div>

<div data-mb-solution="ch157-ex05-answer" data-mb-for="ch157-ex05">

射影直线 $\ell_X X+\ell_Y Y+\ell_Z Z=0$ 拉回非零三阶 theta 函数，因基独立性它不可能恒零。零点重数就是局部直线函数的消失阶（除以某个局部非零射影坐标不改变阶数），所以三个计重交点 $z_1,z_2,z_3$ 满足

$$
z_1+z_2+z_3=S_3=3a\pmod\Lambda.
$$

设 $w_i=z_i-a$，得到 $w_1+w_2+w_3=0$ 模格。反向，若三个计重点满足此条件，第155章除子平衡定理给出实现这些零点的非零三阶函数，唯一到倍数；把它在 $(X,Y,Z)$ 基下展开，即给一条直线，且没有额外交点因为零点总重数为三。两个不同点的连线第三交点因此满足 $w_3=-(w_1+w_2)$；$\wp$ 的偶奇性使纵坐标翻转对应取负元，所以翻转第三点得到和。若两个点重合，改取该光滑点的切线，其局部消失阶至少二，且总交重数为三；若切线具有三阶接触，则第三计重交点仍为该点。由同一关系得到第三点 $-2w_1$，翻转便得到倍点。竖直线 $X-xZ=0$ 包含无穷远点（原点）及仿射点 $(x,y),(x,-y)$；当 $y=0$ 后两交点重合并计重二，所以纵坐标翻转始终对应逆元，包括二阶挠点自身为逆元的情况。

</div>


## 第一百五十八章

[返回本章](158_elliptic_pole_filtration_section_ring_normal_generation.md)

<div data-mb-solution="ch158-ex01-answer" data-mb-for="ch158-ex01">

令 $f$ 为只有一个可能一阶极点的椭圆函数，选避开极点的基本格胞，里面恰含该点的一个代表。$f(z)dz$ 在两组对边的积分分别因方向相反和周期性相消，所以

$$
0=\frac1{2\pi i}\int_{\partial\Pi}f(z)dz=\operatorname{Res}_a f.
$$

如果是实际一阶极点，Laurent 展开 $f=c_{-1}(z-a)^{-1}+O(1)$ 中 $c_{-1}\ne0$，与上式矛盾。因此该点可去；此时整个环面上全纯，紧性与最大模原理给常数。没有任何极点时同理，故 $\mathcal L(0)=\mathcal L(a)=\mathbb C$，两者均为一维。

</div>

<div data-mb-solution="ch158-ex02-answer" data-mb-for="ch158-ex02">

在 $a$ 处 $x=(z-a)^{-2}+O((z-a)^2)$、$y=-2(z-a)^{-3}+O(z-a)$。于是 $x^j$ 的极点阶为 $2j$、首项系数一，$x^j y$ 的极点阶为 $2j+3$、首项系数 $-2$。两类奇偶互异，每个允许的阶 $2,\ldots,n$ 只出现一次。若某线性组合为零，比较其中最大极点阶的非零系数，因没有第二个同阶元素可相消而得矛盾；去掉所有非常数后常数系数也必须零，故独立。

若 $f$ 的实际极点阶为 $d\ge2$，取阶数为 $d$ 的上述基元素 $b_d$，以 $f$ 的 Laurent 首项系数除以 $b_d$ 的首项系数得 $c$。从 $f$ 中减去 $cb_d$ 后极点阶下降。有限步后至多留有一阶极点，由第1题知余函数为常数。这是有限过程，因为实际极点阶数严格下降且为非负整数（若已成为常函数则停止）。

$n=7$ 时按阶数顺序列出

$$
1,\ x,\ y,\ x^2,\ xy,\ x^3,\ x^2y
$$

其阶数分别为 $0,2,3,4,5,6,7$，因此七维。

</div>

<div data-mb-solution="ch158-ex03-answer" data-mb-for="ch158-ex03">

令 $\mathcal A=\bigcup_{n\ge0}\mathcal L(na)$，因任意两元素的极点只在 $a$ 且阶数在乘法下至多相加，$\mathcal A$ 是环。代入 $x,y$ 给从二元多项式环到 $\mathcal A$ 的同态。上一题的张成性表明每个元素都可写为 $A(x)+yB(x)$，所以同态满射；Weierstrass 微分方程表明 $p=y^2-4x^3+g_2x+g_3$ 被映到零。

将任意多项式 $F$ 视作以 $y$ 为变量、$\mathbb C[x]$ 为系数的多项式。因 $p$ 关于 $y$ 为首一多项式，可以唯一作除法 $F=pG+A(x)+yB(x)$。若 $F$ 代入椭圆函数后恒为零，则余式的像也恒为零。各 $x^j$ 与 $x^jy$ 的极点阶互异，逐次比较最大阶即得 $A=B=0$，故代入同态的核恰为主理想 $(p)$。由同态基本定理得到所述同构，且规范余式唯一。

</div>

<div data-mb-solution="ch158-ex04-answer" data-mb-for="ch158-ex04">

用选定 $F_0$ 识别一次与 $k$ 次 theta 空间为 $F_0\mathcal L(ma)$、$F_0^k\mathcal L(kma)$，其乘法除去共同因子 $F_0^{k+1}$ 后正是椭圆函数相乘。目标空间允许极点阶 $(k+1)m$。阶 $0$ 与 $2,\ldots,km$ 可以用 $1\cdot1$、$1\cdot b_d$ 获得。若 $km<d\le(k+1)m$，则 $d\ge4$。对整数 $p,q$ 取

$$
p=\max(2,d-km),\qquad q=d-p.
$$

有 $p\le m$（由 $m\ge3$ 及 $d\le(k+1)m$），且 $q\le km$。当 $p=2$ 时，$q=d-2\ge2$；当 $p>2$ 时，$q=km\ge3$。所以乘积 $b_p b_q$ 合法且极点阶为 $d$。所构造的乘积具有互异的极点阶，故其中的 $(k+1)m$ 个函数线性无关，数目等于目标空间维数，故张成整个目标空间。

令命题 $P(k)$ 为 $\mathcal L(kma)t^k$ 是一次分量中 $k$ 个元素乘积的线性张成。$P(1)$ 显然；若 $P(k)$ 成立，上述满射把每个 $k+1$ 次元素展开为一次元素乘 $k$ 次元素的有限和，再应用归纳假设，得到 $P(k+1)$。因此所有正次数由一次分量生成，零次由单位元生成。

</div>

<div data-mb-solution="ch158-ex05-answer" data-mb-for="ch158-ex05">

$m=1$ 时 $\mathcal L(a)=\mathbb C$，乘两次仍只为常数，但 $\mathcal L(2a)$ 有非常数 $x$，故失败。$m=2$ 时一次空间由 $1,x$ 张成，两次乘积由 $1,x,x^2$ 张成，极点阶分别 $0,2,4$；目标 $\mathcal L(4a)$ 的第四个基元素 $y$ 有三阶极点，与前三者独立。因此二次乘法不能满射。

$m=3$ 时一次基为 $1,x,y$，六个可选二次乘积为

$$
1\cdot1,\quad1\cdot x,\quad1\cdot y,\quad x\cdot x,\quad x\cdot y,\quad y\cdot y.
$$

它们的极点阶依次为 $0,2,3,4,5,6$，其中最后一个 $y^2$ 首项系数为四，确有六阶极点，虽可用 Weierstrass 方程表示为 $x$ 的三次多项式。它们独立且目标六维，所以张成。

</div>

## 第一百五十九章

[返回本章](159_degree_four_elliptic_curve_two_quadrics.md)

<div data-mb-solution="ch159-ex01-answer" data-mb-for="ch159-ex01">

$F_0$ 恰有四重零，$x,y,x^2$ 的极点阶分别是二、三、四，故 $F_0$、$F_0x$、$F_0y$、$F_0x^2$ 全部整。由于 $x,y$ 严格双周期，乘上它们不改变 $F_0$ 的准周期乘子。四函数除以 $F_0$ 后极点阶分别 $0,2,3,4$，按阶独立；空间维数为四，因此它们构成一组基。

写 $F_0=cw^4+O(w^5)$，代入 $x=w^{-2}+O(w^2)$、$y=-2w^{-3}+O(w)$，得到

$$
(Z,X,Y,W)=(cw^4+O(w^5),cw^2+O(w^3),-2cw+O(w^2),c+O(w)).
$$

$c\ne0$，故极限 $[0:0:0:1]$。当 $Z\ne0$ 时有 $X=Zx,Y=Zy,W=Zx^2$，于是 $X^2=ZW$ 且

$$
Y^2=Z^2(4x^3-g_2x-g_3)=4XW-g_2XZ-g_3Z^2.
$$

两式为整函数恒等式，由连续性也在 $a$ 处成立，因而得到所需二次方程。

</div>

<div data-mb-solution="ch159-ex02-answer" data-mb-for="ch159-ex02">

在 $Z=1$ 图上，第一方程 $X^2-W=0$ 决定 $W=X^2$；第二方程化为 $Y^2=P(X)$，$P=4X^3-g_2X-g_3$。由第157章的满射论证，每个有限 $(X,Y)$ 都是某个环面点的 $(\wp,\wp')$，故共同零点来自嵌入。若 $Z=0$，两个式子依次迫使 $X=0,Y=0$，故射影点只能是 $[0:0:0:1]$，已由 $a$ 覆盖。

仿射图上第一方程对 $W$ 的偏导为 $-1$，可消元。将 $W=X^2$ 代入的第二方程梯度为 $(-P'(X),2Y)$；若为零，结合第二方程将给 $P'(X)=P(X)=0$，但三次多项式无重根。因此消元后一个方程的微分不为零，原两个微分在三维坐标空间中独立。

无穷远点取 $W=1$，第一方程 $X^2-Z=0$ 对 $Z$ 的偏导为 $-1$。消元后 $Y^2-4X+g_2X^3+g_3X^4=0$ 在原点对 $X$ 的偏导为 $-4$。同理原两个微分秩二。具体地，若二者线性相关，限制到第一方程所定义的局部全纯图形时，第二个方程的微分将为零，与消元后非零的微分矛盾。由隐函数定理，共同零点处处为一维复子流形。

</div>

<div data-mb-solution="ch159-ex03-answer" data-mb-for="ch159-ex03">

令 $I=(Q_1,Q_2)$。先将各含 $Y^j,j\ge2$ 的单项式拆出因子 $Y^2$，以 $4XW-g_2XZ-g_3Z^2$ 代替；每步使 $Y$ 的幂指数下降二而不引入新 $Y$ 因子。有限步后各项的 $Y$ 幂指数至多为一。随后将每项中的 $X^2$ 以 $ZW$ 代替，每步使 $X$ 的幂指数下降二且不增加 $Y$ 的次数。各步代换与原式之差属于 $I$，并保持齐次次数。故任意 $k$ 次齐次多项式模 $I$ 可化为

$$
Z^{k-\epsilon-\eta-j}X^\epsilon Y^\eta W^j
$$

的线性组合，其中 $\epsilon,\eta=0,1$ 且 $0\le j\le k-\epsilon-\eta$。

代入 theta 坐标并除以 $F_0^k$ 后，规范单项式成为 $x^{\epsilon+2j}y^\eta$，阶为 $2\epsilon+3\eta+4j$。四种 $(\epsilon,\eta)$ 模四分别为 $0,2,3,1$，同组不同 $j$ 相差四，所以不存在两个允许单项式极点阶相同。含常数的像也独立。若原齐次多项式沿曲线为零，其模 $I$ 化简的像同样恒零，独立性说明余式系数全零，即原多项式在 $I$ 中。反之 $I$ 内的齐次式在曲线上消失，因为两生成元都消失。这证明核恰为 $I$ 且规范单项式表示唯一。

</div>

<div data-mb-solution="ch159-ex04-answer" data-mb-for="ch159-ex04">

次数 $k=0$ 仅常数有一个基元素。$k\ge1$ 时，按 $(\epsilon,\eta)$ 为 $(0,0),(1,0),(0,1),(1,1)$ 四种，允许的 $j$ 数分别为 $k+1,k,k,k-1$。故 $H(k)=4k$。利用形式幂级数 $\sum_{k\ge1}kq^k=q/(1-q)^2$ 得

$$
\sum_{k\ge0}H(k)q^k=1+\frac{4q}{(1-q)^2}
=\frac{(1+q)^2}{(1-q)^2}
=\frac{(1-q^2)^2}{(1-q)^4}.
$$

$k=2$ 时按极点阶排序的一组规范单项式为

$$
Z^2,\ ZX,\ ZY,\ ZW,\ XY,\ XW,\ YW,\ W^2.
$$

其阶分别为 $0,2,3,4,5,6,7,8$。例如 $XY/F_0^2=xy$ 为五阶极点，$W^2/F_0^2=x^4$ 为八阶。被消去的 $X^2,Y^2$ 均由上述两个独立二次关系表示。

</div>

<div data-mb-solution="ch159-ex05-answer" data-mb-for="ch159-ex05">

若超平面方程为 $\ell_Z Z+\ell_X X+\ell_Y Y+\ell_W W=0$，且系数不全为零，由基独立性，其拉回的四阶 theta 函数不恒为零。第154章给计重零点正好四个，而第155章给零点之和为 $S_4=4a$ 模格。嵌入性保证这些消失阶正是超平面限制在曲线局部参数上的消失阶，即交重数。

反之给定计重四点满足和为 $4a$，第155章除子重构给非零截面恰在它们消失，且这样的截面只有一个标量倍数自由。用四个基函数展开它即得到对应唯一超平面。这个论证允许有重复点，重复次数即相应接触重数。

特别地，超平面 $Z=0$ 的拉回为 $F_0$。在 $a$ 处可选择不消失的坐标 $W$ 为射影分母。由第1题的展开有 $Z/W=w^4(1+O(w))$，即消失阶为四。故此超平面仅与曲线交于唯一无穷远点，交重数为四。

</div>


## 第一百六十章

[返回本章](160_complex_torus_holomorphic_maps_isogenies_cm.md)

<div data-mb-solution="ch160-ex01-answer" data-mb-for="ch160-ex01">

令 $F=f\circ\pi$，它局部可写成 $F(z)=[\widetilde F(z)]_{\Lambda'}$，其中 $\widetilde F$ 为全纯复值函数。局部提升在连通重叠上的差取离散的格值又连续，故为常数。因此所有局部导数拼为整个复平面的全纯函数 $h$。因为 $F(z+\lambda)=F(z)$，比较相应局部提升可知 $h(z+\lambda)=h(z)$ 对每个 $\lambda\in\Lambda$。双周期使 $h$ 在基本格胞上的上界也是全平面上界；Liouville 定理给 $h=c$。

取复代表 $d$ 使 $[d]_{\Lambda'}=F(0)$。映射 $F(z)-[cz+d]_{\Lambda'}$ 的局部提升导数为零，故在连通的复平面上为常值；其在零点的值为零格类，因而恒为零。于是 $f([z]_\Lambda)=[cz+d]_{\Lambda'}$。对 $z$ 作格平移 $z+\lambda$ 时，相应目标格类应保持不变，这等价于 $c\lambda\in\Lambda'$ 对所有 $\lambda\in\Lambda$ 成立，即 $c\Lambda\subset\Lambda'$。反之此包含关系保证代表无关性，从而确实定义全纯映射。

</div>

<div data-mb-solution="ch160-ex02-answer" data-mb-for="ch160-ex02">

对非恒定映射，$c\ne0$。在商的局部坐标中导数等于 $c$，因此每处局部双全纯、没有分歧。给目标任意代表 $w$，取 $z=(w-d)/c$，便得原像，所以满射。去掉平移得保原点同态 $\varphi_c$。其核元素满足 $cz\in\Lambda'$，乘 $c$ 是从 $c^{-1}\Lambda'/\Lambda$ 到 $\Lambda'/c\Lambda$ 的群同构。

以整数矩阵 $M$ 的列记录源格基乘 $c$ 后在目标格基的坐标，满秩保证 $M$ 非奇异。子格指数为 $|\det M|$（例如取 $\Lambda'/c\Lambda$ 的各陪集代表，将目标格半开基本胞按这些代表平移，其不交并为 $c\Lambda$ 的一个可测基本域，比较面积即得）。因为复乘法在实平面上缩放面积 $|c|^2$，所以

$$
|\ker\varphi_c|=|\det M|
=\frac{|c|^2\,\operatorname{area}(\mathbb C/\Lambda)}
{\operatorname{area}(\mathbb C/\Lambda')}.
$$

每个纤维为核的一个陪集，且每点的局部次数均为一，故此数等于映射次数。这里商群的有限性也可由整数矩阵 $M$ 的伴随矩阵证明，因为 $(\det M)\mathbb Z^2\subset M\mathbb Z^2$，且 $\det M\ne0$。平移为双全纯同构，因而原映射的次数相同。

</div>

<div data-mb-solution="ch160-ex03-answer" data-mb-for="ch160-ex03">

对于整数 $m>0$，源目标格相同且 $m\Lambda\subset\Lambda$，第2题给次数 $m^2$。若 $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$，$[z]$ 属于核等价于 $mz=r\omega_1+s\omega_2$，所以所有核由 $[(r\omega_1+s\omega_2)/m]$ 表示。两个整数对给同一格类当且仅当两分量模 $m$ 相同。故 $E[m]\cong(\mathbb Z/m\mathbb Z)^2$，有恰 $m^2$ 个点。

对目标 $[w]$，已知一个原像 $[w/m]$，其他原像与它的差属于核，故纤维为 $[w/m]+E[m]$。$m<0$ 时乘负号只是双全纯反射，次数同为 $m^2$；$m=0$ 为常映射。组合 $[m]\circ[n]=[mn]$，非零时次数 $(mn)^2=m^2n^2$，与两阶段纤维计数相乘一致。

</div>

<div data-mb-solution="ch160-ex04-answer" data-mb-for="ch160-ex04">

对 $m\ne0$，$x(mz)$ 和 $y(mz)$ 关于 $\Lambda$ 双周期。第59章函数域定理将 $x(mz)$ 表示为 $x,y$ 的有理式。利用 $y^2=P(x)=4x^3-g_2x-g_3$，先把每个多项式化为 $A(x)+yB(x)$，再把分母乘以它的奇偶反射 $C(x)-yD(x)$，得到分母仅含 $x$ 的有理式（非零分母的奇偶反射仍作为函数非零）。故整个式可写为 $A_1(x)+yB_1(x)$，其中 $A_1,B_1$ 有理。$x(mz)$ 关于 $z$ 偶，把 $z$ 换成 $-z$ 并相减给 $2yB_1(x)=0$，所以 $B_1$ 恒零（$x$ 非恒定、$y$ 不恒零），得 $x(mz)=R_m(x(z))$。

左端每个 $m$ 挠点有二阶极点，共 $m^2$ 个，极点总阶 $2m^2$。而复合 $R_m\circ x$ 次数为 $2\deg R_m$，因此 $\deg R_m=m^2$。微分原恒等式得 $m y(mz)=R_m'(x(z))y(z)$，即所需式。

第59章加法公式以两个参数趋同，分式 $\frac{y(z)-y(w)}{x(z)-x(w)}$ 在普通点限为 $y'/x'=\wp''/\wp'$。对 $y^2=P(x)$ 微分（先避开 $y=0$），得 $\wp''=P'(x)/2=6x^2-g_2/2$，随后延拓。故

$$
\wp(2z)=-2x+\tfrac14(\wp''/\wp')^2
=-2x+\frac{(6x^2-g_2/2)^2}{4P(x)}.
$$

作为亚纯式成立，且次数四与 $m=2$ 的一般公式吻合。

</div>

<div data-mb-solution="ch160-ex05-answer" data-mb-for="ch160-ex05">

设 $\Lambda=\mathbb Z+\tau\mathbb Z$。若 $c\Lambda\subset\Lambda$，则 $c=a+b\tau$、$c\tau=e+f\tau$ 具有整数 $a,b,e,f$。相消得

$$
b\tau^2+(a-f)\tau-e=0.
$$

若 $b=0$，因为 $\tau$ 非实，必有 $a=f,e=0$，故 $c=a$ 是整数。若 $c$ 不是整数，则 $b\ne0$，$\tau$ 满足非零整系数二次方程，且非实排除一次有理方程，故为虚二次数。反之若 $A\tau^2+B\tau+C=0$、整数 $A\ne0$，取 $c=A\tau$，则 $c\cdot1=A\tau\in\Lambda$、$c\tau=-C-B\tau\in\Lambda$，所以它是非整数自同源。

方格 $\tau=i$ 时每个 $c=a+bi$ 都使 $ci=-b+ai$ 入格，因此整个自同源环为 $\mathbb Z[i]$，非零元素的次数由面积比等于 $|c|^2=a^2+b^2$。六角格 $\tau=e^{2\pi i/3}$ 时 $\tau^2=-1-\tau$，故 $c\tau=-b+(a-b)\tau$，所有 $c=a+b\tau$ 都合格，环为 $\mathbb Z[\tau]$，次数为 $a^2+ab(\tau+\overline\tau)+b^2=a^2-ab+b^2$。两者皆不包括常映射零作为正次数同源。

</div>

## 第一百六十一章

[返回本章](161_sigma_division_functions_torsion_recurrence.md)

<div data-mb-solution="ch161-ex01-answer" data-mb-for="ch161-ex01">

逐次使用准周期公式 $\sigma(z+\omega)=-e^{\eta(z+\omega/2)}\sigma(z)$。当 $k>0$ 时，指数和为 $\eta\sum_{j=0}^{k-1}(z+(j+1/2)\omega)=\eta(kz+k^2\omega/2)$，符号因子为 $(-1)^k$；反向使用该公式可推广到负整数 $k$。在 $\Psi_n$ 的定义中将 $z$ 平移 $\omega$，分子的 $n$ 次移位指数为 $\eta(n^2z+n^2\omega/2)$，与分母由一次移位再取 $n^2$ 次幂所产生的指数相同。符号比为 $(-1)^{n-n^2}=1$，故 $\Psi_n$ 关于两个基周期均不变。

分子在 $nz\in\Lambda$ 时有简单零点，分母在 $z\in\Lambda$ 时零阶为 $n^2$。故非零 $n$ 挠点是简单零点，原点模格是阶 $n^2-1$ 的唯一极点（$n\ge2$）；由 $\sigma(z)=z+O(z^3)$ 可得首项 $n z^{1-n^2}$。挠点群共 $n^2$ 点，去掉零点后恰 $n^2-1$ 个零，与极点总阶一致。$\sigma$ 奇性给 $\Psi_n(-z)=(-1)^{1-n^2}\Psi_n(z)$，从而奇 $n$ 对应偶函数，偶 $n$ 对应奇函数。$n=1$ 时函数恒一，无零极点。负下标由 $\sigma$ 的奇性及 $(-n)^2=n^2$ 直接得到，故约定与定义相容。

</div>

<div data-mb-solution="ch161-ex02-answer" data-mb-for="ch161-ex02">

第158章对仅允许在零处有极点的函数给多项式基 $1,x^j,x^j y$。由于前两类均偶、末类奇，$\Psi_n$ 为偶时只能由 $x$ 多项式 $A_n$ 组成，为奇时只能由 $y$ 乘多项式 $B_n$ 组成。对奇数 $n\ge3$，极点阶 $n^2-1$，每个 $x$ 次数贡献阶二，最高项只可能来自次数 $(n^2-1)/2$；$x\sim z^{-2}$，故首项系数为 $n$。偶数 $n\ge2$ 时极点阶来自一个 $y$ 的三阶和若干个 $x$ 的二阶，次数为 $(n^2-4)/2$，而 $y\sim-2z^{-3}$，故系数为 $-n/2$。

若 $n$ 奇数，非零 $n$ 挠点不能为非零二挠点（同时 $2z=nz=0$ 则因 $\gcd(2,n)=1$ 得 $z=0$），故全部可配成互异对 $z,-z$。$\wp(z)=\wp(-z)$，该映射次数二，且在非半周期处导数非零，所以每对给一个不同简单 $x$ 根，数量 $(n^2-1)/2$。若 $n$ 偶数，三个非零二挠点都在零集合中，恰为 $y$ 的三个简单零点；对 $\Psi_n/y$ 它们均可去且非零（两个简单零的比值有非零极限）。其余 $n^2-4$ 个非零挠点配对，给 $(n^2-4)/2$ 个不同简单 $B_n$ 根。与前面的次数完全一致。

</div>

<div data-mb-solution="ch161-ex03-answer" data-mb-for="ch161-ex03">

取固定 $v$ 为普通点，考虑

$$
R(u)=-\sigma(u+v)\sigma(u-v)/(\sigma(u)^2\sigma(v)^2).
$$

在 $u$ 平移一个基周期时，分子两个负号相消，指数和为 $\eta(2u+\omega)$，分母 $\sigma(u)^2$ 亦获得相同乘子，因此 $R$ 椭圆。由于 $\sigma$ 奇，

$$
\sigma(-u+v)\sigma(-u-v)=\sigma(u-v)\sigma(u+v)
$$

分母平方为偶，故 $R$ 为偶函数。除原点格类以外无极点；当自变量趋于原点时，$\sigma(u+v)\sigma(u-v)\to-\sigma(v)^2$、$\sigma(u)\sim u$，故二阶 Laurent 主项为 $u^{-2}$，且由偶性知无一阶主部项。因此其与 $\wp(u)-\wp(v)$ 的全部主部相同，差为双周期整函数，必为常数。在 $u=v$ 处，分母非零而分子含因子 $\sigma(0)$，两端皆为零，故差常数为零。由亚纯延拓，该式亦适用于半周期等特殊参数。

</div>

<div data-mb-solution="ch161-ex04-answer" data-mb-for="ch161-ex04">

第3题取 $u=nz,v=z$，定义给 $\sigma((n+1)z)=\Psi_{n+1}(z)\sigma(z)^{(n+1)^2}$，其余项同样。因为 $(n+1)^2+(n-1)^2-2n^2-2=0$，额外的 $\sigma(z)$ 因子全消，得

$$
\wp(nz)=x-\frac{\Psi_{n+1}\Psi_{n-1}}{\Psi_n^2}.
$$

在所有非零 $n$ 挠点，$\Psi_n$ 简单零，而相邻 $\Psi_{n\pm1}$ 不为零（否则相减得该点为零格类），故右式准确给二阶极点，不被抵消。

当 $n=2$，$\Psi_2=-y$（第2题首项和次数）、$\Psi_1=1$，代入坐标公式得 $\Psi_3=(x-\wp(2z))y^2$。用上一章的倍点公式，

$$
\begin{aligned}
\Psi_3
&=3x y^2-(6x^2-g_2/2)^2/4\\
&=12x^4-3g_2x^2-3g_3x-
\left(9x^4-\tfrac32g_2x^2+g_2^2/16\right)\\
&=3x^4-\tfrac32g_2x^2-3g_3x-g_2^2/16 .
\end{aligned}
$$

这是恰四次、首系数三的多项式，符合第2题给出的次数与首项，且零集对应八个非零三挠点的四对相反点。

</div>

<div data-mb-solution="ch161-ex05-answer" data-mb-for="ch161-ex05">

在第3题取 $u=mz,v=nz$，由平方幂恒等式得到

$$
\wp(mz)-\wp(nz)=-\Psi_{m+n}\Psi_{m-n}/(\Psi_m^2\Psi_n^2).
$$

另一方面用第4题两次乘法式相减，右侧也可写
$-\Psi_{m+1}\Psi_{m-1}/\Psi_m^2+\Psi_{n+1}\Psi_{n-1}/\Psi_n^2$。清除分母得

$$
\Psi_{m+n}\Psi_{m-n}
=\Psi_{m+1}\Psi_{m-1}\Psi_n^2-\Psi_{n+1}\Psi_{n-1}\Psi_m^2.
$$

取 $m=k+1,n=k$，因 $\Psi_1=1$ 得 $\Psi_{2k+1}=\Psi_{k+2}\Psi_k^3-\Psi_{k-1}\Psi_{k+1}^3$；取 $m=k+1,n=k-1$ 得 $\Psi_{2k}\Psi_2=\Psi_{k+2}\Psi_k\Psi_{k-1}^2-\Psi_k\Psi_{k-2}\Psi_{k+1}^2$。所有系数及符号均来自相同 sigma 规范。

对乘积下标，直接代入

$$
\Psi_m(nz)\Psi_n(z)^{m^2}
=\frac{\sigma(mnz)}{\sigma(nz)^{m^2}}
\frac{\sigma(nz)^{m^2}}{\sigma(z)^{m^2n^2}}
=\Psi_{mn}(z).
$$

故 $\Psi_4=\Psi_2(2z)\Psi_2(z)^4=-\wp'(2z)y^4=-y^5 R_2'(x)/2$。这里 $R_2$ 已知，能在代数函数域中直接求导及化简。$\Psi_4$ 已知后，从下标五开始，每个奇数用 $k\ge2$ 的奇递推（所用最大下标 $k+2<2k+1$），每个偶数 $\ge6$ 用 $k\ge3$ 的偶递推（$k+2<2k$），除以不恒零的 $\Psi_2$ 得函数域表达。按下标归纳就能从种子 $\Psi_0,\ldots,\Psi_4$ 求得所有 $\Psi_n$。分母有零不影响函数域等式及其亚纯延拓。

</div>


## 第一百六十二章

[返回本章](162_elliptic_quotient_lattice_velu_invariant_sums.md)

<div data-mb-solution="ch162-ex01-answer" data-mb-for="ch162-ex01">

$\Lambda_K=\{z:[z]_\Lambda\in K\}$ 是群同态 $\mathbb C\to E$ 下子群 $K$ 的原像，所以是加法子群，且含 $\Lambda$。每个 $K$ 元素的原像为一条 $\Lambda$ 陪集；因 $K$ 有限，任意紧集只与有限个 $\Lambda_K$ 点相交，因此 $\Lambda_K$ 离散。它含原格的两独立向量，故是满秩格。映射 $\Lambda_K\to K$ 满射且核为 $\Lambda$，于是 $\Lambda_K/\Lambda\cong K$，指数为 $N=|K|$。

自然同源 $\varphi([z]_\Lambda)=[z]_{\Lambda_K}$ 在线性提升上为恒等，定义良好且无分歧、满射。其核为 $\Lambda_K/\Lambda$，所以每条纤维具有 $N$ 个点，度数为 $N$。若 $\psi:E\to E'$ 保原点且在 $K$ 上为零，由复环面映射分类，存在复数 $c$ 使 $\psi([z])=[cz]_{\Lambda'}$。对于任意 $\lambda_K\in\Lambda_K$，因其类属于 $K$，有 $c\lambda_K\in\Lambda'$。于是 $\bar\psi([z]_{\Lambda_K})=[cz]_{\Lambda'}$ 定义良好，显然 $\bar\psi\circ\varphi=\psi$。如果另一同态有这一因子分解，则它们在 $\varphi$ 的每个像点相等；由满射性，二者相同。

</div>

<div data-mb-solution="ch162-ex02-answer" data-mb-for="ch162-ex02">

设

$$
W(z)=\sum_{h\in K}x(z+h)-\sum_{h\ne0}x(h).
$$

这里 $x=\wp_\Lambda$，每个 $h$ 是其类的任意代表。替换代表时都会增减 $\Lambda$ 向量，所以函数值不变。对 $\lambda_K\in\Lambda_K$，将 $z$ 平移 $\lambda_K$ 后，第一组和中的陪集全体被重排，故 $W$ 是 $\Lambda_K$ 周期函数。每个 $z_0\in\Lambda_K$ 恰对应一个 $h$ 使 $z_0+h\in\Lambda$，故 $W$ 在那里至多且恰有二阶极点，主部为 $(z-z_0)^{-2}$；其他平移项全纯。没有其他极点。

$\wp_{\Lambda_K}$ 具有完全相同的极点主部，故差为双周期整函数，因有界而常值。注意

$$
W(z)=x(z)+\sum_{h\ne0}(x(z+h)-x(h))=z^{-2}+O(z),
$$

因此在零处的 Laurent 常数项为零，与 $\wp_{\Lambda_K}$ 的 Laurent 常数项相同，故差常数为零。从而 $\wp_{\Lambda_K}(z)=W(z)$。若不减去 $\sum_{h\ne0}x(h)$，常数项一般非零，所得函数将是商格的 $\wp$ 加上常数，而非规范化的 $\wp$。对有限和逐项微分得

$$
\wp'_{\Lambda_K}(z)=\sum_{h\in K}y(z+h).
$$

全部等式在极点处均按亚纯意义理解。

</div>

<div data-mb-solution="ch162-ex03-answer" data-mb-for="ch162-ex03">

令 $x=z^{-2}+c_2z^2+c_4z^4+\cdots$，由 Weierstrass 函数的偶性和规范化没有常数及奇次项。则

$$
(x')^2=4z^{-6}-8c_2z^{-2}-16c_4+O(z^2),
$$

而

$$
4x^3-g_2x-g_3=4z^{-6}+(12c_2-g_2)z^{-2}
+12c_4-g_3+O(z^2).
$$

比较得 $20c_2=g_2,28c_4=g_3$。商格有同样规范，把求和式每个非零核点项在 $z=0$ Taylor 展开，其二次、四次系数分别为 $x''(h)/2$ 与 $x^{(4)}(h)/24$。于是

$$
G_2=g_2+10\sum_{h\ne0}x''(h),\qquad
G_3=g_3+\frac76\sum_{h\ne0}x^{(4)}(h).
$$

由 $y=x'$、$y^2=4x^3-g_2x-g_3$，在 $y\ne0$ 处微分约去 $y$ 给 $x''=6x^2-g_2/2$，再用亚纯恒等式传到其余点。接着 $x'''=12xx'=12xy$，进一步

$$
x^{(4)}=12(y^2+x x'')
=12(10x^3-\tfrac32 g_2x-g_3)
=120x^3-18g_2x-12g_3.
$$

代入前面两个和，得到

$$
G_2=g_2+\sum_{h\ne0}(60x(h)^2-5g_2),\qquad
G_3=g_3+\sum_{h\ne0}(140x(h)^3-21g_2x(h)-14g_3).
$$

源和目标均用 $y=\wp'$ 的三次方程规范，故无需额外缩放。若采用半纵坐标 $\widetilde y=y/2$、$\widetilde Y=Y/2$，则原方程和目标方程中 $x,X$ 的线性系数与常数项都分别除以四。

</div>

<div data-mb-solution="ch162-ex04-answer" data-mb-for="ch162-ex04">

第2题给 $X=\wp_{\Lambda_K}$ 由平移函数有限和组成，且在源格下周期、关于 $z$ 偶。椭圆函数域为 $\mathbb C(x,y)$、$y^2=4x^3-g_2x-g_3$，任意元素将分母有理化后写成 $A(x)+yB(x)$。因为 $x$ 偶、$y$ 奇，比较 $z$ 与 $-z$ 得偶函数的 $B=0$，所以存在有理函数 $R$ 满足 $X=R(x)$。若需要实际求系数，可用每个平移项的加法公式再配对核点 $h,-h$。

对恒等式关于 $z$ 微分，得 $Y=R'(x)y$。利用目标微分方程 $Y^2=4X^3-G_2X-G_3$，代入即

$$
R'(x)^2(4x^3-g_2x-g_3)=4R(x)^3-G_2R(x)-G_3.
$$

因为 $x:E\to\mathbb P^1$ 满射，原亚纯等式给出球面有理函数恒等式。最后，$X=\wp_{\Lambda_K}\circ\varphi$ 作为 $E$ 到球面的映射，其次数为 $2N$；同一函数表示为 $R\circ x$ 时，映射次数为 $2\deg R$。比较得 $\deg R=N$。此处比较的是约分后有理映射的确切次数，包含无穷远处的局部次数。

</div>

<div data-mb-solution="ch162-ex05-answer" data-mb-for="ch162-ex05">

二阶核的非零点为 $h=-h$ 模格，故 $y(h)=0$。记 $e=x(h)$，$D=3e^2-g_2/4$。三次多项式根 $e$ 简单，故其导数 $12e^2-g_2=4D$ 非零。由加法公式，

$$
R(x)=x+x(z+h)-e=-2e+\frac{4x^3-g_2x-g_3}{4(x-e)^2}.
$$

利用 $4e^3-g_2e-g_3=0$，分子分解为 $4(x-e)[x^2+ex+e^2-g_2/4]$，所以 $R=x+D/(x-e)$，导数 $R'=1-D/(x-e)^2$。第3题求和只有一个非零点，故 $G_2=60e^2-4g_2,G_3=140e^3-21g_2e-13g_3=88e^3-8g_2e$。

令 $t=x-e$，则原方程为 $y^2=4t(t^2+3et+D)$，令 $u=R-e=t+D/t$，目标三次右侧变成 $4u^3+12eu^2-16Du-48eD$。除以 4 后展开为

$$
t^3+3et^2-Dt-6eD-D^2/t+3eD^2/t^2+D^3/t^3 .
$$

而 $Y^2/4=t(t^2+3et+D)(1-D/t^2)^2$ 的展开式完全相同，故映射恒等式确实成立。

方格取 $h=(1+i)/2$；其类乘 $i$ 后为自身，因为 $ih-h=-1$。又格乘 $i$ 为自身且 $\wp(iz)=i^{-2}\wp(z)=-\wp(z)$，故 $e=-e=0$。六次格点和在乘 $i$ 变号得 $g_3=0$。目标 $(1+i)\Lambda/2$ 含 $\Lambda,h$ 且面积为原格一半，正是扩张格。缩放公式 $g_2(\ell\Lambda)=\ell^{-4}g_2(\Lambda)$ 给 $G_2=-4g_2$，$G_3$ 仍为零，与直接二阶商公式一致。

</div>

## 第一百六十三章

[返回本章](163_dual_isogeny_lattes_branch_periodic_points.md)

<div data-mb-solution="ch163-ex01-answer" data-mb-for="ch163-ex01">

设 $\varphi_c([z]_\Lambda)=[cz]_{\Lambda'}$，$N=[\Lambda':c\Lambda]$。商群阶为 $N$，故对每个 $\lambda'\in\Lambda'$，$N\lambda'$ 属于 $c\Lambda$。于是 $(N/c)\Lambda'\subset\Lambda$，定义 $\widehat\varphi_c([w]_{\Lambda'})=[(N/c)w]_\Lambda$。它是同源，且提升的复合顺序分别为 $(N/c)c=N$ 和 $c(N/c)=N$，故

$$
\widehat\varphi_c\varphi_c=[N]_E,\qquad
\varphi_c\widehat\varphi_c=[N]_{E'}.
$$

若另一保原点映射满足第一式，由 $\varphi_c$ 的满射性知二者相等。利用复合映射次数的乘法性，且 $[N]$ 的次数为 $N^2$，得 $\deg\widehat\varphi_c=N$。

若 $v\in E[N]$，则 $\widehat\varphi_c(\varphi_c(v))=[N]v=0$。反过来对 $w\in\ker\widehat\varphi_c$，取满射原像 $v$，则 $[N]v=\widehat\varphi_c(w)=0$。所以 $\ker\widehat\varphi_c$ 是 $E[N]$ 在 $\varphi_c$ 下的像。限制映射的核为 $\ker\varphi_c$，因为其阶为 $N$ 故全在 $E[N]$ 中。由群同构定理

$$
\ker\widehat\varphi_c\cong E[N]/\ker\varphi_c.
$$

右侧阶为 $N^2/N=N$，与度数一致。$N=1$ 时两复合均为恒等，所以对偶为原同源的逆。

</div>

<div data-mb-solution="ch163-ex02-answer" data-mb-for="ch163-ex02">

对 $c\Lambda\subset\Lambda$，$\wp(cz)$ 关于 $z$ 双周期且偶，由函数域偶部结论存在有理函数 $R_c$ 满足 $R_c\pi=\pi\varphi_c$，其中 $\pi(z)=\wp_\Lambda(z)$ 是度数二的双覆盖。比较次数，$2\deg R_c=2\deg\varphi_c=2N$，得 $\deg R_c=N$。归纳复合，

$$
R_c^{\circ k}\pi=\pi\varphi_{c^k}=R_{c^k}\pi,
$$

而 $\pi$ 满射，故 $R_c^{\circ k}=R_{c^k}$，次数 $N^k$。同样对两个非零自同源乘子 $c,d$，$R_cR_d\pi=\pi\varphi_{cd}$，故有相应复合规律。

对任一点 $z$，全纯映射的复合局部度数相乘，因为局部非零首项分别为 $u^m,v^n$ 的倍数时，复合首项次数为 $mn$。同源局部度数为一，因此半共轭恒等式给

$$
e_{R_c}(\pi z)e_\pi(z)=e_\pi(cz).
$$

其中 $e_\pi(z)=2$ 当且仅当 $z\in E[2]$，其余为一。若 $z\in E[2]$，必有 $cz\in E[2]$（因为 $2cz=c(2z)=0$），所以此处两侧都含二的因子，不会造成 $R_c$ 的临界点。这说明球面分歧需同时检查覆盖的源和目标局部度数。

</div>

<div data-mb-solution="ch163-ex03-answer" data-mb-for="ch163-ex03">

由第2题局部度数比值，只可能在 $z\notin E[2]$ 而 $cz\in E[2]$ 时出现 $e_{R_c}(\pi z)=2$，其他情况局部度数为一。因 $\varphi_c$ 是度数 $N$ 的无分歧覆盖，四个二挠点各有 $N$ 个原像，所以 $\varphi_c^{-1}(E[2])$ 中有 $4N$ 个不同点。四个二挠点自身都在其中，且要全部排除，留下 $4N-4$ 个点。这些点组成取负不变的集合，且均不固定于取负；每两个正负点的 $\pi$ 像相同，不同符号轨道有不同的像。因此临界点总数为 $(4N-4)/2=2N-2$，均有局部度数二，分歧贡献各为一。

每个临界点的像是 $\pi(cz)$，其中 $cz\in E[2]$，故临界值全在 $\mathcal B=\pi(E[2])$。又 $R_c(\pi(E[2]))=\pi(c E[2])\subset\pi(E[2])$，所以所有临界点的正次迭代（从第一次迭代开始）都在这四点中。这证明后临界集有限，但不必每四点都能从实际临界点达到。

</div>

<div data-mb-solution="ch163-ex04-answer" data-mb-for="ch163-ex04">

$R_c^{\circ k}(\pi z)=\pi z$ 等价于 $c^kz=z$ 或 $c^kz=-z$，因为 $\pi$ 的纤维就是正负轨道。设 $A_+=\ker(c^k-1)$、$A_-=\ker(c^k+1)$，在环面上理解核，$c^k\pm1\ne0$ 因 $|c|>1$，故各核大小为 $|c^k\mp1|^2$。交集 $I$ 恰是 $z\in E[2]$ 且 $c^kz=z$，因为两式相减给 $2z=0$。并集在取负下的固定点也恰为 $I$。于是球面轨道数为

$$
\frac{|A_+\cup A_-|+|I|}{2}
=\frac{|c^k-1|^2+|c^k+1|^2}{2}=|c|^{2k}+1=N^k+1.
$$

该计数包含所有最小周期整除 $k$ 的点。若 $p_d$ 计最小周期 $d$ 的点数，则 $N^k+1=\sum_{d\mid k}p_d$。利用 $\sum_{e\mid m}\mu(e)=1$ 当 $m=1$、否则为零，交换有限和可得 $p_k=\sum_{d\mid k}\mu(k/d)(N^d+1)$。

对 $z\notin E[2]$ 的固定点，使用局部未分歧的 $\wp$ 坐标求导，得到乘子 $c^k\wp'(c^kz)/\wp'(z)=\pm c^k$，其模大于一。若 $z\in E[2]$，则 $c^kz=z$ 模格；在球面合适局部坐标中，用环面变量 $u$ 展开，$\pi(z+u)$ 的首个变化项为 $Au^2$，而 $\pi(c^kz+c^ku)$ 的首项为 $Ac^{2k}u^2$，所以乘子为 $c^{2k}$，仍排斥。这同时说明固定点的乘子都不为一，在固定点局部坐标中迭代与恒等映射之差具有非零一次项，因此各固定点均为简单解。

最后 $(c^k-1)^{-1}\Lambda$ 的基本胞直径等于原格胞直径除以 $|c^k-1|$，随 $k$ 增大趋零。对任意平面代表，选此格中的一个近邻格点，距离至多其格胞直径，得到一列趋近原代表的 $(c^k-1)$ 挠点。它们在球面像均为某次迭代的固定点；连续满射 $\pi$ 将逼近传给任一球面点，故周期点稠密。

</div>

<div data-mb-solution="ch163-ex05-answer" data-mb-for="ch163-ex05">

设 $\mathcal A$ 为格基本胞面积，$\lambda_E=dA/\mathcal A$。$\varphi_c$ 是无分歧度数 $N=|c|^2$ 的覆盖，在覆盖的每张局部逆支上变量换元给面积因子 $1/N$。令目标上的可积函数为 $f$，用有限个局部覆盖开集分割目标积分（可取可测不重叠分割），源的原像每片共有 $N$ 张逆支，贡献相加恰为 $N(1/N)$ 倍目标面积，所以 $\int_E f\circ\varphi_c\,d\lambda_E=\int_E f\,d\lambda_E$。对 $\mu=\pi_*\lambda_E$，有

$$
\int_{\mathbb P^1}F\circ R_c\,d\mu
=\int_E F\circ\pi\circ\varphi_c\,d\lambda_E
=\int_E F\circ\pi\,d\lambda_E=\int F\,d\mu.
$$

在仿射球面坐标 $x$ 处避开分歧值，$\pi$ 有两张局部反函数，面积 Jacobian 各为 $|\wp'(z)|^{-2}$。两张逆支是 $z,-z$，因 $\wp'$ 奇绝对值相同。而由三次微分方程 $|\wp'(z)|^2=|4x^3-g_2x-g_3|$，故

$$
d\mu(x)=\frac{2}{\mathcal A|4x^3-g_2x-g_3|}\,dA_{\mathbb C}(x).
$$

非奇异三次意味着每个根 $e$ 均简单，分母绝对值与 $|x-e|$ 在根附近同阶。因此密度乘极坐标面积 $r\,dr\,d\theta$ 后有有限局部积分。大 $|x|$ 时密度为 $O(|x|^{-3})$，外部面积积分由 $\int_R^\infty r^{-2}dr$ 控制。分歧值（包括无穷远）的 $\pi$ 原像有限，故无原子。归一化面积的推前是概率，证明该密度积分恰为一，并提供来源明确的不变概率测度。

</div>


## 第一百六十四章

[返回本章](164_lattes_preimage_periodic_equidistribution_lattice.md)

<div data-mb-solution="ch164-ex01-answer" data-mb-for="ch164-ex01">

令 $\mathcal P$ 为包含零的半开 $\Lambda$ 基本格胞。对非零乘子 $a$、$a\Lambda\subset\Lambda$，$a^{-1}\Lambda$ 包含 $\Lambda$ 且指数 $N_a=|a|^2$。其格胞为 $a^{-1}\mathcal P$、面积 $\mathcal A/N_a$、直径 $D/|a|$。平面上所有该胞按 $a^{-1}\Lambda$ 平移形成铺盖，任两胞内部不相交。模 $\Lambda$ 后，属于同一陪集的格胞相互识别，故取每个核类 $h\in a^{-1}\Lambda/\Lambda$ 一份 $h+a^{-1}\mathcal P$，其内点在 $E$ 上形成分割（边界可忽略，因为面积为零）。加入共同平移 $z_0$ 后分割仍成立。

每胞规范化面积为 $1/N_a$。其任意点 $z$ 与相应网点 $z_0+h$ 的商距离不超过 $D/|a|$（采用同一平面提升即可）。所以

$$
\left|\int_{\text{胞}} f(z)d\lambda_E(z)-\frac{f(z_0+h)}{N_a}\right|
\le\frac1{N_a}\omega_f(D/|a|).
$$

对 $N_a$ 个胞求和得

$$
\left|\frac1{N_a}\sum_h f(z_0+h)-\int f\,d\lambda_E\right|
\le\omega_f(D/|a|).
$$

此估计对平移参数 $z_0$ 一致成立。若 $f$ 的 Lipschitz 常数为 $L_f$，则 $\omega_f(\delta)\le L_f\delta$，故误差不超过 $L_fD/|a|$。

</div>

<div data-mb-solution="ch164-ex02-answer" data-mb-for="ch164-ex02">

取 $\pi z=y$。若 $z\notin E[2]$，球面点 $y$ 的两个不同环面提升是 $z$、$-z$。对任一 $R^{\circ k}(x)=y$，选 $w$ 使 $\pi w=x$，由半共轭 $\pi(c^kw)=y$，故 $c^kw=z$ 或 $-z$。$w$ 不能是二挠点，因二挠点的同源像仍是二挠点。于是 $\{w,-w\}$ 中恰一个满足 $c^kw=z$；而局部度数比 $e_{R^{\circ k}}(x)=e_\pi(c^kw)/e_\pi(w)=1$。所以每个球面逆像右端恰数一次。

若 $z\in E[2]$，则 $z=-z$ 模格，目标点仅有一个提升。每个球面逆像的所有 $\pi$ 提升均满足 $c^kw=z$。若 $w\notin E[2]$，一对 $w,-w$ 均在右端出现，且局部度数比为 $2/1=2$；若 $w\in E[2]$，只出现一次，局部度数比 $2/2=1$。因此不仅普通逆像，分歧逆像也按正确的局部重数计算。综上，

$$
\sum_{R^{\circ k}(x)=y}e_{R^{\circ k}}(x)f(x)
=\sum_{c^kw=z}f(\pi w).
$$

右端有 $N^k$ 项（同源无分歧），故除以 $N^k$ 给规范化计重逆像测度的表示。若替换目标提升为 $-z$，通过 $w\mapsto-w$ 双射对应所有同源原像，因 $\pi$ 偶性每项值不变，说明右端确独立于提升。

</div>

<div data-mb-solution="ch164-ex03-answer" data-mb-for="ch164-ex03">

由半共轭及 $\pi$ 的正负轨道纤维，$R^{\circ k}(\pi z)=\pi z$ 当且仅当 $z$ 属于 $A_+=\ker(c^k-1)$ 或 $A_-=\ker(c^k+1)$。两集合的交集为 $I=\{z\in E[2]:c^kz=z\}$。此外取负作用的固定点在并集中恰为 $I$：若 $z=-z$，两条件相同，故属于一个即同时属于另一个；反过来同时属于两集合必有 $2z=0$。

设 $\tilde f=f\circ\pi$，它关于取负为偶。在并集内非固定的符号轨道 $\{z,-z\}$ 恰位于一个核集合内，因偶性两项值相同；若轨道仅一个点 $z\in I$，它同时在两个核集合中出现，仍有两份相同值。因此在两个核上分别求和再除以二，恰好每个球面固定点贡献一次，即

$$
\sum_{R^{\circ k}(x)=x}f(x)=
\tfrac12\left(\sum_{z\in A_+}\tilde f(z)+\sum_{z\in A_-}\tilde f(z)\right).
$$

取 $f=1$，由两核大小 $|c^k-1|^2,|c^k+1|^2$，得到固定点不同点数 $(|c^k-1|^2+|c^k+1|^2)/2=N^k+1$，与上一章相符。一般测试函数的平均则是两个核格网平均的凸组合，权分别为两核大小占其总和的比例。

</div>

<div data-mb-solution="ch164-ex04-answer" data-mb-for="ch164-ex04">

第2题说明对任意目标 $y$、任意选定的 $\pi$ 提升 $z$，计重逆像平均等于 $\tilde f=f\circ\pi$ 在 $\varphi_{c^k}^{-1}(z)$ 上的平均。此逆像集合为一个原像 $z_0$ 加核 $K_{c^k}$；第1题对乘子 $c^k$ 给

$$
\left|\int f\,d\mu_{k,y}-\int f\,d\mu\right|\le\omega_{\tilde f}(D/|c|^k).
$$

界独立于 $y$，故一致趋于零。周期点方面，由第3题得到两核网格平均的凸组合，分别应用第1题，其误差至多两者最大，即 $\omega_{\tilde f}(D/(|c|^k-1))$，因为 $|c^k\pm1|\ge |c|^k-1$。两种情形若 $f$ 球面 Lipschitz，$\pi$ 为紧光滑映射、球面度量下微分范数一致有界，故 $\tilde f$ 的 Lipschitz 常数至多 $C_\pi\operatorname{Lip}(f)$，给出相应显式速率。

若一个固定点的最小周期不是 $k$，必为 $k$ 的真因子并至多 $k/2$。所以非原始周期点数至多 $\sum_{j=1}^{\lfloor k/2\rfloor}(N^j+1)=O(N^{k/2})$，而全部固定点数为 $N^k+1$。令 $\delta_k$ 是补集比例，则 $\delta_k=O(N^{-k/2})$，故原始周期点集最终非空。事实上 $k\ge2$ 时令 $m=\lfloor k/2\rfloor$，则 $\sum_{j=1}^m(N^j+1)\le N^{m+1}-N+m<N^k+1$；当 $m=1$ 时直接比较，当 $m\ge2$ 时利用 $N^{2m}-N^{m+1}\ge N^{m+1}\ge m$。所以每个正整数周期均有相应的点。不全为原始周期时等权总测度分解为 $\nu_k=(1-\delta_k)\nu_k^{\rm prim}+\delta_k\nu_k^{\rm lower}$，于是

$$
\left|\int f\,d\nu_k^{\rm prim}-\int f\,d\nu_k\right|\le 2\|f\|_\infty\delta_k.
$$

若补集为空，则差为零。合并格网求积误差及上述估计，知最小周期固定的周期点测度趋于同一极限，附加误差为 $O(\|f\|_\infty N^{-k/2})$。

</div>

<div data-mb-solution="ch164-ex05-answer" data-mb-for="ch164-ex05">

正方格 $\Lambda=\mathbb Z+i\mathbb Z$ 的基本格胞闭包直径可取 $D=\sqrt2$，乘子 $c=1+i$ 保持格包含且 $|c|=\sqrt2$，所以 $N=2$，$R$ 的次数二，第 $k$ 次迭代次数 $2^k$。第4题给逆像统一网格误差 $\omega_{\tilde f}(\sqrt2\,2^{-k/2})$，周期固定点误差至多 $\omega_{\tilde f}(\sqrt2/(2^{k/2}-1))$；对 Lipschitz 测试 $f$，二者均为 $O(2^{-k/2})$，且逆像估计与目标点无关。不同固定点数为 $2^k+1$，去掉低周期点的比例为 $O(2^{-k/2})$，故原始周期的 Lipschitz 测试也有相同的误差数量级。

测度 $\mu=\pi_*\lambda_E$，其中 $\lambda_E$ 是归一面积。任意非空球面开集 $U$ 的原像 $\pi^{-1}(U)$ 非空（因 $\pi$ 满射）且开（因 $\pi$ 连续），环面上非空开集包含一个局部二维开球，有正欧氏面积。因此 $\mu(U)>0$，即全支撑。对于任意单点 $x$，$\pi^{-1}(x)$ 至多含两个点，均为环面零面积，所以 $\mu(\{x\})=0$，即无原子。在这个例子中等分布的极限并非有限周期轨道的原子概率，而是这种全支撑的连续面积推前。

</div>

## 第一百六十五章

[返回本章](165_lattes_transfer_mixing_balanced_measure.md)

<div data-mb-solution="ch165-ex01-answer" data-mb-for="ch165-ex01">

环面同源 $\varphi_c$ 是 $N$ 张无分歧覆盖，所以每个足够小目标邻域上有 $N$ 个连续（全纯）逆支，$\mathcal L_E f$ 在局部是 $N$ 个连续函数的平均，因而连续。它保持常数一、保持非负性且 $\|\mathcal L_E f\|_\infty\le\|f\|_\infty$。上一章已逐类检查普通目标和分歧目标的原像计数，得

$$
(\mathcal L f)(\pi z)=\frac1N\sum_{c w=z}f(\pi w)
=\mathcal L_E(f\circ\pi)(z).
$$

右侧连续且关于 $z$ 取负为偶，因为 $cw=z$ 的原像集经取负成为 $-z$ 的原像集，且 $f\circ\pi$ 为偶函数。由于 $\pi$ 将紧环面按符号轨道取商得到 Hausdorff 球面，连续偶函数唯一诱导连续球面函数，故 $\mathcal L f$ 在分歧值处亦连续。归一化计重和的总权重为一，由此得到算子的正性、常数保持性及一致范数收缩性。

对 $k$ 次迭代，环面每个 $c^kw=z$ 的原像确定唯一路径，因此 $\mathcal L_E^k f(z)=N^{-k}\sum_{c^kw=z}f(w)$。重复提升关系，或按球面局部度数复合乘法计算，得到 $\mathcal L^k f(y)=N^{-k}\sum_{R^{\circ k}(x)=y}e_{R^{\circ k}}(x)f(x)$。可见规范化转移迭代是高阶计重逆像的平均，不是仅对不同逆像无权求和。

</div>

<div data-mb-solution="ch165-ex02-answer" data-mb-for="ch165-ex02">

目标环面的任意小覆盖邻域有 $N$ 个局部逆支，对每个逆支面积 Jacobian 为 $1/N$，因为原同源的实二维面积因子为 $|c|^2=N$。取目标空间的有限可测分割，每个块落于一个覆盖邻域；在该块的每张原像片换元，再求和，

$$
\int_E f(w)g(\varphi_c w)\,d\lambda_E(w)
=\int_E g(z)\frac1N\sum_{cw=z}f(w)\,d\lambda_E(z).
$$

右端为 $\int_E(\mathcal L_E f)g$。取 $g=1$ 得反向平均保持积分，取 $f=1$ 得正向同源保持积分。对球面的两个测试 $f,g$，应用于它们与 $\pi$ 的复合，利用半共轭及 $\mu=\pi_*\lambda_E$，得到

$$
\int f(x)g(Rx)\,d\mu(x)
=\int(\mathcal L f)(y)g(y)\,d\mu(y).
$$

于是 $\int\mathcal L f\,d\mu=\int f\,d\mu$，且 $\int g\circ R\,d\mu=\int g\,d\mu$。又逆像计重平均的权重非负且和为一，Jensen 给 $|\mathcal L f|^2\le \mathcal L(|f|^2)$，所以积分后 $\|\mathcal L f\|_2^2\le\|f\|_2^2$。由连续函数在 $L^2(\mu)$ 中稠密，$\mathcal L$ 延拓为收缩算子；$U g=g\circ R$ 由不变性是等距算子。对于 Hilbert 内积，将双线性关系中 $g$ 换为 $\bar g$，得到 $\langle f,Ug\rangle=\langle\mathcal L f,g\rangle$，再由两算子有界与稠密性传递到所有 $L^2$，故 $\mathcal L=U^*$。

</div>

<div data-mb-solution="ch165-ex03-answer" data-mb-for="ch165-ex03">

对 $\xi\in\Lambda^*$，有 $\chi_\xi(w)=e^{2\pi i\operatorname{Re}(\bar\xi w)}$。因此

$$
\chi_\xi(cz)=e^{2\pi i\operatorname{Re}(\bar\xi c z)}
=e^{2\pi i\operatorname{Re}(\overline{\bar c\xi}z)}
=\chi_{\bar c\xi}(z).
$$

因 $c\Lambda\subset\Lambda$，$\bar c\xi$ 确属于对偶格。对转移平均，取 $w_0$ 满足 $cw_0=z$，所有原像为 $w_0+h$、$h\in K_c=c^{-1}\Lambda/\Lambda$，故

$$
\mathcal L_E\chi_\xi(z)=\chi_\xi(w_0)\frac1N\sum_{h\in K_c}\chi_\xi(h).
$$

如果字符在核上非平凡，存在 $h_0$ 使 $\chi_\xi(h_0)\ne1$，通过加 $h_0$ 重排和得到原和等于 $\chi_\xi(h_0)$ 乘原和，故和为零。平凡情况等价于 $\operatorname{Re}(\bar\xi c^{-1}\lambda)\in\mathbb Z$ 对所有 $\lambda\in\Lambda$ 成立，即 $\xi/\bar c\in\Lambda^*$。此时归一核和为一，且 $\chi_\xi(w_0)=\chi_{\xi/\bar c}(cw_0)=\chi_{\xi/\bar c}(z)$。故

$$
\mathcal L_E\chi_\xi=\chi_{\xi/\bar c}\quad(\xi\in\bar c\Lambda^*),\qquad
\mathcal L_E\chi_\xi=0\quad(\xi\notin\bar c\Lambda^*).
$$

对固定非零 $\xi$，$|\xi/\bar c^{\,k}|=|\xi|/|c|^k$ 趋于零。由于对偶格离散，该向量最终短于任一非零对偶格向量，因而不再属于对偶格，故该模式经有限次转移后为零。零频字符恒为一，不发生改变。有限三角多项式的非零项仅有有限个，取其中最大的消失步数，后续转移仅保留原多项式的均值。

</div>

<div data-mb-solution="ch165-ex04-answer" data-mb-for="ch165-ex04">

由第2题对偶关系迭代，

$$
\int f(x)g(R^{\circ k}x)d\mu-\int f\,d\mu\int g\,d\mu
=\int(\mathcal L^k f-\int f\,d\mu)g\,d\mu.
$$

对连续 $f$，第164章给 $\|\mathcal L^k f-\int f\,d\mu\|_\infty\le\omega_{f\circ\pi}(D/|c|^k)$，故相关绝对值不超过 $\|g\|_{L^1(\mu)}\,\omega_{f\circ\pi}(D/|c|^k)$。若 $f$ 球面 Lipschitz，$\tilde f=f\circ\pi$ 的 Lipschitz 常数至多 $C_\pi\operatorname{Lip}(f)$，所以衰减率为 $C_\pi D\operatorname{Lip}(f)\|g\|_1|c|^{-k}$。这在固定连续 $f$ 时可推广到 $L^1$ 的 $g$，由密度及 $R$ 的测度不变性控制误差即可。

对 $L^2$ 的两个测试，用连续函数分别近似，Cauchy–Schwarz 及 Koopman 等距确保相关差的近似误差对 $k$ 一致可控，同时均值也按 $L^2$ 收敛，故让近似误差趋零便得任意 $L^2$ 测试的混合性。若集合 $A$ 模零地在 $R^{-1}$ 下不变，则 $1_A\circ R^k=1_A$ 在 $L^2$ 成立，由混合取 $f=g=1_A$ 得 $\mu(A)=\mu(A)^2$，故遍历。

然而对任一非零均值零 $g\in L^2$，可取 $f_k=g\circ R^{\circ k}$。它仍均值零且 $\|f_k\|_2=\|g\|_2$。直接逆像平均给 $\mathcal L^k f_k=g$（在连续测试中显然，随后由密度推广）。所以均值零子空间的算子范数至少一；由收缩性也不超过一，恰等于一。固定函数的强收敛由收缩性及连续函数的稠密性得到：$\|\mathcal L^k f-\mu(f)\|_2\le2\|f-f_0\|_2+\|\mathcal L^k f_0-\mu(f_0)\|_2$，其中 $f_0$ 连续。先令 $k$ 趋于无穷，再令近似误差趋零；此收敛不同于整个子空间上的算子范数收敛。

</div>

<div data-mb-solution="ch165-ex05-answer" data-mb-for="ch165-ex05">

平衡定义是 $\int\mathcal L f\,d\nu=\int f\,d\nu$ 对每个连续函数成立。第2题证明 $\mu$ 平衡。若 $\nu$ 也平衡，对 $\mathcal L^{k-1}f$ 等逐次应用条件，得 $\int f\,d\nu=\int\mathcal L^k f\,d\nu$。由第1题和第164章的逆像估计，$\mathcal L^k f$ 在整个球面上一致趋于 $\int f\,d\mu$，因此右侧积分趋于 $\int f\,d\mu$。所以 $\int f\,d\nu=\int f\,d\mu$ 对所有连续测试成立，紧空间概率测度的唯一确定性给 $\nu=\mu$。

若一概率平衡，利用 $\mathcal L(f\circ R)(y)=N^{-1}\sum_{R(x)=y}e_R(x)f(y)=f(y)$，由平衡性得

$$
\int f\circ R\,d\nu=\int\mathcal L(f\circ R)\,d\nu=\int f\,d\nu,
$$

因此正向不变。反向失败：无平移 Lattès 映射 $R(\infty)=\infty$，所以 $\delta_\infty$ 显然正向不变。由第163章 $\infty=\pi(0)$ 为二挠点的像，$R$ 在其处局部度数为一。因为 $N>1$，至少有另一个逆像，且逆像集有限。选择连续 $f$ 使 $f(\infty)=1$，在所有其他 $\infty$ 逆像取零，则 $(\mathcal L f)(\infty)=1/N$。然而 $\int f\,d\delta_\infty=1$，不满足平衡性。因此正向不变概率并非唯一，真正唯一的是带标准计重逆像平均的平衡概率。

</div>


## 第一百六十六章

<div data-mb-solution="ch166-ex01-answer" data-mb-for="ch166-ex01">

平坦环面距离取格移位差的最小长度；存在最小值，由格点在有界集合中有限。取负是等距变换，所以把两个提升中的任意一个换成负代表，会将公式中的两个候选距离交换或保持，商距离不变。非负性、对称性显然，距离零意味着某个候选环面距离为零，即两点相差符号，在球面代表同一点。对于球面三点，先固定第一点的提升，再给第二点选符号使第一对环面距离等于商距离；随后给第三点选符号使与已选第二点的环面距离等于相应商距离。由环面三角不等式，

$$
d_Q(x,z)\le d_E(\widetilde x,\widetilde z)
\le d_E(\widetilde x,\widetilde y)+d_E(\widetilde y,\widetilde z)
=d_Q(x,y)+d_Q(y,z).
$$

环面到商度量空间的映射为连续满射，且源空间紧致、目标空间为 Hausdorff 度量空间，故为拓扑商映射。通常球面上的 $\wp$ 连续映射在符号轨道上恒定，因而诱导商度量空间到通常球面的连续双射；由紧致性及 Hausdorff 性可知该双射为同胚。

</div>

<div data-mb-solution="ch166-ex02-answer" data-mb-for="ch166-ex02">

若 $z_0\in E[2]$，局部坐标 $z=z_0+\zeta$ 的取负等价于 $\zeta\mapsto-\zeta$（因 $2z_0$ 在格内）。取半径 $r<\ell_\Lambda/4$ 的局部圆盘，其中 $\ell_\Lambda$ 为格的最短非零向量长度；对其中任意 $\zeta,\eta$，两种提升差均短于格注入半径 $\ell_\Lambda/2$，故非零格移位不能产生更短的差。则

$$
d_Q(\pi(z_0+\zeta),\pi(z_0+\eta))
=\min\{|\zeta-\eta|,|\zeta+\eta|\}.
$$

径向距离不变，而角度模 $\pi$ 识别，故为锥角 $\pi$ 的平坦商。四个二挠点对应三个半周期值和无穷远。普通非分歧局部商不发生符号切换，此处 $\pi$ 局部全纯可逆，普通球面距离与商距离双 Lipschitz。分歧点的局部球面坐标可写成 $h(\zeta^2)$，其中 $h$ 全纯且 $h'(0)\ne0$。缩小区域，局部解析逆给 $|\zeta^2-\eta^2|\le C d_{\rm sph}$，又

$$
|\zeta^2-\eta^2|=|\zeta-\eta||\zeta+\eta|\ge d_Q^2 .
$$

故 $d_Q\le C'\sqrt{d_{\rm sph}}$。有限邻域覆盖加紧性给共同近点阈值及统一局部常数，较远点由有限商直径控制，故全局成立。另一方向，$\pi$ 在整个紧环面的球面微分有界，将最短平坦线段映射可得 $d_{\rm sph}\le C d_E$；选实现商距离的符号代表即得 $d_{\rm sph}\le C d_Q$。取 $\eta=0$、$\zeta\to0$ 时 $d_Q=|\zeta|$ 而球面距离与 $|\zeta|^2$ 同阶，任何高于 $1/2$ 的上界指数都会失败。

</div>

<div data-mb-solution="ch166-ex03-answer" data-mb-for="ch166-ex03">

在正则有限坐标设 $w=\wp(z)$、$P(w)=4(w-e_1)(w-e_2)(w-e_3)$。由 $\wp'(z)^2=P(w)$ 且局部商度量是平坦提升距离，长度元为

$$
ds_Q=|dz|=\frac{|dw|}{\sqrt{|P(w)|}}.
$$

对正则源像点，微分 $\wp(cz)=R_c(\wp(z))$ 得 $c\wp'(cz)=R_c'(w)\wp'(z)$，取模平方得到
$|R_c'(w)|^2|P(w)|=|c|^2|P(R_c(w))|$。所以输出局部长度元等于输入长度元乘 $|c|$，也可直接由乘法在平面把线段长度乘 $|c|$ 得出。对任意球面两点，选择实现商距离的复平面提升差 $\zeta-\eta$（允许换符号及调整格代表），则其两乘法像有候选提升差 $c(\zeta-\eta)$。由于 $c\Lambda\subset\Lambda$，这些提升确实对应正确的像，而商距离只会取更短长度，故 $d_Q(R_c(x),R_c(y))\le |c|d_Q(x,y)$。相反的全局正距离下界不成立，因为两个不同原像可以被映为同一点。

</div>

<div data-mb-solution="ch166-ex04-answer" data-mb-for="ch166-ex04">

在不含分歧值的有限小坐标区域，各点恰有两个原像，二者的 $\wp'$ 值互为相反数，平方模都等于 $|P(w)|$。环面归一面积为 Euclidean 面积除 $A_\Lambda$，每张局部逆支换元给平面密度 $1/(A_\Lambda|P(w)|)$。两者求和得 $d\mu/dA=2/(A_\Lambda|P(w)|)$。分歧点的原像有限，归一面积为零，无原子。普通球面面积 $dA_{\rm sph}=4dA/(1+|w|^2)^2$，故

$$
\frac{d\mu}{dA_{\rm sph}}=\frac{(1+|w|^2)^2}{2A_\Lambda|P(w)|}.
$$

有限分歧值 $e_i$ 是简单根，密度与 $|w-e_i|^{-1}$ 同阶；无穷远则由 $P(w)\sim4w^3$ 得密度与 $|w|$ 同阶，也即倒数坐标的逆一次奇性。其他紧正则区域平滑有界。球面局部面积与通常二维面积可比，因此 $p$ 次幂在四点附近积分等价于 $\int_0^\delta r^{1-p}dr$，恰在 $p<2$ 时有限；$p=\infty$ 也不成立。最后用第3题
$|R_c'|^2|P(w)|=N|P(R_c(w))|$ 得

$$
\frac{(d\mu/dA)(R_c(w))|R_c'(w)|^2}{(d\mu/dA)(w)}
=\frac{|R_c'(w)|^2|P(w)|}{|P(R_c(w))|}=N
$$

该式在源、像均为非分歧有限坐标的区域成立。

</div>

<div data-mb-solution="ch166-ex05-answer" data-mb-for="ch166-ex05">

若 $x=\pi(z)$，按 $d_Q$ 定义，$\pi^{-1}(B_Q(x,r))=B_E(z,r)\cup B_E(-z,r)$。格最短非零向量长度为 $\ell_\Lambda$，当 $0<r<\ell_\Lambda/2$ 时，任一平面半径 $r$ 球在环面上不发生自重叠（任意两点差长度小于 $\ell_\Lambda$），故环面球面积恰为 $\pi r^2$。两球并集面积至少等于一个球、至多二者之和。除以 $A_\Lambda$ 即

$$
\pi r^2/A_\Lambda\le\mu(B_Q(x,r))
\le2\pi r^2/A_\Lambda .
$$

若 $z=-z$，两个球完全相同，取下系数；若两提升不同，取 $r<d_E(z,-z)/2$ 使其不交，则取上系数。在普通球面度量下，对正则点局部两个度量双 Lipschitz，体积仍与半径平方同阶；对分歧点，球面半径约为提升半径平方，故同一测度的普通球面小球质量与其球面半径一次方同阶。也可从第4题的密度 $\asymp r^{-1}$ 和二维面积元 $r\,dr$ 独立得出这一结论。

</div>

## 第一百六十七章

<div data-mb-solution="ch167-ex01-answer" data-mb-for="ch167-ex01">

按商距离定义选适当符号代表、再调格提升，使两目标 $x=\pi([\zeta]),y=\pi([\eta])$ 满足 $|\zeta-\eta|=d_Q(x,y)$。取 $\Lambda/c^k\Lambda$ 的同一组格代表 $\lambda$。对应两环面纤维可写成 $[(\zeta+\lambda)/c^k]$ 和 $[(\eta+\lambda)/c^k]$，其经 $\pi$ 推前等权分布正是计重逆像核（第164–165章提升关系）。每个索引配对差在复平面为 $(\zeta-\eta)/c^k$，商距离只会更小。因此以 $N^{-k}$ 给每对赋权，是有正确边缘的概率耦合，所有配对距离均不超过 $|c|^{-k}d_Q(x,y)$。故

$$
\int d_Q(z,w)^p d\gamma_{k,x,y}(z,w)\le |c|^{-kp}d_Q(x,y)^p .
$$

以此作为 Wasserstein 最优成本的上界即 $W_p(P_x^k,P_y^k)\le |c|^{-k}d_Q(x,y)$。重合的逆像对应多个等权索引，累加质量正是局部度数所需重数，没有遗漏分歧值。

</div>

<div data-mb-solution="ch167-ex02-answer" data-mb-for="ch167-ex02">

若初始两个概率有限支撑，取任意耦合 $\gamma$，它是一列非负点对权重。对每个被赋权的点对 $(x,y)$，用第1题逆像耦合代替此点对质量，按权重求和。所得测度边缘为 $(P^*)^k\nu,(P^*)^k\widetilde\nu$，成本至多 $\rho^{kp}\int d_Q^p d\gamma$，其中 $\rho=1/|c|$。

一般初始耦合 $\gamma$ 在紧空间 $X^2$，取 Borel 量化映射 $q_m$ 到有限 $1/m$-网，点误差至多 $1/m$。量化耦合 $\gamma_m=(q_m,q_m)_*\gamma$ 的成本趋于 $\gamma$ 的成本，因为 $d_Q^p$ 在紧空间一致连续；两个边缘也弱趋于原边缘。对 $\gamma_m$ 应用有限混合耦合，得到输出耦合 $\gamma'_m$。第165章 Feller 性使其两个边缘弱趋于原概率的 $k$ 次逆像推前。由紧度量空间上概率的弱紧性，取其进一步弱极限，极限边缘就是所需边缘，成本因连续有界而收敛。因此目标耦合的最优成本仍至多 $\rho^{kp}\int d_Q^p d\gamma$。对原任意耦合取下确界再取 $p$ 次方根，得

$$
W_p((P^*)^k\nu,(P^*)^k\widetilde\nu)\le\rho^kW_p(\nu,\widetilde\nu).
$$

取 $\widetilde\nu=\mu$，它由第165章平衡且 $W_p(\nu,\mu)\le D_Q$（任一耦合距离至多直径），得到收敛界 $D_Q\rho^k$。

</div>

<div data-mb-solution="ch167-ex03-answer" data-mb-for="ch167-ex03">

设 $f$ 在商距离下的 Lipschitz 常数为 $L_f$，以第1题点逆像耦合积分，得
$|P^k f(x)-P^k f(y)|\le L_f\rho^k d_Q(x,y)$，即 $\operatorname{Lip}(P^k f)\le \rho^k L_f$。对另一变量 $y$ 按 $\mu$ 积分，平衡性蕴含 $\int P^k f\,d\mu=\mu(f)$，因此

$$
|P^k f(x)-\mu(f)|\le L_f D_Q\rho^k .
$$

对逆向 Markov 路径的任意初始分布 $\nu_1$，第 $j$ 个边缘的期望为 $\int P^{j-1}f\,d\nu_1$，故

$$
|\mathbb E S_m-m\mu(f)|
\le D_Q L_f\sum_{j=1}^m\rho^{j-1}\le\frac{D_Q L_f}{1-\rho}.
$$

若初始即 $\mu$，各边缘均为 $\mu$，所以均值精确等于 $m\mu(f)$。普通球面 Lipschitz 函数也符合假设，因为第166章 $d_{\rm sph}\le C d_Q$。

</div>

<div data-mb-solution="ch167-ex04-answer" data-mb-for="ch167-ex04">

取 $\mathcal F_j=\sigma(Y_1,\ldots,Y_j)$、$\mathcal F_0$ 平凡，$M_j=\mathbb E(S_m\mid\mathcal F_j)$。用 Markov 性，$M_j=\sum_{i<j}f(Y_i)+G_j(Y_j)$，其中 $G_j=\sum_{\ell=0}^{m-j}P^\ell f$。由第3题，$\operatorname{Lip}(G_j)\le L_f\sum_{\ell=0}^\infty\rho^\ell=L_f/(1-\rho)$，故值域宽度至多 $b=D_Q L_f/(1-\rho)$。第一个鞅增量为 $G_1(Y_1)-\mathbb E G_1(Y_1)$，以后为 $G_j(Y_j)-P G_j(Y_{j-1})$，在相应过去条件下都均值零、值域区间宽度至多 $b$。若 $a_j,b_j$ 分别为 $G_j$ 的最小值、最大值，条件增量的区间为 $[a_j-C_j,b_j-C_j]$，其中 $C_j$ 为条件均值；区间虽随过去平移，宽度仍为确定界。

对任意这样的条件变量 $Z$，在条件分布中求 $h(s)=\log\mathbb E(e^{sZ}\mid\mathcal F)$。其二阶导数等于指数倾斜条件分布的方差；因其支持仍在同一长度 $b$ 区间，方差至多 $b^2/4$，由以区间中点为中心的平方偏差界可见。$h(0)=h'(0)=0$，二次积分给 $h(s)\le s^2 b^2/8$（任意实 $s$）。按条件期望塔式性质逐项累加增量指数矩，

$$
\mathbb E e^{s(S_m-\mathbb E S_m)}\le e^{ms^2 b^2/8}.
$$

在上尾 Markov 界中取 $s=4t/(mb^2)$，得到 $e^{-2t^2/(mb^2)}$；再对相反数应用同样估计，两者相加即得两侧概率上界 $2e^{-2t^2/(mb^2)}$。若 $L_f=0$，变量确定，应直接处理。

</div>

<div data-mb-solution="ch167-ex05-answer" data-mb-for="ch167-ex05">

令逆路径从 $\mu$ 开始，由平衡概率对核不变知每个边缘均为 $\mu$。每次转移的支持恰是前一点的真实原像（带计重权），故对所有 $j<m$，$R_c(Y_{j+1})=Y_j$ 几乎必然。这些有限多等式可同时取在概率一事件上，因而

$$
(Y_m,Y_{m-1},\ldots,Y_1)
=(Y_m,R_c(Y_m),\ldots,R_c^{m-1}(Y_m))
$$

几乎必然，其中 $Y_m\sim\mu$，于是正向轨道的随机初点分布正好等于逆路径的反序。求和不依赖时序，均值也精确为 $m\mu(f)$。若 $L_f=0$，平均恒等于均值，结论直接成立。若 $L_f>0$ 且 $\varepsilon>0$，第4题取 $t=m\varepsilon$，

$$
\mu\left\{\left|\frac1m\sum_{j=0}^{m-1}f(R_c^j(z))-\mu(f)\right|\ge\varepsilon\right\}
\le 2e^{-2m\varepsilon^2/b^2}.
$$

该概率对随机初点 $\mu$ 计算。若换成其他不变概率，逆像核平衡性可能失效，比如无穷远固定点的 Dirac 概率；选择一个在该点的值不同于 $\mu$ 平均的 Lipschitz 函数，则从该点恒定轨道的平均不必趋于 $\mu(f)$。这明确排除对任意初点或任意不变概率的误用。

</div>

## 第一百六十八章

<div data-mb-solution="ch168-ex01-answer" data-mb-for="ch168-ex01">

第167章得 $\|P^kf\|_\infty\le D_Q L\rho^k$ 及 $\operatorname{Lip}(P^kf)\le L\rho^k$，且 $0<\rho<1$。几何级数使 $h=\sum_{k=1}^\infty P^kf$ 一致绝对收敛，$\|h\|_\infty\le D_QL\rho/(1-\rho)$，Lipschitz 常数不超过 $L\rho/(1-\rho)$。因 $P$ 是概率平均，在一致范数下连续，故 $Ph=\sum_{k=2}^\infty P^kf=h-Pf$。利用 $PU=I$，对 $m=f+h-Uh$ 有 $Pm=Pf+Ph-h=0$。把定义改写为 $f=m+Uh-h$ 并沿 $j=0,\ldots,n-1$ 求和得

$$
S_nf=\sum_{j=0}^{n-1}U^jm+U^nh-h.
$$

余项的一致范数至多为 $2\|h\|_\infty$，与 $n$ 无关。此外，$m$ 为 Lipschitz 函数，因为复合映射 $T$ 为 Lipschitz，且 $f,h$ 均为 Lipschitz 函数。

</div>

<div data-mb-solution="ch168-ex02-answer" data-mb-for="ch168-ex02">

对任意有界指标测试 $\psi$，对偶和不变性给

$$
\int U^jg\,U^{j+1}\psi\,d\mu
=\int g\,U\psi\,d\mu
=\int Pg\,\psi\,d\mu
=\int U^{j+1}Pg\,U^{j+1}\psi\,d\mu.
$$

而 $U^{j+1}Pg$ 可测于 $\mathcal G_{j+1}$。指标的原像恰生成该 σ-代数，所以 $\mathbb E(U^jg\mid\mathcal G_{j+1})=U^{j+1}Pg$。当 $g=m$ 时 $Pm=0$。若 $i<j$，$U^jm$ 可测于 $\mathcal G_j\subset\mathcal G_{i+1}$，故乘积积分为零。各平方积分均为 $\int m^2=\sigma^2$。于是 $\|\sum_{j<n}U^jm\|_2^2=n\sigma^2$。解答1的余项在 $L^2$ 中也不超过 $2\|h\|_\infty$，由两向三角不等式得 $|\|S_nf\|_2/\sqrt n-\sigma|\le2\|h\|_\infty/\sqrt n$。因 $S_nf$ 均值为零，得到渐近方差非负且等于 $\int m^2$。

</div>

<div data-mb-solution="ch168-ex03-answer" data-mb-for="ch168-ex03">

令 $\gamma_k=\int f\,U^kf$。对偶给 $|\gamma_k|=|\int P^kf\, f|\le D_QL\rho^k\|f\|_1$ 对 $k\ge1$ 成立，因此 $\sum|\gamma_k|$ 与 $\sum k|\gamma_k|$ 均有限。平方展开时不同时间的乘积积分等于其时间差的 $\gamma$，重数为 $n-k$，故

$$
\int(S_nf)^2\,d\mu=n\gamma_0+2\sum_{1\le k<n}(n-k)\gamma_k .
$$

除以 $n$ 并用绝对可和性取极限得到 $\sigma^2=\gamma_0+2\sum_{k\ge1}\gamma_k$。从精确有限式减去 $n\sigma^2$，

$$
\int(S_nf)^2-n\sigma^2=-2\sum_{k<n,\ k\ge1} k\gamma_k-2n\sum_{k\ge n}\gamma_k .
$$

尾部有 $n\le k$，故差的绝对值不超过 $2\sum_{k\ge1}k|\gamma_k|$，与 $n$ 无关。方差的非负性由解答2中的平方积分表示保证，而不要求每项相关为非负。

</div>

<div data-mb-solution="ch168-ex04-answer" data-mb-for="ch168-ex04">

取 $\mathcal F_{n,j}=\mathcal G_{n-j}$、$X_{n,j}=U^{n-j}m/\sqrt n$。过滤随 $j$ 递增；由解答2，$\mathbb E[X_{n,j}\mid\mathcal F_{n,j-1}]=0$，并且对平方应用同一关系，

$$
v_{n,j}=n^{-1}U^{n-j+1}P(m^2),\qquad
V_n=n^{-1}\sum_{k=1}^n U^kP(m^2).
$$

令 $a=P(m^2)-\sigma^2$，则 $\int a=0$，其 Lipschitz 常数满足 $\operatorname{Lip}(a)\le2\rho\|m\|_\infty\operatorname{Lip}(m)$。由解答3形式的平方展开和 $a$ 的指数相关衰减（利用 $U$ 保持 $L^2$ 范数消去整体移位），

$$
\|V_n-\sigma^2\|_2^2
\le n^{-1}(\|a\|_2^2+2\sum_{k\ge1}|\int a U^ka|)
\le \frac{\|a\|_2^2+2D_Q\operatorname{Lip}(a)\|a\|_1\rho/(1-\rho)}{n}.
$$

因此均方误差趋于零。又由各 $v_{n,j}\le\|m\|_\infty^2/n$，知 $V_n$ 具有确定的一致上界。

</div>

<div data-mb-solution="ch168-ex05-answer" data-mb-for="ch168-ex05">

固定 $\theta$，记 $K=\|m\|_\infty$。Taylor 余项及条件零均值给

$$
\mathbb E(e^{i\theta X_{n,j}}\mid\mathcal F_{n,j-1})
=1-\theta^2v_{n,j}/2+R_{n,j},\quad
|R_{n,j}|\le|\theta|^3K^3/(6n^{3/2}).
$$

置 $Z_j=\exp(i\theta\sum_{i\le j}X_{n,i}+\theta^2\sum_{i\le j}v_{n,i}/2)$，$Z_0=1$。因为 $v_{n,j}$ 可预测且不超过 $K^2/n$，乘以其补偿因子 $e^{\theta^2v_{n,j}/2}$ 后，常数及一次项变为 $1$，二次残差为 $O(n^{-2})$，而原余项仍 $O(n^{-3/2})$。故 $\mathbb E(Z_j\mid\mathcal F_{n,j-1})=Z_{j-1}(1+\varepsilon_{n,j})$，$|\varepsilon_{n,j}|\le C n^{-3/2}$。又 $|Z_j|\le e^{\theta^2 K^2/2}$，取期望逐项求和得 $|\mathbb E Z_n-1|\le C e^{\theta^2 K^2/2}n^{-1/2}\to0$。由解答4，$V_n$ 有界且依概率趋于 $\sigma^2$，所以 $e^{-\theta^2V_n/2}\to e^{-\theta^2\sigma^2/2}$ 在 $L^1$ 中成立。因此

$$
\mathbb E\exp(i\theta\sum_jX_{n,j})
=\mathbb E(Z_ne^{-\theta^2 V_n/2})
\to e^{-\theta^2\sigma^2/2}.
$$

原 $S_nf/\sqrt n$ 与该行和差的绝对值至多 $2\|h\|_\infty/\sqrt n$，特征函数差则至多再乘 $|\theta|$，也趋零。由 Lévy 连续性定理，即得到 $\mathcal N(0,\sigma^2)$ 弱极限，零方差时解释为点质量。

</div>

## 第一百六十九章

<div data-mb-solution="ch169-ex01-answer" data-mb-for="ch169-ex01">

上章给 $\sigma^2=\int m^2d\mu$，其中 $m=f+h-Uh$ 连续。若方差为零而某点 $|m|>0$，连续性使其在一个非空开集一致离开零；满支撑使该开集有正测度，矛盾。所以 $m\equiv0$ 点态成立，得到 $f=Uh-h$，且 $h$ Lipschitz 有界。反过来若 $f=Ug-g$ 几乎处处，$g$ 为有界实值 Borel 函数，则不变性使每个移位后的等式几乎处处成立，对有限个移位求和得到 $S_nf=U^ng-g$，从而 $\int(S_nf)^2/n\le4\|g\|_\infty^2/n\to0$，即 $\sigma^2=0$。点态余边界沿任意周期轨道求和均为零。若只知道几乎处处等式，不能直接在所有周期点代入；本题由连续 $m$ 给出的点态版本解决该问题。

</div>

<div data-mb-solution="ch169-ex02-answer" data-mb-for="ch169-ex02">

$A\Lambda\subset\Lambda$ 意味 $B\Gamma\subset\Gamma$（对偶配对 $\langle B\xi,\lambda\rangle=\langle\xi,A\lambda\rangle$ 为整数）。从任意非零 $\eta\in\Gamma$ 开始，只要 $\eta\in B\Gamma$ 就唯一除以 $B$。每次范数缩小 $1/|c|$，而 $\Gamma$ 中非零向量范数存在正下界，故有限次后必到 $\xi\notin B\Gamma$，指数及原始频率唯一。由逆像字符平均有 $\widehat{P^kf}(\xi)=\widehat f(B^k\xi)$；这项绝对值不超过 $\|P^kf\|_\infty\le D_QL\rho^k$，所以链内级数绝对可和。又 $Uh$ 在原始频率无系数，故 $\widehat m(\xi)=\sum_{k\ge0}\widehat f(B^k\xi)$；而对任意 $\eta\in\Gamma$，$\widehat m(B\eta)=\widehat{Pm}(\eta)=0$。于是所有非零系数只可能在原始频率上。以 Haar 测度使用 Parseval 并用 $\pi$ 推前关系，

$$
\sigma^2=\int m^2d\mu=\sum_{\xi\in\Gamma}|\widehat m(\xi)|^2
=\sum_{\xi\notin B\Gamma}|\sum_{k\ge0}\widehat f(B^k\xi)|^2.
$$

由于 $m$ 为实函数，外层非负项之和等于其平方可积范数，因而有限；证明未对两个无穷求和进行换序。

</div>

<div data-mb-solution="ch169-ex03-answer" data-mb-for="ch169-ex03">

取原始非零 $\xi$，$b\ge2$，$\widetilde f(z)=\sum_{j=0}^J a_j\cos(2\pi\langle b^j\xi,z\rangle)$。各余弦频率互异且不相反，所以 Haar 下正交，每个平方积分 $1/2$，单次方差为 $\frac12\sum_{j=0}^J a_j^2$。两条符号相反的原始频率链上系数均为 $a_j/2$，因此 $\sigma^2=(\sum_{j=0}^J a_j)^2/2$。若系数和为零，令 $c_j=-\sum_{i=0}^j a_i$ 对 $0\le j<J$，$g=\sum_{j=0}^{J-1}c_j\cos(2\pi\langle b^j\xi,z\rangle)$。代入 $Ug-g$，首系数 $-c_0=a_0$，中间 $c_{j-1}-c_j=a_j$，末端 $c_{J-1}=a_J$，故恰等于原观测（若 $J=0$，零和意味着 $f=0$，取 $g=0$）。另选原始 $\zeta\ne\pm\xi$，加入 $\sum_{\ell=0}^{J'} b_\ell\cos(2\pi\langle b^\ell\zeta,z\rangle)$，四条原始频率链互不相交，故总渐近方差为 $\frac12[(\sum_j a_j)^2+(\sum_\ell b_\ell)^2]$。这说明跨越不同频率链没有上述扩大或抵消交叉项。

</div>

<div data-mb-solution="ch169-ex04-answer" data-mb-for="ch169-ex04">

给 $x=[\zeta]$，取使 $\delta=A^n\zeta-\zeta-\lambda$ 最短的格点 $\lambda$，存在性来自格离散。记 $\epsilon=\|\delta\|$。因为 $\|(A^n-I)v\|\ge(|c|^n-1)\|v\|$，故逆存在且范数不超过 $(|c|^n-1)^{-1}$。令 $\zeta_p=\zeta-(A^n-I)^{-1}\delta$，得到 $(A^n-I)\zeta_p=\lambda$，所以 $A^np=p$ 对 $p=[\zeta_p]$ 成立。再有

$$
d_E(A^jx,A^jp)\le\|A^j(\zeta-\zeta_p)\|
\le\epsilon |c|^j/(|c|^n-1)
\le\epsilon \rho^{n-j}/(1-\rho).
$$

用周期点和式为零，并由 $F$ 的 Lipschitz 性，
$|\sum_{j<n}F(A^jx)|\le L_E\epsilon\sum_{j<n}\rho^{n-j}/(1-\rho)\le L_E\epsilon\rho/(1-\rho)^2$。常数与 $n$ 无关，且近返回距离正是 $\epsilon$。若直接使用 $\epsilon |c|^j/(|c|^n-1)$ 并求有限几何和，则进一步得到较小的统一常数 $L_E/(|c|-1)=L_E\rho/(1-\rho)$。

</div>

<div data-mb-solution="ch169-ex05-answer" data-mb-for="ch169-ex05">

任意非空环面开集包含一个小圆盘的投影。$A$ 的相似扩张使其在足够多次迭代后半径超过格覆盖半径，投影覆盖整环面。故对每个可数基非空开集 $O_j$，$\bigcup_{n\ge0}A^{-n}O_j$ 开且稠密。由 Baire 定理取 $x_0$ 位于这些集合的交，正向轨道进入每个基开集，因此稠密并且没有重复点（重复即最终有限周期）。令 $x_k=A^kx_0$，$g(x_k)=\sum_{i<k}F(x_i)$。若 $m>k$，对 $x_k$ 与 $m-k$ 段使用解答4，

$$
|g(x_m)-g(x_k)|
\le L_E\rho(1-\rho)^{-2}d_E(x_m,x_k).
$$

从而 $g$ 在稠密集上 Lipschitz，任一收敛到环面点的轨道点序列给 Cauchy 的函数值，且交叉比较知极限独立于序列，得到唯一 Lipschitz 延拓。由 $g(x_{k+1})-g(x_k)=F(x_k)$ 及连续性在所有点成立。球面观测 $f$ 的提升 $F=f\circ\pi$ 为偶函数且 $T\circ\pi=\pi\circ A$；球面周期和条件蕴含环面周期和条件。构造的 $g$ 取偶化 $g_e(z)=(g(z)+g(-z))/2$ 后仍满足 $F=g_e\circ A-g_e$。偶性使它下降为 $g_Q$，对两个商点取符号代表以达到最小环面距离可验证商 Lipschitz 性。因此 $f=g_Q\circ T-g_Q$，由解答1方差为零。结合其反向和解答2即给出全部四项等价性。

</div>

## 第一百七十章

<div data-mb-solution="ch170-ex01-answer" data-mb-for="ch170-ex01">

设 $\Pi g=\mu(g)1$。由 $P1=1$ 及 $\mu P=\mu$，$\Pi^2=\Pi$、$\Pi P=P\Pi=\Pi$。令 $P_0=P-\Pi$，则 $P_0\Pi=\Pi P_0=0$，$P_0^k=P^k-\Pi$ 对 $k\ge1$。第167章耦合给

$$
\|P_0^kg\|_\infty\le D_Q\operatorname{Lip}(g)\rho^k,\qquad
\operatorname{Lip}(P_0^kg)\le\operatorname{Lip}(g)\rho^k.
$$

故 $\|P_0^k\|\le (D_Q+1)\rho^k$ 于 $\mathcal B$。当 $|\zeta|>\rho$，级数 $\sum_{k\ge0}\zeta^{-k-1}P_0^k$ 在算子范数绝对收敛，乘 $\zeta-P_0$ 给 $I$，故是预解。由于常函数子空间与均值零子空间直和、两者均不变，$P$ 在前者上为恒等，在后者上为 $P_0$，从而

$$
(\zeta-P)^{-1}=(\zeta-1)^{-1}\Pi+
(\zeta-P_0)^{-1}(I-\Pi),\quad |\zeta|>\rho,\ \zeta\ne1.
$$

由此可知 $1$ 为孤立谱值，其余谱位于闭 $\rho$ 圆盘内。对围绕 $1$ 的小圆周积分，第一项给出 $\Pi$，第二项为解析函数的积分，故为零；相应谱投影秩一。

</div>

<div data-mb-solution="ch170-ex02-answer" data-mb-for="ch170-ex02">

$\|uv\|_{\mathcal B}\le\|u\|_{\mathcal B}\|v\|_{\mathcal B}$ 由乘积 Lipschitz 估计及一致范数估计得到，所以指数幂级数在算子乘子范数上整解析；与有界 $P$ 复合知 $P_z$ 整解析。选 $\rho<r<1$、$0<\epsilon<1-r$，原预解在两圆周和其外部有界闭补集上统一有界。对足够大 $|\zeta|$ 用算子范数界的 Neumann 级数，得到小扰动下同样的无谱保证。对剩余紧区域，$\|P_z-P\|\to0$，所以

$$
\zeta-P_z=[I-(P_z-P)(\zeta-P)^{-1}](\zeta-P)
$$

的括号项可由统一 Neumann 级数求逆。因此谱仍处于分离的两个盘内，圆周预解关于 $z$ 解析且一致有界。Riesz 投影 $\Pi_z=(2\pi i)^{-1}\int_{|\zeta-1|=\epsilon}(\zeta-P_z)^{-1}d\zeta$ 因此解析并趋 $\Pi$。当 $\|\Pi_z-\Pi\|<1$，任意 $v\in\operatorname{Ran}\Pi_z$ 若 $\Pi v=0$ 则 $\|v\|=\|(\Pi_z-\Pi)v\|<\|v\|$ 除非零；反向交换两投影亦成立，所以两像同维且秩一。取 $h_z=\Pi_z1/\mu(\Pi_z1)$，分母在零处为一，定义 $\lambda(z)=\mu(P_z h_z)$ 即解析本征值支。缩小邻域使 $|\lambda(z)|\ge r_1>r$。由 Riesz 投影和有界算子 Cauchy 函数演算，

$$
P_z^N-\lambda(z)^N\Pi_z
=\frac1{2\pi i}\int_{|\zeta|=r}\zeta^N(\zeta-P_z)^{-1}d\zeta ,
$$

圆周上的预解一致有界，故余项范数不超过某常数乘 $r^N$。

</div>

<div data-mb-solution="ch170-ex03-answer" data-mb-for="ch170-ex03">

由于每个逆像 $y$ 满足 $T(y)=x$，$P(g\,Uh)(x)=(Pg)(x)h(x)$；反复应用给 $P^N(g\,U^Nh)=(P^Ng)h$。设 $P_z^Ng=P^N(e^{zS_Nf}g)$，则

$$
P_z^{N+1}g=P(e^{zf}P^N(e^{zS_N f}g))
=P^{N+1}(e^{zU^N f}e^{zS_N f}g)
=P^{N+1}(e^{zS_{N+1} f}g).
$$

从 $N=1$ 归纳成立。取 $g=1$、用平衡概率不变性给 $\mu(P_z^N1)=\mu(e^{zS_N f})=M_N(z)$。解答2给 $M_N=\lambda^N A+O(r^N)$，其中 $A(z)=\mu(\Pi_z1)$、$A(0)=1$ 解析。缩小圆盘使 $|A|\ge1/2$、$|\lambda|\ge r_1>r$ 并都有规范化解析对数，故

$$
\log M_N(z)=N\log\lambda(z)+\log A(z)+O((r/r_1)^N)
$$

对充分大 $N$ 在小闭圆盘一致成立，误差为解析函数（由最后因子的近一对数）。在略小圆盘，用 Cauchy 导数不等式，任意固定阶误差导数至多 $j!$ 乘原上界除两圆盘间距的 $j$ 次方，仍为同一指数阶。由于零点处所有规范化对数为零，实小参数时这就是普通实指数矩的对数。

</div>

<div data-mb-solution="ch170-ex04-answer" data-mb-for="ch170-ex04">

有限轨道指数矩的一阶对数导数在零处为均值 $\mu(S_N f)=N\mu(f)=0$，二阶为 $\operatorname{Var}(S_N f)$。对解答3的展开在零点求导并除以 $N$，由第168章 $\operatorname{Var}(S_N f)/N\to\sigma^2$，得到 $\Lambda'(0)=0$、$\Lambda''(0)=\sigma^2$。于是 $\Lambda(z)=\sigma^2z^2/2+O(|z|^3)$。若 $\sigma^2>0$，解析性使 $\Lambda''$ 在小实区间保持正值，故局部严格凸。若 $\sigma^2=0$，第169章给有界点态余边界 $f=g\circ T-g$，所以 $S_N f=g\circ T^N-g$ 绝对值不超过 $2\|g\|_\infty$。对任意小实 $t$，$|\log M_N(t)|\le2|t|\|g\|_\infty$，除以 $N$ 趋零，故 $\Lambda(t)=0$；解析函数唯一性使 $\Lambda$ 在小复邻域恒零。所以这是真正的累积量退化而非仅二次项消失。

</div>

<div data-mb-solution="ch170-ex05-answer" data-mb-for="ch170-ex05">

定义 $d\mu_{N,t}=e^{tS_N f}d\mu/M_N(t)$，因为 $S_N f$ 有界，求导合法而

$$
(\log M_N)'(t)=\frac{\mu(S_Nf e^{tS_N f})}{M_N(t)}=\mathbb E_{N,t}S_N f,
$$

二阶导数为 $\mathbb E_{N,t}[(S_N f)^2]-(\mathbb E_{N,t}[S_N f])^2$。由解答3的解析导数估计，在任一固定较小实参数区间，均值等于 $N\Lambda'(t)+B'(t)+O(\vartheta^N)$、方差等于 $N\Lambda''(t)+B''(t)+O(\vartheta^N)$。其中参数区间紧，解析函数的导数有界。所以
均方误差 $\mathbb E_{N,t}[(S_N f/N-\Lambda'(t))^2]$ 等于方差除以 $N^2$ 与偏差平方之和，分别为 $O(1/N)$ 和 $O(1/N^2)$。因此在小参数区间上一致均方收敛。该倾斜概率随 $N$ 改变，一般不必为正向不变概率。

</div>

## 第一百七十一章

<div data-mb-solution="ch171-ex01-answer" data-mb-for="ch171-ex01">

令 $v_N=a_N^2$、$Y_N=S_N/(\sqrt N a_N)$、$t_N=\theta a_N/\sqrt N$。对固定 $\theta$ 有 $t_N\to0$，所以

$$
v_N^{-1}\log \mathbb E e^{v_N\theta Y_N}
=a_N^{-2}[N\Lambda(t_N)+B(t_N)+O(\vartheta^N)].
$$

代入 $\Lambda(t_N)=\sigma^2t_N^2/2+O(|t_N|^3)$，二次项为 $\sigma^2\theta^2/2$，三次误差绝对值不超过常数乘 $a_N/\sqrt N$，而 $B(t_N)$ 有界，除以 $a_N^2$ 趋零。故得到所述极限。对 $\sigma^2>0$，函数 $\theta x-\sigma^2\theta^2/2$ 的唯一最大点为 $\theta=x/\sigma^2$，代入得到 $I_{\rm mod}(x)=x^2/(2\sigma^2)$。任意固定 $\theta$ 对应真实参数 $t_N\to0$，所以不需知道全实轴的指数矩生成率。

</div>

<div data-mb-solution="ch171-ex02-answer" data-mb-for="ch171-ex02">

若 $|Y_N-x|\le\epsilon$，则 $e^{v_N\theta Y_N}\ge e^{v_N(\theta x-|\theta|\epsilon)}$。Markov 加解答1给

$$
\limsup_N v_N^{-1}\log\mathbb P(|Y_N-x|\le\epsilon)
\le-\theta x+|\theta|\epsilon+\sigma^2\theta^2/2.
$$

取 $\theta=x/\sigma^2$，上界为 $-I_{\rm mod}(x)+|x|\epsilon/\sigma^2$。紧集 $K$ 上每点选半径 $\epsilon_x$ 令第二项不超过预订 $\delta>0$，开邻域存在有限子覆盖。概率由这些闭邻域概率之和上界；有限个归一化对数的最大值控制其和，因 $\log m/v_N\to0$。由每个中心都属于 $K$，得到 $-\inf_K I_{\rm mod}+\delta$，令 $\delta\to0$。又 $\theta=1,-1$ 分别给两尾 $\limsup_N v_N^{-1}\log\mathbb P(|Y_N|>R)\le-R+\sigma^2/2$。对闭集 $F$，截断为紧集 $F\cap[-R,R]$ 与尾部，得到上界至多 $\max\{-\inf_F I_{\rm mod},-R+\sigma^2/2\}$，让 $R\to\infty$ 即得闭集上界；空集概率零单独处理。

</div>

<div data-mb-solution="ch171-ex03-answer" data-mb-for="ch171-ex03">

给 $x$，设 $\theta=x/\sigma^2$, $t_N=\theta a_N/\sqrt N$，采用 $d\mu_{N,t_N}=e^{t_NS_N}d\mu/M_N(t_N)$。上一章的参数一致导数估计给

$$
\mathbb E_{N,t_N}Y_N
=\frac{N\Lambda'(t_N)+O(1)}{\sqrt N a_N}
=\sigma^2\theta+O(a_N/\sqrt N)+o(1)\to x,
$$

以及 $\operatorname{Var}_{N,t_N}Y_N=[N\Lambda''(t_N)+O(1)]/(Na_N^2)=O(a_N^{-2})\to0$。故任意固定 $\epsilon>0$ 的事件 $A_\epsilon=\{|Y_N-x|<\epsilon\}$ 在倾斜测度下概率趋一。恢复原概率给

$$
\mathbb P(A_\epsilon)=M_N(t_N)
\mathbb E_{N,t_N}[1_{A_\epsilon}e^{-v_N\theta Y_N}]
\ge M_N(t_N)e^{-v_N(\theta x+|\theta|\epsilon)}
\mu_{N,t_N}(A_\epsilon).
$$

于是归一化对数下极限 $\ge-I_{\rm mod}(x)-|\theta|\epsilon$。若 $G$ 开且 $x\in G$，取足够小 $\epsilon$ 使 $A_\epsilon$ 包含于 $\{Y_N\in G\}$；令 $\epsilon\downarrow0$，再遍历 $x\in G$ 得下界 $-\inf_G I_{\rm mod}$。若 $\sigma^2=0$，第169章给 $S_N=g\circ T^N-g$ 一致有界，所以 $Y_N$ 一致趋零。速率 $I(0)=0$、$I(x)=+\infty$ 对 $x\ne0$：闭集不含零时概率最终为零、含零时对数上界至多零；开集含零时概率最终为一、不含零时所要求下界为 $-\infty$。故退化情形也得相应原理。

</div>

<div data-mb-solution="ch171-ex04-answer" data-mb-for="ch171-ex04">

当 $\sigma^2>0$，$\Lambda''(0)>0$，取小区间使 $\Lambda''>0$。于是 $\Lambda'$ 严格递增，实解析逆函数 $t(x)$ 在其开像 $J$ 中定义。由 $x=\Lambda'(t(x))$，对 $I_{\rm loc}(x)=t(x)x-\Lambda(t(x))$ 求导给 $I_{\rm loc}'(x)=t(x)$，再求导得 $I_{\rm loc}''(x)=1/\Lambda''(t(x))>0$。在零点 $t(0)=0$、$I_{\rm loc}(0)=I_{\rm loc}'(0)=0$、$I_{\rm loc}''(0)=1/\sigma^2$，由解析 Taylor 展开得到二次首项。对 $A_N=S_N/N$，用 $t=t(x)$ 作 Markov 得

$$
\limsup_N N^{-1}\log\mathbb P(|A_N-x|\le\epsilon)
\le\Lambda(t)-tx+|t|\epsilon=-I_{\rm loc}(x)+|t|\epsilon.
$$

采用同一参数 $t$ 的倾斜分布，由上一章均值及方差估计知 $A_N\to x$ 于均方，故事件 $|A_N-x|<\epsilon$ 的倾斜概率趋于一。按解答3的换元方法（速度改为 $N$），得到下界 $-I_{\rm loc}(x)-|t|\epsilon$。由于开邻域包含于相应闭邻域，其归一化对数概率的上、下极限均受上述两界控制；令 $\epsilon\downarrow0$ 即得精确局部速率。

</div>

<div data-mb-solution="ch171-ex05-answer" data-mb-for="ch171-ex05">

若 $x>0$ 属于 $J$，则 $t(x)>0$（因 $\Lambda'$ 严格递增且 $\Lambda'(0)=0$），对 $A_N\ge x$ 用该倾斜参数的 Markov 估计得到归一化对数上极限 $\le\Lambda(t(x))-t(x)x=-I_{\rm loc}(x)$。取任意 $x'>x$ 仍在 $J$，足够小 $\epsilon>0$ 使 $|A_N-x'|<\epsilon$ 包含于 $A_N\ge x$。由解答4下界，原事件的归一化对数下极限 $\ge-I_{\rm loc}(x')-|t(x')|\epsilon$。先令 $\epsilon\downarrow0$ 再令 $x'\downarrow x$，解析速率连续性给 $-I_{\rm loc}(x)$。若 $x<0$ 属于 $J$，则 $t(x)<0$，对 $A_N\le x$ 仍有 $e^{Nt(x)A_N}\ge e^{Nt(x)x}$，上界相同；下界改取 $x'<x$ 并令它从下趋于 $x$。所以两侧均得到精确单侧对数极限。当前解析主谱支和导数估计只在小参数区间验证，$\Lambda'$ 只覆盖其像 $J$。对 $J$ 外偏差需要更大参数或不同方法的控制，不能仅凭局部凸性和局部逆函数推断全范围大偏差原理。

</div>


## 第一百七十二章

<div data-mb-solution="ch172-ex01-answer" data-mb-for="ch172-ex01">

$\mathcal C_K$ 由非负、线性积分等式及一族线性不等式构成，故闭凸且含1。对 $h$ 的点对不等式分别积分另一个变量，得 $e^{-KD_Q}\le h(x)\le e^{KD_Q}$；又 $|h(x)-h(y)|\le e^{KD_Q}(e^{Kd_Q(x,y)}-1)\le Ke^{2KD_Q}d_Q(x,y)$。所以它一致有界且等度连续，Arzelà–Ascoli 加闭性给紧性。按配对逆像，任意点对下 $\mathcal L_t h$ 的比值不超过 $e^{(|t|L_f+K)\rho d_Q(x,y)}=e^{K d_Q(x,y)}$。归一化除以正数 $\mu(\mathcal L_t h)$ 保持这一比值和正性，并将积分调为1；分母至少 $e^{-|t|\|f\|_\infty-KD_Q}$，故归一化在此集合上连续。由 Schauder 不动点定理给 $h_t$，令 $\lambda_t=\mu(\mathcal L_t h_t)>0$，即所需本征式。对数比值不等式直接给 $\operatorname{Lip}(\log h_t)\le K$。若 $K=0$，紧集合只含1，结论也成立。注意归一化积分条件使该集合为函数锥中的紧凸截面，非整个锥。

</div>

<div data-mb-solution="ch172-ex02-answer" data-mb-for="ch172-ex02">

对配对 $x_i,y_i$，由 $\log w_i(x)=tf(x_i)+\log h_t(x_i)-\log h_t(x)-\log(m\lambda_t)$，对数差模至多 $(|t|L_f+K)\rho d_Q(x,y)+K d_Q(x,y)=2K d_Q(x,y)$。这样公共索引质量 $\sum_i\min(w_i(x),w_i(y))\ge e^{-2Kd_Q(x,y)}$，将公共质量耦合到同索引，若记 $q_i=\min\{w_i(x),w_i(y)\}$，$r=1-\sum_iq_i>0$，则剩余质量取外积 $(w_i(x)-q_i)(w_j(y)-q_j)/r$，其行和及列和恰为相应剩余质量；若 $r=0$ 则仅保留同索引质量。全匹配前 $j$ 步时，当前距离不超过 $\rho^j d$。有限树中递归条件概率得到

$$
\mathbb P(A_n)\ge\prod_{j=0}^{n-1}e^{-2K\rho^j d}\ge e^{-2Kd/(1-\rho)}=e^{-Bd}.
$$

故失败概率 $\le1-e^{-Bd}\le Bd$；由于 $d\le D_Q$，成功概率至少为 $a_0=e^{-BD_Q}$，故失败概率亦不超过 $1-a_0$。构造只涉及固定初始点对的有限逆像树，因此不需要全局逆支的参数化。

</div>

<div data-mb-solution="ch172-ex03-answer" data-mb-for="ch172-ex03">

对成功匹配路径，末端函数差模 $\le\rho^n d\,\operatorname{Lip}g$；失败时至多 $\operatorname{osc}g$。取期望，用解答2的两种失败界分别得到 $\operatorname{Lip}(M_t^ng)\le\rho^n\operatorname{Lip}g+B\operatorname{osc}g$ 与 $\operatorname{osc}(M_t^ng)\le D_Q\rho^n\operatorname{Lip}g+(1-a_0)\operatorname{osc}g$，复值函数也由模的三角不等式成立。设 $J=\operatorname{osc}+\tau\operatorname{Lip}$，选 $\tau>0$ 使 $\tau B\le a_0/2$，以及 $n_0$ 使 $\rho^{n_0}(D_Q+\tau)\le(1-a_0/2)\tau$。相加得到 $J(M_t^{n_0}g)\le(1-a_0/2)J(g)$。块迭代 $q$ 次并控制余数 $r<n_0$（两原不等式给统一有限常数），得 $J(M_t^ng)\le C\kappa^nJ(g)$，其中可取 $\kappa=(1-a_0/2)^{1/n_0}$ 且将余数影响纳入常数。

</div>

<div data-mb-solution="ch172-ex04-answer" data-mb-for="ch172-ex04">

任取初始概率 $\nu_0$，构造 $N^{-1}\sum_{j<N}(M_t^*)^j\nu_0$。紧空间上概率弱相对紧，任一极限对连续 $g$ 满足不变性，因为与 $M_t^*$ 作用后的差在测试 $g$ 上只有首尾两项除以 $N$，趋0，而 $M_tg$ 连续。若两个不变概率存在，对任意 Lipschitz $g$ 其积分差等于对 $M_t^ng$ 的积分差，模不超过振幅，解答3使之趋0，故相等。Lipschitz 函数一致稠密于连续函数：实连续函数可用 $\inf_y[g(y)+L d_Q(x,y)]$ 的 $L$-Lipschitz 近似，利用一致连续性令 $L\to\infty$ 验证一致收敛；复函数分别处理实虚部。于是概率唯一。

若开集 $O$ 非空，取非负 Lipschitz 函数 $g$，其支撑包含于该开集且在某非空子球上为正。由第164章逆像格网的一致等分布，充分高阶时每个目标均存在逆像位于该正值区域。所有转移权重严格正，故 $M_t^ng>0$ 处处成立；连续性和紧致性保证最小值为正。由不变性，$\nu_t(g)=\nu_t(M_t^ng)>0$，故任一非空开集的概率为正。逆像关系 $M_t(g\circ T)=g$ 经积分及不变性给出 $\nu_t(g\circ T)=\nu_t(g)$，即正向不变性。

</div>

<div data-mb-solution="ch172-ex05-answer" data-mb-for="ch172-ex05">

令 $\Pi^M g=\nu_t(g)1$，则 $M_t\Pi^M=\Pi^MM_t=\Pi^M$。由不变性，

$$
\|M_t^ng-\nu_t(g)\|_\infty\le\operatorname{osc}(M_t^ng).
$$

Lipschitz 半范数不受减常数影响，解答3遂给 $\|M_t^n-\Pi^M\|_{\mathcal B\to\mathcal B}\le C\kappa^n$。在均值为零的闭不变子空间内，对 $|\zeta|>\kappa$ 的预解由 $\sum_{n\ge0}\zeta^{-n-1}M_t^n$ 在该子空间范数上绝对收敛获得；常数空间唯一谱值为1，故它是孤立简单谱值、投影 $\Pi^M$。乘法 $H_t:g\mapsto h_tg$ 在 $\mathcal B$ 上有界可逆，因为 $h_t$ 正且 Lipschitz、有正下界。由 $\mathcal L_t=\lambda_t H_tM_tH_t^{-1}$，主谱值 $\lambda_t$、其余谱模 $\le\kappa\lambda_t$、主投影 $H_t\Pi^M H_t^{-1}$ 恰为 $g\mapsto h_t\nu_t(g/h_t)$，剩余幂的算子范数至多 $\|H_t\|\|H_t^{-1}\|C(\lambda_t\kappa)^n$。

</div>

## 第一百七十三章

<div data-mb-solution="ch173-ex01-answer" data-mb-for="ch173-ex01">

对任意实 $t$，上一章给 $\lambda_t^{-N}\mathcal L_t^N\to\Pi_t$ 在 Lipschitz 算子范数下几何收敛，$\mu(\Pi_t1)=\nu_t(1/h_t)>0$，故 $N^{-1}\log\mu(\mathcal L_t^N1)\to\log\lambda_t$。固定 $t_0$，因为 $z\mapsto\mathcal L_z$ 整解析且在 $t_0$ 主谱点简单孤立，可照第170章用预解的 Neumann 摄动、两个分离圆周的 Riesz 投影构造解析主值和投影。对实参数，算子和围绕实谱点的对称 Riesz 投影与复共轭交换。投影 $h_{t_0}$ 并按 $\mu$ 归一化，得到实本征向量，它在一致范数中接近具有正下界的 $h_{t_0}$，故仍严格正；将它除以对应归一化 Markov 核正本征函数，最大最小值比较强制两个正本征值相同，因而各实邻域的对数谱分支拼接为 $\Lambda(t)$。局部谱分解给 $Z_N(z)=\lambda(z)^N[A(z)+O(\vartheta^N)]$、$A(t_0)=\mu(\Pi_{t_0}1)>0$，缩小邻域后取对数得到 $N\log\lambda(z)+\log A(z)+O(\vartheta^N)$；在更小邻域由 Cauchy 估计控制导数。原有限轨道倾斜的均值和方差分别是 $\log Z_N(t)$ 的一、二阶导数，故为 $N\Lambda'(t)+O(1)$、$N\Lambda''(t)+O(1)$。

</div>

<div data-mb-solution="ch173-ex02-answer" data-mb-for="ch173-ex02">

由 $M_tg=(\lambda_t h_t)^{-1}\mathcal L_t(h_tg)$，

$$
M_{t,s}g=M_t(e^{sf}g)=(\lambda_t h_t)^{-1}\mathcal L_{t+s}(h_tg).
$$

逆像乘积恒等式 $M_t(g\,U v)=(M_tg)v$ 给迭代 $M_{t,s}^Ng=M_t^N(e^{sS_N f}g)$。用 $\nu_t M_t=\nu_t$ 积分，得到平稳指数矩 $\nu_t(e^{sS_N f})=\nu_t(M_{t,s}^N1)$。谱相似变换使主值在 $s$ 小时为 $\lambda(t+s)/\lambda_t$；在0处主投影保持1，故积分前系数为1，局部解析谱分解给

$$
\log\nu_t(e^{sS_N f})=N[\Lambda(t+s)-\Lambda(t)]+O(1),
$$

且余项一、二阶导数有界。由于 $\nu_t$ 正向 $T$ 不变，$\nu_t(S_N f)=N\nu_t(f)$，一阶导数除以 $N$ 取极限得到 $\nu_t(f)=\Lambda'(t)$；二阶导数是 $\operatorname{Var}_{\nu_t}(S_N f)$，同样除以 $N$ 后趋 $\Lambda''(t)$。

</div>

<div data-mb-solution="ch173-ex03-answer" data-mb-for="ch173-ex03">

$f_t=f-\nu_t(f)$ 为中心化。$M_t$ 的 Lipschitz 谱隙给 $G_t=\sum_{j\ge1}M_t^j f_t$ 绝对收敛。设 $d=f_t+G_t-G_t\circ T$，由 $M_t G_t=G_t-M_tf_t$ 及 $M_t(G_t\circ T)=G_t$，有 $M_td=0$；因此 $\nu_t(d)=0$。不同时间的积利用转移和不变性，$i<j$ 时 $\nu_t[(d\circ T^i)(d\circ T^j)]=\nu_t[(M_t^{j-i}d)d]=0$。故 $\|S_N d\|_{L^2(\nu_t)}^2=N\nu_t(d^2)$。又 $S_N f_t=S_N d-G_t+G_t\circ T^N$，首尾项和的 $L^2$ 范数至多为 $2\|G_t\|_\infty$，由 Cauchy–Schwarz，平方范数差不超过 $4\|G_t\|_\infty\sqrt{N\nu_t(d^2)}+4\|G_t\|_\infty^2$，除以 $N$ 后趋于零，得到 $\Lambda''(t)=\nu_t(d^2)$。

如果为0，则 $d=0$ 在 $\nu_t$ 几乎处处。$d$ 连续且 $\nu_t$ 完整支持，若某点非零则有非空开邻域上 $|d|$ 有正下界，该邻域测度正，矛盾，因此点态等于0。于是 $f-\nu_t(f)=G_t\circ T-G_t$，在 $\mu$ 下用中心化及不变性得 $\nu_t(f)=0$，原 $f$ 为 Lipschitz 余边界。反之有界余边界使全部 $S_N f$ 统一有界，压力对每个实参数为0。如果去掉完整支持，只能从方差为0知道在 $\nu_t$ 的支持上满足余边界，不足以直接在另外的 $\mu$ 下使用同一关系。

</div>

<div data-mb-solution="ch173-ex04-answer" data-mb-for="ch173-ex04">

候选 $I$ 是连续仿射函数的上确界，因此凸、下半连续且由参数0给非负。设 $F=\|f\|_\infty$，则 $Z_N(t)\le e^{N|t|F}$，所以 $|x|>F$ 时 $I(x)=+\infty$，且下水平集紧。对闭集 $H$，只需覆盖紧集 $H_0=H\cap[-F,F]$，空集概率为0。取任意有限 $M<\inf_{H_0}I$，每点 $x$ 可选有限实参数 $t_x$ 满足 $t_x x-\Lambda(t_x)>M$；再选半径 $\epsilon>0$ 使减去 $|t_x|\epsilon$ 后仍大于 $M$。若 $A_N$ 落该邻域，$t_x A_N\ge t_x x-|t_x|\epsilon$，由指数 Markov 上界 $Z_N(t_x)e^{-N(t_x x-|t_x|\epsilon)}$。其速度 $N$ 的归一化对数上界小于 $-M$。有限子覆盖与概率并集界推出 $\limsup N^{-1}\log\mathbb P(A_N\in H_0)\le-M$。若下确界有限，取 $M$ 趋近；若为无穷则取 $M\to+\infty$。在支撑外 $I=+\infty$，所以所得不等式正是全部 $H$ 所需闭集上界。

</div>

<div data-mb-solution="ch173-ex05-answer" data-mb-for="ch173-ex05">

非退化情形中 $\Lambda'$ 由严格曲率严格递增，且 $\Lambda'(0)=0$、$\Lambda'$ 有界，故有限端点 $\alpha<0<\omega$。任意内部 $x$ 有唯一 $t$ 满足 $\Lambda'(t)=x$，凸性给 $I(x)=tx-\Lambda(t)$。由解答1，有限轨道倾斜下 $\mathbb E A_N\to x$、$\operatorname{Var}(A_N)=O(1/N)\to0$，故 $|A_N-x|<\epsilon$ 的倾斜概率趋1。恢复原概率得下界 $Z_N(t)e^{-N(tx+|t|\epsilon)}$ 乘上述倾斜概率；于是速度归一化的下极限 $\ge-I(x)-|t|\epsilon$，对任何含 $x$ 的开集，让 $\epsilon\downarrow0$ 得下界 $-I(x)$。

由于 $t^{-1}\Lambda(t)$ 是 $\Lambda'$ 在从0到 $t$ 之间的平均，其在正负无穷分别趋 $\omega,\alpha$，所以区间之外 $I=+\infty$。如果端点 $I(\alpha)$ 有限，取内部点 $x_0$，$x_\epsilon=(1-\epsilon)\alpha+\epsilon x_0$，凸性给 $\limsup I(x_\epsilon)\le I(\alpha)$，下半连续性给 $\liminf I(x_\epsilon)\ge I(\alpha)$，右端点同理。故任何开集的有限速率点可由内部点直接取得或在该开集内逼近速率；内部点下界就足以给 $-\inf_G I$。若开集中没有有限速率点，目标下界 $-\infty$ 自动成立。余边界情形中 $S_N f$ 一致有界，$A_N$ 几乎处处甚至一致趋0；$\Lambda\equiv0$ 的 Legendre 速率只在0取0、其余为无穷，对含0的开集概率最终1，对不含0的闭集概率最终0，其他开闭情况的相应界显然，故同样有大偏差原理。

</div>

## 第一百七十四章

<div data-mb-solution="ch174-ex01-answer" data-mb-for="ch174-ex01">

归纳用 $M_t(g\cdot(v\circ T))=(M_tg)v$ 得 $V_u^ng=M_t^n(e^{iuS_nf}g)$。所以 $\|V_u^n g\|_\infty\le\|g\|_\infty$。对两起点距离 $d$，第172章耦合全成功事件满足失败概率 $\le Bd$，成功时各逆向第 $j$ 点距离 $\le\rho^j d$。因此成功时两个 $S_nf$ 的差模 $\le L_f\rho d/(1-\rho)$，终点函数差模 $\le\rho^n d\operatorname{Lip}g$。用 $|e^{iu a}-e^{iu b}|\le |u||a-b|$ 分离相位和函数差，失败时粗界为 $2\|g\|_\infty$。取耦合期望再除以 $d$ 得

$$
\operatorname{Lip}(V_u^ng)\le\rho^n\operatorname{Lip}g+
(2B+|u|L_f\rho/(1-\rho))\|g\|_\infty.
$$

结合一致范数估计，所有幂在 $\mathcal B$ 上的算子范数具有统一有限上界。由谱半径公式得 $r(V_u)=\lim_n\|V_u^n\|_{\mathcal B}^{1/n}\le1$。

</div>

<div data-mb-solution="ch174-ex02-answer" data-mb-for="ch174-ex02">

若 $r(V_u)=1$，谱非空紧，取模为1的谱点 $\zeta$。$\zeta_j=(1+j^{-1})\zeta$ 在谱外；若其预解范数小于 $|\zeta_j-\zeta|^{-1}$，Neumann 级数给 $\zeta I-V_u$ 可逆，矛盾。所以预解范数至少为 $j$。选单位向量使预解像范数至少为预解范数的一半，再归一化得到 $\|g_j\|_{\mathcal B}=1$、$\|(V_u-\zeta I)g_j\|_{\mathcal B}\to0$。固定 $n$ 时因子分解给 $\|V_u^n g_j-\zeta^ng_j\|_{\mathcal B}\to0$。由 Arzelà–Ascoli 抽一致收敛子列，极限 $g$ 仍 Lipschitz。若 $g=0$，取固定 $n$ 使 $\rho^n<1/2$，由上一解的估计知

$$
(1-\rho^n)\operatorname{Lip}g_j\le C_u\|g_j\|_\infty+o(1)\to0,
$$

因此 $\|g_j\|_{\mathcal B}\to0$，矛盾。由一致范数下 $V_u$ 的有界性，将近似本征式取极限，得到非零函数 $g$ 满足 $V_ug=\zeta g$。这证明单位圆上存在相应 Lipschitz 本征函数，而无需假定整个算子紧。

</div>

<div data-mb-solution="ch174-ex03-answer" data-mb-for="ch174-ex03">

令 $M=\|g\|_\infty>0$，取最大点 $x$。本征式和正权概率平均给

$$
M=|\zeta g(x)|\le\sum_{Ty=x} w(y|x)|g(y)|\le M.
$$

和按计重逆像理解，每一权项正，故每个逆像都有 $|g(y)|=M$；递归到所有高阶逆像，借其稠密性及连续性得到 $|g|\equiv M$。再令 $\gamma=g/M$，则单位圆值 $e^{iuf(y)}\gamma(y)$ 的正权平均等于单位圆值 $\zeta\gamma(x)$。若有任何项不同，投影到平均方向实部严格小于1，从而平均模不可能为1。因此每个逆像项都等于平均，正是 $e^{iu f(y)}\gamma(y)=\zeta\gamma(Ty)$。逆向将该式在 $Ty=x$ 的所有项加权求和，则 $V_u\gamma(x)=\zeta\gamma(x)$，由解答1谱半径即1。此等价证明不需预先要求 $\gamma$ 具有实连续对数。不过本章球面单连通，$\gamma=e^{ia}$ 有连续实提升；由一致连续性和近点处的弦长比较（远点由有界性控制），$a$ Lipschitz。若 $u\ne0$，写 $\zeta=e^{ib}$ 后，连续函数 $uf+a-a\circ T-b$ 取值于 $2\pi\mathbb Z$，故在连通球面上恒定；在原不变概率下积分消去常数，得到 $f-\mu(f)=(a/u)\circ T-a/u$。反向实余边界给所有频率的乘法关系。这个实相位强化使用了球面的拓扑性质。

</div>

<div data-mb-solution="ch174-ex04-answer" data-mb-for="ch174-ex04">

对 $T^n p=p$ 的周期点，沿轨道连乘 $e^{iuf(T^j p)}\gamma(T^jp)=\zeta\gamma(T^{j+1}p)$，单位模非零因子相消，得 $e^{iuS_nf(p)}=\zeta^n$。设 $d_j=S_nf(p_j)-S_nf(p_0)\ne0$，$j=1,2$，则 $ud_j=2\pi k_j$。若 $u\ne0$，两整数 $k_1,k_2$ 均非零，故 $d_1/d_2=k_1/k_2\in\mathbb Q$。若实际比值无理，则矛盾，结合解答2–3排除全部非零频率的单位圆谱。构造例子：倍乘环面周期点数随返回时刻无界，商后仍有无界多个周期点，从而有三个互异有限周期轨道 $O_j$。取足够小的统一半径 $a>0$ 使它们的 $a$-邻域两两不交。用 $\phi_j(y)=\max(0,1-\operatorname{dist}(y,O_j)/a)$，令 $f_0=\phi_1+\sqrt2\phi_2$，则三条轨道上的观测值为 $0,1,\sqrt2$。若 $n$ 为三个周期的公倍数，两个差值是 $n,n\sqrt2$，比值无理。减去 $\mu(f_0)$ 后仍有同一差值，得中心化观测。

</div>

<div data-mb-solution="ch174-ex05-answer" data-mb-for="ch174-ex05">

在紧频率集 $K_0$ 上每点谱半径小于1，故对各点 $u_i$ 可找到正整数 $n_i$，使 $\|V_{u_i}^{n_i}\|<1/2$。乘法映射在 Lipschitz Banach 代数中连续，指数函数幂级数在有界参数上一致收敛于该范数，因此 $u\mapsto V_u$ 算子范数连续。相应邻域的同一 $n_i$ 阶幂满足 $\|V_u^{n_i}\|\le1/2$。紧性给有限子覆盖，设最长块 $m_0=\max n_i$。对于任意 $u\in K_0$ 选覆盖它的邻域，写 $n=qn_i+r$，$0\le r<n_i$。余数幂一致有界于 $C_0$（由解答1，且 $u$ 有界），所以

$$
\|V_u^n\|\le C_0 2^{-q}\le 2C_0 (2^{-1/m_0})^n.
$$

此处利用了 $q\ge n/m_0-1$，因此无需要求各邻域的原始块长相同。统一估计限于紧频率集。

</div>

## 第一百七十五章

<div data-mb-solution="ch175-ex01-answer" data-mb-for="ch175-ex01">

若 $\Lambda''(t)=0$，第173章的全实零方差判据给 $f=G\circ T-G$，$G$ 实 Lipschitz，于是任意非零 $u$ 的 $\gamma=e^{iuG}$ 满足上一章乘法余边界，矛盾。倾斜定义直接给

$$
\chi_n(u)=e^{-iunm}Z_n(t+iu)/Z_n(t).
$$

由局部谱分离，$Z_n(t+iu)=e^{n\Lambda(t+iu)}C(t+iu)+O(r^n)$，$r<e^{\Lambda(t)}$；$C(t)=C_t>0$。复 Taylor 展开给指数差 $-\sigma^2u^2/2+O(|u|^3)$ 的实部至多 $-c u^2$（充分小频率）。除以分母的主阶并控制其相对几何误差，得 $|\chi_n(u)|\le C(e^{-cnu^2}+\theta^n)$。在 $u=v/\sqrt n$ 时系数趋1，指数趋 $-\sigma^2 v^2/2$，得到逐点高斯极限。远离零的有界闭频带内，上章统一幂衰减适用于 $V_u$；用 $Z_n(t+iu)=\lambda_t^n\mu(h_t V_u^n(1/h_t))$ 与 $Z_n(t)\sim C_t\lambda_t^n$，得 $|\chi_n(u)|\le C_M\theta_M^n$，常数与带内频率无关。

</div>

<div data-mb-solution="ch175-ex02-answer" data-mb-for="ch175-ex02">

傅里叶反演并取期望得到 $\sqrt n(2\pi)^{-1}\int_{-M}^{M}\widehat\phi(u)e^{-iub}\chi_n(u)\,du$。对 $\eta\le |u|\le M$，其模由 $\sqrt n C_M\theta_M^n\|\widehat\phi\|_1/(2\pi)\to0$ 控制。近零部分取 $v=u\sqrt n$，解答1的几何误差项积分至多 $C\sqrt n\,\theta^n\|\widehat\phi\|_\infty$，而主项由可积的 $C\|\widehat\phi\|_\infty e^{-cv^2}$ 控制且逐点趋 $\widehat\phi(0)e^{-\sigma^2v^2/2}$。支配收敛给该主项（域外补零）的 $L^1(dv)$ 收敛。乘上 $e^{-ivb/\sqrt n}$ 不改变 $L^1$ 误差范数，这就是平移一致性的来源。用高斯变换公式

$$
\frac1{2\pi}\int e^{-ivb/\sqrt n}e^{-\sigma^2v^2/2}\,dv=g_\sigma(b/\sqrt n)
$$

再用 $\widehat\phi(0)=\int\phi$，即得对全部平移参数一致的局部极限定理。

</div>

<div data-mb-solution="ch175-ex03-answer" data-mb-for="ch175-ex03">

$\phi_0=(\sin y/y)^2$ 有紧支撑三角形傅里叶变换：以所用约定，$1_{[-1,1]}$ 的逆变换为 $\sin y/(\pi y)$，取其平方即两个区间指标卷积乘相应常数。因此 $\widehat\phi_0(u)=\frac{\pi}{2}(2-|u|)_+$，$\int\phi_0=\pi$。$\phi_0$ 在 $[-1,1]$ 上有严格正下界，应用解答2于平移 $b+1/2$，便有 $\sup_b\sqrt n\,\mu_{n,t}(Y_n\in[b,b+1])\le C$（有限小样本扩大 $C$）。令 $K_R=R\phi_0(R\cdot)/\pi$，$\phi_R=K_R*\phi$，则它可用解答2且 $\int\phi_R=\int\phi$。由连续紧支撑 $\phi$ 的一致连续性和核的质量集中，$\phi_R\to\phi$ 一致。若支撑于 $[-L,L]$，则 $|y|>L+1$ 时 $|\phi_R(y)|\le\|\phi\|_1/[\pi R(|y|-L)^2]$。于是有限近区间的上确界误差趋0，远区间的误差上确界和由 $O(1/R)$ 控制，故

$$
\sum_{j\in\mathbb Z}\sup_{[j,j+1]}|\phi_R-\phi|\to0.
$$

由单位区间概率界，$\sqrt n\,\mathbb E_{n,t}|\phi_R(Y_n-b)-\phi(Y_n-b)|$ 不超过 $C$ 乘上述级数，且对 $b,n$ 一致。先固定 $R$ 令 $n\to\infty$，再令 $R\to\infty$，即得连续紧支撑测试函数的局部极限定理。

</div>

<div data-mb-solution="ch175-ex04-answer" data-mb-for="ch175-ex04">

对于区间 $[0,\ell]$，下方用在端点为零、在内部除两段短斜坡外为1的非负连续函数；上方用覆盖全闭区间为1并在两端外接短斜坡的连续函数。它们也夹住两端任意开放或闭合版本，且可使积分分别处于 $[\ell-\delta,\ell]$ 与 $[\ell,\ell+\delta]$。应用解答3结论，于任意 $b$ 的上下估计与目标 $\ell g_\sigma(b/\sqrt n)$ 的差不超过 $\delta\|g_\sigma\|_\infty+o(1)$，其中 $o(1)$ 对 $b$ 一致。令 $\delta\to0$ 得统一区间极限。对于任何固定 $\ell>0$，单点概率由所在闭区间概率控制，于是

$$
\limsup_n\sqrt n\sup_b\mu_{n,t}(Y_n=b)\le
\ell\|g_\sigma\|_\infty.
$$

令 $\ell\downarrow0$，知最大原子质量为 $o(n^{-1/2})$。证明不要求单次观测的分布具有密度。

</div>

<div data-mb-solution="ch175-ex05-answer" data-mb-for="ch175-ex05">

取 $0<x<\omega$ 及 $\Lambda'(t)=x$，则 $t>0$，$I(x)=tx-\Lambda(t)$。原概率倾斜恒等式为 $Z_n(t)e^{-tnx}\mathbb E_{n,t}[e^{-tY_n}1_{Y_n\ge0}]$。对任意固定 $R>0$，有限分割 $[0,R)$ 并以上下阶梯函数夹住 $e^{-ty}$。每个固定半开区间的 $\sqrt n$ 倍概率趋宽度乘 $g_\sigma(0)$；再缩小分割宽度，两个 Riemann 和趋于同一积分，故截断期望乘 $\sqrt n$ 趋 $g_\sigma(0)\int_0^R e^{-ty}\,dy$。尾部切成 $[R+j,R+j+1)$，由解答3单位区间界，归一化尾期望 $\le C e^{-tR}/(1-e^{-t})$。让 $R\to\infty$ 得完整归一化期望极限 $g_\sigma(0)/t$。结合 $Z_n(t)\sim C_t e^{n\Lambda(t)}$ 得

$$
\mu(S_nf/n\ge x)\sim \frac{C_t}{t\sqrt{2\pi n\Lambda''(t)}}e^{-nI(x)}.
$$

对 $x<0$ 在内部斜率区间，令观测变为 $-f$，其压力为 $\Lambda(-s)$，倾斜参数 $s=-t>0$、投影系数仍为 $C_t$，方差为 $\Lambda''(t)$，速率于 $-x$ 等于原 $I(x)$。所以左尾公式的分母为 $|t|$。解答4排除原子在归一化极限中的贡献，从而更换严格和非严格不等号不改变前因子。公式只用于固定非零内斜率和非格点观测，不能从这一计算直接推断端点或格点修正。

</div>

## 第一百七十六章

<div data-mb-solution="ch176-ex01-answer" data-mb-for="ch176-ex01">

复 Lipschitz 空间以一致范数加 Lipschitz 半范数作范数，乘法满足连续双线性估计 $\|gh\|_{\mathcal B}\le\|g\|_{\mathcal B}\|h\|_{\mathcal B}$。故 $e^{z^Tf}$ 幂级数在每个紧复参数域中绝对一致收敛于该代数范数，得到多变量整解析映射。$P$ 有界，乘法作用也连续，故 $\mathcal L_z=P(e^{z^Tf}\cdot)$ 多变量解析。由转移恒等式 $P(g(v\circ T))=(Pg)v$，归纳 $\mathcal L_z^Ng=P^N(e^{z^TS_Nf}g)$，对 $\mu$ 积分且取 $g=1$ 得指数矩式。对实 $t$，$t^Tf$ 是实 Lipschitz 势，第172章关于任意实权重的正函数锥论证直接适用于它（也可固定标量参数1并令观测为 $t^Tf$）。由此每个实向量参数都有正本征函数、简单正主谱值和归一化核的严格谱隙。

</div>

<div data-mb-solution="ch176-ex02-answer" data-mb-for="ch176-ex02">

固定 $t_0$，在围绕 $\lambda_{t_0}$ 及余谱分离的紧圆上利用算子值 Neumann 级数，得到局部解析谱投影及主本征值。秩1在小扰动下保持，正实参数处主值与正加权转移算子的唯一正主值相符。余谱幂统一指数界及 $C(z)=\mu(\Pi_z1)$ 在实点非零给

$$
\log Z_N(z)=N\log\lambda(z)+\log C(z)+O(\theta^N)
$$

在较小多圆盘成立。逐坐标 Cauchy 估计允许对误差作固定阶混合偏导。于是有限倾斜概率下，一阶偏导数为 $\mathbb E_{N,t}(S_N f)_i$，二阶为 $\operatorname{Cov}_{N,t}((S_N f)_i,(S_N f)_j)$，得到 $N\nabla\Lambda(t)+O(1)$、$N H_t+O(1)$。对 $\nu_t$，由相似变换 $M_t(e^{w^Tf}\cdot)=\lambda_t^{-1}h_t^{-1}\mathcal L_{t+w}h_t$，结合转移乘积恒等式及 $\nu_t M_t=\nu_t$，得 $\log\nu_t(e^{w^T S_Nf})=N[\Lambda(t+w)-\Lambda(t)]+O(1)$，其中一阶和二阶余导数有界。平稳性给 $\nu_t(S_N f)=N\nu_t(f)$，取导数知 $\nabla\Lambda(t)=\nu_t(f)$，$N^{-1}\operatorname{Cov}_{\nu_t}(S_Nf)\to H_t$。

</div>

<div data-mb-solution="ch176-ex03-answer" data-mb-for="ch176-ex03">

设 $m_t=\nu_t(f)$，$f_t=f-m_t$。谱隙在去常数 Lipschitz 空间上给 $G_t=\sum_{j\ge1}M_t^jf_t$ 绝对收敛。因此 $M_tG_t=G_t-M_tf_t$。又 $M_t(G_t\circ T)=G_t$，所以 $d_t=f_t+G_t-G_t\circ T$ 满足 $M_td_t=0$。对 $i<j$、分量 $r,s$，用平稳性与乘积恒等式，

$$
\nu_t[(d_{t,r}\circ T^i)(d_{t,s}\circ T^j)]
=\nu_t[d_{t,r}(d_{t,s}\circ T^{j-i})]
=\nu_t[(M_t^{j-i} d_{t,r})d_{t,s}]=0 .
$$

交换两时间指标后，对应矩阵为上述矩阵的转置，故亦为零。同一时间的矩阵为 Gram 矩阵 $\nu_t(d_t d_t^T)$，因此 $S_N d_t$ 的协方差矩阵为 $N\nu_t(d_t d_t^T)$。再由 $S_N f_t=S_N d_t-G_t+G_t\circ T^N$，余边界差一致有界；Cauchy–Schwarz 不等式给交叉项 $O(\sqrt N)$、差本身的方差 $O(1)$，除以 $N$ 后趋零。应用解答2，得 $H_t=\nu_t(d_t d_t^T)$。

</div>

<div data-mb-solution="ch176-ex04-answer" data-mb-for="ch176-ex04">

若 $u\in\ker H_t$，由解答3 $0=u^TH_tu=\nu_t((u^Td_t)^2)$。完整支持与实连续性给 $u^Td_t\equiv0$。于是 $u^Tf-u^Tm_t=(u^TG_t)\circ T-u^TG_t$；对原 $\mu$ 积分，因逐坐标中心化和 $T_*\mu=\mu$，得 $u^Tm_t=0$。这正表明 $u^Tf$ 属于实 Lipschitz 余边界。反过来若 $u^Tf=g\circ T-g$，其轨道和在所有初点模一致有界，所以在任意 $\nu_t$ 下方差除以 $N$ 趋0。解答2得 $u^TH_tu=0$；由 Hessian 半正定知 $u\in\ker H_t$。故 Hessian 的核与固定余边界子空间 $\mathcal N$ 完全相同。对 $u\in\mathcal N$，$|u^TS_N f|\le2\|g\|_\infty$，因此 $Z_N(t+u)/Z_N(t)$ 在两个不依赖 $N$ 的严格正常数间。取 $N^{-1}\log$ 极限，得 $\Lambda(t+u)=\Lambda(t)$。所以限制到 $\mathcal N^\perp$ 上时，仅保留真正正定的 Hessian。

</div>

<div data-mb-solution="ch176-ex05-answer" data-mb-for="ch176-ex05">

对于固定 $u$，有限轨道倾斜的中心尺度特征函数等于

$$
\exp(-i\sqrt N\,u^Tm_t)\frac{Z_N(t+iu/\sqrt N)}{Z_N(t)}.
$$

由解答2的谱分解，其对数在局部规范化分支下为 $N[\Lambda(t+iu/\sqrt N)-\Lambda(t)-iu^Tm_t/\sqrt N]$ 加前系数差及指数小余项。前系数差趋0，多变量解析 Taylor 展开给指数趋 $-u^TH_tu/2$。故特征函数趋中心 Gaussian 的特征函数；半正定矩阵允许退化，Lévy 定理仍适用。对 $\nu_t$ 由解答2的归一化谱公式同理。令 $\{n_j\}$ 为 $\mathcal N$ 的有限正交归一基，每个 $n_j^Tf=g_j\circ T-g_j$，于是 $|n_j^TS_Nf|\le2\|g_j\|_\infty$ 对所有 $N$、初点一致。压力沿 $\mathcal N$ 恒定给 $n_j^Tm_t=0$，所以退化投影的中心尺度范数 $O(N^{-1/2})$ 逐路径趋0。真正具有正方差各方向的空间恰为 $\mathcal N^\perp$，且与倾斜参数无关。

</div>

## 第一百七十七章

<div data-mb-solution="ch177-ex01-answer" data-mb-for="ch177-ex01">

Legendre 变换 $I(x)=\sup_t(\langle t,x\rangle-\Lambda(t))$ 为连续仿射函数的上确界，故凸、下半连续。取 $t=0$ 且 $\Lambda(0)=0$ 得 $I\ge0$；由凸性及 $\nabla\Lambda(0)=0$ 知 $\Lambda(t)\ge0$，故 $I(0)=0$。由 $\|A_N\|\le F$，指数矩 $Z_N(t)\le e^{N F\|t\|}$，所以 $\Lambda(t)\le F\|t\|$。若 $\|x\|>F$，取 $t=r x/\|x\|$、$r\to\infty$，则 $\langle t,x\rangle-\Lambda(t)\ge r(\|x\|-F)\to\infty$，故球外速率无穷。有限下水平集因下半连续而闭，包含在紧球中，故紧。有效定义域是所有有限下水平集的并，虽凸却不必闭；接下来的证明只需内部及有限速率边界的逼近，而无须定义域本身闭合。

</div>

<div data-mb-solution="ch177-ex02-answer" data-mb-for="ch177-ex02">

若 $x=\nabla\Lambda(t)$，由凸性切线下界，对任意 $v$ 有 $\langle v,x\rangle-\Lambda(v)\le\langle t,x\rangle-\Lambda(t)$，故 $I(x)$ 有限且在 $t$ 处取得上确界。Hessian 严格正定，由逆函数定理梯度在 $t$ 附近的像含 $x$ 的开邻域，所以 $x$ 在定义域内部。反过来取内部点 $x$，选 $\delta>0$ 使 $v_{j,\pm}=x\pm\delta e_j$ 全部属于定义域，令 $M=\max I(v_{j,\pm})$。定义式给 $\Lambda(t)-\langle t,x\rangle\ge\max_{j,\pm}[\langle t,\pm\delta e_j\rangle-I(v_{j,\pm})]\ge\delta\|t\|/\sqrt d-M$。故该函数强制且连续，有极小点；严格正定 Hessian 给唯一性，一阶条件 $\nabla\Lambda(t)=x$。由逆函数定理，内部对应的 $t(x)$ 光滑，且 $I(x)=\langle t(x),x\rangle-\Lambda(t(x))$。微分时与 $dt$ 有关项由 $\nabla\Lambda(t(x))=x$ 恰抵消，所以 $\nabla I(x)=t(x)$，再微分恒等式 $\nabla\Lambda(t(x))=x$ 得 $\nabla^2 I(x)=H_{t(x)}^{-1}$。若内部点列趋于定义域边界，而对应参数有有界子列，则其收敛子列极限经梯度连续性映为边界点，与梯度像恰为内部矛盾，故对应参数模必趋无穷。

</div>

<div data-mb-solution="ch177-ex03-answer" data-mb-for="ch177-ex03">

闭集 $H$ 与支撑球交得紧集 $H_0$；若为空原概率为0。取任意有限 $M_0<\inf_{x\in H_0}I(x)$，对每个 $x\in H_0$ 选有限 $t_x$ 使 $\langle t_x,x\rangle-\Lambda(t_x)>M_0$。选小 $\epsilon_x$ 保持

$$
\langle t_x,x\rangle-\|t_x\|\epsilon_x-\Lambda(t_x)>M_0.
$$

由 Markov，在球中 $\langle t_x,A_N\rangle\ge\langle t_x,x\rangle-\|t_x\|\epsilon_x$，因此概率 $\le Z_N(t_x)e^{-N(\langle t_x,x\rangle-\|t_x\|\epsilon_x)}$，其归一化对数上界严格小于 $-M_0$。紧性选有限个球覆盖，联合概率至多各球之和，有限项数的对数除以 $N$ 趋零，于是闭集上界 $\le-M_0$。令 $M_0$ 向有限下确界趋近，或在下确界无穷时让 $M_0$ 任意增大；因为球外速率无穷，结果即 $-\inf_H I$。此步骤确实允许每个局部球使用不同倾斜方向。

</div>

<div data-mb-solution="ch177-ex04-answer" data-mb-for="ch177-ex04">

对于内部点 $x$，解答2给有限参数 $t$ 使 $\nabla\Lambda(t)=x$，且 $I(x)=\langle t,x\rangle-\Lambda(t)$。第176章的倾斜矩公式说明 $\mathbb E_{N,t}\|A_N-x\|^2\to0$，所以任意固定小球倾斜概率趋1。原概率反倾斜为

$$
Z_N(t)\mathbb E_{N,t}\big[e^{-N\langle t,A_N\rangle}1_{\|A_N-x\|<\epsilon}\big]
\ge Z_N(t)e^{-N(\langle t,x\rangle+\|t\|\epsilon)}
\mu_{N,t}(\|A_N-x\|<\epsilon).
$$

取对数除 $N$ 的下极限，再缩小球，得任一含 $x$ 开集的下界至少 $-I(x)$。若 $x$ 为有限速率边界点，取任意固定内部点 $x_0$ 并令 $x_\delta=(1-\delta)x+\delta x_0$。因为内部有一个小球，且定义域凸，$(1-\delta)x+\delta B(x_0,r)$ 是包含于定义域的开球，故 $x_\delta$ 在内部。凸性给 $I(x_\delta)\le(1-\delta)I(x)+\delta I(x_0)$，下半连续性给反向下极限，故 $I(x_\delta)\to I(x)$。对于含 $x$ 的开集，$x_\delta$ 最终仍在其中，内部下界趋于 $-I(x)$。任意开集若速率下确界有限，可选取处于定义域的点逼近它，得到所求下界；若下确界无穷则平凡成立。

</div>

<div data-mb-solution="ch177-ex05-answer" data-mb-for="ch177-ex05">

令 $\mathcal V=\mathcal N^\perp$。若 $x$ 的退化投影非零，则沿该投影方向增大参数时，压力保持不变，原 Legendre 变换为无穷；若 $x\in\mathcal V$，原上确界等于限制参数的上确界 $I_{\mathcal V}(x)$。由于有限退化基各自的轨道和有界，投影平均 $B_N$ 与 $A_N$ 的距离满足 $\le C/N$。对闭集 $H$，任意 $\epsilon>0$ 时充分大的 $N$ 满足包含关系 $\{A_N\in H\}\subset\{\operatorname{dist}(B_N,H)\le\epsilon\}$；再与投影空间中的紧支撑球相交，应用闭集上界。令 $\epsilon\downarrow0$，由紧集递减及速率下半连续性，速率下确界趋于交集的下确界：否则在递减集上选速率有界且偏小的点列，再取紧聚点即得矛盾。因此上界为 $-\inf_{H}I_{\rm full}$。对开集 $G$，任取 $x\in G\cap\mathcal V$ 且速率有限，选球 $B(x,\epsilon)\subset G$。对充分大的长度，事件 $\{B_N\in B(x,\epsilon/2)\}$ 包含于 $\{A_N\in G\}$，故投影开集下界至少为 $-I_{\mathcal V}(x)$；取下确界即可。若交集中无有限速率点，下界自动成立。若 $\mathcal V=\{0\}$，原轨道平均一致趋零，速率在0处为0而其余为无穷，闭集不含0时概率最终为0，开集含0时概率最终为1，其余情形亦满足对应不等式。

</div>

## 第一百七十八章

<div data-mb-solution="ch178-ex01-answer" data-mb-for="ch178-ex01">

紧空间上的所有概率弱紧，$T$ 连续使不变性 $\nu(g\circ T)=\nu(g)$ 对每个连续 $g$ 在弱极限下保持，故不变概率是闭子集而紧。它非空（含 $\mu$）且凸，映射 $\nu\mapsto\nu(f)$ 连续仿射，所以 $\mathcal R_f$ 紧凸非空。由轨道和分割，$M_{n+m}(t)\le M_n(t)+M_m(t)$，且 $|M_n(t)|$ 至多常数乘 $n$。固定 $k$，写 $n=qk+r$，$0\le r<k$，得 $M_n\le q M_k+M_r$（约定 $M_0=0$），故 $\limsup M_n/n\le M_k/k$；取所有 $k$ 下确界，结合显然的下极限界，证明次可加极限存在等于下确界。任意不变概率有 $\nu(t\cdot f)=\nu(t\cdot S_n f)/n\le M_n/n$，故 $\beta(t)\le\lim M_n/n$。取最大点 $x_n$ 的经验概率，弱极限存在，且对每个连续 $g$，经验概率的 $\nu_n(g\circ T-g)=[g(T^nx_n)-g(x_n)]/n\to0$，所以极限不变。其 $t\cdot f$ 积分为 $\lim M_n/n$，即不超过 $\beta(t)$，于是等号成立。

</div>

<div data-mb-solution="ch178-ex02-answer" data-mb-for="ch178-ex02">

对两目标 $x,y$ 选复平面代表 $\zeta,\eta$，使 $|\zeta-\eta|=d_Q(x,y)$。用同一格商代表 $\lambda$ 配对计重的 $n$ 级逆像 $u,v$，沿 $j$ 步正向后的复平面差长为 $|c|^{j-n}|\zeta-\eta|$，取商距离只会减小，故 $d_Q(T^ju,T^jv)\le\rho^{n-j}D_Q$。Lipschitz 观测求和得 $\|S_nf(u)-S_nf(v)\|\le L_f D_Q\sum_{\ell=1}^n\rho^\ell\le C_0$，$C_0=L_f D_Q\rho/(1-\rho)$。将终点为 $T^n u_*$ 的最大轨道起点 $u_*$ 与任意终点的逆像配对，可找到至少一个计重索引的指数贡献不小于 $e^{M_n(t)-C_0\|t\|}$。每索引权重 $D^{-n}$，其余贡献非负；反向所有指数贡献至多 $e^{M_n(t)}$，故
$D^{-n}e^{M_n(t)-C_0\|t\|}\le\mathcal L_t^n1(y)\le e^{M_n(t)}$。积分 $\mu$ 即给 $Z_n(t)$ 的同样界。对数除 $n$ 并用解答1的支撑函数极限及压力极限，得 $\beta(t)-\log D\le\Lambda(t)\le\beta(t)$。

</div>

<div data-mb-solution="ch178-ex03-answer" data-mb-for="ch178-ex03">

若 $a\in\mathcal R_f$，对任意 $t$ 有 $\langle t,a\rangle\le\beta(t)$，而解答2给 $\Lambda(t)\ge\beta(t)-\log D$，故所有 $\langle t,a\rangle-\Lambda(t)\le\log D$，取上确界即 $I(a)\le\log D$；取 $t=0$ 得 $I(a)\ge0$。若 $a\notin\mathcal R_f$，设 $p$ 是最近点，令 $t=a-p$。闭凸集投影性质给 $\langle t,b-p\rangle\le0$ 对 $b\in\mathcal R_f$，且 $p$ 本身在其中，故 $\beta(t)=\langle t,p\rangle$，差 $\langle t,a\rangle-\beta(t)=\|a-p\|^2>0$。取 $qt$（$q>0$），利用 $\beta(qt)=q\beta(t)$ 及压力上界，得到速率下界 $q\|a-p\|^2\to+\infty$。所以定义域恰为旋转集、闭紧且全域有限。有退化方向 $v\in\mathcal N$ 时，第176章给 $v\cdot f$ 是连续余边界，任意不变概率积分为0，所以旋转集均与 $v$ 正交，落在 $\mathcal V=\mathcal N^\perp$。第177章有效空间内梯度像为有限域内部（此处为旋转集的相对内部），维数为0时旋转集仅有0，且 $I(0)=0$。

</div>

<div data-mb-solution="ch178-ex04-answer" data-mb-for="ch178-ex04">

对任给 $x=\pi[\zeta]$，取格点 $\lambda$ 距 $(c^n-1)\zeta$ 至多 $r_\Lambda$，置 $\zeta'=\lambda/(c^n-1)$、$p=\pi[\zeta']$。于是 $[c^n\zeta']=[\zeta']$，即 $T^np=p$。代表差为

$$
|\zeta-\zeta'|\le\frac{r_\Lambda}{|c^n-1|}
\le\frac{r_\Lambda\rho^n}{1-\rho}.
$$

第 $j$ 步正向距离不超过 $|c|^j$ 乘初始代表差，故至多为 $r_\Lambda\rho^{n-j}/(1-\rho)$，而商距离不超过该代表差的长度。对观测差求和，得到
$\|S_n f(x)-S_n f(p)\|\le L_f r_\Lambda\sum_{\ell=1}^n\rho^\ell/(1-\rho)\le L_f r_\Lambda\rho/(1-\rho)^2=C_1$。除以 $n$ 即 $C_1/n$ 闭合误差。若使用精确初始差 $r_\Lambda/|c^n-1|$ 并求几何和，亦可将 $C_1$ 收紧为 $L_f r_\Lambda/(|c|-1)$。因周期经验概率不变，$A_n(p)\in\mathcal R_f$，所以有限轨道平均到旋转集的距离亦不超过该界。

</div>

<div data-mb-solution="ch178-ex05-answer" data-mb-for="ch178-ex05">

令 $K_n=\operatorname{conv}\mathcal R_n^{\rm per}$，因各周期概率均不变，$K_n\subset\mathcal R_f$。任取 $\nu\in\mathcal M_T$、$a=\nu(f)$，有 $a=\nu(A_n)$。对任意单位向量 $t$，$\langle t,a\rangle\le\max_x\langle t,A_n(x)\rangle\le\max_{b\in K_n}\langle t,b\rangle+C_1/n$，最后使用解答4。若 $a$ 与 $K_n$ 距离为 $d>0$，令 $p=P_{K_n}a,t=(a-p)/d$，则 $t\cdot a-\max_{b\in K_n}t\cdot b=d$，故 $d\le C_1/n$。包含关系给另一方向距离为零，所以 Hausdorff 界成立。要证明实际周期旋转向量稠密，任取 $a\in\mathcal R_f$ 和 $\delta>0$，解答3得 $I(a)<\infty$，第177章开集下界说明球 $B(a,\delta/2)$ 的轨道平均事件概率归一化对数下极限有限，故充分大 $n$ 下事件非空，取 $x_n$ 在事件中。应用解答4得周期点 $p_n$，其旋转向量距 $a$ 至多 $\delta/2+C_1/n<\delta$。这样对任意固定 $\delta$ 均可在充分大每个 $n$ 实现逼近。这个定性逼近用到大偏差事件，未给其非空所需长度关于 $\delta$ 的精确界；$C_1/n$ 则是闭合及凸包逼近率，不能直接当作不取凸包的逼近率。

</div>

## 第一百七十九章

<div data-mb-solution="ch179-ex01-answer" data-mb-for="ch179-ex01">

由于 $c\Lambda\subset\Lambda$，有 $(c^n\mp1)\Lambda\subset\Lambda$，且非零。两格网分别为 $(c^n\mp1)^{-1}\Lambda/\Lambda$，指数即面积比 $|c^n\mp1|^2$。将半开基本平行四边形 $Q_\Lambda$ 乘 $(c^n\mp1)^{-1}$，得到细格基本区域；对其格商代表作平移，在环面上划分全部区域（重合仅可能在零测边界），每区归一面积为 $1/|G_n^\pm|$。从区域的格网代表 $g$ 到区域内任一点 $z$ 的提升偏移不超过 $R_\Lambda/|c^n\mp1|\le R_\Lambda\rho^n/(1-\rho)$。沿正向 $j$ 步商距不超过该值乘 $|c|^j$，故和观测差至多 $C_2=L_f R_\Lambda\rho/(1-\rho)^2$；若保留精确细胞尺度，并直接求几何和，则可同样取较强的常数 $L_f R_\Lambda/(|c|-1)$。于是区域上指数权重介于 $e^{-C_2\|t\|}e^{\langle t,S_n f(\pi g)\rangle}$ 与 $e^{C_2\|t\|}e^{\langle t,S_n f(\pi g)\rangle}$ 之间。对等权区域积分求和，利用 $\mu$ 是环面归一面积推前，给 $e^{-C_2\|t\|}W_n^\pm(t)\le Z_n(t)\le e^{C_2\|t\|}W_n^\pm(t)$。

</div>

<div data-mb-solution="ch179-ex02-answer" data-mb-for="ch179-ex02">

符号商识别 $[\zeta]$ 与 $[-\zeta]$，故 $T^n\pi[\zeta]=\pi[\zeta]$ 恰当 $[c^n\zeta]=\pm[\zeta]$，即 $\zeta$ 落在两套格网之一。若其提升不固定于取负，则 $\{z,-z\}$ 是两个不同点，恰出现在同一格网内；若固定于取负，则唯一提升同时属于两套格网。故每个球面不动点的重复次数 $m_p$ 恰为2（也是第164章的精确计数）。设每点正权重 $w_p=e^{\langle t,S_n f(p)\rangle}$。总归一重复和为 $\widetilde W_n=(\sum_p m_p w_p)/(\sum_p m_p)$，不同点和为 $W_n=(\sum_p w_p)/|F_n|$。因此 $\widetilde W_n=W_n$。解答1的乘法界对两格网归一和的加权平均 $\widetilde W_n$ 仍成立，故 $|\log W_n-\log Z_n|\le C_2\|t\|$。固定 $t$ 除以 $n$ 取极限得 $\Lambda(t)$。未归一指数和为 $|F_n|W_n$；由合计格网数 $2(D^n+1)=2|F_n|$ 得 $|F_n|=D^n+1$，从而 $\lim n^{-1}\log |F_n|=\log D$，所以未归一压力为 $\Lambda(t)+\log D$。这里计的是满足 $T^np=p$ 的不同点，并未删去短周期点。

</div>

<div data-mb-solution="ch179-ex03-answer" data-mb-for="ch179-ex03">

由 $I(a)=\sup_v(v\cdot a-\Lambda(v))$ 得所有 $u\cdot a-I(a)\le\Lambda(u)$。反取 $a=\nabla\Lambda(u)$，压力凸性给 $\Lambda(v)\ge\Lambda(u)+a\cdot(v-u)$，故速率恰为 $u\cdot a-\Lambda(u)$，而且有限，所以该斜率属于旋转集。由此 $\Lambda(u)=\max_{a\in\mathcal R_f}(u\cdot a-I(a))$。设 $G(q)=q\beta(t)-\Lambda(qt)$，代入得到 $G(q)=\min_{a\in\mathcal R_f}[I(a)+q(\beta(t)-t\cdot a)]$。暴露面 $\mathcal F_t$ 紧非空、$I$ 下半连续且全域有限，故最小值 $\iota_t$ 存在。取面上最小点得到 $0\le G(q)\le\iota_t$，所有被取最小的仿射函数斜率非负，所以 $G$ 非减、凹、有极限。其极小点可取 $a_q=\nabla\Lambda(qt)$，因 $I(a_q)\ge0$ 得 $0\le\beta(t)-t\cdot a_q\le\iota_t/q$（$q>0$），故任意聚点 $a_\infty$ 在面上。下半连续性给沿聚点子列 $\lim G(q)\ge\liminf I(a_q)\ge I(a_\infty)\ge\iota_t$，故全路径极限恰 $\iota_t$。即 $\Lambda(qt)=q\beta(t)-\iota_t+o(1)$。

</div>

<div data-mb-solution="ch179-ex04-answer" data-mb-for="ch179-ex04">

由解析压力，$G'(q)=\beta(t)-\langle t,a_q\rangle$；因为 $a_q$ 属于旋转集，该值非负。由解答3的凹性，导数非增。因此 $0\le(q/2)G'(q)\le G(q)-G(q/2)\to0$，得到方向缺陷的改进渐近界。由 $a_q$ 的切线等式，$I(a_q)=q\langle t,a_q\rangle-\Lambda(qt)=G(q)-q G'(q)\to\iota_t$。任一聚点均在暴露面上，且下半连续性给出 $I(a_\infty)\le\iota_t$，反向不等式由面上最小值定义得到。若达到 $\iota_t$ 的面上点唯一，则由紧致性及聚点唯一性知全族 $a_q$ 收敛于该点；暴露面为单点时条件成立。若最小点不唯一，本证明不保证极限唯一，也不保证所有最小点均为聚点。

</div>

<div data-mb-solution="ch179-ex05-answer" data-mb-for="ch179-ex05">

第176章给归一化加权转移的平稳概率 $\nu_{qt}$ 为 $T$-不变，且 $\nu_{qt}(f)=a_q$。由紧概率空间的弱紧性，任意 $q_\ell\to\infty$ 有子列弱极限 $\nu_\infty$。因 $T$ 连续，对连续 $g$ 可传递等式 $\nu_{qt}(g\circ T)=\nu_{qt}(g)$，所以极限不变。$f$ 连续又使子列的旋转向量趋 $\nu_\infty(f)$，由解答4任一该聚点在 $\mathcal F_t$ 且取最小速率，故 $\langle t,\nu_\infty(f)\rangle=\beta(t)$、$I(\nu_\infty(f))=\iota_t$。若使方向平均达到 $\beta(t)$ 的不变概率唯一，全部弱聚点等于它，于是全族弱收敛。旋转向量的唯一性仅意味着这些概率对有限个观测分量积分相同，不代表对所有连续函数的积分相同。例如 $f\equiv0$ 时所有概率的旋转向量都为0，而映射的固定点概率与原平衡概率可以不同。故斜率唯一不足以推出概率唯一。

</div>


## 第一百八十章

<div data-mb-solution="ch180-ex01-answer" data-mb-for="ch180-ex01">

从 $\operatorname{Lip}(\log h_t)\le K_t=L_f\rho\|t\|/(1-\rho)$ 得任意两点函数值比在 $[e^{-K_tD_Q},e^{K_tD_Q}]$ 内。固定 $x$ 对第二点按 $\mu$ 积分，利用 $\mu(h_t)=1$，即得 $e^{-K_tD_Q}\le h_t(x)\le e^{K_tD_Q}$。归一化恒等式 $\mathcal L_t=\lambda_t h_t M_t h_t^{-1}$ 给 $\mathcal L_t^n1=\lambda_t^n h_t M_t^n(1/h_t)$。由于 $M_t$ 保持常数及正性，$M_t^n(1/h_t)$ 也在相同上下界内。再乘 $h_t$ 并积分：

$$
e^{-K_tD_Q}\lambda_t^n\le Z_n(t)\le e^{K_tD_Q}\lambda_t^n .
$$

取对数得到 $|\log Z_n(t)-n\Lambda(t)|\le C_0\|t\|$，$C_0=D_QL_f\rho/(1-\rho)$。第179章的格网和不同周期点比较为 $|\log W_n(t)-\log Z_n(t)|\le C_2\|t\|$，三角不等式给周期矩误差 $|\log W_n(t)-n\Lambda(t)|\le(C_0+C_2)\|t\|$。两界均适于每个 $n,t$，所以对任意 $\|t_n\|=o(n)$，除 $n$ 后误差趋0，不需关于 $t_n$ 的统一谱间隙。

</div>

<div data-mb-solution="ch180-ex02-answer" data-mb-for="ch180-ex02">

在原环面均匀取 $u$，独立取符号 $\pm$，概率为相应格网点数占两个格网点数总和的比例。等面积基本区域给出格网点 $g^\pm(u)$，其条件分布准确均匀于对应格网。第179章轨道和振荡估计给 $\|A_n(\pi u)-A_n(\pi g^\pm(u))\|\le C_2/n$。第二个球面点的概率 $\widetilde\eta_n$ 按格网索引计重。对普通的一对不同提升 $z,-z$，恰在同一套格网中出现两项；若 $z=-z$，唯一提升同时在两套格网中出现，仍出现两项。由此每个球面不动点恰贡献两个索引（第164、179章），故 $\widetilde\eta_n=\eta_n$，正是不同点均匀概率。

若第二点轨道平均在闭集 $F$，第一点平均必在 $F^{C_2/n}$，故 $\eta_n(A_n\in F)\le\mu(A_n\in F^{C_2/n})$。若第一点在 $G_{-C_2/n}$，第二点平均必仍在开 $G$，故 $\eta_n(A_n\in G)\ge\mu(A_n\in G_{-C_2/n})$。这样比较了事件概率，而不必将示性函数近似成 Lipschitz 函数。

</div>

<div data-mb-solution="ch180-ex03-answer" data-mb-for="ch180-ex03">

任取固定 $\delta>0$，足够大 $n$ 有 $C_2/n<\delta$，从上一题闭集比较及原测度大偏差得

$$
\limsup_n n^{-1}\log\eta_n(A_n\in F)\le-\inf_{F^\delta} I .
$$

随 $\delta\downarrow0$，右式的下确界非减且不超过 $\inf_F I$。如果非减极限严格小于后者，则可取 $\delta_j\downarrow0$ 以及 $a_j\in F^{\delta_j}$，$I(a_j)$ 有统一有限上界且其上极限小于 $\inf_F I$；良好速率的紧水平集给聚点 $a\in F$（$F$ 闭），由下半连续性 $I(a)\le\liminf I(a_j)<\inf_F I$，矛盾。若 $\inf_F I=+\infty$ 而左极限有限，完全相同的紧性论证也矛盾。因此下确界收敛，上界成立。

对开 $G$ 和任意 $a\in G$，取 $r>0$ 使 $B(a,r)\subset G$，当 $C_2/n<r/2$，$B(a,r/2)\subset G_{-C_2/n}$。用原测度开集下界及上一题，

$$
\liminf_n n^{-1}\log\eta_n(A_n\in G)
\ge-\inf_{B(a,r/2)}I\ge-I(a).
$$

在 $a\in G$ 上取上确界，得到下界 $-\inf_G I$；若其中没有有限速率点，下界自动成立。结合闭集上界，得到具有原良好速率函数的完整大偏差原理。

</div>

<div data-mb-solution="ch180-ex04-answer" data-mb-for="ch180-ex04">

设 $\varphi(a)=t^Ta$，所有轨道平均落在固定紧球 $K$。对任意闭集 $F$，在 $K$ 上以有限个长度 $\epsilon$ 的闭区间 $[v_j,v_j+\epsilon]$ 覆盖 $\varphi$ 值域。令 $F_j=F\cap K\cap\{\varphi\in[v_j,v_j+\epsilon]\}$，则各为闭集。未归一加权事件至多为 $\sum_j e^{n(v_j+\epsilon)}\eta_n(A_n\in F_j)$。有限和上指数取最大，利用上一题可得上指数不超过

$$
\max_j(v_j+\epsilon-\inf_{F_j}I)\le\sup_{a\in F}(\varphi(a)-I(a))+\epsilon.
$$

令 $\epsilon\downarrow0$。对开 $G$，取任意 $a\in G$、有限 $I(a)$，找含 $a$ 的小开集 $V\subset G$ 使 $\varphi\ge\varphi(a)-\epsilon$。未归一加权事件至少为 $e^{n(\varphi(a)-\epsilon)}\eta_n(A_n\in V)$，下指数至少为 $\varphi(a)-\epsilon-\inf_VI\ge\varphi(a)-\epsilon-I(a)$，再让 $\epsilon$ 趋零并优化 $a$。由 $n^{-1}\log W_n(t)\to\Lambda(t)$，归一化后速率为 $I_t(a)=I(a)-t^Ta+\Lambda(t)$；其有限水平集在紧 $\mathcal R_f$ 上闭，故仍良好。凸共轭定义给非负性，$I_t(a)=0$ 当且仅当 $\Lambda(u)\ge\Lambda(t)+a^T(u-t)$ 对所有 $u$，即 $a\in\partial\Lambda(t)$。全实解析性给 $\partial\Lambda(t)=\{\nabla\Lambda(t)\}$，所以零点唯一。对任意正半径，唯一零点的外部闭集与有限域相交所得集合紧；$I_t$ 下半连续，且该集合不含零点，所以其速率下确界严格正（空交集取无穷）。这给出偏离该斜率的指数概率集中。

</div>

<div data-mb-solution="ch180-ex05-answer" data-mb-for="ch180-ex05">

$N_n(E)=|F_n|\eta_n(A_n\in E)$，而 $|F_n|=D^n+1$ 故 $n^{-1}\log|F_n|\to\log D$。直接将第三题上下界分别加上 $\log D$，得到所需开闭集点数指数界。对准确最小周期点，$N_n^{\mathrm{ex}}(E)\le N_n(E)$，所以闭集上界保持。若 $a_0=\inf_G I<\frac12\log D$，取 $\epsilon>0$ 使 $\log D-a_0-\epsilon>\frac12\log D$。原开集下界给足够大 $n$ 时 $N_n(G)\ge\exp(n(\log D-a_0-\epsilon))$。任何最小周期真整除 $n$ 的点属于某个 $F_d$，其中 $d\le n/2$；这样的因子不超过 $n$ 个，故要扣除的点数至多 $n(D^{n/2}+1)$，其与上述下界之比趋零。由此

$$
N_n^{\mathrm{ex}}(G)\ge e^{n(\log D-a_0-\epsilon)}(1-o(1)).
$$

取对数下极限并令 $\epsilon\downarrow0$，即得最小周期点数的开集下界。每条最小周期为给定长度的轨道恰含 $n$ 个点，所有点的 $A_n$ 相同，故轨道数为点数除以 $n$，指数界不变。若 $a_0\ge\frac12\log D$，短周期点数的粗上界可能大于已证明的总点数下界，因此该方法不足以推出相同结论。

</div>

## 第一百八十一章

<div data-mb-solution="ch181-ex01-answer" data-mb-for="ch181-ex01">

从上章全参数界，对两种基准概率定义 $L_n(u)=n^{-1}\log\zeta_n(e^{nu^TA_n})$，有 $|L_n(u)-\Lambda(u)|\le C\|u\|/n$。设 $G(q)=q\beta-\Lambda(qt)$，$G_n(q)=q\beta-L_n(qt)$，那么

$$
|G_n(q_n)-G(q_n)|\le Cq_n\|t\|/n=o(1).
$$

由第179章的渐近式知 $G(q_n)\to\iota$，因为 $q_n\to\infty$。因此 $G_n(q_n)\to\iota$，即 $L_n(q_nt)=q_n\beta-\iota+o(1)$。同理，因 $q_n/2\to\infty$ 且 $(q_n/2)/n\to0$，有 $G_n(q_n/2)\to\iota$。条件 $q_n/n\to0$ 使有限长度误差为 $o(1)$；若参数按 $n$ 的量级增长，则现有估计只能保证常数阶误差，不能由此推出相同的精确常数项。

</div>

<div data-mb-solution="ch181-ex02-answer" data-mb-for="ch181-ex02">

对有界观测指数矩微分，得 $\nabla L_n(q_nt)=\mathbb E_{n,q_nt}A_n=m_n$；故 $G_n'(q_n)=\beta-t^Tm_n$。$L_n$ 由对数矩凸性为凸，故 $G_n$ 凹。其凸性来源还可直接写为 $\nabla^2L_n(u)=n\operatorname{Cov}_{\zeta_{n,u}}(A_n)\succeq0$。用凹函数割线在右端的导数不大于割线斜率，

$$
\frac{q_n}{2}(\beta-t^Tm_n)\le G_n(q_n)-G_n(q_n/2)\to0 .
$$

在周期情形中，$A_n(p)$ 等于点 $p$ 所对应的不变周期经验概率的观测平均，故其方向分量不超过 $\beta$，方向缺陷非负。对于原测度，格网耦合保证对几乎处处的点可配以一个周期点，使两者平均距离不超过 $C_2/n$，因而 $t^TA_n\le\beta+C_2\|t\|/n$。任意指数倾斜后仍有 $\beta-t^Tm_n\ge-C_2\|t\|/n$；乘以 $q_n$ 后，下界趋于零。结合上界即得结论。非周期轨道的有限经验概率并非严格不变，故其平均不必属于旋转向量集，方向缺陷因此可能取小的负值。

</div>

<div data-mb-solution="ch181-ex03-answer" data-mb-for="ch181-ex03">

固定 $Q$，令 $\varphi(a)=-Q\delta(a)$。所有 $A_n$ 在紧球 $K$ 中，$\varphi$ 连续有界；用有限长度 $\epsilon$ 的闭区间 $[v_j,v_j+\epsilon]$ 覆盖其值域。对每片 $F_j=F\cap K\cap\{\varphi\in[v_j,v_j+\epsilon]\}$，指数权上界为 $e^{n(v_j+\epsilon)}$，由基准概率闭集上界，未归一加权事件上指数至多 $\max_j(v_j+\epsilon-\inf_{F_j}I)\le -\inf_F(I+Q\delta)+\epsilon$，让 $\epsilon\downarrow0$ 即得。

再令 $J(Q)=\inf_F(I+Q\delta)$。有限域为紧旋转集，且其上 $\delta\ge0$，所以 $J(Q)$ 非减。若 $F\cap\mathcal F_t$ 非空，$J(Q)\le\inf_{F\cap\mathcal F_t}I$。若 $Q_j\to\infty$ 时 $J(Q_j)$ 有统一有限上界，取 $a_j\in F\cap\mathcal R_f$ 使 $I(a_j)+Q_j\delta(a_j)\le J(Q_j)+1/j$。利用 $I\ge0$ 得 $\delta(a_j)\to0$，紧性抽取 $a_j\to a\in F\cap\mathcal F_t$，且下半连续性给

$$
\liminf_j J(Q_j)\ge \liminf_j I(a_j)\ge I(a)\ge\inf_{F\cap\mathcal F_t}I.
$$

若面交集为空，则上述有限极限的假设导出矛盾，故极限为 $+\infty$。若交集非空，速率在旋转集上有限，结合上、下界即得精确极限。该证明也涵盖 $F\cap\mathcal R_f$ 为空时各下确界均为 $+\infty$ 的情形。

</div>

<div data-mb-solution="ch181-ex04-answer" data-mb-for="ch181-ex04">

将概率写成

$$
\zeta_{n,q_nt}(A_n\in F)
=\frac{\zeta_n({\bf1}_{A_n\in F}e^{-nq_n\delta(A_n)})}
{\zeta_n(e^{-nq_n\delta(A_n)})}.
$$

分母对数除以 $n$ 为 $-G_n(q_n)\to-\iota$。固定 $Q$，晚时 $q_n\ge Q$，且在两种基准概率下 $\delta(A_n)\ge-\kappa/n$，$\kappa=C_2\|t\|$（周期可以取0）。于是指数因子比较 $e^{-nq_n\delta(A_n)}\le e^{\kappa(q_n-Q)}e^{-nQ\delta(A_n)}$。因 $q_n/n\to0$，该因子在速度 $n$ 下无贡献，加上上一题固定权闭集上界得

$$
\limsup_n n^{-1}\log\zeta_{n,q_nt}(A_n\in F)\le\iota-J(Q).
$$

令 $Q\to\infty$，由第三题结论得到上界 $\iota-\inf_{F\cap\mathcal F_t}I$。取 $F=\{a:\operatorname{dist}(a,\mathcal M_t)\ge\epsilon\}$，这是与最小速率点集不相交的闭集。若其与暴露面的交集非空，紧性与下半连续性保证最小值存在且严格大于 $\iota$（否则相应极小点属于 $\mathcal M_t$）；若交集为空，则右端为负无穷。因此任意 $\epsilon>0$ 均对应严格负的上指数，即存在 $c_\epsilon>0$，使充分大的 $n$ 下偏离事件的概率不超过 $e^{-c_\epsilon n}$。此结论不包含一般开集的下界。

</div>

<div data-mb-solution="ch181-ex05-answer" data-mb-for="ch181-ex05">

最优集合 $\mathcal M_t$ 非空紧凸，因为是凸下半连续 $I$ 在紧凸暴露面 $\mathcal F_t$ 上的极小点集。距离函数是凸的：若 $u,v$ 最近点分别为 $p_u,p_v$，则 $(1-s)p_u+sp_v\in\mathcal M_t$，故 $\operatorname{dist}((1-s)u+sv,\mathcal M_t)\le(1-s)\operatorname{dist}(u,\mathcal M_t)+s\operatorname{dist}(v,\mathcal M_t)$。Jensen 不等式给 $\operatorname{dist}(m_n,\mathcal M_t)\le\mathbb E_{n,q_nt}\operatorname{dist}(A_n,\mathcal M_t)$。设 $M=\sup\|f\|$，该距离至多 $2M$；将期望分为距离不超过 $\epsilon$ 及超过 $\epsilon$ 事件，得到上界 $\epsilon+2M\zeta_{n,q_nt}(\operatorname{dist}(A_n,\mathcal M_t)>\epsilon)$。上一题使第二项趋0，令 $\epsilon\downarrow0$ 即得距离趋零。

经验概率的积分差为 $\ell_n(g\circ T)-\ell_n(g)=(g(T^nx)-g(x))/n$。平均经验概率可写成 $\overline\nu_n=n^{-1}\sum_{j=0}^{n-1}(T^j)_*\zeta_{n,q_nt}$，故确为 Borel 概率。取平均后，$\overline\nu_n$ 的不变性误差至多 $2\|g\|_\infty/n$。对任意弱聚点 $\overline\nu$ 及连续测试函数 $g$，取极限（$g\circ T$ 连续）得 $T_*\overline\nu=\overline\nu$。又 $\overline\nu_n(f)=m_n$；由于 $f$ 连续、$\mathcal M_t$ 闭，且均值到此集合的距离趋零，知 $\overline\nu(f)\in\mathcal M_t$。若方向平均最大化的不变概率唯一，则所有弱聚点皆为该概率，故全序列弱收敛。若仅 $\mathcal M_t$ 为单点，则只能确定极限旋转向量，不一定能唯一确定相应的不变概率。

</div>
