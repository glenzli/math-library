# 第五章　给慢图加一阶补偿，能省下一阶误差吗

若目标曲线在往右走，快变量总会在它后面差一点。试着把慢图从 $y=h(x)$ 挪到 $y=h(x)+\varepsilon g(x)$：不是让快变量瞬间追上目标，而是提前把可预见的滞后写进图里。这样求出的慢运动能否更准确，还要看最初是从这条图附近出发，还是在起点就留下了一层大的追赶。

## 5.1 用切向速度算出第一笔滞后

沿用定义 4.1。另假设 $f$ 为 $C^2$ 函数且二阶偏导有界，$h\in C^2(\mathbb R)$ 且 $|h''|\le H_2$。记 $M_{xy},M_{yy}$ 分别为 $|f_{xy}|,|f_{yy}|$ 的全局上界。因 $f$ 一阶可微，定义 4.1 的 $L_x,L_y$ 也分别限制 $|f_x|,|f_y|$。

若一条曲线 $y=q(x)$ 被完整系统不离开地沿着运动，其切向速度必须满足
$$
\varepsilon q'(x)f(x,q(x))=-a(q(x)-h(x)).
$$
在 $q=h+\varepsilon g$ 中，只比较最先出现的 $\varepsilon$ 项，便得到 $h'(x)f_0(x)=-a g(x)$。这说明修正的方向并非任选：当 $h$ 沿外解正在增加时，快变量应比此刻的目标值稍小。

**定义 5.1（一阶慢图与修正的慢方程）。** 在上述条件下，令
$$
g(x)=-\frac{h'(x)f_0(x)}{a},\qquad H_\varepsilon(x)=h(x)+\varepsilon g(x),
\qquad f_1(x)=f_y(x,h(x))g(x).
\tag{5.1}
$$
称 $H_\varepsilon$ 为一阶慢图；修正的慢变量 $z$ 从 $x_0$ 出发并满足
$$
\dot z=f_0(z)+\varepsilon f_1(z),\qquad z(0)=x_0.
\tag{5.2}
$$
这个定义只给了一条**近似**图，没有宣称完整系统沿这条图精确不变。下文计算图的残差，再用残差来控制真实轨迹。

为记常数，取
$$
G_0=HM/a,\qquad G_1=(H_2M+HL_0)/a,\qquad
B=H+G_1,\qquad K=HL_yG_0+G_1M,\qquad C=\tfrac12M_{yy}G_0^2 .
\tag{5.3}
$$
由 $f_0'=f_x(x,h(x))+f_y(x,h(x))h'(x)$，有 $|f_0'|\le L_0$。直接对式（5.1）求导给 $|g|\le G_0$、$|g'|\le G_1$，从而在 $0<\varepsilon\le1$ 时，$|H_\varepsilon'|\le B$。同理，$f_0+\varepsilon f_1$ 的 Lipschitz 常数可取
$$
L_*=L_0+(M_{xy}+HM_{yy})G_0+L_yG_1.
\tag{5.4}
$$
因此式（5.2）有唯一的全时间正向解，与第四章的存在性理由相同。

## 5.2 一阶图的残差怎样变成二阶跟踪误差

**命题 5.2（两处容易混淆的余项）。** 在定义 5.1 的条件下，对 $0<\varepsilon\le1$，令
$$
R_\varepsilon(x)=a g(x)+H_\varepsilon'(x)f(x,H_\varepsilon(x)).
$$
则在整个实轴上
$$
|R_\varepsilon(x)|\le\varepsilon K,\qquad
|f(x,H_\varepsilon(x))-f_0(x)-\varepsilon f_1(x)|\le\varepsilon^2 C .
\tag{5.5}
$$

**证明。** 用 $ag=-h'f_0$ 与 $H_\varepsilon'=h'+\varepsilon g'$，第一项可改写为
$$
R_\varepsilon=h'\bigl(f(x,H_\varepsilon)-f_0(x)\bigr)
+\varepsilon g' f(x,H_\varepsilon).
$$
其中 $|f(x,H_\varepsilon)-f_0|\le \varepsilon L_yG_0$，故第一条成立。第二条是固定 $x$，对 $y$ 自 $h(x)$ 到 $h(x)+\varepsilon g(x)$ 作一阶 Taylor 展开，用二阶导数界限制余项。前一条是把快方程除以 $\varepsilon$ 后读到的图残差；第二条是修正的慢速度与直接在图上算出的慢速度之差，它们并非同一个量。

**定理 5.3（二阶慢误差及准备条件）。** 在定义 5.1 的条件下，进一步取 $0<\varepsilon\le1$ 且 $\varepsilon B L_y\le a/2$。设 $(x,y)$ 是式（4.1）的完整解，$z$ 是式（5.2）的慢解。令 $w=y-H_\varepsilon(x)$、$w_0=y_0-H_\varepsilon(x_0)$。则
$$
|w(t)|\le
 |w_0| e^{-at/(2\varepsilon)}+\frac{2K\varepsilon^2}{a}
 \bigl(1-e^{-at/(2\varepsilon)}\bigr)
\tag{5.6}
$$
且对所有 $t\ge0$，
$$
|x(t)-z(t)|\le e^{L_*t}
\left[\frac{2L_y}{a}\varepsilon |w_0|
+\varepsilon^2t\left(C+\frac{2L_yK}{a}\right)\right].
\tag{5.7}
$$
另外，$|y(t)-H_\varepsilon(z(t))|\le|w(t)|+B|x(t)-z(t)|$。因此在固定有限时间窗中，若 $w_0=O(\varepsilon)$，慢误差为 $O(\varepsilon^2)$；此时快误差在 $t\ge(2\varepsilon/a)\log(1/\varepsilon)$ 后也为 $O(\varepsilon^2)$。若 $w_0=O(\varepsilon^2)$，快误差从 $t=0$ 起已有这一阶；若 $|w_0|$ 仅有常数上界，式（5.7）一般只能给 $O(\varepsilon)$。

**证明。** 对 $w$ 求导，使用式（4.1）并把 $y=H_\varepsilon(x)+w$ 代入，得到
$$
\dot w=-\frac{a}{\varepsilon}w-R_\varepsilon(x)
 -H_\varepsilon'(x)\bigl(f(x,H_\varepsilon(x)+w)-f(x,H_\varepsilon(x))\bigr).
$$
末项括号等于 $A(t) w$，其中
$$
A(t)=\int_0^1 f_y(x(t),H_\varepsilon(x(t))+\theta w(t))\,d\theta
$$
在 $w=0$ 时也有定义，且 $|A(t)|\le L_y$。所以 $\dot w=-\gamma(t)w-R_\varepsilon(x(t))$，其中 $\gamma=a/\varepsilon+H_\varepsilon'(x)A$。由小参数条件，
$$
\gamma(t)\ge a/\varepsilon-BL_y\ge a/(2\varepsilon).
$$
用积分因子且用命题 5.2 的第一条控制强迫项，得到式（5.6）：卷积的质量最多为 $2\varepsilon(1-e^{-at/(2\varepsilon)})/a$，而强迫项最多为 $\varepsilon K$。

对于慢速度，先将 $f(x,y)$ 换为 $f(x,H_\varepsilon(x))$，代价至多 $L_y|w|$；再换成 $f_0(x)+\varepsilon f_1(x)$，代价至多 $C\varepsilon^2$；最后把 $x$ 换成 $z$，代价至多 $L_*|x-z|$。两慢变量初值相同，因此按定理 4.2 中相同的积分不等式，
$$
|x(t)-z(t)|\le
\int_0^t e^{L_*(t-s)}\bigl(L_y|w(s)|+C\varepsilon^2\bigr)\,ds .
$$
将指数增长因子统一换成 $e^{L_*t}$，并在式（5.6）中，对第一项积分用上界 $2\varepsilon |w_0|/a$、对第二项用 $2K\varepsilon^2 t/a$，即得式（5.7）。快误差比较来自 $H_\varepsilon$ 的 Lipschitz 界。最后，要求 $t\ge(2\varepsilon/a)\log(1/\varepsilon)$ 正好保证 $e^{-at/(2\varepsilon)}\le\varepsilon$，各个阶数随即由两条估计得到。

这个结论中有两个不同的“初值够好”。初始离图为 $O(\varepsilon)$ 时，它对慢变量的累积影响已经是 $O(\varepsilon^2)$；但快变量在 $t=0$ 的误差仍可能就是 $O(\varepsilon)$。要求快变量同步达到二阶，必须等短层过去，或一开始就把初值放得更贴近图。

**例题 5.4（快变量滞后使慢速度变小）。** 取 $a=1$、$h(x)=x$、$f(x,y)=\sin y$。由式（5.1），
$$
f_0(x)=\sin x,\quad g(x)=-\sin x,\quad f_1(x)=-\cos x\sin x .
$$
若 $x_0=\pi/4$ 且 $y_0=x_0-\varepsilon/\sqrt2$，则 $w_0=0$，修正慢解的初速度为 $z'(0)=1/\sqrt2-\varepsilon/2$。真实的初速度是 $\sin(\pi/4-\varepsilon/\sqrt2)$，Taylor 展开也给 $1/\sqrt2-\varepsilon/2+O(\varepsilon^2)$，所以修正项确实在补偿实际的滞后。这里可取 $M=H=L_y=M_{yy}=1$，$H_2=L_x=M_{xy}=0$，所以 $G_0=G_1=1$、$B=2$、$K=2$、$C=1/2$、$L_*=3$。对 $0<\varepsilon\le1/4$，式（5.6）–（5.7）给出 $|w(t)|\le4\varepsilon^2$ 和 $|x(t)-z(t)|\le(9/2)e^{3t}t\varepsilon^2$，不必等到快层过去。

一阶图的构造利用了明确的线性回复力 $-a(y-h(x))$，且这里得到的是固定时段的误差控制。若回复力可能变号，或者想把这条图替换成真正不变的图，再推到任意长时间，就需要其他条件，不能只凭形式上一阶相消。

## 习题

<div data-mb-exercise="ch05-ex01">

**练习 5.1（只用原代数目标准备初值）。** 取 $a=2$、$h(x)=x$、$f(x,y)=\tanh y$。求 $g$、$f_1$ 和 $H_\varepsilon$。若取 $y_0=h(x_0)$，求 $w_0$，并说明在哪些时段可以由定理 5.3 保证慢、快近似的二阶精度。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（用一个精确慢特征值作对照）。** 在线性模型 $\dot x=y,\ \varepsilon\dot y=x-y$ 中，令 $r_+>0$ 为 $\varepsilon r^2+r-1=0$ 的正根。证明 $0\le r_+-(1-\varepsilon)\le2\varepsilon^2$。若 $y_0=r_+x_0$，写出精确慢运动和形式一阶修正的慢运动，直接用指数函数证明固定时间窗内两者相差 $O(\varepsilon^2)$。这里的 $f(x,y)=y$ 无全局有界性，不直接套用定理 5.3。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（把二阶误差的常数算出来）。** 取 $a=2$、$f(x,y)=\cos x+\sin y$、$h(x)=\sin x$ 和 $(x_0,y_0)=(0,0)$。给出式（5.3）–（5.4）的一组有效常数，以及允许的 $\varepsilon$ 范围。求 $w_0$，然后分别写出定理 5.3 对 $|w(t)|$ 与 $|x(t)-z(t)|$ 的显式界。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（初始层留给慢方程一个初值修正）。** 取 $a=1$、$h\equiv0$、$f(x,y)=\sin y$、$(x_0,y_0)=(0,1)$。先求 $x(t)$ 的积分表达式，说明只修图而不改慢初值，为什么不能达到二阶慢误差。再令 $I=\int_0^1(\sin s)/s\,ds$（$s=0$ 处作连续延拓），证明常值慢近似 $\varepsilon I$ 在 $t\ge\varepsilon\log(1/\varepsilon)$ 时有 $O(\varepsilon^2)$ 误差，并说明它在 $t=0$ 的代价。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（改正函数不是随便选的）。** 保持本章的 $f,h,a$，设 $k$ 是与 $\varepsilon$ 无关且 $k,k'$ 有界的连续可微函数。用试探慢图 $q_\varepsilon=h+\varepsilon k$ 替换 $H_\varepsilon$，写出除以 $\varepsilon$ 后的图残差。如果这个残差在全实轴上一致为 $O(\varepsilon)$，证明必须有 $k=g$。

</div>
