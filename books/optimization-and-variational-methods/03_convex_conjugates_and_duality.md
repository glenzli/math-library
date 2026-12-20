# 第三章　凸共轭与弱对偶

在实轴上最小化 $\frac12(x-2)^2+|x|$ 时，能不能先把两项分别最小化？平方项在 $x=2$ 处取到最小值，绝对值项却在 $x=0$ 处取到最小值。把两个最小值相加，只得到一个下界 $0$。试取 $x=1$，原式等于 $3/2$，但试算只说明最小值不会更大，还不能排除别处有更小的值。

要补上这个下界，可以用直线 $x\mapsto x$ 从下方托住绝对值函数。由 $|x|\ge x$，原式不小于 $\frac12(x-2)^2+x=\frac12(x-1)^2+\frac32$。当 $x=1$ 时，直线与绝对值函数相接，平方项也恰好为零，所以 $3/2$ 就是最小值。换用另一条同样合法的下界 $|x|\ge -x$，配方后却只得到 $-5/2$。可见，找到一条下界还不够，斜率选得怎样也很重要。给定一个斜率，能把直线抬到多高？怎样选斜率，才能让两项合起来给出尽可能好的下界？

## 给定斜率，求最高的仿射下界

以下使用有限维实空间 $\mathbb R^r$ 和标准内积 $\langle\cdot,\cdot\rangle$。多维空间中的斜率用向量表示，直线下界则换成仿射函数。

**定义 3.1（有效定义域与真凸函数）。** 对 $h:\mathbb R^r\to(-\infty,+\infty]$，称 $\operatorname{dom}h=\{x\in\mathbb R^r:h(x)<+\infty\}$ 为它的**有效定义域**。若 $\operatorname{dom}h$ 是凸集，且对任意 $x,z\in\operatorname{dom}h$ 和 $t\in[0,1]$，
$$
h((1-t)x+tz)\le (1-t)h(x)+t h(z),
$$
则称 $h$ 为凸函数。称函数为**真（proper）**，是指它不取 $-\infty$，且有效定义域非空。在这里的取值约定下，第一条已由取值范围保证。

把不允许的点赋值为 $+\infty$，可以把约束写进函数。例如，非空凸集 $C\subseteq\mathbb R^r$ 的示性函数
$$
\delta_C(x)=
\begin{cases}
0,&x\in C,\\
+\infty,&x\notin C
\end{cases}
$$
是真凸函数：它的有效定义域是 $C$，而凸性不等式在 $C$ 内两边都为零。最小化一个函数时加上 $\delta_C$，就把有限值的候选点限制在了 $C$ 内。这里不要求 $C$ 是闭集。

现在固定斜率 $u\in\mathbb R^r$。要使 $\langle u,z\rangle-c$ 在所有点都不超过 $h(z)$，常数 $c$ 必须不小于每一个差值 $\langle u,z\rangle-h(z)$，其中只需考虑 $z\in\operatorname{dom}h$。域外的函数值是 $+\infty$，不会限制这条仿射下界。由于截距是 $-c$，要抬高下界，就要让 $c$ 尽可能小。

**定义 3.2（Fenchel 共轭）。** 真凸函数 $h:\mathbb R^r\to(-\infty,+\infty]$ 的 Fenchel 共轭是
$$
h^*(u)=\sup_{z\in\operatorname{dom}h}
\{\langle u,z\rangle-h(z)\},\qquad u\in\mathbb R^r.
$$

有效定义域非空，所以上确界至少不小于其中某一项的有限值，不会是 $-\infty$。若 $h^*(u)$ 有限，最高的仿射下界就是 $z\mapsto\langle u,z\rangle-h^*(u)$：这个常数足以压住所有差值，而任何更小的常数都会漏掉至少一个差值。这不要求上确界由某个 $z$ 取到。若 $h^*(u)=+\infty$，这个斜率就没有有限截距可用。例如 $h\equiv0$ 时，只有斜率 $u=0$ 可用；对 $u\ne0$，取 $z=tu$ 并让 $t\to+\infty$，便知 $h^*(u)=+\infty$。

共轭本身也是凸函数。事实上，若 $h^*(u_0),h^*(u_1)$ 都有限，则对每个 $z\in\operatorname{dom}h$ 和 $t\in[0,1]$，
$$
\langle (1-t)u_0+t u_1,z\rangle-h(z)
\le (1-t)h^*(u_0)+t h^*(u_1).
$$
对 $z$ 取上确界，说明中间斜率的共轭值仍有限，并给出所需的凸性不等式。

## 下界何时接触函数

**定义 3.3（次梯度）。** 对于 $x\in\operatorname{dom}h$，若向量 $u$ 满足
$$
h(z)\ge h(x)+\langle u,z-x\rangle
\qquad\text{对所有 }z\in\operatorname{dom}h,
$$
就称 $u$ 为 $h$ 在 $x$ 处的**次梯度**。所有这样的向量组成集合 $\partial h(x)$；对 $x\notin\operatorname{dom}h$，约定 $\partial h(x)=\varnothing$。次梯度描述的是在 $x$ 处接触函数的一条全局仿射下界，不要求 $h$ 在 $x$ 处可微，也不要求 $x$ 附近的点都在有效定义域内。

**命题 3.1（Fenchel–Young 不等式）。** 设 $h:\mathbb R^r\to(-\infty,+\infty]$ 为真凸函数。对任意 $x,u\in\mathbb R^r$，
$$
h(x)+h^*(u)\ge \langle u,x\rangle.
$$
等号成立当且仅当 $u\in\partial h(x)$。取等号时，$h(x)$ 与 $h^*(u)$ 都有限。

**证明。** 若 $x\notin\operatorname{dom}h$，左边为 $+\infty$，而右边有限。若 $x\in\operatorname{dom}h$，在定义共轭的上确界中代入 $z=x$，得到 $h^*(u)\ge\langle u,x\rangle-h(x)$，移项即为所求。

在后一种情形下，等号意味着上确界正好等于 $\langle u,x\rangle-h(x)$，也就是每个 $z\in\operatorname{dom}h$ 都满足 $\langle u,z\rangle-h(z)\le\langle u,x\rangle-h(x)$。重排便得到次梯度不等式。反过来，若 $u\in\partial h(x)$，同一不等式说明上确界不超过 $\langle u,x\rangle-h(x)$，而 $z=x$ 给出了这个值，故取等号。

## 让两项的斜率相消

设 $f:\mathbb R^n\to(-\infty,+\infty]$ 和 $g:\mathbb R^m\to(-\infty,+\infty]$ 都是真凸函数，$B:\mathbb R^n\to\mathbb R^m$ 是线性映射。记 $B^\top$ 为它的转置，满足 $\langle y,Bx\rangle=\langle B^\top y,x\rangle$。原问题是最小化 $P(x)=f(x)+g(Bx)$，原可行集及原问题值记作
$$
X=\{x\in\operatorname{dom}f:Bx\in\operatorname{dom}g\},
\qquad p=\inf_{x\in X}P(x).
$$
这里先写下确界，因为未必存在最小点。若 $X=\varnothing$，约定 $p=+\infty$。

开头的做法是先替绝对值项找下界。这里同样先固定 $y\in\operatorname{dom}g^*$，把 $Bx$ 代入 $g$ 的仿射下界：
$$
P(x)\ge f(x)+\langle B^\top y,x\rangle-g^*(y).
$$
这一步用的是 $g$ 所在空间 $\mathbb R^m$ 中的斜率 $y$；拉回到 $x$ 所在的空间，斜率变成 $B^\top y$，不需要 $B$ 可逆。右边在整个 $\operatorname{dom}f$ 上都可计算。即使有些点不满足 $Bx\in\operatorname{dom}g$，把它们也纳入右边的下确界只会使下界降低。由共轭的定义，
$$
\inf_{x\in\operatorname{dom}f}
\{f(x)+\langle B^\top y,x\rangle\}
=-f^*(-B^\top y).
$$
因此 $f$ 一侧要考察的斜率是 $-B^\top y$，正好和替代 $g(Bx)$ 所产生的斜率相消。

若 $g^*(y)=+\infty$，第一步没有可代入的有限仿射下界。若 $g^*(y)$ 有限而 $f^*(-B^\top y)=+\infty$，第二步只能给出 $-\infty$。把能给出有限下界的 $y$ 收集起来。

**定义 3.4（对偶问题）。** 对偶可行集 $Y$、对偶目标 $D$ 及对偶值 $d$ 定义如下。
$$
\begin{aligned}
Y&=\{y\in\operatorname{dom}g^*:-B^\top y\in\operatorname{dom}f^*\},\\
D(y)&=-\bigl(f^*(-B^\top y)+g^*(y)\bigr),\\
d&=\sup_{y\in Y}D(y).
\end{aligned}
$$
在 $Y$ 外令 $D(y)=-\infty$，并约定 $\sup\varnothing=-\infty$。这里说原问题或对偶问题有最优解，均要求相应的点可行。

**命题 3.2（弱对偶与等号判据）。** 设 $f:\mathbb R^n\to(-\infty,+\infty]$、$g:\mathbb R^m\to(-\infty,+\infty]$ 为真凸函数，$B:\mathbb R^n\to\mathbb R^m$ 线性。按上述方式定义 $p,d,X,Y,P,D$，允许 $X$ 或 $Y$ 为空。则 $d\le p$。对 $x\in X$、$y\in Y$，有 $P(x)=D(y)$ 当且仅当
$$
-B^\top y\in\partial f(x),\qquad y\in\partial g(Bx).
$$
此时 $x,y$ 分别是原问题与对偶问题的最优解，且 $p=d$ 为有限值。

**证明。** 对 $x\in X$、$y\in Y$，下式各项都有限。利用转置关系消去内积项之和，得到
$$
\begin{aligned}
P(x)-D(y)
={}&\bigl[f(x)+f^*(-B^\top y)-\langle -B^\top y,x\rangle\bigr]\\
&+\bigl[g(Bx)+g^*(y)-\langle y,Bx\rangle\bigr].
\end{aligned}
$$
两个括号都是 Fenchel–Young 不等式中的非负差值，所以 $D(y)\le P(x)$。若 $X,Y$ 都非空，先固定 $y$ 对 $x\in X$ 取下确界，再对 $y\in Y$ 取上确界，便得 $d\le p$。若 $X$ 为空，则 $p=+\infty$；若 $Y$ 为空，则 $d=-\infty$。在这两种情形下不等式也成立。

两个非负差值之和为零，恰在两项各自为零时成立。由命题 3.1，这等价于所列的两个次梯度条件。此时 $D(y)\le d\le p\le P(x)=D(y)$，所以两边都取到了最优值。

即使不能使两个差值都为零，只要有一对可行点，就知道 $p$ 落在 $[D(y),P(x)]$ 内。这个区间的宽度给出了 $P(x)-p$ 的上界：不必先求出最小值，也能判断一次试算离它至多有多远。

## 二次项加绝对值：算出最好的下界

**例 3.1。** 设 $a\in\mathbb R$、$\lambda\ge0$，求
$$
\inf_{x\in\mathbb R}\left\{\tfrac12(x-a)^2+\lambda|x|\right\}
$$
及其对偶值，并找出使原、对偶目标值相等的点。

**解。** 取 $B$ 为恒等映射，$f(x)=\frac12(x-a)^2$，$g(t)=\lambda|t|$。对任意 $u\in\mathbb R$，配方得到
$$
ux-\tfrac12(x-a)^2
=au+\tfrac12u^2-\tfrac12(x-a-u)^2.
$$
于是 $f^*(u)=au+\frac12u^2$，上确界在 $x=a+u$ 处取到。对 $g$，若 $|y|\le\lambda$，则 $yt-\lambda|t|\le0$，且 $t=0$ 时等于零；若 $|y|>\lambda$，让 $t$ 与 $y$ 同号且 $|t|\to+\infty$，差值便趋于 $+\infty$。所以
$$
g^*(y)=
\begin{cases}
0,& |y|\le\lambda,\\
+\infty,& |y|>\lambda.
\end{cases}
$$

对偶问题是在 $[-\lambda,\lambda]$ 上最大化
$$
D(y)=ay-\tfrac12y^2=\tfrac12a^2-\tfrac12(y-a)^2.
$$
最大点是区间内离 $a$ 最近的点 $y_*=\min\{\lambda,\max\{-\lambda,a\}\}$：若 $a$ 在区间内，距离可取零；若 $a$ 在区间外，向靠近 $a$ 的端点移动会严格缩短距离。

对可行的 $y$，第一项的 Fenchel–Young 等号要求 $x=a-y$，第二项则要求 $\lambda|x|=yx$。后者在 $x>0$ 时要求 $y=\lambda$，在 $x<0$ 时要求 $y=-\lambda$，在 $x=0$ 时对所有可行的 $y$ 成立。取 $x_*=a-y_*$，两项同时取等号：当 $|a|\le\lambda$ 时 $x_*=0$；当 $a$ 越过右端点或左端点时，$x_*$ 分别为正或负，而 $y_*$ 正好停在相应端点。于是
$$
p=P(x_*)=D(y_*)=d=
\begin{cases}
\tfrac12a^2,& |a|\le\lambda,\\
\lambda|a|-\tfrac12\lambda^2,& |a|>\lambda.
\end{cases}
$$
$y_*$ 是唯一的对偶最优点，而原最优点必须满足 $x=a-y_*$，所以也唯一。若 $\lambda=0$，区间缩为 $\{0\}$，公式给出 $y_*=0$、$x_*=a$。开头的计算则对应 $a=2,\lambda=1$。

## 边界上的值可能留下间隙

**例 3.2。** 在实轴上取 $B$ 为恒等映射、$f=\delta_{\{0\}}$，并令
$$
g(t)=
\begin{cases}
+\infty,&t<0,\\
1,&t=0,\\
0,&t>0.
\end{cases}
$$
函数 $g$ 是真凸的：有效定义域是 $[0,+\infty)$，两个域内点的严格凸组合若为正，函数值为零，不超过端点函数值的加权平均；若组合为零，则两个端点都是零。

原问题只能取 $x=0$，故 $p=1$。由于 $f^*\equiv0$，只需计算 $g^*$。在 $t=0$ 处，$yt-g(t)=-1$；在 $t>0$ 时，这个差值等于 $yt$。对 $y\le0$，正半轴上的上确界为 $0$（让 $t\downarrow0$）；对 $y>0$，上确界为 $+\infty$。因此 $D(y)=0$ 对所有 $y\le0$ 成立，$d=0$。两边都取到了最优值，仍有 $d<p$。

这里的障碍在于，任何在正半轴上不超过零的仿射函数，到了 $0$ 处也不可能为正。把 $g(0)$ 抬到 $1$，并不能抬高这些下界。当 $p,d$ 都有限时，$p-d$ 称为**对偶间隙**。弱对偶确定了它的符号；强对偶要进一步研究哪些附加条件能保证间隙为零。即使值相等，最优值是否取到仍须另行判断。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　设 $\alpha\le\beta$，$h=\delta_{[\alpha,\beta]}$。求 $h^*$，并写出使 Fenchel–Young 不等式取等号的所有 $(x,u)$。若 $\alpha<\beta$，把闭区间换成开区间 $(\alpha,\beta)$，共轭和等号条件各有什么变化？

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　把约束问题 $\min\{\frac12(x_1^2+x_2^2):x_1+2x_2=3\}$ 写成 $f(x)+g(Bx)$ 的形式。手算共轭，求原、对偶最优点及最优值，并用等号判据核对。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　取 $f_c(x_1,x_2)=\frac12x_1^2+cx_2$，其中 $c\in\mathbb R$，并令 $B(x_1,x_2)=x_1$、$g(t)=\frac12(t-1)^2$。求 $f_c^*,g^*$。分别在 $c=0$ 与 $c\ne0$ 时，求对偶可行集、原与对偶的值，并说明哪些点取到最优值。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　设 $B:\mathbb R\to\mathbb R$ 为零映射，$f(x)=\frac12(x-1)^2$，$g=\delta_{(a,+\infty)}$，其中 $a\in\mathbb R$。分别在 $a<0$、$a=0$ 和 $a>0$ 时求 $X,Y,p,d$，并指出原问题不可行时，对偶目标是否一定无上界。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　设 $B$ 为实轴上的恒等映射，$f=\delta_{\{0\}}$，$g(t)=-\sqrt t$（$t\ge0$），而 $t<0$ 时 $g(t)=+\infty$。验证 $g$ 为真凸函数，求 $g^*$ 和原、对偶值。对偶上确界是否取到？用 $\partial g(0)$ 解释这个结果。

</div>
