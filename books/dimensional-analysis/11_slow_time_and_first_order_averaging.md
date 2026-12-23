# 第十一章　快振动留着不管，能不能先算慢变化

一条信号可能每秒来回许多次，但它每一圈的净收益很小。若每一步都沿原方程去看，短期振动会遮住多年才积累起来的趋势。对于每次周期的净更新都很小而周期本身固定的系统，可以先平均一圈，再计算慢时间上的变化。这要求证明被删除的振动在慢时间内没有偷偷留下同等量级的影响。

## 11.1 怎样定义快时间和慢时间

考虑
$$
\dot x_\epsilon(t)=\epsilon f(t,x_\epsilon(t)),\qquad x_\epsilon(0)=x_0,\qquad 0<\epsilon\le1,
\tag{11.1}
$$
其中对每个固定状态 $x$，$f(t,x)$ 关于 $t$ 有周期 $P$，且 $P$ 不随 $\epsilon$ 改变。在一个快周期内状态只会变化 $O(\epsilon)$，因此先冻结 $x$，定义
$$
\bar f(x)=\frac1P\int_0^P f(s,x)\,ds .
$$
平均方程在慢时间 $\tau=\epsilon t$ 中是 $dz/d\tau=\bar f(z)$。为了直接与原轨道在同一时刻比较，记 $z_\epsilon(t)$ 为 $\dot z_\epsilon=\epsilon\bar f(z_\epsilon)$、$z_\epsilon(0)=x_0$ 的解。上面这两种写法是同一方程的两种时间标尺。

## 11.2 删掉的快项有一个有界原函数

**定理 11.1（固定周期的一阶平均）。** 设 $f$ 连续、对状态可连续微分，并且 $\|f\|\le M,\|D_xf\|\le K$ 在整个时空一致成立。对任意固定 $L>0$，
$$
\sup_{0\le t\le L/\epsilon}\|x_\epsilon(t)-z_\epsilon(t)\|
\le \epsilon\,(2PM+2PKML)e^{KL}.
\tag{11.2}
$$
若只在某个共同凸球中有这两个界，只要两条轨道在所讨论的整段时间内均留在其中，同样的估计成立，可以将 $M,K$ 取为该球上的上界。

**证明。** 全局假设下，连续且全局 Lipschitz 的向量场给解的唯一性，速度有界使解在任意有限时间都能延拓。定义
$$
H(t,x)=\int_0^t\bigl(f(s,x)-\bar f(x)\bigr)\,ds.
$$
被积函数整周期积分为零，故 $H$ 关于 $t$ 仍是 $P$ 周期，且 $\|H\|\le2PM$。对 $x$ 微分，使用同样的周期抵消，得到 $\|D_xH\|\le 2PK$。沿 $x_\epsilon$ 应用链式法则，便有
$$
\begin{aligned}
\epsilon\int_0^t \bigl(f(s,x_\epsilon(s))-\bar f(x_\epsilon(s))\bigr)\,ds
&=\epsilon H(t,x_\epsilon(t))\\
&\quad-\epsilon^2\int_0^t D_x H(s,x_\epsilon(s)) f(s,x_\epsilon(s))\,ds .
\end{aligned}
$$
初始项消失是因为 $H(0,x)=0$。左边正是删去快振动对状态积分造成的误差；在 $t\le L/\epsilon$ 时，右边两项合起来至多为 $\epsilon(2PM+2PKML)$。两方程相减后，剩余差由
$\epsilon K\int_0^t\|x_\epsilon(s)-z_\epsilon(s)\|\,ds$ 控制，因为 $\bar f$ 的 Lipschitz 常数不超过 $K$。对这个积分不等式用 Grönwall 即得（11.2）。用共同凸球时，状态差的割线仍在球内，以上每一处界同样有效。

不能把这个结论延伸为「平均方程和原方程永远接近」。$L$ 是固定慢时间窗口；常数含 $e^{KL}$。若快周期也随参数增长，控制 $H$ 的常数本身可能变大，此时即使每个周期平均真是零，删掉的项也可能在所关心的窗口里累积成常量误差。这一点可以在练习 11.5 直接看到。

## 11.3 弹簧摆得仍快，阻尼振幅变得很慢

**例题 11.2（旋转坐标中的弱阻尼）。** 对 $q''+2\epsilon\gamma q'+q=0$、$\gamma\ge0$，原状态 $X=(q,q')^{\mathsf T}$ 即使在 $\epsilon=0$ 也在旋转，不能直接套（11.1）。令
$$
R(t)=
\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix},
\qquad X(t)=R(t)u(t),\qquad
D=\begin{pmatrix}0&0\\0&-2\gamma\end{pmatrix}.
$$
$R$ 正是无阻尼方程的转移矩阵；求导消掉那一份旋转后，
$$
u'=\epsilon R(-t)DR(t)u.
$$
系数是周期为 $\pi$ 的矩阵。它是 $-2\gamma$ 乘上旋转方向 $R(-t)(0,1)^{\mathsf T}$ 的正交投影；对一个周期平均，两个对角元各平均为 $1/2$，交叉项平均为零。所以平均矩阵为 $-\gamma I$，平均解为 $e^{-\epsilon\gamma t}u(0)$。原旋转坐标的范数不增，因为系数矩阵半负定；平均解也同样。这两条估计让我们能在固定球上应用（11.2），不必假定线性向量场全局有界。乘回正交矩阵并取第一坐标，得
$$
q(t)=e^{-\epsilon\gamma t}\bigl(q(0)\cos t+q'(0)\sin t\bigr)+O(\epsilon),
\qquad 0\le t\le L/\epsilon .
$$
阻尼衰减发生在慢时间 $\tau$ 上，$\cos t,\sin t$ 仍然保留。一般的平均方法与更长时间行为可参阅 [Sanders、Verhulst 与 Murdock 关于周期平均的专著](https://doi.org/10.1007/978-0-387-48918-6)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**11.1** 取 $f(t,x)=1+\sin t$。写出原解与平均解，求两者在全体 $t\ge0$ 上的最大距离，并比较它与任意固定慢时间窗口上的量级。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 取 $f(t,x)=\sin t\,\tanh x$，证明平均解恒为初值。利用 $\sinh x_\epsilon$ 的方程证明，对所有 $t\ge0$ 都有 $|x_\epsilon(t)-x_0|\le2\epsilon$。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 取例题 11.2 的初值 $q(0)=1,q'(0)=0$ 和固定的 $\gamma>0$。从常系数方程显式求解，直接检验它与 $e^{-\epsilon\gamma t}\cos t$ 在 $0\le t\le L/\epsilon$ 上只差 $O(\epsilon)$。

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 把例题改成无阻尼但刚度弱变动的 $q''+(1+\epsilon\cos2t)q=0$。沿用同一个 $R(t)$，求旋转坐标的平均矩阵。对 $u(0)=(1,-1)^{\mathsf T}$，给出固定慢时间窗口上的近似，并说明为什么（11.2）没有因此保证全时域的指数增长。

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 允许周期随 $\epsilon$ 变化。取 $x'=\epsilon\cos(\epsilon t)$、$x(0)=0$，每个周期平均仍为零。求在 $t=\pi/(2\epsilon)$ 处与常值平均解的差，并说明定理的证明在哪一步不能得到统一的 $O(\epsilon)$。

</div>
