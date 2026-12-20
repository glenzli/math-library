# 第一章　小参数前的导数能直接删掉吗

让 $x$ 从 $1$ 出发，让 $y$ 从 $0$ 出发。随后，$x$ 按 $x'=-x$ 衰减，$y$ 则按 $\varepsilon y'+y=x$ 追向此刻的 $x$。如果 $\varepsilon$ 很小，最省事的想法是删掉带小参数的那一项，只留下 $y=x$。可这会把 $y$ 的起点从 $0$ 改成 $1$。再看未删项的方程，起步时恰好有 $y'(0)=1/\varepsilon$。系数虽小，乘上的斜率却很大。

这并不意味着简化毫无用处。也许起点造成的误差消失得很快，等到某个固定的正时刻再观察，两条曲线就已经很接近了。但如果从起点就开始记录，还能用同一条近似曲线吗？这两个问题的区别在于：我们不只要算某一时刻的误差，还要问，在允许观察的整段时间里，误差最大能有多大。

## 1.1 删掉一项以后，哪个初值还在

取固定的实数 $x_0,y_0$，它们不随 $\varepsilon$ 改变。对每个 $0<\varepsilon\le 1/2$，考虑 $t\ge 0$ 上的初值问题
$$
\begin{cases}
x_\varepsilon'=-x_\varepsilon, & x_\varepsilon(0)=x_0,\\
\varepsilon y_\varepsilon'+y_\varepsilon=x_\varepsilon,
& y_\varepsilon(0)=y_0.
\end{cases}
\tag{1.1}
$$
下标 $\varepsilon$ 用来标明所比较的是哪一个参数下的解。撇号表示对 $t$ 求导，在 $t=0$ 处取右导数。第一式不含 $y_\varepsilon$，所以可以先求 $x_\varepsilon$，再把它作为第二式的已知右端。

**定义 1.1（外解与初值相容）。** 对于模型 (1.1)，把第二式换成代数关系 $y=x$，保留第一式及初值 $x(0)=x_0$。所得解称为**外解**，记为
$$
x_{\mathrm{out}}(t)=x_0e^{-t},\qquad
y_{\mathrm{out}}(t)=x_0e^{-t},\qquad t\ge 0.
\tag{1.2}
$$
若 $y_0=x_0$，称原初值与外解相容；若 $y_0\ne x_0$，称初值不相容。

式 (1.2) 的第一分量来自 $(e^t x)'=0$，第二分量随即由 $y=x$ 决定。删项改变了第二式的类型：它不再描述 $y$ 如何从一个独立的起点出发，而是直接规定每一时刻的 $y$ 值。因此，外解在 $t=0$ 虽然有定义，却没有余地再去满足一个任意给定的 $y_0$。称它为外解也不是预先断言它处处接近原解；近似在哪段时间成立，要由误差来判断。

## 1.2 精确解中的两个指数

**命题 1.2（精确解）。** 对任意固定的 $x_0,y_0\in\mathbb R$ 和每个 $0<\varepsilon\le 1/2$，初值问题 (1.1) 在 $[0,\infty)$ 上有唯一的连续可微解。对所有 $t\ge 0$，
$$
\begin{aligned}
x_\varepsilon(t)&=x_0e^{-t},\\
y_\varepsilon(t)&=\frac{x_0}{1-\varepsilon}e^{-t}
 +\left(y_0-\frac{x_0}{1-\varepsilon}\right)e^{-t/\varepsilon}.
\end{aligned}
\tag{1.3}
$$

**证明。** 由 (1.1) 的第一式和乘积法则，$(e^t x_\varepsilon(t))'=0$，所以 $e^t x_\varepsilon(t)$ 恒等于初值 $x_0$。代入第二式，除以 $\varepsilon$，再乘以 $e^{t/\varepsilon}$，得到
$$
\frac{d}{dt}\bigl(e^{t/\varepsilon}y_\varepsilon(t)\bigr)
=\frac{x_0}{\varepsilon}e^{(1/\varepsilon-1)t}.
$$
由微积分基本定理，从 $0$ 积分到 $t$ 得
$$
e^{t/\varepsilon}y_\varepsilon(t)-y_0
=\frac{x_0}{\varepsilon}\,
 \frac{e^{(1/\varepsilon-1)t}-1}{1/\varepsilon-1}.
$$
由于 $1/\varepsilon-1\ge 1$，分母不为零。整理即得 (1.3)，所以任何解都只能取这个形式。

反过来，(1.3) 给出的两个函数连续可微，在 $t=0$ 取值分别为 $x_0,y_0$。代回第二式时，$e^{-t/\varepsilon}$ 那一项在 $\varepsilon y_\varepsilon'+y_\varepsilon$ 中相消，$e^{-t}$ 那一项的系数乘上 $1-\varepsilon$ 后正好是 $x_0$。第一式由 $x_\varepsilon=x_0e^{-t}$ 直接满足。这也验证了解的存在。

两个指数的区别在起步时最容易看出来。$e^{-t}$ 从 $1$ 降到 $e^{-1}$ 要用一个时间单位，$e^{-t/\varepsilon}$ 只用 $\varepsilon$ 个时间单位。对固定的 $t>0$，后一个指数会随 $\varepsilon$ 减小而趋于零；但无论 $\varepsilon$ 多小，它在 $t=0$ 都等于 $1$。能不能不管这个快项，还得看它的系数和所选的观察区间。

## 1.3 外解从什么时候起可靠

若观察时刻可以在一段区间里任意挑选，那么逐个时刻证明误差变小还不够。最难近似的时刻可能随着 $\varepsilon$ 一起移动。为此，我们把同一区间内的误差放在一起比较。

**定义 1.3（一致误差）。** 设 $I\subseteq[0,\infty)$ 是非空区间，$f_\varepsilon,g_\varepsilon$ 是定义在 $I$ 上、差值有界的实函数。记
$$
\|f_\varepsilon-g_\varepsilon\|_{\infty,I}
=\sup_{t\in I}|f_\varepsilon(t)-g_\varepsilon(t)|.
$$
若这个上确界在 $\varepsilon\downarrow0$ 时趋于零，就说误差在 $I$ 上一致趋零。若存在与 $t,\varepsilon$ 无关的常数 $C\ge0$ 和 $\varepsilon_*\in(0,1/2]$，使上述上确界对所有 $0<\varepsilon\le\varepsilon_*$ 都不超过 $C\varepsilon$，就说误差在 $I$ 上一致为 $O(\varepsilon)$。常数可以依赖初值及所选的区间。

上确界不要求在某个时刻取到，所以也可以用它衡量整个半无限区间上的误差。这里 $x_\varepsilon=x_{\mathrm{out}}$，若用两个分量的绝对误差中较大的一个来衡量解的误差，只需计算 $y$ 分量。记 $d=y_0-x_0$，将 (1.3) 减去 (1.2) 并整理，得到
$$
E_\varepsilon(t):=y_\varepsilon(t)-y_{\mathrm{out}}(t)
=d e^{-t/\varepsilon}
 +\frac{\varepsilon x_0}{1-\varepsilon}
  \bigl(e^{-t}-e^{-t/\varepsilon}\bigr).
\tag{1.4}
$$
这样拆开以后，第一项直接记录初值差，第二项的系数则自带一个 $\varepsilon$。

**命题 1.4（固定正时间以后的外解误差）。** 设 $x_0,y_0\in\mathbb R$ 固定，$E_\varepsilon$ 是 (1.4) 中原解与外解的 $y$ 分量之差。对每个固定的 $\delta>0$ 和每个 $0<\varepsilon\le 1/2$，
$$
\|E_\varepsilon\|_{\infty,[\delta,\infty)}
\le |d|e^{-\delta/\varepsilon}+2|x_0|\varepsilon
\le \left(2|x_0|+\frac{|d|}{\delta}\right)\varepsilon .
$$

**证明。** 因为 $1/\varepsilon\ge 2$，对 $t\ge0$ 有 $0\le e^{-t}-e^{-t/\varepsilon}\le1$。又因 $1-\varepsilon\ge1/2$，式 (1.4) 给出
$$
|E_\varepsilon(t)|\le |d|e^{-t/\varepsilon}+2|x_0|\varepsilon,
\qquad t\ge0.
\tag{1.5}
$$
在 $t\ge\delta$ 时用 $e^{-\delta/\varepsilon}$ 控制第一个指数，再取上确界，即得第一个不等式。对 $s>0$，由 $e^s=1+\int_0^s e^u\,du\ge 1+s$ 得 $e^{-s}\le1/s$。取 $s=\delta/\varepsilon$ 即得第二个不等式。

这里是先固定 $\delta>0$，再让 $\varepsilon$ 趋于零。第一条界保留了快项衰减的速度；第二条界给出一个简单的一致 $O(\varepsilon)$ 估计。若 $d\ne0$，其中的常数随 $\delta\downarrow0$ 而增大，不能把这条估计直接用到起点。

**命题 1.5（含起点的闭区间）。** 设 $x_0,y_0\in\mathbb R$ 固定，$E_\varepsilon$ 由 (1.4) 给出。对每个有限的 $T\ge0$ 和每个 $0<\varepsilon\le1/2$，
$$
|d|\le \|E_\varepsilon\|_{\infty,[0,T]}
\le |d|+2|x_0|\varepsilon .
$$
因此，外解在 $[0,T]$ 上一致逼近原解，当且仅当 $y_0=x_0$。相容时，一致误差至多为 $2|x_0|\varepsilon$。

**证明。** 由于 $0\in[0,T]$，上确界至少是 $|E_\varepsilon(0)|=|d|$，其中等式来自 (1.4)。由 (1.5) 及 $e^{-t/\varepsilon}\le1$ 得到上界。两条界一起表明，上确界随 $\varepsilon\downarrow0$ 趋于 $|d|$，所以它恰在 $d=0$ 时趋于零。若 $T=0$，上确界本身就等于 $|d|$。

**例题 1.6（相容：从同一个数出发）。** 在 (1.1) 中取 $x_0=y_0=1$。对 $0<\varepsilon\le1/2$，求 $t\ge0$ 上的精确解，并与外解比较。

**解。** 命题 1.2 给出 $x_\varepsilon=e^{-t}$。在 $y_\varepsilon$ 中，$e^{-t}$ 的系数是 $1/(1-\varepsilon)$。为了使两个系数相加为 $1$，快项系数须为 $-\varepsilon/(1-\varepsilon)$。于是
$$
y_\varepsilon(t)=\frac{e^{-t}-\varepsilon e^{-t/\varepsilon}}{1-\varepsilon},
\qquad y_{\mathrm{out}}(t)=e^{-t}.
$$
例如，$\varepsilon=1/4$ 时，$y_\varepsilon(t)=\frac43e^{-t}-\frac13e^{-4t}$。一般地，两者之差为 $\varepsilon(e^{-t}-e^{-t/\varepsilon})/(1-\varepsilon)$，在所有 $t\ge0$ 上介于 $0$ 与 $2\varepsilon$ 之间。相容并不意味着两条曲线重合：由 (1.1) 得 $y_\varepsilon'(0)=0$，而外解的初始斜率是 $-1$。小的是函数值的误差，不一定是斜率的误差。

## 1.4 在快时间上补回初值

若 $y_0\ne x_0$，命题 1.5 表明单独用外解会漏掉一个不随 $\varepsilon$ 缩小的初值差。要看清这段短时间里发生了什么，把时间改记为 $\tau=t/\varepsilon$。这样，原来长度为 $\varepsilon$ 的一段时间，在新坐标里长度为 $1$。

设 $Y_\varepsilon(\tau)=y_\varepsilon(\varepsilon\tau)$，其中 $\tau\ge0$。由链式法则、(1.1) 和命题 1.2，
$$
\frac{dY_\varepsilon}{d\tau}+Y_\varepsilon=x_0e^{-\varepsilon\tau},
\qquad Y_\varepsilon(0)=y_0 .
\tag{1.6}
$$
现在导数前没有小参数了。在固定的快时间窗口 $0\le\tau\le L$ 上，用
$1-e^{-s}=\int_0^s e^{-u}\,du\le s$（$s\ge0$），可知右端与常数 $x_0$ 相差至多 $|x_0|\varepsilon L$。先把右端换成这个常数，求一个候选近似 $Y$。方程 $Y'+Y=x_0$ 给出 $(e^\tau(Y-x_0))'=0$，再由 $Y(0)=y_0$ 得
$$
Y(\tau)=x_0+d e^{-\tau}.
$$
这个候选近似由常数 $x_0$ 和一段衰减组成。外解在起点已经提供了 $x_0$，所以不应把整个 $Y$ 再加一遍。要补的是从 $d$ 出发、随后衰减为零的那一段。

**定义 1.7（边界层项与复合近似）。** 对模型 (1.1)，称 $B(\tau)=d e^{-\tau}$（$\tau\ge0$）为初始边界层项的快时间表达式。把它放回原时间，与定义 1.1 的外解相加，所得**复合近似**为
$$
x_{\mathrm c,\varepsilon}(t)=x_{\mathrm{out}}(t),\qquad
y_{\mathrm c,\varepsilon}(t)=y_{\mathrm{out}}(t)+B(t/\varepsilon),
\qquad t\ge0.
\tag{1.7}
$$

这里的边界是时间区间的左端 $t=0$。当 $d\ne0$ 时，修正量在起点的大小为 $|d|$，到 $t=k\varepsilon$ 时只剩 $|d|e^{-k}$。因此，它能在起点补足差值，又不会给固定正时刻留下同样大小的改动。若 $d=0$，这一级修正为零；例题 1.6 说明，精确解仍可能含有系数较小的快指数。

**命题 1.8（复合近似的全区间误差）。** 设 $x_0,y_0\in\mathbb R$ 固定，$0<\varepsilon\le1/2$。对 (1.1) 的解和 (1.7) 的复合近似，两者在 $t=0$ 取相同初值，且对所有 $t\ge0$ 有 $x_\varepsilon(t)=x_{\mathrm c,\varepsilon}(t)$。$y$ 分量满足
$$
\|y_\varepsilon-y_{\mathrm c,\varepsilon}\|_{\infty,[0,\infty)}
\le \frac{|x_0|\varepsilon}{1-\varepsilon}
\le 2|x_0|\varepsilon .
$$

**证明。** 由 (1.2)、(1.3) 和 (1.7)，两个 $x$ 分量相同，且 $y_{\mathrm c,\varepsilon}(0)=x_0+d=y_0$。由 (1.4) 减去 (1.7) 所加的边界层项，得
$$
y_\varepsilon(t)-y_{\mathrm c,\varepsilon}(t)
=\frac{\varepsilon x_0}{1-\varepsilon}
 \bigl(e^{-t}-e^{-t/\varepsilon}\bigr).
\tag{1.8}
$$
命题 1.4 的证明已给出括号内的量在 $t\ge0$ 上介于 $0$ 和 $1$ 之间。取绝对值和上确界，再用 $1-\varepsilon\ge1/2$，即得所需的界。

这个估计也核实了快时间里的候选近似。把 $t=\varepsilon\tau$ 代入 (1.7)，复合近似与 $Y(\tau)$ 只差 $x_0(e^{-\varepsilon\tau}-1)$。因此，对任意固定的 $L\ge0$ 和所有 $0\le\tau\le L$，
$$
|Y_\varepsilon(\tau)-Y(\tau)|
\le 2|x_0|\varepsilon+|x_0|(1-e^{-\varepsilon\tau})
\le |x_0|(2+L)\varepsilon.
$$
在这段短时间里可以把外解的变化暂时忽略；要覆盖整个时间区间，就得像 (1.7) 那样保留 $x_0e^{-t}$。特别地，若 $x_0=0$，式 (1.8) 恒为零，此时复合近似就是精确解。

## 1.5 回到从零起步的例子

**例题 1.9（不相容：从不同的数出发）。** 在 (1.1) 中取 $x_0=1$、$y_0=0$，对 $0<\varepsilon\le1/2$ 求精确解、外解和复合近似。比较它们在 $t=0$ 和 $t=\varepsilon$ 附近的表现。

**解。** 仍有 $x_\varepsilon(t)=e^{-t}$。按命题 1.2，$y_\varepsilon$ 中 $e^{-t}$ 的系数为 $1/(1-\varepsilon)$；由于 $y_\varepsilon(0)=0$，两个指数的系数互为相反数。由 (1.2) 和 (1.7)，三种 $y$ 曲线分别是
$$
y_\varepsilon(t)=\frac{e^{-t}-e^{-t/\varepsilon}}{1-\varepsilon},
\qquad y_{\mathrm{out}}(t)=e^{-t},
\qquad y_{\mathrm c,\varepsilon}(t)=e^{-t}-e^{-t/\varepsilon}.
$$
例如，取 $\varepsilon=1/4$，精确解的 $y$ 分量就是 $\frac43(e^{-t}-e^{-4t})$。在 $t=0$，外解比精确解大 $1$，所以在任何 $[0,T]$ 上，外解的上确界误差都至少是 $1$。复合近似则在起点准确；由上式相减，它在所有 $t\ge0$ 上的绝对误差至多为 $\varepsilon/(1-\varepsilon)$。

失准并不只发生在一个端点。取 $t=\varepsilon$，
$$
y_\varepsilon(\varepsilon)
=\frac{e^{-\varepsilon}-e^{-1}}{1-\varepsilon}\ \longrightarrow\ 1-e^{-1},
\qquad
y_{\mathrm{out}}(\varepsilon)=e^{-\varepsilon}\ \longrightarrow\ 1 .
$$
对任意固定的 $T>0$，只要 $\varepsilon$ 足够小，$\varepsilon$ 就是 $(0,T]$ 中的一个观察时刻。此处的误差趋于 $e^{-1}$，所以即使只去掉 $t=0$ 这个点，外解也没有在 $(0,T]$ 上一致逼近原解。这与命题 1.4 不矛盾：那里去掉的是一段长度固定的起始时间，而不只是一个端点。

这两个例子有同一个 $x$。它们的精确 $y$ 值之差恰好按 $e^{-t/\varepsilon}$ 衰减，也正是复合近似补上的初值影响。这里的结论依赖于 (1.1) 的具体结构：$x$ 不受 $y$ 影响，而第二式的齐次解以已知的指数速率衰减。这不是一般慢流形定理，不能据此断言换一个系统也能如此删项并得到同样的误差界。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

以下各题均使用模型 (1.1)，其中 $x_0,y_0\in\mathbb R$ 固定，$0<\varepsilon\le1/2$。

<div data-mb-exercise="ch01-ex01">

**练习 1.1（直接解偏差）。** 设 $z_\varepsilon=y_\varepsilon-x_\varepsilon$。不直接代入 (1.3) 中 $y_\varepsilon$ 的公式，从 (1.1) 导出 $z_\varepsilon$ 的初值问题，并用积分因子将其解写成积分。利用这个表示证明，对每个 $t\ge0$，
$$
|y_\varepsilon(t)-y_{\mathrm c,\varepsilon}(t)|
\le |x_0|\varepsilon(1-e^{-t/\varepsilon}).
$$

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（函数值接近，斜率呢）。** 设 $x_0\ne0$，$y_0$ 任意。求 $y_\varepsilon'-y_{\mathrm c,\varepsilon}'$。证明这个导数误差在任意 $[0,T]$（$T>0$）上不一致趋零，但在每个固定的 $[\delta,\infty)$（$\delta>0$）上有一致的 $O(\varepsilon)$ 界，并给出一个显式常数。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（把观察起点向零移动）。** 设 $y_0\ne x_0$，令观察区间的下端点 $a_\varepsilon\ge0$ 可以随 $\varepsilon$ 改变。用 $a_\varepsilon/\varepsilon$ 表述 $\|E_\varepsilon\|_{\infty,[a_\varepsilon,\infty)}\to0$ 的充要条件。若 $a_\varepsilon=L\varepsilon$，其中 $L>0$ 固定，求该上确界的极限；若 $a_\varepsilon=\varepsilon\log(1/\varepsilon)$，其中 $\log$ 是自然对数，给出该上确界的一致 $O(\varepsilon)$ 显式界。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（再修正一项）。**

1. 设 $x_0\ne0$，$T>0$ 固定。证明现有复合近似的误差 $\|y_\varepsilon-y_{\mathrm c,\varepsilon}\|_{\infty,[0,T]}$ 除以 $\varepsilon$ 后不趋于零。
2. 不再限制 $x_0\ne0$。在 $y_{\mathrm c,\varepsilon}(t)$ 上加一项 $\varepsilon A(e^{-t}-e^{-t/\varepsilon})$，其中常数 $A$ 只可依赖初值。求使修正后误差在 $[0,\infty)$ 上一致为 $O(\varepsilon^2)$ 的唯一 $A$，给出显式误差界，并检查初值是否改变。

</div>
