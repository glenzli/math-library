# 第三章　流体的状态方程与膨胀历史

前两章把尺度因子当成输入。只要给出它的过去，便能计算光从哪里来、红移多大，以及一个源在望远镜里应该有多大、多亮。现在换一个问题：同样把接收时刻的尺度因子定为一、把当时的膨胀率定为同一个正数，若空间里装的是几乎没有压强的物质，或者是有压强的辐射，向过去读出的尺度因子曲线会不会一样？差别先从一条简单的密度规律出现，再通过 Friedmann 方程进入整条距离积分；不是把已有的幂律随意换个指数。

## 3.1 把宇宙的成分写进方程

仍使用定义 1.1 的平直时空，宇宙时间 $t$ 用共动钟计量。取 $a(t_0)=1$，只讨论膨胀支 $H=a'/a>0$。设有有限个均匀、各向同性的完美流体成分，记其能量密度为 $\rho_j(t)\ge0$，各向同性压强为 $P_j(t)$。这里 $j$ 标记成分，不标记时刻；$\rho_j$ 与 $P_j$ 都用能量除以体积的单位。

**物理输入（平直 Friedmann 方程与连续性方程）。** 令 $G>0$ 为引力常数，$c>0$ 为光速。假设流体成分之间不交换能量，采用如下方程：
$$
H(t)^2=\frac{8\pi G}{3c^2}\sum_j\rho_j(t),\qquad
\rho_j'(t)+3H(t)\bigl(\rho_j(t)+P_j(t)\bigr)=0.
$$
宇宙学常数没有额外写在第一式内；若要使用正的真空能量，可将它作为 $P_j=-\rho_j$ 的一个成分，不重复计入。第一式中的 $c^{-2}$ 是因为 $\rho_j$ 采用能量密度而不是质量密度。这里把平直背景方程及各成分的分别守恒作为输入，不从爱因斯坦场方程重新推导。可对照 David Tong 的 [《General Relativity》讲义第 4.6.2 节](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S4.html) 中连续性方程及式 (4.211)–(4.213)；该讲义取 $c=1$。

常状态方程的含义是对每个成分指定一个无量纲常数 $w_j$，并取 $P_j(t)=w_j\rho_j(t)$。本章只讨论这样的成分；$w=0$ 表示无压物质（尘埃），$w=1/3$ 表示理想辐射成分，$w=-1$ 表示真空能量成分。常数 $w$ 是模型输入，不能从同一个 $H_0$ 推出。

**命题 3.1（密度随尺度变化的幂次）。** 对任意满足上述连续性方程和常状态方程的成分，若 $\rho_{j,0}=\rho_j(t_0)$，则
$$
\rho_j(t)=\rho_{j,0}\,a(t)^{-3(1+w_j)}.
$$
若至少有一个 $\rho_{j,0}>0$，则 $H_0=H(t_0)>0$。记
$$
\Omega_j=\frac{\rho_{j,0}}{\sum_i \rho_{i,0}},
\qquad
B(u)=H_0\left(\sum_j\Omega_j u^{-3(1+w_j)}\right)^{1/2},\qquad u>0.
$$
膨胀支上有 $H(t)=B(a(t))$，并且当发射尺度为 $1/(1+z)$ 时，
$$
\mathcal H(z)=H_0\left(\sum_j\Omega_j(1+z)^{3(1+w_j)}\right)^{1/2}.
$$

**证明。** 连续性方程给 $\rho_j'=-3(1+w_j)H\rho_j$，所以由乘积法则，
$$
\frac{d}{dt}\bigl(a(t)^{3(1+w_j)}\rho_j(t)\bigr)=0.
$$
因 $a(t_0)=1$，这个常数是 $\rho_{j,0}$。证明没有除以密度，故也涵盖 $\rho_{j,0}=0$。将密度公式代入 Friedmann 方程，再用 $H_0^2=(8\pi G/(3c^2))\sum_j\rho_{j,0}$，并选择正平方根，得 $H$ 的表达式。最后以命题 1.4 换成红移。如果所有初始密度都是零，连续性方程令它们恒为零，Friedmann 方程给 $H=0$；这不属于本章的严格膨胀支。

**命题 3.2（由膨胀率确定时间与加速度）。** 在命题 3.1 的正总密度条件下，唯一的最大正尺度膨胀解由严格递增函数
$$
\mathcal T(u)=t_0+\int_1^u\frac{d\alpha}{\alpha B(\alpha)},\qquad u>0
$$
的反函数 $a(t)=\mathcal T^{-1}(t)$ 给出，时间域为其像 $\mathcal T((0,\infty))$。在该解上，
$$
\frac{a''}{a}=-\frac{4\pi G}{3c^2}\sum_j(\rho_j+3P_j),\qquad
q(t):=-\frac{a(t)a''(t)}{a'(t)^2}
=\frac{\sum_j(1+3w_j)\rho_j(t)}{2\sum_j\rho_j(t)}.
$$

**证明。** 有限和中至少一项严格正，故 $B$ 在 $u>0$ 上光滑且严格正，$\mathcal T'(u)=1/[uB(u)]>0$。反函数存在且光滑，求导得到 $a'=aB(a)>0$ 和 $a(t_0)=1$。将它代入命题 3.1 的密度公式确实满足两个背景方程；反过来，任一正尺度的膨胀解满足 $(\mathcal T(a(t)))'=1$，且在 $t_0$ 两边相等，故只能是这个反函数的限制。最大性指不能作为同一模型的正且有限的尺度函数再延拓：$u$ 的全范围已取 $(0,\infty)$，若某个时间端点有限，$a$ 在该处只能趋于 $0$ 或 $+\infty$。

对 Friedmann 方程求导，代入每个成分的连续性方程后除以 $2H>0$，得到 $H'=-(4\pi G/c^2)\sum_j(\rho_j+P_j)$。由 $a''/a=H'+H^2$ 和原方程化简，得到加速度式。再以 $-H^2$ 除该式，并代入 $P_j=w_j\rho_j$，得减速参数的公式。$H>0$ 表示距离正在增大；$a''>0$ 表示这个增大的速率还在增加，二者不是同一条件。

## 3.2 只有一个成分时，积分可以完全做完

假如只有一个正密度成分，$\Omega=1$，Friedmann 方程不再是多种幂次的平方根。令 $\gamma=3(1+w)/2$，则 $B(u)=H_0u^{-\gamma}$，$\mathcal H(z)=H_0(1+z)^\gamma$。积分中的指数 $\gamma$ 同时决定尺度因子、时间边界和距离，而不仅是一个拟合参数。

**定理 3.3（单成分的时间解与边界）。** 在上述单成分、$H_0>0$ 的模型中，
$$
a(t)=
\begin{cases}
[1+\gamma H_0(t-t_0)]^{1/\gamma}, & \gamma\ne0,\quad 1+\gamma H_0(t-t_0)>0,\\
e^{H_0(t-t_0)}, & \gamma=0,\quad t\in\mathbb R.
\end{cases}
$$
并且 $q=\gamma-1=(1+3w)/2$。当 $\gamma>0$，尺度在有限过去时刻 $t_{\mathrm B}=t_0-1/(\gamma H_0)$ 的右极限为零；当 $\gamma<0$，尺度在有限未来时刻 $t_{\mathrm F}=t_0-1/(\gamma H_0)$ 的左极限发散，而过去时间下无界。这里的边界是本模型中正有限尺度因子的时间边界，不借此判定更一般度规的可延拓性或实际宇宙的结局。

**证明。** 当 $\gamma\ne0$，将 $B(\alpha)=H_0\alpha^{-\gamma}$ 代入命题 3.2，得到 $\mathcal T(u)=t_0+(u^\gamma-1)/(\gamma H_0)$；当 $\gamma=0$，得到 $\mathcal T(u)=t_0+\log(u)/H_0$。逐个取反函数便得所述公式。对 $\gamma>0$，当 $u\downarrow0$ 有 $u^\gamma\downarrow0$，当 $u\uparrow\infty$ 有 $u^\gamma\uparrow\infty$；对 $\gamma<0$ 两端极限互换。代入 $\mathcal T$ 得到开时间域和有限端点处的对应行为。$q$ 的表达式由命题 3.2 的单成分情形立即得到。

以 $t-t_{\mathrm B}$ 表示自正尺度起点以来的时间时，尘埃情形 $a(t)=[(3/2)H_0(t-t_{\mathrm B})]^{2/3}$，辐射情形 $a(t)=[2H_0(t-t_{\mathrm B})]^{1/2}$。真空成分 $w=-1$ 对应指数解。三种模型可以有相同的 $H_0$，但它们的远处光路并不相同。

**推论 3.4（单成分的距离与回望时间）。** 在定理 3.3 中，所有 $z\ge0$ 都对应时刻 $s\le t_0$，且
$$
\begin{aligned}
D_{\mathrm C}(z)&=\frac c{H_0}
\begin{cases}
\dfrac{(1+z)^{1-\gamma}-1}{1-\gamma},& \gamma\ne1,\\[4pt]
\log(1+z),&\gamma=1,
\end{cases}\\
T_{\mathrm{lb}}(z)&=\frac1{H_0}
\begin{cases}
\dfrac{1-(1+z)^{-\gamma}}{\gamma},&\gamma\ne0,\\[4pt]
\log(1+z),&\gamma=0.
\end{cases}
\end{aligned}
$$
其余两种距离仍按命题 2.4 与定理 2.6 的各自条件换算。

**证明。** 命题 3.2 的尺度范围含每个 $1/(1+z)\in(0,1]$。将 $\mathcal H(z)=H_0(1+z)^\gamma$ 代入命题 2.2 后，两个积分分别是关于 $(1+z)^{-\gamma}$ 和 $(1+z)^{-1-\gamma}$ 的定积分。指数为 $-1$ 时用对数，其余情况用幂函数积分，所得即为两式。两者的对数例外发生在不同 $\gamma$：在时间积分里还要除以一个 $1+z$。

## 3.3 两种成分的贡献会随时间交换主次

现在同时保留尘埃与辐射，分别用下标 $\mathrm m,\mathrm r$。两种能量密度都随膨胀变稀，但辐射多稀释一重：$a$ 越小，辐射相对尘埃的密度就越大。此时不能给当前的两种比例取一个平均 $w$ 就当常数用完整段历史；可以直接把两个成分都保留在根号里。

**命题 3.5（尘埃–辐射模型的距离）。** 设 $\Omega_{\mathrm m},\Omega_{\mathrm r}\ge0$ 且 $\Omega_{\mathrm m}+\Omega_{\mathrm r}=1$。记发射尺度 $u_{\mathrm e}=a(s)=1/(1+z)$，则
$$
B(u)=H_0u^{-2}\sqrt{\Omega_{\mathrm r}+\Omega_{\mathrm m}u},\qquad
D_{\mathrm C}(z)=\frac{2c}{H_0}\frac{1-u_{\mathrm e}}{1+\sqrt{\Omega_{\mathrm r}+\Omega_{\mathrm m}u_{\mathrm e}}}.
$$
若两种密度参数均正，两成分的密度在且仅在 $a=\Omega_{\mathrm r}/\Omega_{\mathrm m}$ 时相等；这时刻在观察时刻之前，当且仅当 $\Omega_{\mathrm r}<\Omega_{\mathrm m}$。

**证明。** 由命题 3.1，尘埃能量密度正比于 $a^{-3}$，辐射正比于 $a^{-4}$。直接代入 $B$，提出共同因子 $u^{-4}$ 后开平方，得第一式。膨胀支上 $dt=du/[uB(u)]$，所以由定义 2.1，
$$
D_{\mathrm C}(z)
=c\int_{u_{\mathrm e}}^1\frac{du}{u^2B(u)}
=\frac{c}{H_0}\int_{u_{\mathrm e}}^1\frac{du}{\sqrt{\Omega_{\mathrm r}+\Omega_{\mathrm m}u}}.
$$
若 $\Omega_{\mathrm m}>0$，直接积分得 $(2c/(H_0\Omega_{\mathrm m}))(1-\sqrt{\Omega_{\mathrm r}+\Omega_{\mathrm m}u_{\mathrm e}})$。将分子和分母同乘 $1+\sqrt{\Omega_{\mathrm r}+\Omega_{\mathrm m}u_{\mathrm e}}$，便可约去 $\Omega_{\mathrm m}$，得到所述公式。若 $\Omega_{\mathrm m}=0$，被积函数恒为 $1$，所以同一公式仍成立。$\Omega_{\mathrm r}=0$ 时 $u_{\mathrm e}>0$ 保证积分无问题。对正的两种密度，辐射与尘埃之比为 $\Omega_{\mathrm r}/(\Omega_{\mathrm m}a)$；它正好为一时是所述尺度值。$a$ 随时间严格增加且 $a(t_0)=1$，所以该值小于一等价于相等时刻在过去。

**例题 3.6（物质与辐射恰好等密度）。** 取 $\Omega_{\mathrm r}=1/4$、$\Omega_{\mathrm m}=3/4$，作为便于计算的参数，而非观测拟合。密度相等时 $a=1/3$，故 $z=2$。此时 $B(a)=9H_0/\sqrt2$，由命题 3.5 可算得
$$
D_{\mathrm C}(2)=\frac{4c}{3H_0(1+1/\sqrt2)},\qquad
D_{\mathrm A}(2)=\frac{D_{\mathrm C}(2)}3,\quad
D_{\mathrm L}(2)=3D_{\mathrm C}(2).
$$
前一节的辐射与尘埃分别是只有一种成分时的解；在相等时刻不能挑其中一种幂律来代表这一段传播历史。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 分别取纯尘埃模型和纯辐射模型，二者有同样的 $H_0$。计算两模型在 $z=3$ 的 $\mathcal H(z)$、回望时间和视线共动距离，判断同红移下哪个源在接收时的站距更大。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 在单成分数学模型中取 $w=-4/3$。写出 $a(t)$ 的正尺度时间域，求剩余有限未来时间 $t_{\mathrm F}-t_0$、减速参数和 $T_{\mathrm{lb}}(z)$。证明存在任意大的观测红移，且回望时间随 $z\to\infty$ 无界。这只是常状态方程的模型练习，不假定实际物质具有该状态方程。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 取 $\Omega_{\mathrm r}=1/5$、$\Omega_{\mathrm m}=4/5$。求密度相等时的 $a,z,q,\mathcal H(z)$，并写出该红移的 $D_{\mathrm C}$ 与 $D_{\mathrm L}$。先证明在任意正的尘埃–辐射混合物中，$q$ 是 $1/2$ 与 $1$ 的密度加权平均。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 在任意尘埃–辐射混合物中，证明从 $a\downarrow0$ 至 $a=1$ 的宇宙时间 $T_{\mathrm{age}}$ 有限，满足
$$
\frac1{2H_0}\le T_{\mathrm{age}}\le\frac2{3H_0}.
$$
给出混合情形的闭式，并检查等号及纯成分极限。这里定义的是模型中的时间，不等同于观测测出的年龄。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 平直模型取尘埃与真空能量，参数为 $\Omega_{\mathrm m}=1/3$、$\Omega_\Lambda=2/3$。根据命题 3.2 判断早期及现在加速度的符号，求加速度由负变正的唯一尺度因子及对应红移。若改成任意两个均正且和为一的参数，写出转折在观察时刻之前的充要条件。

</div>
