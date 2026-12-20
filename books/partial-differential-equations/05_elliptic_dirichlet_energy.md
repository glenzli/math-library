# 第五章　Poisson 方程与 Dirichlet 能量

把一块长方形薄板的四条边都维持在零温，同时在板内持续供热。过了一段时间，温度可能不再随时间改变，但这并不意味着热流停止了。板内输入的热量仍可以从边缘流出去。现在设想两个人拿到完全相同的供热分布和边界温度，各自算出一张稳态温度图。这两张图有没有可能在边上一样，在板内却不一样？

还有一种想法：不直接求温度，而是给每张候选温度图打分，找分数最低的一张。用斜率的平方来打分很自然，因为这样可以惩罚过于陡峭的温度变化。可在四边都是零温时，恒零函数的斜率处处为零，它却不能平衡非零热源。要使这种打分选出真正的稳态，就得把热源也算进去。分数里该补什么，取决于一次分部积分会留下什么。

## 5.1 矩形里的方程与边项

将热扩散率归一化为一，并按单位体积热容归一化热源，带热源的热方程写作 $T_t=\Delta T+f$，其中 $\Delta$ 只对空间变量求导。若温度不随时间改变，写成 $T(t,x,y)=u(x,y)$，便得到 $-\Delta u=f$。没有热源时，这个式子就是 Laplace 方程。有热源时，先保留这里的负号，稍后会看到它和能量公式有什么关系。

**定义 5.1（矩形上的 Dirichlet 问题）。** 设 $a,b>0$，$R=(0,a)\times(0,b)$。给定实值函数 $f\in C(\overline R)$ 和 $g\in C(\partial R)$。若实值函数 $u\in C^2(R)\cap C(\overline R)$ 满足
$$
-\Delta u=f\quad\text{在 }R\text{ 内},\qquad
u=g\quad\text{在 }\partial R\text{ 上},
$$
其中 $\Delta u=u_{xx}+u_{yy}$，则称 $u$ 为这组数据的经典 Dirichlet 解。

方程在内点逐点成立，边界值则按连续延拓来取。给定的是整个边界上的函数 $g$，不必给定斜率；相邻两条边在公共角点也只有一个边值。下文用 $C^k(\overline R)$ 表示在闭矩形上连续、在内部具有直到 $k$ 阶的连续偏导数，并且这些偏导数都能连续延拓到闭矩形的函数。写 $u_x(x,0)$ 时，指的是这样的延拓值，不要求函数定义在矩形外面。记 $\nabla u=(u_x,u_y)$，矩形上的积分均为面积积分。

为了从二阶导数走到斜率，先给 $-\Delta u$ 乘上一个函数再积分。矩形的好处是，固定一个坐标之后，剩下的只是一条线段上的分部积分。

**引理 5.2（逐方向分部积分）。** 设 $Q=(\alpha,\beta)\times(\gamma,\eta)$，其中 $\alpha<\beta$、$\gamma<\eta$。对任意实值函数 $p\in C^2(\overline Q)$ 和 $\phi\in C^1(\overline Q)$，有
$$
\begin{aligned}
\int_Q \nabla p\cdot\nabla\phi
={}&\int_Q(-\Delta p)\phi\\
&+\int_\gamma^\eta [p_x(x,y)\phi(x,y)]_{x=\alpha}^{x=\beta}\,dy\\
&+\int_\alpha^\beta [p_y(x,y)\phi(x,y)]_{y=\gamma}^{y=\eta}\,dx.
\end{aligned}
$$
方括号表示上端值减下端值。若 $\phi$ 在 $\partial Q$ 上为零，则两个边界积分都为零。

**证明。** 固定 $y\in(\gamma,\eta)$，对乘积 $p_x\phi$ 使用一维微积分基本定理，得到
$$
\int_\alpha^\beta p_x\phi_x\,dx
=[p_x\phi]_{x=\alpha}^{x=\beta}-\int_\alpha^\beta p_{xx}\phi\,dx.
$$
固定 $x\in(\alpha,\beta)$，对乘积 $p_y\phi$ 做同样的计算，得到
$$
\int_\gamma^\eta p_y\phi_y\,dy
=[p_y\phi]_{y=\gamma}^{y=\eta}-\int_\gamma^\eta p_{yy}\phi\,dy.
$$
这两次计算都可以先在内部的闭线段上做，再让端点趋向边界；乘积及其导数的连续延拓保证了极限。把第一式对 $y$ 积分、第二式对 $x$ 积分。被积函数在闭矩形上连续，可以用累次积分计算面积积分。相加即得所列公式。每个边项都是某个偏导数乘以 $\phi$ 的边值，故 $\phi$ 在边上为零时，边项消失。这里并没有要求 $p$ 的偏导数在边上为零。

## 5.2 同样的边值怎样锁定解

要比较两张温度图，不必先求出它们各自的公式。把它们相减，热源和边界数据都会抵消。问题便成了：一张四边为零、内部又没有热源的温度图，能不能在内部留下起伏？

**命题 5.3（经典解的唯一性）。** 设 $a,b>0$，$R=(0,a)\times(0,b)$，$f\in C(\overline R)$，$g\in C(\partial R)$。若 $u_1,u_2\in C^2(R)\cap C(\overline R)$ 都在 $R$ 内满足 $-\Delta u_i=f$，并在 $\partial R$ 上满足 $u_i=g$，则 $u_1=u_2$ 在 $\overline R$ 上成立。

**证明。** 令 $w=u_1-u_2$。则 $\Delta w=0$ 在 $R$ 内成立，且 $w=0$ 在 $\partial R$ 上成立。若 $w\in C^2(\overline R)$，引理 5.2 可以直接取 $p=\phi=w$，给出
$$
\int_R|\nabla w|^2=0.
$$
若梯度在某个内点不为零，连续性会给出一小块面积，使 $|\nabla w|^2$ 在上面有正下界，积分就不可能是零。因此 $\nabla w=0$。沿任意一条水平线从左边积分，利用左端的边值为零，便得到 $w=0$。

一般情况下，$w$ 的导数未必能延拓到边上，不能直接对整个矩形使用引理 5.2。我们改在稍小的矩形上积分，并选一个在那里已经为零的乘子。任取 $\varepsilon>0$。由于 $w$ 在 $\overline R$ 上一致连续且在边界上为零，可取 $0<\delta<\frac12\min(a,b)$，使得在
$$
R_\delta=(\delta,a-\delta)\times(\delta,b-\delta)
$$
以外的闭矩形部分都有 $|w|<\varepsilon$。这是因为 $\overline R\setminus R_\delta$ 中每点到原边界的距离都不超过 $\delta$。

记 $s_+=\max(s,0)$，取 $P_\varepsilon(s)=(s-\varepsilon)_+^2$。它是 $C^1$ 函数，在接合点 $s=\varepsilon$ 两侧导数都趋于零，且 $P_\varepsilon'(s)=2(s-\varepsilon)_+$。在 $\overline{R_\delta}$ 上，$w$ 有连续二阶偏导数，$\phi=P_\varepsilon(w)$ 有连续一阶偏导数，并在 $\partial R_\delta$ 上为零。因此引理 5.2 和链式法则给出
$$
0=\int_{R_\delta}2(w-\varepsilon)_+|\nabla w|^2.
$$
和前面一样，连续的非负被积函数必须在内部处处为零。当 $w>\varepsilon$ 时，这迫使 $\nabla w=0$；当 $w\le\varepsilon$ 时，$P_\varepsilon'(w)=0$。两种情形下都有 $\nabla\phi=0$。从 $R_\delta$ 的左边沿水平线积分，得到 $\phi=0$，即 $w\le\varepsilon$。矩形外那一圈本来就有 $|w|<\varepsilon$，所以这个上界在整个 $\overline R$ 上成立。对 $-w$ 重复这一论证，得到 $|w|\le\varepsilon$。因为 $\varepsilon$ 任意，故 $w=0$。

这个结论说的是**至多有一个解**。它并不保证某组给定的热源和边值确实能产生一张经典的稳态温度图。

## 5.3 从交叉项的抵消得到最小值

同边界的两张温度图相差一个在四边都为零的改动。若把 $u$ 改成 $u+w$，斜率平方展开后会出现交叉项 $\nabla u\cdot\nabla w$。引理 5.2 提示，当 $u$ 满足方程时，这一项的积分可以换成 $\int_R fw$。因此可以在分数中减去一个线性项，使两者恰好抵消。

**定义 5.4（试探类与带源的能量）。** 对定义 5.1 中的矩形和数据，令
$$
\mathcal A_k(g)=\{v\in C^k(\overline R):v|_{\partial R}=g\},
\qquad k=1,2.
$$
对实值 $v\in C^1(\overline R)$，定义
$$
J_f(v)=\frac12\int_R|\nabla v|^2-\int_R fv.
$$
第一项是 Dirichlet 能量。带源问题中比较的是整个 $J_f$，而不只是第一项。系数 $\frac12$ 使平方展开后的交叉项前恰好没有系数 $2$。

**命题 5.5（能量差与唯一最小元）。** 设 $a,b>0$，$R=(0,a)\times(0,b)$，$f\in C(\overline R)$，$g\in C(\partial R)$。假设已有一个经典 Dirichlet 解 $u\in C^2(R)\cap C^1(\overline R)$，即 $-\Delta u=f$ 在 $R$ 内成立且 $u=g$ 在 $\partial R$ 上成立。则对每个 $v\in\mathcal A_1(g)$，
$$
J_f(v)-J_f(u)=\frac12\int_R|\nabla(v-u)|^2.
$$
因此 $u$ 是 $\mathcal A_1(g)$ 上唯一的最小元。若还知道 $u\in C^2(\overline R)$，则 $u$ 也是 $\mathcal A_2(g)$ 上唯一的最小元。

**证明。** 设 $w=v-u$。因为两者的边值相同，$w=0$ 在 $\partial R$ 上成立。展开平方，有
$$
J_f(u+w)-J_f(u)
=\frac12\int_R|\nabla w|^2+\int_R\nabla u\cdot\nabla w-\int_R fw.
$$
若 $u\in C^2(\overline R)$，最后两项由引理 5.2 直接抵消。在命题的较弱条件下，仍可在命题 5.3 使用的内矩形 $R_\delta$ 上应用引理 5.2：$u$ 在其闭包上是 $C^2$ 的，$w$ 是 $C^1$ 的。这一次不改动乘子，因而 $w$ 在内矩形的边上未必为零，必须保留边项。

设 $M=\max_{\overline R}|\nabla u|$。四条内边的总长度不超过 $2(a+b)$，所以边项之和的绝对值不超过
$$
2(a+b)M\max_{\partial R_\delta}|w|.
$$
内边上每一点到原边界的距离至多为 $\delta$。由 $w$ 的一致连续性和原边界上的零值，上式随 $\delta\downarrow0$ 趋于零。另一方面，$\nabla u\cdot\nabla w$ 和 $fw$ 都在闭矩形上连续有界，而 $R\setminus R_\delta$ 的面积趋于零。于是引理 5.2 中的面积积分可取极限，得到
$$
\int_R\nabla u\cdot\nabla w=\int_R fw.
$$
代回便得到能量差公式。

右边非负，且 $v=u$ 时取等号。若某个 $v$ 也取等号，沿用命题 5.3 证明中的非负积分论证可知 $\nabla w=0$；再从左边的零值沿水平线积分，得到 $w=0$。所以最小元唯一。若 $u$ 还属于 $\mathcal A_2(g)$，由于这个类包含在 $\mathcal A_1(g)$ 中，同一个结论也在较小的类中成立。

这里没有要求改动 $w$ 足够小。只要边值不动，能量差就只剩一个非负的平方项。这也是为什么算出某个经典解以后，不必逐个检查其他候选函数。

## 5.4 一组正弦数据与边界的作用

**例 5.6（正弦热源）。** 在 $R=(0,\pi)^2$ 上取 $s(x,y)=\sin x\sin y$、$f=2s$、$g=0$。求经典 Dirichlet 解及 $J_f$ 在 $\mathcal A_1(0)$ 上的最小值，并计算 $J_f(ts)$ 对任意实数 $t$ 的取值。

**解。** 函数 $s$ 在四边都为零，且 $s_{xx}=s_{yy}=-s$，所以 $-\Delta s=2s$。它是闭矩形上的 $C^2$ 函数，由命题 5.3 可知 $u=s$ 是唯一经典解。由倍角公式，
$$
\int_0^\pi\sin^2 x\,dx=\int_0^\pi\cos^2 x\,dx=\frac{\pi}{2}.
$$
对分离变量的乘积作累次积分，得到
$$
\int_R s^2=\frac{\pi^2}{4},\qquad
\int_R|\nabla s|^2
=\int_R(\cos^2 x\sin^2 y+\sin^2 x\cos^2 y)=\frac{\pi^2}{2}.
$$
所以
$$
J_f(ts)=\frac{\pi^2}{4}(t^2-2t)
=\frac{\pi^2}{4}\bigl((t-1)^2-1\bigr).
$$
沿这一族函数，最低点在 $t=1$。命题 5.5 说明，$-\pi^2/4$ 不仅是这族函数的最低分，也是整个 $\mathcal A_1(0)$ 上的最小值。

**反例 5.7（不固定边界，能量可以更低）。** 沿用例 5.6 的矩形和热源。若把试探类改成不限制边值的 $C^1(\overline R)$，则 $s$ 不再是最小元，而且 $J_f$ 没有下界。

**证明。** 对任意常数 $c$，$s+c$ 的梯度与 $s$ 的相同，且 $-\Delta(s+c)=f$，但它的边值从零变成了 $c$。由于 $\int_R f=2(\int_0^\pi\sin x\,dx)^2=8$，有
$$
J_f(s+c)=J_f(s)-8c.
$$
取 $c>0$ 就得到更低的能量，令 $c$ 趋于正无穷则得到任意低的能量。命题 5.5 比较的是固定同一个边值的函数；只满足同一个微分方程，并不能替代这一条件。

反过来，给了连续边界值，也不能默认试探类中已经有函数。图形能否以所需的光滑程度接到四条边上，是一个在解方程之前就会遇到的问题。

**反例 5.8（连续边值不保证试探类非空）。** 在 $R=(0,1)^2$ 上，令 $g(x,y)=|x-\frac12|$，其中 $(x,y)\in\partial R$。这个边界值连续，但 $\mathcal A_1(g)$ 和 $\mathcal A_2(g)$ 都为空。

**证明。** 若 $v\in\mathcal A_1(g)$，固定 $0<x_1<x_2<1$，在高度 $y\in(0,1)$ 处沿横线积分。令 $y\downarrow0$，由 $v$ 和 $v_x$ 的连续延拓可得
$$
v(x_2,0)-v(x_1,0)=\int_{x_1}^{x_2}v_x(\xi,0)\,d\xi.
$$
右端的被积函数连续，因此底边上的函数 $x\mapsto v(x,0)$ 在开边上可导，导数就是 $v_x(x,0)$。可是 $|x-\frac12|$ 在中点的左、右导数分别为 $-1$ 和 $1$。矛盾。因此 $\mathcal A_1(g)$ 为空，它的子类 $\mathcal A_2(g)$ 也为空。

这个反例只排除了具有相应边界正则性的解，并没有排除定义 5.1 中仅要求连续到边界的经典解。对哪些数据能构造解，以及能量在指定函数类中能否取得下界，都是需要另行论证的存在性问题。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　在 $R=(0,1)^2$ 上，记 $p(s)=s(1-s)$，取 $f=2$，并在边界上取 $g(x,y)=p(x)+y$。验证 $u(x,y)=p(x)+y$ 是唯一经典解。对每个 $\lambda\in\mathbb R$，计算 $J_f(u+\lambda p(x)p(y))$，指出该值在哪个 $\lambda$ 处最小。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　在 $R=(0,\pi)\times(0,1)$ 内求解 $-\Delta u=0$，只在 $x=0$、$x=\pi$、$y=0$ 三条边上规定 $u=0$。构造无穷多个不同的 $C^2(\overline R)$ 解。从中选一个非零解 $w$，用引理 5.2 将 $\int_R|\nabla w|^2$ 写成一个边积分，并算出它。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　在 $R=(0,1)^2$ 上取 $f\equiv1$、$g\equiv0$。证明不存在属于 $C^2(\overline R)$ 的经典 Dirichlet 解。提示：先用一维微积分基本定理把底边上的二阶切向导数与 $u_{xx}$ 的延拓值联系起来；再看左边与左下角。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　设 $a,b>0$，$R=(0,a)\times(0,b)$，并设两个连续热源 $f_1,f_2$ 对同一个连续边值 $g$ 各有一个属于 $C^2(\overline R)$ 的经典解 $u_1,u_2$。记 $\|h\|_2=(\int_R|h|^2)^{1/2}$，其中 $h$ 可以是标量或向量。证明
$$
\|\nabla(u_1-u_2)\|_2\le\frac{a}{\sqrt2}\,\|f_1-f_2\|_2.
$$
提示：先从左边沿水平线积分，再用 Cauchy–Schwarz 不等式估计 $u_1-u_2$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　沿用定义 5.1 和定义 5.4 的矩形与数据。设 $z\in\mathcal A_2(g)$ 在 $\mathcal A_2(g)$ 上使 $J_f$ 取得最小值。证明 $-\Delta z=f$ 在 $R$ 内成立。提示：考察 $z+t\phi$，再用 $s\mapsto(s_+)^3$ 构造只在一小圆盘内为正的改动。结合练习 5.3 和练习 5.4 的估计，判断练习 5.3 中的 $J_f$ 在 $\mathcal A_2(0)$ 上是否有下界、是否取得最小值。

</div>
