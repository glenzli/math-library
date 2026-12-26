# 第一百八十七章　Kesten 谱测度的树递推与返回概率矩

上一章给出了自由群邻接算子的范数及其全谱区间，然而知道谱的支撑还不足以确定规范迹下的谱分布。本章将正则树从根切开，比较完整根邻接算子与只有固定数量子枝的半无限树邻接算子。利用 resolvent 方程消去各枝条上的向量，得到一个自洽二次方程；其在上半复平面的正确分支由 resolvent 的无穷远行为选定。随后求根 resolvent 的实轴边界值，通过直接的 Poisson 核逼近恢复 Kesten 谱密度，并以其矩表示证明随机游走返回概率的精确指数衰减率。

## 187.1　半树 resolvent 的自洽方程

仍设 $G=F_r$、$d=2r\ge4$、$q=d-1>1$，$T$ 为第 186 章的正则树邻接算子。切去一条通向父顶点的边后，一个子树顶点成为新根，每个顶点恰有 $q$ 个后继子顶点。设这个无限根树的邻接算子为 $B$，根向量为 $\delta_o$。它有界自伴，因为每个顶点邻接数至多 $d$；也可由第 186.1 节相同树边估计得范数至多 $2\sqrt q$（半树根的子边数量为 $q$）。

对 $z$ 在上半平面 $\operatorname{Im}z>0$，记
$$
h(z)=\langle\delta_o,(zI-B)^{-1}\delta_o\rangle,\qquad
G(z)=\langle e_0,(zI-T)^{-1}e_0\rangle .
$$
自伴谱在实轴，故两个 resolvent 均存在；由谱定理，$h$ 与 $G$ 的虚部均严格为负，并在 $|z|\to\infty$ 时（例如 $z=iy$、$y\to+\infty$）渐近于 $1/z$。

**命题 187.1（切树的二次方程）。** 对上半平面 $z$，
$$
h(z)=\frac1{z-qh(z)},\qquad G(z)=\frac1{z-dh(z)}.
\tag{187.1}
$$

**证明。** 半树 Hilbert 空间分解为根的一维空间与 $q$ 个子枝的正交直和；每个子枝本身与同一个半树等距。在求解 $(zI-B)y=\delta_o$ 时写 $y=y_0\delta_o+\sum_{j=1}^q y_j$。若 $\delta_{o_j}$ 为第 $j$ 个子枝根向量，枝上方程为
$$
(zI-B_j)y_j=y_0\delta_{o_j}.
$$
这里 $B_j$ 与 $B$ 酉等价，故 $y_j=y_0(zI-B_j)^{-1}\delta_{o_j}$，其根坐标为 $y_0h(z)$。根坐标方程则为 $z y_0-\sum_j\langle\delta_{o_j},y_j\rangle=1$，所以 $(z-qh(z))y_0=1$；而 $y_0=h(z)$，得第一式。完整正则树的根有 $d$ 个同样的半树分枝，完全相同的坐标消元给第二式。证毕。

## 187.2　解析分支与根 Green 函数

**定理 187.2（半树 resolvent 的正确平方根分支）。** 对 $\operatorname{Im}z>0$，
$$
h(z)=\frac{z-\sqrt{z-2\sqrt q}\,\sqrt{z+2\sqrt q}}{2q},
\tag{187.2}
$$
两处因子的平方根均取主平方根（在上半平面其辐角为原来辐角的一半）。这两个平方根的乘积等于 $z^2-4q$ 的一个平方根。

**证明。** 由 (187.1) 重排得 $q h(z)^2-z h(z)+1=0$。令
$$
D(z)=\sqrt{z-2\sqrt q}\,\sqrt{z+2\sqrt q}.
$$
对上半平面，两个因子均非零并全纯，故 $D(z)$ 非零全纯，满足 $D(z)^2=z^2-4q$。方程两个根为 $(z\pm D(z))/(2q)$，在上半平面彼此不同。当 $z=iy$ 且 $y>0$ 时，两因子的辐角和为 $\pi$，故 $D(iy)=i\sqrt{y^2+4q}$。于是负号分支
$$
\frac{iy-i\sqrt{y^2+4q}}{2q}
=\frac{-2i}{y+\sqrt{y^2+4q}}
$$
随 $y\to+\infty$ 渐近于 $1/(iy)$；正号分支模长趋于无穷。resolvent 的 $h$ 在该轴上模长不超过 $1/y$，故大 $y$ 时只可能是负号分支。两个根在整个上半平面连续且从不相交，而 $h$ 连续并总等于其一，故它不能切换分支。由上半平面连通性得 (187.2)。证毕。

**推论 187.3（实轴边界值）。** 对 $|x|<2\sqrt q$，
$$
h(x+i0)=\frac{x-i\sqrt{4q-x^2}}{2q},\qquad
G(x+i0)=\frac{2q}{(q-1)x+i d\sqrt{4q-x^2}} .
\tag{187.3}
$$
对 $|x|\ge2\sqrt q$，$G(x+i0)$ 为有限实数。

**证明。** 由主平方根的上半平面边界，当 $-2\sqrt q<x<2\sqrt q$ 时，第一个因子为正虚数、第二个为正实数，乘积为 $i\sqrt{4q-x^2}$。代入 (187.2) 和 $G=1/(z-dh)$，并用 $d=q+1$ 得第一部分。区间外（含端点），两个平方根的乘积为实值，且
$$
|h(x+i0)|
=\frac{2}{|x|+\sqrt{x^2-4q}}\le q^{-1/2}.
$$
因此 $|x-dh(x+i0)|\ge 2\sqrt q-d/\sqrt q=(q-1)/\sqrt q>0$。所以外部及端点的分母不会消失，$G$ 边界为有限实数。区间内部则由 (187.3) 的严格正虚分母项知不为零。于是这些边界值连续拼接；主平方根在闭上半平面的连续性和分母非零性还表明 $G(x+iy)$ 在每个实轴紧区间上当 $y\downarrow0$ 一致趋于上述边界值。证毕。

分支选择和端点分母的检查十分关键：另一平方根分支并非所需的根 resolvent，而分母若在某个实点消失，就可能额外产生谱测度的原子。

## 187.3　由边界虚部恢复谱密度

令 $\mu$ 为 $T$ 相对于根向量 $e_0$ 的谱测度。由谱定理，对于 $z$ 在上半平面，
$$
G(z)=\int_{\mathbb R}\frac1{z-x}\,d\mu(x),
$$
其中 $\mu$ 为概率测度，其支撑包含于 $[-2\sqrt q,2\sqrt q]$。又因规范迹为根向量态，这正是 $T$ 的迹谱测度。

先直接说明如何从边界虚部恢复测度。设 $\phi$ 为实轴上的连续紧支撑函数，$y>0$，将
$$
-\frac1\pi\operatorname{Im}G(u+iy)
=\int_{\mathbb R}\frac{y}{\pi((u-x)^2+y^2)}\,d\mu(x)
$$
乘以 $\phi(u)$ 后积分，Fubini 定理适用，因为 $\phi$ 有界、$\mu$ 为有限测度且 Poisson 核在 $u$ 上的积分为一。得到
$$
\int_{\mathbb R}\phi(u)\left(-\frac1\pi\operatorname{Im}G(u+iy)\right)du
=\int_{\mathbb R}(\phi*P_y)(x)\,d\mu(x),
\quad P_y(t)=\frac{y}{\pi(t^2+y^2)}.
$$
Poisson 核为近似单位：由 $\phi$ 的一致连续性，给定 $\delta>0$ 后在 $|t|\le\delta$ 的差 $\phi(x-t)-\phi(x)$ 可统一控制，而
$$
\int_{|t|>\delta}P_y(t)\,dt\le\frac{2y}{\pi\delta}\longrightarrow0 .
$$
故 $\phi*P_y\to\phi$ 一致收敛。若左边的 resolvent 虚部在 $\phi$ 的支撑上一致趋于连续边界函数，则左边也收敛，并得到 $\int\phi\,d\mu=\int\phi(u)(-\operatorname{Im}G(u+i0)/\pi)\,du$。

**定理 187.4（Kesten 谱测度）。** 对自由群 $F_r$，$T$ 的规范迹谱测度纯绝对连续，密度为
$$
\frac{d\mu}{dx}(x)=
\begin{cases}
\displaystyle \frac{d}{2\pi}\,\frac{\sqrt{4q-x^2}}{d^2-x^2},& |x|\le2\sqrt q,\\[6pt]
0,&|x|>2\sqrt q.
\end{cases}
\tag{187.4}
$$

**证明。** 在区间内部，令 $b=\sqrt{4q-x^2}>0$。由 (187.3)，
$$
-\operatorname{Im}G(x+i0)
=\frac{2qd\,b}{(q-1)^2x^2+d^2(4q-x^2)}.
$$
分母利用 $d=q+1$ 可化简为 $4q(d^2-x^2)$。故除以 $\pi$ 得 (187.4)。实轴外部虚部为零；两个端点分母非零、根号趋零，所以端点处密度定义为零并连续。推论 187.3 已证明在任意紧实区间上一致的边界收敛，由前面的 Poisson 核论证，对所有连续紧支撑函数，谱测度积分与 (187.4) 密度积分一致。两者为有限 Borel 测度，由积分唯一性得完全相等。这同时排除了潜在的额外原子或奇异连续部分，且因为 $\mu$ 是根单位向量的谱测度，密度积分自动为一。证毕。

因 $d^2-4q=(q-1)^2>0$，在 $q>1$ 情形密度分母在整个闭支撑上有正下界。公式中根号在端点趋零，内部每点密度严格正。

## 187.4　矩公式与精确返回指数率

**推论 187.5（随机游走的矩表示）。** 对归一化转移算子 $P=T/d$ 的返回概率 $p_n$，有
$$
p_n=\int_{-2\sqrt q}^{2\sqrt q}(x/d)^n
\,\frac d{2\pi}\frac{\sqrt{4q-x^2}}{d^2-x^2}\,dx.
\tag{187.5}
$$
特别地
$$
\lim_{m\to\infty} p_{2m}^{1/(2m)}=\frac{2\sqrt q}d .
\tag{187.6}
$$

**证明。** 由谱定理 $\langle e_0,P^n e_0\rangle=\int(x/d)^n\,d\mu(x)$，再代入定理 187.4 得矩表示。记 $L=2\sqrt q$。上界 $p_{2m}\le(L/d)^{2m}$ 来自概率测度归一性。反向给任意 $0<\varepsilon<L$，密度在区间 $(L-\varepsilon,L)$ 的内部严格正，故该区间质量 $c_\varepsilon>0$。限制积分到此区间给
$$
p_{2m}\ge c_\varepsilon\left(\frac{L-\varepsilon}{d}\right)^{2m}.
$$
取 $2m$ 次方根、令 $m\to\infty$，其中 $c_\varepsilon^{1/(2m)}\to1$，再令 $\varepsilon\downarrow0$，和上界合并得 (187.6)。证毕。

由此可知自由群简单随机游走的指数返回率确实达到平方空间谱半径，而非只是上一章的指数上界。奇数矩为零来自密度偶对称（亦来自树的二分性）。偶数矩的详细次指数因子需要另作渐近分析，本章不从指数极限中直接推出。

## 习题

[查看本章题解](SOLUTIONS.md#第一百八十七章)

<div data-mb-exercise="ch187-ex01">

**练习 187.1（虚轴上的半树 resolvent）。** 对 $y>0$，计算 $h(iy)$ 的纯虚表达，证明其虚部为负，并验证 $y h(iy)\to-i$ 当 $y\to\infty$。

</div>

<div data-mb-exercise="ch187-ex02">

**练习 187.2（中心密度与端点）。** 对 $r=2$，写出 Kesten 密度，计算其在 $x=0$ 及支撑两个端点的值，检查分母在支撑上是否可能为零。

</div>

<div data-mb-exercise="ch187-ex03">

**练习 187.3（归一化的谱密度变换）。** 若 $\nu$ 是转移算子 $P=T/d$ 的迹谱测度，由 (187.4) 推导 $\nu$ 在变量 $t=x/d$ 下的密度和支撑。

</div>

<div data-mb-exercise="ch187-ex04">

**练习 187.4（原子诊断）。** 对任意有限概率测度 $\sigma$，记 $F(z)=\int (z-u)^{-1}\,d\sigma(u)$。证明 $\lim_{y\downarrow0}-y\operatorname{Im}F(x+iy)=\sigma(\{x\})$，再说明推论 187.3 的有限边界值如何排除 Kesten 测度中的原子。

</div>

<div data-mb-exercise="ch187-ex05">

**练习 187.5（根谱矩与返回率）。** 对 $F_2$，利用第 186 章的径向递推给出 $p_2,p_4$。由 (187.6) 计算 $\lim_{m\to\infty}p_{2m}^{1/m}$，并说明这不是 $p_{2m}$ 的精确表达式。

</div>
