# 第一百四十二章　固定能量与部件数条件下的高斯高度桥

上一章建立了高度插值过程在半轴上的路径紧性。本章通过布朗运动的时间变换和规范的高斯正交投影构造极限过程，计算约束协方差，验证起点与面积的路径恒等式，并证明完整路径分布在一致范数与绝对积分范数之和所诱导的拓扑下收敛。

## 142.1 未约束高斯尾过程的构造

沿用 $b\to b_0$ 的内部参数，先对固定实参数 $b$ 构造极限过程，最终取 $b=b_0$。记

$$
p_b(x)=\frac1{1+e^{x-b}},\quad H_b(x)=\log(1+e^{b-x}),\quad
A(b)=p_b(0),\ L(b)=H_b(0),\ C(b)=\int_0^\infty xp_b(x)dx .
$$

取标准实布朗运动 $B(s)$，$0\le s\le A(b)$，定义高斯过程

$$
U_b(x)=B(p_b(x)),\qquad x\ge0.
$$

由于 $p_b$ 连续非增至0，布朗运动的路径连续且 $B(0)=0$，所以 $U_b$ 路径连续、趋零。均值为0，而协方差为

$$
\mathbb E[U_b(x)U_b(y)]
=\min(p_b(x),p_b(y))=p_b(\max(x,y)).
$$

$U_b$ 不要求路径为非增函数，其描述的是高度的中心化随机波动。由 $\mathbb E|U_b(x)|\le\sqrt{p_b(x)}\le C_b e^{-x/2}$ 和 Tonelli，$\int |U_b|<\infty$ 几乎必然。因此 $U_b$ 是 $\mathcal X=C_0([0,\infty))\cap L^1$ 中的随机函数。它可由有限区间上的网格插值与连续截断的可测随机函数在 $\mathcal X$ 中几乎必然逼近，由此得 $\mathcal X$ 值可测。

定义约束向量

$$
Y=\begin{pmatrix}U_b(0)\\\int_0^\infty U_b(x)dx\end{pmatrix}.
$$

第二分量在 $L^2$ 中亦有定义：Minkowski 给截断积分尾部 $L^2$ 范数 $\le\int_R^\infty\sqrt{p_b(x)}dx\to0$。有限区间积分可以用 Riemann 和在 $L^2$ 中逼近（由协方差连续性得到均方连续），所以它是高斯线性组合的 $L^2$ 极限。故 $Y$ 以及 $Y$ 与任意有限组 $U_b(x)$ 的联合向量均为中心高斯；这可由相应有限和的特征函数和二阶矩收敛验证。

## 142.2 约束向量的协方差及高斯正交投影

布朗运动时间变换的协方差核给

$$
\begin{aligned}
\operatorname{Cov}(U_b(x),Y_1)&=p_b(x),\\
\operatorname{Cov}(U_b(x),Y_2)&=\int_0^\infty p_b(\max(x,y))dy
=xp_b(x)+H_b(x).
\end{aligned}
$$

后一式将积分拆为 $y\le x$ 与 $y>x$，指数尾保证交换期望积分合法。因而记 $v_b(x)=(p_b(x),xp_b(x)+H_b(x))^T$，与第140章的向量完全相同。再算两个约束之间的协方差，

$$
\operatorname{Var}(Y_1)=A(b),\quad
\operatorname{Cov}(Y_1,Y_2)=\int_0^\infty p_b(x)dx=L(b),
$$

以及

$$
\operatorname{Var}(Y_2)=\int_0^\infty\int_0^\infty p_b(\max(x,y))dxdy
=2\int_0^\infty x p_b(x)dx=2C(b).
$$

双积分最后一步来自对角线零测，将两个区域互换后取较大坐标。故 $\operatorname{Cov}(Y)=\Sigma_b=\left(\begin{smallmatrix}A&L\\L&2C\end{smallmatrix}\right)\succ0$；严格正定性已在第139章通过 $\int (a+cx)^2 q_b(x)dx>0$ 对非零仿射函数证明。

定义去除相应线性约束投影分量的高斯残差过程

$$
\boxed{Z_b(x)=U_b(x)-v_b(x)^T\Sigma_b^{-1}Y.}
$$

$v_b$ 连续、趋零且绝对可积，故 $Z_b\in\mathcal X$ 几乎必然。它的任意有限组观测为中心高斯，协方差恰为

$$
\mathbb E[Z_b(x)Z_b(y)]
=p_b(\max(x,y))-v_b(x)^T\Sigma_b^{-1}v_b(y)=\mathcal K_b(x,y).
$$

同时 $\operatorname{Cov}(Z_b(x),Y)=0$，故任意有限组 $Z_b$ 与 $Y$ 联合高斯且独立。连续路径由可数稠密点上的值确定，因此整个随机路径也独立于 $Y$（先取有限个稠密点，再用生成的 $\sigma$ 代数）。由此得到高斯桥的投影分解：原高斯场可分解成约束贡献 $v_b^T\Sigma_b^{-1}Y$ 及独立残差 $Z_b$。若使用这个独立分解定义给定约束值 $Y=y$ 的条件高斯分布，它在所有 $y$ 精确有该残差协方差（且均值为 $v_b^T\Sigma_b^{-1}y$），这避免直接除以概率0的事件。

## 142.3 起点与面积的路径恒等式

由 $v_b(0)=\Sigma_b(1,0)^T$，

$$
Z_b(0)=U_b(0)-(1,0)Y=0.
$$

同样 $\int_0^\infty v_b(x)dx=(L(b),2C(b))^T=\Sigma_b(0,1)^T$，其中第二分量由 $\int xp_b=C(b)$ 和 $\int H_b=C(b)$ 相加得到。所以

$$
\int_0^\infty Z_b(x)dx=\int U_b-(0,1)Y=0 .
$$

这两个恒等式几乎必然成立，分别对应固定部件数和固定大小的约束。这些等式对应有限位置的核关系 $\mathcal K_b(0,y)=0$、$\int\mathcal K_b(x,y)dx=0$，且整条随机路径已被证明绝对可积，因而是随机路径上的恒等式。对 $x>0$，仍有 $\operatorname{Var}Z_b(x)>0$（由第140章阈值函数不是仿射函数的加权投影证明），故施加两个线性约束后，正位置的高度波动仍非退化。

## 142.4 条件高度过程的路径中心极限定理

以下考虑固定部件数及大小的互异部件分拆。保持第140–141章的内部鞍点参数选择 $b\to b_0,t\downarrow0$。对真实高度 $H_t(x)=t\sum_{tj>x}\xi_j$ 定义 $Z_t(x)=(H_t(x)-H_b(x))/\sqrt t$，记 $\widetilde Z_t$ 为节点值的连续线性插值。在条件事件 $E_t$ 下，第141章证明 $\widetilde Z_t$ 的概率律在可分 Banach 空间 $\mathcal X$ 中紧。任取一条子序列，根据 Prokhorov 紧性定理，可以再取一条弱收敛子列，极限为某个 $\mathcal X$ 上的概率律。对任何有限组固定点 $x_1,\ldots,x_m$，点值映射 $\mathcal X\to\mathbb R^m$ 连续，故极限的点值联合分布由连续映射定理确定。

第140章的条件有限维中心极限给 $Z_t(x_1),\ldots,Z_t(x_m)$ 趋于协方差 $(\mathcal K_{b_0}(x_i,x_j))$ 的中心高斯。第141章中 $\widetilde Z_t$ 与 $Z_t$ 的一致误差趋零，所以插值过程有相同的有限维极限。因此任意弱聚点与第2节构造的 $Z_{b_0}$ 具有相同有限维分布。

还需证明 $\mathcal X$ 中的完整 Borel 路径律确实由点值决定，而不仅是连续函数的集合意义唯一。取非负有理数的可数稠密集合。连续函数的上确界范数是有理点模的上确界；其 $L^1$ 范数可先在整数有限区间用有理网格的 Riemann 和求极限，再令区间右端趋无穷。因此对任意固定 $g\in\mathcal X$，$\|z-g\|_\mathcal X$ 可由这些点值经可数上确界与极限计算，是点值生成的 $\sigma$ 代数可测。$\mathcal X$ 可分，故任意开集为可数范数球之并，所有 Borel 集均由该 $\sigma$ 代数生成；反向包含由点值连续性显然成立。这样具有相同有限维分布的两个 $\mathcal X$ 路径概率必相同。

因此，所有子序列的弱聚点均为 $Z_{b_0}$ 的律；紧性给整个序列收敛：

$$
\boxed{\mathcal L(\widetilde Z_t\mid E_t)
\ \xrightarrow{\ d\ }\ \mathcal L(Z_{b_0})
\quad\text{在 }\mathcal X\text{ 的范数拓扑下}.}
$$

该定理在同时控制一致范数及绝对积分范数的路径拓扑下成立。原过程 $Z_t$ 是阶梯高度减去连续中心，不属于 $C_0$ 空间；故上述收敛陈述针对连续插值过程，并通过第141章对原过程的一致及积分误差控制将相应观测结论转回原高度。不能直接将不连续原过程称为在 $C_0$ 内的随机元。

## 142.5 有界积分泛函的极限

若 $a\in L^\infty([0,\infty))$，线性泛函 $g\mapsto\int a(x)g(x)dx$ 在 $\mathcal X$ 连续，因此由路径中心极限定理与第141章的积分误差估计，在条件概率下 $\int a Z_t$ 趋于 $\int a Z_{b_0}$ 的分布。后者是中心高斯：由 $Z_b$ 的均方连续性，在有限区间分成网格单元 $I_i$ 并取各单元一点 $x_i$，用 $\sum_i Z_b(x_i)\int_{I_i}a(x)dx$ 逼近积分，$L^2$ 误差至多 $\|a\|_\infty$ 乘区间长度及网格尺度上的均方连续模，不要求 $a$ Riemann 可积。再用 $\|a\|_\infty\int_R^\infty\sqrt{p_b(x)}dx$ 控制积分尾，故可用有限个点值的线性组合在 $L^2$ 中逼近整个积分，故极限积分是高斯随机变量。其协方差由核 $\mathcal K_b$ 通过双积分得到，例如对两个实有界测试 $a,d$，

$$
\operatorname{Cov}\!\left(\int a Z_b,\int d Z_b\right)
=\int_0^\infty\!\int_0^\infty a(x)d(y)\mathcal K_b(x,y)dxdy.
$$

因 $\sqrt{\mathbb E Z_b(x)^2}\le\sqrt{p_b(x)}$（正交投影只能减小方差），右边绝对收敛。选择 $a=1$ 即得面积波动为零。事实上原条件分拆满足 $H_t(0)=H_b(0)$ 及 $\int H_t=\int H_b=C(b)$，所以原 $Z_t(0)=0,\int Z_t=0$ 精确成立；插值在0处保持同一值，在积分上与原过程误差趋零。路径空间的这两个连续泛函保证弱极限满足相同约束，与第3节的高斯构造完全一致。上述论证分别从投影构造和路径弱收敛验证极限约束。

## 142.6 习题

<div data-mb-exercise="ch142-ex01">

证明布朗运动的时间变换尾过程的协方差、连续性及路径的绝对可积性，并验证两个约束组成的联合高斯向量。

</div>

<div data-mb-exercise="ch142-ex02">

逐项计算约束向量的协方差与交叉协方差，验证投影残差的核以及与约束向量的独立性。

</div>

<div data-mb-exercise="ch142-ex03">

直接计算投影过程在起点和整条半轴上的两个路径约束，解释为何这比有限维核的零方向更强。

</div>

<div data-mb-exercise="ch142-ex04">

用第141章路径紧性和第140章有限维收敛证明 $\mathcal X$ 中的完整弱收敛，说明其 Borel 律为何由有理点值决定。

</div>

<div data-mb-exercise="ch142-ex05">

证明有界积分测试的中心极限和协方差表达，利用原整数约束再次验证极限面积约束。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十二章)
