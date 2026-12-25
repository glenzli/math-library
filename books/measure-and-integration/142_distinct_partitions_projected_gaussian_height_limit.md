# 第一百四十二章 固定大小及部件数分拆的 Gaussian 高度桥与面积约束

第140章得到有限位置高度波动的 Schur 补协方差，第141章又建立在半轴上同时考虑一致范数和绝对积分范数的路径紧性。本章显式构造具有该协方差核的 Gaussian 连续过程，将其解释为两个精确宏观约束的 Gaussian 正交投影，再证明完整路径分布收敛。由于保留积分范数，极限的面积约束也将成为真正的路径恒等式。

## 142.1 未约束的 Gaussian 尾过程

沿用 $b\to b_0$ 的典型参数，以下构造对固定实参数 $b$ 进行，最后取 $b=b_0$。记

$$
p_b(x)=\frac1{1+e^{x-b}},\quad H_b(x)=\log(1+e^{b-x}),\quad
A(b)=p_b(0),\ L(b)=H_b(0),\ C(b)=\int_0^\infty xp_b(x)dx .
$$

取标准实 Brownian 运动 $B(s)$，$0\le s\le A(b)$，定义 Gaussian 过程

$$
U_b(x)=B(p_b(x)),\qquad x\ge0.
$$

由于 $p_b$ 连续非增至0，Brownian 路径连续且 $B(0)=0$，所以 $U_b$ 路径连续、趋零。均值为0，而协方差为

$$
\mathbb E[U_b(x)U_b(y)]
=\min(p_b(x),p_b(y))=p_b(\max(x,y)).
$$

$U_b$ 不必路径非增，因为它表示高度的中心化波动而非高度本身。由 $\mathbb E|U_b(x)|\le\sqrt{p_b(x)}\le C_b e^{-x/2}$ 和 Tonelli，$\int |U_b|<\infty$ 几乎必然。因此 $U_b$ 是 $\mathcal X=C_0([0,\infty))\cap L^1$ 中的随机函数。它可由有限区间上的网格插值后截断的可测随机函数在 $\mathcal X$ 中几乎必然逼近，故其 $\mathcal X$ 值可测。

定义约束向量

$$
Y=\begin{pmatrix}U_b(0)\\\int_0^\infty U_b(x)dx\end{pmatrix}.
$$

第二分量在 $L^2$ 中亦有定义：Minkowski 给截断积分尾部 $L^2$ 范数 $\le\int_R^\infty\sqrt{p_b(x)}dx\to0$。有限区间积分可以用 Riemann 和在 $L^2$ 中逼近（由协方差连续性得到均方连续），所以它是 Gaussian 线性组合的 $L^2$ 极限。故 $Y$ 以及 $Y$ 与任意有限组 $U_b(x)$ 的联合向量均为中心 Gaussian；这可由相应有限和的特征函数和二阶矩收敛验证。

## 142.2 约束协方差与投影公式

Brownian 尾核给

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

双积分最后一步来自对角线零测，将两个区域互换后取较大坐标。故 $\operatorname{Cov}(Y)=\Sigma_b=\left(\begin{smallmatrix}A&L\\L&2C\end{smallmatrix}\right)\succ0$；严格正定性已由第139章以 $\int (a+cx)^2 q_b(x)dx>0$ 对非零仿射函数给出。

定义去掉线性约束方向的 Gaussian 残差过程

$$
\boxed{Z_b(x)=U_b(x)-v_b(x)^T\Sigma_b^{-1}Y.}
$$

$v_b$ 连续、趋零且绝对可积，故 $Z_b\in\mathcal X$ 几乎必然。它的任意有限组观测为中心 Gaussian，协方差恰为

$$
\mathbb E[Z_b(x)Z_b(y)]
=p_b(\max(x,y))-v_b(x)^T\Sigma_b^{-1}v_b(y)=\mathcal K_b(x,y).
$$

同时 $\operatorname{Cov}(Z_b(x),Y)=0$，故任意有限组 $Z_b$ 与 $Y$ 联合 Gaussian 且独立。连续路径由可数稠密点上的值确定，因此整个路径的随机信息也独立于 $Y$（先取有限个稠密点，再用生成的 $\sigma$ 代数）。这解释了 Gaussian 桥的意义：原 Gaussian 场可分解成约束贡献 $v_b^T\Sigma_b^{-1}Y$ 及独立残差 $Z_b$。若使用这个独立分解定义给定约束值 $Y=y$ 的条件 Gaussian 分布，它在所有 $y$ 精确有该残差协方差（且均值为 $v_b^T\Sigma_b^{-1}y$），这避免直接除以概率0的事件。

## 142.3 两个路径约束严格消失

由 $v_b(0)=\Sigma_b(1,0)^T$，

$$
Z_b(0)=U_b(0)-(1,0)Y=0.
$$

同样 $\int_0^\infty v_b(x)dx=(L(b),2C(b))^T=\Sigma_b(0,1)^T$，其中第二分量由 $\int xp_b=C(b)$ 和 $\int H_b=C(b)$ 相加得到。所以

$$
\int_0^\infty Z_b(x)dx=\int U_b-(0,1)Y=0 .
$$

这两个恒等式几乎必然成立，分别对应固定部件数和固定大小的约束。它们比有限位置的核关系 $\mathcal K_b(0,y)=0$、$\int\mathcal K_b(x,y)dx=0$ 更直接，因为这里对整条随机路径的绝对积分已经证明存在，而不是从形式协方差推断积分恒等式。对 $x>0$，仍有 $\operatorname{Var}Z_b(x)>0$（由第140章阈值函数不是仿射函数的加权投影证明），说明去掉两个宏观方向后高度仍有真正的随机波动。

## 142.4 条件路径中心极限

现在回到固定部件数及大小的不同部件分拆。保持第140–141章的内点选参 $b\to b_0,t\downarrow0$。对真实高度 $H_t(x)=t\sum_{tj>x}\xi_j$ 定义 $Z_t(x)=(H_t(x)-H_b(x))/\sqrt t$，记 $\widetilde Z_t$ 为节点值的连续线性插值。在条件事件 $E_t$ 下，第141章证明 $\widetilde Z_t$ 的概率律在可分 Banach 空间 $\mathcal X$ 中紧。任取任何子序列，根据 Prokhorov 紧性定理，可以再取一条弱收敛子列，极限为某个 $\mathcal X$ 上的概率律。对任何有限组固定点 $x_1,\ldots,x_m$，点值映射 $\mathcal X\to\mathbb R^m$ 连续，故极限的点值联合分布由连续映射定理确定。

第140章的条件有限维中心极限给 $Z_t(x_1),\ldots,Z_t(x_m)$ 趋于协方差 $(\mathcal K_{b_0}(x_i,x_j))$ 的中心 Gaussian。第141章中 $\widetilde Z_t$ 与 $Z_t$ 的一致误差趋零，所以插值过程有相同的有限维极限。因此任意弱聚点与第2节构造的 $Z_{b_0}$ 具有相同有限维分布。

还需要确认 $\mathcal X$ 中的完整 Borel 路径律确实由点值决定，而不仅是连续函数的集合意义唯一。取非负有理数的可数稠密集合。连续函数的上确界范数是有理点模的上确界；其 $L^1$ 范数可先在整数有限区间用有理网格的 Riemann 和求极限，再令区间右端趋无穷。因此对任意固定 $g\in\mathcal X$，$\|z-g\|_\mathcal X$ 可由这些点值经可数上确界与极限计算，是点值生成的 $\sigma$ 代数可测。$\mathcal X$ 可分，故任意开集为可数范数球之并，所有 Borel 集均由该 $\sigma$ 代数生成；反向包含由点值连续性显然成立。这样具有相同有限维分布的两个 $\mathcal X$ 路径概率必相同。

遂所有子序列弱聚点均为 $Z_{b_0}$ 的律；紧性给整个序列收敛：

$$
\boxed{\mathcal L(\widetilde Z_t\mid E_t)
\ \xrightarrow{\ d\ }\ \mathcal L(Z_{b_0})
\quad\text{在 }\mathcal X\text{ 的范数拓扑下}.}
$$

这是一项同时控制一致及绝对积分误差的完整高度路径中心极限。原过程 $Z_t$ 是阶梯高度减去连续中心，不属于 $C_0$ 空间；因此严格的陈述针对插值过程，并通过第141章对原过程的一致及积分误差控制将相应观测结论转回原高度。不能直接将不连续原过程称为在 $C_0$ 内的随机元。

## 142.5 连续函数泛函的极限及守恒复核

若 $a\in L^\infty([0,\infty))$，线性泛函 $g\mapsto\int a(x)g(x)dx$ 在 $\mathcal X$ 连续，因此由路径中心极限与第141章积分误差，条件下 $\int a Z_t$ 趋于 $\int a Z_{b_0}$ 的分布。后者是中心 Gaussian：用对 $U_b$ 的均方连续性、有限区间的简单函数逼近及 $\sqrt{p_b}$ 的积分尾控制，可以用有限个点观测在 $L^2$ 逼近该积分，所以为 Gaussian。其协方差由核 $\mathcal K_b$ 通过双积分得到，例如对两个实有界测试 $a,d$，

$$
\operatorname{Cov}\!\left(\int a Z_b,\int d Z_b\right)
=\int_0^\infty\!\int_0^\infty a(x)d(y)\mathcal K_b(x,y)dxdy.
$$

因 $\sqrt{\mathbb E Z_b(x)^2}\le\sqrt{p_b(x)}$（正交投影只能减小方差），右边绝对收敛。选择 $a=1$ 即得面积波动为零。事实上原条件分拆满足 $H_t(0)=H_b(0)$ 及 $\int H_t=\int H_b=C(b)$，所以原 $Z_t(0)=0,\int Z_t=0$ 精确成立；插值在0处保持同一值，在积分上与原过程误差趋零。路径空间的两连续泛函又直接迫使弱极限满足相同约束，与第3节的 Gaussian 构造完全一致。这里强调两种验证：一是具体 Gaussian 投影的代数恒等式，二是原精确整数约束结合强路径拓扑的传递。

## 习题

<div data-mb-exercise="ch142-ex01">

证明 Brownian 时间变换尾过程的协方差、连续性及绝对积分可积性，并验证两个约束组成的联合 Gaussian 向量。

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

证明有界积分测试的中心极限和协方差表达，使用精确原整数约束独立复核极限面积约束。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十二章)
