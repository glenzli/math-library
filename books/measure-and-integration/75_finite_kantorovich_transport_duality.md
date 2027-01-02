# 第七十五章　有限最优运输的 Kantorovich 对偶

最优运输问题在所有具有指定边缘的耦合中最小化给定成本的积分。有限情形可由非负矩阵表示运输方案，并由一对满足成本约束的对偶势刻画最优值。本章采用有限维闭凸锥分离证明 Kantorovich 对偶定理，为后续向度量空间的推广奠定基础。

## 75.1 有限运输问题与弱对偶

设非空有限源点集 $X=\{x_1,\ldots,x_m\}$、目标点集 $Y=\{y_1,\ldots,y_n\}$，质量 $a_i,b_j\ge0$，满足 $\sum_i a_i=\sum_j b_j=1$。允许某些质量为零。耦合矩阵的集合为

$$
\Pi(a,b)=\left\{\gamma_{ij}\ge0:
\sum_j\gamma_{ij}=a_i,\ \sum_i\gamma_{ij}=b_j\right\}.
$$

它非空，因为 $\gamma_{ij}=a_i b_j$ 为独立耦合矩阵；同时所有元素在 $[0,1]$ 内，集合闭且有界，故紧。给定有限实成本矩阵 $c=(c_{ij})$，原问题的最优值

$$
V=\min_{\gamma\in\Pi(a,b)}\sum_{i,j}c_{ij}\gamma_{ij}
$$

由连续性达到。取实值对偶势向量 $\phi=(\phi_i)$ 与 $\psi=(\psi_j)$，要求

$$
\phi_i+\psi_j\le c_{ij}\qquad(1\le i\le m,\ 1\le j\le n).
$$

则对任意运输矩阵，

$$
\sum_i a_i\phi_i+\sum_j b_j\psi_j
=\sum_{i,j}\gamma_{ij}(\phi_i+\psi_j)
\le\sum_{i,j}c_{ij}\gamma_{ij}.
$$

任意可行对偶势给出原问题最优值的下界。这即为弱对偶不等式。

## 75.2 闭凸锥分离与 Kantorovich 强对偶定理

定义 $\mathbb R^{m+n+1}$ 中的凸锥

$$
K=\left\{\left(
(\sum_j\eta_{ij})_i,\,
(\sum_i\eta_{ij})_j,\,
\sum_{i,j}c_{ij}\eta_{ij}+t
\right):\eta_{ij}\ge0,\ t\ge0\right\}.
$$

它是凸锥，因为参数非负且表达式线性。它也是闭集：若其中一列向量收敛，则其第一组坐标之和（即 $\sum_{i,j}\eta_{ij}$）有界，所以所有 $\eta_{ij}$ 有界。抽取子列使矩阵收敛至非负矩阵；最后一个坐标减去运输成本确定 $t$，故 $t$ 沿同一子列趋于非负值，极限仍在锥中。

取 $\epsilon>0$，则点 $(a,b,V-\epsilon)\notin K$，否则其锥表示将给出成本不大于 $V-\epsilon$ 的耦合。由有限维闭凸锥与外点的严格分离（锥含原点且对非负倍数封闭，故分离泛函在整个锥上非负），存在实向量 $(u,v,w)$，使

$$
(u,v,w)\cdot k\ge0\quad(k\in K),\qquad
u\cdot a+v\cdot b+w(V-\epsilon)<0.
$$

由于 $(0,0,1)\in K$，有 $w\ge0$。又因 $(a,b,V)\in K$，两式相减说明 $w\epsilon>0$，因此 $w>0$。对每个恰有一个元素为一、其余为零的矩阵 $\eta$ 使用非负性，得

$$
u_i+v_j+wc_{ij}\ge0.
$$

令 $\phi_i=-u_i/w,\ \psi_j=-v_j/w$，则所得对偶势可行，且

$$
\sum_i a_i\phi_i+\sum_j b_j\psi_j>V-\epsilon.
$$

结合弱对偶和 $\epsilon$ 的任意性，便证明

$$
\boxed{
V=\sup_{\phi_i+\psi_j\le c_{ij}}
\left(\sum_i a_i\phi_i+\sum_j b_j\psi_j\right).}
$$

对有限实成本矩阵，双势对偶的上确界亦可达到；以下直接证明。给定任意可行对偶势 $(\phi,\psi)$，依次令

$$
\widehat\phi_i=\min_j(c_{ij}-\psi_j),\qquad
\widehat\psi_j=\min_i(c_{ij}-\widehat\phi_i).
$$

第一步可得 $\widehat\phi_i\ge\phi_i$ 且 $\widehat\phi_i+\psi_j\le c_{ij}$，由第二步可得 $\widehat\psi_j\ge\psi_j$，更新后的对偶势仍可行，且目标函数值不减。记 $M=\max_{i,j}|c_{ij}|$，利用对任意 $j$ 都有 $|c_{ij}-c_{1j}|\le 2M$，在第一式对两行分别取最小值，得 $|\widehat\phi_i-\widehat\phi_1|\le2M$。从每个 $\widehat\phi_i$ 减去 $\widehat\phi_1$，并将该常数加到每个 $\widehat\psi_j$ 上，两边缘的总质量相等，故目标函数值不变；第二个最小值等式在归一化后仍成立（右侧所有候选值同时加同一常数）。归一化后分别有 $|\widehat\phi_i|\le2M$、$|\widehat\psi_j|\le3M$。将此构造用于目标趋于 $V$ 的一列可行价格，归一化后的对偶势均属于同一个有限维紧盒，抽取收敛子列。极限仍然可行，目标由连续性等于 $V$。因此上式的 $\sup$ 可以换为 $\max$，该结论也适用于含零质量坐标的边缘。

## 75.3 互补松弛条件与有限运输实例

对任意可行矩阵和对偶势，原、对偶目标值之差为

$$
\sum_{i,j}c_{ij}\gamma_{ij}-
\left(\sum_i a_i\phi_i+\sum_j b_j\psi_j\right)
=\sum_{i,j}\gamma_{ij}(c_{ij}-\phi_i-\psi_j).
$$

右侧每项非负。若原、对偶目标值相等，则所有 $\gamma_{ij}>0$ 的位置都满足 $\phi_i+\psi_j=c_{ij}$；反过来，若可行矩阵仅在满足对偶约束等式的位置取正值，差额为零，原问题与对偶问题同时最优。

例如，

$$
a=(2/3,1/3),\quad b=(1/4,3/4),\quad
c=\begin{pmatrix}0&3\\2&1\end{pmatrix}.
$$

令 $\gamma_{11}=s$，由行和、列和约束得

$$
\gamma=\begin{pmatrix}
s&2/3-s\\
1/4-s&1/12+s
\end{pmatrix},\qquad 0\le s\le1/4.
$$

成本 $31/12-4s$ 在 $s=1/4$ 最小，得到 $V=19/12$。另一方面，取 $\phi=(0,-2),\psi=(0,3)$，其对偶势之和的矩阵是

$$
(\phi_i+\psi_j)_{ij}=\begin{pmatrix}0&3\\-2&1\end{pmatrix}\le c.
$$

对偶值为 $-2/3+9/4=19/12$，且运输矩阵的三个正值位置均满足互补松弛等式，从而也可由互补松弛条件验证最优性。

## 75.4 有限度量空间的单势 Lipschitz 对偶

令两份概率质量均定义于同一非空有限度量空间 $M=\{z_1,\ldots,z_N\}$，成本为 $d(z_i,z_j)$，记最小值 $W_1(a,b)$。定义 $1$-Lipschitz 势为满足 $|f(z_i)-f(z_j)|\le d(z_i,z_j)$ 的函数。

对任意可行对偶势 $(\phi,\psi)$，定义

$$
f(x)=\min_{y\in M}(d(x,y)-\psi(y)).
$$

每个 $x\mapsto d(x,y)-\psi(y)$ 都是 $1$-Lipschitz 的，有限个此类函数的逐点最小值仍为同一 Lipschitz 类（可用三角不等式在两点间比较各项后取最小值）。由 $\phi(x)+\psi(y)\le d(x,y)$，得 $f(x)\ge\phi(x)$；取 $y=x$ 又得 $f(x)\le-\psi(x)$。故新的对偶势对 $(f,-f)$ 可行而且其目标函数值不低于原对偶目标值。强对偶因此化为单势公式

$$
W_1(a,b)=\max_{\operatorname{Lip}(f)\le1}\sum_i f(z_i)(a_i-b_i).
$$

下面验证该最大值存在：常数平移不改变目标值；固定 $f(z_1)=0$ 后，Lipschitz 条件使 $|f(z_i)|\le d(z_i,z_1)$，允许的向量集合闭且有界。由目标函数连续性知最大值存在。

该公式将运输成本的最小化转化为同一度量空间上 Lipschitz 测试函数的积分差最大化。

## 75.5 习题

<div data-mb-exercise="ch75-ex01">

证明任意两个有限概率质量向量之间的运输矩阵集合非空且紧。对任意可行对偶势证明弱对偶与非负差额公式。

</div>

<div data-mb-exercise="ch75-ex02">

证明 75.2 的运输凸锥闭合，从严格分离式说明分离向量的最后坐标严格为正，并推导最优值的对偶上确界公式。

</div>

<div data-mb-exercise="ch75-ex03">

对 75.3 的两点运输例子，列出最优矩阵，验证正值位置上的互补松弛条件，并证明最优矩阵唯一。

</div>

<div data-mb-exercise="ch75-ex04">

对有限度量成本，由任意一对可行对偶势构造单个 $1$-Lipschitz 势函数，证明对偶最大值可达到。

</div>

<div data-mb-exercise="ch75-ex05">

在实线三点 $M=\{0,1,3\}$ 上，取 $a=(1/2,1/2,0)$，$b=(0,1/4,3/4)$。给出一份最优运输矩阵与归一化最优势，直接验证它们的值相同。

</div>

[本章习题解答](SOLUTIONS.md#第七十五章)
