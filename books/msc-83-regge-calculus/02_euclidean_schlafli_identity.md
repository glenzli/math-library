# 第二章　四面体的二面角变化怎样彼此抵消

捏住一个四面体的底面，将顶点抬高。沿底边的内二面角会变化，沿另一些边的角可能朝相反方向变化。Regge 变分需要的正是这些角的一条精确关系：每条边给它的角度微分乘上当下的边长，总和恰为零。本章先从六条长度构造四面体，使这些微分有明确的定义域，再用每个面的三条边组成闭折线这一事实证明角度的抵消。

## 2.1　何时六个长度可以实现

把四面体顶点编号为 $0,1,2,3$，设 $\ell_{ij}=\ell_{ji}>0$（$i\ne j$）且 $\ell_{ii}=0$。以顶点 $0$ 为原点，若其他三个顶点向量为 $b_1,b_2,b_3$，就应有

$$
G_{ij}=\frac{\ell_{0i}^2+\ell_{0j}^2-\ell_{ij}^2}{2}
=b_i\cdot b_j,\qquad 1\le i,j\le3.
\tag{2.1}
$$

因此六条边长能实现一个非退化欧氏四面体，当且仅当 $G$ 正定。必要性来自 $\sum_{ij}x_iG_{ij}x_j=|\sum_i x_ib_i|^2$；充分性可取 $G=B^{\mathsf T}B$ 的上三角 Cholesky 分解，使 $B$ 的三列给出所需向量。三角分解可依次由正平方根求对角元、由已求的正对角元去除其余元，所以 $B$ 随正定 $G$ 光滑变化。具有同一 Gram 矩阵的两组顶点向量相差正交变换，得到的内二面角相同。

对[第一章](01_edge_defects_and_normal_holonomy.md)的有限剖分 $K$，记边长空间

$$
\mathcal L(K)=\{\ell\in(0,\infty)^{K_1}\mid
G_\sigma(\ell)\text{ 对每个 }\sigma\in K_3\text{ 都正定}\}.
\tag{2.2}
$$

正定矩阵组成开集，有限个这样的条件取交之后仍开。因此给定 $\ell\in\mathcal L(K)$，任意边长速度向量都能由局部的一条直线变分实现。逐个检查三角面的严格三角不等式只能保证各面本身存在；练习 2.1 给出六条边长不能组成四面体的反例。

## 2.2　一次法向微分与一个面的三边平衡

对一块随参数光滑变化的非退化四面体，令 $n_f$ 为面 $f$ 的外单位法向。若边 $e$ 夹在 $f$ 与 $g$ 之间，简记内角为 $\theta_e$，则 $n_f\cdot n_g=-\cos\theta_e$。记 $m_{fe}$ 为面 $f$ 内垂直于 $e$ 并指向三角形外部的单位向量。它可以从 $n_g$ 得到：

$$
m_{fe}=\frac{n_g+\cos\theta_e\,n_f}{\sin\theta_e}.
\tag{2.3}
$$

事实上，把 $n_g$ 投影到 $f$ 的平面得到分子，长度为 $\sin\theta_e>0$。四面体落在面 $g$ 的内侧半空间，沿这个投影走会增大 $n_g$ 的坐标，因此在面 $f$ 上它指向越过 $e$ 的外侧。交换 $f,g$ 同理。

**定理 2.1（三维欧氏 Schläfli 恒等式）。** 对一条非退化欧氏四面体的光滑变形族，在每个参数值都有

$$
\sum_{e}\ell_e\dot\theta_e=0,
\qquad\text{即}\qquad
\sum_e\ell_e\,d\theta_e=0 .
\tag{2.4}
$$

**证明。** 对 $n_f\cdot n_g=-\cos\theta_e$ 求导，并用 $\dot n_f\cdot n_f=\dot n_g\cdot n_g=0$，由 (2.3) 得

$$
\dot\theta_e=\dot n_f\cdot m_{fe}+\dot n_g\cdot m_{ge}.
\tag{2.5}
$$

在单个面 $f$ 中，沿三角形正向边界取各边的单位切向量 $t_{fe}$。闭折线的边向量之和为零，所以 $\sum_{e\subset f}\ell_e t_{fe}=0$。由外法向确定取向时，$m_{fe}=t_{fe}\times n_f$，从而

$$
\sum_{e\subset f}\ell_e m_{fe}
=\Bigl(\sum_{e\subset f}\ell_e t_{fe}\Bigr)\times n_f=0.
\tag{2.6}
$$

将 (2.5) 乘上 $\ell_e$ 后对各边求和，改按面收集：每个面只贡献 $\dot n_f\cdot\sum_{e\subset f}\ell_e m_{fe}=0$。这给出 (2.4)。借助 §2.1 的光滑实现，任意可行边长曲线都可以这样计算，因此微分形式也在整个开边长空间上成立。$\square$

公式中的边长和角速度都取在同一参数值。对 $\sum_e\ell_e\theta_e$ 求导时，仍有边长的乘积法则项 $\sum_e\dot\ell_e\theta_e$。

## 2.3　抬高一个顶点时的手算核对

取 $A=(0,0,0),B=(1,0,0),C=(0,1,0),D=(0,0,h)$，$h>0$。沿 $AB,AC,AD$ 的角始终为 $\pi/2$。斜面 $BCD$ 的外法向是 $(h,h,1)/\sqrt{1+2h^2}$，其余外法向是负坐标轴方向。因此

$$
\cos\theta_{BC}=\frac{1}{\sqrt{1+2h^2}},\qquad
\cos\theta_{BD}=\cos\theta_{CD}
=\frac{h}{\sqrt{1+2h^2}}.
$$

由第一个式子得 $\theta_{BC}=\arctan(\sqrt2 h)$；对第二个式子求导，得到

$$
\frac{d\theta_{BC}}{dh}=\frac{\sqrt2}{1+2h^2},\qquad
\frac{d\theta_{BD}}{dh}=\frac{d\theta_{CD}}{dh}
=-\frac{1}{(1+2h^2)\sqrt{1+h^2}}.
$$

边 $BC$ 长 $\sqrt2$，边 $BD,CD$ 各长 $\sqrt{1+h^2}$。三个加权项的总和是 $(2-1-1)/(1+2h^2)=0$。这次形变中的角速度各自不为零。用同样的抵消，可以把[第三章](03_regge_action_and_edge_variations.md)中由所有四面体产生的角微分逐块去掉。

## 习题

<div data-mb-exercise="face-inequalities-gram-counterexample">

**2.1　四张三角面都合法，四面体仍可能不存在。** 令循环边 $01,12,23,30$ 长为 $1$，两条对角边 $02,13$ 长为 $3/2$。检查每个三角形，并用 $x=(1,-1,1)^{\mathsf T}$ 计算 (2.1) 的 $x^{\mathsf T}Gx$。

</div>

<div data-mb-exercise="gram-explicit-three-axes">

**2.2　从长度重建三个方向。** 给定 $\ell_{01}=1$、$\ell_{02}=\ell_{03}=2$、$\ell_{12}=\ell_{13}=\sqrt5$、$\ell_{23}=2\sqrt2$。求 $G$，实现一组 $b_1,b_2,b_3$，再用它们的行列式求体积。

</div>

<div data-mb-exercise="face-conormal-balance-components">

**2.3　逐边验证面的平衡。** 在 $z=0$ 平面取三角形顶点 $(0,0,0),(2,0,0),(0,1,0)$，用 $n_f=(0,0,1)$ 定向。逐边写出 $\ell_e m_{fe}$ 并求和。

</div>

<div data-mb-exercise="unweighted-dihedral-sum-changes">

**2.4　去掉边长权以后会怎样。** 对 §2.3 的四面体族，求 $h=\sqrt3$ 时六个内二面角之和的导数；再用同一个取值验证带权的和为零。

</div>

<div data-mb-exercise="moving-face-conormal-angle-sign">

**2.5　从一对面重新算出角速度的正号。** 对 §2.3 的 $BC$ 边，在 $h=1$ 处用 (2.3) 求斜面 $f=BCD$ 的 $m_{fe}$，并求 $\dot n_f$，其中点表示对 $h$ 求导。用 (2.5) 复算 $\dot\theta_{BC}$。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
