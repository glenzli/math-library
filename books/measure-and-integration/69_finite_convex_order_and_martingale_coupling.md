# 第六十九章　有限分布的凸序与鞅耦合定理

有限分布之间的凸序可以表示为所有凸函数的期望不等式。本章证明，凸序等价于存在具有指定两边缘分布且满足条件期望约束的联合概率分布，即鞅耦合。对于有限支撑分布，该问题可等价地写为非负矩阵的线性约束可行性问题，并由有限维凸分离给出证明。

## 69.1 鞅耦合及其必要条件

设两个实随机变量的分布分别为

$$
\mu=\sum_{i=1}^m a_i\delta_{x_i},\qquad
\nu=\sum_{j=1}^n b_j\delta_{y_j},
$$

其中 $a_i,b_j>0$，$\sum_i a_i=\sum_j b_j=1$，各自支撑点互异。所谓耦合，是在乘积支撑上给出一个联合概率分布 $\gamma$，使其两个边缘分别为 $\mu,\nu$。写 $\gamma_{ij}=\gamma(\{(x_i,y_j)\})$，因此必须满足

$$
\gamma_{ij}\ge0,\qquad
\sum_j\gamma_{ij}=a_i,\qquad
\sum_i\gamma_{ij}=b_j.
$$

若进一步令 $(X,Y)$ 具有联合分布 $\gamma$，并要求 $\mathbb E[Y\mid X]=X$，则称之为鞅耦合。因为 $a_i>0$，条件期望可直接由矩阵元素表示，所以附加约束为

$$
\sum_j y_j\gamma_{ij}=a_i x_i\qquad(1\le i\le m).
$$

这些约束是鞅耦合存在的充要条件：若非负矩阵满足所有行、列和与行矩条件，它定义了一个具有正确边缘的概率分布，并且每个条件分布的均值为 $x_i$。

对任意实值凸函数 $\varphi$，第 $i$ 行的归一化概率 $\gamma_{ij}/a_i$ 给出

$$
\varphi(x_i)=\varphi\left(\sum_j y_j\frac{\gamma_{ij}}{a_i}\right)
\le\sum_j\frac{\gamma_{ij}}{a_i}\varphi(y_j).
$$

将第 $i$ 个不等式乘以 $a_i$ 后求和，得到 $\int\varphi\,d\mu\le\int\varphi\,d\nu$。因此若存在鞅耦合，必有上一章所定义的凸序 $\mu\preceq_{\rm cx}\nu$。此处使用分布记号，因为凸函数期望只依赖各变量的边缘分布。

## 69.2 不可行性的有限维分离判据

令 $e_i\in\mathbb R^m$、$e_j'\in\mathbb R^n$ 为相应标准基。将每一项 $\gamma_{ij}$ 对三个约束组的贡献表示为一个列向量

$$
c_{ij}=(e_i,e'_j,y_je_i)\in\mathbb R^{m+n+m}.
$$

目标向量为

$$
z_*=\big((a_i)_i,(b_j)_j,(a_i x_i)_i\big).
$$

若满足行和约束，则 $\sum_{i,j}\gamma_{ij}=1$，所以线性约束的可行性等价于 $z_*$ 属于有限个 $c_{ij}$ 的凸包 $P$。反之，凸包表示的非负系数之和为一，各坐标等式即为所要求的三组约束。

若 $z_*\notin P$，有限维严格分离给出一个线性泛函 $\ell$ 使 $\ell(z_*)<\min_{i,j}\ell(c_{ij})$。下面利用凸集上的最近点性质证明该分离结论：取 $p_*\in P$ 最小化到 $z_*$ 的距离，对任意 $p\in P$，沿从 $p_*$ 到 $p$ 的线段求平方距离的右导数，得 $(p_*-z_*)\cdot(p-p_*)\ge0$。取 $\ell(v)=(p_*-z_*)\cdot v$，便有 $\ell(z_*)=\ell(p_*)-\|p_*-z_*\|^2<\ell(p_*)\le\ell(p)$。

将 $\ell$ 的三个块系数依次记为 $u_i,v_j,w_i$，则 $\ell(c_{ij})=u_i+v_j+w_i y_j$。令 $\beta=\min_{i,j}\ell(c_{ij})$，把每个 $u_i$ 改为 $u_i-\beta$（以下仍记为 $u_i$），由于 $\sum_i a_i=1$，便得到严格不可行性证书

$$
\begin{aligned}
u_i+v_j+w_i y_j&\ge0&&\text{对所有 }i,j,\\
\sum_i a_i(u_i+w_i x_i)+\sum_j b_j v_j&<0.
\end{aligned}
$$

反过来若存在这样的证书，就不可能存在可行的 $\gamma$：将各不等式乘以 $\gamma_{ij}\ge0$ 后求和，利用三个约束，所得非负和恰等于第二式的严格负左端。这说明不可行性证书与鞅耦合不能同时存在。

## 69.3 凸序推出鞅耦合

假定 $\mu\preceq_{\rm cx}\nu$，反设不存在鞅耦合。由上节取严格分离证书，定义实值凸函数

$$
\varphi(t)=\max_{1\le i\le m}(-u_i-w_i t).
$$

它是有限个仿射函数的最大值，因此凸且连续。对于每个 $j$，由证书中的非负不等式得 $v_j\ge -u_i-w_i y_j$ 对所有 $i$ 成立，故 $v_j\ge\varphi(y_j)$。对于每个 $i$，由最大值的定义，$\varphi(x_i)\ge -u_i-w_i x_i$，所以 $u_i+w_i x_i\ge-\varphi(x_i)$。故证书中要求严格为负的表达式满足

$$
\sum_i a_i(u_i+w_i x_i)+\sum_j b_jv_j
\ge-\sum_i a_i\varphi(x_i)+\sum_j b_j\varphi(y_j)\ge0,
$$

其中最后一步正是凸序假设。矛盾。由此得到有限分布的鞅耦合定理（有限情形的 Strassen 定理）：

$$
\boxed{\mu\preceq_{\rm cx}\nu
\quad\Longleftrightarrow\quad
\text{存在具有边缘 }\mu,\nu\text{ 且 }\mathbb E[Y\mid X]=X\text{ 的耦合}.}
$$

这一证明把对全部凸测试函数的积分比较转化为有限线性约束的可行性，并且在不可行时，可以从分离泛函构造一个具体的分段线性凸函数作为反例。

## 69.4 有限鞅耦合的实例及反例

设 $\mu$ 等概率取 $-1,1$，$\nu$ 在 $-2,0,2$ 分别取概率 $1/4,1/2,1/4$。以下矩阵（行对应 $-1,1$，列对应 $-2,0,2$）为鞅耦合：

$$
\gamma=\begin{pmatrix}1/4&1/4&0\\0&1/4&1/4\end{pmatrix}.
$$

两行和均为 $1/2$，三列和依次为 $1/4,1/2,1/4$。行矩依次为 $-1/2,1/2$，等于行质量乘对应的 $x_i$。由此鞅耦合即得凸序。

另一方面，设 $\mu$ 等概率取 $-2,2$，$\nu$ 等概率取 $-1,1$，则无法鞅耦合：条件期望的取值必位于 $[-1,1]$ 内，所以不可能取 $\pm2$。也可以以凸函数 $|t|$ 验证，$\int|t|d\mu=2>1=\int|t|d\nu$。两种论证分别由条件均值约束与凸序不等式证明不可行性。

## 69.5 习题

<div data-mb-exercise="ch69-ex01">

给定各自互异的有限支撑点、正概率 $a_i,b_j$，证明耦合矩阵的三组约束恰等价于正确的两个边缘和条件均值 $\mathbb E[Y\mid X]=X$，再由条件 Jensen 推出凸序。

</div>

<div data-mb-exercise="ch69-ex02">

从目标向量不在 $c_{ij}$ 的凸包中出发，用最近点分离推导严格不可行性证书。证明有这样的证书时耦合约束确实不可行。

</div>

<div data-mb-exercise="ch69-ex03">

利用分离证书构造有限仿射函数最大值 $\varphi$，严格证明有限凸序推出鞅耦合。

</div>

<div data-mb-exercise="ch69-ex04">

设 $\mu$ 在 $-1,0,1$ 上分别有概率 $1/4,1/2,1/4$，$\nu$ 在 $-2,2$ 上等概率分布，构造一个鞅耦合矩阵并核对所有约束。说明该耦合是否唯一。

</div>

<div data-mb-exercise="ch69-ex05">

设 $\mu$ 等概率取 $-2,2$，$\nu$ 等概率取 $-1,1$。构造一组具体的 $u_i,v_j,w_i$ 不可行性证书，并写出由该证书产生的违反凸序不等式的凸函数。

</div>

[本章习题解答](SOLUTIONS.md#第六十九章)
