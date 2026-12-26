# 第二章　用圆弧常数求边界密度和内部误差

计算圆片内部温度时，边缘上的温度可以作为已知函数，边缘上的分布强度仍需要求解。把圆周切成长度相等的弧，每段只保留一个密度系数。再让方程在每段的平均意义下匹配数据，便得到有限线性系统。相邻弧彼此作用，同一段弧也作用于自身。计算后一项时要保留对数奇性的整个积分，才能用同一套方程讨论可解性和误差。

## 2.1 一段弧对应方程的一行

取整数 $N\ge2$，置 $h=2\pi/N$。令 $I_j=[jh,(j+1)h)$ 为按角度划分的第 $j$ 段弧，$j=0,\ldots,N-1$，其示性函数记为 $\chi_j$。离散密度写成 $\sigma_h=\sum_{j=0}^{N-1}c_j\chi_j$。边缘给定有界可测的实值温度 $g$，已知其平均值 $\bar g$。选择 $\sigma_h$ 使 $V\sigma_h$ 在每段弧上的积分等于 $g-\bar g$ 在同一弧上的积分。这个用试验函数 $\chi_j$ 执行匹配的做法称为 **Galerkin 离散**。

配合第一章的归一化测度，所得方程为

$$
Ac=b,\qquad \sum_{j=0}^{N-1}c_j=0,\qquad
A_{ij}=\int_{I_i}\int_{I_j}K(\theta-t)\,\mathrm d\mu(t)\,\mathrm d\mu(\theta),\quad
b_i=\int_{I_i}(g-\bar g)\,\mathrm d\mu .
$$

最后用 $\bar g+S\sigma_h$ 计算内部温度。这里 $K$ 为可积核，所以矩阵项是有限的，包括 $i=j$ 时的项。

对有界实密度 $\sigma,\tau$，定义

$$
a(\sigma,\tau)=\int (V\sigma)(\theta)\tau(\theta)\,\mathrm d\mu(\theta).
$$

核为偶函数，故 $a$ 对称。由第一章的乘子与 Parseval 恒等式，

$$
a(\sigma,\sigma)=\sum_{k\ne0}\frac{|\widehat\sigma_k|^2}{2|k|}.
$$

在零平均密度上，$\|\sigma\|_E=\sqrt{a(\sigma,\sigma)}$ 是一个范数。其正定性由 Fourier 系数唯一性给出，其余范数性质由加权平方和看出。对这类密度还有 $\|\sigma\|_E\le\|\sigma\|_2/\sqrt{2}$。

**命题 2.1（有限方程的唯一性）。** 对任意 $N\ge2$ 和所给温度 $g$，上式有唯一的零平均解 $c$。

**证明。** 令 ${\bf1}$ 为各项都是 $1$ 的向量。各 $\chi_j$ 的和为常数 $1$，且 $V1=0$，所以 $A{\bf1}=0$。右端各项之和为 $\int(g-\bar g)\,\mathrm d\mu=0$。矩阵对称，并将 ${\bf1}$ 的正交补映回该补空间。对任意属于此补空间的 $c$，有 $c^{\mathsf T}Ac=\|\sigma_h\|_E^2$。若值为零，则 $\sigma_h=0$ 几乎处处，各弧长度为正，所以 $c=0$。故 $A$ 在补空间上正定，有限维线性方程在那里存在唯一解。证毕。

## 2.2 对角积分与两段弧的第一次求解

设 $0<h\le\pi$。在 $|t|\le h$ 上把核分成 $-\log|t|$ 和余项 $H$，其中 $H(0)=0$，且

$$
H(t)=-\log\frac{2\sin(|t|/2)}{|t|}\qquad(t\ne0).
$$

$\sin s/s$ 在 $s=0$ 延伸为 $1$，因此 $H$ 是连续函数。奇性部分可以精确积分。由正方形内沿差值相同的线段积分，得到

$$
\begin{aligned}
\int_0^h\int_0^h-\log|s-t|\,\mathrm ds\,\mathrm dt
 &=2\int_0^h(h-u)(-\log u)\,\mathrm du\\
 &=h^2(3/2-\log h).
\end{aligned}
$$

所以每个 $A_{jj}$ 都等于这个值除以 $4\pi^2$，再加上 $H$ 的归一化双重积分。直接在两个相同的节点计算原核会遇到无穷值。上式给出了可单独检验的对角积分。

以 $N=2$、$g(t)=\sin t$ 为例，零平均空间由 $\chi=\chi_0-\chi_1$ 张成。对 $k\ne0$，直接在两段上积分得到 $\widehat\chi_k=(1-(-1)^k)/(\pi i k)$。于是

$$
a(\chi,\chi)=\frac{4}{\pi^2}\sum_{\substack{k\ge1\\k\ {\rm odd}}}\frac{1}{k^3}
 =\frac{7}{2\pi^2}\zeta(3),\qquad
\int g\chi\,\mathrm d\mu=\frac2\pi,
$$

其中 $\zeta(3)=\sum_{k\ge1}k^{-3}$。最后一个积分来自 $\int_0^\pi\sin t\,\mathrm dt=2$ 与另一半圆等量的贡献。写 $\sigma_h=c\chi$，试验方程 $c\,a(\chi,\chi)=\int g\chi\,\mathrm d\mu$ 给 $c=4\pi/(7\zeta(3))$。真实密度 $2\sin t$ 在每段弧上变化，离散解用两个相反的常数匹配积分。

## 2.3 从能量误差得到内部温度误差

**定理 2.2（最优逼近与内部误差）。** 假定存在零平均的连续密度 $\sigma$ 满足 $V\sigma=g-\bar g$。设 $\sigma_h$ 为上述求解所得的零平均分段常数。对任意同一网格上的零平均分段常数 $\tau_h$，有

$$
\|\sigma-\sigma_h\|_E\le\|\sigma-\tau_h\|_E .
$$

设 $u=\bar g+S\sigma$、$u_h=\bar g+S\sigma_h$。则对 $0\le r_0<1$，

$$
\max_{|z|\le r_0}|u(z)-u_h(z)|
 \le \sqrt{-\log(1-r_0^2)}\,\|\sigma-\sigma_h\|_E.
$$

若 $\sigma$ 为 $C^1$ 周期函数，置 $L=\sup_t|\sigma'(t)|$，还有 $\|\sigma-\sigma_h\|_E\le Lh/\sqrt{2}$。

**证明。** 连续方程与离散方程相减，得到 $a(\sigma-\sigma_h,v_h)=0$ 对每个分段常数 $v_h$ 成立。取 $v_h=\sigma_h-\tau_h$，将 $\sigma-\tau_h=(\sigma-\sigma_h)+(\sigma_h-\tau_h)$ 的能量平方展开，中间项为零，给第一条估计。

对误差密度 $e=\sigma-\sigma_h$，在 $z=r e^{i\theta}$ 使用第一章的级数。按权重 $1/(2|k|)$ 使用 Cauchy–Schwarz 不等式，得到

$$
|(Se)(z)|\le\|e\|_E
   \left(\sum_{k\ne0}\frac{r^{2|k|}}{2|k|}\right)^{1/2}
=\|e\|_E\sqrt{-\log(1-r^2)}.
$$

右端随 $r$ 非减，故给整个较小闭圆盘的估计。最后，令 $\tau_h$ 在每段弧取 $\sigma$ 的平均值，这会保持总平均为零。同一弧内任意两点的密度差至多为 $Lh$，故 $\|\sigma-\tau_h\|_2\le Lh$。用 $\|e\|_E\le\|e\|_2/\sqrt{2}$ 比较，再用最优逼近，得到最后的界。证毕。

例如真实密度为 $2\cos t$ 时取 $L=2$。在半径 $1/2$ 的闭圆盘上，误差上界为 $2\pi\sqrt{2\log(4/3)}/N$。评估点靠近边界时，上式中的对数因子增大。若要用同一个界控制整条边缘，所需的点值估计不能由这个因子直接取得。

## 习题

<div data-mb-exercise="bem-02-ex01">

**习题 2.1。** 给定常值温度 $g=3$，对任意 $N\ge2$ 写出带零平均约束的离散密度和内部温度。若去掉约束，列出方程的全部解，说明内部计算结果如何变化。

</div>

<div data-mb-exercise="bem-02-ex02">

**习题 2.2。** 在未归一化的积分中，计算核的奇性部分 $-\log|s-t|$ 在 $[0,1]\times[0,1]$ 与 $[0,1]\times[1,2]$ 上的积分。求和时怎样恢复矩阵项所用的测度并加入剩余的核？

</div>

<div data-mb-exercise="bem-02-ex03">

**习题 2.3。** 将两段弧改为 $[-\pi/2,\pi/2)$ 与补弧，取 $g(t)=3+2\cos t$。求两段弧上的离散系数、圆盘中央的温度与离散温度在中心沿正实轴的方向导数。

</div>

<div data-mb-exercise="bem-02-ex04">

**习题 2.4。** 给定真实密度 $2\cos t$，用定理 2.2 找出保证 $|z|\le1/2$ 内全部温度误差至多为 $1/4$ 的一个整数 $N$，并说明这是否是实际误差达到目标所需的最少弧数。

</div>

<div data-mb-exercise="bem-02-ex05">

**习题 2.5。** 在定理 2.2 的条件下，把每段弧对半分成两段。证明两次离散密度的差满足

$$
\|\sigma-\sigma_h\|_E^2
 =\|\sigma-\sigma_{h/2}\|_E^2+\|\sigma_{h/2}-\sigma_h\|_E^2.
$$

这个可计算的差给出旧网格密度能量误差的上界还是下界？

</div>
