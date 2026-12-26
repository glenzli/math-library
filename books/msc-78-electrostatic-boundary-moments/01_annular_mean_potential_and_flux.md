# 第一章　圆环两端的平均电势差怎样决定通量

把两个不同的电势分别给在同心圆上，环域里的电势该怎样衔接？先不看沿圆周的细节，只求两端的平均值。用半径的对数作为坐标以后，这个平均电势沿着一段有限区间作线性变化。它给出两端外法向通量必须相消的条件，也能通过整平面上的导数跳跃，读出两个圆各自承担的平均电荷。

本书以《Laplace 方程的圆弧边界元》已经建立的单圆对数势与圆弧 Galerkin 方程为先修。接下来处理的是两条边界共同给定电势时的圆环问题。

## 1.1　用对数半径把圆环写成区间

在无量纲平面取 $0<a<b$，令 $a<r<b$，角坐标 $\theta$ 按 $2\pi$ 周期识别。环内电势 $u(r,\theta)$ 满足 $\Delta u=0$，两端迹记为 $g_a(\theta),g_b(\theta)$。先假设它们光滑。令

$$
t=\log(r/a),\qquad \mu=\log(b/a)>0,\qquad U(t,\theta)=u(ae^t,\theta).
$$

因为 $u_r=U_t/r$，有

$$
\Delta u=\frac1{r^2}(U_{tt}+U_{\theta\theta}) .
\tag{1.1}
$$

这里的 $t$ 是空间坐标。记角向平均 $\overline f=\frac1{2\pi}\int_0^{2\pi}f(\theta)\,d\theta$，令 $m(t)=\overline{U(t,\cdot)}$。对 (1.1) 取平均，周期导数平均为零，得到 $m''=0$。所以

$$
m(t)=\overline{g_a}+\frac{\overline{g_b}-\overline{g_a}}{\mu}t .
\tag{1.2}
$$

在物理半径 $r$ 中，这个平均电势随 $\log r$ 线性变化。

## 1.2　两端外法向不同，平均通量相加为零

在内圆，环域的外法向为 $-e_r$；在外圆为 $e_r$。为把弧长因子纳入角坐标，定义外法向导数的角密度

$$
j_a(\theta)=-a u_r(a^+,\theta)=-U_t(0,\theta),\qquad
j_b(\theta)=b u_r(b^-,\theta)=U_t(\mu,\theta).
$$

这里 $j_R$ 记的是电势梯度的通量密度；若改用电场 $-\nabla u$ 则整体变号。归一化的总通量就是它们的角向平均 $J_a=\overline{j_a}$、$J_b=\overline{j_b}$。由 (1.2)，

$$
J_a=\frac{\overline{g_a}-\overline{g_b}}{\mu},\qquad
J_b=\frac{\overline{g_b}-\overline{g_a}}{\mu}.
\tag{1.3}
$$

**命题 1.1（平均通量相容）。** 给定两端平均通量 $J_a,J_b$，在零角模上存在调和解，当且仅当 $J_a+J_b=0$。有解时平均势差 $\overline{g_a}-\overline{g_b}$ 等于 $\mu J_a$，两端平均势只剩同一个任意加法常数。

**证明。** (1.3) 给出必要性。若 $J_b=-J_a$，取 $m(t)=B-J_at$，$B$ 为任意常数，便满足平均方程和两端通量，并有 $m(0)-m(\mu)=\mu J_a$。改变 $B$ 就给出全部的平均解。$\square$

在归一化的角测度下，环域 Dirichlet 能量可写为

$$
\mathcal E_{\mathrm{ann}}(U)=\frac1{2\pi}\int_{a<r<b}|\nabla u|^2\,dA
=\int_0^\mu\overline{|U_t|^2+|U_\theta|^2}\,dt .
\tag{1.4}
$$

换元用到 $dA=r^2dt\,d\theta$，而梯度平方带 $r^{-2}$。写 $U=m+\widetilde U$ 且 $\overline{\widetilde U}=0$，能量中的交叉项消失，因为 $\overline{\widetilde U_t}=0$，而 $m_\theta=0$。平均分支的能量为 $|\overline{g_a}-\overline{g_b}|^2/\mu$。

## 1.3　把平均解延到两个圆的其余两侧

把平面分成圆盘、环域、外部三块，并在两个圆上连续衔接电势。取电势约定 $-\Delta u=\sigma_a\delta_{\Gamma_a}+\sigma_b\delta_{\Gamma_b}$，其中 $\delta_{\Gamma_R}$ 按弧长积分。用 $q_R(\theta)=R\sigma_R(\theta)$ 表示电荷的角密度。对各平滑区域分部积分，在半径 $R$ 的界面上，内侧与外侧的出法向相反，故

$$
q_R=R\bigl(u_r(R^-)-u_r(R^+)\bigr).
\tag{1.5}
$$

在原点有界、在无穷远有界的径向平均调和函数都必须为常数：在两侧的区域里，可能的对数项分别会在原点或无穷远发散。因此可把圆盘内的平均电势取为 $\overline{g_a}$，外部取为 $\overline{g_b}$，并由 (1.2) 连接。此时 (1.5) 给出 $\overline{q_a}=J_a,\ \overline{q_b}=J_b$，两圆的平均电荷相消。

例如 $a=1,b=e$、$\overline{g_a}=2,\overline{g_b}=0$ 时，环内平均电势为 $2-2\log r$，圆盘内延为 $2$，外部延为 $0$。按角度计的两圆平均电荷分别为 $2,-2$，环域能量为 $4$。[第二章](02_two_boundary_modes_and_moment_matrix.md)会计算非零角模在两条边之间的耦合。

## 习题

<div data-mb-exercise="annulus-mean-potential-and-outward-flux">

**1.1　算平均势、外通量和能量。** 取 $a=1,b=e^2$，两端平均势为 $3,-1$。求 $m(t)$、$J_a,J_b$ 和平均分支的归一化能量。若两端电势同时加 $5$，这几个量如何变化？

</div>

<div data-mb-exercise="balanced-mean-shell-charges">

**1.2　由两个平均电荷恢复分段位势。** 取 $a=1,b=e$，只允许径向平均分支，两个角电荷密度分别为 $2,-2$。令无穷远的电势为零，写出圆盘、环域和外部的电势，并逐个核对导数跳跃。

</div>

<div data-mb-exercise="incompatible-mean-normal-data">

**1.3　怎样修正不相容的平均通量。** 给定环域的角向法向数据 $j_a=1+\cos\theta$，$j_b=-1/2+\sin\theta$。判断平均分支是否有解。若只对 $j_b$ 加一个常数，怎样恢复平均通量相容，修正后的平均电势差是多少？

</div>

<div data-mb-exercise="energy-split-with-angular-oscillations">

**1.4　把三个角模的能量分开。** 对实函数 $U(t,\theta)=C+At+B(t)\cos\theta+D(t)\sin(2\theta)$，用 (1.4) 求能量。明确指出为什么没有交叉项。

</div>

<div data-mb-exercise="minimum-energy-at-fixed-mean-difference">

**1.5　固定两端平均值的最小能量。** 不先假设 $U$ 调和，只给两端平均势差 $\Delta=\overline{g_a}-\overline{g_b}$。证明所有光滑 $U$ 都满足 $\mathcal E_{\mathrm{ann}}\ge|\Delta|^2/\mu$，并求取等条件。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
