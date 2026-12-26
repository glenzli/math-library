# 第二章　两点的能量账怎样变成尺度通量

记录同一对探针的读数随时间变化，速度差的平方也会变化。将流动方程分别写在两端再相减，可以找出变化由哪几项提供。对流项中本来有两处速度和两处梯度，经空间均匀性化简后，只剩一个对探针分离向量的散度。随后逐项核对压力、黏性和外力，便能分辨耗散的来源，以及哪些量需要同时在两端测量。

## 2.1 从一个点的能量账开始

令 $u,p,b$ 分别为 $\mathbb R^3$ 上的速度、单位质量压力和单位质量体力，设运动黏度 $\nu>0$。它们逐样本满足
$$
\partial_t u+(u\cdot\nabla)u=-\nabla p+\nu\Delta u+b,\qquad
\nabla\cdot u=0.
$$
假设场光滑，且 $u,p,b$ 在每个固定时刻联合空间均匀。以下默认涉及的乘积可积，且在所取点和时间的小邻域上，参与求导的乘积与导数有可积上界。这保证期望可与求导交换；例如所用各阶导数若在每个紧集上具有不依赖样本的有限上界，就满足这一条件。

记
$$
E(t)=\tfrac12\langle|u(t,x)|^2\rangle,\qquad
\varepsilon(t)=\nu\langle|\nabla u(t,x)|^2\rangle .
$$
二者与基点 $x$ 无关。由方程乘 $u$，有 $\partial_t(|u|^2/2)+\nabla\cdot[u(|u|^2/2+p)]=\nu\Delta(|u|^2/2)-\nu|\nabla u|^2+u\cdot b$。由于关于 $x$ 的一切平移保持统计，散度项与 Laplace 项的期望等于对常数求导，故
$$
E'(t)=-\varepsilon(t)+\langle u\cdot b\rangle.
$$
这个收支式在单点上给出注入与耗散。下一步固定时刻，独立地对两个空间坐标求导，再把结果化为分离向量的方程。

## 2.2 把 $x$ 与 $y$ 当作独立变量

记 $r=y-x$、$u_x=u(t,x)$、$u_y=u(t,y)$ 和 $d=u_y-u_x$，同样记 $p_x,p_y,b_x,b_y$。沿用第一章的 $D(t,r)=\langle|d|^2\rangle$、$B(t,r)=\langle d|d|^2\rangle$，并记
$$
G(t,r)=\langle d\cdot(b_y-b_x)\rangle.
$$
如果一个两点期望只依赖 $r$，那么对其作 $\nabla_y$ 等同于作 $\nabla_r$，作 $\nabla_x$ 等同于作 $-\nabla_r$。这一规则在期望之后使用。对单个样本先求导时，$x$ 与 $y$ 始终独立。

**定理 2.1（Kármán–Howarth–Monin 两点恒等式）。** 在上述假设下，
$$
\partial_t D+\nabla_r\cdot B=2\nu\Delta_r D-4\varepsilon+2G.
$$

**证明。** 在 $y$ 和 $x$ 写速度方程并相减，点乘 $2d$ 后取平均，时间项为 $\partial_t D$。

先看对流项。由于 $\nabla_y$ 只作用在 $u_y$ 而 $\nabla_x$ 只作用在 $u_x$，
$$
2d\cdot[(u_y\cdot\nabla_y)u_y-(u_x\cdot\nabla_x)u_x]
=u_y\cdot\nabla_y|d|^2+u_x\cdot\nabla_x|d|^2 .
$$
利用无散条件可把右边写成 $\nabla_y\cdot(u_y|d|^2)+\nabla_x\cdot(u_x|d|^2)$。取平均后化为 $\nabla_r\cdot\langle(u_y-u_x)|d|^2\rangle=\nabla_r\cdot B$。

再看压力项。对同点项，$\langle u_x\cdot\nabla_x p_x\rangle=\nabla_x\cdot\langle u_xp_x\rangle=0$，在 $y$ 处也一样。对交叉项，例如
$$
\langle u_x\cdot\nabla_y p_y\rangle
=\nabla_y\cdot\langle u_xp_y\rangle
=-\nabla_x\cdot\langle u_xp_y\rangle
=-\langle(\nabla_x\cdot u_x)p_y\rangle=0 .
$$
另一交叉项由交换 $x,y$ 得到。因此平均后的压力贡献消失。

最后，直接用乘积规则得
$$
(\Delta_x+\Delta_y)|d|^2
=2d\cdot(\Delta_yu_y-\Delta_xu_x)+2(|\nabla u_x|^2+|\nabla u_y|^2).
$$
其左侧取平均成为 $2\Delta_r D$。右侧两点梯度平方的期望相等，所以黏性项 $2\nu\langle d\cdot(\Delta_yu_y-\Delta_xu_x)\rangle$ 等于 $2\nu\Delta_r D-4\varepsilon$。体力差的项为 $2G$。合并即得恒等式。$\square$

证明只用空间均匀性和不可压缩条件。各向同性会在下一章把向量通量化成一个径向函数，平稳性会让 $\partial_t D$ 消失；这两项是额外假设。

## 2.3 用一个正在衰减的场核对

取固定的单位正交向量 $n,e$，用 $A(t)=A_0 e^{-\nu k^2t}$ 代入第一章的随机相位平面波
$$
u(t,x)=A(t)e\cos(k n\cdot x+\Theta).
$$
这里 $\nabla\cdot u=0$，$(u\cdot\nabla)u$ 为零，因为沿 $e$ 不改变相位。取常数压力和 $b=0$ 后，方程化为 $A'=-\nu k^2 A$。此时 $B=G=0$，
$$
D=A(t)^2[1-\cos(k n\cdot r)],\qquad
\varepsilon=\tfrac12\nu k^2 A(t)^2 .
$$
代入两点方程，左侧是 $-2\nu k^2 D$。右侧的黏性项 $2\nu\Delta_r D$ 等于 $2\nu k^2 A(t)^2\cos(k n\cdot r)$，再减 $4\varepsilon$ 得到同值。这个有方向差异的算例可以同时核对 $\partial_t D$、黏性和梯度耗散的系数。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 对 2.3 节的衰减平面波，直接求 $E(t)$、$E'(t)$ 和 $\varepsilon(t)$，并核对单点收支式。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 对联合均匀且无散的场，仿照定理 2.1，直接从独立坐标求导推得 $\langle u_y\cdot\nabla_x p_x\rangle=0$。明确指出哪一次换导使用了均匀性。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 在 2.3 节取 $A_0=2,k=1,\nu=1/2$。求 $t=0,r=\pi n$ 时的 $D$、$\Delta_r D$、$-4\varepsilon$ 和 $\partial_t D$。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 若 $\nu>0$、$b=0$ 且单点能量 $E(t)$ 恒定，证明在每个固定时刻，速度场几乎必然在空间上为常向量。请用样本连续性说明如何从每个固定点推广到所有点。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 对确定的常向量 $c$，定义 $u^c(t,x)=u(t,x-ct)+c$、$p^c(t,x)=p(t,x-ct)$、$b^c(t,x)=b(t,x-ct)$。核对新场仍满足同一形式的方程，并说明两点量 $D,B,G,\varepsilon$ 是否改变。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
