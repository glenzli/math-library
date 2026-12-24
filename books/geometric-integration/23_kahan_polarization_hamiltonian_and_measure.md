# 第二十三章　二次向量场只解一个线性系统，为什么还能精确保住修正能量

隐式中点法对一般二次向量场需要解非线性方程。若改为把乘积的两个因子分给起点和终点，交换两端的对称性仍在，计算新点却只要解线性系统。对由三次 Hamilton 函数产生的向量场，这种极化还留下两个可以逐步精确检验的量：一个有理修正能量，以及一个带权体积。本章分别从三阶 Taylor 余项和步进映射的 Jacobian 读出它们。

## 23.1 二次项在两端之间极化

设 $f(x)=Q(x,x)+Lx+c$，其中 $Q$ 为对称向量值双线性映射。对步长 $h\ne0$，Kahan 步 $\Phi_h$ 将 $x$ 送到 $y$，定义式是

$$
\frac{y-x}{h}=Q(x,y)+\frac12L(x+y)+c.
\tag{23.1}
$$

置 $\delta=y-x$，右端为 $f(x)+\frac12 f'(x)\delta$，故

$$
\delta=hA_h(x)^{-1}f(x),\qquad A_h(x)=I-\frac h2 f'(x).
\tag{23.2}
$$

只要 $A_h(x)$ 可逆，该步就存在且唯一。交换 $x,y$ 并将 $h$ 取负，(23.1) 不变；若反向线性系统也可逆，则 $\Phi_{-h}(y)=x$。在固定紧集及充分小步长下展开逆矩阵，得 $\delta=hf(x)+\frac12h^2f'(x)f(x)+O(h^3)$，与精确流的二阶 Taylor 多项式一致。这是局部二阶精度，和下面完全不含截断误差的守恒式是两回事。

## 23.2 Jacobian 的比值提醒我们用带权体积

对 (23.1) 的隐式方程分别对两端求导，得到

$$
A_h(x)D\Phi_h(x)=A_{-h}(y).
\tag{23.3}
$$

例如右端对终点 $y$ 的导数是 $Q(x,\cdot)+L/2=f'(x)/2$，而起点的导数则取 $f'(y)/2$。于是 $\det D\Phi_h(x)=\det A_{-h}(y)/\det A_h(x)$。

**命题 23.1（常系数 Hamilton 系统的带权体积）。** 设 $f(x)=J\nabla H(x)$，其中 $J$ 是任意常实反对称矩阵，$H$ 的次数不超过三。记 $D_h(x)=\det A_h(x)$。在正反两步均可逆的区域里，$\Phi_h$ 保持密度 $|D_h(x)|^{-1}$ 乘 Lebesgue 体积的测度。

**证明。** 记 $B=H''(x)$，它对称，因此

$$
\det(I-\tfrac h2 JB)=\det(I+\tfrac h2 BJ)
=\det(I+\tfrac h2 JB).
$$

先取转置，再用 $\det(I+UV)=\det(I+VU)$，没有假定 $J$ 可逆。即 $D_{-h}(x)=D_h(x)$。代入 (23.3)，由变量替换公式

$$
\frac{|\det D\Phi_h(x)|}{|D_h(y)|}=\frac1{|D_h(x)|}.
$$

这证明了正测度的守恒；并不证明通常的 Lebesgue 体积，或给定的辛形式也保持。

## 23.3 三阶余项正好被两端的能量改正抵消

**定理 23.2（精确修正 Hamilton 函数）。** 在命题 23.1 的条件及可逆区域上，定义

$$
\widetilde H_h(x)=H(x)+\frac h3
\nabla H(x)^\mathsf T A_h(x)^{-1}J\nabla H(x).
\tag{23.4}
$$

则 $\widetilde H_h(\Phi_h(x))=\widetilde H_h(x)$；并且 $\widetilde H_{-h}=\widetilde H_h$，在紧集上 $\widetilde H_h=H+O(h^2)$。

**证明。** 简记 $g_x=\nabla H(x)$、$B_x=H''(x)$，$T=H'''$ 是常三线性形式。由 (23.2)，$\delta/h=J(g_x+\tfrac12B_x\delta)$，因此 $\delta^\mathsf T(g_x+\tfrac12B_x\delta)=0$。三次多项式的 Taylor 展开是精确的，给出

$$
H(y)-H(x)=\tfrac16T[\delta,\delta,\delta],\qquad
(g_x+g_y)^\mathsf T\delta=\tfrac12T[\delta,\delta,\delta].
\tag{23.5}
$$

第二式来自 $g_y=g_x+B_x\delta+\tfrac12T[\delta,\delta,\cdot]$，点乘 $\delta$ 后再用刚才的零等式。另一方面，对同一个 $x$，矩阵 $X_h=(I-hJB_x/2)^{-1}J$ 满足 $X_{-h}^\mathsf T=-X_h$，因为

$$
X_{-h}^\mathsf T=-J(I-\tfrac h2 B_xJ)^{-1}
=-(I-\tfrac h2 JB_x)^{-1}J.
$$

故 $g_x^\mathsf T X_hg_x$ 关于 $h$ 为奇函数，(23.4) 的修正量乘 $h$ 后为偶函数；逆的局部展开与 $g_x^\mathsf T Jg_x=0$ 给修正量为 $O(h^2)$。在起点，用正步把 (23.4) 写成 $H(x)+g_x^\mathsf T\delta/3$；在终点借助偶性改用反向步，写成 $H(y)-g_y^\mathsf T\delta/3$。两者之差由 (23.5) 精确消掉。

这与[平均向量场步](06_discrete_gradient_energy_preservation.md)的思路不同：这里不要求原始 $H$ 逐步守恒，保存的是显式的有理函数 $\widetilde H_h$。下一章换成 Euler 刚体；它的自然反对称矩阵随角动量而变，因此改用分量方程寻找修正的二次不变量。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 若 $f$ 为仿射函数，证明 Kahan 步就是隐式中点步。若 $f=J\nabla H$ 且 $H$ 至多二次，直接证明原 $H$ 不变。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 在 $(q,p)$ 坐标取 $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$、$H=p^2/2+q^3/3$。求 $D_h(q,p)$ 和 $\widetilde H_h(q,p)$。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 沿用上题，取 $(q,p)=(1,0)$、$h=1$。算出一步的终点、原能量的差、修正能量的共同值和通常面积的 Jacobian。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 在 $(q,p,z)$ 中取 $J$ 为上一平面反对称矩阵加上一行一列零，$H=q^3/3+(1+z)p^2/2$。求 $D_h$，并检验线性退化方向 $z$ 在一步中不动。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 假设 $I-\tfrac h2 f'(x)$ 可逆且 $y=\Phi_h(x)$。直接从隐式方程及线性求解说明什么条件保证 $\Phi_h$ 在 $x$ 附近是局部微分同胚，并给出局部逆。

</div>
