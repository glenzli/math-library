# 第二十六章　挖去一个小圆，为什么最低振动频率会按对数变化

在绷紧的平面鼓膜上挖去一个小圆，并把新边缘也固定，最低的 Dirichlet 特征值会升高。圆孔面积是半径的平方，但在二维，首项远大于这个量，原因是振型需要从孔边的零值缓慢接回原来的振幅。[第二十三章](23_small_dirichlet_hole_capacity_and_torsion_loss.md)给刚度算过这种调整的容量代价；低频问题多了一步：必须说明振型可以在全域重新安排，却不能在首项省掉这笔能量。

## 26.1 用相对容量记录孔边必须改掉的振幅

设 $\Omega\subset\mathbb R^2$ 为有界连通 Lipschitz 区域，取内点 $x_0$。记 $\lambda=\lambda_1(\Omega)$，$u$ 为取正、$L^2$ 范数为一的第一 Dirichlet 特征函数。第一特征值为单特征值；记下一特征值为 $\lambda_2>\lambda$。内点附近 $u$ 光滑。以下的孔 $K_\varepsilon$ 是有限个互不相交的闭圆盘之并，包含在 $B(x_0,\rho_\varepsilon)$ 中，其中 $\rho_\varepsilon\to0$。令

$$
C_\varepsilon=\operatorname{cap}_{\Omega}(K_\varepsilon)
=\min\left\{\int_\Omega|\nabla v|^2:
v\in H_0^1(\Omega),\ v=1\ {\rm a.e.\ on}\ K_\varepsilon\right\},
$$

并记 $E_\varepsilon$ 为将同一极小问题中的孔内条件改成 $v=u$ 后的值。两种极小值都由闭仿射子空间上的能量投影取到。孔内为零的 $H_0^1(\Omega)$ 函数正是 $H_0^1(\Omega\setminus K_\varepsilon)$ 函数的零延拓；这一点来自在每个圆周上取迹。二维圆环的对数截断说明 $C_\varepsilon\to0$，而 Poincaré 不等式和孔的正面积保证每个 $C_\varepsilon>0$。

**引理 26.1（孔内取值可换成中心值）。** 若 $\rho_\varepsilon=o(\sqrt{C_\varepsilon})$，则

$$
E_\varepsilon=u(x_0)^2 C_\varepsilon+o(C_\varepsilon).
\tag{26.1}
$$

**证明。** 取支撑在 $B(x_0,2\rho_\varepsilon)$、在 $B(x_0,\rho_\varepsilon)$ 上为一的光滑截断 $\chi_\varepsilon$，使 $|\nabla\chi_\varepsilon|\le A/\rho_\varepsilon$。由于 $u$ 光滑，$\psi_\varepsilon=\chi_\varepsilon(u-u(x_0))$ 的梯度有一致有界的点态估计，故 $\|\nabla\psi_\varepsilon\|_2=O(\rho_\varepsilon)$。用它把要求常振幅 $u(x_0)$ 的可行函数变为要求 $u$ 的可行函数，或反过来变换。两向的三角不等式给

$$
\big|\sqrt{E_\varepsilon}-u(x_0)\sqrt{C_\varepsilon}\big|
\le \|\nabla\psi_\varepsilon\|_2=o(\sqrt{C_\varepsilon}),
$$

平方即得 (26.1)。

## 26.2 用谱隙把振型误差和孔边能量分开

**定理 26.2（首特征值的容量首项）。** 在引理 26.1 的条件下，

$$
\lambda_1(\Omega\setminus K_\varepsilon)-\lambda
=u(x_0)^2 C_\varepsilon+o(C_\varepsilon).
\tag{26.2}
$$

**证明。** 先记一个密度事实：$C_c^\infty(\Omega\setminus\{x_0\})$ 在 $H_0^1(\Omega)$ 中稠密。给一个光滑紧支撑测试函数，从中扣掉它与对数截断的乘积；截断在半径 $\delta$ 内为一，在半径 $\sqrt\delta$ 外为零，中间作对数插值。乘积的 $L^2$ 范数趋零；其梯度的一项以支撑面积控制，另一项的能量是 $O(1/|\log\delta|)$。这给出了避开该点的 $H^1$ 逼近，再在去点区域内光滑化。

记 $Q_\lambda(f)=\int_\Omega|\nabla f|^2-\lambda\int_\Omega|f|^2$。设 $w_\varepsilon$ 为 $E_\varepsilon$ 的极小者，$u-w_\varepsilon$ 在孔内为零。$u$ 的特征方程使 $Q_\lambda$ 中涉及 $u$ 的二次项和交叉项消失。由 Poincaré 不等式及 (26.1)，$\|w_\varepsilon\|_2=O(\sqrt{C_\varepsilon})$。将 $u-w_\varepsilon$ 代入 Rayleigh 商得到上界

$$
0\le\delta_\varepsilon:=
\lambda_1(\Omega\setminus K_\varepsilon)-\lambda
\le\frac{Q_\lambda(w_\varepsilon)}{\|u-w_\varepsilon\|_2^2}
\le E_\varepsilon+o(C_\varepsilon).
$$

左端由 Dirichlet 子空间包含关系得到。取挖孔后的归一化首特征函数，零延拓为 $u_\varepsilon$，选择符号使

$$
u_\varepsilon=a_\varepsilon u+z_\varepsilon,\qquad
a_\varepsilon\ge0,\qquad z_\varepsilon\perp_{L^2}u.
$$

这次 $Q_\lambda(z_\varepsilon)=Q_\lambda(u_\varepsilon)=\delta_\varepsilon$。在 $u$ 的正交补上，$\int|\nabla z|^2\ge\lambda_2\int|z|^2$，于是

$$
Q_\lambda(z_\varepsilon)\ge
\left(1-\frac{\lambda}{\lambda_2}\right)\int_\Omega|\nabla z_\varepsilon|^2 .
\tag{26.3}
$$

因此 $z_\varepsilon/\sqrt{C_\varepsilon}$ 在 $H_0^1(\Omega)$ 有界，且 $a_\varepsilon\to1$。为了不把误差项的 $L^2$ 部分也误算成首项，取该归一化误差的一个弱极限 $Z$。对避开 $x_0$ 的光滑紧支撑测试函数 $\varphi$，它最终也避开每个孔，且

$$
\int_\Omega\nabla\frac{z_\varepsilon}{\sqrt{C_\varepsilon}}\cdot\nabla\varphi
-\lambda\int_\Omega\frac{z_\varepsilon}{\sqrt{C_\varepsilon}}\varphi
=\frac{\delta_\varepsilon}{\sqrt{C_\varepsilon}}
\int_\Omega u_\varepsilon\varphi\longrightarrow0 .
$$

由刚证的密度事实，此方程对全域的测试函数成立。$Z$ 属于第一特征空间又正交于 $u$，所以 $Z=0$。紧嵌入 $H_0^1(\Omega)\hookrightarrow L^2(\Omega)$ 使归一化误差在 $L^2$ 中趋零：若不趋零，就可抽出一条保持正下界的子列，再抽出收敛到零的子列，矛盾。

在孔内 $z_\varepsilon=-a_\varepsilon u$，所以 $\int|\nabla z_\varepsilon|^2\ge a_\varepsilon^2 E_\varepsilon$。代入 $Q_\lambda$，得 $\delta_\varepsilon\ge E_\varepsilon+o(C_\varepsilon)$。由上界与 (26.1) 得结论。

## 26.3 圆孔公式和尺度核对

对半径 $\varepsilon$ 的单一小孔，用内含和外包的同心圆盘夹住原域。[圆环能量公式](23_small_dirichlet_hole_capacity_and_torsion_loss.md#232-用圆环夹住一般外域)给出 $|\log\varepsilon|C_\varepsilon\to2\pi$，且 $\rho_\varepsilon=\varepsilon=o(\sqrt{C_\varepsilon})$，从而

$$
\lim_{\varepsilon\downarrow0}|\log\varepsilon|\,
\big(\lambda_1(\Omega\setminus\overline{B(x_0,\varepsilon)})-\lambda_1(\Omega)\big)
=2\pi u(x_0)^2 .
$$

孔放得越接近振幅高的地方，首项越大。对数里可以先除以一个固定参考长度；这只增加常数，不改变极限。圆孔面积从未出现在首项，真正起作用的是能量为 $C_\varepsilon$ 的径向接回过程。下一章会看到，若两个孔彼此靠近，连把两个单孔首项直接相加也不再准确。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 写出上述半径 $\delta,\sqrt\delta$ 的对数截断并计算其梯度平方积分。由此给定任意 $\varphi\in C_c^\infty(\Omega)$，构造在 $x_0$ 一邻域为零、在 $H^1$ 中逼近 $\varphi$ 的函数。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 对固定孔 $K$，若 $F_i$ 是两个可行孔内数据 $f_i$ 的极小能量，证明 $|\sqrt{F_1}-\sqrt{F_2}|\le\|\nabla\psi\|_2$，其中 $\psi\in H_0^1(\Omega)$ 在孔内等于 $f_1-f_2$。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 在方形 $(0,\pi)^2$ 的中心挖去半径 $\varepsilon$ 的圆孔。用分离变量写出归一化首振型，计算特征值上升的对数首项系数。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 证明 (26.3) 的乘法常数是最优的。并从这个不等式推得 $1-a_\varepsilon^2\le\delta_\varepsilon/(\lambda_2-\lambda)$。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 把整个区域、孔和坐标一并放大 $t>0$ 倍。求二维相对容量、归一化首振型与特征值如何缩放，并检验 (26.2) 两边同尺度。

</div>
