# 第二十二章　Bochner–Martinelli 边界公式与复维数的差别

在一个复变量里，Cauchy 核把边界值搬进区域，而且对内部变量保持全纯。在多个变量里，多圆盘有各坐标的乘积公式，却不能用同一个乘积曲线去绕任意光滑区域。对普通光滑边界，可以借用实空间的通量：先让一个径向奇核带来单位质量，再添加一个切向旋转，使它散度不变，却只让被积函数的反全纯导数进入体积分。

## 22.1　一个带旋转的单位通量

设 $\Omega\subset\mathbb C^d$ 为有界域，边界为 $C^1$，且取实空间中的外法向定向。用坐标 $\zeta_j=x_j+iy_j$，体积形式为 $dV=dx_1\wedge dy_1\wedge\cdots\wedge dx_d\wedge dy_d$。记 $\omega_{2d-1}=|\mathbb S^{2d-1}|$，$J$ 为实切向量上乘 $i$ 的旋转。固定内点 $z$，令 $w=\zeta-z$（看成实向量），在 $\zeta\ne z$ 定义复系数向量场
$$
W_z(\zeta)=\frac{w+iJw}{|w|^{2d}}
=\frac{2}{|\zeta-z|^{2d}}\sum_{j=1}^d(\bar\zeta_j-\bar z_j)
                      \frac{\partial}{\partial\bar\zeta_j}.
\tag{22.1}
$$
右侧的 $\partial/\partial\bar\zeta_j$ 指 $\tfrac12(\partial_{x_j}+i\partial_{y_j})$。用它缩并体积形式，定义 $(2d-1)$ 形式
$$
\beta_z=\frac{1}{\omega_{2d-1}}\,\iota_{W_z}dV.
\tag{22.2}
$$
对任何定向的光滑超曲面，$\iota_WdV$ 限制到曲面就是 $W$ 与外单位法向的双线性点积乘曲面面积（复系数按线性延拓）。这就是 Bochner–Martinelli 核的一种实通量写法。

**引理 22.1（散度与小球质量）。** 在 $\mathbb C^d\setminus\{z\}$ 上 $d\beta_z=0$，且对以 $z$ 为球心的任意小球 $B(z,r)$ 有 $\int_{\partial B(z,r)}\beta_z=1$。

**证明。** 实维数为 $2d$，径向部分 $w|w|^{-2d}$ 的散度为 $2d|w|^{-2d}-2d|w|^{-2d-2}|w|^2=0$。旋转部分的散度也为零，因为 $\operatorname{tr}J=0$ 且 $Jw$ 正交于 $w$，导数落到径向权时没有贡献。按坐标展开，$d\iota_WdV=(\operatorname{div}W)dV$，故 $d\beta_z=0$。在小球上外法向为 $w/r$，旋转部分为切向，径向部分外流密度 $r^{1-2d}$；乘球面积 $\omega_{2d-1}r^{2d-1}$ 后再除以 $\omega_{2d-1}$，得单位质量。

## 22.2　去掉一个小球再应用 Stokes

**定理 22.2（Bochner–Martinelli 表示）。** 对 $f\in C^1(\overline\Omega)$ 与 $z\in\Omega$，有
$$
f(z)=\int_{\partial\Omega}f(\zeta)\beta_z(\zeta)
 -\frac{2}{\omega_{2d-1}}\int_\Omega
  \frac{\sum_j(\bar\zeta_j-\bar z_j)\,\partial_{\bar\zeta_j}f(\zeta)}
       {|\zeta-z|^{2d}}\,dV(\zeta).
\tag{22.3}
$$
特别地，若 $f$ 在 $\Omega$ 全纯，体积分为零。

**证明。** 从 $\Omega$ 去掉闭小球 $\overline{B(z,r)}$。引理 22.1 与 $df\wedge\iota_WdV=W(f)dV$ 给
$$
\int_{\partial\Omega} f\beta_z-\int_{\partial B(z,r)}f\beta_z
=\frac{1}{\omega_{2d-1}}\int_{\Omega\setminus\overline{B(z,r)}}W_z(f)\,dV .
$$
左侧第二项带负号，是因为被挖区域的内边界法向与小球的外法向相反。在小球上 $\beta_z$ 是均匀的面积概率测度，故该项在 $r\downarrow0$ 时趋 $f(z)$。右边的积分核绝对值被常数乘 $|\zeta-z|^{1-2d}$ 控制，极坐标乘上体积因子后在原点可积。因此积分收敛到全域上的积分，代入式（22.1）即得（22.3）。全纯时 $\partial_{\bar\zeta_j}f=0$，最后一项消失。

当 $d=1$，在坐标平面中计算 $\iota_{W_z}(dx\wedge dy)$，得 $-i\,d\zeta/(\zeta-z)$。于是 $\beta_z=d\zeta/(2\pi i(\zeta-z))$，式（22.3）正好退回 [第 10 章](10_cauchy_green_and_local_dolbeault_exactness.md) 的一元 Cauchy–Green 公式。高维时这是任意光滑边界上的表示，不需假设边界是一张环面的乘积。

## 22.3　复球上的两个重现公式，不是同一个算子

现在取 $\Omega=\mathbb B^d$，球面面积概率测度为 $d\sigma_S$，仍用内积 $\langle\zeta,z\rangle=\sum_j\zeta_j\bar z_j$。在边界 $|\zeta|=1$，外法向是 $\zeta$。把式（22.1）的实向量和旋转向量分别与 $\zeta$ 点积，得到
$$
\beta_z(\zeta)=
\frac{1-\langle\zeta,z\rangle}{|\zeta-z|^{2d}}\,d\sigma_S(\zeta).
\tag{22.4}
$$
确实，若 $b=\langle\zeta-z,\zeta\rangle$，两份实点积为 $\operatorname{Re}b$ 和 $-\operatorname{Im}b$，其组合是 $\bar b=1-\langle\zeta,z\rangle$。当 $d=1$，分子正好消去 $|\zeta-z|^2=(1-\zeta\bar z)(1-\bar\zeta z)$ 的一个因子，余下的核对 $z$ 全纯。高维时 $|\zeta-z|^{2d}$ 一般没有可如此消去的分解。

**命题 22.3（一般边界输入不产生全纯函数）。** 对 $d\ge2$，令
$$
M g(z)=\int_{\partial\mathbb B^d}g(\zeta)\beta_z(\zeta).
$$
取 $g(\zeta)=\bar\zeta_1$，则 $M g(z)=\frac{d-1}{d}\bar z_1+O(|z|^2)$，故 $M g$ 不是全纯函数。相同数据经 [第 17 章](17_spherical_monomials_and_ball_szego_kernel.md) 的 Szegő 核积分则恒为零。

**证明。** 令 $a=\langle\zeta,z\rangle$。式（22.4）的密度在 $z=0$ 有展开
$$
(1-a)(1-a-\bar a+|z|^2)^{-d}
=1+(d-1)a+d\bar a+O(|z|^2),
$$
余项在球面上一致。由坐标相位旋转与对称性，$\int\bar\zeta_1\,d\sigma_S=0$、$\int\bar\zeta_1\bar\zeta_j\,d\sigma_S=0$，且 $\int\bar\zeta_1\zeta_j\,d\sigma_S=\delta_{1j}/d$。逐项积分给出结论。Szegő 核积分则把 $g$ 与全纯单项式配对；$\bar\zeta_1$ 与每个全纯单项式正交，故所得全纯投影为零。

两个公式均能重现全纯的边界输入，但它们在更大的边界数据类上不同。正因为不加区分会丢掉这个输入条件，看到高维边界公式时，须先问它是否真的给任意边界数据造出了一个全纯延拓。

## 习题

[本章习题解答](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 对 $d=1$ 直接计算 $(2\pi)^{-1}\iota_{W_z}(dx\wedge dy)$ 的坐标表达，再用式（22.3）读出 Cauchy–Green 体积分的分子和系数。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 令 $\Omega=\mathbb B^d$、$z=0$、$f(\zeta)=|\zeta|^2$。分别算式（22.3）的边界项和被减掉的体积项，以核对符号和归一化。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 若 $f$ 全纯并在闭球 $B(a,R)$ 上 $C^1$，用 Bochner–Martinelli 核读出 $f(a)$ 的球面平均公式。对球心坐标中一个正次数的全纯齐次多项式，再用相位旋转复算其球面平均。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在复球上取 $g(\zeta)=\zeta_2+2\bar\zeta_1$、$d\ge2$。求 Bochner–Martinelli 积分在原点的一阶项，并与该数据的 Szegő 投影比较。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 令 $\Omega=\{\zeta:r<|\zeta|<R\}$。分别在 $|z|<r$ 和 $r<|z|<R$ 时算 $\int_{\partial\Omega}\beta_z$，说明内球面的定向为什么不能按小球自己的外法向取。

</div>
