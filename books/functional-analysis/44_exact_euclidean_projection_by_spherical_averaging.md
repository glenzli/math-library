# 第四十四章　把欧氏空间当成球面函数，为什么最好的投影有一个精确常数

欧氏空间可通过球面方向上的线性泛函等距嵌入连续函数空间。对于所得上确界范数空间，Hilbert 空间中的正交投影结论并不直接适用。本章利用正交群的双侧不变概率测度，将任意投影平均为同一个球面积分算子，证明其最小性；再以球面的有限离散近似及 Hahn–Banach 定理计算实欧氏空间的绝对投影常数。

## 44.1 典范球面实现及其积分投影

令 $d\ge1$，记 $E=\mathbb R^d$ 带欧氏范数、$S=S^{d-1}$，$\sigma$ 为球面旋转不变概率测度。对 $d=1$，$S$ 是两点等权的离散球面。令 $J:E\to C(S)$，$Jx(u)=u\cdot x$，且 $C(S)$ 为实连续函数空间、配上确界范数，故 $J$ 等距。记
$$
                         a_d=\int_S |u_1|\,d\sigma(u).
$$
第四十二章的计算说明 $a_d=\Gamma(d/2)/(\sqrt\pi\Gamma((d+1)/2))$。

**命题 44.1（球面积分投影及其范数）。** 令
$$
                  T_0 g=d\int_S g(u)u\,d\sigma(u).
 \tag{44.1}
$$
则 $T_0J=I_E$，而 $JT_0$ 作为从 $C(S)$ 到 $J(E)$ 的投影，范数恰为 $d a_d$。

**证明。** 球面二阶矩为 $\int_S uu^\top d\sigma=I_d/d$：由坐标变号对称性知非对角元为零，而坐标置换使对角元相等，其和为一。因此 $T_0J=I_E$。若 $\|g\|_\infty\le1$，对任一单位 $v$ 有 $|v\cdot T_0g|\le d\int_S|v\cdot u|\,d\sigma=d a_d$，由此得范数上界。固定 $v$，用连续函数 $g_\epsilon(u)=\max(-1,\min(1,(v\cdot u)/\epsilon))$，$\epsilon\downarrow0$ 时，由支配收敛定理得 $v\cdot T_0 g_\epsilon\to d a_d$。因 $J$ 等距，两个算子的范数相同。$\square$

## 44.2 将任意候选投影转成同一个算子

下面直接构造 $O(d)$ 上的双侧不变概率测度。取随机矩阵 $A$ 的各元素为相互独立的标准实高斯变量。对每列而言，在给定先前各列的条件下，其分布仍具有关于 Lebesgue 测度的密度；这些先前各列所张成的真子空间的条件概率为零。故由逐列归纳可知 $A$ 以概率一可逆。其极分解中的正交因子 $R=A(A^\top A)^{-1/2}$ 确定正交群上的概率分布。对于任意固定 $U,V\in O(d)$，变换 $A\mapsto UAV$ 是矩阵 Euclidean 空间的线性等距变换，保持 Gauss 密度与 Lebesgue 测度，故 $UAV$ 与 $A$ 同分布，而且其正交因子为 $URV$，从而所构造分布左右不变。

**定理 44.2（在球面函数空间中的最小性）。** 任意有界线性 $T:C(S)\to E$ 若 $TJ=I_E$，则 $\|T\|\ge d a_d$。因此 $\lambda(J(E),C(S))=d a_d$。

**证明。** 定义 $U_Rg(u)=g(R^{-1}u)$，这在 $C(S)$ 上是等距映射且 $U_RJx=JRx$。设
$$
                           \overline T g=\mathbb E_R[R^{-1}T(U_Rg)].
$$
积分为有限维向量期望；其被积函数连续，且范数不超过 $\|T\|\|g\|_\infty$，所以 $\|\overline T\|\le\|T\|$，并有 $\overline TJ=I_E$。下证平均算子等于 (44.1) 中定义的算子。由 Riesz–Markov，$T$ 的第 $j$ 坐标对应于一个有限实符号测度 $\nu_j$，使 $(Tg)_j=\int_Sg\,d\nu_j$，于是
$$
 \overline T g=\sum_{j=1}^d \int_S
     \mathbb E_R\bigl[R^{-1}e_j\,g(R^{-1}u)\bigr]\,d\nu_j(u).
 \tag{44.2}
$$
固定 $u$，将 $e_j$ 正交分解为 $u_j u$ 和垂直于 $u$ 的余项。取正交映射 $Q$ 固定 $u$ 且在 $u^\perp$ 上为负恒等映射；由 $R\mapsto QR$ 的不变性，垂直分量的期望等于其相反向量，故为零。另一方面，$R^{-1}u$ 的分布就是 $\sigma$：这个分布由左不变性不依赖固定 $u$ 的选择，而再对 $u$ 按球面均匀分布取平均，每个 $R^{-1}$ 又保持 $\sigma$。因此积分中的期望等于 $u_j\int_S g(w)w\,d\sigma(w)$。代入 (44.2)，其中 $\int u_j\,d\nu_j=(TJe_j)_j=1$，总系数等于 $d$。于是 $\overline T=T_0$，结合命题 44.1 即得最小性。$\square$

上述最小性来自投影在目标子空间上为恒等映射的约束，该约束在群平均下保持不变。

## 44.3 用有限球面读数迁移到任意环境

**定理 44.3（实 Euclidean 绝对投影常数）。** 对 $E=\ell^2_d(\mathbb R)$，
$$
 \lambda(E)=d a_d
           =\frac{d\,\Gamma(d/2)}{\sqrt\pi\,\Gamma((d+1)/2)} .
 \tag{44.3}
$$

**证明。** 下界由定理 44.2 提供。为证明上界，在不假定任意超空间 $X$ 可嵌入球面连续函数空间的情况下，将球面分割为有限个直径不超过 $\delta$ 的可测片，各片取一点 $u_i$、权 $\theta_i$ 为其概率质量。零质量片可以略去。由函数 $uu^\top$ 在球面上的算子范数 Lipschitz 常数至多二，
$$
 S_\delta=\sum_i\theta_i u_i u_i^\top,\qquad
          \|S_\delta-I_d/d\|\le2\delta.
$$
同样，对任意欧氏单位向量 $v$，函数 $u\mapsto|v\cdot u|$ 的 Lipschitz 常数至多一，因此 $\sum_i\theta_i|v\cdot u_i|\le a_d+\delta$，该估计与 $v$ 无关。

视 $E\subset X$ 为等距子空间，用 Hahn–Banach 定理将有限个方向泛函 $u_i\cdot x$ 延拓为范数一的 $\varphi_i\in X^*$。取 $0<\delta<1/(2d)$，由 $\|S_\delta-I_d/d\|\le 2\delta$ 可知 $S_\delta$ 的最小特征值至少为 $d^{-1}-2\delta>0$；故 $S_\delta$ 可逆且 $\|S_\delta^{-1}\|\le(d^{-1}-2\delta)^{-1}$。定义
$$
                   P_\delta x=S_\delta^{-1}\sum_i\theta_i\varphi_i(x)u_i.
$$
在 $E$ 上，和式等于 $S_\delta x$，所以仍是投影。对单位 $x\in X$，对 $v\in E$ 的单位向量取内积并应用上确界公式，得其欧氏范数不超过 $a_d+\delta$，因此
$$
                       \|P_\delta\|\le \frac{a_d+\delta}{d^{-1}-2\delta}.
$$
令 $\delta\downarrow0$，得每个超空间的相对常数不超过 $d a_d$。取上确界即为 (44.3)。$\square$

与第四十二章 $\pi_1(I_E)=1/a_d$ 相乘，有恒等式 $\lambda(E)\pi_1(I_E)=d$：该式联系了欧氏恒等算子的绝对一求和范数与欧氏空间的绝对投影常数。由 Gamma 函数的标准渐近公式，$d a_d\sim\sqrt{2d/\pi}$，因此前章的 $\sqrt d$ 上界具有最优的维数量级。历史上可参看 [Grünbaum 的原始投影常数论文](https://faculty.washington.edu/moishe/branko/BG18.ProjectionConstants.pdf)。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 求实欧氏空间在 $d=1,2,3$ 的绝对投影常数，并从 (44.3) 推出大维数渐近 $\sqrt{2d/\pi}$。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 对 $d\ge2$，令 $E=\{x\in\mathbb R^d:\sum_jx_j=0\}\subset\ell^\infty_d$。对任意投影用全部坐标置换平均，证明其范数至少为 $2-2/d$，并给出达到该值的投影。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 令 $u_i$ 是平面单位圆上均匀的六个方向，$Jx=(u_i\cdot x)_{i=1}^6$，并令 $F=J(\mathbb R^2)\subset\ell^\infty_6$ 带继承的范数。用正六边形的二面体对称性，证明 $\lambda(F,\ell^\infty_6)=4/3$。注意：不能预设 $J$ 对输入欧氏范数为等距映射。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 设 $A:E\to F$ 为有限维实赋范空间之间的线性同构。证明 $\lambda(F)\le\|A\|\|A^{-1}\|\lambda(E)$。提示：将 $A^{-1}$ 复合第四十三章的典范嵌入，利用 Hahn–Banach 定理延拓坐标泛函，再构造目标投影。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 当 $d\ge2$ 时，证明命题 44.1 的 $T_0:C(S)\to E$ 的范数为 $d a_d$，但不存在范数为一的连续函数 $g$ 使 $\|T_0g\|=d a_d$。比较 $d=1$ 时的情形。

</div>

[本章习题解答](SOLUTIONS.md#第四十四章)
