# 第四十四章　把欧氏空间当成球面函数，为什么最好的投影有一个精确常数

把一个欧氏向量写成它在球面各方向上的读数，向量长度就等于这些读数的最大绝对值。于是同一个欧氏空间可放进一个不带内积的函数空间；在这里正交投影并不能直接给出上确界范数的最优解。我们先把任意候选投影转动再平均，证明它总能变成同一个球面积分算子，而且范数不会变大。再反过来用有限多个球面读数逼近这个积分，便把这个精确常数推广到欧氏空间的所有等距嵌入环境。

## 44.1 典范球面实现及其积分投影

记 $E=\mathbb R^d$ 带欧氏范数、$S=S^{d-1}$，$\sigma$ 为球面旋转不变概率测度。对 $d=1$，$S$ 是两点等权的离散球面。令 $J:E\to C(S)$，$Jx(u)=u\cdot x$，且 $C(S)$ 用上确界范数，故 $J$ 等距。记
$$
                         a_d=\int_S |u_1|\,d\sigma(u).
$$
第四十二章的计算说明 $a_d=\Gamma(d/2)/(\sqrt\pi\Gamma((d+1)/2))$。

**命题 44.1（候选投影及其范数）。** 令
$$
                  T_0 g=d\int_S g(u)u\,d\sigma(u).
 \tag{44.1}
$$
则 $T_0J=I_E$，而 $JT_0$ 作为从 $C(S)$ 到 $J(E)$ 的投影，范数恰为 $d a_d$。

**证明。** 球面二阶矩为 $\int_S uu^\top d\sigma=I_d/d$：逐坐标变号使非对角元为零，而坐标置换使对角元相等，其和为一。因此 $T_0J=I_E$。若 $\|g\|_\infty\le1$，对任一单位 $v$ 有 $|v\cdot T_0g|\le d\int_S|v\cdot u|\,d\sigma=d a_d$，给出范数上界。固定 $v$，用连续函数 $g_\epsilon(u)=\max(-1,\min(1,(v\cdot u)/\epsilon))$，$\epsilon\downarrow0$ 时支配收敛使 $v\cdot T_0 g_\epsilon\to d a_d$。因 $J$ 等距，两个算子的范数相同。$\square$

## 44.2 将任意候选投影转成同一个算子

在 $O(d)$ 上使用双侧不变概率平均；它可以直接构造。取随机矩阵 $A$ 的各元素为独立标准实 Gaussian。因每一列的分布非退化，以前各列张成的真子空间对新列是零概率集合，故 $A$ 几乎处处可逆。其极分解中的正交因子 $R=A(A^\top A)^{-1/2}$ 给某个正交矩阵的随机分布。$UAV$ 与 $A$ 同分布（它们的矩阵空间欧氏范数与体积相同），且其正交因子为 $URV$，故这个分布左右不变。

**定理 44.2（在球面函数空间中的最小性）。** 任意 $T:C(S)\to E$ 若 $TJ=I_E$，则 $\|T\|\ge d a_d$。因此 $\lambda(J(E),C(S))=d a_d$。

**证明。** 定义 $U_Rg(u)=g(R^{-1}u)$，这在 $C(S)$ 上是等距映射且 $U_RJx=JRx$。设
$$
                           \overline T g=\mathbb E_R[R^{-1}T(U_Rg)].
$$
积分为有限维向量期望；其被积函数连续，且范数不超过 $\|T\|\|g\|_\infty$，所以 $\|\overline T\|\le\|T\|$，并有 $\overline TJ=I_E$。现在直接算出它就是 (44.1)。由 Riesz–Markov，$T$ 的第 $j$ 坐标有一个有限实符号测度 $\nu_j$，使 $(Tg)_j=\int_Sg\,d\nu_j$，于是
$$
 \overline T g=\sum_{j=1}^d \int_S
     \mathbb E_R\bigl[R^{-1}e_j\,g(R^{-1}u)\bigr]\,d\nu_j(u).
 \tag{44.2}
$$
固定 $u$，把 $e_j$ 分成 $u_j u$ 和垂直于 $u$ 的余项。取正交映射 $Q$ 固定 $u$ 并翻转 $u^\perp$，用 $R\mapsto QR$ 的不变性，垂直余项的期望等于它的相反数，故为零。另一方面，$R^{-1}u$ 的分布就是 $\sigma$：这个分布由左不变性不依赖固定 $u$ 的选择，而若再对 $u$ 按均匀球面分布平均，每个 $R^{-1}$ 又保 $\sigma$。因此内期望等于 $u_j\int_S g(w)w\,d\sigma(w)$。将它代回 (44.2)，其中 $\int u_j\,d\nu_j=(TJe_j)_j=1$，总系数等于 $d$。于是 $\overline T=T_0$，结合命题 44.1 即得最小性。$\square$

这里使用的是强制投影在目标上等于恒等的条件；若不保留这一条件，直接把算子平均成零当然更省范数，却已经不是投影。

## 44.3 用有限球面读数迁移到任意环境

**定理 44.3（实 Euclidean 绝对投影常数）。** 对 $E=\ell^2_d(\mathbb R)$，
$$
 \lambda(E)=d a_d
           =\frac{d\,\Gamma(d/2)}{\sqrt\pi\,\Gamma((d+1)/2)} .
 \tag{44.3}
$$

**证明。** 下界由定理 44.2 提供。上界不能直接把任意超空间 $X$ 中的向量转成球面上的连续函数。替代做法是先把球面分成有限个直径不超过 $\delta$ 的可测片，各片取一点 $u_i$、权 $\theta_i$ 为其概率质量。零质量片可丢去。由函数 $uu^\top$ 在球面上的算子范数 Lipschitz 常数至多二，
$$
 S_\delta=\sum_i\theta_i u_i u_i^\top,\qquad
          \|S_\delta-I_d/d\|\le2\delta.
$$
类似地，函数 $|v\cdot u|$ 对所有欧氏单位 $v$ 都是一 Lipschitz，所以 $\sum_i\theta_i|v\cdot u_i|\le a_d+\delta$。

视 $E\subset X$ 为等距子空间，用 Hahn–Banach 将有限个探针 $u_i\cdot x$ 延为范数一的 $\varphi_i\in X^*$。取 $\delta<1/(2d)$，此时 $S_\delta$ 可逆，定义
$$
                   P_\delta x=S_\delta^{-1}\sum_i\theta_i\varphi_i(x)u_i.
$$
在 $E$ 上和式就是 $S_\delta x$，所以仍是投影。对单位 $x\in X$，由对单位 $v\in E$ 测试和式得其欧氏范数不超过 $a_d+\delta$，因此
$$
                       \|P_\delta\|\le \frac{a_d+\delta}{d^{-1}-2\delta}.
$$
令 $\delta\downarrow0$，得每个超空间的相对常数不超过 $d a_d$。取上确界即为 (44.3)。$\square$

与第四十二章 $\pi_1(I_E)=1/a_d$ 相乘，恰有 $\lambda(E)\pi_1(I_E)=d$：同一个球面平均，既控制把一列向量送进恒等映射，也控制从不带欧氏内积的环境向它投影。由 Gamma 函数的标准渐近，$d a_d\sim\sqrt{2d/\pi}$，因此前章的 $\sqrt d$ 上界至少在量级上不可再改。历史上可参看 [Grünbaum 的原始投影常数论文](https://faculty.washington.edu/moishe/branko/BG18.ProjectionConstants.pdf)。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 求实欧氏空间在 $d=1,2,3$ 的绝对投影常数，并从 (44.3) 推出大维数渐近 $\sqrt{2d/\pi}$。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 对 $d\ge2$，令 $E=\{x\in\mathbb R^d:\sum_jx_j=0\}\subset\ell^\infty_d$。对任意投影用全部坐标置换平均，证明其范数至少为 $2-2/d$，并给出达到该值的投影。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 令 $u_i$ 是平面单位圆上均匀的六个方向，$Jx=(u_i\cdot x)_{i=1}^6$，并令 $F=J(\mathbb R^2)\subset\ell^\infty_6$ 带继承的范数。用正六边形的二面体对称性，证明 $\lambda(F,\ell^\infty_6)=4/3$。不要假设这里的 $J$ 是输入欧氏范数的等距嵌入。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 设 $A:E\to F$ 为有限维实赋范空间之间的线性同构。证明 $\lambda(F)\le\|A\|\|A^{-1}\|\lambda(E)$。提示：将 $A^{-1}$ 复合第四十三章的典范嵌入，先用 Hahn–Banach 延拓所有坐标，再投回去。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 当 $d\ge2$ 时，证明命题 44.1 的 $T_0:C(S)\to E$ 虽有精确范数 $d a_d$，却没有任何范数为一的连续函数 $g$ 使 $\|T_0g\|=d a_d$。对比 $d=1$ 时的情形。

</div>

[本章习题解答](SOLUTIONS.md#第四十四章)
