# 第三十七章　稳定性怎样把曲率积分推高到能压住体积增长

在二维，稳定性配合低能量截断已经能让曲率消失。到更高维，单纯使用截断的梯度平方不够，外侧那一圈的面积增长会吃掉收益。上一章的改良 Kato 不等式给了一个可吸收的正项；将它与稳定性用同一种曲率幂加权，便能把截断里的指数从二推到四以上，在有 Euclidean 增长的五维情况下仍足够。

## 37.1 两个不等式必须放上同一份曲率权重

设 $\Sigma^n$ 为双侧极小超曲面，且对紧支撑法向扰动稳定：
$$
\int u^2 v^2\le\int|\nabla v|^2,\qquad u=|h|.
$$
所有积分均按诱导体积测度。令 $w=u_\varepsilon$ 为[上一章的正则量](36_simons_identity_and_trace_free_kato_gain.md)，取 $s\ge0$、紧支撑函数 $\varphi$，记
$$
\begin{aligned}
I&=\int \varphi^2w^{2s}|\nabla w|^2,&
J&=\int\varphi w^{2s+1}\nabla\varphi\cdot\nabla w,\\
K&=\int w^{2s+2}|\nabla\varphi|^2,&
H&=\int u^2 w^{2s+2}\varphi^2 .
\end{aligned}
$$
以 $\varphi^2w^{2s}$ 乘 (36.4) 后积分分部，得到 $H\ge(2s+1+2/n)I+2J$。用 $v=\varphi w^{s+1}$ 测试稳定性，展开平方，则 $H\le(s+1)^2I+2(s+1)J+K$。两边使用的同一个 $H$ 恰好抵消，留下
$$
(2/n-s^2)I\le2sJ+K.
\tag{37.1}
$$
这个 $s^2$ 而非 $(s+1)^2$ 决定可用指数范围，因为分部积分已在 $I$ 的系数中补回 $2s+1$。

若 $0\le s<\sqrt{2/n}$，左侧系数 $\delta=2/n-s^2$ 为正。由 $|J|\le\sqrt{IK}$，用 Young 不等式吸收 $2sJ$ 中不超过 $\delta I/2$ 的部分，就有 $I\le C(n,s)K$；代回稳定性的上界得到 $H\le C(n,s)K$。所有常数与 $\varepsilon$ 无关。紧支撑上用连续曲率和支配收敛令 $\varepsilon\downarrow0$，得
$$
\int u^{2s+4}\varphi^2\le C(n,s)\int u^{2s+2}|\nabla\varphi|^2 .
\tag{37.2}
$$

## 37.2 一次 Hölder 消掉右侧的曲率因子

取 $\varphi=\eta^{s+2}$，其中 $\eta\ge0$ 且紧支撑。即使幂非整数，这个函数至少为 $C^1$；稳定性与分部积分的测试可以由光滑紧支撑近似延拓。记 $p=2s+4$，代入 (37.2)，右积分除去常数是
$$
\int (u^p\eta^p)^{(s+1)/(s+2)}\,|\nabla\eta|^2.
$$
用 Hölder 以 $(s+2)/(s+1)$ 和 $s+2$ 为共轭指数，再将左侧的相应幂除回；若左侧为零就直接成立。于是有只用截断的估计
$$
\int u^p\eta^p\le C(n,p)\int|\nabla\eta|^p,\qquad
4\le p<4+2\sqrt{2/n}.
\tag{37.3}
$$
这一不等式在任何稳定区域内部都可用，前提是截断的支撑留在该区域。它不是从二阶变分直接把 $v$ 的每一处平方换成 $p$ 次得到的；关键是先有 (37.1) 的可吸收余量。

## 37.3 五维也够，六维则不是这个办法能处理的

**定理 37.1（带体积增长条件的稳定平坦性）。** 设 $2\le n\le5$。若 $\Sigma^n\to\mathbb R^{n+1}$ 连通、双侧、无边界、固有（紧集的逆像紧）且稳定，并在外在球中满足 $\operatorname{Vol}(\Sigma\cap B_R)\le CR^n$（按浸入重数），则像是一张仿射超平面。

**证明。** 在允许范围内选 $p>n$：$n=2,3$ 可取 $p=4$，$n=4$ 取任意充分小的正 $s$，$n=5$ 可取 $s=3/5$，于是 $p=26/5$。取环境径向截断 $\eta_R$，在 $B_R$ 内为一、在 $B_{2R}$ 外为零，诱导梯度界为 $C/R$。固有性使它在源上紧支撑，(37.3) 给
$$
\int_{\Sigma\cap B_R}u^p\le C R^{-p}\operatorname{Vol}(\Sigma\cap B_{2R})
\le C'R^{n-p}\longrightarrow0 .
$$
故每个紧片的曲率为零，由光滑性得 $h=0$。单位法向在连通源上不变，像在一个仿射超平面内；浸入到同维的平面是局部开映射，固有性又使像闭，所以是整张平面。$\square$

当 $n\ge6$，本章的允许上端甚至小于六，不可能再找 $p>n$ 走这条证明。它没有证明六维的任何反例，也没有从稳定性推出体积增长。相比[二维用对数截断的证明](13_bernstein_rigidity_and_normal_jacobi_fields.md)，这里新添的是四次以上的截断能量以及它可支付的体积阶数。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 在 (37.1) 中取 $s=0$。证明可以取 $I\le(n/2)K$，并给 $H/K$ 一个显式上界（当 $K>0$ 时）。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $n=5$、$s=3/5$，计算吸收余量 $\delta$、指数 $p$ 以及定理证明中 $R^{n-p}$ 的指数。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 假设 (37.3) 适用于某个 $p>1$，仅知固有超曲面的外在体积增长为 $O(R^p)$，故普通环截断的右侧为 $O(1)$。构造对数截断证明仍可使右侧趋零；指出结果依赖的是已经拿到 (37.3)，而不是将 $p$ 取到公式的禁用上端。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 在一片稳定区域中，若截断 $\eta$ 可在外在 $B_r$ 内取一、在 $B_{2r}$ 之外取零，且支撑紧含于该区域，推出
$\int_{\Sigma\cap B_r} u^p\le C r^{-p}\operatorname{Vol}(\Sigma\cap B_{2r})$。
若再加局部上界 $C_0r^n$，怎样写出曲率的局部平均控制？

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 检验当 $n=6$ 时能否仅靠本章 Euclidean 增长的截断证明曲率消失。如果不行，明确是吸收余量问题还是截断积分消失问题。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
