# 第十七章　两次反射有了收缩，是否还要和旧点取中点

第六章的两次反射可能把同一个距离原样保留，所以要和旧点取中点，并先假设存在可读出的零点。若第一次反射本身已把距离严格压小，第二次只要不把距离放大，就不会失去这个优势。此时可以不取中点；两个预解点之间的差也多了一种用途：不仅可监测迭代，还可以给距真解多远的上界。

## 17.1　一侧能收缩，就能直接得到存在与唯一性

设 $A:H\to H$ 满足[上一章](16_reflected_resolvent_contractions_and_optimal_steps.md)的假设，且对所选 $\gamma>0$ 已知 $R_A$ 的 Lipschitz 上界 $0\le q<1$。令 $B:H\rightrightarrows H$ 为任意极大单调算子，不要求光滑或单值。用共同步长 $\gamma$ 写 $J_A,J_B,R_A,R_B$，并定义
$$
S=R_B R_A,\qquad
T_\theta=(1-\theta)I+\theta S\quad(\theta>0).
\tag{17.1}
$$
$T_{1/2}$ 是[第六章](06_douglas_rachford_splitting.md)的 Douglas–Rachford 基本迭代，$\theta=1$ 的两次反射复合通常称为 Peaceman–Rachford 迭代。这里 $\theta$ 是给两次反射的权重；第六章写 $x+\lambda(v-u)$ 时，$\theta=\lambda/2$。

**定理 17.1（固定点、零点与步长）。** $S$ 有唯一固定点 $x_\star$；$u_\star=J_Ax_\star$ 是 $0\in A(u)+B(u)$ 的唯一解。若
$$
0<\theta<\frac{2}{1+q},
\tag{17.2}
$$
则 $x_{j+1}=T_\theta x_j$ 从任意 $x_0$ 依范数收敛到 $x_\star$，且
$$
\|x_j-x_\star\|\le c_\theta^j\|x_0-x_\star\|,
\qquad c_\theta=|1-\theta|+\theta q.
\tag{17.3}
$$
在这个只使用 $q$ 的上界中，最小值为 $q$，取在 $\theta=1$。从任意初值，第 $j$ 步的第一次预解输出还满足
$$
\|J_Ax_j-u_\star\|
\le\frac{c_\theta^j}{1+\gamma\mu}\|x_0-x_\star\|.
\tag{17.4}
$$

**证明。** $R_B$ 由第六章的预解不等式非扩张，因此 $S$ 是全域收缩，因子不超过 $q$。在完备的 $H$ 中，Banach 不动点定理给出唯一的 $x_\star$。对任意输入 $x$，令 $u=J_Ax,\ v=J_B(2u-x)$，便有 $Sx=x+2(v-u)$，固定与 $v=u$ 等价。若固定，$x=u+\gamma Au$ 且第二次预解给 $(2u-x-u)/\gamma=-Au\in B(u)$。反过来，若 $-Au\in B(u)$，选 $x=u+\gamma Au$ 就有 $J_Ax=J_B(2u-x)=u$；因此零点和固定输入一一对应。这个步骤没有预设零点存在，也没有要求 $A+B$ 极大单调。

$T_\theta$ 与 $S$ 有相同固定点。由三角不等式，$T_\theta$ 的 Lipschitz 常数至多为 $c_\theta$；在 $0<\theta\le1$ 时，这个上界等于 $1-\theta(1-q)$，严格递减；在 $\theta\ge1$ 时等于 $\theta(1+q)-1$，严格递增。于是 $c_\theta<1$ 就是 (17.2)，并得 (17.3) 及其最优上界。为读出原解，设 $u=J_Ax,v=J_Ay$，则
$$
\langle x-y,u-v\rangle
=\|u-v\|^2+\gamma\langle Au-Av,u-v\rangle
\ge(1+\gamma\mu)\|u-v\|^2.
$$
用 Cauchy–Schwarz 得 $J_A$ 的 Lipschitz 常数至多 $(1+\gamma\mu)^{-1}$，从而 (17.4) 成立。这里不使用有限维子列紧性。

**例 17.2（只知道 $q$，允许范围不能统一再放宽）。** 在实线上取 $A(u)=a u$，选择 $a,\gamma>0$ 使 $q=(1-\gamma a)/(1+\gamma a)\ge0$，就有 $R_A=q I$。若 $B=0$，则 $S=qI$；若 $B=N_{\{0\}}$，则 $J_B=0$、$R_B=-I$，于是 $S=-qI$。当 $\theta\le1$ 时，前者取到 (17.3) 的因子；当 $\theta\ge1$ 时，后者取到它，并在 $\theta=2/(1+q)$ 时使 $T_\theta=-I$。这表明不靠更多算子结构，不能排除边界处的振荡。对于一对已经知道更细性质的算子，可以有更好的实际因子。

## 17.2　两个预解点的差能同时估计输入误差与解误差

**推论 17.3（可计算的后验误差界）。** 对任意 $x$，仍以 $u=J_Ax,\ v=J_B(2u-x)$，有
$$
\|x-x_\star\|\le\frac{2\|u-v\|}{1-q},
\qquad
\|u-u_\star\|\le\frac{2\|u-v\|}{(1+\gamma\mu)(1-q)}.
\tag{17.5}
$$

**证明。** $Sx_\star=x_\star$，故 $\|x-x_\star\|\le\|x-Sx\|+\|Sx-Sx_\star\|\le\|x-Sx\|+q\|x-x_\star\|$。移项后用 $\|x-Sx\|=2\|u-v\|$ 即得第一式，再用定理 17.1 证明的预解 Lipschitz 界得到第二式。在使用这份界时，残差读的是给定输入上的两次准确预解，而不是未经核实的近似步之差。

## 17.3　每一步都有误差时，旧误差怎样衰减

**命题 17.4（收缩迭代的误差递推）。** 在 (17.2) 下，若实际迭代为 $x_{j+1}=T_\theta x_j+e_j$，则对 $n\ge1$
$$
\|x_n-x_\star\|
\le c_\theta^n\|x_0-x_\star\|+
\sum_{j=0}^{n-1}c_\theta^{n-1-j}\|e_j\|.
\tag{17.6}
$$
若 $\|e_j\|\le\delta$，误差上极限至多 $\delta/(1-c_\theta)$；若 $\|e_j\|\to0$，则仍有 $\|x_n-x_\star\|\to0$。

**证明。** 一步误差至多前一步误差的 $c_\theta$ 倍加 $\|e_j\|$，归纳展开即得 (17.6)。统一有界的情形累加几何级数。若 $\|e_j\|\to0$，固定 $\varepsilon>0$ 后可选 $J$，使 $j\ge J$ 的误差都不超过 $\varepsilon(1-c_\theta)$；这些项的总贡献至多 $\varepsilon$，有限个更早项则各自因几何权重趋于零。先令 $n\to\infty$ 再令 $\varepsilon\downarrow0$，得收敛。若 $c_\theta=0$，式中最后一个权重按 $0^0=1$，其余消失，结论也由一步界直接成立。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 在 $\mathbb R$ 取 $A(u)=2u-1,B(u)=u-2$ 和 $\gamma=1$。求 $J_A,R_A,J_B,R_B,S$，并比较 $\theta=1$ 与 $\theta=1/2$ 的实际迭代因子，核对原方程的解。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 取 $A(u)=u/3,\gamma=1$。分别用 $B=0$ 和 $B=N_{\{0\}}$，验证两种松弛区间都能取到 (17.3) 的界。临界 $\theta$ 是多少？在该值处和超过该值时后一个模型从非零点出发会怎样？

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 用 $A(u)=u/2,B=0,\gamma=1$ 对所有 $x\in\mathbb R$ 验算 (17.5)，并指出两个不等式在这个例子里是否取等。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 设 $0<c_\theta<1$，$\|e_j\|\le E\eta^j$，其中 $0<\eta<1$。给出 (17.6) 中误差和的闭式上界，分别处理 $\eta=c_\theta$ 与 $\eta\ne c_\theta$，并说明衰减由谁决定。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 在平面取 $A(u)=\operatorname{diag}(1,4)u-(2,-4)^{\mathsf T}$，$B=N_C$，$C=\{u:u_2\ge0\}$。选择上一章的梯度类最优步长，找原零点和固定输入；再从 $x_0=0$ 做一次 $\theta=1$ 更新。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
