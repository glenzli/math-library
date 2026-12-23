# 第十二章　测出来的 Mueller 表不合法，怎样改动最少

用偏振实验重建一张 Mueller 表，噪声可能把本来为零的协方差特征值压成负数。只把负特征值裁到零，确实是离原表最近的一类 Jones 混合；但若还要求元件不增光，裁零会改变协方差的偏迹，甚至把同一入射的强度普遍放大。本章把两种约束放在同一个最小二乘问题中，说明哪个投影有闭式解、哪个必须同时检查两个条件，并给出能手算的对照例子。

## 12.1　同一份误差在两张表中大小相同

用第五章的 Hermitian 基 $B_0,B_1,B_2,B_3$，其中 $B_0=I_2$ 且 $\operatorname{tr}(B_\mu B_\nu)=2\delta_{\mu\nu}$。Mueller 表的条目为
$$
M_{\mu\nu}=\tfrac12\operatorname{tr}(B_\mu\Phi(B_\nu)).
$$

**定理 12.1。** 在第十一章的因子顺序下，
$$
C_\Phi=\tfrac12\sum_{\mu,\nu=0}^3 M_{\mu\nu}B_\nu^{\mathsf T}\otimes B_\mu.
$$
因此两个 Mueller 表的 Frobenius 距离恰等于相应协方差的 Frobenius 距离。

**证明。** 在基 $\{B_\nu\}$ 展开矩阵单位 $E_{ij}$ 的系数得到 $\tfrac12\operatorname{tr}(B_\nu E_{ij})$；对 $i,j$ 求和且注意 $\operatorname{tr}(B_\nu E_{ij})=(B_\nu)_{ji}$，可写
$$
C_\Phi=\tfrac12\sum_\nu B_\nu^{\mathsf T}\otimes \Phi(B_\nu).
$$
再展开输出便是矩阵式。四个基矩阵及其转置分别两两 Frobenius 正交、平方范数为二，所以十六个 $(B_\nu^{\mathsf T}\otimes B_\mu)/2$ 正好构成 Hermitian 矩阵实空间中的标准正交基。因而对两张表作差后平方范数等于所有系数平方和。$\square$

这里是对所有 Mueller 条目给相同权重时的误差。如果重建噪声对不同条目不等方，使用有权范数时仍可对协方差加物理约束，但下面的简单裁零公式未必仍是最优解。

## 12.2　只要求 Jones 混合时，可以逐特征值裁零

**命题 12.2。** 若实测 Mueller 表对应 Hermitian 矩阵 $H$，其最近的 Jones 混合对应 $H_+$，即把 $H$ 的负特征值换成零，保留其他特征值。

**证明。** 在 $H$ 的一组标准正交本征基中写 $H=\operatorname{diag}(h_i)$。对任意 $C\ge0$，对角元 $c_{ii}$ 非负，并且
$$
\|C-H\|_F^2=\sum_i(c_{ii}-h_i)^2+\sum_{i\ne j}|c_{ij}|^2.
$$
每个对角的最小误差由 $c_{ii}=\max(0,h_i)$ 给出；非对角若为零，不但无额外误差，选出的矩阵也是半正定。于是达到下界且解唯一，由定理 12.1 同时得到 Mueller 空间中的结论。$\square$

## 12.3　把整体光强同时拉回可行范围

若要求强度守恒，最近的表应从
$$
\min_C\|C-H\|_F^2,\qquad C\ge0,\quad \operatorname{Tr}_{\mathrm{out}}C=I_2
$$
找；若只要求强度不增，改成 $\operatorname{Tr}_{\mathrm{out}}C\le I_2$。两个可行集合均非空、闭且凸，而且 $\operatorname{tr}C\le2$ 使半正定矩阵的范数有界。目标连续且严格凸，因此都有唯一解。仅知道轨道总迹 $\operatorname{tr}C=2$ 不保证每一种入射保强度；输出偏迹要整个等于单位矩阵，而不只是总迹相同。

**命题 12.3。** 若只投影到强度守恒的仿射空间、不加半正定性，则 Frobenius 正交投影是
$$
H\longmapsto H+\tfrac12\bigl(I_2-\operatorname{Tr}_{\mathrm{out}}H\bigr)\otimes I_2.
$$

**证明。** 记 $T=\operatorname{Tr}_{\mathrm{out}}$，在 Frobenius 内积下，由分块直接算得 $T^*(A)=A\otimes I_2$，于是 $TT^*(A)=2A$。所给修正让 $T(H)$ 变成 $I_2$；修正又属于 $\operatorname{im}T^*$，与仿射空间的方向 $\ker T$ 正交。故它恰是无半正定约束时的正交投影。$\square$

**例 12.4。** 对转置表，实测 $H=S$ 是交换矩阵，$S$ 在对称子空间上为一，在反对称子空间上为负一。仅裁零给 $P_{\mathrm{sym}}=(I_4+S)/2$，但其输出偏迹为 $3I_2/2$，这比原入射强度大；原来的 $H$ 倒是满足偏迹等式，却不是合法混合。这个例子中同时满足两条约束的最近解恰为 $(2/3)P_{\mathrm{sym}}$，下面通过先放松到总迹等于二来验证。一般实测表不能仅靠先后各做一次投影得到联合最优。

## 12.4　习题

<div data-mb-exercise="ch12-ex01">

**1.** 由 Mueller 表 $M=\operatorname{diag}(1,1,1,-1)$ 认出它对应哪个相干矩阵作用。再考察仅 $M_{31}=1$、其余条目皆零的线性表，由矩阵单位直接核对定理 12.1 中转置到底放在哪一侧。

</div>

<div data-mb-exercise="ch12-ex02">

**2.** 分别在 Mueller 空间和协方差空间计算恒等作用与完全去偏振作用的 Frobenius 距离，核对常数。

</div>

<div data-mb-exercise="ch12-ex03">

**3.** 先只要求 $C\ge0$ 且 $\operatorname{tr}C=2$，求最接近交换矩阵 $S$ 的 $C$；然后核对它确实守恒所有入射强度，并计算平方误差。

</div>

<div data-mb-exercise="ch12-ex04">

**4.** 对 $H=\operatorname{diag}(1.6,0.8,-0.4,0)$，求半正定且总迹二的最近矩阵。比较「先裁零再把全部特征值统一乘常数归一化」的结果，两者是否相同？

</div>

<div data-mb-exercise="ch12-ex05">

**5.** 对 $H=\operatorname{diag}(2,0,0,0)$，先求只要求偏迹等于 $I_2$ 的投影，并核对它是否半正定。再证明同时要求半正定与偏迹等式时的唯一最近矩阵是哪一个。

</div>

[查看本章题解](SOLUTIONS.md#第十二章)
