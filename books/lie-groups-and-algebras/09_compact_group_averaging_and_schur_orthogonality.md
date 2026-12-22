# 第九章　紧李群平均与 Schur 正交

一个表示原本未必保持给定的内积，但在紧群上可以把内积沿全群平均，使每个群元素都成为酉算子。平均还可以做另一件事：从所有线性映射中挑出交织映射。从这个投影出发，矩阵系数的正交、特征标的重数公式与同型分量投影都只需一次相同计算。

设 $G$ 为紧李群，$\mu$ 为第八章归一化的双侧 Haar 密度。下文表示均为有限维连续复表示；对向量值或矩阵值函数，积分逐坐标定义。有限群可视为零维李群，此时归一化积分就是对所有群元素取算术平均。

## 9.1　平均内积，再取正交补

**命题 9.1（紧群表示的酉化与完全可约性）。** 对任一表示 $\rho:G\to\operatorname{GL}(V)$，存在 $\rho(G)$ 不变的正定 Hermitian 内积。因此每个不变子空间都有不变补空间，$V$ 是不可约表示的有限直和。

**证明。** 任选正定内积 $h_0$，令
$$
h(v,w)=\int_G h_0\bigl(\rho(g)v,\rho(g)w\bigr)\,d\mu(g).
$$
它保持内积的线性与共轭对称性。若 $v\ne0$，被积函数对角值处处正（$\rho(g)$ 可逆），连续性与紧性给正的最小值，故 $h(v,v)>0$。对 $\rho(a)v,\rho(a)w$，积分中用 $ga$ 代替 $g$，由右不变性，内积不变。若 $U$ 不变，$v\perp U$，则对 $u\in U$ 有 $h(\rho(a)v,u)=h(v,\rho(a^{-1})u)=0$，故正交补不变。维数归纳给不可约分解。$\square$

**命题 9.2（固定向量与交织映射的平均投影）。** 向量平均
$$
P_V=\int_G \rho(g)\,d\mu(g)
$$
投影到固定子空间 $V^G$；在不变内积下为正交投影。对两个表示 $\rho,\sigma$，线性映射 $A:W_\sigma\to V_\rho$ 的平均
$$
\mathcal P_{\rho,\sigma}(A)=\int_G \rho(g)A\sigma(g)^{-1}\,d\mu(g)
\tag{9.1}
$$
投影到交织空间 $\operatorname{Hom}_G(W_\sigma,V_\rho)$。

**证明。** $\rho(a)P_V=P_V$ 由左平移换元 $g\mapsto ag$ 得到；而 $P_V$ 在每个固定向量上是恒等。由归一化测度也在反演下不变（第八章定理 8.2，$J=1$），酉表示中 $P_V^*=\int_G\rho(g^{-1})\,d\mu(g)=P_V$。第二式正是把第一式应用于映射空间上的表示 $A\mapsto\rho(g)A\sigma(g)^{-1}$；固定点条件即 $\rho(g)A=A\sigma(g)$。$\square$

## 9.2　从秩一映射读出矩阵系数的正交性

先说明所用的 Schur 引理。不可约表示之间的非零交织映射，其核与像均不变，所以一定为同构；且复不可约表示的任一交织自同态 $A$ 是标量，因为任取一个复特征值 $c$，$A-cI$ 仍交织但有非零核，因而只能为零。

**定理 9.3（Schur 正交）。** 选择若干两两不同构的不可约表示代表，并对每个代表选酉内积下的正交归一基。记 $u^\rho_{ij}(g)=\rho(g)_{ij}$，行指标为 $i$、列指标为 $j$。则
$$
\int_G u^\rho_{ij}(g)\,\overline{u^\sigma_{k\ell}(g)}\,d\mu(g)
=
\begin{cases}
0,&\rho\not\cong\sigma,\\[2pt]
\delta_{ik}\delta_{j\ell}/\dim V_\rho,&\rho=\sigma\text{ 为同一选定代表}.
\end{cases}
\tag{9.2}
$$

**证明。** 在 (9.1) 中取 $A$ 为把 $W_\sigma$ 的第 $\ell$ 个基向量送到 $V_\rho$ 的第 $j$ 个基向量、杀掉其他基向量的秩一映射。因 $\sigma(g)^{-1}=\sigma(g)^*$，平均的 $(i,k)$ 矩阵元正是 (9.2) 左侧。若两个代表不同构，平均作为交织映射为零。若是同一代表，平均为 $cI$。迹在共轭下不变，因此平均的迹为 $\operatorname{tr}A=\delta_{j\ell}$，得 $c=\delta_{j\ell}/\dim V_\rho$，从而给出所列矩阵元。$\square$

定义特征标 $\chi_\rho(g)=\operatorname{tr}\rho(g)$。在 (9.2) 上令 $i=j$、$k=\ell$ 并对各自的对角元求和，便得不同不可约特征标正交、每个的平方范数为 $1$。因直和的迹相加，命题 9.1 遂给出一个不可约代表 $\sigma$ 在任意 $V$ 中的重数：
$$
m_\sigma(V)=\int_G\chi_V(g)\overline{\chi_\sigma(g)}\,d\mu(g).
\tag{9.3}
$$
这个公式只需有限维表示的分解，不声称所有平方可积函数都能由这些矩阵系数逼近。

## 9.3　一个积分就能取出全部指定的不可约副本

**定理 9.4（同型分量投影）。** 对不可约代表 $\sigma$，记 $d_\sigma=\dim W_\sigma$。在表示 $\rho$ 上令
$$
P_\sigma=d_\sigma\int_G\overline{\chi_\sigma(g)}\,\rho(g)\,d\mu(g).
\tag{9.4}
$$
则它在所有与 $\sigma$ 同构的不可约直和因子上为恒等，在其他不可约因子上为零。故它给出不依赖于具体分解的同型分量投影。

**证明。** 归一化 Haar 密度左右均不变，因此共轭 $g\mapsto aga^{-1}$ 也保持积分。$\chi_\sigma$ 在共轭下不变，故 $\rho(a)P_\sigma\rho(a)^{-1}=P_\sigma$。此外，每个不可约直和因子被所有 $\rho(g)$ 保持，所以也被 $P_\sigma$ 保持。在任一因子 $\tau$ 上，Schur 引理给一个标量；其迹由 (9.3) 是 $d_\sigma$（若 $\tau\cong\sigma$）或 $0$。除以因子的维数，得到所需标量 $1$ 或 $0$。这也说明像等于该等型全部副本的和，与选择分解无关。$\square$

**例 9.5（圆的权投影就是 Fourier 权平均）。** 对 $S^1=\{e^{i\theta}\}$，归一化 Haar 密度为 $d\theta/(2\pi)$，每个 $\theta\mapsto e^{in\theta}$（$n\in\mathbb Z$）给一维表示。由于圆群交换，Schur 引理迫使不可约表示的每个群元素都是标量，所以不可约表示在这里必为一维。任何连续特征在 $\theta=0$ 附近都有趋于零的连续辐角；在足够小的区间上，乘法意味着辐角可加（没有 $2\pi$ 跳跃）。由连续可加性，辐角在该区间等于 $c\theta$：先在固定小增量的有理倍上求出它，再用连续性延拓。把任意角度分成足够多段，可在整条实轴写成 $e^{ic\theta}$；$2\pi$ 周期再给 $c\in\mathbb Z$。故上述一维表示已全部列出，而 (9.4) 给第 $n$ 个权的投影
$$
P_n=\frac{1}{2\pi}\int_0^{2\pi}e^{-in\theta}\rho(e^{i\theta})\,d\theta.
$$
这不是要求先选择一组权基：积分本身就把相应的分量挑出来。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 圆在复五维空间上的表示在某一组基中有权 $-2,0,1,1,4$。写出 $P_1$ 和 $V^G$，说明一个不变 Hermitian 内积的矩阵可能有非零元的位置。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 三阶循环群由循环换位 $r:e_j\mapsto e_{j+1}$（下标模 $3$）作用在三维复空间上。算它的固定投影，并给出三个一维不可约分量的具体基向量。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 证明 $\operatorname{SO}(3)$ 的自然作用在 $\mathbb C^3$ 上不可约，并求归一化 Haar 积分 $\int R_{ij}\,d\mu(R)$ 与 $\int R_{ij}R_{k\ell}\,d\mu(R)$。可用绕坐标轴转半圈的矩阵提取坐标方向。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 设 $\rho$ 是紧群 $G$ 的不可约表示、$\sigma$ 是紧群 $H$ 的不可约表示。在 $G\times H$ 上按 $(g,h)\mapsto\rho(g)\otimes\sigma(h)$ 作用。仅用特征标积分证明所得表示不可约，并判断两组这样的积表示何时同构。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 证明 $\dim\operatorname{Hom}_G(W,V)=\int_G\chi_V\overline{\chi_W}\,d\mu$。若 $U,Z$ 是不同构不可约表示，$V=2U\oplus Z,\ W=3U\oplus4Z$，分别求 $\dim\operatorname{Hom}_G(W,V)$ 与 $\dim\operatorname{End}_G(V)$。

</div>
