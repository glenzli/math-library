# 第二十四章　平均曲面相同，怎样用外层高斯核区分有限分布

如果每次观察产生一张持久图，重复实验得到的是图的分布，不只是一张图。把几张曲面直接平均虽然省事，却可能把「有一半什么都没有，另一半同时有两根条」与「每次恰有一根条」看成同一件事。先用上一章的曲面距离比较两张图，再把这些距离放进一个新的高斯函数，便能区分这两种情形。本章用有限维张量和一个 Vandermonde 方程组证明：在有限支撑上，不会再有不同分布被这种比较误认成相同。

## 24.1　对曲面距离再取一次高斯

沿用[第二十三章](23_persistence_surfaces_l2_kernels_and_metric_stability.md)的 $\rho_D$ 和 $d_\rho$，并假设每根正长度条的权严格为正。对另一个参数 $\gamma>0$，令
$$
 k_\gamma(D,E)=\exp\!\left(-\gamma d_\rho(D,E)^2\right).
\tag{24.1}
$$
里面的带宽 $\sigma$ 控制图上一个点摊开的范围；外层的 $\gamma$ 控制两张曲面要相差多少，才让这个核值明显低于 $1$。两者不是同一个参数。

**定理 24.1（有限集合上的严格正定性）。** 若 $D_1,\ldots,D_N$ 两两不同，则矩阵 $(k_\gamma(D_i,D_j))_{i,j=1}^N$ 严格正定。

**证明。** 写 $x_i=\rho_{D_i}$。这些向量两两不同，因为上一章已证 $d_\rho$ 是度量。它们张成一个有限维实内积空间 $V$；在 $V$ 上取正交坐标，用普通张量积内积即可。给定实系数 $a_i$，令 $b_i=a_i e^{-\gamma\|x_i\|_2^2}$。将距离平方拆开，再把指数函数展开，得到
$$
\begin{aligned}
 \sum_{i,j=1}^N a_i a_j k_\gamma(D_i,D_j)
 &=\sum_{i,j=1}^N b_i b_j e^{2\gamma\langle x_i,x_j\rangle}\\
 &=\sum_{m=0}^{\infty}\frac{(2\gamma)^m}{m!}
            \left\|\sum_{i=1}^N b_i x_i^{\otimes m}\right\|^2.
\end{aligned}
\tag{24.2}
$$
这里 $m=0$ 的张量是标量 $1$；其余各项使用 $\langle x_i^{\otimes m},x_j^{\otimes m}\rangle=\langle x_i,x_j\rangle^m$。指数级数绝对收敛，且前面只有有限个 $i,j$，因此换序成立。

若 (24.2) 为零，则每一阶张量和均为零。取 $v\in V$，使 $t_i=\langle v,x_i\rangle$ 两两不同。这只需要避开有限个真超平面 $\langle v,x_i-x_j\rangle=0$；有限个真超平面不能盖住一个实向量空间，因为定义它们的非零线性多项式的乘积并非零多项式。若只有一个向量，直接用第零阶即可。将第 $m$ 阶张量和与 $v^{\otimes m}$ 作内积，得到 $\sum_i b_i t_i^m=0$。取 $m=0,\ldots,N-1$，系数矩阵是 Vandermonde 矩阵，其行列式非零，所以所有 $b_i$、进而所有 $a_i$ 都为零。$\square$

这个证明不要求原来的 $x_i$ 线性无关。新增的高阶项补足了一阶内积缺失的信息。不管 $\gamma$ 多小，只要它严格为正，有限集合上的严格正定性就成立；这不保证实际计算时的条件数也好。

## 24.2　有限分布、距离与配对估计

把两个有限支撑概率分布的支撑合在一起，去重后记为 $\{D_1,\ldots,D_N\}$。令 $p_i=P(\{D_i\})$、$q_i=Q(\{D_i\})$，没有出现的点取质量零。定义其最大均值差异（MMD）为
$$
 \operatorname{MMD}_\gamma(P,Q)
 =\left(\sum_{i,j=1}^N(p_i-q_i)(p_j-q_j)\,k_\gamma(D_i,D_j)\right)^{1/2}.
\tag{24.3}
$$
正定矩阵可以分解为向量的 Gram 矩阵，因此在任何这样有限的并集中，可以选取向量 $\Psi_i$，内积恰为 $k_\gamma(D_i,D_j)$。于是 (24.3) 就是 $\|\sum_i(p_i-q_i)\Psi_i\|$；重新排列支撑或添加零质量的点不改变其值。正定性给出 $\operatorname{MMD}_\gamma(P,Q)=0$ 当且仅当 $P=Q$。用三种分布的共同支撑作同一次 Gram 分解，还得到三角不等式。因此这确实是有限支撑的图分布上的一个度量。

**命题 24.2（分布间的一次配对估计）。** 若非负矩阵 $\pi_{ij}$ 的行和是 $p_i$，列和是 $q_j$，则
$$
 \operatorname{MMD}_\gamma(P,Q)
 \le\sqrt{2\gamma}\,C_2
       \sum_{i,j=1}^N\pi_{ij}W_1(D_i,D_j).
\tag{24.4}
$$
这里 $C_2$ 是 (23.5) 的常数。

**证明。** 边际和给出 $\sum_i(p_i-q_i)\Psi_i=\sum_{i,j}\pi_{ij}(\Psi_i-\Psi_j)$。每一对的距离满足
$$
 \|\Psi_i-\Psi_j\|
 =\sqrt{2(1-e^{-\gamma d_\rho(D_i,D_j)^2})}
 \le\sqrt{2\gamma}\,d_\rho(D_i,D_j).
\tag{24.5}
$$
这是因为两份核自内积都是 $1$，且 $1-e^{-t}\le t$。先用三角不等式对各对加权，再用上一章的稳定性，即得 (24.4)。也可以对所有满足边际条件的矩阵取最小值：可行集合非空（例如 $\pi_{ij}=p_iq_j$）、闭且有界，代价关于矩阵连续。$\square$

## 24.3　同一平均曲面，不同的共同出现方式

取两张互异且权相同的单点图 $D,E$，令
$$
 P=\tfrac12\bigl(\delta_\varnothing+\delta_{D\sqcup E}\bigr),
 \qquad
 Q=\tfrac12(\delta_D+\delta_E).
\tag{24.6}
$$
符号 $\delta_D$ 指把概率一全给图 $D$ 的分布。因为并图的曲面是两张曲面之和，两分布的平均曲面都是 $(a+b)/2$，其中 $a=\rho_D$、$b=\rho_E$。用线性核 $K$ 的同类二次型比较，答案为零。令 $c=\|a\|_2^2=\|b\|_2^2>0$，$d=\langle a,b\rangle$。取四个向量 $0,a+b,a,b$，同组的非对角平方距离分别是 $2(c+d)$ 与 $2(c-d)$；每个跨组的平方距离都是 $c$。外层核给出
$$
\begin{aligned}
 \operatorname{MMD}_\gamma(P,Q)^2
 &=1+\tfrac12 e^{-2\gamma(c+d)}
       +\tfrac12 e^{-2\gamma(c-d)}-2e^{-\gamma c}\\
 &=(1-e^{-\gamma c})^2
       +e^{-2\gamma c}\bigl(\cosh(2\gamma d)-1\bigr)>0.
\end{aligned}
\tag{24.7}
$$
第一项就严格为正。这例中没有测量误差；平均操作本身丢掉了两根条是否共同出现的信息。

本章的严格正定性证明只用了有限组不同曲面，分布度量结论也只陈述到有限支撑。对一般分布的可分辨性需要额外论证；有限样本算出的 MMD 也不是现成的显著性水平。若要做统计检验，可从 [Gretton 等人的 A Kernel Two-Sample Test](https://www.jmlr.org/papers/v13/gretton12a.html) 了解如何区分总体量、样本统计量与检验阈值。

## 习题

<div data-mb-exercise="ch24-ex01">

求两个单点分布 $\delta_D,\delta_E$ 的 MMD。将它视作距离 $r=d_\rho(D,E)>0$ 的函数，计算比值 $\operatorname{MMD}_\gamma/r$ 当 $r\downarrow0$ 的极限，并求其统一上界（针对 MMD 本身）。

</div>

<div data-mb-exercise="ch24-ex02">

固定两张互异的图 $D,E$。若 $P$ 在 $D$ 上的质量为 $p$，而 $Q$ 为 $q$，两分布的其余质量都在 $E$，从 (24.3) 直接计算距离。

</div>

<div data-mb-exercise="ch24-ex03">

修改 (24.6)：令 $P$ 恰在空图与三根条的并图上各有一半质量；令 $Q$ 在单点图 $D$ 和并图 $E\sqcup F$ 上各有一半质量，其中 $D,E,F$ 为互不相同的单点图。证明线性核仍给零，外层核则给正值。不必假设三张曲面的范数相同。

</div>

<div data-mb-exercise="ch24-ex04">

如果不使用整张曲面，而先取固定有限个像素，再对像素向量距离使用 (24.1) 的外层高斯，证明所得核仍正半定。用[第二十二章](22_gaussian_persistence_surfaces_and_pixel_nonidentifiability.md)的反例说明它不严格正定，也不能区分所有有限支撑图分布。

</div>

<div data-mb-exercise="ch24-ex05">

给定三个有限支撑分布 $P,Q,R$ 与 $0\le\lambda\le1$。对 $P,Q$ 混入同样比例的 $R$，求新的 MMD 与原距离的精确关系。说明这一关系不要求三者的支撑不交。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
