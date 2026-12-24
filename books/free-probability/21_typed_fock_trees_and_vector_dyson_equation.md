# 第二十一章　多型树的根测度与向量 Dyson 方程

一条只有一种边权的半直线，根处会看见熟悉的半圆谱。如果下一段路径依赖当前顶点的类型，同一条二次式就不够用了：从不同类型出发，各有一份根测度。把根顶点同它的所有子树分开，得到这些柯西变换之间的一组方程。看懂方程以后，最要紧的是辨认正确的解，而不是在复数根之间靠近似值猜选。

## 21.1　路径可以长出枝条，也可以沿原路退回

设类型集 $I=\{1,\ldots,d\}$，$d\ge1$。取逐项非负的实矩阵 $S=(s_{\alpha\beta})$，不要求对称。根型为 $\alpha$ 的路径树 $T_\alpha$ 的一个顶点是从 $\alpha$ 开始的类型串；若最后类型为 $\gamma$，则对于每个 $s_{\gamma\beta}>0$，添一个把 $\beta$ 附到末端的子节点，边权为 $\sqrt{s_{\gamma\beta}}$。树顶是长度零的路径，记其单位向量为 $\Omega_\alpha$。即使 $s_{\gamma\gamma}>0$，生出的仍是子节点，不是图上的自环。

在 $\ell^2(T_\alpha)$ 上，令生长算子 $L_\alpha$ 将每个顶点基向量送到所有子节点基向量的带权和，其伴随 $L_\alpha^\ast$ 沿父边退回，遇根则为零。不同父节点的子节点集合不相交，因此
$$
\|L_\alpha f\|^2=\sum_{p\in T_\alpha}|f(p)|^2
                            \sum_{\beta}s_{\operatorname{type}(p),\beta}
\le R\,\|f\|^2,\qquad R=\max_{\gamma}\sum_{\beta}s_{\gamma\beta}.
$$
所以 $H_\alpha=L_\alpha+L_\alpha^\ast$ 是有界自伴算子，$\|H_\alpha\|\le2\sqrt R$。用谱定理在根上读出概率测度 $\mu_\alpha$；根向量是单位向量，故总质量一。若 $R=0$，所有树都只有根，全部测度是 $\delta_0$。

为了看清 $S$ 的作用，令 $B=\mathbb C^d$ 按坐标乘法。向量 $b\in B$ 在每棵树上按顶点最后的类型作乘算子 $M_b$。将各棵树的算子直和，在由 $H=\bigoplus_\alpha H_\alpha$ 和 $M_b$ 生成的含单位算子代数的范数闭包中，取 $E_B(A)_\alpha=\langle\Omega_\alpha,A\Omega_\alpha\rangle$（内积第二变量线性）。于是 $E_B$ 正且保单位，对 $M_b$ 的值就是 $b$，并满足 $E_B(M_b A M_c)=b\,E_B(A)c$，因为每个根都是这些乘算子的本征向量。特别地，从根走一步至子节点、再回根给
$$
E_B(H M_b H)_\alpha=\sum_\beta s_{\alpha\beta}b_\beta.
\tag{21.1}
$$
矩阵 $S$ 正是这个模型的二阶协方差作用，而非树边的原始振幅。

## 21.2　从根删开一个块，得到各类型的柯西变换

对上半平面 $\mathbb H=\{z:\operatorname{Im} z>0\}$，定义
$$
g_\alpha(z)=\langle\Omega_\alpha,(z-H_\alpha)^{-1}\Omega_\alpha\rangle
=\int_{\mathbb R}\frac{1}{z-x}\,d\mu_\alpha(x).
$$
此处采用 $z-x$ 的约定，故 $\operatorname{Im}g_\alpha(z)<0$；当 $z$ 沿虚轴趋于无穷时 $z g_\alpha(z)\to1$。

**定理 21.1（向量 Dyson 方程及半平面选根）。** 上述 $g$ 满足
$$
g_\alpha(z)=\frac1{z-\sum_\beta s_{\alpha\beta}g_\beta(z)}.
\tag{21.2}
$$
固定 $z\in\mathbb H$，这是满足所有坐标虚部严格为负的唯一解。

**证明。** 从根删去所有连接子节点的边，剩下的各子树按起始类型 $\beta$ 分别同构于 $T_\beta$；相同类型的后继规则完全一样。为解 $(z-H_\alpha)\psi=\Omega_\alpha$，设根坐标是 $u$。在类型 $\beta$ 的子树上，方程为 $(z-H_\beta)\psi_\beta=\sqrt{s_{\alpha\beta}}\,u\Omega_\beta$，故该子树根坐标为 $\sqrt{s_{\alpha\beta}}\,u g_\beta(z)$。原根方程于是是 $(z-\sum_\beta s_{\alpha\beta}g_\beta(z))u=1$，其中 $u=g_\alpha(z)$，给 (21.2)。非负 $S$ 与负虚部使这个分母有正虚部，所以永不为零。

再设 $g,h$ 都是满足负虚部的解。记 $\eta=\operatorname{Im} z>0$，$p_\alpha=-\operatorname{Im}g_\alpha>0$、$q_\alpha=-\operatorname{Im}h_\alpha>0$。取 (21.2) 的虚部可得
$$
p_\alpha=|g_\alpha|^2\bigl(\eta+\sum_\beta s_{\alpha\beta}p_\beta\bigr),\qquad
q_\alpha=|h_\alpha|^2\bigl(\eta+\sum_\beta s_{\alpha\beta}q_\beta\bigr).
$$
令 $w_\alpha=\sqrt{p_\alpha q_\alpha}$。用带非负权重的 Cauchy–Schwarz 不等式并与上式相比，
$$
|g_\alpha h_\alpha|\sum_\beta s_{\alpha\beta}w_\beta
\le |g_\alpha h_\alpha|
    \sqrt{\Big(\sum_\beta s_{\alpha\beta}p_\beta\Big)
          \Big(\sum_\beta s_{\alpha\beta}q_\beta\Big)}
< w_\alpha.
$$
严格不等式来自两项各加了正数 $\eta$，零行时左侧本身为零。另一方面将两份方程相减，$g_\alpha-h_\alpha=g_\alpha h_\alpha\sum_\beta s_{\alpha\beta}(g_\beta-h_\beta)$。若最大比值 $\max_\alpha |g_\alpha-h_\alpha|/w_\alpha$ 为正，则在取到最大值的坐标，代入上一个严格不等式会使该比值严格小于自身，矛盾。故二者相同。这一证明不需要类型图连通，也不需要 $S$ 有对称性。

## 21.3　闭游走把矩递推摊开

记 $m_{\alpha,k}=\int x^{2k}\,d\mu_\alpha(x)$（$k\ge0$）。所有奇次矩为零：树的每步移动都改变路径长度的奇偶性，奇数步不能回根。偶次矩可以由移出根的第一段闭游走求得。

**命题 21.2（首次回根的矩分解）。** 有 $m_{\alpha,0}=1$，且
$$
m_{\alpha,k+1}
=\sum_\beta s_{\alpha\beta}\sum_{j=0}^k
                          m_{\beta,j}m_{\alpha,k-j}.
\tag{21.3}
$$

**证明。** 展开 $\langle\Omega_\alpha,H_\alpha^{2k+2}\Omega_\alpha\rangle$，每个回到根的游走贡献所经边权的积。第一步进入一个 $\beta$ 子树；在原根的首次回返之前，它必须始终待在该子树。去掉首尾的父边后得到以这棵子树为起点的闭路，长度 $2j$；回原根后还有一段长度 $2(k-j)$ 的闭路。两次父边合给 $s_{\alpha\beta}$，两段各自的权和恰是式中的两个矩。分解可逆，故相加即得公式。

若所有行和相同，为 $a$，则归纳可见所有 $m_{\alpha,k}$ 一致，(21.3) 化为一个变量的 Catalan 递推，矩为 $a^k$ 乘 Catalan 数。因此不同的生长规则可以给同一个标量根测度；从不同的类型做区分，只有在这些类型的分布确实不同的时候才会反映到根谱上。[下一章](22_alternating_jacobi_links_spectral_gap_and_boundary_atom.md)用交替的两种行和给出一项明确的差别。

## 习题

<div data-mb-exercise="ch21-ex01">

设只有一个类型，$S=(a)$，$a>0$。由 (21.2) 写出两个候选根并在虚轴大 $z$ 时选根；再由 (21.3) 求前四个偶次矩（次数 $2,4,6,8$）。

</div>

<div data-mb-exercise="ch21-ex02">

取 $S=\begin{pmatrix}0&a\\0&0\end{pmatrix}$，$a>0$。画出两种根的树并给出 $g_1,g_2$ 及两份根测度。说明为何不要求 $S$ 对称。

</div>

<div data-mb-exercise="ch21-ex03">

令 $r_\alpha=\sum_\beta s_{\alpha\beta}$。求任一类型的二阶、四阶矩；再对 $S=\begin{pmatrix}1&2\\3&0\end{pmatrix}$ 核对两种根的结果。

</div>

<div data-mb-exercise="ch21-ex04">

对 $b_0,b_1,b_2\in \mathbb C^d$，计算 $E_B(M_{b_0}H M_{b_1}H M_{b_2})$，并给出两个外层向量为什么只在根的同一坐标取值的解释。

</div>

<div data-mb-exercise="ch21-ex05">

将路径树截到深度 $N$，只保留深度不超过 $N$ 的节点。说明原根的哪些低阶矩一定与截断的根谱测度相同，为什么。

</div>

[查看本章题解](SOLUTIONS.md#第二十一章)

## 延伸阅读

[Shlyakhtenko 的算子值半圆系统](https://www.sciencedirect.com/science/article/pii/S0022123699934249) 讨论一般基代数上的构造；[Ajanki、Erdős 与 Krüger 的二次向量方程](https://arxiv.org/abs/1506.05095) 研究更广的正算子与谱正则性。本章仅证明有限非负矩阵的根谱方程与选根，不将这些结论直接扩到一般非交换 $B$。
