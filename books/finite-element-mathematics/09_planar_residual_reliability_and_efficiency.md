# 第九章　二维三角网格上，怎样从现有解看出哪里没算准

能量误差是精确解和近似解之差；精确解若已知，便不必再估计。但已经算出的分片一次函数可以代回方程：三角形内部还有未平衡的载荷，两块三角形拼接处还有法向斜率的跳跃。我们把两种不平衡分别算出来，再证明它们不会普遍低估误差；反过来，除掉难以在单元内分辨的载荷变化，也不会无故把误差夸大。

## 9.1 体残差和接缝残差

取有界 Lipschitz 多边形 $\Omega\subset\mathbb R^2$，考虑 $-\Delta u=f$、$u|_{\partial\Omega}=0$，其中 $f\in L^2(\Omega)$。设 $\mathcal T_h$ 为相容且形状正则的三角剖分，$V_h$ 是连续分片一次零边值空间，$u_h\in V_h$ 为精确求解离散方程得到的 Galerkin 近似。形状正则在这里可理解为每个三角形所有角都大于某个共同的正下界。

记 $h_T$ 为单元直径、$h_E$ 为边长；内边 $E$ 的两侧为 $T_+,T_-$，外法向分别为 $n_+,n_-$。定义
$$
J_E=\nabla u_h|_{T_+}\cdot n_++\nabla u_h|_{T_-}\cdot n_-,
\qquad
\eta_T^2=h_T^2\|f\|_{L^2(T)}^2
+\tfrac12\sum_{\substack{E\subset\partial T\\ E\ \text{内边}}}h_E\|J_E\|_{L^2(E)}^2 .
\tag{9.1}
$$
取 $e=u-u_h$、$\eta_h^2=\sum_T\eta_T^2$。对所有 $v\in H^1_0(\Omega)$，分单元积分得
$$
(\nabla e,\nabla v)=\sum_T(f,v)_T-\sum_{E\ \text{内边}}(J_E,v)_E .
\tag{9.2}
$$
每个单元里 $\Delta u_h=0$，两侧法向导数在内边相加；边值为零的测试函数在外边界没有贡献。每条内边被相邻两个单元各算半次，因此 $\eta_h^2$ 中实际只算一次。

## 9.2 从残差给出能量误差上界

对顶点 $z$ 的三角形簇 $\omega_z$，取 $v$ 在簇上的平均值作为内点系数 $m_z$，边界顶点的系数取零。记 $I_hv=\sum_z m_z\phi_z$，$\phi_z$ 为帽函数。这个局部平均可以作用在 $H^1$ 函数上，无需读取该函数在顶点的具体点值。对单元 $T$，令 $\omega_T$ 是其三个顶点簇之并；对内边 $E$，令 $\omega_E$ 是相邻两单元顶点簇的并，则有
$$
\|v-I_hv\|_T\le C h_T\|\nabla v\|_{\omega_T},\quad
\|\nabla(v-I_hv)\|_T\le C\|\nabla v\|_{\omega_T},\quad
\|v-I_hv\|_E\le C h_E^{1/2}\|\nabla v\|_{\omega_E}.
\tag{9.3}
$$
为说明这些常数的来源，先记 $v_T$ 为单元平均。单元 Poincaré 不等式和缩放后的迹不等式给 $\|v-v_T\|_T\le Ch_T\|\nabla v\|_T$ 与 $\|v-v_T\|_E\le Ch_E^{1/2}\|\nabla v\|_T$。共享一条边的两个单元平均值之差，乘 $\sqrt{|E|}$ 后可由两边的迹误差之和控制。形状正则使同一顶点簇中沿边相连的单元尺度可比，且三角形个数有上界；故沿有限条边比较平均值，得到 $|v_T-m_z|\le C\|\nabla v\|_{\omega_z}$。边界处可从一条零迹的外边开始，同一个迹估计控制首个单元平均到零的差。用 $\sum_{z\in T}\phi_z=1$ 和 $\|\phi_z\|_T\le C h_T$、$\|\nabla\phi_z\|_T\le C$，得前两项；再用迹不等式得第三项。局部平均构造的早期来源可参照 [Clément](https://www.numdam.org/item/M2AN_1975__9_2_77_0/)。

**定理 9.1（可靠性）。** 存在只依赖形状正则界的常数 $C_{\rm rel}$，使 $\|\nabla e\|_2\le C_{\rm rel}\eta_h$。

**证明。** Galerkin 正交性使 (9.2) 对 $I_he$ 的右侧为零，于是写 $v=e-I_he$，左侧仍为 $\|\nabla e\|_2^2$。用 (9.3) 分别给体项放进 $h_T$、边项放进 $h_E^{1/2}$，再对单元和边作 Cauchy–Schwarz。各个 $\omega_T,\omega_E$ 只有限重地覆盖区域，重数由最小角控制。最终右侧至多 $C\eta_h\|\nabla e\|_2$，当误差非零时除以它即可，误差为零则直接成立。

## 9.3 反向比较时，载荷的细微变化不能省掉

记单元平均载荷为 $f_T$、$\operatorname{osc}_T=h_T\|f-f_T\|_T$。这种载荷在单元内部的变化叫数据振荡；它不来自某一处梯度跳跃。令 $\operatorname{osc}_h^2=\sum_T\operatorname{osc}_T^2$。

**定理 9.2（效率）。** 对每个单元 $T$，记 $\omega(T)$ 为 $T$ 及共享边的邻居。存在只依赖形状正则界的 $C_{\rm eff}$，使
$$
\eta_T\le C_{\rm eff}\left(\|\nabla e\|_{\omega(T)}
+\left[\sum_{T'\subseteq\omega(T)}\operatorname{osc}_{T'}^2\right]^{1/2}\right).
\tag{9.4}
$$
特别地，$\eta_h\le C(\|\nabla e\|_2+\operatorname{osc}_h)$。

**证明。** 先用单元泡函数 $b_T=27\lambda_1\lambda_2\lambda_3$，三条边上为零；将 $v=b_T f_T$ 向外零延拓，代入 (9.2)。因为 $f_T$ 是常数，仿射缩放把 $\int_T f_Tv$ 从下方控制为 $c\|f_T\|_T^2$，而 $\|v\|_T\le C\|f_T\|_T$、$\|\nabla v\|_T\le Ch_T^{-1}\|f_T\|_T$。故由 (9.2) 得
$$
h_T\|f_T\|_T\le C(\|\nabla e\|_T+\operatorname{osc}_T).
$$
若 $f_T=0$ 本式也成立；再加上 $\operatorname{osc}_T$，就控制了 $h_T\|f\|_T$。

再取一条内边 $E$，在其两邻单元分别用 $b_E=4\lambda_i\lambda_j$，$i,j$ 是共享边的两个端点。这两个多项式在 $E$ 上的迹一致，在联合区域的其他边上为零；令 $v=b_EJ_E$ 并向外零延拓。因为 $J_E$ 在边上常数，$\int_E J_Ev\ge c\|J_E\|_E^2$。仿射缩放给 $\|v\|_{\omega}\le Ch_E^{1/2}\|J_E\|_E$、$\|\nabla v\|_{\omega}\le Ch_E^{-1/2}\|J_E\|_E$，这里 $\omega=T_+\cup T_-$。式 (9.2) 化为 $\int_E J_Ev=(f,v)_\omega-(\nabla e,\nabla v)_\omega$，故
$$
h_E^{1/2}\|J_E\|_E\le C(\|\nabla e\|_\omega+h_E\|f\|_\omega).
$$
形状正则使两邻单元的直径和 $h_E$ 可比，前面的单元估计控制最后一项。将对 $T$ 与各邻边的界代回 (9.1)，得到 (9.4)；求和时每个单元落入有界多个这样的邻域，故全局结论成立。

可靠性只要求载荷平方可积，不要求真解有二阶全局导数。效率中出现的振荡也帮助区分两种情形：是有限元解的梯度还没逼近好，还是载荷本身在目前单元的尺度上变化太快。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在单位方形的两块三角形中，取局部折线 $w=x$ 当 $y\le x$、$w=y$ 当 $y\ge x$。求跨对角线的外法向跳跃，并求该边的 $h_E\|J_E\|_E^2$。此题只检查内边，不对外边值作假设。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 对 $b_T=27\lambda_1\lambda_2\lambda_3$ 和边泡 $b_E=4\lambda_i\lambda_j$，求 $\int_T b_T/|T|$ 与 $\int_E b_E/|E|$，解释为什么它们能下界常数残差的泡函数配对。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 将单位方形中心连到四角，取零边值且 $f=1$。求唯一内点的有限元值、每条内边的跳跃以及 $\eta_h^2$。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 用练习 9.3 的中心帽函数代入 (9.2)，分别求体项和内边项，说明总 Galerkin 残差为零与各边跳跃不为零可以同时成立。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 若 $f\in H^1(\Omega)$，证明 $\operatorname{osc}_h\le C h_{\max}^2\|\nabla f\|_2$，其中 $h_{\max}=\max_T h_T$。指出不假设 $H^1$ 时证明的哪一步没有依据。

</div>
