# 第一百九十三章　uniform Roe 代数的核性与自由群缩减代数的正合性

性质 A 的局部向量核已经能够近似有限传播算子的恒等映射，但尚不是有限维完全正分解。本章将每个局部向量的坐标看成一个以该坐标点为中心的局部矩阵块，证明 Gram 核的 Schur 乘子恰可以通过所有这些有限矩阵块的有界乘积来因子分解。由于有界几何使矩阵块大小受到统一控制，该乘积代数上的有限集合又能通过有限个代表块进行完全正近似。因此得到 uniform Roe 代数的核性。再利用自由群缩减群代数自然嵌入该核代数，以及最小张量积的理想交论证，证明自由群缩减代数具有正合性，但它本身不是核代数。

## 193.1　局部矩阵块乘积及压缩映射

设 $X$ 为可数一致离散有界几何空间，$\xi_x\in\ell^2(X)$ 为单位向量且 $\operatorname{supp}\xi_x\subset B(x,S)$，其中 $S$ 与 $x$ 无关。记局部 Hilbert 空间
$$
H_z=\ell^2(B(z,S)),\qquad
\mathcal B_S=\prod_{z\in X}^{\ell^\infty} B(H_z).
$$
有界几何给 $1\le\dim H_z\le D_S$；乘积表示为所有算子范数一致有界的块族，逐块运算、上确界范数及共同单位。

令 $Q_z:\ell^2(X)\to H_z$ 为坐标限制（其伴随是自然嵌入）。定义
$$
\alpha(A)=(Q_z A Q_z^*)_{z\in X}.
$$
每个坐标是等距嵌入的压缩，给含幺完全正收缩；整个乘积上正性按坐标判断，在每个矩阵阶仍成立，因此 $\alpha:B(\ell^2(X))\to \mathcal B_S$ 为含幺完全正映射。

在 Hilbert 直和 $\mathcal H=\bigoplus_{z\in X}H_z$ 上，让 $\pi((B_z))$ 为分块直和表示。定义
$$
V\delta_x=\bigoplus_{z\in X}\xi_x(z)\delta_x^{(z)},
$$
其中 $\delta_x^{(z)}$ 是 $H_z$ 中的坐标向量；若 $x\notin B(z,S)$，该分量直接视为零。此时 $\xi_x(z)$ 本来也为零，因为度量对称且支撑在 $B(x,S)$。不同 $x$ 的直和向量正交，每个范数为一，所以 $V$ 延拓为等距映射。令
$$
\beta((B_z))=V^*\pi((B_z))V.
$$
这是含幺完全正压缩映射。

**定理 193.1（局部矩阵因子分解）。** 对 Gram 核 $K(x,y)=\langle\xi_x,\xi_y\rangle$，有 $\beta\alpha=M_K$，且 $\beta$ 的全部输出传播至多 $2S$，所以
$$
C_u^*(X)\xrightarrow{\ \alpha\ }\mathcal B_S
\xrightarrow{\ \beta\ } C_u^*(X)
\tag{193.1}
$$
为两条含幺完全正映射。

**证明。** 使用内积第二变量线性约定，计算
$$
\langle\delta_x,\beta((B_z))\delta_y\rangle
=\sum_{\substack{z\\x,y\in B(z,S)}}\overline{\xi_x(z)}\xi_y(z)
\langle\delta_x^{(z)},B_z\delta_y^{(z)}\rangle.
$$
每项涉及的 $z$ 必同时距 $x,y$ 不超过 $S$；若 $d(x,y)>2S$，则不存在这样的 $z$，故矩阵项为零。这证明传播界，结合 $\beta$ 为有界算子映射，得其输出在 uniform Roe 代数。若 $B_z=Q_z A Q_z^*$，则只要 $x,y$ 在局部块中，矩阵项恰为 $A_{x,y}$。于是上式变成 $\langle\xi_x,\xi_y\rangle A_{x,y}=K(x,y)A_{x,y}$，与 Schur 公式一致。最后 $\alpha$ 可限制在 uniform Roe 代数，保留含幺完全正性，证毕。

这一分解没有要求从局部块中重建整个原算子，而是准确重建由性质 A 向量给出的局部 Schur 乘子。

## 193.2　统一大小矩阵块乘积的有限维逼近

**命题 193.2（有界矩阵阶数乘积的核性）。** 若 $1\le k_z\le D<\infty$，则
$$
\mathcal B=\prod_z^{\ell^\infty}M_{k_z}(\mathbb C)
$$
满足含幺完全正矩阵逼近性质，因而为核 $C^*$ 代数。

**证明。** 给定有限集合 $b^{(1)},\ldots,b^{(m)}\in\mathcal B$、误差 $\varepsilon>0$。先将指标 $z$ 按相同 $k_z=k$ 分组，至多 $D$ 组。对固定非空组 $k$，考虑全部有限矩阵元组
$$
(b_z^{(1)},\ldots,b_z^{(m)})\in M_k(\mathbb C)^m.
$$
该集合在有限维空间中有界（使用乘积最大算子范数），因而全有界。选有限个实际元组作 $\varepsilon$-网，例如先取足够精细的有限覆盖，再从各非空覆盖集合选一个实际元组作代表。对每个指标 $z$，指定一个同组代表 $z_j$ 使
$$
\max_{1\le l\le m}\|b_z^{(l)}-b_{z_j}^{(l)}\|<\varepsilon.
$$
所有组一共只需有限多个代表。

令 $E=\bigoplus_j M_{k_{z_j}}(\mathbb C)$ 为代表块有限直和。映射 $u:\mathcal B\to E$ 取这些代表坐标，映射 $v:E\to\mathcal B$ 在每个原指标位置复制被指定的代表块。由于每个复制块与原位置阶数一致，两映射皆为含幺星同态，因而含幺完全正。按构造 $\|v u(b^{(l)})-b^{(l)}\|<\varepsilon$（若需要严格统一不等式，可先以 $\varepsilon/2$ 作网）。

最后 $E$ 可放入 $M_K$ 的分块对角子代数，其中 $K=\sum_j k_{z_j}$；分块对角嵌入为含幺星同态，投影回各对角块的压缩为含幺完全正，且其复合在 $E$ 上为恒等。故将有限直和分解再插入此对映射，即得到通过单个全矩阵代数的完全正含幺逼近。由第 49 章定理 49.3，此性质推出核性。证毕。

矩阵阶数的统一上界至关重要：上述有限网的存在依赖把所有同尺寸块放进固定有限维矩阵空间，不能直接用于阶数无界的矩阵块乘积。

## 193.3　性质 A 推出 uniform Roe 核性

**定理 193.3（有界几何性质 A 空间的 uniform Roe 代数）。** 若 $X$ 具有有界几何及性质 A，则 $C_u^*(X)$ 为核 $C^*$ 代数。

**证明。** 记 $\mathcal C=C_u^*(X)$。给任意有限集 $\mathcal F\subset\mathcal C$ 及 $\varepsilon>0$。定理 192.6 提供局部向量族形成的 Schur 乘子 $M_K$，使
$$
\|M_K(x)-x\|<\varepsilon/2\quad(x\in\mathcal F).
$$
定理 193.1 将其精确因子分解为 $\beta\alpha$，中间代数 $\mathcal B_S$ 的各矩阵阶数不超过 $D_S$。对中间代数中有限集合 $\alpha(\mathcal F)$ 应用命题 193.2，可取某 $k$ 及含幺完全正映射 $u:\mathcal B_S\to M_k$、$v:M_k\to\mathcal B_S$，使
$$
\|v u\alpha(x)-\alpha(x)\|<\varepsilon/2\quad(x\in\mathcal F).
$$
因此复合 $\mathcal C\xrightarrow{u\alpha}M_k\xrightarrow{\beta v}\mathcal C$ 为含幺完全正矩阵逼近，并因 $\beta$ 收缩而满足
$$
\|\beta v u\alpha(x)-x\|
\le\|v u\alpha(x)-\alpha(x)\|+\|\beta\alpha(x)-x\|<\varepsilon.
$$
由定理 49.3 得核性。证毕。

此处逼近可在任意有限算子集合及误差下完成，正是核性所需的统一局部有限维逼近，而不仅是将每个算子单独近似为有限传播算子。

## 193.4　正合性从核代数传递到含幺子代数

使用第 50 章的正合性定义：含幺 $C^*$ 代数 $A$ 为正合的，若对任意含幺 $D$ 和闭双侧理想 $I\lhd D$，商映射 $q:D\to D/I$ 给出最小张量积上的核等式
$$
\ker(\operatorname{id}_A\otimes q)=A\otimes_{\min} I .
$$
这里右边表示代数理想张量的最小范数闭包。若采用还允许非幺 $D$ 的通常定义，则通过对 $D$ 加单位即可推出相同结论：将 $I$ 视为单位化中的理想，由最小张量的包含等距性限制回 $A\otimes_{\min}D$。

**定理 193.4（含幺子代数的正合性继承）。** 若 $A\subseteq B$ 是含幺 $C^*$ 子代数，且 $B$ 正合，则 $A$ 正合。

**证明。** 固定 $D,I,q$ 如上。最小张量积对 $C^*$ 子代数的包含是等距的（选忠实空间表示并限制到子代数）；于是可将 $A\otimes_{\min}D$ 与 $A\otimes_{\min}(D/I)$ 分别识别为对应 $B$ 张量积中的闭子代数。对任意
$$
x\in\ker(\operatorname{id}_A\otimes q)\subset A\otimes_{\min}D,
$$
包含到 $B\otimes_{\min}D$ 后仍在 $\operatorname{id}_B\otimes q$ 的核，故因 $B$ 正合有 $x\in B\otimes_{\min}I$。取 $I$ 的收缩逼近单位 $(e_\lambda)$，则
$$
x(1_B\otimes e_\lambda)\longrightarrow x
\quad\text{于 }B\otimes_{\min}D.
$$
证明这一收敛只需在 $B\odot I$ 的有限和上观察每项 $i e_\lambda\to i$，再以收缩性推广至闭包。另一方面，因为 $x\in A\otimes_{\min}D$ 且 $1_B=1_A$，对每个 $\lambda$，$x(1_A\otimes e_\lambda)$ 属于 $A\otimes_{\min}I$（在代数张量有限和上右乘显然进入理想，连续性推广到闭包）。后者在 $A\otimes_{\min}D$ 中闭，且包含等距，故范数极限 $x$ 也在其中。因此核包含于 $A\otimes_{\min}I$。反向包含来自 $q(I)=0$。商映射在张量上满射由代数张量稠密及星同态像闭得，故正合性成立。证毕。

核性本身则并不能仿照这个论证从代数直接传给任意子代数：最大张量积的包含不保证等距，所以核性的继承至少不能由同一种最小张量交论证推出。

## 193.5　自由群缩减群代数的正合但非核

**定理 193.5（自由群缩减代数的正合性）。** 对有限秩自由群 $F_r$（$r\ge2$），其缩减群代数 $C_r^*(F_r)$ 为正合且非核的 $C^*$ 代数。

**证明。** 取第 186 章的左 Cayley 树 $X$。树的度数为有限常数 $2r$，具固定无穷射线，故有界几何，定理 192.3 给性质 A，进而定理 193.3 给 $C_u^*(X)$ 的核性。第 50 章推论 50.2 表明核 $C^*$ 代数必正合，所以 $C_u^*(X)$ 正合。

对任意群字 $g$，左正则群酉元 $\lambda_g$ 的非零矩阵项位于 $(p,q)$ 满足 $p=gq$ 处。在此左 Cayley 度量中 $d(p,q)=|p q^{-1}|=|g|$，故 $\lambda_g$ 为有限传播算子。因而所有群多项式属于 uniform Roe 代数，其算子范数闭包 $C_r^*(F_r)$ 也是该代数的含幺子代数。由定理 193.4，缩减群代数正合。另一方面，第 177 章利用自由群不可和性证明了 $C_r^*(F_r)$ 非核，所以得到两者并存。证毕。

由此可以具体看到，正合性严格弱于核性，并非只是抽象定义上的区分。自由群还在第 191 章具有 CMAP；这些逼近、张量以及群可和条件之间，需要分别证明其关联与差异，不能仅凭某一种近似构造就自动推得其余性质。

## 习题

[查看本章题解](SOLUTIONS.md#第一百九十三章)

<div data-mb-exercise="ch193-ex01">

**练习 193.1（零半径块分解）。** 若 $X$ 为图度量空间，取 $\xi_x=\delta_x$，即 $S=0$。求局部矩阵块乘积 $\mathcal B_0$，写出 $\alpha(A)$ 和 $\beta(\alpha(A))$ 的具体内容。

</div>

<div data-mb-exercise="ch193-ex02">

**练习 193.2（传播范围检验）。** 在 $F_2$ 的 Cayley 树中，若 $S=2$，求局部块阶数的统一上界及 $\beta$ 的输出传播上界。说明距离五的两个顶点间的任意输出矩阵项为何为零。

</div>

<div data-mb-exercise="ch193-ex03">

**练习 193.3（有限代表块逼近）。** 设 $\mathcal B=\ell^\infty(\mathbb N,M_2)$，元素列 $b_n=\begin{pmatrix}1/n&0\\0&(-1)^n\end{pmatrix}$。给出由有限个代表坐标构造的含幺星同态 $u,v$，使 $\|vu(b)-b\|<1/10$，并说明逼近空间为有限维。

</div>

<div data-mb-exercise="ch193-ex04">

**练习 193.4（理想交的具体公式）。** 设 $A\subseteq B$ 如定理 193.4，证明在 $B\otimes_{\min}D$ 内
$$
(A\otimes_{\min}D)\cap(B\otimes_{\min}I)=A\otimes_{\min}I,
$$
且这一等式本身不需要预先知道 $B$ 正合。

</div>

<div data-mb-exercise="ch193-ex05">

**练习 193.5（左右 Cayley 度量约定）。** 在左 Cayley 度量中证明 $\lambda_g$ 的传播恰为 $|g|$。若改用第 180 章右 Cayley 度量 $d_R(p,q)=|p^{-1}q|$，为什么不能以同样公式断定左正则酉元有传播 $|g|$？在 $F_2$ 中给出一个传播无界的例子。

</div>
