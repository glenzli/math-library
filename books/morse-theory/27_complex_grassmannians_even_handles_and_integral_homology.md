# 第二十七章　复 Grassmann 流形的偶数维核心盘与整数同调

在复射影平面 $\mathbb CP^2$ 中，一条复直线从第二根坐标轴朝第一根坐标轴倾斜时，局部参数是一个复数。算二阶下降方向，实部和虚部各算一个。这个简单的倍数有一个整体后果：扫过复 Grassmann 流形时，新加的核心盘都在偶数维，不能沿同调连接同态消去低一维的旧类。临界点计数由此给出整数同调，而不只是欧拉示性数。

## 27.1 一个复混合参数给出两个实方向

设 $\operatorname{Gr}_{\mathbb C}(k,n)$ 为 $\mathbb C^n$ 中的 $k$ 维复线性子空间流形，$0\le k\le n$，使用标准 Hermitian 内积。仍以正交投影 $P_E$ 识别子空间。满足 $P=P^*=P^2$、$\operatorname{tr}P=k$ 的矩阵组成闭有界集，故流形紧；其中星号表示共轭转置。每个子空间附近用复线性映射 $X:E\to E^\perp$ 的图作为局部坐标，坐标变换由分块复线性映射和可逆矩阵求逆给出，图坐标是开域，没有边界。实维数为 $2k(n-k)$。

取 Hermitian 算子 $A$，并令 $f(E)=\operatorname{tr}(P_EA)$。它是实值，因为取共轭后得到 $\operatorname{tr}(AP_E)$，再由迹循环性知其等于原迹。用图基 $\binom{I}{X}$ 计算正交投影，将 $A$ 在 $E\oplus E^\perp$ 上写为
$\begin{pmatrix}A_0&C^*\\ C&A_1\end{pmatrix}$，可得
$$
f(\operatorname{graph}X)
=\operatorname{tr}\!\left[(I+X^*X)^{-1}
       (A_0+C^*X+X^*C+X^*A_1X)\right].
\tag{27.1}
$$
对实参数沿 $tY$ 求导，得到 $(df)_E(Y)=2\operatorname{Re}\operatorname{tr}(C^*Y)$。特别地，取 $Y=C$ 即知 $E$ 临界当且仅当 $C=0$，也就是 $E$ 被 $A$ 保持。

现在取互异的递增谱 $\lambda_1<\cdots<\lambda_n$，对应正交归一的本征轴 $e_1,\ldots,e_n$。用[第二十六章](26_repeated_grassmann_spectra_and_morse_bott_indices.md)的谱投影多项式，临界点恰是 $E_I=\operatorname{span}_{\mathbb C}(e_i:i\in I)$，其中 $I=\{i_1<\cdots<i_k\}$。在这里（27.1）的二次项是
$$
\sum_{i\in I,\ j\notin I}(\lambda_j-\lambda_i)|X_{ji}|^2.
$$
每个复数 $X_{ji}$ 的模平方是两个实坐标的平方和。既然 $\lambda_j-\lambda_i$ 不为零，$f$ 是 Morse 函数，实 Morse 指标为
$$
\operatorname{ind}_{\mathbb R}(E_I)=2\sum_{\ell=1}^k(i_\ell-\ell).
\tag{27.2}
$$
具体地，$\mathbb CP^2=\operatorname{Gr}_{\mathbb C}(1,3)$ 的三个指标依次是 $0,2,4$；在实射影平面的同类构造中，相应指标是 $0,1,2$。能否消去同调类，取决于这里的实指标。不能把复自由度一个接一个地当作奇数维核心盘。

## 27.2 偶数维附盘为什么留下整系数自由生成元

用 $H_m(-;\mathbb Z)$ 表示整数系数奇异同调，负次数同调取零。取 $\lambda_i=2^{i-1}$，保证不同的 $I$ 给出不同临界值。事实上，若两个指标集不同，取最大的差异下标 $j$，它的贡献 $2^{j-1}$ 大于全部较小下标贡献之和 $2^{j-1}-1$，总和不可能相等。

**引理 27.1（偶维附盘计数）。** 设 $M$ 是紧致无边界光滑流形，$f:M\to\mathbb R$ 是临界值彼此不同的 Morse 函数，且各临界点指标均为偶数。则 $H_m(M;\mathbb Z)$ 在奇数 $m$ 时为零，在偶数 $m$ 时是自由阿贝尔群，秩恰为指标等于 $m$ 的临界点数。

**证明。** 从最低值以下的空次水平集出发，按高度依次跨越临界点。[第六章](06_critical_bands_and_relative_homology.md)的强变形收缩与系数选择无关：正则带不改变同调，窄临界带的一对次水平集 $(X_+,X_-)$ 则收缩为旧空间附加一个指标维数 $d$ 的核心盘。若 $d>0$，相对同调可用附盘对 $(D^d,\partial D^d)$ 计算，其整数系数只有 $H_d(X_+,X_-;\mathbb Z)\cong\mathbb Z$ 非零。若 $d=0$，附加一个孤立点，也给出同样的相对同调结论；这包括从空集出发的第一步。

归纳假设旧空间的奇数维同调为零、偶数维同调自由。奇数维相对同调为零，长正合列使新空间的奇数维同调也为零。对偶数维 $m\ne d$，其相对同调及上一位 $m+1$ 的相对同调都为零，所以 $H_m(X_-;\mathbb Z)\to H_m(X_+;\mathbb Z)$ 为同构。在 $m=d$ 处得到
$$
0\longrightarrow H_d(X_-;\mathbb Z)\longrightarrow H_d(X_+;\mathbb Z)
\longrightarrow \mathbb Z\longrightarrow 0.
\tag{27.3}
$$
右方为自由循环群，取任意一个映到 $1$ 的同调类，允许将该短正合列分裂。这一步恰加一个整系数自由生成元。超过最大临界值后次水平集就是 $M$，归纳完成。

因此即使某个指标为 $4$ 的点先于某个指标为 $2$ 的点出现，结论也不需要调整。论证只用相对同调的次数，不要求把临界值按指标排序，也不声称可以从中读出同调生成元的自然选取。

**定理 27.2（复 Grassmann 的整数同调）。** 对 $0\le k\le n$，$\operatorname{Gr}_{\mathbb C}(k,n)$ 的整数同调无挠，奇数维同调为零。设 $b_j=\operatorname{rank}H_j(\operatorname{Gr}_{\mathbb C}(k,n);\mathbb Z)$，以 $t$ 的次数记录实同调维数，则
$$
\sum_{j\ge0}b_jt^j
  =G_{n,k}(t^2)
  =\prod_{\ell=1}^k\frac{1-t^{2(n-k+\ell)}}{1-t^{2\ell}},
\tag{27.4}
$$
其中 $G_{n,k}(z)$ 是[第二十五章](25_grassmannian_linear_gradient_flow_and_echelon_cells.md)的指标生成多项式，最右端按多项式理解。

**证明。** 将上述选谱及（27.2）代入引理 27.1 后，按 $I$ 求和便得到 $G_{n,k}(t^2)$。积式来自第二十五章中按是否选中最后一个下标作的多项式递推，不依赖同调计算。$k=0$ 或 $k=n$ 时只有一个临界点，其指标为零，和单点同调一致。

例如 $\operatorname{Gr}_{\mathbb C}(2,4)$ 在六个指标集 $(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)$ 上的实指标依次为 $0,2,4,4,6,8$。所以第四维同调有两个独立的整系数生成元，其他偶数维 $0,2,6,8$ 各有一个，其余次数为零。式（27.4）描述的是分次阿贝尔群的数据；若问两个二次上同调类的杯积是什么，还需另行计算乘法。

## 27.3 把一组偶指标按重谱分支归类

可以用重谱分块组织刚算出的同调秩。先把 Hermitian 算子的谱合并为严格递增的块特征值 $\mu_a$，每块维数 $d_a$。和实情形一样，临界分支是 $\prod_a\operatorname{Gr}_{\mathbb C}(r_a,d_a)$，因为谱投影多项式仍使临界子空间按块分解；分块图坐标中允许非零的只有同块映射。法向负指标是 $2\lambda^-(\mathbf r)$，这里的 $\lambda^-(\mathbf r)=\sum_{b<a}r_a(d_b-r_b)$ 与（26.3）的整数相同，但每个复块参数仍须乘二。

**命题 27.3（分块计数恒等式）。** 若 $d_1,\ldots,d_s$ 是正整数且 $\sum_a d_a=n$，则
$$
G_{n,k}(t^2)=
\sum_{\substack{0\le r_a\le d_a\\ \sum_a r_a=k}}
t^{2\sum_{b<a}r_a(d_b-r_b)}\prod_{a=1}^s G_{d_a,r_a}(t^2).
\tag{27.5}
$$

**证明。** 把递增序列 $1,\ldots,n$ 分成相继的编号块，按 $I$ 在各块中选了多少个下标来分组。实指标的一半数的是「较大的已选下标、较小的未选下标」组成的对。两下标分属块 $a$ 和 $b<a$ 时，第一位有 $r_a$ 种、第二位有 $d_b-r_b$ 种，所以跨块贡献固定；剩下的同块对可独立选择，其生成多项式乘积就是右端的乘积部分。全部下标集恰被分入其中一组，故等式成立。

例如在四维复空间取两个二维块，$k=2$。维数向量 $(2,0)$、$(1,1)$、$(0,2)$ 的跨块负指标分别是 $0,2,8$；中项的两个因子都是 $1+t^2$。所以同一多项式又可读成
$$
1+t^2(1+t^2)^2+t^8=1+t^2+2t^4+t^6+t^8.
$$
两种数法分别按单个临界点、按扰动前的临界分支排列同一批指数项；这个等式的证明不要求预先知道任一 Morse–Bott 谱序列的微分。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1.** 在 $\mathbb CP^2$ 中取 $A=\operatorname{diag}(0,1,4)$。在第二根本征轴附近写出 $f$ 的精确图坐标式，求出该处的实指标，并列出三个临界值。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2.** 在 $\operatorname{Gr}_{\mathbb C}(2,5)$ 中逐一统计十个坐标平面的实 Morse 指标，并写出所有非零的整数同调群。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3.** 令 $A=\operatorname{diag}(1,2,3,4)$ 作用于 $\operatorname{Gr}_{\mathbb C}(2,4)$。找出两个等高的临界点，说明它们是否退化，并用附盘对的相对同调计算过该临界值的一步，不另改谱。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4.** 把 $\operatorname{Gr}_{\mathbb C}(2,5)$ 的编号按 $(3,2)$ 分块。算出每个 $\mathbf r$ 在（27.5）中贡献的移位多项式，并将其和与习题 27.2 核对。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5.** 对复 Grassmann 流形的指标集 $I$，令 $I'=\{n+1-i:i\in I\}$。证明相应两点的实指标之和为 $2k(n-k)$，并从（27.4）说明 $b_{2k(n-k)-j}=b_j$。这项计算是否已经给出了一个自然的同调类配对？

</div>
