# 第九十二章　Bergman 射影嵌入与两点核不变量

Bergman 核的对角线控制度量，而非对角的核值则同时包含两个点的信息。把每个点的所有基函数取值组成一个平方可和的向量，就得到一个由全纯函数决定的射影坐标。射影几何的标准度量在这种坐标中恰好拉回成 Bergman 度量；两点射影向量之间的夹角又给出另一个双全纯不变量。借此可以在不直接求最短路径的情形下比较两点，并且看清核在非对角处为零意味着什么。

## 92.1　平方可和的全纯坐标

设 $D\subset\mathbb C^n$ 有界，$e_0,e_1,\ldots$ 是 $A^2(D)$ 的一组归一基，其中取 $e_0=\operatorname{Vol}(D)^{-1/2}$（常数函数归一）。记 $\mathcal H=\ell^2$，定义
$$
        E(z)=(e_0(z),e_1(z),\ldots)\in\mathcal H,\qquad
        \|E(z)\|^2=K_D(z,z).
\tag{92.1}
$$
它不仅各坐标全纯，而且是取值于 Hilbert 空间的全纯映射。为验证这一点，取闭多圆盘 $P(a,r)$ 紧含于 $D$，$\sup_P K_D(z,z)^{1/2}\le M$。在有限坐标截断 $E_N$ 的 Taylor 展开中，利用 Cauchy 积分在有限维向量空间上的范数不等式，其多重指标 $\alpha$ 的系数向量范数不超过 $M/r^\alpha$，其中 $r^\alpha=\prod_{j=1}^n r_j^{\alpha_j}$。随 $N$ 增长，每一有限向量是同一列系数的截断，这个统一界说明完整系数向量属于 $\ell^2$，且具有相同范数上界。因此在半径分量严格缩小的多圆盘上，Taylor 级数按 Hilbert 范数绝对、局部一致收敛；其每个标量坐标就是相应 $e_j$ 的 Taylor 级数，故和为 $E$。

考虑射影空间 $\mathbb P(\mathcal H)$，即非零向量按非零复数伸缩所得等价类。定义
$$
                        \iota_D(z)=[E(z)].
\tag{92.2}
$$
因为 $e_0$ 为非零常数，所有像都位于第零坐标非零的一个仿射图中，其余坐标为序列 $(e_j/e_0)_{j\ge1}$，因此映射全纯。换一组归一基只让 $E$ 经过一个固定的酉变换，所以此射影映射的定义只差一个射影酉变换。

## 92.2　嵌入和 Fubini–Study 度量的拉回

射影 Hilbert 空间在仿射图 $[1:w]$ 上的 Fubini–Study Hermitian 度量由势 $\log(1+\|w\|^2)$ 的复 Hessian 给出。更一般地，若一个全纯局部提升 $X$ 处处非零，射影映射的度量拉回由 $\log\|X\|^2$ 的复 Hessian 给出。这个表达不依赖提升：用一个局部非零全纯函数 $\lambda$ 乘 $X$，势只增加 pluriharmonic 函数 $\log|\lambda|^2$。正定性可直接计算成沿方向 $\dot X$ 的表达
$$
                 \frac{\|X\|^2\|\dot X\|^2-
                             |\langle\dot X,X\rangle|^2}{\|X\|^4};
$$
只有 $\dot X$ 与 $X$ 成比例时为零，恰是射影零方向。

由 (92.1)，把这一度量经 (92.2) 拉回所得到的势是 $\log K_D(z,z)$，即第十三章的 Bergman 度量。正定性意味着 $\iota_D$ 的微分单射。

还可直接证明它是拓扑嵌入（不是说像必须是闭集）。任取 $h\in A^2(D)$，写成基展开 $h=\sum_j a_j e_j$。则向量 $E(z)$ 与连续线性泛函 $X\mapsto\sum_j a_j X_j$ 配对所得就是 $h(z)$。对 $h(z)=z_k$，这些函数在有界域平方可积，所以在第零坐标非零的射影图中，对 $E/e_0$ 使用连续线性泛函后再乘常数 $e_0$，精确恢复所有原坐标 $z_k$。这给出 $\iota_D$ 在其像上的连续逆，也证明点的单射性。

## 92.3　两点间的归一化核与 diastasis

定义
$$
       Q_D(z,w)=\frac{|K_D(z,w)|^2}{K_D(z,z)K_D(w,w)},\qquad
       \mathscr D_D(z,w)=-\log Q_D(z,w).
\tag{92.3}
$$
约定当核在 $(z,w)$ 处为零时 $\mathscr D_D=+\infty$。由 (92.1) 及核的基展开，$Q_D$ 是两个归一化射影向量内积模长的平方；Cauchy–Schwarz 给 $0\le Q_D\le1$，且 $Q_D=1$ 当且仅当两个向量成比例。由射影嵌入，这是 $z=w$ 的充要条件。于是 $\mathscr D_D$ 非负、对称且只在相同点时为零。核变换式 (13.1) 显示分子中两个 Jacobian 模平方恰与分母抵消，所以两者都是双全纯不变量。

在核非零的邻域内，对数可以展开成
$$
 \mathscr D_D(z,w)=\log K_D(z,z)+\log K_D(w,w)
                       -\log K_D(z,w)-\log K_D(w,z),
\tag{92.4}
$$
最后两项须取局部互相共轭的全纯-反全纯对数，以使和为实数。这是相应核度量的 Calabi diastasis（二点势函数）。固定 $w$ 并在 $w$ 的邻域内考察 $z$ 时，后两项的复混合导都为零，因此 $\mathscr D_D(\cdot,w)$ 的复 Hessian 就是 Bergman 度量矩阵；它在 $z=w$ 时为零，且一阶导亦为零（可由非负且在该点达最小值推出）。它一般不是路径距离，也没有自动获得三角不等式。

对单位球，代入第十二章核公式，得到
$$
     Q_{\mathbb B^n}(z,w)=
         \left(\frac{(1-\|z\|^2)(1-\|w\|^2)}
                         {|1-\langle z,w\rangle|^2}\right)^{n+1}.
$$
利用 (77.1) 的球自同构 $\Phi_w$，括号中的量正是 $1-\|\Phi_w(z)\|^2$。因此若球的 Kobayashi 距离为 $k(z,w)=\operatorname{arctanh}\|\Phi_w(z)\|$，有
$$
             \mathscr D_{\mathbb B^n}(z,w)
               =-(n+1)\log(1-\|\Phi_w(z)\|^2)
               =2(n+1)\log\cosh k(z,w).
\tag{92.5}
$$
多圆盘的核为各圆盘核之积，diastasis 是各坐标的 diastasis 之和，而 Kobayashi 距离是各坐标距离的最大值；这表现出同一种几何量组合方式的不同。

## 习题

<div data-mb-exercise="ch92-ex01">

**练习 92.1。** 确定单位圆盘的全纯 Hilbert 向量 $E(z)$ 和第零坐标非零的仿射图表达，并求拉回复 Hessian 于原点的值。

</div>

<div data-mb-exercise="ch92-ex02">

**练习 92.2。** 不使用射影几何语言，证明：归一化核 $Q_D(z,w)=1$ 当且仅当 $z=w$。必须说明常数函数和线性函数在证明中的作用。

</div>

<div data-mb-exercise="ch92-ex03">

**练习 92.3。** 对多圆盘 $\Delta^n$，用各坐标的圆盘自同构写出 $\mathscr D(z,w)$ 的显式公式，并在 $z=0$、$w=(r,\ldots,r)$（$0<r<1$）时计算它。

</div>

<div data-mb-exercise="ch92-ex04">

**练习 92.4。** 利用 (92.5)，证明即使在单位圆盘上，$\mathscr D$ 也不满足距离的三角不等式。可构造依次位于同一实径向测地线上的三个点。

</div>

<div data-mb-exercise="ch92-ex05">

**练习 92.5。** 设 $D_1,D_2$ 为有界域。用积域核等式证明 $\mathscr D_{D_1\times D_2}$ 是两个因子的 diastasis 之和，并说明当其中一个因子的核为零时怎样理解公式。

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
