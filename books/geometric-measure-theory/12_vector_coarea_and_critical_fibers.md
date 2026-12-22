# 第十二章　多个切片坐标与临界纤维的余面积公式

标量函数的一个值通常切出一张超曲面。如果同时规定温度和高度，这两条约束可能切出一条曲线。两个梯度长度的乘积不一定是正确的权重：若梯度几乎平行，第二条约束几乎没有贡献新的方向。本章要量的是这组梯度实际张出的体积，并用它把体积分拆成对较低维纤维的积分。

## 12.1 纤维的横向体积倍率

设 $U\subset\mathbb R^d$ 开，$f:U\to\mathbb R^k$ 为 $C^1$，且 $1\le k\le d$。令
$$
J_k f(x)=\sqrt{\det\bigl(Df(x)Df(x)^{\mathsf T}\bigr)}.
\tag{12.1}
$$
根号内是 $k$ 个行梯度的 Gram 行列式。这一定义给的是非负体积倍率，不是带方向的行列式。$k=1$ 时为 $|\nabla f|$；$k=d$ 时为 $|\det Df|$。由 Gram 矩阵的正定性判据，$J_k f>0$ 正好等价于 $Df$ 满秩。记满秩点集为 $R_f$，其余点集为 $C_f$。

**引理 12.1（两个局部倍率的比值）。** 在 $R_f$ 上的一点附近，重排坐标，把 $x$ 写成 $(x',x'')$，其中 $x'\in\mathbb R^{d-k}$，使 $Df=[B,A]$ 的末 $k$ 列 $A$ 可逆。用 $(y,t)=(x',f(x))$ 作新坐标，逆映射为 $\Psi(y,t)=(y,\phi(y,t))$。在任一个这样的局部图里，$t$ 固定的纤维图面积倍率满足
$$
\sqrt{\det\bigl(I_{d-k}+(D_y\phi)^{\mathsf T}D_y\phi\bigr)}
=J_k f(\Psi(y,t))\,|\det D\Psi(y,t)|.
\tag{12.2}
$$

**证明。** 新坐标的微分是分块下三角矩阵，块对角线为恒等与 $A$，逆函数定理适用，且 $|\det D\Psi|=|\det A|^{-1}$。在 $f(y,\phi(y,t))=t$ 中固定 $t$ 求导，得 $D_y\phi=-A^{-1} B$。记 $C=A^{-1}B$。矩形矩阵的恒等式 $\det(I+C^{\mathsf T}C)=\det(I+CC^{\mathsf T})$ 可对
$$
\begin{pmatrix} I & -C^{\mathsf T}\\ C & I\end{pmatrix}
$$
分别按两个对角块消元得到，而
$$
Df\,Df^{\mathsf T}=BB^{\mathsf T}+AA^{\mathsf T}
=A(I+CC^{\mathsf T})A^{\mathsf T}.
$$
将它取行列式再开方，得到式 (12.2)。当 $d=k$，纤维图在这个坐标邻域内至多一个点，面积倍率按空行列式为 $1$ 理解。

**推论 12.2（非临界部分的余面积公式）。** 记 $F_t=f^{-1}(t)$，用第八章的归一化 $\mathscr H^{d-k}$（$\mathscr H^0$ 为计数测度）。对任意非负 Borel 函数 $g$，
$$
\int_{R_f}g\,J_k f\,d\mathcal L^d
=\int_{\mathbb R^k}\int_{F_t\cap R_f}g\,d\mathscr H^{d-k}\,d\mathcal L^k(t).
\tag{12.3}
$$

**证明。** 先把 $g$ 限制在一张引理 12.1 的图内。体积换元的被积函数成为 $g(\Psi) J_k f(\Psi)|\det D\Psi|$，在图的像以外补零。Tonelli 允许先按 $y$ 积分；式 (12.2) 与第八章的图面积公式表明，内积分恰是纤维上的带权面积。$d=k$ 时同样成立，内积分就是空纤维的零或一个点的权重。局部表达也给 $t$ 的可测性。对 $R_f$ 选可数个这样的图，以第 $i$ 个图扣掉先前各图得到不交 Borel 片；对每片用局部式，再用可列可加性和单调收敛相加。

## 12.2 临界纤维的零面积不用 Sard 光滑性

**引理 12.3（临界部分几乎处处可以略去）。** 在上述 $C^1$ 假设下，对 $\mathcal L^k$ 几乎每个 $t$，都有 $\mathscr H^{d-k}(C_f\cap F_t)=0$。

**证明。** 固定紧集 $K\subset C_f$。用边长 $\delta$ 的闭立方网格覆盖 $U$ 中的 $K$，只取碰到 $K$ 的格子 $Q$；足够细时每个这样的 $Q$ 都含在 $U$ 中，一共有 $O_K(\delta^{-d})$ 个。选 $x_Q\in K\cap Q$。由于 $Df$ 在 $K$ 的一个紧邻域内一致连续，存在 $\eta_\delta\to0$（取 $\eta_\delta\le1$），使
$$
\big|f(x)-f(x_Q)-Df(x_Q)(x-x_Q)\big|
\le \eta_\delta\sqrt d\,\delta\qquad (x\in Q).
\tag{12.4}
$$
这是沿线段积分导数差得到的。$Df(x_Q)$ 的像含在某个 $(k-1)$ 维线性子空间中，由导数统一有界可知：在与该子空间适配的正交坐标里，$f(K\cap Q)$ 含在一个盒子中，前 $k-1$ 边长至多 $C\delta$，最后一边长至多 $2\sqrt d\,\eta_\delta\delta$。故其 $k$ 维测度 $\le C'\eta_\delta\delta^k$。当 $k=1$，这就是第九章的一维振幅估计。

只要 $t$ 不在 $f(K\cap Q)$，该格子就不用参加 $K\cap F_t$ 的覆盖。因此归一化 Hausdorff 尺度费用满足
$$
\mathscr H^{d-k}_{\sqrt d\,\delta}(K\cap F_t)
\le C''\,\delta^{d-k}\sum_Q \mathbf1_{f(K\cap Q)}(t).
\tag{12.5}
$$
当 $d=k$ 时，每个格子的尺度费用取 $1$，极限是计数测度。右边各像集紧，所以上界可测；它的积分至多为
$$
C'''\,\delta^{d-k}\delta^{-d}\eta_\delta\delta^k=C'''\eta_\delta.
$$
沿任意趋零格长取下极限，用 Fatou 得此下极限几乎处处为零。左边的尺度费用趋于 $\mathscr H^{d-k}(K\cap F_t)$，所以结论对 $K$ 成立。将相对闭集 $C_f$ 按有界且离 $U$ 外部保持正距离的紧集耗尽（若 $U=\mathbb R^d$，直接用闭球），例外值是可数个零测集的并，故结论成立。

**定理 12.4（向量值余面积公式，$C^1$ 版）。** 在上述条件下，对非负 Borel 函数 $g$，
$$
\int_U g(x)J_k f(x)\,d\mathcal L^d(x)
=\int_{\mathbb R^k}
  \left(\int_{F_t}g\,d\mathscr H^{d-k}\right)d\mathcal L^k(t).
\tag{12.6}
$$
左边在 $J_k f=0$ 时算零；右边的内积分 Lebesgue 可测，允许取无穷值。

**证明。** 左边在临界集不贡献；引理 12.3 给出右边对几乎每个 $t$ 也可删去临界部分。整个内积分因此与式 (12.3) 中的可测函数几乎处处相同，在完备的 Lebesgue 测度下可测，公式随即成立。注意我们要排除的是临界部分的纤维面积，不是要求所有临界值都零测；$d>k$ 时两件事不等同。本章只用欧氏 $C^1$ 图与覆盖；一般 Lipschitz 余面积公式见 [Federer 的原论文](https://doi.org/10.1090/S0002-9947-1959-0110078-1)。

**例题 12.5（两组不正交的线性坐标）。** 对 $f(x,y,z)=(x+2z,2y-z)$，两个行梯度的 Gram 矩阵为 $\begin{pmatrix}5&-2\\-2&5\end{pmatrix}$，故 $J_2 f=\sqrt{21}$，不是行长度乘积 $5$。用 $(f_1,f_2,z)$ 作为坐标时，逆体积倍率为 $1/2$。在固定输出下，纤维的方向向量按 $z$ 参数为 $(-2,1/2,1)$，长度倍率 $\sqrt{21}/2$，正符合式 (12.2)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 延续例题 12.5，取 $E=\{0<f_1<1,\ 0<f_2<1,\ 0<z<1\}$。分别从体积与纤维两侧算 $\int_E J_2 f\,d\mathcal L^3$，并求 $E$ 的体积。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 在开圆柱 $\{x^2+y^2<1,\ 0<z<H\}$（$H>0$）取 $f(x,y,z)=(x^2+y^2,z)$。求 $J_2 f$、临界集和几乎所有非空纤维的长度，并在两侧算出余面积公式的值。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 在 $(-1,1)^3$ 令 $f(x,y,z)=(x,\psi(y))$，其中 $\psi(y)=0$ 当 $y\le0$，而 $\psi(y)=\exp(-1/y)$ 当 $y>0$。找出临界值；对于 $|a|<1$，说明纤维 $f^{-1}(a,0)$ 的 $\mathscr H^1$ 测度为何无穷。它和余面积公式是否冲突？

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 设 $\Phi:V\to W$ 是开集之间的 $C^1$ 微分同胚，$V,W\subset\mathbb R^k$，$f(U)\subset V$。计算 $J_k(\Phi\circ f)$，并说明把式 (12.6) 对 $\Phi\circ f$ 应用后，怎样通过目标变量换元与对 $f$ 的公式对应。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 将平面认成 $\mathbb C$，令 $f(z)=z^2$ 定义在单位开盘。计算 $J_2f$、每个 $t$ 的原像数，并在 $d=k=2$ 时直接核对式 (12.6) 在 $g=1$ 的情形。

</div>
