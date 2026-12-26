# 第四十六章　只规定一部分观测量，怎样把完全正映射延拓出去

单位和几个自伴观测量的线性张成不一定对乘法封闭，但其中的矩阵正性依然可以完整测试。若只在这一部分上规定了观测量的像，是否能在不破坏所有矩阵级正性的前提下补齐其余元素？本章先把有限维输出的完全正性改写为一个标量泛函的正性，再借有限维压缩处理任意 Hilbert 空间值域。

## 46.1　算子系统的矩阵正序

**定义 46.1（算子系统）。** 设 $\mathcal A$ 是非零含幺 $C^*$ 代数。包含 $1$、对伴随封闭的范数闭复线性子空间 $\mathcal S\subseteq\mathcal A$ 称为算子系统。它不要求对乘法封闭。对每个 $n\ge1$，$M_n(\mathcal S)_+$ 取 $M_n(\mathcal S)$ 与 $M_n(\mathcal A)_+$ 的交；线性映射 $\Phi:\mathcal S\to\mathcal B(H)$ 称完全正，若每个逐块映射 $\Phi^{(n)}$ 都保持这个正序。若它还保持单位，简称为含幺完全正映射。

这样的正序仍提供精确的范数检验。若 $x=x^*\in\mathcal S$，则 $\|x\|1\pm x$ 都在 $\mathcal S$ 中且为正，尽管 $x$ 的正部或负部不必各自属于 $\mathcal S$。

**引理 46.2（标量正泛函怎样延拓）。** 一个在 $\mathcal S_+$ 上取非负实数的复线性泛函 $f$ 有范数 $\|f\|=f(1)$，并可等范地延拓成 $\mathcal A$ 上的正泛函。

**证明。** 对自伴 $x$，用 $\|x\|1\pm x\ge0$ 得 $f(x)$ 为实且 $|f(x)|\le f(1)\|x\|$。于是对任意 $y\in\mathcal S$ 有 $f(y^*)=\overline{f(y)}$，这是将 $y$ 拆成自伴实部和虚部的结果。以合适的单位复数 $\lambda$ 使 $f(\lambda y)=|f(y)|$，则
$$
|f(y)|=f\bigl((\lambda y+\bar\lambda y^*)/2\bigr)
      \le f(1)\|y\|.
$$
对 $y=1$ 取到上界。用复 Hahn–Banach 定理将 $f$ 等范延拓成 $\widetilde f$；若 $f(1)=0$，零延拓即可。否则 $\widetilde f/f(1)$ 的单位值和范数都为一，由[第三十七章](37_abstract_cstar_positivity_and_gelfand_naimark.md)命题 37.5 可知它为态，因此延拓为正。复 Hahn–Banach 的此处用法也可用该命题证明中的实部延拓来得到。

## 46.2　有限维输出只有一次关键正性测试

**命题 46.3（标量泛函检验）。** 设 $\Phi:\mathcal S\to M_d(\mathbb C)$ 为复线性映射、$d\ge1$，标准基为 $e_1,\ldots,e_d$。在算子系统 $M_d(\mathcal S)\subset M_d(\mathcal A)$ 上定义
$$
f_\Phi([s_{ij}])=\sum_{i,j=1}^d\langle e_i,\Phi(s_{ij})e_j\rangle.
\tag{46.1}
$$
则 $\Phi$ 完全正，当且仅当 $f_\Phi$ 为正。特别地，只需 $\Phi^{(d)}$ 保正就能推出完全正性。

**证明。** 若 $\Phi^{(d)}$ 保正，在 $\Phi^{(d)}([s_{ij}])$ 上取向量 $(e_1,\ldots,e_d)$ 的二次型，恰得到 (46.1)，所以 $f_\Phi$ 为正。反过来，任取 $n\ge1$、$X=[s_{ij}]\in M_n(\mathcal S)_+$ 与向量 $\xi=(\xi_1,\ldots,\xi_n)\in(\mathbb C^d)^n$。以标量矩阵 $C\in M_{n,d}(\mathbb C)$ 记录各 $\xi_i$，即 $\xi_i=\sum_k C_{ik}e_k$。$C^*XC\in M_d(\mathcal S)_+$：其各项是 $s_{ij}$ 的标量线性组合，正性由夹乘保持；运算时可将标量矩阵乘在 $\mathcal A$ 的单位上。展开发现
$$
f_\Phi(C^*XC)
=\sum_{i,j=1}^n\langle\xi_i,\Phi(s_{ij})\xi_j\rangle\ge0.
$$
因此 $\Phi^{(n)}(X)$ 的二次型非负，由极化它自伴，故为正。因为 $n$ 任意，$\Phi$ 完全正。

**定理 46.4（到矩阵代数的延拓）。** 每个完全正的 $\Phi:\mathcal S\to M_d(\mathbb C)$ 都有完全正延拓 $\widetilde\Phi:\mathcal A\to M_d(\mathbb C)$。若 $\Phi$ 含幺，可以得到含幺延拓。

**证明。** 由命题 46.3，$f_\Phi$ 在 $M_d(\mathcal S)$ 上为正。用引理 46.2 将它延拓为 $M_d(\mathcal A)$ 上的正泛函 $g$。令 $E_{ij}\otimes a$ 表示只有 $(i,j)$ 块为 $a$ 的矩阵，定义
$$
\langle e_i,\widetilde\Phi(a)e_j\rangle=g(E_{ij}\otimes a).
$$
这是复线性映射，且因 $g$ 延拓 $f_\Phi$，在 $\mathcal S$ 上逐项等于 $\Phi$。把任意矩阵拆成这些单块相加，得到 $g=f_{\widetilde\Phi}$。故命题 46.3 让 $\widetilde\Phi$ 完全正。$1\in\mathcal S$，所以延拓保留原有的单位值。

## 46.3　任意 Hilbert 空间值域由有限维压缩恢复

**定理 46.5（Arveson 延拓）。** 任意完全正映射 $\Phi:\mathcal S\to\mathcal B(H)$ 都能完全正地延拓到 $\mathcal A$，而且可使 $\|\widetilde\Phi\|=\|\Phi(1)\|$。若 $\Phi$ 含幺，延拓也含幺。

**证明。** $H=0$ 时取零映射。否则令有限维非零子空间 $F\subseteq H$ 按包含关系定向，记 $i_F:F\to H$ 为等距包含、$P_F=i_Fi_F^*$。$\Phi_F(s)=i_F^*\Phi(s)i_F$ 完全正，因为每个矩阵级都是用对角复制的 $i_F$ 作压缩。按定理 46.4 延拓为 $\widetilde\Phi_F:\mathcal A\to\mathcal B(F)$，再令 $\Theta_F(a)=i_F\widetilde\Phi_F(a)i_F^*$。这仍然完全正，并由[第四十四章](44_stinespring_dilation_and_multiplicative_domain.md)的完全正范数公式满足
$$
\|\Theta_F(a)\|\le\|\Phi_F(1)\|\,\|a\|\le\|\Phi(1)\|\,\|a\|.
\tag{46.2}
$$

记 $C=\|\Phi(1)\|$。对所有 $a\in\mathcal A$、$\xi,\eta\in H$，把 $\langle\xi,\Theta_F(a)\eta\rangle$ 同时作为一族坐标；每个坐标落在以零为中心、半径 $C\|a\|\|\xi\|\|\eta\|$ 的闭圆盘中。由《点集拓扑》[第七章的 Tychonoff 定理](https://github.com/glenzli/math-library/blob/main/books/point-set-topology/07_products_and_tychonoff.md)，这些圆盘的积紧，故可取一个同时逐坐标收敛的子网。对固定 $a$，极限保持半双线性，并保留 (46.2) 的坐标范数界，所以由 Hilbert 空间的 Riesz 表示得到一个算子 $\widetilde\Phi(a)$，其各内积读数就是这些极限。因为同一子网对所有 $a$ 同时收敛，极限也保持关于 $a$ 的复线性。任取一个正矩阵和一列测试向量，$\widetilde\Phi$ 对该矩阵的二次型是有限个坐标值之和的极限，而近似值非负，故延拓完全正。

在 $s\in\mathcal S$ 上，各 $\Theta_F(s)=P_F\Phi(s)P_F$。对给定测试向量 $\xi,\eta$，当 $F$ 包含这两个向量时，其读数已与 $\Phi(s)$ 完全相同，所以极限确实延拓了 $\Phi$。(46.2) 取极限给上界，在单位 $1$ 给反向不等式和含幺性。这个证明只需要子网，不假设 $\mathcal A$ 或 $H$ 可分。

## 习题

[查看本章题解](SOLUTIONS.md#第四十六章)

<div data-mb-exercise="ch46-ex01">

**练习 46.1（只规定区间上的一个矩）。** 令 $\mathcal S=\operatorname{span}\{1,t\}\subset C([0,1])$，其中 $t$ 是坐标函数。对实数 $c$ 定义 $f(\alpha+\beta t)=\alpha+c\beta$。证明它正当且仅当 $0\le c\le1$；当 $0<c<1$ 时，构造两个不同的态延拓。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2（给一个两点谱观测量指定像）。** 在 $M_2(\mathbb C)$ 中取 $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，令 $\mathcal S=\operatorname{span}\{I_2,X\}$。给定 $B=B^*\in M_d(\mathbb C)$，证明存在含幺完全正映射 $\Phi:M_2(\mathbb C)\to M_d(\mathbb C)$ 满足 $\Phi(X)=B$ 当且仅当 $\|B\|\le1$，并在可行情形写出公式。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3（第几阶能发现失败）。** 给定 $1\le k<d$，令 $R_k(a)=k\operatorname{Tr}(a)I_d-a$，其中 $\operatorname{Tr}$ 为未归一化迹。在第 $n$ 阶放大中先对秩一正元 $\xi\xi^*$ 作计算，再证明当 $n\le k$ 时保正，而 $n=k+1$ 时不保正。提示：把 $\xi$ 写成正交张量对之和，用 Cauchy–Schwarz 估计对应的秩一算子。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4（延拓不一定唯一）。** 令 $\mathcal S$ 是 $M_2(\mathbb C)$ 的对角子代数，$\Phi:\mathcal S\hookrightarrow M_2(\mathbb C)$ 是包含映射。构造两个不同的含幺完全正延拓 $M_2(\mathbb C)\to M_2(\mathbb C)$，并找一个矩阵单位把它们区分开来。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5（矩阵正性只需有限多个向量）。** 设 $\Phi:\mathcal S\to\mathcal B(H)$ 为复线性映射，假定对每个有限维子空间 $F$，压缩 $i_F^*\Phi(\cdot)i_F$ 都完全正。证明 $\Phi$ 完全正。若还知道这些压缩都含幺，证明 $\Phi$ 含幺。

</div>
