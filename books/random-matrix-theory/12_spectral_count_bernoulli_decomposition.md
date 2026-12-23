# 第十二章　一个窗口里的粒子数，怎样拆成独立的投币

一张谱图里，相邻特征值避开彼此，特征值本身当然不是独立样本。不过若问题只问“固定窗口里一共有几个”，结果可以由一组不同成功概率的独立投币来模拟。这组概率不是特征值落入窗口的逐个边缘概率，而是把原本的投影限制到窗口以后得到的一组新特征值。本章先从联合密度算出计数律，再解释为什么知道方差会发散，常常已经足够推出计数的高斯极限。

## 12.1 只对窗口里的点收费

在测度空间 $(S,\mu)$ 上取 $n$ 个复值正交单位函数 $\phi_j\in L^2(\mu)$，记
$$
K(x,y)=\sum_{j=1}^n\phi_j(x)\overline{\phi_j(y)} .
$$
按[第十一章](11_gue_hermite_kernel_and_spectral_counts.md)的投影形式，抽取 $n$ 个有标签点的密度是 $\det[K(x_a,x_b)]/n!$。这是非负密度：这个行列式是正交函数值矩阵的行列式模方；把两份行列式展开，逐个积分时正交性只留下同配对的 $n!$ 项，总积分就是 $1$。这里的函数可以是 GUE 的 Hermite 函数，也可以换成圆上的 Fourier 基。

对可测窗口 $A$，设 $N_A=\sum_{a=1}^n\mathbf1_{\{x_a\in A\}}$。定义 $n\times n$ 压缩矩阵
$$
(M_A)_{ij}=\int_A\overline{\phi_i(x)}\phi_j(x)\,d\mu(x).
$$
从二次型直接看出 $0\le M_A\le I$：$v^*M_Av$ 是 $\sum_jv_j\phi_j$ 在 $A$ 内的平方范数，而全空间上的平方范数是 $\|v\|^2$。所以其特征值 $\lambda_1,\dots,\lambda_n$ 都落在 $[0,1]$。

**定理 12.1（独立 Bernoulli 计数律）。** 窗口计数 $N_A$ 与 $\sum_{j=1}^n B_j$ 同分布，其中 $B_j$ 独立且 $\Pr(B_j=1)=\lambda_j$。特别地，
$$
\mathbb E z^{N_A}=\det(I+(z-1)M_A)=\prod_{j=1}^n(1-\lambda_j+z\lambda_j).
\tag{12.1}
$$

**证明。** 对 $w(x)=1+(z-1)\mathbf1_A(x)$，有 $z^{N_A}=\prod_a w(x_a)$。把联合密度的两个函数行列式按置换 $\sigma,\tau$ 展开，再逐坐标积分。设 $Q_{ij}=\int\overline{\phi_i}\phi_j w\,d\mu$，则每个排列对得到 $\prod_a Q_{\tau(a),\sigma(a)}$，符号为 $\mathrm{sgn}(\sigma\tau^{-1})$。固定相对排列 $\sigma\tau^{-1}$ 时，有 $n!$ 对得到同一乘积，使密度中的 $1/n!$ 抵消。剩下正是 $\det Q$；每个积分绝对存在，因为 $w$ 有界、$\phi_i,\phi_j$ 均平方可积。此处 $Q=I+(z-1)M_A$，再酉对角化给乘积。每个因子是一次 Bernoulli 投币的概率生成函数，所以整条有限多项式识别出计数的同分布替身。 $\square$

这并不把相互排斥的点或相邻窗口“变独立”。它只告诉我们，观察一个窗口的总数时，可以改用一个不同但同分布的模型。[Hough、Krishnapur、Peres 和 Virág](https://doi.org/10.1214/154957806000000078)给出更一般的 determinantal 计数结论。

## 12.2 哪些特征值真正贡献方差

计数律直接给
$$
\mathbb EN_A=\operatorname{tr}(M_A),\qquad
\operatorname{Var}(N_A)=\operatorname{tr}(M_A-M_A^2)
=\sum_j\lambda_j(1-\lambda_j).
$$
对角线积分恢复均值，直接展开矩阵迹得到 $\operatorname{tr}(M_A^2)=\int_{A\times A}|K(x,y)|^2\,d\mu(x)d\mu(y)$。又由基的正交性，$\int_S |K(x,y)|^2d\mu(y)=K(x,x)$；两式相减得整份方差只来自 $(x,y)\in A\times A^c$。压缩特征值为 $0$ 或 $1$ 的模式读数完全确定，没有贡献；模糊的边界模式才会波动。空窗口的概率也可直接读出：
$$
\Pr(N_A=0)=\det(I-M_A)\le \exp(-\mathbb E N_A),
$$
因为 $1-\lambda\le e^{-\lambda}$；若有 $\lambda=1$ 则空窗口根本不会出现。

**例 12.2（三点里恰取两个）。** 在三个离散位置 $\{a,b,c\}$ 上，取由常量方向的正交补给出的秩二投影 $K=I-\boldsymbol1\boldsymbol1^\top/3$。任意两点的核子式都等于 $1/3$，所以三个无序点对等可能。令 $A=\{a,b\}$，压缩矩阵的非零特征值为 $1,1/3$：可对限制核的 $2\times2$ 子矩阵直接求特征值，因它和 $M_A$ 分别是同一限制算子的两个 Gram 矩阵，非零谱相同。于是 $N_A$ 的计数律是 $1+\mathrm{Bernoulli}(1/3)$；这与两点均在窗口中的概率 $1/3$ 一致。

如果 $A,B$ 不相交，两窗口的联合生成函数是 $\det(I+(z-1)M_A+(w-1)M_B)$，不是两个行列式的乘积。事实上[第十一章](11_gue_hermite_kernel_and_spectral_counts.md)的二点相关函数给
$$
\operatorname{Cov}(N_A,N_B)
=-\int_{A\times B}|K(x,y)|^2\,d\mu(x)d\mu(y)=-\operatorname{tr}(M_A M_B).
$$
积分中减去独立的密度乘积以后，只剩核的这一项。上面三点的例子里，一个点占了 $c$ 就只能有一个点占 $A$；说单个窗口有独立投币模型，与这条跨窗约束并不冲突。

## 12.3 方差发散以后，计数才有高斯尺度

**推论 12.3（计数的方差判据）。** 一列有限秩投影模型及其窗口允许同时变化。只要计数方差 $s_n^2=\sum_j\lambda_{n,j}(1-\lambda_{n,j})\to\infty$，则
$$
\frac{N_{A_n}-\mathbb EN_{A_n}}{s_n}\xrightarrow{d}\mathcal N(0,1).
$$

**证明。** 每行换为定理 12.1 的独立投币和；居中后各项绝对值都不超过 $1$。除以 $s_n$ 后，各项绝对值都不超过 $1/s_n\to0$，总方差为一。因此任意固定阈值下的 Lindeberg 和最终为零，由独立三角阵中心极限定理即得。 $\square$

这个条件与“均值越来越大”不同。若窗口始终容纳所有点，平均计数就是秩，却恒等于秩而没有任何高斯波动。下一章具体计算一个长窗口的方差，重点是它如何跨过“方差足够大”这道门槛。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 若某窗口的压缩特征值为 $0,1/4,3/4,1$，列出计数的全部概率，求均值、方差与空窗口概率。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 证明补窗口的压缩矩阵为 $I-M_A$，用生成函数验证 $N_{A^c}=n-N_A$ 给出的计数关系。两者的方差怎样比较？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 在例 12.2 中取 $A=\{a\},B=\{b\}$。直接用三种点对计算两个计数的协方差，再用核平方公式计算，核对两者。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 仅用可观测计数的独立投币替身，证明对 $t>0$，
$\mathbb E e^{tN_A}\le\exp((e^t-1)\mathbb EN_A)$。
若 $\mathbb EN_A=\mu>0$，用 $t=\log(k/\mu)$ 给整数 $k>\mu$ 一个上尾界。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 若每个 $n$ 的 $n$ 个压缩特征值都为 $1/n$，计数均值与方差各为何值，极限是什么？再把每个压缩特征值改为 $1/\sqrt n$，判断推论 12.3 能否使用。

</div>
