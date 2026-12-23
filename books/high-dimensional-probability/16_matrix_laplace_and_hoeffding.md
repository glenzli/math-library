# 第十六章　不用预先挑方向，怎样控制随机矩阵的最大特征值

同一张随机协方差矩阵，把每个固定方向拿出来看，也许都能用标量浓缩不等式；最偏的方向却是观察矩阵之后才挑出来的。要同时控制这些方向，除了用球面网逐一比较，还可以把全部特征值一次写进迹指数。本章先让迹指数变成一个尾概率界，再解决矩阵加法不能像标量那样直接分拆指数的困难。双矩阵的 Golden–Thompson 不等式够我们逐项处理，而且在给定各项取值宽度时，直接给出与标量同形的 Hoeffding 指数。到下一章，我们再追问哪些方向真正累积了方差。

## 16.1　最大特征值逃不过迹指数

以下 $X_1,\ldots,X_n$ 是独立有界的 $d\times d$ Hermitian 随机矩阵，运算的期望对矩阵元素逐项取。写 $A\preceq B$ 表示 $B-A$ 半正定，$\|\cdot\|_{\rm op}$ 表示谱范数。对自伴矩阵，我们只需要记住
$$
\operatorname{tr}e^{\theta A}=\sum_{j=1}^d e^{\theta\lambda_j(A)}
\ge e^{\theta\lambda_{\max}(A)}\qquad(\theta>0).
$$
因此对 $S=\sum_{k=1}^n X_k$，应用标量 Markov 不等式即可得到
$$
\Pr\{\lambda_{\max}(S)\ge t\}
\le e^{-\theta t}\mathbb E\operatorname{tr}e^{\theta S}.
\tag{16.1}
$$
这里的迹不除以 $d$。若使用归一化迹，一根最凸出的特征值只占 $1/d$，(16.1) 右边必须再乘 $d$。

对两个 Hermitian 矩阵 $H,B$，使用 [Golden–Thompson 迹不等式](https://doi.org/10.1063/1.1704727)：
$$
\operatorname{tr}e^{H+B}\le\operatorname{tr}(e^H e^B).
\tag{16.2}
$$
我们把它作为这一节唯一外部迹不等式；它不说 $e^{H+B}=e^H e^B$，也不说这两个矩阵存在 Loewner 序。右边之所以是实的非负量，是因为迹循环可把它写成 $\operatorname{tr}(e^{H/2}e^B e^{H/2})$。

**命题 16.1（逐项标量化的矩阵指数矩界）。** 若 $M_k(\theta)=\mathbb E e^{\theta X_k}$，则
$$
\mathbb E\operatorname{tr}e^{\theta S}
\le d\prod_{k=1}^n \|M_k(\theta)\|_{\rm op}.
\tag{16.3}
$$

**证明。** 固定前 $k-1$ 项，令 $H=\theta\sum_{j<k}X_j$。由 (16.2)、独立性和迹的线性，
$$
\mathbb E[\operatorname{tr}e^{H+\theta X_k}\mid X_1,\ldots,X_{k-1}]
\le\operatorname{tr}(e^H M_k(\theta)).
$$
由于 $M_k(\theta)\preceq\|M_k(\theta)\|_{\rm op}I$，对这个差作 $e^{H/2}$ 的合同变换，迹不小于零。故右端不超过 $\|M_k(\theta)\|_{\rm op}\operatorname{tr}e^H$。逆序逐项消去，直至只剩 $\operatorname{tr} I=d$，即得 (16.3)。

这个推导没有把 (16.2) 直接推广为三个指数的有序积。三个正定因子的乘积甚至可能有复数迹。更重要的是，在 (16.3) 每一项都单独取了最坏方向，而不同项的坏方向常常不相同；一旦取了各项的范数，就再也不能从它们恢复这个信息。

## 16.2　只知道每项宽度时的矩阵 Hoeffding 界

**定理 16.2（确定谱宽度）。** 设 $\mathbb E X_k=0$，并且 $a_kI\preceq X_k\preceq b_kI$ 几乎必然，其中端点确定。若 $D=\sum_{k=1}^n(b_k-a_k)^2>0$，则对 $t>0$，
$$
\Pr\{\lambda_{\max}(S)\ge t\}\le d\exp(-2t^2/D),\qquad
\Pr\{\|S\|_{\rm op}\ge t\}\le2d\exp(-2t^2/D).
\tag{16.4}
$$
若 $D=0$，中心化条件使 $S=0$。

**证明。** 对区间 $[a,b]$ 上的数 $x$，凸函数 $e^{\theta x}$ 不大于两端点之间的弦。由谱分解，$aI\preceq X\preceq bI$ 时同一个仿射上界也适用于矩阵指数。若 $a<b$ 且 $\mathbb E X=0$，端点满足 $a\le0\le b$，因此
$$
\mathbb E e^{\theta X}\preceq
\left[\frac{b}{b-a}e^{\theta a}+\frac{-a}{b-a}e^{\theta b}\right] I.
$$
方括号恰是均值零的两点变量 $Z$ 的指数矩，记其对数为 $\ell(\theta)$。有 $\ell(0)=\ell'(0)=0$，且 $\ell''(\theta)$ 是指数倾斜后的两点方差，不超过 $(b-a)^2/4$（两点概率乘积至多 $1/4$）。两次积分给 $\ell(\theta)\le\theta^2(b-a)^2/8$。若 $a=b$，该项恒为零，其矩阵指数就是 $I$。对全部项用 (16.3)，再代 (16.1)，得上界 $d\exp(-\theta t+\theta^2D/8)$；取 $\theta=4t/D$ 即得第一式。对 $-S$ 使用同一推导，再将两侧越界合并。

**例 16.3（一个维数因子，两个方向概念）。** 若 $X_k$ 同时在一个固定基下对角化，最大特征值是 $d$ 条标量和的最大值。可以对每条和用 Hoeffding 再作并界，得到同一个因子 $d$。若对角化的基随 $k$ 变化，就不能先把各项的特征值按大小排好，再把第 $j$ 列相加；谱方向不同，列不能对齐。迹论证不需要选择共同基。相比[第五章](05_sphere_nets_and_covariance_concentration.md)的单位球面网，本章直接针对矩阵加法，但要求每项谱有确定的界；两条路线的输入条件不一样。

**例 16.4（不该删的维数）。** 取单张对角矩阵，其 $d$ 个元素相互独立，分别以概率 $1/d$ 等于一，其余等于零。减去均值 $I/d$ 后，对每个固定坐标，达到 $1-1/d$ 的概率仍是 $1/d$；至少有一个坐标达到这个值的概率却是 $1-(1-1/d)^d\to1-e^{-1}$。这不是 (16.4) 的常数锐性结论，而是说明“固定坐标很少越界”与“所有坐标很少越界”不同。[下一章](17_matrix_bernstein_and_covariance.md)将保留方差矩阵再合并，改善按区间宽度付费的部分。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 若把 $d$ 维矩阵的迹换成 $\tau(A)=\operatorname{tr}(A)/d$，重新推导 (16.1)。用 $A=\operatorname{diag}(L,0,\ldots,0)$ 说明最大指数与归一化迹的比在 $L\to\infty$ 时可以趋于 $d$。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 取 $A=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$、$B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$。分别求 $\operatorname{tr}e^{A+B}$ 与 $\operatorname{tr}(e^Ae^B)$，并指出 $A,B$ 不可交换如何在这两式中表现出来。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 沿用上一题的 $A,B$，再取 $C=\begin{pmatrix}0&-i\\i&0\end{pmatrix}$。核对 $BC=iA$，计算 $\operatorname{tr}(e^Be^Ce^A)$ 的虚部。为什么三个因子的直接推广不能作为不等式使用？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 设 $-\rho_kI\preceq X_k\preceq \rho_k I$，其中 $\rho_k\ge0$，且全部矩阵中心化。用 (16.4) 给出置信度 $1-\delta$ 下的谱范数界。若所有 $\rho_k=\rho$，改写成经验平均的界。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 设 $X_k=\varepsilon_k A_k$，其中 $\varepsilon_k$ 是独立的公平符号，$A_k$ 是确定 Hermitian 矩阵。直接算出 $M_k(\theta)$ 并证明 $\|M_k(\theta)\|_{\rm op}\le e^{\theta^2\|A_k\|_{\rm op}^2/2}$；与宽度法比较。

</div>
