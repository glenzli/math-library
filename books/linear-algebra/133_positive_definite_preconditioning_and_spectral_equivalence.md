# 第一百三十三章　正定预条件与谱等价

共轭梯度等迭代方法的误差上界与系数矩阵的谱条件数密切相关。当某些方向在矩阵作用下变化很快、另一些方向变化很慢时，迭代可能需要更多步骤。如果能找到一个较容易求逆、又能近似描述原矩阵各方向伸缩的正定矩阵，便可以先改变坐标中的度量，使原方程的谱分布更加集中。本章给出正定预条件的精确变量变换，说明怎样通过谱等价的二次型界控制新问题的条件数，并区分左乘变换的自伴性与标准欧氏内积中的对称性。

## 133.1 正定预条件的变量变换

设 $A,M\in\mathbb R^{n\times n}$ 均实对称正定，考虑原方程 $Ax=b$。$M$ 称为预条件矩阵，它的作用是帮助求解，但不会改变方程所指定的真实解。取其唯一正定平方根 $M^{1/2}$，令
$$
y=M^{1/2}x,\qquad
\widehat A=M^{-1/2}AM^{-1/2},\qquad
\widehat b=M^{-1/2}b.
$$
于是原方程等价于
$$
\widehat A y=\widehat b.
\tag{133.1}
$$
因为对每个非零 $v$ 有
$$
v^{\mathsf T}\widehat A v
=(M^{-1/2}v)^{\mathsf T}A(M^{-1/2}v)>0,
$$
所以 $\widehat A$ 仍实对称正定。这个变换是合同变换，不一定保持 $A$ 原来的特征值；其目标正是改变特征值的相对分布。

还可以直接将原方程左乘 $M^{-1}$，得到 $M^{-1}Ax=M^{-1}b$，这在解集上也完全等价。矩阵 $B=M^{-1}A$ 与 $\widehat A$ 相似：
$$
M^{1/2} B M^{-1/2}=\widehat A.
\tag{133.2}
$$
因此二者有相同的正实特征值。不过 $B$ 一般不满足 $B^{\mathsf T}=B$；它适合在另一个内积下理解。

**命题 133.1。** 在内积 $\langle u,v\rangle_M=u^{\mathsf T}Mv$ 下，$B=M^{-1}A$ 是自伴且正定的线性算子。

**证明。** 对任意 $u,v$，
$$
\langle u,Bv\rangle_M=u^{\mathsf T}Av
=\langle Bu,v\rangle_M,
$$
因为 $A$ 对称且 $MB=A$。对非零 $v$，$\langle v,Bv\rangle_M=v^{\mathsf T}Av>0$。所以 $B$ 在所述内积下自伴且正定。$\square$

这也解释了为什么不能简单将左乘后的 $B$ 当成普通的欧氏实对称矩阵使用共轭梯度公式；需要保留 $M$ 度量或采用等价的对称变换 (133.1)。

## 133.2 谱等价与广义 Rayleigh 商

在实际计算中不必显式求出 $M^{-1/2}$，也可以估计其变换后的极端特征值。对非零 $v$，考虑比值
$$
\mathcal R_{A,M}(v)=\frac{v^{\mathsf T}Av}{v^{\mathsf T}Mv}.
$$
当令 $w=M^{1/2}v$ 时，该比值等于 $\widehat A$ 的普通 Rayleigh 商 $w^{\mathsf T}\widehat A w/\|w\|^2$，而所有非零 $w$ 都能由非零 $v$ 得到。因此其最小值与最大值分别是 $\lambda_{\min}(\widehat A)$、$\lambda_{\max}(\widehat A)$。

**定理 133.2。** 给定 $0<a\le c$，以下两个条件等价：
1. 对每个 $v$，有 $a\,v^{\mathsf T}Mv\le v^{\mathsf T}Av\le c\,v^{\mathsf T}Mv$；
2. $\widehat A$ 的所有特征值均属于 $[a,c]$。

此时变换后矩阵的谱条件数满足
$$
\kappa_2(\widehat A)\le c/a.
\tag{133.3}
$$

**证明。** 第一个条件恰是 $aM\preceq A\preceq cM$，也就是对所有非零向量有 $\mathcal R_{A,M}(v)\in[a,c]$。由于 $w=M^{1/2}v$ 遍历全部非零向量，这又恰等价于 $aI\preceq\widehat A\preceq cI$；由实对称谱定理，等价于第二条件。$\widehat A$ 正定，所以 $\kappa_2(\widehat A)=\lambda_{\max}(\widehat A)/\lambda_{\min}(\widehat A)\le c/a$。$\square$

如果能取与问题尺寸无关的正数 $a,c$ 使这些不等式成立，便可得到同样与尺寸无关的条件数上界。这通常比单纯证明原矩阵及预条件矩阵都正定更有用。若 $M=\gamma A$（$\gamma>0$），变换后矩阵为 $\gamma^{-1}I$，条件数恰为一；但求解形如 $Mz=r$ 的方程此时就等价于求解原方程，通常没有降低计算难度。因此谱条件好不是预条件选择的唯一标准，还需要考虑应用 $M^{-1}$ 的成本。

## 133.3 对角预条件与估计

一种简单选择是 $M=D=\operatorname{diag}(a_{11},\ldots,a_{nn})$。因为 $A$ 正定，所有 $a_{ii}>0$，解 $Dz=r$ 只需逐个坐标相除。此时变换后矩阵的元素为
$$
\widehat a_{ii}=1,\qquad
\widehat a_{ij}=\frac{a_{ij}}{\sqrt{a_{ii}a_{jj}}}\quad(i\ne j).
$$

**命题 133.3。** 若
$$
\delta=\max_i\sum_{j\ne i}
\frac{|a_{ij}|}{\sqrt{a_{ii}a_{jj}}}<1,
$$
则对角预条件矩阵的谱位于 $[1-\delta,1+\delta]$，条件数满足
$$
\kappa_2(D^{-1/2}AD^{-1/2})\le\frac{1+\delta}{1-\delta}.
\tag{133.4}
$$

**证明。** 写 $\widehat A=I+E$。矩阵 $E$ 实对称、主对角元全为零，其诱导无穷范数为 $\delta$。每个特征值的模不超过诱导算子范数，故 $E$ 的所有实特征值位于 $[-\delta,\delta]$；加上恒等矩阵后，$\widehat A$ 的谱位于 $[1-\delta,1+\delta]$。因 $\delta<1$，下端点为正，由 (133.3) 得 (133.4)。$\square$

例如取
$$
A=\begin{pmatrix}4&1\\1&9\end{pmatrix},\qquad D=\begin{pmatrix}4&0\\0&9\end{pmatrix}.
$$
变换后矩阵为 $\widehat A=\begin{pmatrix}1&1/6\\1/6&1\end{pmatrix}$，特征值为 $5/6,7/6$，条件数 $\kappa_2(\widehat A)=7/5$。原矩阵的谱为 $(13\pm\sqrt{29})/2$，其条件数为 $(13+\sqrt{29})/(13-\sqrt{29})>7/5$。在这一例子中，只除去对角尺度就改善了谱分布。

不过并非所有对角预条件都能显著改善条件数。例如当原正定矩阵本身已经具有全一对角元时，$D=I$，变换后矩阵完全不变。若归一化后的 $\delta\ge1$，命题 133.3 的估计无法提供正的谱下界，但由于 $\widehat A$ 仍正定，它仍具有某个严格正的最小特征值。

## 133.4 残差与误差范数的对应

设原方程的真实解为 $x_*$，对应变换后的真实解 $y_*=M^{1/2}x_*$。任意候选 $x$ 与 $y=M^{1/2}x$ 的残差分别为 $r=b-Ax$ 和 $\widehat r=\widehat b-\widehat Ay$，则
$$
\widehat r=M^{-1/2}r.
$$
特别地，$\|\widehat r\|_2^2=r^{\mathsf T}M^{-1}r$。另一方面，能量误差满足
$$
\|y_*-y\|_{\widehat A}^2
=(x_*-x)^{\mathsf T}A(x_*-x)
=\|x_*-x\|_A^2.
\tag{133.5}
$$
这说明对称预条件改变了普通欧氏残差所使用的度量，但保留了原方程的能量误差。若迭代方法能控制变换后的能量误差，就能直接转回原方程，不需要额外乘上 $M^{1/2}$ 的条件数。

## 习题

<div data-mb-exercise="ch133-ex01">

**133.1** 对 $A=\operatorname{diag}(4,9)$、$M=\operatorname{diag}(2,3)$，求变换矩阵 $\widehat A$、谱及条件数，并比较原矩阵的条件数。

</div>

<div data-mb-exercise="ch133-ex02">

**133.2** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$M=\operatorname{diag}(1,2)$，计算 $B=M^{-1}A$，证明它不是欧氏对称矩阵，再直接验证 $B^{\mathsf T}M=MB$。

</div>

<div data-mb-exercise="ch133-ex03">

**133.3** 对 $A=\begin{pmatrix}4&1\\1&9\end{pmatrix}$ 取对角预条件 $D$，计算命题 133.3 的 $\delta$、条件数上界，并与真实的新条件数比较。

</div>

<div data-mb-exercise="ch133-ex04">

**133.4** 假设实对称正定矩阵 $A,M$ 满足 $2M\preceq A\preceq5M$。求变换后矩阵的谱界和条件数界，并证明将 $M$ 同乘正实数后新条件数不变。

</div>

<div data-mb-exercise="ch133-ex05">

**133.5** 对 $A=\operatorname{diag}(4,9)$、$M=\operatorname{diag}(2,3)$、$b=(2,3)^{\mathsf T}$、$x=0$，直接计算原与变换后残差的欧氏范数平方和能量误差平方，核对 (133.5)。

</div>
