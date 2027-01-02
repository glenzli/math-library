# 第一百三十三章　正定线性系统的预条件与谱等价

共轭梯度法的能量误差界取决于系数矩阵的谱条件数。谱条件数较大时，一般误差估计所保证的收敛速度较慢。预条件的目的在于利用易于求解且与原矩阵谱等价的正定矩阵，构造具有较小谱条件数的等价问题。本章建立正定预条件的变量变换、谱等价的二次型判据及相应条件数估计，并区分左预条件算子在加权内积下的自伴性与欧氏内积下的对称性。

## 133.1 对称预条件与左预条件

设 $A,M\in\mathbb R^{n\times n}$ 均实对称正定，考虑原方程 $Ax=b$。$M$ 称为预条件矩阵，用于构造等价系统而不改变原坐标中的精确解。取其唯一正定平方根 $M^{1/2}$，令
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
所以 $\widehat A$ 仍实对称正定。该变换为合同变换，不一定保持 $A$ 原来的特征值；可用于调整谱分布。

也可将原方程左乘 $M^{-1}$，得到 $M^{-1}Ax=M^{-1}b$，所得方程与原方程具有相同解集。矩阵 $B=M^{-1}A$ 与 $\widehat A$ 相似：
$$
M^{1/2} B M^{-1/2}=\widehat A.
\tag{133.2}
$$
因此二者具有相同的正实谱。但 $B$ 一般不满足 $B^{\mathsf T}=B$；须考察该算子在适当加权内积下的自伴性。

**命题 133.1（左预条件算子的加权自伴性与正定性）。** 在内积 $\langle u,v\rangle_M=u^{\mathsf T}Mv$ 下，$B=M^{-1}A$ 是自伴且正定的线性算子。

**证明。** 对任意 $u,v$，
$$
\langle u,Bv\rangle_M=u^{\mathsf T}Av
=\langle Bu,v\rangle_M,
$$
因为 $A$ 对称且 $MB=A$。对非零 $v$，$\langle v,Bv\rangle_M=v^{\mathsf T}Av>0$。故 $B$ 在该内积下自伴且正定。$\square$ 由 $v\mapsto M^{1/2}v$ 将 $M$ 内积空间等距映至欧氏空间及 (133.2) 可知，诱导算子范数满足 $\|B\|_M=\|\widehat A\|_2$，同理 $\|B^{-1}\|_M=\|\widehat A^{-1}\|_2$。因此 $\kappa_M(B):=\|B\|_M\|B^{-1}\|_M=\kappa_2(\widehat A)$。这不等价于声称 $B$ 的欧氏范数条件数 $\kappa_2(B)$ 也等于该谱比：相似变换一般不保持奇异值。

因此不能将左预条件后的 $B$ 直接视作欧氏内积下的实对称矩阵而套用共轭梯度公式；须采用 $M$ 内积或等价的对称变换 (133.1)。

## 133.2 广义 Rayleigh 商及谱等价判据

无须显式构造 $M^{-1/2}$，即可估计变换后矩阵的极端特征值。对非零 $v$，定义广义 Rayleigh 商
$$
\mathcal R_{A,M}(v)=\frac{v^{\mathsf T}Av}{v^{\mathsf T}Mv}.
$$
令 $w=M^{1/2}v$ 时，该比值等于 $\widehat A$ 的普通 Rayleigh 商 $w^{\mathsf T}\widehat A w/\|w\|^2$，且所有非零 $w$ 均可由非零 $v$ 得到。故该商的最小值与最大值分别是 $\lambda_{\min}(\widehat A)$、$\lambda_{\max}(\widehat A)$。

**定理 133.2（谱等价与条件数界）。** 给定 $0<a\le c$，以下两个条件等价：
1. 对每个 $v$，有 $a\,v^{\mathsf T}Mv\le v^{\mathsf T}Av\le c\,v^{\mathsf T}Mv$；
2. $\widehat A$ 的所有特征值均属于 $[a,c]$。

此时变换后矩阵的谱条件数满足
$$
\kappa_2(\widehat A)\le c/a.
\tag{133.3}
$$

**证明。** 条件1等价于 $aM\preceq A\preceq cM$，即对所有非零向量有 $\mathcal R_{A,M}(v)\in[a,c]$。由于 $w=M^{1/2}v$ 遍历全部非零向量，故等价于 $aI\preceq\widehat A\preceq cI$；再由实对称谱定理得到条件2。$\widehat A$ 正定，所以 $\kappa_2(\widehat A)=\lambda_{\max}(\widehat A)/\lambda_{\min}(\widehat A)\le c/a$。$\square$

若存在与问题维数无关的正数 $a,c$ 使这些不等式成立，即可得到维数一致的条件数上界。正定性仅保证变换后谱值为正，并不保证条件数有统一上界。若 $M=\gamma A$（$\gamma>0$），变换后矩阵为 $\gamma^{-1}I$，条件数为一；但求解形如 $Mz=r$ 的方程此时仍须求解具有原系数矩阵的方程，通常不能据此降低求解成本。预条件矩阵的选择应同时考察谱等价界与应用 $M^{-1}$ 的计算成本。

## 133.3 对角预条件的谱界

一种常用选择为 $M=D=\operatorname{diag}(a_{11},\ldots,a_{nn})$。因为 $A$ 正定，所有 $a_{ii}>0$，解 $Dz=r$ 可逐坐标通过标量除法求解。此时变换后矩阵的元素为
$$
\widehat a_{ii}=1,\qquad
\widehat a_{ij}=\frac{a_{ij}}{\sqrt{a_{ii}a_{jj}}}\quad(i\ne j).
$$

**命题 133.3（对角预条件的绝对行和谱界）。** 若
$$
\delta=\max_i\sum_{j\ne i}
\frac{|a_{ij}|}{\sqrt{a_{ii}a_{jj}}}<1,
$$
则对角预条件矩阵的谱位于 $[1-\delta,1+\delta]$，条件数满足
$$
\kappa_2(D^{-1/2}AD^{-1/2})\le\frac{1+\delta}{1-\delta}.
\tag{133.4}
$$

**证明。** 写 $\widehat A=I+E$。矩阵 $E$ 实对称、主对角元全为零，其诱导无穷范数为 $\delta$。每个特征值的模不超过诱导算子范数，故 $E$ 的所有实特征值位于 $[-\delta,\delta]$；由平移谱的性质，$\widehat A$ 的谱位于 $[1-\delta,1+\delta]$。因 $\delta<1$，下端点为正，由 (133.3) 得 (133.4)。$\square$

例如取
$$
A=\begin{pmatrix}4&1\\1&9\end{pmatrix},\qquad D=\begin{pmatrix}4&0\\0&9\end{pmatrix}.
$$
变换后矩阵为 $\widehat A=\begin{pmatrix}1&1/6\\1/6&1\end{pmatrix}$，特征值为 $5/6,7/6$，条件数 $\kappa_2(\widehat A)=7/5$。原矩阵的谱为 $(13\pm\sqrt{29})/2$，其条件数为 $(13+\sqrt{29})/(13-\sqrt{29})>7/5$。在这一例子中，对角归一化减小了谱条件数。

对角预条件不一定减小条件数。例如当原正定矩阵本身已经对角元全为一时，$D=I$，变换前后矩阵相同。若归一化后的 $\delta\ge1$，命题 133.3 的估计无法提供正的谱下界，但由于 $\widehat A$ 仍正定，其最小特征值严格为正。

## 133.4 预条件变换下的残差与能量误差

设原方程的精确解为 $x_*$，变换后方程的精确解为 $y_*=M^{1/2}x_*$。任意候选 $x$ 与 $y=M^{1/2}x$ 的残差分别为 $r=b-Ax$ 和 $\widehat r=\widehat b-\widehat Ay$，则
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
因此对称预条件改变残差的欧氏度量，而保持能量误差范数。变换后能量误差的估计可直接用于原方程，无须额外引入 $M^{1/2}$ 的条件数因子。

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
