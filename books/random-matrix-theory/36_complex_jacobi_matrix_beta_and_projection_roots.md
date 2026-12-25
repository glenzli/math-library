# 第三十六章　两份复高斯散布作比值，为什么得到 Jacobi 谱

一个随机子空间投到另一个固定子空间，能保留多少长度？沿不同轴看，保留比例不同；在最佳的轴上，两个原本无关的随机方向也可能靠得很近。与单个样本协方差不同，这里的量一定落在零与一之间，因为总体长度也出现在了分母里。本章从两份独立复高斯 Gram 矩阵开始，直接变换到「总散布」和「矩阵比例」，说明为什么比例的整张谱遵循 Jacobi 律，而某些特殊行列式却能拆成独立 Beta 变量。

## 36.1 先决定哪个是矩阵比例

令 $G$ 和 $H$ 分别为 $r\times p$、$s\times p$ 复矩阵，元素独立标准复正态（实部、虚部各方差 $1/2$），两矩阵独立。设
$$
A=G^*G,\quad B=H^*H,\quad T=A+B,\qquad
C=T^{-1/2}AT^{-1/2}.
$$
若 $r,s\ge p$，则 $A,B$ 正定，$0<C<I$（即 $C,I-C$ 都正定）。$T^{-1}A$ 与 $C$ 相似，给同一组广义根，但一般不是 Hermitian 矩阵；在讨论概率密度和谱时，用对称的比例可以固定坐标测度。

**引理 36.1（复 Hermitian 空间上的合同体积）。** 固定正定 $T$，变换 $C\mapsto T^{1/2}CT^{1/2}$ 在 $p^2$ 维 Hermitian 实向量空间的 Jacobian 是 $(\det T)^p$。

**证明。** 酉共轭保持 Frobenius 内积，绝对 Jacobian 为一，可以先对角化 $T=\operatorname{diag}(t_1,\ldots,t_p)$。第 $i$ 个实对角条目乘 $t_i$；第 $i<j$ 个复条目的两个实分量都乘 $\sqrt{t_it_j}$，体积因子为 $t_it_j$。每个 $t_i$ 从自己对角位置得到一次，再从 $p-1$ 个配对位置各得一次，合成指数 $p$。这一步正是复型与实对称型 Jacobian 不同的地方。

## 36.2 复矩阵 Beta 密度及独立性

**定理 36.2（比例与总散布独立）。** 若整数 $r,s\ge p$，则 $C$ 与 $T$ 独立，且 $C$ 对 Hermitian Lebesgue 测度的密度正比于
$$
\mathbf1_{\{0<C<I\}}(\det C)^{r-p}\det(I-C)^{s-p}.
$$
将 $C$ 的实谱无序标号后，其密度正比于
$$
\mathbf1_{\{0<x_i<1,\ \forall i\}}
 \prod_{i<j}(x_i-x_j)^2
 \prod_{i=1}^p x_i^{r-p}(1-x_i)^{s-p}.
$$
这称为复 Jacobi（Jacobi unitary）系综，而不是彼此独立的一组 Beta 根。

**证明。** 第二十五章的复 Wishart 密度给 $A,B$ 的联合因子 $\det(A)^{r-p}\det(B)^{s-p}e^{-\operatorname{tr}(A+B)}$。线性变换 $(A,B)\mapsto(T,A)$ 的绝对 Jacobian 为一；接下来的 $(T,C)\mapsto(T,A)$ 导数为块三角，只需用引理的固定 $T$ 因子。代入
$$
\det(A)=\det(T)\det(C),\qquad
\det(B)=\det(T)\det(I-C),
$$
联合密度便分成 $\mathbf1_{\{T>0\}}(\det T)^{r+s-p}e^{-\operatorname{tr}T}$ 与题述 $C$ 因子，且两者支持是乘积区域，故独立。再按第十章的 Hermitian 谱分解变换写出平方 Vandermonde；酉方向积分给常数，因为 $C$ 因子只取决于谱。

还有一个更直观的取样法。把 $G,H$ 堆成 $L$，再令 $Q=LT^{-1/2}$，则 $Q^*Q=I$；$Q$ 的分布在左酉乘法下不变，所以是均匀正交列基（即 Haar 酉矩阵的前 $p$ 列）。若 $P$ 投影到前 $r$ 个坐标，则 $C=Q^* P Q$。对于单位向量 $u$，$u^*Cu=\|PQu\|^2$；最大特征值就是在随机子空间之内最能被固定子空间保留的平方长度比例。这个投影描述及其更广参数见 [Collins 的论文](https://arxiv.org/abs/math/0406560)。

## 36.3 哪一个乘积真的能拆成独立 Beta

**推论 36.3（矩阵比例行列式的乘积分布）。** 在 $r,s\ge p$ 下，
$$
\det C\overset{\mathcal D}{=}\prod_{j=1}^p V_j,\qquad
V_j\sim\operatorname{Beta}(r-j+1,s)\quad\text{独立}.
$$
$\det(I-C)$ 的对应公式交换 $r,s$。矩阵均值是 $\mathbb E C=\frac{r}{r+s}I$。

**证明。** 由 $\det A=\det T\det C$ 及独立性，对 $z\ge0$ 有 $\mathbb E(\det C)^z=\mathbb E(\det A)^z/\mathbb E(\det T)^z$。第二十四章的复 Bartlett 分解给 $r$ 行复 Gram 行列式为独立 $\operatorname{Gamma}(r-j+1,1)$ 的乘积，对 $T$ 则行数为 $r+s$。所以上述矩比为
$$
\prod_{j=1}^p
 \frac{\Gamma(r-j+1+z)\Gamma(r+s-j+1)}
      {\Gamma(r-j+1)\Gamma(r+s-j+1+z)} .
$$
它是所给 Beta 乘积的矩函数；仅取非负整数 $z$，$[0,1]$ 上的矩已经决定分布。交换两份 Gram 即得另一个行列式。最后对 $Q^* P Q$，各行凭左酉不变性贡献同一个期望矩阵，所有 $r+s$ 行贡献合为 $I$，故前 $r$ 行的期望为 $rI/(r+s)$。

该乘积恒等式不表示可以逐个独立生成所有特征值，更不能由行列式推断最大根。若某份 Gram 行数不足，矩阵比例仍可在 $T>0$ 时定义，但会出现零或一的强制根；严格正定区的密度证明不适用于那些参数。下一章会用平方 Vandermonde 的行列式直接研究根数和极端根。

## 习题

<div data-mb-exercise="ch36-ex01">

取 $p=1$。写出 $T$ 与 $C$ 的分布，并直接用两个独立 Gamma 变量的变换核对独立性与 Beta 参数。

</div>

<div data-mb-exercise="ch36-ex02">

取 $p=2,r=2,s=3$。求 $\mathbb E\det C$ 和 $\mathbb E\operatorname{tr}C$。它们是否必须满足 $\mathbb E\det C=(\mathbb E\operatorname{tr}C/2)^2$？

</div>

<div data-mb-exercise="ch36-ex03">

当 $p=3$、$T$ 对角元为 $2,3,5$ 时，列出合同变换对三个实对角量和三个复非对角量的 Jacobian 因子，并核对总积。

</div>

<div data-mb-exercise="ch36-ex04">

对 $p=2,r=4,s=3$，求 $\mathbb E\det(I-C)$。解释交换两块行数后，为什么同一个数是新比例矩阵的平均行列式。

</div>

<div data-mb-exercise="ch36-ex05">

取 $p=5,r=3,s=4$，仍由相同的独立高斯矩阵构造。证明 $T$ 几乎必然正定，数出 $C$ 中强制等于零、强制等于一及严格介于其间的根数。

</div>
