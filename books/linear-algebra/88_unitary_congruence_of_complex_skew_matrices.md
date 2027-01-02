# 第八十八章　复反对称矩阵的酉合同标准形与奇异值配对

复反对称矩阵所定义的反线性算子的平方是负半定矩阵。在正奇异值对应的特征空间中，相应归一化反线性等距算子具有平方为负恒等的结构。本章由此构造两两正交的基向量对，证明复反对称矩阵的酉合同标准形，并导出秩为偶数及正奇异值成对出现的结论。

## 88.1 反对称矩阵的反线性结构

设 $A\in\mathbb C^{n\times n}$ 满足 $A^\top=-A$，定义 $T(x)=A\bar x$、$P=AA^*$。因为 $A^*=-\bar A$，有
$$
T^2=-P.
\tag{88.1}
$$
又 $\overline P=\bar A A^\top=-\bar A A=A^*A$，因此对任意 $x,y$，
$$
\langle Tx,Ty\rangle
=x^\top A^*A\bar y
=\overline{\langle x,Py\rangle}.
\tag{88.2}
$$
矩阵 $P$ 是 Hermitian 正半定的，由其非负特征值 $\sigma^2$ 对应的正交特征空间 $E_\sigma$ 给出正交直和分解。由 $P=-T^2$，$T$ 与 $P$ 交换（此处交换性指映射复合相等，其中一个映射为反线性）；所以对 $x\in E_\sigma$，$P(Tx)=T(Px)=\sigma^2Tx$，其中 $\sigma^2$ 为实数，故 $T$ 保持每个 $E_\sigma$。

若 $\sigma=0$，由式 (88.2) 得 $\|Tx\|^2=0$ 对每个 $x\in E_0$ 成立，因此 $T$ 在 $E_0$ 上为零。若 $\sigma>0$，将 $J=T/\sigma$ 限制在 $E_\sigma$，则
$$
J^2=-I,\qquad\langle Jx,Jy\rangle=\overline{\langle x,y\rangle}.
\tag{88.3}
$$
与上一章的情形相区别，此处 $J^2$ 为负恒等算子。若某个非零 $u$ 满足 $Ju=u$，再次作用得 $-u=u$，故不存在非零不动向量。

## 88.2 反线性等距算子的二维正交对

**引理 88.1（平方为负恒等的反线性等距算子）。** 若 $E$ 为复有限维内积空间，并有反线性映射 $J$ 满足 (88.3)，则 $E$ 有一组正交归一基，按相邻的两个基向量分组，每组为 $(u,v)$ 且 $Ju=v,Jv=-u$。特别地 $\dim_{\mathbb C}E$ 为偶数。

**证明。** 若 $E=0$，取空基。否则取单位向量 $u$，令 $v=Ju$，则 $v$ 也为单位向量，由 (88.3) 得 $Jv=-u$。为证明二者正交，计算
$$
\langle Ju,Jv\rangle
=\langle v,-u\rangle=-\langle v,u\rangle
$$
由 (88.3)，左侧又等于 $\overline{\langle u,v\rangle}=\langle v,u\rangle$。故 $\langle v,u\rangle=0$。所以 $u,v$ 正交归一，其张成的复二维空间 $H$ 在 $J$ 下不变。

若 $x\in H^\perp$，对任意 $h\in H$ 可写 $h=Jh'$（$h'\in H$，因为 $J$ 在 $H$ 上可逆）。因此
$$
\langle Jx,h\rangle=\langle Jx,Jh'\rangle
=\overline{\langle x,h'\rangle}=0.
$$
所以 $H^\perp$ 亦在 $J$ 下不变，并且限制映射仍满足 (88.3)。在维数减二的正交补中迭代此构造，非零剩余子空间仍可构造两个正交归一向量，故终止时剩余空间为零。所得基按二维正交对分组，故空间维数为偶数。$\square$

## 88.3 复反对称矩阵的标准形

**定理 88.2（酉合同下的二维反对称标准块）。** 对任意复反对称矩阵 $A$，存在酉矩阵 $U$、整数 $\ell$（$0\le2\ell\le n$）及正实数 $\sigma_1,\ldots,\sigma_\ell$，使
$$
A=UBU^\top,\qquad
B=\operatorname{diag}(H_{\sigma_1},\ldots,H_{\sigma_\ell},0_{n-2\ell}),
\quad H_\sigma=\begin{pmatrix}0&-\sigma\\\sigma&0\end{pmatrix}.
\tag{88.4}
$$
其中每个正奇异值按成对形式出现；剩余奇异值为零。允许 $\ell=0$（此时 $A=0$），也允许零块的尺寸为零。

**证明。** 对每个正奇异空间 $E_\sigma$，令 $J=T/\sigma$，由引理 88.1 选取正交归一基的成对向量 $(u,v)$。则
$$
Tu=\sigma v,\qquad Tv=-\sigma u.
$$
在 $E_0$ 中选取任意正交归一基，$T$ 在这些向量上为零。合并各特征空间的基得到酉矩阵 $U$，逐列写成矩阵等式得 $A\bar U=UB$，其中每对基向量对应标准块 $H_\sigma$，零空间对应零块。右乘 $U^\top$ 得所需分解。

又每个 $H_\sigma H_\sigma^*=\sigma^2 I_2$，故 $BB^*$ 的两个相关特征值都为 $\sigma^2$。由 $AA^*=UBB^*U^*$，这些即是 $A$ 的正奇异值的平方，均按成对形式出现；其余为零。$\square$

于是 $\operatorname{rank} A=2\ell$ 是偶数。特别地，若 $n$ 为奇数，$\operatorname{rank}A$ 至多为 $n-1$，矩阵不可逆。亦可由 $\det A=\det A^\top=\det(-A)=(-1)^n\det A$ 直接推出奇数阶反对称矩阵行列式为零，而上述标准形还给出任意阶数的秩为偶数及正奇异值成对的结论。

## 88.4 酉合同实例与酉相似的区别

取
$$
A=\begin{pmatrix}0&-3&-4\\3&0&0\\4&0&0\end{pmatrix}.
$$
该实反对称矩阵亦为复反对称矩阵。取 $u=e_1$，有 $Tu=Au=(0,3,4)^\top$，令 $v=(0,3/5,4/5)^\top$ 得 $Tu=5v$，且直接计算 $Tv=-5u$。再令 $w=(0,-4/5,3/5)^\top$，可验证 $Tw=0$。这三个向量构成标准正交基，按列组成 $U$ 后有
$$
U^*A\bar U=\begin{pmatrix}0&-5&0\\5&0&0\\0&0&0\end{pmatrix}.
$$
因此秩为二，奇异值为 $5,5,0$。

这里的结论针对酉合同，并非酉相似。对实反对称矩阵采用实正交基变换时，普通转置等于逆矩阵，所以两种矩阵变换在上述实例中一致；对于一般复反对称矩阵，不能由标准块的特征值直接推断原矩阵的特征值。例如
$$
A=\begin{pmatrix}0&-i\\i&0\end{pmatrix}
$$
满足 $A^\top=-A$，同时又是 Hermitian，其普通特征值为 $\pm1$。取 $U=\operatorname{diag}(1,i)$，有 $A=UH_1U^\top$，而 $H_1$ 的普通特征值为 $\pm i$。酉合同所保持的是奇异值 $1,1$，而不是普通谱。

## 习题

<div data-mb-exercise="ch88-ex01">

**88.1** 对 $A=\begin{pmatrix}0&-3i\\3i&0\end{pmatrix}$，求一个酉矩阵 $U$ 使 $A=UH_3U^\top$，验证其奇异值与普通特征值分别是什么。

</div>

<div data-mb-exercise="ch88-ex02">

**88.2** 对 $A=\begin{pmatrix}0&-3&-4\\3&0&0\\4&0&0\end{pmatrix}$，从单位向量 $u=e_1$ 出发，按引理构造 $v,w$，求完整酉合同块形，并直接核对三个向量的正交性。

</div>

<div data-mb-exercise="ch88-ex03">

**88.3** 证明任意奇数阶复反对称矩阵不可逆。再利用定理 88.2，说明为何不仅奇数阶不可逆，而且任何阶数的反对称矩阵都不会有奇数秩。

</div>

<div data-mb-exercise="ch88-ex04">

**88.4** 令 $A=\operatorname{diag}(H_2,H_1,0)$ 为五阶块对角反对称矩阵，显式计算 $AA^*$、全部奇异值、秩及核的维数，核对标准形的结论。

</div>

<div data-mb-exercise="ch88-ex05">

**88.5** 设 $A^\top=-A$，$\sigma>0$ 是一个奇异值，$u$ 是 $AA^*$ 对应 $\sigma^2$ 特征空间内的单位向量。证明 $v=A\bar u/\sigma$ 是与 $u$ 正交的单位向量，并满足 $A\bar v=-\sigma u$。说明不能改为 $A\bar u=\sigma u$ 逐向量选基的原因。

</div>
