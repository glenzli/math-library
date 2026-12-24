# 第八十八章　复反对称矩阵的酉合同与奇异值成对

上一章显示，复对称矩阵的反线性算子平方为正半定矩阵，这使它的正奇异空间可以选择逐个固定的向量。若改用转置反对称条件，相关平方的符号恰好反过来；正奇异空间中不再有这样的固定向量，取而代之的是必须两两出现的正交方向。由此可以在保持 Hermitian 内积的酉合同下构造二维标准块，并进一步理解为什么复反对称矩阵的秩必为偶数，以及非零奇异值必成对出现。

## 88.1 反对称矩阵的反线性结构

设 $A\in\mathbb C^{n\times n}$ 满足 $A^\top=-A$，定义 $T(x)=A\bar x$、$P=AA^*$。因为 $A^*=-\bar A$，有
$$
T^2=-P.
\tag{88.1}
$$
同样，$\overline P=\bar A A^\top=-\bar A A=A^*A$，因此对任意 $x,y$，
$$
\langle Tx,Ty\rangle
=x^\top A^*A\bar y
=\overline{\langle x,Py\rangle}.
\tag{88.2}
$$
矩阵 $P$ 是 Hermitian 正半定的，因而有按非负特征值 $\sigma^2$ 分解的正交特征空间 $E_\sigma$。由 $P=-T^2$，$T$ 与 $P$ 交换（其组成是反线性与线性的映射，等式按映射复合解释）；所以 $T$ 保持每个 $E_\sigma$。

若 $\sigma=0$，式 (88.2) 给 $\|Tx\|^2=0$ 对每个 $x\in E_0$ 成立，因此 $T$ 在 $E_0$ 上为零。若 $\sigma>0$，令 $J=T/\sigma$ 限制到 $E_\sigma$，则
$$
J^2=-I,\qquad\langle Jx,Jy\rangle=\overline{\langle x,y\rangle}.
\tag{88.3}
$$
与上一章相比，决定差异的是 $J^2$ 的负号。若某个非零 $u$ 满足 $Ju=u$，再作用一次会得 $-u=u$，所以这样的固定向量不存在。

## 88.2 由一个单位向量构造一对正交方向

**引理 88.1。** 若 $E$ 为复有限维内积空间，并有反线性映射 $J$ 满足 (88.3)，则 $E$ 有一组正交归一基，按相邻两列分组，每组为 $(u,v)$ 且 $Ju=v,Jv=-u$。特别地 $\dim_{\mathbb C}E$ 为偶数。

**证明。** 若 $E=0$，取空基。否则取单位向量 $u$，令 $v=Ju$，则 $v$ 也为单位向量，由 (88.3) 得 $Jv=-u$。要证明二者正交，计算
$$
\langle Ju,Jv\rangle
=\langle v,-u\rangle=-\langle v,u\rangle
$$
而 (88.3) 又给左侧等于 $\overline{\langle u,v\rangle}=\langle v,u\rangle$。故 $\langle v,u\rangle=0$。所以 $u,v$ 正交归一，其张成的复二维空间 $H$ 被 $J$ 映射到自身。

若 $x\in H^\perp$，对任意 $h\in H$ 可写 $h=Jh'$（$h'\in H$，因为 $J$ 在 $H$ 上可逆）。因此
$$
\langle Jx,h\rangle=\langle Jx,Jh'\rangle
=\overline{\langle x,h'\rangle}=0.
$$
所以 $H^\perp$ 也被 $J$ 保持，并且限制映射依旧满足 (88.3)。在这个维数减少二的空间反复进行上述构造，直到其为零；不能停在一维，因为任一个非零剩余空间都会由同样的 论证 产生两个正交归一向量。所得全基满足要求，偶维性随之成立。$\square$

## 88.3 复反对称矩阵的标准形

**定理 88.2（酉合同下的二维反对称标准块）。** 对任意复反对称矩阵 $A$，存在酉矩阵 $U$ 以及正实数 $\sigma_1,\ldots,\sigma_\ell>0$，使
$$
A=UBU^\top,\qquad
B=\operatorname{diag}(H_{\sigma_1},\ldots,H_{\sigma_\ell},0_{n-2\ell}),
\quad H_\sigma=\begin{pmatrix}0&-\sigma\\\sigma&0\end{pmatrix}.
\tag{88.4}
$$
其中每个正奇异值按成对形式出现；剩余奇异值为零。

**证明。** 对每个正奇异空间 $E_\sigma$，令 $J=T/\sigma$，由引理 88.1 选取正交归一基的成对向量 $(u,v)$。则
$$
Tu=\sigma v,\qquad Tv=-\sigma u.
$$
在 $E_0$ 中选取任意正交归一基，$T$ 在这些向量上为零。拼接各个特征空间的基形成酉矩阵 $U$，将这些关系按列收集得 $A\bar U=UB$，其中成对列对应块 $H_\sigma$，零空间对应零块。右乘 $U^\top$ 得所需分解。

又每个 $H_\sigma H_\sigma^*=\sigma^2 I_2$，故 $BB^*$ 的两个相关特征值都为 $\sigma^2$。由 $AA^*=UBB^*U^*$，这些即是 $A$ 的正奇异值平方，按对出现；其余为零。$\square$

于是 $\operatorname{rank} A=2\ell$ 是偶数。特别地，若 $n$ 为奇数，$\operatorname{rank}A$ 至多为 $n-1$，方阵一定不可逆。还可从 $\det A=\det A^\top=\det(-A)=(-1)^n\det A$ 直接看出奇数阶反对称矩阵行列式为零，但只有上述标准形同时给出了全部秩的偶数约束及奇异值配对。

## 88.4 具体构造与合同的区别

取
$$
A=\begin{pmatrix}0&-3&-4\\3&0&0\\4&0&0\end{pmatrix}.
$$
它为实反对称矩阵，也可视为复反对称。取 $u=e_1$，有 $Tu=Au=(0,3,4)^\top$，令 $v=(0,3/5,4/5)^\top$ 即得 $Tu=5v$，且直接计算 $Tv=-5u$。再令 $w=(0,-4/5,3/5)^\top$，可验证 $Tw=0$。这三个向量正交归一，按列组成 $U$ 后有
$$
U^*A\bar U=\begin{pmatrix}0&-5&0\\5&0&0\\0&0&0\end{pmatrix}.
$$
因此秩为二，奇异值为 $5,5,0$。

这里的结论针对酉合同，而不是酉相似。对实反对称且实正交的换基，普通转置恰等于逆，所以这两个概念在上述具体实例中恰能重合；但对于一般复反对称矩阵，不能由标准块的特征值直接推断原矩阵的特征值。比如
$$
A=\begin{pmatrix}0&-i\\i&0\end{pmatrix}
$$
满足 $A^\top=-A$，同时又是 Hermitian，其普通特征值为 $\pm1$。却令 $U=\operatorname{diag}(1,i)$，有 $A=UH_1U^\top$，而 $H_1$ 的普通特征值为 $\pm i$。合同保留的是这里的奇异值 $1,1$，而不是普通谱。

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
