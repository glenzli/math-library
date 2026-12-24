# 第八十七章　复对称矩阵的 Takagi 分解

实对称矩阵可以用一组实正交特征向量进行对角化，而复对称矩阵仅满足转置对称，并不需要等于自己的共轭转置。它们通常没有实谱，甚至也不一定能相似对角化。但是如果把同一酉矩阵作用在两个对称的坐标槽位，即考虑酉合同而不是酉相似，仍然存在十分漂亮的标准形。本章用一个反线性算子把复对称条件转换为正半定谱问题，从而解释标准形中的非负实数为何恰好是奇异值，而非通常的特征值。

## 87.1 复对称、Hermitian 与酉合同

固定整数 $n\ge1$，在 $\mathbb C^n$ 使用标准 Hermitian 内积 $\langle x,y\rangle=x^*y$。实复共轭记为上划线，普通转置记为 $^\top$，共轭转置记为 $^*$。

复矩阵 $A$ 称为复对称矩阵，若 $A^\top=A$；它称为 Hermitian 矩阵，若 $A^*=A$。这两个条件不同。例如单条目矩阵 $(i)$ 是复对称的，但不是 Hermitian。若 $U$ 为酉矩阵，$U^*U=I$，则矩阵分解
$$
A=U\Sigma U^\top
\tag{87.1}
$$
称为酉合同标准形的一种写法，等价于 $\Sigma=U^*A\bar U$。其中左右矩阵并不是互逆的一对（除非有进一步条件），因此 $\Sigma$ 一般不保留 $A$ 的特征值。

但这种合同保留奇异值，因为 $U$ 与 $U^\top$ 都是酉矩阵，且
$$
AA^*=U\Sigma U^\top\bar U\Sigma^*U^*
=U\Sigma\Sigma^*U^*.
$$
故若 $\Sigma$ 是非负实对角矩阵，其对角元必为奇异值。

## 87.2 反线性算子的平方

对复对称矩阵 $A$，定义反线性映射
$$
T(x)=A\bar x.
$$
它满足 $T(\alpha x+\beta y)=\bar\alpha T(x)+\bar\beta T(y)$，不同于普通复线性算子。复对称性给出 $A^*=\bar A$，所以
$$
T^2x=A\bar A x=AA^*x.
\tag{87.2}
$$
右侧是普通 Hermitian 正半定矩阵的作用。设 $P=AA^*$。由 Hermitian 谱定理，$\mathbb C^n$ 是 $P$ 的各个不同非负实特征值 $\sigma^2$ 的正交特征空间 $E_\sigma$ 的直和，其中 $\sigma\ge0$。

因为 $P=T^2$，且 $T^2T=TT^2$，若 $Px=\sigma^2x$，则 $P(Tx)=T(Px)=\sigma^2Tx$（$\sigma^2$ 为实数），所以 $T$ 保持每个 $E_\sigma$。更进一步，对于任意 $x,y$，
$$
\begin{aligned}
\langle Tx,Ty\rangle
&=x^\top A^*A\bar y\\
&=x^\top\overline{AA^*}\bar y\\
&=\overline{\langle x,Py\rangle}.
\end{aligned}
\tag{87.3}
$$
其中第二步使用 $\overline{AA^*}=\bar A A^\top=\bar A A=A^*A$。因此在 $E_0$ 上，$\|Tx\|^2=0$，故 $T=0$。在 $\sigma>0$ 的特征空间 $E_\sigma$ 上，令 $J=T/\sigma$，则
$$
J^2=I,\qquad
\langle Jx,Jy\rangle=\overline{\langle x,y\rangle}.
\tag{87.4}
$$
也就是说，$J$ 是反线性的保长度对合，并具有共轭内积的性质。

## 87.3 Takagi 定理

先证明 (87.4) 中的反线性对合允许选取固定向量组成的复正交归一基。

**引理 87.1。** 设复有限维内积空间 $E$ 上有反线性映射 $J$，满足 (87.4)。则存在 $E$ 的一组复正交归一基，其中每个向量均被 $J$ 固定。

**证明。** 令 $E_{\mathbb R}=\{u\in E:Ju=u\}$。它是实线性子空间。对任意 $x\in E$，令
$$
u=(x+Jx)/2,\qquad v=(x-Jx)/(2i).
$$
由反线性和 $J^2=I$，可直接验证 $Ju=u,Jv=v$，且 $x=u+iv$。若 $u,v$ 都被固定且 $u+iv=0$，再作用 $J$ 得 $u-iv=0$，相减知 $v=0,u=0$。所以这个表示唯一，$\dim_{\mathbb R} E_{\mathbb R}=\dim_{\mathbb C} E$。

对 $u,v\in E_{\mathbb R}$，由 (87.4) 有 $\langle u,v\rangle=\overline{\langle u,v\rangle}$，即内积为实数。在此实内积空间应用 Gram–Schmidt，可以得到实正交归一基；由 $E=E_{\mathbb R}+iE_{\mathbb R}$，这组基同时是 $E$ 的复正交归一基。$\square$

**定理 87.2（Takagi 分解）。** 任意复对称矩阵 $A$ 可写为
$$
A=U\Sigma U^\top,
\qquad U^*U=I,\qquad
\Sigma=\operatorname{diag}(\sigma_1,\ldots,\sigma_n),\quad\sigma_j\ge0.
$$
对角元 $\sigma_j$ 恰是 $A$ 的奇异值（包含零值及其重数）。

**证明。** 按 87.2 节的分解，对每个 $\sigma>0$，在 $E_\sigma$ 内应用引理 87.1，选取满足 $T u=\sigma u$ 的正交归一基。在 $E_0$ 内任取一组正交归一基，此时同样有 $Tu=0$。拼接全体特征空间的基得到酉矩阵 $U$，其第 $j$ 列 $u_j$ 满足
$$
A\bar u_j=\sigma_ju_j.
$$
合并成矩阵等式 $A\bar U=U\Sigma$，再右乘 $U^\top$ 即得 (87.1)，因为 $\bar U U^\top=I$。每个 $\sigma_j^2$ 本来就是 $AA^*$ 的特征值，故这些 $\sigma_j$ 按重数正是奇异值。$\square$

这条分解也表明在给定正奇异值的特征空间中，不能任意乘列向量以复相位而保持正对角元不变。若某个 $\sigma>0$ 重数为一，且单位向量 $u$ 满足 $T u=\sigma u$，则同一空间中的另一个单位向量为 $\eta u$（$|\eta|=1$）；其满足同一等式当且仅当 $\bar\eta=\eta$，即 $\eta=\pm1$。重数更大时，对应基的实正交变化仍保留同样的等式。

## 87.4 一个并不相似对角化的例子

取 $v=(1,i)^\top$，则
$$
A=vv^\top=\begin{pmatrix}1&i\\i&-1\end{pmatrix}
$$
是非零复对称矩阵。因为 $v^\top v=1+i^2=0$，$A^2=v(v^\top v)v^\top=0$，因此不能普通相似对角化。然而令 $u=v/\sqrt2$，$w=(1,-i)^\top/\sqrt2$，二者正交归一。用 $U=(u,w)$，便有
$$
A=2uu^\top
=U\begin{pmatrix}2&0\\0&0\end{pmatrix}U^\top.
$$
这恰展示了 Takagi 分解相对普通谱的不同意义：该矩阵的普通特征值全为零，但奇异值分别为 $2,0$。

## 习题

<div data-mb-exercise="ch87-ex01">

**87.1** 为单条目复对称矩阵 $(3+4i)$ 构造 Takagi 分解，求非负对角元和一个单位模复数因子，并逐项验证乘积。

</div>

<div data-mb-exercise="ch87-ex02">

**87.2** 对实对称矩阵 $A=\operatorname{diag}(-2,3)$（视为复对称矩阵），给出 Takagi 分解并比较其非负对角元与原来的实特征值。

</div>

<div data-mb-exercise="ch87-ex03">

**87.3** 对 $A=\begin{pmatrix}0&2\\2&0\end{pmatrix}$，从它的正、负特征向量出发构造一个酉矩阵 $U$，使 $A=U\operatorname{diag}(2,2)U^\top$，并验证乘积。

</div>

<div data-mb-exercise="ch87-ex04">

**87.4** 对 $A=\begin{pmatrix}1&i\\i&-1\end{pmatrix}$，直接计算 $AA^*$ 的特征值、$A^2$ 和秩，再构造一个 Takagi 分解。

</div>

<div data-mb-exercise="ch87-ex05">

**87.5** 设 $\sigma>0$ 在 $AA^*$ 中对应的特征空间为一维，取单位向量 $u$ 满足 $A\bar u=\sigma u$。证明任意同空间中满足相同等式的单位向量只能是 $u$ 或 $-u$，并说明在 $\sigma=0$ 时结论为何不同。

</div>
