# 第八十七章　复对称矩阵的酉合同与 Takagi 分解

复对称矩阵仅满足转置对称条件，一般并非 Hermitian 矩阵，故不一定具有实谱或可相似对角化。Takagi 分解在酉合同下将复对称矩阵化为非负实对角矩阵。本章利用相关反线性算子与 Hermitian 半正定矩阵的谱分解证明该定理，并刻画所得对角元为原矩阵的奇异值。

## 87.1 复对称、Hermitian 与酉合同

固定整数 $n\ge1$，在 $\mathbb C^n$ 使用标准 Hermitian 内积 $\langle x,y\rangle=x^*y$。复共轭记为上划线，普通转置记为 $^\top$，共轭转置记为 $^*$。

复矩阵 $A$ 称为复对称矩阵，若 $A^\top=A$；它称为 Hermitian 矩阵，若 $A^*=A$。这两个条件不等价。例如一阶矩阵 $(i)$ 是复对称的，但不是 Hermitian。若 $U$ 为酉矩阵，$U^*U=I$，则矩阵分解
$$
A=U\Sigma U^\top
\tag{87.1}
$$
称为酉合同标准形的一种写法，等价于 $\Sigma=U^*A\bar U$。左右因子一般不互为逆矩阵，因此 $\Sigma$ 一般不具有与 $A$ 相同的特征值。

该酉合同保持奇异值，因为 $U$ 与 $U^\top$ 都是酉矩阵，且
$$
AA^*=U\Sigma U^\top\bar U\Sigma^*U^*
=U\Sigma\Sigma^*U^*.
$$
故若 $\Sigma$ 是非负实对角矩阵，其对角元即为奇异值。

## 87.2 反线性算子及其谱分解

对复对称矩阵 $A$，定义反线性映射
$$
T(x)=A\bar x.
$$
它满足 $T(\alpha x+\beta y)=\bar\alpha T(x)+\bar\beta T(y)$，该映射为反线性映射。复对称性给出 $A^*=\bar A$，所以
$$
T^2x=A\bar A x=AA^*x.
\tag{87.2}
$$
右侧为 Hermitian 半正定矩阵的作用。设 $P=AA^*$。由 Hermitian 谱定理，$\mathbb C^n$ 是 $P$ 的各个不同非负实特征值 $\sigma^2$ 的正交特征空间 $E_\sigma$ 的直和，其中 $\sigma\ge0$。

因为 $P=T^2$，且 $T^2T=TT^2$，若 $Px=\sigma^2x$，则 $P(Tx)=T(Px)=\sigma^2Tx$（$\sigma^2$ 为实数），所以 $T$ 保持每个 $E_\sigma$。此外，对于任意 $x,y$，
$$
\begin{aligned}
\langle Tx,Ty\rangle
&=x^\top A^*A\bar y\\
&=x^\top\overline{AA^*}\bar y\\
&=\overline{\langle x,Py\rangle}.
\end{aligned}
\tag{87.3}
$$
其中第二步使用 $\overline{AA^*}=\bar A A^\top=\bar A A=A^*A$。在 $E_0$ 上有 $\|Tx\|^2=0$，故 $T=0$。在 $\sigma>0$ 的特征空间 $E_\sigma$ 上，令 $J=T/\sigma$，则
$$
J^2=I,\qquad
\langle Jx,Jy\rangle=\overline{\langle x,y\rangle}.
\tag{87.4}
$$
即 $J$ 是反线性的对合，保持范数，且内积变换为原内积的共轭。

## 87.3 Takagi 定理

先证明 (87.4) 中的反线性对合具有由不动向量组成的复标准正交基。

**引理 87.1（反线性对合的不动向量基）。** 设复有限维内积空间 $E$ 上有反线性映射 $J$，满足 (87.4)。则存在 $E$ 的一组复标准正交基，其中每个向量均被 $J$ 固定。

**证明。** 令 $E_{\mathbb R}=\{u\in E:Ju=u\}$。它是实线性子空间。对任意 $x\in E$，令
$$
u=(x+Jx)/2,\qquad v=(x-Jx)/(2i).
$$
由反线性和 $J^2=I$，可直接验证 $Ju=u,Jv=v$，且 $x=u+iv$。若 $u,v$ 均为不动向量且 $u+iv=0$，对该等式作用 $J$ 得 $u-iv=0$，两式相减得 $v=0,u=0$。所以这个表示唯一，实线性映射 $E_{\mathbb R}\oplus E_{\mathbb R}\to E$（视 $E$ 为实向量空间），$(u,v)\mapsto u+iv$ 为同构。由 $\dim_{\mathbb R} E=2\dim_{\mathbb C} E$，得 $\dim_{\mathbb R} E_{\mathbb R}=\dim_{\mathbb C} E$。

对 $u,v\in E_{\mathbb R}$，由 (87.4) 有 $\langle u,v\rangle=\overline{\langle u,v\rangle}$，即内积为实数。在该实内积空间中实施 Gram–Schmidt，可以得到实正交归一基；由 $E=E_{\mathbb R}+iE_{\mathbb R}$，这组基同时是 $E$ 的复标准正交基。$\square$

**定理 87.2（Takagi 分解）。** 任意复对称矩阵 $A$ 可写为
$$
A=U\Sigma U^\top,
\qquad U^*U=I,\qquad
\Sigma=\operatorname{diag}(\sigma_1,\ldots,\sigma_n),\quad\sigma_j\ge0.
$$
对角元 $\sigma_j$ 恰是 $A$ 的奇异值（包含零值及其重数）。

**证明。** 按 87.2 节的分解，对每个 $\sigma>0$，在 $E_\sigma$ 内应用引理 87.1，选取满足 $T u=\sigma u$ 的正交归一基。在 $E_0$ 内任取一组正交归一基，此时同样有 $Tu=0$。合并各特征空间的基得到酉矩阵 $U$，其第 $j$ 列 $u_j$ 满足
$$
A\bar u_j=\sigma_ju_j.
$$
将各列关系表示为矩阵等式 $A\bar U=U\Sigma$，再右乘 $U^\top$ 即得 (87.1)，因为 $\bar U U^\top=I$。各 $\sigma_j^2$ 均为 $AA^*$ 的特征值，故这些 $\sigma_j$ 按重数计即为奇异值。$\square$

对于同一正奇异值的特征空间，保持给定正对角元的酉合同基受到反线性关系的限制。若某个 $\sigma>0$ 重数为一，且单位向量 $u$ 满足 $T u=\sigma u$，则同一空间中的任意单位向量可表示为 $\eta u$（$|\eta|=1$）；其满足同一等式当且仅当 $\bar\eta=\eta$，即 $\eta=\pm1$。若重数大于一，由固定向量基引理，其中满足 $Tu=\sigma u$ 的向量构成该特征空间的一个实形式。任取该实形式的两组标准正交基，它们之间的换基矩阵为实正交矩阵，反之实正交换基保持上述反线性关系。此处仅比较同一正奇异值的子空间。

## 87.4 非可对角化复对称矩阵的实例

取 $v=(1,i)^\top$，则
$$
A=vv^\top=\begin{pmatrix}1&i\\i&-1\end{pmatrix}
$$
是非零复对称矩阵。因为 $v^\top v=1+i^2=0$，$A^2=v(v^\top v)v^\top=0$，因此不能相似对角化。另一方面，取 $u=v/\sqrt2$，$w=(1,-i)^\top/\sqrt2$，二者正交归一。令 $U=(u,w)$，则
$$
A=2uu^\top
=U\begin{pmatrix}2&0\\0&0\end{pmatrix}U^\top.
$$
该例表明 Takagi 对角元与普通特征值不同：该矩阵的普通特征值全为零，但奇异值分别为 $2,0$。

## 习题

<div data-mb-exercise="ch87-ex01">

**87.1** 为一阶复对称矩阵 $(3+4i)$ 构造 Takagi 分解，求非负对角元和一个单位模复数因子，并逐项验证乘积。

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
