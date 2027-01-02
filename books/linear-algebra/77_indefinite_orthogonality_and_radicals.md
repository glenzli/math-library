# 第七十七章　对称双线性型的正交补与根空间

平面上的对称双线性型 $b((x,y),(u,v))=xu-yv$ 不是正定内积。例如非零向量 $(1,1)$ 和自身正交，因此该直线与其正交补不能构成整个平面的直和。对称双线性型仍定义正交性，但非正定情形下原有内积空间的正交分解定理不再普遍成立。本章建立允许退化的对称型的正交补维数及和交公式，证明正交直和存在的充要条件，推导正交投影与惯性的关系。

## 77.1 根空间与正交补的维数

固定有限维实向量空间 $V$，维数 $n$，以及对称双线性型 $b:V\times V\to\mathbb R$。定义
$$
R=\{v\in V:b(v,x)=0\text{ 对所有 }x\in V\}.
$$
它是 $b$ 的根空间（也称零空间、radical；这里不是指多项式的根）。若 $R=0$，称 $b$ 为非退化型。对任意线性子空间 $U\subseteq V$，定义
$$
U^\perp=\{v\in V:b(v,u)=0\text{ 对所有 }u\in U\}.
$$
由定义可知 $R\subseteq U^\perp$，且 $U^\perp$ 是线性子空间。限制在 $U$ 上的双线性型的根空间是
$$
\operatorname{rad}(b|_{U\times U})=U\cap U^\perp,
$$
不必等于 $U\cap R$：向量与 $U$ 内所有向量正交，未必与整个 $V$ 正交。

**定理 77.1（正交补的维数公式）。** 对任意 $U$，
$$
\dim U^\perp=n-\dim U+\dim(U\cap R).
\tag{77.1}
$$

**证明。** 定义线性映射 $T:V\to U^*$ 为 $(Tv)(u)=b(v,u)$。其核是 $U^\perp$。定义 $S:U\to V^*$ 为 $(Su)(v)=b(v,u)$，其核是 $U\cap R$，此处利用 $b$ 的对称性。若在 $V,U$ 中分别取基并在对偶空间取相应的对偶基，那么 $T,S$ 的矩阵互为转置，故秩相等。由秩与零度定理，
$$
n-\dim U^\perp=\operatorname{rank}T=\operatorname{rank}S
=\dim U-\dim(U\cap R).
$$
整理即得 (77.1)。$\square$

对非退化型，$R=0$，公式简化为 $\dim U^\perp=n-\dim U$；但这不足以推出 $V=U\oplus U^\perp$。

## 77.2 双重正交补与和交公式

**定理 77.2（双重正交补）。** 对任意子空间 $U$，
$$
(U^\perp)^\perp=U+R.
\tag{77.2}
$$

**证明。** 对称性给出 $U\subseteq(U^\perp)^\perp$，由根空间定义知其亦包含于双重正交补，所以 $U+R\subseteq(U^\perp)^\perp$。将公式 (77.1) 用于 $U^\perp$，又因 $U^\perp\cap R=R$，得到
$$
\begin{aligned}
\dim (U^\perp)^\perp
&=n-\dim U^\perp+\dim R\\
&=\dim U-\dim(U\cap R)+\dim R\\
&=\dim(U+R).
\end{aligned}
$$
由包含关系及维数相等得等式。$\square$

对于两个子空间 $U,W$，向量与 $U+W$ 正交当且仅当分别与 $U,W$ 正交，因此
$$
(U+W)^\perp=U^\perp\cap W^\perp.
\tag{77.3}
$$
若 $b$ 非退化，由 (77.3) 应用于 $U^\perp,W^\perp$，以及 (77.2) 的非退化情形，得 $(U^\perp+W^\perp)^\perp=U\cap W$。再取正交补并应用 (77.2)，得到
$$
(U\cap W)^\perp=U^\perp+W^\perp.
\tag{77.4}
$$
退化情形中，(77.4) 一般不成立。例如在 $\mathbb R^2$ 上取 $b((x,y),(u,v))=xu$，则 $R=\operatorname{span}(e_2)$。令 $U=\operatorname{span}(e_1)$、$W=\operatorname{span}(e_1+e_2)$，二者交为零，但 $U^\perp=W^\perp=R$，于是 $(U\cap W)^\perp=V$，而正交补之和为 $R$。

## 77.3 正交直和与投影的存在条件

**定理 77.3（正交直和判据）。** 对任意子空间 $U$，有 $V=U\oplus U^\perp$ 当且仅当限制型 $b|_{U\times U}$ 非退化。

**证明。** 若正交直和成立，$U\cap U^\perp=0$，即限制型非退化。反之，若交为零，则 $U\cap R=0$，因为 $R\subseteq U^\perp$。由 (77.1) 得 $\dim U^\perp=n-\dim U$，结合交空间为零可知二者之和维数为 $n$，故为直和。$\square$

这一判据不要求环境空间 $V$ 上的双线性型非退化。例如 $b$ 具有矩阵 $\operatorname{diag}(1,-1,0)$ 时，正定直线 $\operatorname{span}(e_1)$ 与其正交补 $\operatorname{span}(e_2,e_3)$ 仍互补。

若在 $\mathbb R^n$ 中用实对称矩阵 $A$ 表示 $b$，令 $U$ 的基向量组成的列矩阵为满列秩的 $M\in\mathbb R^{n\times k}$，其中 $k=\dim U\ge1$。限制矩阵为 $G=M^\top AM$。在 $G$ 可逆的条件下，将向量 $v$ 写成 $Mc+(v-Mc)$，并要求第二项属于 $U^\perp$，等价于
$$
M^\top A(v-Mc)=0\quad\Longleftrightarrow\quad
Gc=M^\top Av.
$$
故沿 $U^\perp$ 向 $U$ 的投影矩阵是
$$
P=M(M^\top AM)^{-1}M^\top A.
\tag{77.5}
$$
该投影满足 $P^2=P$、$\operatorname{im}P=U$、$\ker P=U^\perp$，并满足 $P^\top A=AP$。由 $G^\top=G$ 和式 (77.5)，有 $P^2=MG^{-1}GG^{-1}M^\top A=P$，且 $PM=M$，因此像空间恰为 $U$。因 $M$ 满列秩且 $G$ 可逆，有 $Pv=0$ 当且仅当 $M^\top Av=0$，即 $v\in U^\perp$。又 $P^\top A=AMG^{-1}M^\top A=AP$。若 $U=0$，相应投影为零。若 $A$ 不是正定矩阵，公式并不意味着 $Pv$ 是欧氏最近点，也不意味着二次型意义下的最近点一定存在。

## 77.4 正交直和的惯性

记对称实型的惯性三元组为 $(p,q,r)$（正、负、零平方项数）。若有直和 $V=U\oplus W$ 且 $b(U,W)=0$，则 $U,W$ 各自的基合并为一组基，$b$ 在该基下的矩阵为块对角矩阵。因此分别对角化两个限制型，再合并两组标准形对应的基，利用第十章的惯性律得
$$
\operatorname{inertia}(b)
=\operatorname{inertia}(b|_{U\times U})
+\operatorname{inertia}(b|_{W\times W}),
$$
右侧按惯性三元组的三个分量相加。当 $W=U^\perp$ 且 $U$ 上的限制型非退化时，根空间包含于 $W$，$W$ 的惯性可直接由总惯性减去 $U$ 的惯性。

例如在 $A=\operatorname{diag}(1,-1,1)$ 下，$U=\operatorname{span}(e_1+e_3,e_2)$ 的限制矩阵为 $\operatorname{diag}(2,-1)$。其正交补为 $\operatorname{span}(e_1-e_3)$，在该补空间上的二次型取值为 $2$ 倍坐标平方。对应惯性分别为 $(1,1,0)$ 和 $(1,0,0)$，相加为 $(2,1,0)$。

## 习题

<div data-mb-exercise="ch77-ex01">

**77.1** 在 $\mathbb R^3$ 上取 $A=\operatorname{diag}(1,-1,0)$，令 $U=\operatorname{span}(e_1+e_2,e_3)$。求 $R,U^\perp,U\cap U^\perp$，验证 (77.1) 和 (77.2)，并判断能否构成正交直和。

</div>

<div data-mb-exercise="ch77-ex02">

**77.2** 沿用 77.1 的双线性型，但取 $U=\operatorname{span}(e_1)$。计算正交补、双重正交补和投影矩阵，说明环境型退化为何不妨碍这次正交直和。

</div>

<div data-mb-exercise="ch77-ex03">

**77.3** 在 $A=\operatorname{diag}(1,-1,1)$ 的环境中，取 $U=\operatorname{span}(e_1+e_2)$。求正交补及其维数，验证维数和等于环境维数却仍不构成直和。

</div>

<div data-mb-exercise="ch77-ex04">

**77.4** 在 $A=\operatorname{diag}(1,-1,1)$ 下取 $U=\operatorname{span}(e_1+e_3,e_2)$。计算正交投影矩阵与正交补，并验证惯性三元组按正交直和相加。

</div>

<div data-mb-exercise="ch77-ex05">

**77.5** 在 $\mathbb R^2$ 上取 $A=\operatorname{diag}(1,0)$，令 $U=\operatorname{span}(e_1),W=\operatorname{span}(e_1+e_2)$。分别计算 $(U+W)^\perp$、$U^\perp\cap W^\perp$、$(U\cap W)^\perp$ 和 $U^\perp+W^\perp$，比较两条和交公式。

</div>
