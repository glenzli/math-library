# 第七十七章　非正定正交补与根空间

平面上的双线性型 $b((x,y),(u,v))=xu-yv$ 不是通常的欧氏内积。例如非零向量 $(1,1)$ 和自身正交，所以它所生成的直线并没有与该直线互补的正交方向。一般的对称双线性型仍然允许讨论正交性、维数和投影，但不能盲目套用正定内积中的全部结论。本章先建立在退化和非正定情形下都正确的正交补公式，再说明什么时候可以恢复熟悉的直和分解与正交投影。

## 77.1 根空间与正交补的维数

固定实有限维向量空间 $V$，维数 $n$，以及对称双线性型 $b:V\times V\to\mathbb R$。定义
$$
R=\{v\in V:b(v,x)=0\text{ 对所有 }x\in V\}.
$$
它是 $b$ 的根空间（也称零空间、radical；这里不是指多项式的根）。若 $R=0$，称 $b$ 为非退化型。对任意线性子空间 $U\subseteq V$，定义
$$
U^\perp=\{v\in V:b(v,u)=0\text{ 对所有 }u\in U\}.
$$
显然 $R\subseteq U^\perp$，且 $U^\perp$ 是线性子空间。注意限制在 $U$ 上的双线性型的根空间是
$$
\operatorname{rad}(b|_{U\times U})=U\cap U^\perp,
$$
不必等于 $U\cap R$：一个向量与 $U$ 内所有向量正交，不必与整个 $V$ 正交。

**定理 77.1。** 对任意 $U$，
$$
\dim U^\perp=n-\dim U+\dim(U\cap R).
\tag{77.1}
$$

**证明。** 定义线性映射 $T:V\to U^*$ 为 $(Tv)(u)=b(v,u)$。其核是 $U^\perp$。定义 $S:U\to V^*$ 为 $(Su)(v)=b(v,u)$，其核是 $U\cap R$，这里用到了 $b$ 的对称性。如果在 $V,U$ 中分别取基并在对偶空间使用对应的对偶基，那么 $T,S$ 的矩阵互为转置，故秩相等。由秩-nullity 公式，
$$
n-\dim U^\perp=\operatorname{rank}T=\operatorname{rank}S
=\dim U-\dim(U\cap R).
$$
整理即得 (77.1)。$\square$

对非退化型，$R=0$，公式简化为 $\dim U^\perp=n-\dim U$；但这仍然不足以推出 $V=U\oplus U^\perp$。

## 77.2 双重正交补与和交公式

**定理 77.2。** 对任意子空间 $U$，
$$
(U^\perp)^\perp=U+R.
\tag{77.2}
$$

**证明。** 对称性给出 $U\subseteq(U^\perp)^\perp$，而根空间显然也包含于右手正交补中，所以 $U+R\subseteq(U^\perp)^\perp$。将公式 (77.1) 用于 $U^\perp$，又因 $U^\perp\cap R=R$，得到
$$
\begin{aligned}
\dim (U^\perp)^\perp
&=n-\dim U^\perp+\dim R\\
&=\dim U-\dim(U\cap R)+\dim R\\
&=\dim(U+R).
\end{aligned}
$$
包含关系和同维性推出等号。$\square$

对于两个子空间 $U,W$，一个向量与 $U+W$ 正交当且仅当分别与 $U,W$ 正交，因此
$$
(U+W)^\perp=U^\perp\cap W^\perp.
\tag{77.3}
$$
若 $b$ 非退化，则利用 (77.2) 对 (77.3) 取双重正交补，也得到
$$
(U\cap W)^\perp=U^\perp+W^\perp.
\tag{77.4}
$$
退化情形中，(77.4) 不一定成立。例如在 $\mathbb R^2$ 上取 $b((x,y),(u,v))=xu$，则 $R=\operatorname{span}(e_2)$。令 $U=\operatorname{span}(e_1)$、$W=\operatorname{span}(e_1+e_2)$，二者交为零，但 $U^\perp=W^\perp=R$，于是 $(U\cap W)^\perp=V$，而其正交补之和仅是 $R$。

## 77.3 何时存在正交直和与投影

**定理 77.3。** 对任意子空间 $U$，有 $V=U\oplus U^\perp$ 当且仅当限制型 $b|_{U\times U}$ 非退化。

**证明。** 若正交直和成立，$U\cap U^\perp=0$，这恰好是限制型非退化。反之，若交为零，则 $U\cap R=0$，因为 $R\subseteq U^\perp$。由 (77.1) 得 $\dim U^\perp=n-\dim U$，结合零交可知二者之和维数为 $n$，故为直和。$\square$

不要求整个 $V$ 非退化。例如 $b$ 具有矩阵 $\operatorname{diag}(1,-1,0)$ 时，正线 $\operatorname{span}(e_1)$ 与其正交补 $\operatorname{span}(e_2,e_3)$ 仍互补。

若在 $\mathbb R^n$ 中用实对称矩阵 $A$ 表示 $b$，令 $U$ 的基的列矩阵为满列秩的 $M\in\mathbb R^{n\times k}$，其中 $k=\dim U\ge1$。限制矩阵为 $G=M^\top AM$。在 $G$ 可逆的条件下，将向量 $v$ 写成 $Mc+(v-Mc)$，并要求第二项属于 $U^\perp$，等价于
$$
M^\top A(v-Mc)=0\quad\Longleftrightarrow\quad
Gc=M^\top Av.
$$
故沿 $U^\perp$ 向 $U$ 的投影矩阵是
$$
P=M(M^\top AM)^{-1}M^\top A.
\tag{77.5}
$$
它满足 $P^2=P$、$\operatorname{im}P=U$、$\ker P=U^\perp$，并满足 $P^\top A=AP$。这些可由 $G^\top=G$ 和式 (77.5) 直接验证。若 $U=0$，相应投影为零。若 $A$ 不是正定矩阵，公式并不意味着 $Pv$ 是欧氏最近点，也不意味着二次型意义下的最近点一定存在。

## 77.4 不同正交子空间的惯性

记对称实型的惯性三元组为 $(p,q,r)$（正、负、零平方项数）。若有直和 $V=U\oplus W$ 且 $b(U,W)=0$，那么在由 $U,W$ 两组基拼接成的基中，$b$ 的矩阵为块对角形式。因此分别对角化两个限制型，再拼接两组标准基，利用第十章的惯性律得
$$
\operatorname{inertia}(b)
=\operatorname{inertia}(b|_{U\times U})
+\operatorname{inertia}(b|_{W\times W}),
$$
右边按三个坐标逐项相加。当 $W=U^\perp$ 且 $U$ 非退化时，根空间全部落在 $W$ 中，$W$ 的惯性可直接由总惯性减去 $U$ 的惯性。

例如在 $A=\operatorname{diag}(1,-1,1)$ 下，$U=\operatorname{span}(e_1+e_3,e_2)$ 的限制矩阵为 $\operatorname{diag}(2,-1)$。其正交补为 $\operatorname{span}(e_1-e_3)$，在该补空间上的平方值为 $2$ 倍坐标平方。对应惯性分别为 $(1,1,0)$ 和 $(1,0,0)$，相加为 $(2,1,0)$。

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
