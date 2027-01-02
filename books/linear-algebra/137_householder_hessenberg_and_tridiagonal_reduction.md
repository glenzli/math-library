# 第一百三十七章　Householder 正交相似约化及三对角化

上 Hessenberg 结构和三对角结构可减少谱计算中所需处理的矩阵元素。一般实矩阵可通过正交相似变换化为上 Hessenberg 矩阵，从而为后续结构化迭代建立基础。若原矩阵实对称，相同的约化过程产生实对称三对角矩阵。本章建立基于 Householder 反射的相似约化构造，并说明与单侧消元的区别以及特征向量的恢复公式。

## 137.1 Householder 反射与向量消元

设 $x\in\mathbb R^m$。若 $x$ 已属于第一坐标轴 $\mathbb R e_1$（包括零向量），取 $H=I_m$，并令 $\alpha=x_1$，则已有 $Hx=\alpha e_1$，无需构造反射向量。若 $x$ 不属于该坐标轴，取 $\alpha=\pm\|x\|$，令 $v=x-\alpha e_1$，则 $v\ne0$。定义
$$
H=I_m-2\frac{vv^{\mathsf T}}{v^{\mathsf T}v}.
\tag{137.1}
$$
该矩阵实对称且正交：令 $P=vv^{\mathsf T}/(v^{\mathsf T}v)$，则 $P^2=P=P^{\mathsf T}$，所以 $H^{\mathsf T}=H$ 且 $H^2=I$。又有
$$
v^{\mathsf T}v=2(\|x\|^2-\alpha x_1),\qquad
v^{\mathsf T}x=\|x\|^2-\alpha x_1.
$$
故
$$
Hx=x-v=\alpha e_1.
$$
因此可通过一次 Householder 变换，使向量除首坐标外的各坐标均为零。两种符号选择在精确算术下均成立；浮点实现中通常令 $\alpha=-\operatorname{sign}(x_1)\|x\|$（$x_1=0$ 时约定符号），以减少计算 $v$ 时的相消误差。

例如 $x=(3,4)^{\mathsf T}$，取 $\alpha=5$，则
$$
H=\frac15\begin{pmatrix}3&4\\4&-3\end{pmatrix},
\qquad Hx=(5,0)^{\mathsf T}.
$$

## 137.2 上 Hessenberg 正交相似约化

上 Hessenberg 矩阵是满足 $B_{ij}=0$ 对所有 $i>j+1$ 成立的方阵。除上三角部分外，仅第一条次对角线可能非零。

**定理 137.1（Hessenberg 约化的存在性与构造）。** 任意实方阵 $A\in\mathbb R^{n\times n}$ 都存在实正交矩阵 $Q$，使得
$$
B=Q^{\mathsf T}AQ
\tag{137.2}
$$
为上 Hessenberg 矩阵。该约化可通过至多 $\max(n-2,0)$ 次 Householder 反射构造。

**证明。** 若 $n\le2$，原矩阵已为上 Hessenberg 矩阵，取 $Q=I_n$。以下设 $n\ge3$。初始化 $A^{(0)}=A$。对每个 $j=1,\ldots,n-2$，设已完成前 $j-1$ 列的消元，第一条次对角线以下的元素均为零。取当前矩阵第 $j$ 列的下部子向量
$$
x=(A^{(j-1)}_{j+1,j},\ldots,A^{(j-1)}_{n,j})^{\mathsf T}
\in\mathbb R^{n-j}.
$$
由上一节构造 Householder 矩阵 $H_j$，使 $H_jx$ 仅首坐标可能非零。令
$$
Q_j=\operatorname{diag}(I_j,H_j),\qquad
A^{(j)}=Q_j^{\mathsf T}A^{(j-1)}Q_j.
$$
右乘 $Q_j$ 不改变前 $j$ 列，因此第 $j$ 列待处理的下部子向量经左乘 $H_j^{\mathsf T}=H_j$ 化为 $(\alpha,0,\ldots,0)^{\mathsf T}$。对任一此前已处理的列 $i<j$，其第 $j+1,\ldots,n$ 行全部为零，因为 $j+1>i+1$；右乘仍不改变该列，左乘仅作用于其零下部子向量，故此前得到的零元保持不变。故前 $j$ 列都满足 Hessenberg 结构。

依次完成 $j=1,\ldots,n-2$ 后，第 $n-1,n$ 列无须再消元，所以所得矩阵为上 Hessenberg。令 $Q=Q_1Q_2\cdots Q_{n-2}$，它正交，且逐次代入相似关系即得 (137.2)。$\square$

每步相似约化均需同时左乘 $Q_j^{\mathsf T}$ 和右乘 $Q_j$。若只做左乘，虽然可以消去指定元素，却一般不能保证变换前后的矩阵相似，故不能保证谱不变。

## 137.3 实对称矩阵的三对角约化及特征向量恢复

**推论 137.2（实对称三对角化）。** 任意实对称矩阵 $A$ 都可正交相似约化为实对称三对角矩阵。

**证明。** 定理 137.1 给出 $B=Q^{\mathsf T}AQ$ 为上 Hessenberg。由 $A=A^{\mathsf T}$ 知 $B=B^{\mathsf T}$。若 $i>j+1$，则 $B_{ij}=0$；由对称性，若 $j>i+1$ 同样为零。故非零元仅可能位于主对角线及相邻两条对角线上，该矩阵为实对称三对角矩阵。$\square$

该约化无须假定原矩阵正定，也不要求其特征值互异。因为 $B$ 与 $A$ 正交相似，特征多项式和全部特征值保持不变。若已求得三对角矩阵的特征对 $Bu=\lambda u$，则
$$
A(Qu)=QB u=\lambda Qu.
$$
故原矩阵的相应特征向量可由 $Q$ 作用于约化矩阵的特征向量得到。同理，正交相似保持残差范数：
$$
\|A(Qu)-\lambda Qu\|_2=\|Bu-\lambda u\|_2.
$$
因此约化矩阵的特征对残差范数等于原坐标中的相应残差范数。

## 137.4 秩一形式及约化运算量

(137.1) 中的反射是对恒等矩阵的秩一修改。对非恒等的反射，若将非零反射向量嵌入 $n$ 维空间得 $\widetilde v$，其中已处理坐标置零，则可令
$$
Q_j=I_n-\tau \widetilde v\widetilde v^{\mathsf T},
\qquad \tau=2/(\widetilde v^{\mathsf T}\widetilde v).
$$
对当前矩阵 $C$ 进行相似变换，可依次计算
$$
C'=C-\tau\widetilde v(\widetilde v^{\mathsf T}C),\qquad
C''=C'-\tau(C'\widetilde v)\widetilde v^{\mathsf T}.
$$
两式所得矩阵与 $Q_j^{\mathsf T}CQ_j$ 相同；若本步选择恒等变换，则直接跳过更新，无须计算分母 $\widetilde v^{\mathsf T}\widetilde v$。每步非平凡反射仅涉及矩阵向量乘法和向量外积。对于密集的 $n$ 阶矩阵，每步计算需要 $O(n^2)$ 次标量运算，进行至多 $n-2$ 次约化，总运算量为 $O(n^3)$。初始三对角约化具有一定计算成本；后续谱迭代可利用三对角结构降低单步运算量。

## 习题

<div data-mb-exercise="ch137-ex01">

**137.1** 对 $x=(3,4)^{\mathsf T}$，使用 $\alpha=5$ 求出 Householder 反射 $H$，直接验证 $H^2=I$ 和 $Hx=(5,0)^{\mathsf T}$。

</div>

<div data-mb-exercise="ch137-ex02">

**137.2** 设 $A=\begin{pmatrix}2&3&4\\3&5&0\\4&0&5\end{pmatrix}$，使用习题 137.1 的反射作用于最后两个坐标，构造正交相似三对角约化并求所得矩阵。

</div>

<div data-mb-exercise="ch137-ex03">

**137.3** 对非对称矩阵 $A=\begin{pmatrix}1&2&3\\3&1&0\\4&0&1\end{pmatrix}$，使用习题 137.1 的反射构造上 Hessenberg 相似约化，求变换后矩阵并说明为什么不必是三对角矩阵。

</div>

<div data-mb-exercise="ch137-ex04">

**137.4** 在 Hessenberg 约化进行到第 $j$ 列时，选取任一已处理列 $i<j$。证明该列的第 $j+1$ 至第 $n$ 行均为零，且本步相似变换不会重新填充这些位置。

</div>

<div data-mb-exercise="ch137-ex05">

**137.5** 设 $B=Q^{\mathsf T}AQ$，其中 $Q$ 实正交。证明对任意单位向量 $u$ 和实数 $\mu$，原坐标向量 $Qu$ 的 Rayleigh 商和相应残差范数均与约化坐标中的 $u$ 对应值相同。

</div>
