# 第一百三十七章　Householder 相似约化与三对角化

QR 特征值迭代和三对角矩阵的特征值计算都受益于较简单的矩阵结构。如果一个一般的密集矩阵能够先通过保持谱的正交变换化为上 Hessenberg 矩阵，那么之后许多操作只需处理靠近主对角线的位置。如果原矩阵还具有实对称性，这一约化会直接得到实对称三对角矩阵。本章利用 Householder 反射对列向量逐次消去，证明这种相似约化的存在性与构造方式，并区分相似变换、只作用于左边的消元以及最终特征向量的恢复。

## 137.1 单个 Householder 反射

设 $x\in\mathbb R^m$。若 $x$ 已在第一标准坐标线 $\mathbb R e_1$ 上（包括零向量），取 $H=I_m$ 即可保持它的结构。若 $x$ 不在此直线上，取 $\alpha=\pm\|x\|$，令 $v=x-\alpha e_1$，则 $v\ne0$。定义
$$
H=I_m-2\frac{vv^{\mathsf T}}{v^{\mathsf T}v}.
\tag{137.1}
$$
这是实对称正交矩阵：写 $P=vv^{\mathsf T}/(v^{\mathsf T}v)$，则 $P^2=P=P^{\mathsf T}$，所以 $H^{\mathsf T}=H$ 且 $H^2=I$。另外
$$
v^{\mathsf T}v=2(\|x\|^2-\alpha x_1),\qquad
v^{\mathsf T}x=\|x\|^2-\alpha x_1.
$$
故
$$
Hx=x-v=\alpha e_1.
$$
这说明可以通过一次正交反射，把给定向量除首坐标外全部消为零。数学上两种符号选择都可使用；浮点实现中通常令 $\alpha=-\operatorname{sign}(x_1)\|x\|$（$x_1=0$ 时预先约定符号），以减少计算 $v$ 时的不必要消去误差。

例如 $x=(3,4)^{\mathsf T}$，取 $\alpha=5$，则
$$
H=\frac15\begin{pmatrix}3&4\\4&-3\end{pmatrix},
\qquad Hx=(5,0)^{\mathsf T}.
$$

## 137.2 保持特征值的列消去

上 Hessenberg 矩阵是满足 $B_{ij}=0$ 对所有 $i>j+1$ 成立的方阵。与上三角矩阵相比，它只额外允许主对角线下第一条次对角线非零。

**定理 137.1。** 任意实方阵 $A\in\mathbb R^{n\times n}$ 都存在实正交矩阵 $Q$，使得
$$
B=Q^{\mathsf T}AQ
\tag{137.2}
$$
为上 Hessenberg 矩阵。可通过至多 $\max(n-2,0)$ 次 Householder 反射构造。

**证明。** 若 $n\le2$，原矩阵已经是上 Hessenberg，取 $Q=I_n$。以下设 $n\ge3$。初始化 $A^{(0)}=A$。对每个 $j=1,\ldots,n-2$，假定已经处理了前 $j-1$ 列，即它们在第一条次对角线以下的元素全为零。取当前第 $j$ 列的末段向量
$$
x=(A^{(j-1)}_{j+1,j},\ldots,A^{(j-1)}_{n,j})^{\mathsf T}
\in\mathbb R^{n-j}.
$$
由上一节选择 Householder 矩阵 $H_j$，使 $H_jx$ 只有首项可能非零。令
$$
Q_j=\operatorname{diag}(I_j,H_j),\qquad
A^{(j)}=Q_j^{\mathsf T}A^{(j-1)}Q_j.
$$
右乘 $Q_j$ 不改变最前 $j$ 列，因此第 $j$ 列的待处理末段恰通过左乘 $H_j^{\mathsf T}=H_j$ 化为 $(\alpha,0,\ldots,0)^{\mathsf T}$。对于任意之前的固定列 $i<j$，其第 $j+1,\ldots,n$ 行全部为零，因为 $j+1>i+1$；右乘仍不改变该列，左乘只对全零末段作用，所以不会破坏此前得到的零元素。故前 $j$ 列都满足 Hessenberg 结构。

依次完成 $j=1,\ldots,n-2$ 后，第 $n-1,n$ 列原本就没有需要消去的下方位置，所以所得矩阵为上 Hessenberg。令 $Q=Q_1Q_2\cdots Q_{n-2}$，它正交，且逐次相似关系代入即得 (137.2)。$\square$

关键是每一步同时左乘 $Q_j^{\mathsf T}$ 和右乘 $Q_j$。若只做左乘，虽然也能在目标位置制造零元素，但改变的通常是矩阵所表示的方程行组合，而非相似意义下的同一个线性算子。

## 137.3 实对称矩阵的三对角约化

**推论 137.2。** 任意实对称矩阵 $A$ 都可正交相似约化为实对称三对角矩阵。

**证明。** 定理 137.1 给出 $B=Q^{\mathsf T}AQ$ 为上 Hessenberg。由 $A=A^{\mathsf T}$ 知 $B=B^{\mathsf T}$。若 $i>j+1$，则 $B_{ij}=0$；由对称性，若 $j>i+1$ 同样为零。于是只有主对角和紧邻的两条对角线可能非零，恰是实对称三对角结构。$\square$

该约化并不要求原矩阵正定，也不要求其特征值互异。因为 $B$ 与 $A$ 正交相似，特征多项式和全部特征值保持不变。如果之后求得三对角矩阵的特征对 $Bu=\lambda u$，则
$$
A(Qu)=QB u=\lambda Qu.
$$
所以原矩阵特征向量由 $Q$ 将约化后的特征向量变回原坐标得到。同理，正交相似也保持残差长度：
$$
\|A(Qu)-\lambda Qu\|_2=\|Bu-\lambda u\|_2.
$$
因此在较简单矩阵上计算的特征对残差，可以直接用来检查变回原坐标后的结果。

## 137.4 反射的低秩计算形式

(137.1) 中的反射是对恒等矩阵的秩一修改。若在整个 $n$ 维空间中把反射向量嵌入为 $\widetilde v$，其中此前处理的坐标为零，则可写
$$
Q_j=I_n-\tau \widetilde v\widetilde v^{\mathsf T},
\qquad \tau=2/(\widetilde v^{\mathsf T}\widetilde v).
$$
对当前矩阵 $C$ 进行相似变换，可依次计算
$$
C'=C-\tau\widetilde v(\widetilde v^{\mathsf T}C),\qquad
C''=C'-\tau(C'\widetilde v)\widetilde v^{\mathsf T}.
$$
这与 $Q_j^{\mathsf T}CQ_j$ 完全相同，每次只涉及矩阵向量乘法和向量外积。对于密集的 $n$ 阶矩阵，每次计算需要至多 $O(n^2)$ 次标量运算，进行至多 $n-2$ 次约化，总运算量上界为 $O(n^3)$。三对角化本身并非零成本，但只需执行一次，之后的许多操作便可利用三对角结构；这与直接在密集矩阵上反复迭代的组织方式不同。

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
