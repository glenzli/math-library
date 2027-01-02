# 第一百二十六章　Hermitian 正定矩阵的 QR 特征值迭代

正交子空间迭代可以逼近由多个特征向量张成的不变子空间。QR 特征值迭代同时作用于一列嵌套子空间。当各维数的嵌套子空间分别收敛至目标特征子空间时，相邻正交投影之差给出各个目标特征直线的投影。QR 迭代以一次 QR 分解及因子次序的交换为基本步骤。本章建立 QR 迭代与同时正交迭代的等价关系，并证明正定、严格谱隙及初始重叠条件下的矩阵收敛性。

## 126.1 QR 迭代及酉相似性

设 $A^{(0)}=A$ 是实对称或复 Hermitian 正定方阵。每一步取方阵的 QR 分解
$$
A^{(k)}=Q_kR_k,\qquad A^{(k+1)}=R_kQ_k
\qquad(k\ge0),
\tag{126.1}
$$
其中 $Q_k$ 酉，$R_k$ 为可逆上三角矩阵。本章统一约定 $R_k$ 对角元均为正实数。对可逆矩阵，Gram–Schmidt 或 Householder 变换并调整列相位可得到这种分解。若 $A=QR=\widetilde Q\widetilde R$ 为两个规范化分解，则 $\widetilde Q^*Q=\widetilde R R^{-1}$ 既酉又上三角，且其对角元为正实数，故为恒等矩阵，分解唯一。

因为 $Q_k^*A^{(k)}Q_k=R_kQ_k=A^{(k+1)}$，各步变换均为酉相似变换。因此每步矩阵仍为 Hermitian 正定，并且与原矩阵具有相同的特征值。正定保证各步输入矩阵可逆，故迭代始终有定义。

定义累计酉矩阵
$$
V_0=I_n,\qquad V_k=Q_0Q_1\cdots Q_{k-1}\quad(k\ge1).
$$
于是由上述相似关系逐步代入得到
$$
A^{(k)}=V_k^*AV_k.
\tag{126.2}
$$

## 126.2 QR 迭代与同时正交迭代

**命题 126.1（QR 迭代与矩阵幂的关系）。** 对每个 $k\ge1$，
$$
A^k=V_k R_{k-1}R_{k-2}\cdots R_0.
\tag{126.3}
$$
从而对每个 $r\in\{1,\ldots,n\}$，
$$
\operatorname{span}(V_ke_1,\ldots,V_ke_r)
=\operatorname{span}(A^ke_1,\ldots,A^ke_r).
\tag{126.4}
$$

**证明。** $k=1$ 时 (126.3) 即为初始 QR 分解。由 (126.2) 和 (126.1) 有
$$
AV_k=V_kA^{(k)}=V_kQ_kR_k=V_{k+1}R_k.
$$
假设 (126.3) 对 $k$ 成立，左乘 $A$ 得
$$
A^{k+1}=AV_kR_{k-1}\cdots R_0=V_{k+1}R_kR_{k-1}\cdots R_0,
$$
故归纳成立。右侧所有 $R_j$ 的乘积是可逆上三角矩阵；该乘积的前 $r$ 列的非零元限于前 $r$ 行，且左上 $r\times r$ 子矩阵可逆。因此 $V_k$ 乘它得到的前 $r$ 列，与 $V_k$ 前 $r$ 列张成相同子空间，证明 (126.4)。$\square$

若显式计算 $A^k$，不同特征方向的分量尺度可能相差很大；QR 迭代无须显式构造该幂矩阵，而逐步实施酉变换。上述恒等式刻画两种算法在精确算术中的对应关系，不要求数值实现时计算高次幂。

## 126.3 正定矩阵的 QR 迭代收敛定理

现在假定 $A$ 的特征值互异且正，按大小排列为
$$
\lambda_1>\lambda_2>\cdots>\lambda_n>0.
\tag{126.5}
$$
取正交归一特征向量 $u_1,\ldots,u_n$，令 $U_r=(u_1,\ldots,u_r)$，并以 $E_r=(e_1,\ldots,e_r)$ 表示前 $r$ 个标准坐标列。额外要求对每个 $1\le r<n$，方阵
$$
U_r^*E_r
\tag{126.6}
$$
均可逆。此条件等价于每个初始坐标子空间在相应目标特征子空间上的正交投影保持维数。

**定理 126.2（正定矩阵 QR 迭代的收敛）。** 在 (126.5)、(126.6) 下，(126.1) 的矩阵序列满足
$$
A^{(k)}\longrightarrow\operatorname{diag}(\lambda_1,\ldots,\lambda_n).
\tag{126.7}
$$

**证明。** 对固定 $1\le r<n$，记 $P_{k,r}$ 为到 $V_k$ 前 $r$ 列张成空间的正交投影，$P_r=U_rU_r^*$ 为目标正交投影。由 (126.4)，该空间为 $\operatorname{im}(A^kE_r)$；条件 (126.6) 正是定理 125.1 的初始重叠条件。谱比为 $\lambda_{r+1}/\lambda_r<1$。所以
$$
\|P_{k,r}-P_r\|_2\longrightarrow 0.
$$
并且设 $P_{k,0}=P_0=0$、$P_{k,n}=P_n=I_n$，端点情形也满足上述收敛。

记 $v_{k,i}=V_ke_i$。由于这些列向量正交归一，相邻嵌套子空间的投影之差即为相应列的秩一投影：
$$
v_{k,i}v_{k,i}^*=P_{k,i}-P_{k,i-1}
\longrightarrow P_i-P_{i-1}=u_iu_i^*.
$$
由 (126.2) 可知
$$
(A^{(k)})_{ii}=v_{k,i}^*Av_{k,i}
=\operatorname{tr}(Av_{k,i}v_{k,i}^*)\longrightarrow
\operatorname{tr}(Au_iu_i^*)=\lambda_i.
$$
最后，每个 $A^{(k)}$ 的 Frobenius 范数平方都等于 $\|A\|_F^2=\sum_i\lambda_i^2$，因此
$$
\sum_{i\ne j}|(A^{(k)})_{ij}|^2
=\sum_i\lambda_i^2-\sum_i|(A^{(k)})_{ii}|^2\longrightarrow0.
$$
故非对角元趋零，而对角元按降序收敛于相应特征值，得到 (126.7)。$\square$

该结论亦有直接的对角元误差估计：令 $D_{k,i}=v_{k,i}v_{k,i}^*-u_iu_i^*$，则由投影差表达有 $\|D_{k,i}\|_2\le\|P_{k,i}-P_i\|_2+\|P_{k,i-1}-P_{i-1}\|_2$。由正交谱展开，$|(A^{(k)})_{ii}-\lambda_i|\le M_i(1-|u_i^*v_{k,i}|^2)$，其中 $M_i=\max_j|\lambda_j-\lambda_i|$。又 $1-|u_i^*v_{k,i}|^2=\|D_{k,i}v_{k,i}\|^2\le\|D_{k,i}\|_2^2$，故对角元误差不超过 $M_i\|D_{k,i}\|_2^2$。该结论断言矩阵序列的收敛，不要求列向量 $v_{k,i}$ 本身的相位或符号收敛。若初始重叠条件不成立，则不能保证对角元按指定次序收敛。例如已对角化但对角元升序排列的矩阵 $\operatorname{diag}(1,2)$，每步 QR 分解的酉因子都是恒等，因而矩阵保持不变。其对角元仍为特征值，但未按 (126.7) 排序。

## 126.4 二阶正定矩阵的 QR 迭代例题

取
$$
A=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$
其特征值为 $3,1$，较大特征值的单位特征向量是 $(1,1)^{\mathsf T}/\sqrt2$，与第一标准坐标的重叠非零。因此定理 126.2 的假设成立。第一步 QR 分解为
$$
Q_0=\tfrac1{\sqrt5}\begin{pmatrix}2&-1\\1&2\end{pmatrix},\qquad
R_0=\tfrac1{\sqrt5}\begin{pmatrix}5&4\\0&3\end{pmatrix}.
$$
于是
$$
A^{(1)}=R_0Q_0=\tfrac15\begin{pmatrix}14&3\\3&6\end{pmatrix}.
$$
原对角元都为二，第一步后分别变成 $14/5,6/5$，更接近 $3,1$，而非对角元素从一变为 $3/5$。进一步迭代将得到对角极限 $\operatorname{diag}(3,1)$。QR 迭代单步一般不要求某个非对角元变为零，这一点不同于第124章的 Jacobi 旋转。

## 习题

<div data-mb-exercise="ch126-ex01">

**126.1** 对 $A=\begin{pmatrix}3&1\\1&3\end{pmatrix}$，用 Gram–Schmidt 求一次 QR 分解与第一次迭代所得矩阵，并核对迹和行列式是否保持。

</div>

<div data-mb-exercise="ch126-ex02">

**126.2** 对 $A=\operatorname{diag}(1,2,3)$，写出 (126.1) 的每步结果，检查其是否按降序收敛，并具体指出定理 126.2 哪个初始重叠条件失败。

</div>

<div data-mb-exercise="ch126-ex03">

**126.3** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，用谱分解求 $A^ke_1$，并给出累计矩阵 $V_k$ 第一列所张成直线与最大特征方向的角度正切。

</div>

<div data-mb-exercise="ch126-ex04">

**126.4** 假设可逆 Hermitian 正定矩阵 $A$ 的 QR 迭代中已有某个 $A^{(k)}$ 为正对角矩阵。证明之后的迭代不再改变，并解释它的对角元素为何包含全部真实特征值。

</div>

<div data-mb-exercise="ch126-ex05">

**126.5** 在定理 126.2 的假设下，已知对每个 $1\le r<n$ 有 $\|P_{k,r}-P_r\|_2\le\eta$，其中 $\eta\ge0$。证明各列秩一投影差的范数至多 $2\eta$，再给出对角元误差的一个统一上界。

</div>
