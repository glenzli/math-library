# 第六十一章　Gram 矩阵与等距实现：知道所有两两内积，能恢复多少几何信息

向量组的坐标依赖于基的选择，而两两内积不依赖于正交基的选择。以两两内积为元素构造的矩阵称为 Gram 矩阵。实对称或复 Hermitian 矩阵可实现为 Gram 矩阵的充要条件是半正定。本章证明 Gram 矩阵的秩、核与向量组的线性关系之间的对应关系，刻画最小实现维数及等距唯一性，并建立行列式上界与正交性的联系。

## 61.1 Gram 矩阵记录向量的全部线性组合长度

固定 $\mathbb F=\mathbb R$ 或 $\mathbb C$，在 $\mathbb F^d$ 中采用标准内积 $\langle u,v\rangle=u^*v$（第一变量共轭线性，第二变量线性，实数域时为标准点积）。给定一组有序向量 $v_1,\ldots,v_m$，令
$$
V=(v_1\ \cdots\ v_m)\in\mathbb F^{d\times m},
\qquad G=V^*V\in\mathbb F^{m\times m}.
$$
即 $G_{ij}=\langle v_i,v_j\rangle$，称为该向量组的 Gram 矩阵。

**命题 61.1（Gram 二次型与线性关系）。** $G$ 是 Hermitian 半正定矩阵，且对任意列系数 $c\in\mathbb F^m$，
$$
c^*Gc=\left\|\sum_{i=1}^m c_i v_i\right\|_2^2.
\tag{61.1}
$$
此外
$$
\ker G=\ker V,\qquad
\operatorname{rank}G=\dim\operatorname{span}(v_1,\ldots,v_m).
$$
因此 $G$ 正定当且仅当该向量组线性无关。

**证明。** 由 $G=V^*V$ 知 $G^*=G$。直接计算 $c^*Gc=(Vc)^*(Vc)=\|Vc\|_2^2\ge0$，得到半正定性与 (61.1)。若 $Vc=0$，则 $Gc=0$；若 $Gc=0$，由二次型公式 $\|Vc\|_2^2=0$，即 $Vc=0$，故两核相同。两者的定义域均为 $\mathbb F^m$，由秩–零度定理得二者的秩相等，而 $V$ 的秩是其列空间维数。对任意非零 $c$，$c^*Gc>0$ 等价于 $Vc\ne0$，所以正定性等价于向量组线性无关。$\square$

例如在 $\mathbb R^2$ 中取 $v_1=(1,0)^\mathsf T,v_2=(0,1)^\mathsf T,v_3=(1,1)^\mathsf T$，则
$$
G=\begin{pmatrix}1&0&1\\0&1&1\\1&1&2\end{pmatrix}.
$$
它的秩为二，核由 $(-1,-1,1)^\mathsf T$ 张成。这一核向量对应线性关系 $-v_1-v_2+v_3=0$。因此，Gram 矩阵不依赖具体坐标基，但其核刻画了向量组的全部线性关系。

## 61.2 哪些矩阵能成为 Gram 矩阵

**定理 61.2（Gram 实现与最小维数）。** 给定 $m\times m$ 的实对称或复 Hermitian 矩阵 $G$，存在一组欧氏空间或标准复内积空间中的向量使其 Gram 矩阵为 $G$，当且仅当 $G$ 半正定。若 $G$ 半正定且秩为 $r$，则可取实现空间为 $\mathbb F^r$，而任何实现空间的维数都不能小于 $r$。

**证明。** 必要性由命题 61.1 得到。反之，假设 $G$ 半正定，由实对称或复 Hermitian 谱定理，存在正交或酉矩阵 $U$ 使
$$
G=U\operatorname{diag}(\lambda_1,\ldots,\lambda_m)U^*,\qquad
\lambda_i\ge0.
$$
重新排列特征值及对应特征向量，使 $\lambda_1,\ldots,\lambda_r>0$，其余为零。令 $U_r$ 为 $U$ 的前 $r$ 列，并取 $D_r=\operatorname{diag}(\sqrt{\lambda_1},\ldots,\sqrt{\lambda_r})$。定义
$$
V=D_rU_r^*\in\mathbb F^{r\times m}.
$$
则 $V^*V=U_rD_r^2U_r^*=G$，故 $V$ 的列构成 $\mathbb F^r$ 中的 Gram 实现。若 $r=0$，则 $G=0$，全部向量可取零，故可选择零维实现空间。

反之，若某个实现空间的维数为 $d$，则由命题 61.1 可得 $r=\operatorname{rank}G=\operatorname{rank}V\le d$，故实现维数不小于 $r$。$\square$

**例 61.3。** 矩阵
$$
G=\begin{pmatrix}4&2\\2&1\end{pmatrix}
$$
是向量 $(2),(1)\in\mathbb R^1$ 的 Gram 矩阵，半正定且秩为一；两向量线性相关。反之
$$
H=\begin{pmatrix}1&2\\2&1\end{pmatrix}
$$
在向量 $(1,-1)^\mathsf T$ 上给出二次型 $-2<0$，故不能作为任何实或复标准内积空间中两向量的 Gram 矩阵。若它为 Gram 矩阵，则对应两向量的范数均为一而内积为二，违反 Cauchy–Schwarz 不等式。

## 61.3 同一个 Gram 矩阵的不同实现之间存在等距对应

设 $v_1,\ldots,v_m\in\mathbb F^{d_1}$ 与 $w_1,\ldots,w_m\in\mathbb F^{d_2}$ 是两组具有相同 Gram 矩阵的有序向量。记它们张成空间分别为 $E,F$，不要求两个环境空间具有相同维数。

**定理 61.4（Gram 实现的等距唯一性）。** 存在唯一线性等距同构 $T:E\to F$，使 $T(v_i)=w_i$ 对每个 $1\le i\le m$ 成立。如果 $d_1=d_2$，则该同构可延拓为整个环境空间间的一个正交或酉同构。

**证明。** 拟定义
$$
T\left(\sum_i c_i v_i\right)=\sum_i c_i w_i.
$$
先验证定义与系数表示无关。若两个系数列 $c,c'$ 给出同一向量，则由 (61.1)，系数差对应的 $v_i$ 线性组合的平方范数为 $(c-c')^*G(c-c')=0$。由于另一向量组的 Gram 矩阵也为 $G$，对应的 $w_i$ 线性组合的平方范数也为零。因此两种表示的像相同，故映射良定义。由定义可见该映射线性，且每个 $w_i$ 都是某个 $v_i$ 的像，故满射至 $F$。

此外，对任意系数列 $c,d$，有
$$
\left\langle \sum_i c_i v_i,\sum_i d_i v_i\right\rangle=c^*Gd
=\left\langle \sum_i c_i w_i,\sum_i d_i w_i\right\rangle.
$$
故 $T$ 保持内积和范数，因而单射，且为等距同构。$E$ 由所有 $v_i$ 生成，所以任何满足指定像的线性映射由线性性唯一确定。

若环境维数相等，在 $E$ 中取一组标准正交基 $e_1,\ldots,e_r$，其像 $Te_1,\ldots,Te_r$ 在 $F$ 中也是标准正交基。分别将两组基延拓为各自环境空间的标准正交基，定义将第一组完整正交基逐一映至第二组完整正交基的线性映射。由标准正交基的性质，该扩张保持内积且双射，成为正交或酉同构。在 $E$ 上它与原 $T$ 一致。$\square$

唯一性仅在两组向量各自张成的空间上成立；若向量组不张成环境空间，延拓到整个环境空间时需要选取正交补空间的正交基，因此延拓一般不唯一。

## 61.4 Gram 行列式、正交体积与 Hadamard 界

给定一组 $m$ 个向量 $v_i\in\mathbb F^d$。若它们线性无关，利用前 $j-1$ 列张成空间的标准正交基 $q_1,\ldots,q_{j-1}$ 构造 Gram–Schmidt 残差
$$
r_j=v_j-\sum_{i<j}q_i(q_i^*v_j),
\qquad q_j=\frac{r_j}{\|r_j\|_2}.
$$
约定空和为零。按本章的复内积约定，投影系数是 $q_i^*v_j$。由 $q_k^*q_i=\delta_{ki}$，对每个 $k<j$ 有 $q_k^*r_j=0$。列向量线性无关，故 $v_j$ 不在前序张成空间中，$r_j\ne0$。加入 $q_j$ 后，两组前 $j$ 个向量张成相同的空间，因此可继续递推。

将 $v_j$ 展开为 $\sum_{i<j}q_i(q_i^*v_j)+\|r_j\|_2q_j$，得到 $Q=(q_1\ \cdots\ q_m)$ 与上三角矩阵 $R$，满足
$$
V=QR,\qquad Q^*Q=I_m,\qquad
R_{jj}=\operatorname{dist}(v_j,\operatorname{span}(v_1,\ldots,v_{j-1}))>0,
$$
第一列对应的前序张成空间约定为 $\{0\}$。最后一式由正交化残差的范数得到。

**定理 61.5（Gram 行列式界）。** 对任意有序向量组，
$$
0\le\det G\le \prod_{j=1}^m\|v_j\|_2^2.
\tag{61.2}
$$
若所有向量非零，则等号 $\det G=\prod_j\|v_j\|_2^2$ 当且仅当它们两两正交。

**证明。** $G$ 半正定，谱值非负，所以 $\det G\ge0$。若向量组线性相关，则 Gram 矩阵奇异，$\det G=0$，上界成立；若此时所有向量非零，右侧严格正，不可能取等。

若向量组线性无关，由 $V=QR$，
$$
G=V^*V=R^*R,\qquad
\det G=|\det R|^2=\prod_{j=1}^{m}R_{jj}^2.
$$
正交化残差的范数不超过原向量的范数（因为零向量属于前序张成空间），故 $R_{jj}\le\|v_j\|_2$，得到 (61.2)。在所有向量非零且独立时，若乘积达到上界，则各正因子均达到相应上界。而正交分解
$$
\|v_j\|_2^2
=\|\operatorname{proj}_{\operatorname{span}(v_1,\ldots,v_{j-1})}v_j\|_2^2
+R_{jj}^2
$$
表明等号成立当且仅当到前序空间的正交投影为零，即 $v_j$ 正交于所有先前向量，故两两正交。反之，若两两正交，Gram 矩阵为对角矩阵，对角元素恰为各向量的平方范数，故取等。$\square$

若某个向量为零，则 Gram 行列式及范数乘积均为零，即使其他向量并不正交也取等；因此等号刻画必须明确排除零向量。

当 $d=m$、$V$ 为方阵，上式变成
$$
|\det V|\le\prod_{j=1}^m\|v_j\|_2,
$$
即 Hadamard 行列式不等式。在几何上，该不等式表明由边长给定的平行多面体的体积，在这些边互相正交时最大。第十八章用外幂解释了这个体积与 Gram 行列式平方根的关系；本章的 Gram–Schmidt 证明给出相应体积的另一种计算方法。

## 习题

<div data-mb-exercise="ch61-ex01">

**61.1** 对 $\mathbb R^2$ 中的三个向量 $v_1=(1,2)^\mathsf T,v_2=(2,-1)^\mathsf T,v_3=(3,1)^\mathsf T$ 计算 Gram 矩阵，给出它的秩、核及对应的向量线性关系。

</div>

<div data-mb-exercise="ch61-ex02">

**61.2** 对矩阵 $G=\begin{pmatrix}9&6\\6&4\end{pmatrix}$ 与 $H=\begin{pmatrix}1&3\\3&4\end{pmatrix}$，分别判断能否成为 Gram 矩阵。能实现时找出最低维数的实现，不能实现时给出使二次型为负的向量。

</div>

<div data-mb-exercise="ch61-ex03">

**61.3** 设两组实平面向量为 $(e_1,e_2,e_1+e_2)$ 和 $((0,1)^\mathsf T,(-1,0)^\mathsf T,(-1,1)^\mathsf T)$。验证两组 Gram 矩阵相同，写出定理 61.4 所给的等距映射矩阵。

</div>

<div data-mb-exercise="ch61-ex04">

**61.4** 对矩阵 $V=\begin{pmatrix}1&1\\0&2\end{pmatrix}$，计算两列向量的 Gram 行列式与平方范数乘积，直接核对不等式 (61.2)，并说明为什么此时不取等。

</div>

<div data-mb-exercise="ch61-ex05">

**61.5** 在 $\mathbb R^2$ 中给定 $v_1=e_1,v_2=e_1,v_3=0$。计算 Gram 行列式及平方范数乘积，说明两边取等为何不能推出三向量两两正交，并指出定理 61.5 的哪个假设缺失。

</div>
