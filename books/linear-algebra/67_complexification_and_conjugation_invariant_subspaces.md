# 第六十七章　实空间的复化与共轭不变子空间：复数计算结果什么时候能返回实空间

第六章利用复化研究实旋转矩阵的复特征向量。复化将标量域扩张到复数域，并通过共轭不变性刻画可由实子空间得到的复子空间。本章证明实线性映射在复化前后保持核、像与秩，建立复子空间下降到实子空间的判据，并由此研究实矩阵的共轭谱与实对角化条件。

## 67.1 从实空间到复空间

固定有限维实向量空间 $V$。其复化空间定义为
$$
V_{\mathbb C}=\{u+iv:u,v\in V\}.
$$
此处的 $u+iv$ 表示有序对 $(u,v)$，实部与虚部唯一确定。加法逐分量定义；复数数乘由
$$
(a+ib)(u+iv)=(au-bv)+i(bu+av)
$$
给出，其中 $a,b$ 为实数。在上述运算下，$V_{\mathbb C}$ 是复向量空间。若 $e_1,\ldots,e_n$ 为 $V$ 的实基，则每个复化向量唯一写成
$$
u+iv=\sum_{j=1}^{n}(x_j+iy_j)e_j,\qquad x_j,y_j\in\mathbb R.
$$
因此原实基也是复化空间的一组复基，$\dim_{\mathbb C}V_{\mathbb C}=\dim_{\mathbb R}V$。原空间可通过 $u\mapsto u+i0$ 自然嵌入为复化空间中的实线性子空间。

在 $V_{\mathbb C}$ 中定义共轭映射 $J_V$ 为
$$
J_V(u+iv)=u-iv.
$$
它是共轭线性的（$J_V(cz)=\overline cJ_V(z)$），且 $J_V^2=I$。它的固定点恰为上述嵌入的原实空间：$J_V(u+iv)=u+iv$ 当且仅当 $v=0$。它不是复线性算子（除非空间为零）。

## 67.2 复化保留实线性映射的结构

给定实线性映射 $T:V\to W$，定义复线性映射
$$
T_{\mathbb C}:V_{\mathbb C}\to W_{\mathbb C},\qquad
T_{\mathbb C}(u+iv)=T(u)+iT(v).
$$
由复化空间的数乘定义及 $T$ 的实线性性，可知该映射复线性，且满足共轭相容性 $J_W T_{\mathbb C}=T_{\mathbb C}J_V$。反之，若复线性映射 $F:V_{\mathbb C}\to W_{\mathbb C}$ 满足 $J_W F=FJ_V$，则对 $u\in V$，$J_W F(u)=F(u)$，故 $F(u)\in W$。令 $T=F|_V:V\to W$，则 $T$ 实线性，且由 $F$ 的复线性得 $F(u+iv)=T(u)+iT(v)$，故 $F=T_{\mathbb C}$，此 $T$ 唯一。另对可复合的实线性映射 $S,T$，逐项代入定义，有 $(S\circ T)_{\mathbb C}=S_{\mathbb C}\circ T_{\mathbb C}$，且恒等映射的复化为恒等映射。结合复化对加法及实标量数乘的保持性，此性质保证实系数算子多项式与复化相容。

**定理 67.1（核、像与秩的复化）。**
$$
\ker T_{\mathbb C}=(\ker T)_{\mathbb C},\qquad
\operatorname{ran}T_{\mathbb C}=(\operatorname{ran}T)_{\mathbb C},
\qquad
\operatorname{rank}_{\mathbb C}T_{\mathbb C}=\operatorname{rank}_{\mathbb R}T.
$$

**证明。** 对任意 $u+iv$，$T_{\mathbb C}(u+iv)=0$ 当且仅当 $T(u)=0$ 且 $T(v)=0$，由实、虚部分解的唯一性得到核的等式。$T_{\mathbb C}$ 的任意像为 $T(u)+iT(v)$，实部及虚部均属于 $\operatorname{ran}T$；反之，若一个复向量的实、虚部都属于 $\operatorname{ran}T$，可分别选取原像 $u,v$，故该复向量属于 $\operatorname{ran}T_{\mathbb C}$，即得像的等式。最后对像空间使用复化的维数等式，得到秩等式。$\square$

因此实映射的单射性、满射性以及是否为同构在复化前后保持不变。若 $T:V\to V$ 是实线性算子，固定一组实基后，$T_{\mathbb C}$ 在相应复基下仍由同一个实矩阵表示。所以特征多项式的系数不变，但求根的标量域由实数域扩张为复数域。

## 67.3 哪些复子空间恰是实子空间的复化

对于实子空间 $U\subseteq V$，其复化 $U_{\mathbb C}\subseteq V_{\mathbb C}$ 在 $J_V$ 作用下不变。反命题亦成立。

**定理 67.2（共轭不变子空间的下降）。** 设 $Z\subseteq V_{\mathbb C}$ 是复线性子空间，则它恰是某个实子空间的复化，当且仅当 $J_V(Z)\subseteq Z$。成立时，该实子空间唯一且为 $U=Z\cap V$，并有
$$
Z=U_{\mathbb C},\qquad \dim_{\mathbb R}U=\dim_{\mathbb C}Z.
$$

**证明。** 若 $Z=U_{\mathbb C}$，任意其中的向量 $u+iv$ 的共轭 $u-iv$ 仍属于 $U_{\mathbb C}$，故不变性成立。反之，设 $J_V(Z)\subseteq Z$；由 $J_V^2=I$ 可得 $J_V(Z)=Z$。对任意 $z=u+iv\in Z$，
$$
u=\frac{z+J_V(z)}2,\qquad
v=\frac{z-J_V(z)}{2i}.
$$
由 $Z$ 的复线性及 $J_V(z)$ 属于该子空间，可知这两个向量也在 $Z$ 中；又它们都是实向量，故属于 $U=Z\cap V$。这样 $z\in U_{\mathbb C}$，得到包含关系 $Z\subseteq U_{\mathbb C}$。反之，若 $u,v\in U$，则由复线性得 $u+iv\in Z$，所以两者相等。

对任意实子空间 $U'$，都有 $U'_{\mathbb C}\cap V=U'$，因此原实子空间只能是 $Z\cap V$，即得唯一性。维数等式成立，因为实基同时为复化后的复基。$\square$

若 $Z$ 又在实算子 $T$ 的复化 $T_{\mathbb C}$ 下不变，则对任意 $u$ 属于 $U=Z\cap V$，有 $T(u)=T_{\mathbb C}(u)\in Z\cap V$，因此 $U$ 在 $T$ 下不变。反之，实不变子空间的复化在共轭和 $T_{\mathbb C}$ 下都不变。于是实不变子空间与同时满足这两种不变性的复子空间一一对应。

**例 67.3。** 在 $\mathbb C^2$ 中，$Z=\operatorname{span}_{\mathbb C}((1,i)^\mathsf T)$ 并不共轭不变，因为生成向量的共轭 $(1,-i)^\mathsf T$ 不是原向量的复数倍（第一坐标所确定的倍数为一）。此复直线与 $\mathbb R^2$ 的交仅为零，故不是某一条实直线的复化。两条互为共轭的复直线的和是整个 $\mathbb C^2$，对应的实空间就是 $\mathbb R^2$。

## 67.4 实算子的共轭谱与实不变平面

固定实线性算子 $T:V\to V$。若 $z=u+iv$ 是 $T_{\mathbb C}$ 对应特征值 $\lambda=a+ib$ 的非零特征向量，则
$$
T_{\mathbb C}(J_V(z))=J_V(T_{\mathbb C}z)
=J_V(\lambda z)=\overline\lambda\,J_V(z).
$$
因此共轭向量属于共轭特征值的特征空间。若 $b\ne0$，实部与虚部组成一个实不变平面。

**命题 67.4（非实特征值的实不变平面）。** 设 $b\ne0$，在上述设定下，$u,v$ 在 $V$ 中线性无关，$L=\operatorname{span}_{\mathbb R}(u,v)$ 为二维实不变子空间，并且 $T|_L$ 在实基 $(u,v)$ 下的矩阵为
$$
\begin{pmatrix}a&b\\-b&a\end{pmatrix}.
$$

**证明。** 对特征方程展开实、虚部：
$$
T(u)=au-bv,\qquad T(v)=bu+av.
$$
由此得 $L$ 不变。若 $u,v$ 线性相关，由 $z\ne0$，存在非零实向量 $w$ 与实数 $s,t$ 不全为零，满足 $z=(s+it)w$。特征方程消去非零复标量 $s+it$ 得 $T(w)=\lambda w$。左侧为实向量，而右侧虚部是 $bw$，由 $b\ne0,w\ne0$ 可知该虚部非零，矛盾。故 $u,v$ 线性无关。由上述两个等式分别得到矩阵的第一列 $(a,-b)^\mathsf T$、第二列 $(b,a)^\mathsf T$，得所述块。$\square$

换成基 $(u,-v)$ 后矩阵变成 $\begin{pmatrix}a&-b\\b&a\end{pmatrix}$。两矩阵表示同一实不变平面上的限制算子，仅基的选择不同。若无关于内积的额外条件，这一实基不必为标准正交基，因此不能直接将该矩阵视为原内积下的旋转与均匀伸缩表示。

对于实特征值 $\lambda$，对实映射 $T-\lambda I$ 应用定理 67.1，得到
$$
\ker(T_{\mathbb C}-\lambda I)=(\ker(T-\lambda I))_{\mathbb C}.
$$
更一般地，对任何正整数 $k$，因复化与复合相容，也有
$$
\ker((T_{\mathbb C}-\lambda I)^k)
=(\ker((T-\lambda I)^k))_{\mathbb C}.
$$
因此对于实特征值，各阶广义特征空间的实维数与复化后的复维数相等。

## 67.5 实对角化的准确条件

**定理 67.5（复对角化何时能下降）。** 实线性算子 $T:V\to V$ 在实数域上可对角化，当且仅当 $T_{\mathbb C}$ 在复数域上可对角化，且其所有特征值都是实数。

**证明。** 若 $T$ 有实特征基，其复化得到一组复特征基，特征值仍为实数，故必要性成立。反之，假设 $T_{\mathbb C}$ 可对角化且所有不同特征值为实数 $\lambda_1,\ldots,\lambda_k$。记实特征空间 $E_j=\ker(T-\lambda_j I)$。由核复化等式，各复特征空间正是 $(E_j)_{\mathbb C}$，并且它们的复维数总和为 $\dim_{\mathbb C}V_{\mathbb C}=\dim_{\mathbb R}V$。因此
$$
\sum_{j=1}^k\dim_{\mathbb R}E_j=\dim_{\mathbb R}V.
$$
这些实特征空间之和为直和，因为它们复化后的和已是复空间中的直和：任何实线性关系在复化空间中也成立，而各复特征空间分量必须分别为零。实特征空间的直和维数等于 $V$ 的维数，因而直和等于 $V$。从各实特征空间取一组基并合并，即得实特征基，证明可对角化。$\square$

例如平面上的直角旋转在复空间中可对角化，但谱为 $i,-i$，故不能在实数域上对角化。若实矩阵在复域上可对角化，且全谱均实，则可直接将各实特征空间的基合并为一组实特征基。

## 习题

<div data-mb-exercise="ch67-ex01">

**67.1** 给定实映射 $T:\mathbb R^3\to\mathbb R^2,\ T(x,y,z)=(x+y,y+z)$，分别求实核、复化映射的核与像，并核对实秩、复秩。

</div>

<div data-mb-exercise="ch67-ex02">

**67.2** 在 $\mathbb C^3$ 中取 $Z=\{(z_1,z_2,z_3):z_1+z_2=0\}$。证明它共轭不变，求由定理 67.2 得到的实子空间 $U$ 及其一组实基。

</div>

<div data-mb-exercise="ch67-ex03">

**67.3** 在 $\mathbb C^2$ 中取 $Z=\operatorname{span}_{\mathbb C}((1,2i)^\mathsf T)$。证明它与实平面的交为零、不是共轭不变子空间，并求 $Z+J(Z)$ 对应的实空间。

</div>

<div data-mb-exercise="ch67-ex04">

**67.4** 给定实矩阵 $T=\begin{pmatrix}2&-3\\3&2\end{pmatrix}$。验证 $z=(1,-i)^\mathsf T$ 是特征值 $2+3i$ 的特征向量，以其实部、虚部为实基写出限制矩阵，并核对命题 67.4。

</div>

<div data-mb-exercise="ch67-ex05">

**67.5** 给定实矩阵 $A=\begin{pmatrix}1&1&0\\0&2&0\\0&0&2\end{pmatrix}$。求实特征空间，判断它是否可实对角化，并用定理 67.5 说明复化后的情形。

</div>
