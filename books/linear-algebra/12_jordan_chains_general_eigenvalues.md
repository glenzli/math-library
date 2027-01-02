# 第十二章　广义特征空间与 Jordan 分解

当普通特征向量不能构成一组基时，可利用广义特征空间分解及其上的幂零部分得到 Jordan 基。先考察一个三维例子。

**例 12.1（不可对角化映射的广义特征向量）。** 在 $\mathbb R^3$ 中，设 $T(x,y,z)=(2x+y,2y,-z)$，标准基为 $e_1,e_2,e_3$。矩阵是上三角的，特征值只有 $2$ 和 $-1$。解 $(T-2I)v=0$ 得到 $y=z=0$；解 $(T+I)v=0$ 得到 $x=y=0$。因此普通特征向量仅张成 $e_1,e_3$ 所在的平面，不包含 $e_2$。不过，
$$
(T-2I)e_2=e_1,\qquad (T-2I)^2e_2=0.
$$
作用一次 $T-2I$ 后，$e_2$ 的像非零，但再次作用即为零。因此 $e_2$ 与 $e_1$ 属于同一广义特征空间：二者张成对应特征值 $2$ 的广义特征空间，其余一维分量对应 $-1$。以下说明当特征多项式分裂时，任意向量均可唯一分解为各广义特征空间中的分量。

## 12.1 广义特征空间与核序列稳定性

**定义 12.2（广义特征空间）。** 设 $V$ 是域 $\mathbb F$ 上的有限维线性空间，$T:V\to V$ 是线性映射。对任意 $\lambda\in\mathbb F$，记
$$
G_\lambda(T)=\{v\in V:\ \exists k\ge 1,\ k\in\mathbb Z,\ (T-\lambda I)^k v=0\},
$$
称为 $T$ 对应于 $\lambda$ 的广义特征空间。其中 $I$ 是 $V$ 上的恒等映射。$G_\lambda(T)$ 的非零向量称为对应于 $\lambda$ 的广义特征向量。

普通特征空间是一次幂的核，广义特征空间是各正整数次幂的核之并。有限维性保证该递增序列最终稳定。

**命题 12.3（核的稳定）。** 设 $V$ 是域 $\mathbb F$ 上的 $n$ 维线性空间，$T:V\to V$ 线性，$\lambda\in\mathbb F$。令 $K_k=\ker((T-\lambda I)^k)$，其中 $k\ge 0$，零次幂取 $I$。则 $K_k\subseteq K_{k+1}$，并且对每个 $k\ge n$ 都有 $K_k=K_n$。因此 $G_\lambda(T)=K_n$ 是 $T$-不变子空间。若 $\lambda$ 不是 $T$ 的特征值，则 $G_\lambda(T)=\{0\}$。

**证明。** 记 $B=T-\lambda I$。若 $B^kv=0$，再施加一次 $B$ 仍得到零，所以 $K_k\subseteq K_{k+1}$。另一方面，
$$
K_{k+1}=\{v\in V:Bv\in K_k\}.
$$
这说明一旦 $K_k=K_{k+1}$，就有 $K_{k+1}=K_{k+2}$，以后也都相等。若从 $K_0=\{0\}$ 到 $K_n$ 的每次包含都严格，维数至少增加到 $n$，于是 $K_n=V$。两种情形下，核序列至迟在第 $n$ 项稳定。

因此 $B$ 的各正整数次幂的核之并恰为 $K_n$。又因 $B$ 与 $T$ 可交换，$B^nTv=TB^nv$，故 $T$ 把 $K_n$ 映入自身。若 $\lambda$ 不是特征值，则 $B$ 是单射，其每个正整数次幂也是单射，因而没有非零向量会归零。

## 12.2 分裂特征多项式与广义特征空间分解

若 $f(t)=\sum_k c_k t^k$，记 $f(T)=\sum_k c_k T^k$，其中常数项作用为 $c_0I$。由 $T^jT^k=T^{j+k}$ 展开可得 $(fg)(T)=f(T)g(T)$。特别地，$T$ 的各个多项式彼此可交换。记 $\chi_T(t)=\det(tI-[T]_{\mathcal B})$ 为特征多项式；换基给出相似矩阵，行列式的乘法性说明 $\chi_T$ 不依赖所选的基。这里把第四章的行列式排列公式用于任意域，其乘法性同样成立，因为只用交换域的代数运算。

**Cayley–Hamilton 定理**给出 $\chi_T(T)=0$，无须假定 $\chi_T$ 分裂。为说明这一点，令 $A=[T]_{\mathcal B}$，写 $Q(t)=\operatorname{adj}(tI-A)=\sum_j t^jQ_j$。这里的伴随矩阵是代数余子式矩阵的转置。对角项是行列式的按行展开，非对角项是一个有两行相同的行列式，因此
$$
(tI-A)Q(t)=\chi_T(t)I.
$$
把两端展开成矩阵多项式，再逐项把 $t^j C$ 送到 $A^j C$，其中 $C$ 为常矩阵。左端的每对 $t^{j+1}Q_j-t^j A Q_j$ 都送到零，右端送到 $\chi_T(A)$，即所求恒等式。这一步只对展开后的和作线性运算，不把矩阵直接代入未展开的乘积。零维时恒等式在零空间上也成立。

另一项工具是多项式的 **Bézout 恒等式**：若 $p,q\in\mathbb F[t]$ 互素，则存在 $b,c\in\mathbb F[t]$ 使 $bq+cp=1$。这是《抽象代数》§6.1 的欧几里得算法与回代。利用特征多项式的互素因子分解构造相应的不变直和分解。

**定理 12.4（广义特征空间直和）。** 设 $V$ 是域 $\mathbb F$ 上的非零有限维线性空间，$T:V\to V$ 线性，且
$$
\chi_T(t)=\prod_{i=1}^r (t-\lambda_i)^{a_i},
$$
其中 $\lambda_1,\ldots,\lambda_r\in\mathbb F$ 两两不同，各 $a_i$ 为正整数。记 $p_i(t)=(t-\lambda_i)^{a_i}$。则
$$
G_{\lambda_i}(T)=\ker p_i(T),\qquad
V=\bigoplus_{i=1}^r G_{\lambda_i}(T).
$$
对每个 $i$，取出直和中第 $i$ 个分量的投影 $P_i:V\to V$ 可以写成 $T$ 的多项式。

**证明。** 先记 $W_i=\ker p_i(T)$，$q_i=\prod_{j\ne i}p_j$，空积取 $1$。由于 $p_i,q_i$ 互素，Bézout 恒等式给出
$$
b_iq_i+c_ip_i=1,\qquad b_i,c_i\in\mathbb F[t].
$$
令 $P_i=b_i(T)q_i(T)$。由 Cayley–Hamilton 定理，
$$
p_i(T)P_i=b_i(T)\chi_T(T)=0,
$$
所以 $P_i$ 把 $V$ 映入 $W_i$。在 $W_i$ 上，等式 $P_i=I-c_i(T)p_i(T)$ 说明 $P_i$ 是恒等映射；在 $W_j$ 上，若 $j\ne i$，则因 $q_i$ 含有因子 $p_j$，$P_i$ 的作用为零。

下面证明各投影之和为恒等映射。固定 $j$，多项式 $1-b_jq_j$ 被 $p_j$ 整除；对 $i\ne j$，$b_iq_i$ 也被 $p_j$ 整除。因此 $1-\sum_i b_iq_i$ 被每个 $p_j$ 整除。各 $p_j$ 是互异一次因子的幂，它们的乘积 $\chi_T$ 也整除这个多项式。代入 $T$，再用 Cayley–Hamilton 定理，得到
$$
I=\sum_{i=1}^r P_i.
$$
于是每个 $v\in V$ 都能写成 $\sum_i P_iv$，且 $P_iv\in W_i$。若 $\sum_i w_i=0$，其中 $w_i\in W_i$，两边作用 $P_j$ 就得到 $w_j=0$。对每个 $j$ 均成立，故所得分解为直和。

最后证明 $W_i$ 确实是整个广义特征空间。按定义，$W_i\subseteq G_{\lambda_i}(T)$。反过来，若 $(T-\lambda_iI)^k v=0$，则对 $j\ne i$，$P_jv$ 同时被 $(T-\lambda_iI)^k$ 和 $p_j(T)$ 消去：前者是因为 $P_j$ 与 $T-\lambda_iI$ 可交换，后者是因为 $P_jv\in W_j$。而 $(t-\lambda_i)^k$ 与 $p_j$ 互素。把它们的 Bézout 等式代入 $T$ 并作用在 $P_jv$ 上，便得 $P_jv=0$。因此 $v=P_iv\in W_i$，所求等式成立。

只有一个特征值时，上述分解就是 $V=G_{\lambda_1}(T)$。若 $V=\{0\}$，特征多项式取 $1$，对应的是空直和。

## 12.3 Jordan 标准形的存在性与唯一性

由广义特征空间直和分解，先研究其中一个分量 $G_{\lambda_i}(T)$。按命题 12.3，它在 $T$ 下不变；按定理 12.4，限制映射 $N_i=(T-\lambda_i I)|_{G_{\lambda_i}(T)}$ 满足 $N_i^{a_i}=0$。因而在该分量上，$T$ 是标量倍恒等映射 $\lambda_i I$ 加上一个幂零映射。

**定义 12.5（Jordan 块与 Jordan 形）。** 对 $\lambda\in\mathbb F$ 和正整数 $s$，记 $J_s(\lambda)$ 为 $s$ 阶矩阵，其主对角线上的元素全为 $\lambda$，紧邻主对角线的上一条对角线上的元素全为 $1$，其余元素为 $0$。特别地，$J_1(\lambda)=[\lambda]$。若一个有限维线性自映射在某组基下的矩阵以这些块为对角块、块外全为零，就称该矩阵为它在 $\mathbb F$ 上的 Jordan 形，这组基称为 Jordan 基。

**定理 12.6（Jordan 形的存在与块的大小）。** 设 $T:V\to V$ 是域 $\mathbb F$ 上有限维线性空间的线性自映射，且 $\chi_T$ 在 $\mathbb F$ 上分裂。则 $T$ 有 Jordan 基，Jordan 块除排列顺序外由 $T$ 唯一确定。对每个特征值 $\lambda$，其块的大小之和等于 $\dim G_\lambda(T)$，也等于 $\lambda$ 在 $\chi_T$ 中的重数。具体地，若 $d_k=\dim\ker(N^k)$，其中 $N=(T-\lambda I)|_{G_\lambda(T)}$，则对每个正整数 $k$，$\lambda$ 对应的大小至少为 $k$ 的块有 $d_k-d_{k-1}$ 个，约定 $d_0=0$。

**证明。** 零维时取空基，没有 Jordan 块。其余情形下，由定理 12.4，只须分别在每个 $G_\lambda(T)$ 上选基。[上一章](11_jordan_chains_for_nilpotent_maps.md)定理 11.7 给出 $N$ 的链基：每条链按 $u_1,\ldots,u_s$ 排列，满足 $Nu_1=0$、$Nu_j=u_{j-1}$（$2\le j\le s$）。

这里各个限制映射都满足这些条件。对其中一条链，$Tu_1=\lambda u_1$，而 $Tu_j=\lambda u_j+u_{j-1}$，故该链给出一个 $J_s(\lambda)$。由直和性，各分量的链基合并后即为 $V$ 的基。每个块对特征多项式贡献 $(t-\lambda)^s$，所以同一 $\lambda$ 的块大小之和既是 $G_\lambda(T)$ 的维数，也是 $\lambda$ 的重数。

再证明唯一性。任一 Jordan 基中，属于 $\lambda$ 的块的向量都能被 $T-\lambda I$ 的某次幂消去。把各块按特征值分组，由定理 12.4 的直和性，属于 $\lambda$ 的这组向量恰构成 $G_\lambda(T)$ 的一组基，其各块就是 $N=(T-\lambda I)|_{G_\lambda(T)}$ 的链。对 $N$ 使用上一章定理 11.8：$d_k-d_{k-1}$ 等于长度至少为 $k$ 的链数，相邻两次计数之差就是恰好长为 $k$ 的块数。因此每种块的重数不随 Jordan 基改变。

**命题 12.7（可对角化部分与幂零部分）。** 设 $V$ 是域 $\mathbb F$ 上的有限维线性空间，$T:V\to V$ 线性，且 $\chi_T$ 在 $\mathbb F$ 上分裂。则存在分解 $T=S+N$，其中 $S$ 在 $\mathbb F$ 上可对角化，$N$ 幂零，且 $SN=NS$。可以取 $S$ 在每个 $G_\lambda(T)$ 上等于 $\lambda I$，此时 $S,N$ 都是 $T$ 的多项式。

**证明。** 若 $V=\{0\}$，取 $S=N=0$。否则用定理 12.4 的投影取 $S=\sum_i\lambda_iP_i$，$N=T-S$。两者都是 $T$ 的多项式，因而可交换。各广义特征空间的基拼成一组 $S$ 的特征向量基。在 $G_{\lambda_i}(T)$ 上，$N$ 就是 $T-\lambda_i I$ 的限制，其 $a_i$ 次幂为零。于是取 $m=\max_i a_i$ 就有 $N^m=0$。

在 Jordan 基下，加法分解的主对角元组成 $S$ 的矩阵，各块的超对角元 $1$ 组成 $N$ 的矩阵。

## 12.4 Jordan 基的计算

**例 12.8（利用广义特征空间投影求 Jordan 基）。** 设 $T:\mathbb R^3\to\mathbb R^3$ 在标准基下的矩阵为
$$
A=\begin{pmatrix}
2&1&0\\
0&-1&1\\
0&0&2
\end{pmatrix}.
$$
求它的广义特征空间和一组 Jordan 基，并写出相应的 Jordan 形。

**解。** 由上三角矩阵的特征多项式，$\chi_T(t)=(t-2)^2(t+1)$。对特征值 $-1$，定理 12.4 的证明取 $q(t)=(t-2)^2$。因为 $q(-1)=9$，所以 $1-q(t)/9$ 被 $t+1$ 整除。对应的投影在标准基下就是 $(A-2I)^2/9$。直接计算得
$$
(A-2I)^2\begin{pmatrix}x\\y\\z\end{pmatrix}
=(z-3y)\begin{pmatrix}1\\-3\\0\end{pmatrix}.
$$
投影的像是 $G_{-1}(T)=\mathbb R(1,-3,0)^{\mathsf T}$，核是 $G_2(T)=\{(x,y,z)^{\mathsf T}:z=3y\}$。

在 $G_2(T)$ 中，取 $u_2=(0,1,3)^{\mathsf T}$，再算得 $u_1=(A-2I)u_2=(1,0,0)^{\mathsf T}$，且 $(A-2I)u_1=0$。平面中的任一向量 $(x,y,3y)^{\mathsf T}$ 都唯一写成 $xu_1+yu_2$，所以该链构成此平面的一组基。再取 $w=(1,-3,0)^{\mathsf T}$ 作为 $G_{-1}(T)$ 的基。由直和性，$(u_1,u_2,w)$ 是一组 Jordan 基，并且
$$
[T]_{(u_1,u_2,w)}
=\begin{pmatrix}
2&1&0\\
0&2&0\\
0&0&-1
\end{pmatrix}.
$$
这正是例 12.1 的矩阵。原矩阵在标准基下未呈现广义特征空间的块对角分解，而 Jordan 基给出该分解。

## 12.5 特征多项式在实数域上不分裂的情形

**例 12.9（实平面旋转与复数域上的 Jordan 形）。** 考察[第六章](06_eigenvalues_and_invariant_subspaces.md)中的实平面旋转 $R(x,y)=(-y,x)$，研究其广义特征空间是否张成定义域。它的特征多项式是 $t^2+1$，在 $\mathbb R$ 上不分裂。对任意 $\lambda\in\mathbb R$，$R-\lambda I$ 的矩阵行列式是 $\lambda^2+1>0$，所以它和它的每个正整数次幂都可逆。于是所有实广义特征空间都是 $\{0\}$，其和不等于 $\mathbb R^2$。同样，$R$ 不存在由定义 12.5 的实标量 Jordan 块组成的 Jordan 形，否则其特征多项式必是实一次因子的乘积。

若把同一矩阵看成 $\mathbb C^2$ 上的线性映射，$t^2+1=(t-i)(t+i)$ 就分裂了。对 $\lambda=i,-i$，向量 $(1,-\lambda)^{\mathsf T}$ 被送到 $(\lambda,1)^{\mathsf T}=\lambda(1,-\lambda)^{\mathsf T}$。由定理 12.4，这两个不同特征值的特征向量张成两个直和分量，合起来是一组基。在复数域上该矩阵的条目不变，但允许的特征值属于复数域。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1**　设 $T:\mathbb R^4\to\mathbb R^4$ 由
$$
T(x_1,x_2,x_3,x_4)=(3x_1+x_2+x_4,\ 3x_2+x_3,\ 3x_3,\ 3x_4)
$$
给出。求 $T-3I$ 的前三个正整数次幂的核，以及 $G_3(T)$。给出一组 Jordan 基并写出相应的矩阵。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2**　设 $T$ 是有限维实线性空间的线性自映射，且 $\chi_T(t)=(t-1)^6(t+2)^3$。已知
$$
\dim\ker(T-I)=3,\qquad
\dim\ker((T-I)^2)=5,\qquad
\dim\ker(T+2I)=2.
$$
确定全部 Jordan 块。再求所有使 $(T-I)^r(T+2I)^s=0$ 成立的非负整数对 $(r,s)$。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3**　设 $T$ 是三维实线性空间的线性自映射，$\chi_T(t)=(t-1)^2(t+1)$。把分别投到 $G_1(T)$ 和 $G_{-1}(T)$ 的直和投影 $P_1,P_{-1}$ 写成 $T$ 的次数不超过二的多项式。再用这两个投影表示 $T^m$，其中 $m$ 是任意非负整数。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4**　设 $T:V\to V$ 是域 $\mathbb F$ 上有限维线性空间的线性自映射，且 $\chi_T$ 在 $\mathbb F$ 上分裂。若 $T=D+M$，其中 $D$ 在 $\mathbb F$ 上可对角化，$M$ 幂零且 $DM=MD$，证明 $D,M$ 必分别等于命题 12.7 中构造的 $S,N$。提示：先看 $D$ 的每个特征空间在 $M$ 下是否不变。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5**　设 $T$ 在 $\mathbb R^3$ 的标准基下有矩阵
$$
A=\begin{pmatrix}
2&1&0\\
0&0&-1\\
0&1&0
\end{pmatrix}.
$$
求 $T$ 唯一的实特征值所对应的广义特征空间，说明为什么它不等于 $\mathbb R^3$。再把同一矩阵视为 $\mathbb C^3$ 上的线性映射，给出一组 Jordan 基和相应的 Jordan 形。

</div>
