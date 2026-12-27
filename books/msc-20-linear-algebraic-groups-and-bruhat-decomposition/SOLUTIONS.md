# 习题解答

## 第一章

<div data-mb-solution="answer-lag-01-determinant-coordinate" data-mb-for="lag-01-determinant-coordinate">

**1.1。** 若 $z\det A=1$，则 $A$ 可逆且 $z=(\det A)^{-1}$。投影 $(A,z)\mapsto A$ 因而是给定映射的反函数。投影连续，而给定映射的各坐标是矩阵元或分母处处非零的有理式，代入零点条件并清去分母便知它也连续。运输群运算得

$$
(A,z)(A',z')=(AA',zz'),\qquad
(A,z)^{-1}=(z\operatorname{adj}(A),\det A).
$$

乘积仍满足方程，因为 $zz'\det(AA')=(z\det A)(z'\det A')=1$。在逆元公式中，$z\operatorname{adj}(A)=A^{-1}$，第二坐标 $\det A$ 是 $\det(A^{-1})$ 的倒数，所以也满足方程。显示式的各坐标都是多项式。

</div>

<div data-mb-solution="answer-lag-01-roots-of-unity" data-mb-for="lag-01-roots-of-unity">

**1.2。** 由 $m\ge 1$ 和 $a\ge 0$ 知 $m_0\ge 1$。在特征 $p$ 下，$t^m-1=(t^{m_0}-1)^{p^a}$，所以两多项式的根集相同。由于 $k$ 代数闭，$m_0$ 次多项式 $t^{m_0}-1$ 在 $k$ 中分裂。每个根非零，且 $p\nmid m_0$，所以导数 $m_0t^{m_0-1}$ 在根处非零。因而有恰好 $m_0$ 个不同根。它们构成有限离散空间，恰在 $m_0=1$ 时连通。特别地，$m=1$ 时只有根 $1$。$m=6$ 时，特征 $2$ 有 $3$ 个根，特征 $3$ 有 $2$ 个根。

</div>

<div data-mb-solution="answer-lag-01-diagonal-conjugation" data-mb-for="lag-01-diagonal-conjugation">

**1.3。** 对标准基向量作用可见 $tE_{ij}t^{-1}=(t_i/t_j)E_{ij}$。于是

$$
t u(a,b,c)t^{-1}
=u\left(\frac{t_1}{t_2}a,\frac{t_2}{t_3}b,\frac{t_1}{t_3}c\right).
$$

若要恒等于 $u(a,b,c)$，先取 $(a,b,c)=(1,0,0)$ 和 $(0,1,0)$，得到 $t_1=t_2=t_3$。反过来，标量矩阵与所有矩阵交换。

</div>

<div data-mb-solution="answer-lag-01-derived-unitriangular-four" data-mb-for="lag-01-derived-unitriangular-four">

**1.4。** 设 $X=aE_{ij},Y=bE_{j\ell}$。则 $X^2=Y^2=YX=0$，且 $XY=abE_{i\ell}$ 从右乘 $X$ 或 $Y$ 后都为零。使用命题 1.3 中的交换子式可得

$$
[I+aE_{ij},I+bE_{j\ell}]=I+abE_{i\ell}.
$$

命题 1.3 先给出 $U^{(1)}\subseteq U_2$。对指标三元组 $(1,2,3)$、$(1,2,4)$、$(2,3,4)$ 应用显示式，令 $b=1$、$a$ 任取，分别得到任意 $E_{13},E_{14},E_{24}$ 的单格初等元。它们的乘积可填满 $U_2$ 的三个格，因为 $J_2J_2\subseteq J_4=0$，这些元相乘只把系数相加。故 $U^{(1)}=U_2$。再用 $[U_2,U_2]\subseteq U_4=\{I\}$，得 $U^{(2)}=\{I\}$。

</div>

<div data-mb-solution="answer-lag-01-triangular-determinant-one" data-mb-for="lag-01-triangular-determinant-one">

**1.5。** $B\cap SL_n(k)$ 在 $GL_n(k)$ 中由下三角为零和行列式为 $1$ 的方程切出。可以任取 $n-1$ 个非零的前置对角元 $d_1,\ldots,d_{n-1}$，令 $d_n=(d_1\cdots d_{n-1})^{-1}$，各严格上三角格自由。参数空间是 $k^{(n-1)+n(n-1)/2}$ 中 $d_1\cdots d_{n-1}\ne 0$ 的开集，参数化及其逆连续，故群不可约并连通。它是可解群 $B$ 的子群，子群每层导出群都包含于 $B$ 的对应层，故它可解。对角元同态的像是对角元乘积为 $1$ 的对角群，核正是 $U$。当 $n=1$，空乘积为 $1$，得到群 $\{I\}$。

</div>

## 第二章

<div data-mb-solution="answer-lag-02-dense-cyclic" data-mb-for="lag-02-dense-cyclic">

**2.1。** 闭包包含于 $T_1=\{\operatorname{diag}(t,t^{-1}):t\in\mathbb C^\times\}$，因为非对角格为零、行列式为 $1$ 都是闭条件。反过来，设一条矩阵元的多项式方程在题给集合上恒成立。把 $A=\operatorname{diag}(t,t^{-1})$ 代入，所得 Laurent 多项式在所有 $t=2^m$ 上为零。乘适当的 $t$ 的幂化为一元多项式，仍有无限多个不同根，只能是零多项式。于是该方程在 $T_1$ 上恒成立，故任何包含题给集合的相对闭集也都包含 $T_1$。$T_1$ 的参数是 $\mathbb C^\times$，取第一个对角元为逆映射。参数化与逆都连续，命题 1.2 给出其连通性。

</div>

<div data-mb-solution="answer-lag-02-real-rotations" data-mb-for="lag-02-real-rotations">

**2.2。** 记这样的矩阵为 $R(a,b)$。乘法给出 $R(a,b)R(c,d)=R(ac-bd,ad+bc)$，两槽平方和是 $(a^2+b^2)(c^2+d^2)=1$，逆元是 $R(a,-b)$。该乘法交换，且矩阵的形状及行列式为 $1$ 都是多项式方程。映射 $\theta\mapsto R(\cos\theta,\sin\theta)$ 是从 $[0,2\pi]$ 的欧氏连续满射。故 $R$ 欧氏连通，也就 Zariski 连通，因为多项式零点在欧氏拓扑下闭。$R(0,1)$ 的特征多项式 $X^2+1$ 在 $\mathbb R$ 中没有根，因此任何实直线都无法对整个 $R$ 不变。引理 2.2 在取单个算子的特征值时使用了代数闭性，这个旋转恰好在这一步失败。

</div>

<div data-mb-solution="answer-lag-02-affine-line" data-mb-for="lag-02-affine-line">

**2.3。** 参数 $(t,u)$ 给出 $G$ 与仿射平面中 $t\ne 0$ 的开集的同胚，故 $G$ 连通。取 $u(v)=I+vE_{12}$ 和 $d(t)=\operatorname{diag}(t,1)$。取左上对角元为同态 $G\to k^\times$，核是全体 $u(v)$，所以 $G^{(1)}$ 包含于该核。另一方面

$$
[d(t),u(v)]=u((t-1)v).
$$

固定任一 $t\in k^\times$ 且 $t\ne 1$，便随 $v$ 得到核的全部元素，故核就是 $G^{(1)}$。直线 $k e_1$ 明显不变。若另一条不变直线含有向量 $a e_1+b e_2$ 且 $b\ne 0$，用 $u(1)$ 作用再减原向量，就得到 $b e_1$ 也在这条直线内。这会迫使 $b=0$，所以唯一不变直线是 $k e_1$。

</div>

<div data-mb-solution="answer-lag-02-borel-normalizer" data-mb-for="lag-02-borel-normalizer">

**2.4。** 对 $b\in B$ 与任意 $i$，有 $b(gE_i)=g(g^{-1}bg)E_i=gE_i$。这里 $g^{-1}bg\in B$ 来自正规化条件。于是 $gE_\bullet$ 是一条 $B$ 不变完整旗。由定理 2.6，这条旗只能等于 $E_\bullet$，所以 $g$ 属于稳定子 $B$。反向包含由 $B$ 是子群而成立。

</div>

<div data-mb-solution="answer-lag-02-shear-flags" data-mb-for="lag-02-shear-flags">

**2.5。** $E_{12},E_{13}$ 两两相乘皆为零，故群运算就是把 $(a,b)$ 相加，逆元取相反数。其矩阵形状由线性等式限定，两个自由格给出到 $k^2$ 的同胚，因此它闭且连通。每个群元素的全部特征值是 $1$。对 $v=x e_1+y e_2+z e_3$，作用产生的差为 $(ay+bz)e_1$，对全部 $a,b$ 消失等价于 $y=z=0$。所以唯一非零共同特征空间是平凡特征标的 $ke_1$。任一不变直线都给出共同特征向量，只能是 $ke_1$。任一含 $ke_1$ 的平面在作用下仍保持，因为每个向量的变动都落在 $ke_1$ 中。因此全部不变完整旗正由包含 $ke_1$ 的平面给出。

</div>

## 第三章

<div data-mb-solution="answer-lag-03-two-by-two" data-mb-for="lag-03-two-by-two">

**3.1。** 若 $c=0$，矩阵已经在 $B$ 内，排列为恒等。若 $c\ne 0$，先做第 $1$ 行减去第 $2$ 行的 $a/c$ 倍，再把第 $2$ 行除以 $c$，得到

$$
\begin{pmatrix}0&\beta\\1&d/c\end{pmatrix},
\qquad \beta=b-ad/c=-\det(g)/c\ne 0 .
$$

第 $2$ 列减去第 $1$ 列的 $d/c$ 倍，再把第 $2$ 列除以 $\beta$，得到 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$。每步都由左乘或右乘可逆上三角矩阵实现，所得排列交换两维基向量。

</div>

<div data-mb-solution="answer-lag-03-moving-minor" data-mb-for="lag-03-moving-minor">

**3.2。** 沿第一行展开得 $\det(g_t)=1$；两个角子式是

$$
\Delta_1(g_t)=t,\qquad
\Delta_2(g_t)=\det\begin{pmatrix}1&0\\t&1\end{pmatrix}=1.
$$

$t=0$ 时三列分别是 $e_2,e_3,e_1$，故排列为 $(2,3,1)$。$t\ne 0$ 时两个角子式都非零，由命题 3.5 证明中的纯秩判据得 $w_0=(3,2,1)$。$g_tE_1$ 由 $e_2+t e_3$ 张成。它与 $E_2$ 的交在 $t=0$ 时是一维，在 $t\ne 0$ 时为零，所以 $d_{2,1}$ 恰在两种位置间改变。

</div>

<div data-mb-solution="answer-lag-03-flag-coordinates" data-mb-for="lag-03-flag-coordinates">

**3.3。** 逐列使用 $i<w(j)$ 且 $w^{-1}(i)>j$。第一列的两个自由行是 $1,2$，第二列的主元行是 $1$，没有更小行。第三列的主元行是 $4$，较小行里只有 $2$ 尚未做过主元。第四列没有剩下的自由行。因此各列是

$$
v_1=e_3+a e_1+b e_2,\quad v_2=e_1,\quad
v_3=e_4+c e_2,\quad v_4=e_2,\qquad a,b,c\in k .
$$

$\lambda v_1+\mu v_2$ 在 $E_2$ 中当且仅当 $\lambda=0$，因为它的第三格是 $\lambda$。因此与 $E_2$ 的交就是 $k e_1$，$d_{2,2}=1$。

</div>

<div data-mb-solution="answer-lag-03-torus-normalizer" data-mb-for="lag-03-torus-normalizer">

**3.4。** $T$ 的共同特征直线恰是坐标线。因为可取一个对角元两两不同的元素，其全部特征直线已是坐标线。若 $gTg^{-1}=T$，则对所有 $t\in T$ 有 $t(ge_i)=g(g^{-1}tg)e_i$，所以 $g$ 置换这些直线。它的每列恰有一个非零格，可逆性使这些格分布在不同行。反之，每个这样的矩阵把坐标线置换，故把对角群共轭到自身。正规化子作用在坐标线上给出到 $S_n$ 的群同态，其像中有所有 $P_w$，核是逐条固定坐标线的矩阵群 $T$，所以商是 $S_n$。

</div>

<div data-mb-solution="answer-lag-03-finite-flag-count" data-mb-for="lag-03-finite-flag-count">

**3.5。** 每种相对位置的自由参数个数为 $\ell(w)$，每个自由格有 $q$ 种取值，所以该位置有 $q^{\ell(w)}$ 条旗。把互不相交的位置加起来得左式。另一方面，$m$ 维空间有 $q^m-1$ 个非零向量，每条直线上有 $q-1$ 个，都恰归在自己的直线上，故直线数是 $(q^m-1)/(q-1)=1+q+\cdots+q^{m-1}$。已选 $F_{i-1}$ 后，可选的 $F_i$ 与 $k^n/F_{i-1}$ 的直线一一对应，靠的是取原像。商空间的维数从 $n$ 依次降到 $1$，逐步相乘便得右式。

</div>
