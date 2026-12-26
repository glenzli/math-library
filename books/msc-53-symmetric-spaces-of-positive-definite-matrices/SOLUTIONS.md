# 练习解答

## 第一章　在每个正定矩阵处作点对称

<div data-mb-solution="spd01-diagonal-metric-solution" data-mb-for="spd01-diagonal-metric">

**1.1　逐项读出一个切向量的长度。** $(P^{-1}U)_{ij}=U_{ij}/\lambda_i$，所以
$$
g_P(U,V)=\sum_{i,j}\frac{U_{ij}V_{ji}}{\lambda_i\lambda_j}
=\sum_i\frac{U_{ii}V_{ii}}{\lambda_i^2}
  +2\sum_{i<j}\frac{U_{ij}V_{ij}}{\lambda_i\lambda_j}.
$$
最后一步使用 $U,V$ 对称。题中对角项分别给 $1$、$4^2/4^2=1$，非对角项给 $2\cdot2^2/(1\cdot4)=2$，所以 $\|U\|_P^2=4$。

</div>

<div data-mb-solution="spd01-shear-congruence-solution" data-mb-for="spd01-shear-congruence">

**1.2　剪切后的正交方向。** 新基点 $Q=AA^{\mathsf T}$，而 $U',V'$ 分别取合同后的切向量。矩阵为
$$
Q=\begin{pmatrix}2&1\\1&1\end{pmatrix},\quad
Q^{-1}=\begin{pmatrix}1&-1\\-1&2\end{pmatrix},\quad
U'=\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
V'=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
相乘得到 $Q^{-1}U'=\begin{pmatrix}1&0\\-1&0\end{pmatrix}$ 和 $Q^{-1}V'=\begin{pmatrix}0&0\\1&1\end{pmatrix}$。前者乘后者为零矩阵，故 $g_Q(U',V')=0$。两矩阵各自平方等于原矩阵，且迹均为一，故 $g_Q(U',U')=g_Q(V',V')=1$。

</div>

<div data-mb-solution="spd01-determinant-one-solution" data-mb-for="spd01-determinant-one">

**1.3　行列式为一的层。** 用 $\det(P+tU)=\det P\cdot\det(I+tP^{-1}U)$。由行列式的多线性，后一行列式的一次项是 $t\operatorname{tr}(P^{-1}U)$，所以取对数后的一阶导数为 $\operatorname{tr}(P^{-1}U)$。此线性泛函在 $U=P$ 处取值 $n\ne0$，故 $\log\det=0$ 是正则水平集。其在 $P$ 处的切空间为
$$
\{U\in\mathrm{Sym}(n):\operatorname{tr}(P^{-1}U)=0\}.
$$
若 $\det P=1$，则 $\det s_P(Q)=(\det P)^2/\det Q=(\det Q)^{-1}$。特别地，$s_P$ 将行列式为一的层映入自身，且由对合性知它在该层上是双射。

</div>

<div data-mb-solution="spd01-explicit-symmetry-solution" data-mb-for="spd01-explicit-symmetry">

**1.4　非交换的点对称。** $Q^{-1}=\frac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$，所以
$$
s_P(Q)=\tfrac13\begin{pmatrix}8&-2\\-2&2\end{pmatrix}.
$$
该矩阵的逆为 $\begin{pmatrix}1/2&1/2\\1/2&2\end{pmatrix}$。再从左右各乘一次 $P$，得到 $\begin{pmatrix}2&1\\1&2\end{pmatrix}=Q$。

</div>

<div data-mb-solution="spd01-isotropy-orbits-solution" data-mb-for="spd01-isotropy-orbits">

**1.5　单位阵的稳定子如何作用。** 合同作用的微分将 $U$ 送到 $BUB^{\mathsf T}$。因 $B^{\mathsf T}=B^{-1}$，这是相似变换，保持重数计的特征值。反过来，若两个对称矩阵同谱，正交对角化并把两份特征值按相同顺序排列，得 $U=SDS^{\mathsf T}$、$V=TDT^{\mathsf T}$。取 $B=TS^{\mathsf T}$，便有 $BUB^{\mathsf T}=V$。在单位阵处，切向量长度平方是 $\operatorname{tr}(U^2)$，即特征值各自平方的和，同轨道的向量因此同长。

</div>

## 第二章　用矩阵指数写出测地线

<div data-mb-solution="spd02-scalar-log-solution" data-mb-for="spd02-scalar-log">

**2.1　正实数的距离。** 将 $1\times1$ 矩阵写成正数 $x$，对标量切向量 $u,v$ 有 $g_x(u,v)=uv/x^2$。对数坐标的微分为 $u/x$，所以它把度量送到实线上的标准内积。对数是到实线的双射，且保持所有分段光滑路径的长度，因此也保持路径长度下确界。在实线中，从 $\log p$ 到 $\log q$ 的仿射直线长度为 $|\log q-\log p|$，任一路径至少如此长。指数映回得到 $p(t)=p^{1-t}q^t$，距离为 $|\log(q/p)|$。

</div>

<div data-mb-solution="spd02-diagonal-ends-solution" data-mb-for="spd02-diagonal-ends">

**2.2　两个对角端点。** 归一化矩阵为 $P_0^{-1/2}QP_0^{-1/2}=\operatorname{diag}(16,1/4)$。取其 $t$ 次幂再换回原基点，得
$$
P(t)=\operatorname{diag}\bigl(16^t,4(1/4)^t\bigr).
$$
当 $t=1/2$ 时得到 $\operatorname{diag}(4,2)$。由定理 2.2，弧长为 $\sqrt{(\log16)^2+(\log4)^2}=\sqrt5\,\log4$。

</div>

<div data-mb-solution="spd02-offdiagonal-initial-solution" data-mb-for="spd02-offdiagonal-initial">

**2.3　非对角初速度。** $S=P_0^{-1/2} V P_0^{-1/2}=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，所以 $S^2=I$，且其特征值为 $1,-1$。在两特征方向上核对得 $e^{tS}=\cosh(t)I+\sinh(t)S$，故
$$
P(t)=\begin{pmatrix}4\cosh t&2\sinh t\\2\sinh t&\cosh t\end{pmatrix}.
$$
代入 $t=0$ 和直接求导分别给 $P_0,V$。沿途行列式为 $4(\cosh^2t-\sinh^2t)=4$。速度范数为 $\sqrt{\operatorname{tr}(S^2)}=\sqrt2$。

</div>

<div data-mb-solution="spd02-determinant-along-geodesic-solution" data-mb-for="spd02-determinant-along-geodesic">

**2.4　行列式如何变化。** 令 $R=P_0^{-1/2}QP_0^{-1/2}$，则 $P(t)=P_0^{1/2}R^tP_0^{1/2}$。由正交对角化，$\det R^t=(\det R)^t$。因此
$$
\det P(t)=\det P_0\cdot(\det R)^t
=(\det P_0)^{1-t}(\det Q)^t .
$$
若两端行列式相等，右侧对 $t$ 恒定，整段测地线留在同一个水平集内。

</div>

<div data-mb-solution="spd02-midpoint-equation-solution" data-mb-for="spd02-midpoint-equation">

**2.5　用一个矩阵方程找中点。** 设 $R=P^{-1/2} Q P^{-1/2}$。中点是 $M=P^{1/2}R^{1/2}P^{1/2}$，所以 $MP^{-1}M=P^{1/2}R P^{1/2}=Q$。若另一个正定对称矩阵 $M'$ 满足同一等式，则 $P^{-1/2}M'P^{-1/2}$ 是 $R$ 的正定平方根。正定平方根唯一，故 $M'=M$。

沿原测地线 $\gamma(t)=P^{1/2}R^tP^{1/2}$，逆矩阵为 $P^{-1/2}R^{-t}P^{-1/2}$。故
$$
s_M(\gamma(t))=M\gamma(t)^{-1}M
=P^{1/2}R^{1/2}R^{-t}R^{1/2}P^{1/2}
=P^{1/2}R^{1-t}P^{1/2}=\gamma(1-t).
$$
特别地，它交换两个端点并固定中点。

</div>
