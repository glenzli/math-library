# 第二百章　Faddeev–LeVerrier 递推、余子式伴随阵与谱投影

上一章建立了幂迹与特征多项式系数之间的标量递推。将矩阵幂纳入递推关系，可以得到 Faddeev–LeVerrier 矩阵递推及余子式伴随阵的多项式表示。同一组递推矩阵可用于计算特征多项式、矩阵逆、预解式与简单特征值的谱投影。本章推导相应的有限代数公式。

## 200.1 Faddeev–LeVerrier 矩阵递推

沿用第199章的复矩阵 $A\in\mathbb C^{n\times n}$ 和特征系数 $c_1,\ldots,c_n$。定义
$$
M_0=I,\qquad
M_k=A M_{k-1}+c_k I\quad (1\le k\le n).
\tag{200.1}
$$
由定义归纳可得 $M_k=A^k+c_1A^{k-1}+\cdots+c_kI$。

**定理200.1（Faddeev–LeVerrier 递推）。** 从 $M_0=I$ 开始，可按
$$
c_k=-\frac1k\operatorname{tr}(A M_{k-1}),\qquad
M_k=A M_{k-1}+c_k I
\tag{200.2}
$$
对 $k=1,\ldots,n$ 顺次求出全部特征系数，且 $M_n=0$。

**证明。** 对递推指标归纳。假设已求得特征多项式的前 $k-1$ 个系数，则
$$
\operatorname{tr}(A M_{k-1})
=s_k+c_1s_{k-1}+\cdots+c_{k-1}s_1
=-kc_k,
$$
末个等式由 (199.3) 得到，因此递推所得第 $k$ 个系数即为相应的特征系数。初值无需待定系数，故归纳成立。最后，由 Cayley–Hamilton 定理得 $M_n=p_A(A)=0$。$\square$

例如 $A=\begin{pmatrix}2&1\\3&4\end{pmatrix}$。递推先得到 $c_1=-6$ 与
$$
M_1=\begin{pmatrix}-4&1\\3&-2\end{pmatrix}.
$$
矩阵乘法给出 $AM_1=-5 I$，故 $c_2=5,M_2=0$，因此 $p_A(z)=z^2-6z+5$。

上述递推为精确算术下的代数恒等式。浮点计算中的矩阵乘法与迹可能发生相消误差，递推的代数正确性本身不保证数值稳定性。计算近似特征值时，须另行考察相应算法的误差性质。

## 200.2 伴随阵、预解式与行列式导数

记 $\operatorname{adj}(Q)$ 为矩阵 $Q$ 的余子式伴随阵，即代数余子式矩阵的转置；它满足 $Q\operatorname{adj}(Q)=\operatorname{adj}(Q)Q=\det(Q)I$。约定零阶行列式为1，所以一阶矩阵 $Q=(q)$ 的伴随阵为 $(1)$，即使 $q=0$ 也成立。这与复共轭转置 $Q^*$ 是不同的矩阵运算。

**定理200.2（余子式伴随阵的多项式表示）。** 对所有 $z\in\mathbb C$，
$$
\operatorname{adj}(zI-A)
=\sum_{k=0}^{n-1} z^{n-1-k}M_k.
\tag{200.3}
$$

**证明。** 将右端记为 $R(z)$。利用 $M_0=I$、$M_k-AM_{k-1}=c_k I$ 与 $AM_{n-1}=-c_nI$（来自 $M_n=0$），按幂次合并同类项：
$$
\begin{aligned}
(zI-A)R(z)
&=z^n I+\sum_{k=1}^{n-1}z^{n-k}(M_k-AM_{k-1})-AM_{n-1}\\
&=(z^n+c_1z^{n-1}+\cdots+c_n)I\\
&=p_A(z)I.
\end{aligned}
$$
当 $p_A(z)\ne0$，两侧左乘 $(zI-A)^{-1}$，由余子式恒等式得到 $R(z)=\operatorname{adj}(zI-A)$。两者都是关于 $z$ 的矩阵多项式，且在除有限个点外的所有 $z$ 上相等，故由各矩阵元素的多项式恒等性，在所有 $z$ 上相等。$\square$

因此，当 $z$ 不属于谱时，
$$
(zI-A)^{-1}=\frac{R(z)}{p_A(z)}.
\tag{200.4}
$$
特别地 $A$ 可逆时 $c_n\ne0$，由 $AM_{n-1}=-c_n I$ 可得 $A^{-1}=-M_{n-1}/c_n$。由上一节的二阶实例得到 $A^{-1}=\frac15\begin{pmatrix}4&-1\\-3&2\end{pmatrix}$，与原矩阵的乘积为单位阵。

对任意方阵 $Q$ 与同阶方向矩阵 $H$，行列式的一阶方向导数为
$$
\left.\frac{d}{dt}\det(Q+tH)\right|_{t=0}
=\operatorname{tr}(\operatorname{adj}(Q)H).
\tag{200.5}
$$
利用行列式对各行的多线性可知，每个一次项恰由 $H$ 的一行及其余各行原矩阵元素构成，沿该行展开后求和得到 $\sum_{i,j}\operatorname{cof}_{ij}(Q)H_{ij}$，该式等于右端矩阵积的迹。该公式也适用于奇异矩阵 $Q$，无需引入 $Q^{-1}$。应用于 $Q=zI-A,H=I$，有 $p'_A(z)=\operatorname{tr}R(z)$。

## 200.3 简单特征值的谱投影

设 $\lambda$ 为 $p_A$ 的简单根，即 $p_A'(\lambda)\ne0$。定义
$$
P_\lambda=\frac{R(\lambda)}{p_A'(\lambda)}.
\tag{200.6}
$$

**定理200.3（简单特征值的余子式谱投影）。** $P_\lambda$ 为以 $\ker(A-\lambda I)$ 为像、其余广义特征空间的直和为核的秩一投影；特别地
$$
P_\lambda^2=P_\lambda,\quad AP_\lambda=P_\lambda A=\lambda P_\lambda,\qquad
\operatorname{tr}P_\lambda=1.
$$

**证明。** 简单特征值的广义特征空间为一维，与特征空间相同。根据广义特征空间分解，将 $A$ 相似于 $\operatorname{diag}(\lambda,T)$，其中 $T$ 的谱不含 $\lambda$（若 $n=1$，第二块为空，并依前述约定取 $\det(zI-T)=1$）。相似变换下由 (200.1) 可知 $R(z)$ 也作相同的相似变换。在此块坐标中，记 $q(z)=\det(zI-T)$，于是 $p_A(z)=(z-\lambda)q(z)$，$q(\lambda)=p_A'(\lambda)\ne0$。当 $p_A(z)\ne0$ 时，利用 (200.4)：
$$
R(z)=p_A(z)(zI-A)^{-1}
=\begin{pmatrix}q(z)&0\\0&p_A(z)(zI-T)^{-1}\end{pmatrix}.
$$
令 $z\to\lambda$。因为 $\lambda I-T$ 可逆，对应逆矩阵在该点的某个邻域内连续且有界；$p_A(z)\to0$，故第二块趋于零。由于左端为矩阵多项式，在该分块坐标中得
$$
R(\lambda)=\begin{pmatrix}p_A'(\lambda)&0\\0&0\end{pmatrix}.
$$
除以 $p_A'(\lambda)$ 就得到 $\operatorname{diag}(1,0)$，变换回原坐标即得所述投影。其余结论由该分块表示直接得到。$\square$

等价地，简单特征值处预解式的极限满足
$$
\lim_{\substack{z\to\lambda\\z\notin\sigma(A)}}(z-\lambda)(zI-A)^{-1}=P_\lambda.
$$
该投影公式不要求 $A$ 正规，所以 $P_\lambda$ 未必是正交投影。若 $\lambda$ 是重复根，则 $p_A'(\lambda)=0$，简单根公式不再适用。例如 $A=I_2$ 的唯一谱值是1，其完整谱投影为 $I_2$，但 $R(1)=0,p_A'(1)=0$，式 (200.6) 无法定义。对于重复特征值，完整谱投影仍是预解式在该点的 Laurent 展开中 $(z-\lambda)^{-1}$ 的系数。这可直接在广义特征空间分解下证明：在 $E_\lambda$ 上，令 $A|_{E_\lambda}=\lambda I+N$、$N^d=0$，则 $(zI-A|_{E_\lambda})^{-1}=\sum_{h=0}^{d-1}N^h/(z-\lambda)^{h+1}$（乘回 $zI-A|_{E_\lambda}$ 即得单位算子）。因此 $(z-\lambda)^{-1}$ 的系数在 $E_\lambda$ 上为 $I$；其余广义特征空间上的预解式在 $\lambda$ 处解析，没有负次幂项。将各块合并并变换回原坐标，所得系数即为沿其余广义特征空间投影至 $E_\lambda$ 的投影，其秩为 $\lambda$ 的代数重数。若 $N\ne0$，预解式还有更高阶极点项，不能一般地使用简单根处乘 $(z-\lambda)$ 后取极限的公式。

## 习题

<div data-mb-exercise="ch200-ex01">

**200.1** 对 $A=\begin{pmatrix}1&2\\3&1\end{pmatrix}$ 使用递推 (200.2) 求 $c_1,c_2,M_1,M_2$，再由 $M_1$ 和 $c_2$ 求逆矩阵并验证。

</div>

<div data-mb-exercise="ch200-ex02">

**200.2** 对三阶幂零矩阵 $A=\begin{pmatrix}0&1&0\\0&0&1\\0&0&0\end{pmatrix}$ 求出全部 $M_k$，写出 $\operatorname{adj}(zI-A)$，并在 $z\ne0$ 时写出预解式。

</div>

<div data-mb-exercise="ch200-ex03">

**200.3** 对 $A=\begin{pmatrix}1&2\\0&3\end{pmatrix}$，用公式 (200.6) 计算两简单特征值对应的投影，验证它们之和为单位阵、两种次序的乘积均为零，并判定是否为正交投影。

</div>

<div data-mb-exercise="ch200-ex04">

**200.4** 令 $Q=\begin{pmatrix}1&2\\2&4\end{pmatrix}$，$H=\begin{pmatrix}2&1\\-1&3\end{pmatrix}$。不使用 $Q^{-1}$，由 (200.5) 求 $\det(Q+tH)$ 的一次项系数，并直接展开验证。

</div>

<div data-mb-exercise="ch200-ex05">

**200.5** 若 $A$ 有 $n$ 个两两不同的复特征值 $\lambda_i$，利用定理200.3证明 $\sum_{i=1}^nP_{\lambda_i}=I$ 与 $A=\sum_{i=1}^n\lambda_iP_{\lambda_i}$，并推出任意多项式 $f$ 的谱投影表示。

</div>
