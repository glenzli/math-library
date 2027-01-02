# 第一百九十五章　一般矩阵的主平方根与块符号函数

正定 Hermitian 矩阵有唯一的正定平方根，而一般复矩阵未必可酉对角化，且其平方根可能不唯一。若规定平方根的特征值都在右半平面，在适当的原矩阵谱条件下，可由此唯一确定平方根。本章用 Jordan 块的有限多项式建立主平方根的存在性，通过 Sylvester 恒等式证明唯一性，并建立它与矩阵符号函数的关系。

## 195.1 谱条件和主平方根

设 $A\in\mathbb C^{n\times n}$、$n\ge1$，假设
$$
\sigma(A)\cap(-\infty,0]=\varnothing.
\tag{195.1}
$$
即没有位于非正实轴上的特征值，所以 $A$ 可逆。这也是存在满足 (195.2) 的平方根的必要条件：若 $S^2=A$ 且 $\operatorname{Re}\mu>0$ 对每个 $\mu\in\sigma(S)$ 成立，则由上三角化，$\sigma(A)=\{\mu^2:\mu\in\sigma(S)\}$；因 $\mu=x+iy$ 且 $x>0$，当 $y\ne0$ 时 $\operatorname{Im}(\mu^2)=2xy\ne0$，当 $y=0$ 时 $\mu^2=x^2>0$，故 (195.1) 成立。称矩阵 $S$ 为 $A$ 的主平方根，若
$$
S^2=A,\qquad \operatorname{Re}\mu>0
\text{ 对每个 }\mu\in\sigma(S)\text{ 成立}.
\tag{195.2}
$$
主平方根由谱条件刻画，不要求 $S$ 逐元素非负。若 $A$ 本身正定 Hermitian，通常的正定平方根满足 (195.2)，但在一般非正规情形 $S$ 也未必 Hermitian。

对标量 $\lambda\notin(-\infty,0]$，两个复平方根互为相反数，且均非纯虚数：纯虚数的平方为非正实数。故恰有一个平方根 $\mu$ 具有严格正实部，将它称为 $\lambda$ 的主平方根。

## 195.2 由 Jordan 块构造平方根

设 $J=\lambda I+N$ 是大小为 $d$ 的 Jordan 块，$N^d=0$，且 $\lambda$ 满足 (195.1)。令 $\mu$ 为 $\lambda$ 的主平方根。将 $J$ 的平方根构造为 $\mu$ 与 $N/\lambda$ 的有限多项式之积。

取实系数多项式 $q_d(z)=\sum_{j=0}^{d-1}c_jz^j$，令 $c_0=1$，并使
$$
q_d(z)^2\equiv1+z\pmod{z^d}.
\tag{195.3}
$$
该多项式存在且由以下递推唯一确定：若 $d\ge2$， $c_1=1/2$；对 $2\le j<d$，二次乘积的 $z^j$ 系数为 $2c_j+\sum_{a=1}^{j-1}c_a c_{j-a}$，令该系数为零，即可唯一确定 $c_j$。若 $d=1$，取 $q_1=1$（因为 $z$ 在模 $z$ 下为零）。

定义
$$
S_J=\mu q_d(N/\lambda).
\tag{195.4}
$$
因为 $(N/\lambda)^d=0$，由 (195.3) 直接得到
$$
S_J^2=\mu^2(I+N/\lambda)=\lambda I+N=J.
$$
又 $N$ 为严格上三角矩阵，$q_d(N/\lambda)$ 的对角元素全为1，所以 $S_J$ 的所有特征值均为 $\mu$，实部严格正。

若 $A=U(\bigoplus J_\lambda)U^{-1}$ 为 Jordan 分解，则分块构造上述平方根并作相似变换，得
$$
S=U\left(\bigoplus S_{J_\lambda}\right)U^{-1}.
$$
它满足 $S^2=A$，全部特征值为相应主平方根，故满足 (195.2)。所以主平方根存在。下节证明其唯一性，从而可知该构造与 Jordan 基的选取无关。

## 195.3 用 Sylvester 恒等式证明唯一性

**引理195.1。** 若 $S,T$ 为同阶复矩阵，且二者全部特征值实部严格正，则齐次矩阵方程
$$
SX+XT=0
$$
只有零解 $X=0$。

**证明。** 对任意满足齐次方程的矩阵 $X$，构造 $G(\tau)=e^{-\tau S}X e^{-\tau T}$（$\tau\ge0$）。根据矩阵指数求导公式，
$$
G'(\tau)=-e^{-\tau S}(SX+XT)e^{-\tau T}=0.
$$
因此 $G(\tau)=G(0)=X$。另一方面，由 Jordan 块上的指数公式（第45章），当谱的实部为正时，$e^{-\tau S}$ 的每个 Jordan 块由衰减指数因子 $e^{-\tau\mu}$ 与 $\tau$ 的有限次多项式的乘积组成，所以整个矩阵趋零；$e^{-\tau T}$ 同理。固定相似变换保持该收敛性。因此 $G(\tau)\to0$，推出 $X=0$。$\square$

**定理195.2。** 满足 (195.1) 的矩阵具有唯一主平方根。

**证明。** 存在性由第195.2节的分块构造得到。若 $S,T$ 都满足 (195.2) 且 $S^2=T^2=A$，则
$$
S(S-T)+(S-T)T=S^2-T^2=0.
$$
应用引理195.1取 $X=S-T$，得到 $S-T=0$，即唯一性。$\square$

上述唯一性证明不要求两个候选平方根彼此交换，只使用右半平面谱条件与 Sylvester 恒等式。由唯一性还可知：若 $A$ 为实矩阵，则主平方根必为实矩阵，因为其逐元素共轭 $\overline S$ 仍为 $A$ 的平方根，且谱的实部仍严格正。类似地，若 $U$ 可逆，则 $UAU^{-1}$ 的主平方根为 $USU^{-1}$，因为平方关系和谱条件在相似变换下均保持。

## 195.4 用块符号函数提取平方根

令 $S$ 为 $A$ 的主平方根，构造 $2n$ 阶矩阵
$$
B=\begin{pmatrix}0&A\\I&0\end{pmatrix}.
\tag{195.5}
$$
由于 $S$ 可逆，矩阵
$$
Q=\begin{pmatrix}S&-S\\I&I\end{pmatrix}
$$
可逆：若 $Q(u,v)^{\mathsf T}=0$，则 $S(u-v)=0$ 及 $u+v=0$，得 $u=v=0$。利用 $S^2=A$ 直接计算得
$$
BQ=Q\begin{pmatrix}S&0\\0&-S\end{pmatrix}.
$$
因为 $S$ 的谱在右半平面、$-S$ 的谱在左半平面，$B$ 的谱与虚轴不交，故第193章的矩阵符号函数有定义。

**命题195.3。** 有
$$
\operatorname{sign}(B)=
\begin{pmatrix}0&S\\S^{-1}&0\end{pmatrix}.
\tag{195.6}
$$

**证明。** 在 $Q$ 对应基下，$B$ 的符号函数为 $\operatorname{diag}(I,-I)$。而令 $C$ 为 (195.6) 右端，直接计算得
$$
CQ=\begin{pmatrix}S&S\\I&-I\end{pmatrix}
=Q\begin{pmatrix}I&0\\0&-I\end{pmatrix}.
$$
因此 $C$ 与 $\operatorname{sign}(B)$ 相同。$\square$

这一关系提供了计算主平方根及其逆的方法：利用 Newton 符号迭代计算 $B$ 的符号函数，可从其右上块提取 $A$ 的主平方根，并从左下块得到其逆。下一章将把该 $2n$ 阶迭代化成只使用 $n$ 阶矩阵的公式。

## 习题

<div data-mb-exercise="ch195-ex01">

**195.1** 对 $A=\begin{pmatrix}4&1\\0&4\end{pmatrix}$，利用式 (195.4) 求主平方根，并直接平方验证。

</div>

<div data-mb-exercise="ch195-ex02">

**195.2** 令 $A=\lambda I+N$，其中 $\lambda\notin(-\infty,0]$ 且 $N^3=0$。求式 (195.3) 的二次多项式，并写出对应主平方根的表达式。

</div>

<div data-mb-exercise="ch195-ex03">

**195.3** 给出 $A=-I_n$ 不可能有满足 (195.2) 的主平方根的理由；并说明其仍存在一般的复矩阵平方根。

</div>

<div data-mb-exercise="ch195-ex04">

**195.4** 对一阶矩阵 $A=9$，构造二阶块矩阵 (195.5)，求其符号矩阵并直接检查是否符合式 (195.6)。

</div>

<div data-mb-exercise="ch195-ex05">

**195.5** 若 $S$ 是满足谱条件的 $A$ 的主平方根，证明 $S^{-1}$ 正是 $A^{-1}$ 的主平方根，并验证其谱条件。

</div>
