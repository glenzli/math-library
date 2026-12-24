# 第二百章　Faddeev–LeVerrier 递推与伴随矩阵谱投影

上一章从幂迹递推出特征系数。若将矩阵的幂同时保留下来，可以把这个标量递推转换成矩阵递推，并得到通常的余子式伴随矩阵。这样不仅能计算特征多项式，也能借同一组递推矩阵求逆、构造预解式并提取简单特征值对应的投影。本章把这些联系写成直接可核查的有限代数公式。

## 200.1 矩阵递推与特征系数

沿用第199章的复矩阵 $A\in\mathbb C^{n\times n}$ 和特征系数 $c_1,\ldots,c_n$。定义
$$
M_0=I,\qquad
M_k=A M_{k-1}+c_k I\quad (1\le k\le n).
\tag{200.1}
$$
由定义归纳可见 $M_k=A^k+c_1A^{k-1}+\cdots+c_kI$。

**定理200.1（Faddeev–LeVerrier 递推）。** 从 $M_0=I$ 开始，可按
$$
c_k=-\frac1k\operatorname{tr}(A M_{k-1}),\qquad
M_k=A M_{k-1}+c_k I
\tag{200.2}
$$
对 $k=1,\ldots,n$ 顺次求出全部特征系数，且 $M_n=0$。

**证明。** 用归纳法。若已经得到前 $k-1$ 个真实系数，则
$$
\operatorname{tr}(A M_{k-1})
=s_k+c_1s_{k-1}+\cdots+c_{k-1}s_1
=-kc_k,
$$
最后一个等式为 (199.3)，所以递推求出的第 $k$ 个系数也是特征多项式的真实系数。初始状态无需任何系数，故归纳成立。最后 $M_n=p_A(A)=0$ 来自 Cayley–Hamilton 定理。$\square$

例如 $A=\begin{pmatrix}2&1\\3&4\end{pmatrix}$。递推先给 $c_1=-6$ 与
$$
M_1=\begin{pmatrix}-4&1\\3&-2\end{pmatrix}.
$$
乘得 $AM_1=-5 I$，故 $c_2=5,M_2=0$，因此 $p_A(z)=z^2-6z+5$。

这是一种精确算术的递推公式，并不声称在浮点环境下总是稳定：矩阵乘法和迹中可能有大数相消，若只求近似特征值需要结合数值误差分析选方法。这里关注的是代数恒等式。

## 200.2 余子式伴随阵的多项式表示

记 $\operatorname{adj}(Q)$ 为矩阵 $Q$ 的余子式伴随阵，即代数余子式矩阵的转置；它满足 $Q\operatorname{adj}(Q)=\det(Q)I$。这与复共轭转置 $Q^*$ 是完全不同的运算。

**定理200.2。** 对所有 $z\in\mathbb C$，
$$
\operatorname{adj}(zI-A)
=\sum_{k=0}^{n-1} z^{n-1-k}M_k.
\tag{200.3}
$$

**证明。** 将右端记为 $R(z)$。利用 $M_0=I$、$M_k-AM_{k-1}=c_k I$ 与 $AM_{n-1}=-c_nI$（来自 $M_n=0$），逐次消去中间项：
$$
\begin{aligned}
(zI-A)R(z)
&=z^n I+\sum_{k=1}^{n-1}z^{n-k}(M_k-AM_{k-1})-AM_{n-1}\\
&=(z^n+c_1z^{n-1}+\cdots+c_n)I\\
&=p_A(z)I.
\end{aligned}
$$
当 $p_A(z)\ne0$，两侧左乘 $(zI-A)^{-1}$，由余子式恒等式得到 $R(z)=\operatorname{adj}(zI-A)$。两者都是关于 $z$ 的矩阵多项式，且在除去有限个点之外的所有 $z$ 上相同，故按每个矩阵元素的多项式恒等性在所有 $z$ 上都相同。$\square$

直接推论是当 $z$ 不在谱上时，
$$
(zI-A)^{-1}=\frac{R(z)}{p_A(z)}.
\tag{200.4}
$$
特别地 $A$ 可逆时 $c_n\ne0$，由 $AM_{n-1}=-c_n I$ 可得 $A^{-1}=-M_{n-1}/c_n$。上一节的二阶例子给 $A^{-1}=\frac15\begin{pmatrix}4&-1\\-3&2\end{pmatrix}$，可直接乘回单位阵。

对任意方阵 $Q$ 与同阶方向矩阵 $H$，行列式的一阶方向导数为
$$
\left.\frac{d}{dt}\det(Q+tH)\right|_{t=0}
=\operatorname{tr}(\operatorname{adj}(Q)H).
\tag{200.5}
$$
这是行列式按各行多线性展开的结果：一次项每次仅用 $H$ 的一行，展开该行便得到 $\sum_{i,j}\operatorname{cof}_{ij}(Q)H_{ij}$，它恰等于右端矩阵积的迹。这一公式包括奇异矩阵 $Q$，无需先写 $Q^{-1}$。应用于 $Q=zI-A,H=I$，有 $p'_A(z)=\operatorname{tr}R(z)$。

## 200.3 简单特征值处的代数投影

假设 $\lambda$ 是 $p_A$ 的简单根，即 $p_A'(\lambda)\ne0$。定义
$$
P_\lambda=\frac{R(\lambda)}{p_A'(\lambda)}.
\tag{200.6}
$$

**定理200.3。** $P_\lambda$ 是沿其他广义特征空间到 $\ker(A-\lambda I)$ 的秩一投影；特别地
$$
P_\lambda^2=P_\lambda,\quad AP_\lambda=P_\lambda A=\lambda P_\lambda,\qquad
\operatorname{tr}P_\lambda=1.
$$

**证明。** 简单根的广义特征空间是一维且没有长度超过1的 Jordan 链。依广义特征空间分解，将 $A$ 相似于 $\operatorname{diag}(\lambda,T)$，其中 $T$ 的谱不含 $\lambda$（若 $n=1$，第二块为空）。相似变换下由 (200.1) 可知 $R(z)$ 也按相同相似变换变化。在此块坐标中，记 $q(z)=\det(zI-T)$，于是 $p_A(z)=(z-\lambda)q(z)$，$q(\lambda)=p_A'(\lambda)\ne0$。当 $p_A(z)\ne0$ 时，利用 (200.4)：
$$
R(z)=p_A(z)(zI-A)^{-1}
=\begin{pmatrix}q(z)&0\\0&p_A(z)(zI-T)^{-1}\end{pmatrix}.
$$
令 $z\to\lambda$。因为 $\lambda I-T$ 可逆，第二块的逆在邻域内连续且有界；$p_A(z)\to0$，故第二块趋于零。左端为矩阵多项式，于是在相同块坐标中
$$
R(\lambda)=\begin{pmatrix}p_A'(\lambda)&0\\0&0\end{pmatrix}.
$$
除以 $p_A'(\lambda)$ 就得到 $\operatorname{diag}(1,0)$，换回原坐标即是所述投影。全部代数性质随之成立。$\square$

等价地，简单特征值处预解式的极限满足
$$
\lim_{\substack{z\to\lambda\\z\notin\sigma(A)}}(z-\lambda)(zI-A)^{-1}=P_\lambda.
$$
这里不要求 $A$ 正规，所以 $P_\lambda$ 未必是正交投影。若 $\lambda$ 是重复根，则 $p_A'(\lambda)=0$，不能继续使用简单根公式。例如 $A=I_2$ 的唯一谱值是1，其完整谱投影为 $I_2$，但 $R(1)=0,p_A'(1)=0$，式 (200.6) 无法定义。重复根需要使用广义特征空间分解，或从预解式的 Laurent 展开提取对应项。

## 习题

<div data-mb-exercise="ch200-ex01">

**200.1** 对 $A=\begin{pmatrix}1&2\\3&1\end{pmatrix}$ 使用递推 (200.2) 求 $c_1,c_2,M_1,M_2$，再由 $M_1$ 和 $c_2$ 求逆并验证。

</div>

<div data-mb-exercise="ch200-ex02">

**200.2** 对三阶幂零矩阵 $A=\begin{pmatrix}0&1&0\\0&0&1\\0&0&0\end{pmatrix}$ 求出全部 $M_k$，写出 $\operatorname{adj}(zI-A)$，并在 $z\ne0$ 时写出预解式。

</div>

<div data-mb-exercise="ch200-ex03">

**200.3** 对 $A=\begin{pmatrix}1&2\\0&3\end{pmatrix}$，用公式 (200.6) 计算两简单特征值对应的投影，验证它们之和为单位阵、互相乘积为零，并指出是否正交投影。

</div>

<div data-mb-exercise="ch200-ex04">

**200.4** 令 $Q=\begin{pmatrix}1&2\\2&4\end{pmatrix}$，$H=\begin{pmatrix}2&1\\-1&3\end{pmatrix}$。不使用 $Q^{-1}$，由 (200.5) 求 $\det(Q+tH)$ 的一次项系数，并直接展开核对。

</div>

<div data-mb-exercise="ch200-ex05">

**200.5** 若 $A$ 有 $n$ 个两两不同的复特征值 $\lambda_i$，利用定理200.3证明 $\sum_{i=1}^nP_{\lambda_i}=I$ 与 $A=\sum_{i=1}^n\lambda_iP_{\lambda_i}$，并推出任意多项式 $f$ 的谱投影表示。

</div>
