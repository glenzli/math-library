# 第一百二十章 Rademacher 截断的非线性有界提升

第119章通过 Hahn–Banach 定理证明 Rademacher 系数算子是满射，且每个系数向量存在范数受控的原像。该存在性证明未给出原像的具体构造，且上一章已证明不存在有界线性右逆。本章利用有限阶矩控制截断误差，并以迭代方式修正系数残差，直接构造一个有界、齐次但非线性的右逆。最后确定有限维线性提升的最小算子范数。

## 120.1 截断作为近似提升

本章仍固定第119章的实 Banach 空间与概率 Lebesgue 测度。沿用 $J:\ell^2\to L^2$、$Ja=\sum_j a_jr_j$ 和 $T:L^\infty\to\ell^2$。定义实数截断

$$
C_M(s)=\max(-M,\min(M,s))\qquad(M\ge0).
$$

对于 $M>0$，有逐点不等式

$$
|s-C_M(s)|^2=(|s|-M)_+^2\le\frac{|s|^4}{16M^2}.
$$

若 $|s|\le M$ 左侧为零；若 $u=|s|/M>1$，则 $(u-1)/u^2\le1/4$ 可由 $(u-2)^2\ge0$ 得到，平方并整理即得所需不等式。

对 $a\ne0$，取 $M=c\|a\|_2$，其中 $c>0$ 为待选常数，定义 $L_c(a)=C_M(Ja)$；定义 $L_c(0)=0$。由于截断是 Borel 函数，此定义在几乎处处等价类上无歧义。由截断范围，$L_c(a)\in L^\infty$，$\|L_c(a)\|_\infty\le c\|a\|_2$。在 $L^2$ 上，Rademacher 系数映射 $\widetilde T$ 由 Bessel 不等式知范数不超过一，且对有限截断的和由正交归一性可得 $\widetilde T Ja=a$；利用有限截断在 $L^2$ 与 $\ell^2$ 中的收敛即推广至任意 $a\in\ell^2$。在 $L^\infty$ 上 $\widetilde T$ 与 $T$ 一致。应用第119.1节四阶矩界，

$$
\begin{aligned}
\|a-TL_c(a)\|_2
&\le\|Ja-C_M(Ja)\|_2\\
&\le\frac{\|Ja\|_4^2}{4M}
\le\frac{\sqrt3}{4c}\|a\|_2 .
\end{aligned}
$$

映射 $L_c$ 满足统一的相对误差估计，但并非线性：对每个坐标基向量 $e_j$，有 $L_c(e_j)=\min(c,1)r_j$。若线性，便有 $L_c(\sum_{j=1}^n e_j)=\min(c,1)\sum_{j=1}^n r_j$，其本质上确界为 $n\min(c,1)$（全正号配置有正测度），与统一的 $c\sqrt n$ 上界在充分大的 $n$ 时矛盾。

## 120.2 逐轮残差几何收敛

取 $c>\sqrt3/4$，则 $q=\sqrt3/(4c)<1$。对给定 $b\in\ell^2$，令

$$
a_0=b,\qquad f_k=L_c(a_k),\qquad a_{k+1}=a_k-Tf_k \quad(k\ge0).
$$

由120.1节相对误差估计及数学归纳法，$\|a_k\|_2\le q^k\|b\|_2$，且 $\|f_k\|_\infty\le c q^k\|b\|_2$，其中 $\sum_{k\ge0}cq^k\|b\|_2<\infty$。因此级数 $\sum_kf_k$ 在 Banach 空间 $L^\infty$ 中绝对收敛，记其和为 $R_c(b)$。由三角不等式及对递推等式求和，有

$$
\|R_c(b)\|_\infty\le\frac c{1-q}\|b\|_2,\qquad
T\sum_{k=0}^{N-1}f_k=b-a_N .
$$

由于 $T$ 为有界线性算子，且 $a_N\to0$，令 $N\to\infty$ 得 $TR_c(b)=b$，故 $R_c$ 是右逆。每个部分和提供显式的范数误差估计（由剩余几何级数之和得到）：

$$
\left\|R_c(b)-\sum_{k=0}^{N-1}f_k\right\|_\infty
\le\frac{cq^N}{1-q}\|b\|_2 .
$$

下面优化上界常数 $c/(1-\sqrt3/(4c))$。令 $d=\sqrt3/4$，则该常数为 $c^2/(c-d)$，由 $(c-2d)^2\ge0$ 知其最小值为 $4d=\sqrt3$ 于 $c=2d=\sqrt3/2$ 取到。此时 $q=1/2$，这与第119章由 Hahn–Banach 定理所得上界相同，但不表明该商范数界最优。

## 120.3 齐次性与有限支撑的实现

由 $C_{|\lambda|M}(\lambda s)=\lambda C_M(s)$ 对任意实数 $\lambda$ 成立，$L_c$ 实齐次。由递推归纳知各残差及各截断项均实齐次，取级数极限知 $R_c$ 实齐次且 $R_c(0)=0$。范数界保证它在零点连续，但该界本身不能推出全局 Lipschitz 连续性或在任意点的范数连续性。若 $R_c$ 线性，则其范数界保证为有界线性右逆，与第119章结论矛盾，故它非线性。

若 $b$ 的支撑包含在有限指标集 $I$ 中，归纳证明每个残差 $a_k$ 的支撑亦包含于 $I$。事实上，若该性质对 $a_k$ 成立，则 $Ja_k$ 及 $f_k=C_{c\|a_k\|_2}(Ja_k)$ 仅依赖 $(r_j)_{j\in I}$。对 $j\notin I$，由独立性及 $\mathbb E r_j=0$ 得 $\mathbb E f_kr_j=0$，故 $a_{k+1}=a_k-Tf_k$ 的支撑仍包含于 $I$。因此每次有限迭代可在 $2^{|I|}$ 个等概率符号配置上求值并计算有限和，无须数值积分。对于无穷级数的结果，有限迭代只给出近似，其误差由120.2节的余项估计控制。

例如，取 $b=(1,1,0,\ldots)$、$c=1$，则 $M=\sqrt2$。初始 Rademacher 和为 $r_1+r_2$，只取 $-2,0,2$；第一轮截断后 $f_0=(\sqrt2/2)(r_1+r_2)$，此等式可在各可能取值处直接验证。其系数为 $(1/\sqrt2,1/\sqrt2,0,\ldots)$，残差为 $(1-1/\sqrt2)b$。由齐次性，其后各项成几何级数，和为 $r_1+r_2$，原像范数为2。该例中一般范数上界并未取到。

## 120.4 有限维线性提升的精确代价

令 $T_n:L^\infty\to\mathbb R^n$ 取前 $n$ 个系数，目标赋予欧氏范数。任意线性右逆 $A:\ell^2_n\to L^\infty$，令 $u_j=Ae_j$，则 $\mathbb E u_jr_i=\delta_{ij}$。

取各 $u_j$ 的实可测代表。对单位球面中的任一固定向量 $a$，$Aa$ 的代表可取为 $\sum_{j=1}^n a_ju_j$，故 $|\sum_j a_ju_j(t)|\le\|A\|$ 几乎处处。选可数稠密的单位向量集合并取相应例外零集之并，则在其补集上同时成立上述不等式；由有限维连续性对所有单位向量均成立。对单位球面取上确界即得 $\|u(t)\|_2\le\|A\|$，其中 $u(t)=(u_1(t),\ldots,u_n(t))$。于是

$$
n=\sum_{j=1}^n\mathbb E u_jr_j
\le\mathbb E\bigl[\|u(t)\|_2\,\|(r_1(t),\ldots,r_n(t))\|_2\bigr]
\le\sqrt n\|A\|.
$$

所以 $\|A\|\ge\sqrt n$；另一方面， $A_0(a)=\sum_{j=1}^n a_jr_j$ 由正交性知为右逆，其范数恰为 $\sqrt n$，上界由 Cauchy–Schwarz 不等式得到，以 $a=(1,\ldots,1)/\sqrt n$ 在全为正号的正测度集合上取值即可得到等号。有限维线性提升的最小算子范数为 $\sqrt n$。

若无限维系数算子存在有界线性右逆 $R:\ell^2\to L^\infty$，令 $\iota_n:\mathbb R^n\to\ell^2$ 为前 $n$ 坐标的等距嵌入，$P_n:\ell^2\to\mathbb R^n$ 为前 $n$ 坐标投影，则 $T_n R\iota_n=P_nTR\iota_n=P_n\iota_n=I_{\mathbb R^n}$。因此 $R\iota_n$ 为 $T_n$ 的线性右逆，且 $\|R\iota_n\|\le\|R\|$。结合下界 $\|R\iota_n\|\ge\sqrt n$，令 $n\to\infty$ 即得矛盾。此证独立于 DP 性质，并定量区分了非线性提升的统一范数界与线性提升的维数增长。

## 习题

<div data-mb-exercise="ch120-ex01">

证明截断误差的常数 $1/16$ 是对应逐点不等式的最佳常数，并确定误差非零时等号成立的条件。

</div>
<div data-mb-exercise="ch120-ex02">

选择 $c=\sqrt3/2$。若要求系数残差范数不超过 $10^{-6}\|b\|_2$，求几何上界保证此条件所需的最少迭代次数，并给出原像尾项界。

</div>
<div data-mb-exercise="ch120-ex03">

当 $c=\sqrt3/2$ 时，证明对任意实坐标值 $h$，单坐标向量的提升满足 $R_c(he_j)=hr_j$。

</div>
<div data-mb-exercise="ch120-ex04">

证明有限维任意线性右逆 $A$ 的范数等于其坐标函数向量长度的本质上确界。并证明四维情形下线性右逆的最小范数为2。

</div>
<div data-mb-exercise="ch120-ex05">

考虑 $n$ 个坐标的非线性提升构造，证明它在维数 $n$ 变化时具有统一范数界，但当 $n\ge4$ 时不可能是线性的。并说明该结论与有限维满射存在有界线性右逆并不矛盾。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十章)
