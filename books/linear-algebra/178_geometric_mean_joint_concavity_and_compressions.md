# 第一百七十八章　加权几何平均的联合凹性与压缩变换

第24章定义了正定矩阵的加权几何平均，并证明其关于两个输入分别单调，且介于加权调和平均与算术平均之间。分别单调并不直接蕴含联合凹性。通过上一章的矩阵透视定理，本章建立加权几何平均的联合凹性，并证明矩阵几何平均对矩形合同压缩及有限和压缩映射的序不等式。

## 178.1 联合凹性

对两个同阶 Hermitian 正定矩阵 $A,B$ 和 $0\le t\le1$，定义
$$
A\#_t B=A^{1/2}(A^{-1/2}BA^{-1/2})^tA^{1/2}.
$$
该平均等于透视 $\mathcal P_f(B,A)$，其中 $f(s)=s^t$。当 $0<t<1$，定理176.2证明分数幂满足压缩 Jensen 的反向不等式：
$$
(V^*CV)^t\succeq V^*C^t V
\qquad(V^*V=I,\ C\succeq0).
$$

**定理178.1。** 对任意正定矩阵 $A_1,A_2,B_1,B_2$（同阶），任意 $0\le\theta\le1$ 与 $0\le t\le1$，
$$
\begin{aligned}
&(\theta A_1+(1-\theta)A_2)\#_t
(\theta B_1+(1-\theta)B_2)\\
&\qquad\succeq
\theta(A_1\#_t B_1)+(1-\theta)(A_2\#_t B_2).
\end{aligned}
\tag{178.1}
$$

**证明。** 当 $0<t<1$ 时，函数 $f(s)=s^t$ 满足矩阵透视联合凹性所需的压缩 Jensen 条件。由定理177.1，其透视 $\mathcal P_f(B,A)$ 在两输入 $(B,A)$ 上联合凹。根据透视的输入次序，即得 (178.1)。对于 $t=0$，$A\#_0 B=A$；对于 $t=1$，$A\#_1 B=B$，所以两个端点均取等。$\square$

由于几何平均对共同尺度正齐次，即 $(cA)\#_t(cB)=c(A\#_tB)$ 对 $c>0$ 成立，在联合凹性中取 $\theta=1/2$，可得联合超可加性
$$
(A_1+A_2)\#_t(B_1+B_2)
\succeq (A_1\#_t B_1)+(A_2\#_t B_2).
$$
该式表明，输入分别求和后取几何平均不小于两组几何平均之和。

## 178.2 矩形压缩的变换不等式

设 $S\in\mathbb C^{n\times k}$ 具有满列秩 $k\le n$，无需为等距嵌入。对 $A,B\succ0$，其压缩 $\widehat A=S^*AS$、$\widehat B=S^*BS$ 均正定。

**定理178.2。** 对 $0\le t\le1$，
$$
\widehat A\#_t\widehat B\succeq S^*(A\#_t B)S.
\tag{178.2}
$$
若 $S$ 为方阵可逆，则成立等号（即第24章合同等变性）。

**证明。** 对端点 $t=0,1$，两端相等。对 $0<t<1$，令
$$
C=A^{-1/2}BA^{-1/2},\qquad V=A^{1/2}S\widehat A^{-1/2}.
$$
由于 $\widehat A$ 正定，$V$ 定义良好，且
$$
V^*V=\widehat A^{-1/2}S^*AS\widehat A^{-1/2}=I_k,
$$
故 $V$ 为等距嵌入。又有
$$
V^*CV=\widehat A^{-1/2}\widehat B\widehat A^{-1/2}.
$$
利用分数幂压缩 Jensen，
$$
(V^*CV)^t\succeq V^*C^tV.
$$
对两侧以 $\widehat A^{1/2}$ 合同，左端为 $\widehat A\#_t\widehat B$，右端为 $S^*A^{1/2}C^t A^{1/2}S=S^*(A\#_t B)S$，即得 (178.2)。若 $S$ 方阵可逆，则 $V$ 方阵且 $V^*V=I$，因而酉；谱幂与酉共轭可交换，故此时压缩 Jensen 不等式取等。$\square$

这里 $S$ 无需满足 $S^*S=I$。等距条件适用于经原尺度 $A$ 与压缩尺度 $\widehat A$ 归一化所得的 $V$。该归一化保证了压缩 Jensen 不等式的等距嵌入假设。对于 $0<t<1$，利用第176章分数幂压缩的取等判据和 $\widehat A^{1/2}$ 可逆性，(178.2) 取等当且仅当归一化子空间 $\operatorname{Ran}(A^{1/2}S)$ 在 $C=A^{-1/2}BA^{-1/2}$ 下不变。这也等价于 $A^{-1}B$ 保持 $\operatorname{Ran}S$ 不变，因为 $CA^{1/2}=A^{1/2}(A^{-1}B)$。此条件不要求原压缩为方阵。

## 178.3 由多个压缩组成的矩阵映射

令 $A,B$ 为 $n\times n$ 正定矩阵，$S_j\in\mathbb C^{n\times k}$ 为有限个矩阵（$1\le j\le m$）。定义正线性映射
$$
\Phi(T)=\sum_{j=1}^m S_j^*TS_j.
$$
假定 $\sum_j S_j^*S_j\succ0$，则对于正定输入 $A,B$，有 $\widehat A=\Phi(A)\succ0$、$\widehat B=\Phi(B)\succ0$。若 $z\ne0$，由这一假设至少有一个 $S_jz\ne0$，所以 $\sum_j(S_jz)^*A(S_jz)>0$。

**定理178.3。** 在上述条件下，对于 $0\le t\le1$，
$$
\Phi(A)\#_t\Phi(B)\succeq \Phi(A\#_t B).
\tag{178.3}
$$

**证明。** 端点情形为等式。对 $0<t<1$，令 $C=A^{-1/2}BA^{-1/2}$，并定义
$$
V_j=A^{1/2}S_j\widehat A^{-1/2}.
$$
则
$$
\sum_jV_j^*V_j
=\widehat A^{-1/2}\Phi(A)\widehat A^{-1/2}=I_k.
$$
同时
$$
\sum_j V_j^*CV_j=\widehat A^{-1/2}\widehat B\widehat A^{-1/2}.
$$
由式 (176.8) 多矩阵压缩 Jensen（此处各被压缩矩阵均为 $C$），有
$$
\left(\sum_jV_j^*CV_j\right)^t
\succeq\sum_jV_j^*C^tV_j.
$$
再以 $\widehat A^{1/2}$ 作合同，左端为 $\Phi(A)\#_t\Phi(B)$，而右端等于
$$
\sum_j S_j^*A^{1/2}C^t A^{1/2}S_j
=\sum_j S_j^*(A\#_t B)S_j
=\Phi(A\#_t B).
$$
得所求。$\square$

本定理仅针对具有上述有限和压缩表示的线性映射，不涉及无限维算子代数，也未建立一般正线性映射的情形。

## 178.4 几何平均与调和平均的联合凹性比较

对正定 $A,B$，加权调和平均定义为
$$
H_t(A,B)=((1-t)A^{-1}+tB^{-1})^{-1}.
$$
第23章的并联和最小代价公式适用于 $0<t<1$：
$$
x^*H_t(A,B)x
=\min_{y+z=x}\left\{\frac{1}{1-t}y^*Ay+
\frac1t z^*Bz\right\}.
$$
在并联和公式中取两个输入为 $A/(1-t)$ 与 $B/t$，即可得到该公式，正定性保证所需矩阵的逆存在。

对固定的 $x$，上述最小化问题的目标函数关于 $(A,B)$ 为线性函数（固定分解 $y,z$）。线性函数族逐点下确界为凹函数：对于任何两组输入，任一分解在输入的凸组合处的函数值是两组原输入处相应函数值的凸组合，而该值至少为两组各自最小值的加权平均；对所有分解取最小值即得凹性。因此
$$
H_t(\theta A_1+(1-\theta)A_2,\theta B_1+(1-\theta)B_2)
\succeq
\theta H_t(A_1,B_1)+(1-\theta)H_t(A_2,B_2).
$$
在 $t=0,1$ 时等号成立。由第24章，调和平均与几何平均还共同满足加权算术–几何–调和平均不等式。两种平均的联合凹性可分别证明：几何平均用谱幂的压缩凹性，调和平均则可直接从分解的最小值变分公式得到。

## 习题

<div data-mb-exercise="ch178-ex01">

**178.1** 对标量正定输入 $A_1=1,B_1=9,A_2=9,B_2=1$，取 $t=\theta=1/2$，计算联合凹性 (178.1) 的两边，判断是否取等。

</div>

<div data-mb-exercise="ch178-ex02">

**178.2** 令 $A=I_2,B=\operatorname{diag}(1,9)$，$S=(1,1)^{\mathsf T}/\sqrt2$，取 $t=1/2$，计算式 (178.2) 两边并核对不等式。

</div>

<div data-mb-exercise="ch178-ex03">

**178.3** 对任意同阶正定矩阵 $A,B$ 与 $c>0$，证明 $(cA)\#_t(cB)=c(A\#_t B)$，再由联合凹性证明联合超可加性。

</div>

<div data-mb-exercise="ch178-ex04">

**178.4** 取 $n=2,k=1$，$S_1=e_1,S_2=e_2$，从而 $\Phi(T)=\operatorname{tr}T$。对 $A=\operatorname{diag}(1,4)$、$B=\operatorname{diag}(4,1)$、$t=1/2$，计算式 (178.3) 两边。

</div>

<div data-mb-exercise="ch178-ex05">

**178.5** 对 $0<t<1$，用最小分拆公式直接证明加权调和平均关于两输入联合凹，并验证端点 $t=0,1$，并在标量 $A_1=1,B_1=4,A_2=4,B_2=1$、$t=\theta=1/2$ 的例子中计算两边。

</div>
