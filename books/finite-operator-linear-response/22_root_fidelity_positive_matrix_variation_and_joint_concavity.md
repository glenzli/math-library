# 第二十二章　把根保真度写成正矩阵变分式：最优对齐的上下界证书

前几章从矩阵奇异值和幅度对齐研究密度矩阵之间的根保真度，并证明它在共同的 Kraus 映射下单调增加。若要在不直接求两个矩阵乘积的全部奇异值时验证某个计算结果，可以换一种表示：一方面找一个正定矩阵给出上界，另一方面找一个半正定分块矩阵给出下界。两个界在最佳选择时相等。这一变分公式还会把混合态下的联合凹性变成十分短的数学证明，并解释奇异矩阵为何可能只有下确界而无最小元。

## 22.1　从密度矩阵略微推广为任意正半定矩阵

本章取同阶正半定 Hermitian 矩阵 $P,Q\in\mathbb C^{d\times d}$，不要求迹为一；密度矩阵是其特例。定义
$$
 f(P,Q)=\|\sqrt P\sqrt Q\|_1
       =\operatorname{Tr}\sqrt{\sqrt P\,Q\sqrt P},
 \tag{22.1}
$$
其中迹范数为奇异值之和，平方根为正半定平方根。两种表达式相等，因为 $\sqrt P\sqrt Q$ 的奇异值为其乘自身伴随所得 $\sqrt P Q\sqrt P$ 的特征值的非负平方根。如此定义保持了上一章的根保真度，而不是其平方。扩展到未归一化矩阵后，$f(cP,dQ)=\sqrt{cd}f(P,Q)$（$c,d\ge0$），但 $f$ 不必小于等于一。

第18章的幅度对齐公式在未归一化情形也成立：取 $AA^*=P,BB^*=Q$，令两矩阵同宽，则
$$
  \operatorname{Re}\operatorname{Tr}(A^*B)\le f(P,Q),
 \tag{22.2}
$$
并可用 $d\times d$ 的方形幅度达到等号。这不要求归一化：第21章引理21.1的证明只用极分解及收缩矩阵，而第18章的最佳方形幅度由极分解的幺正扩展（或奇异值分解）构成，可以直接用于未归一化矩阵。故以下均包括迹为零或秩有缺损的边界情形。

## 22.2　正定变分式给出一个锋利的上界

对任一正定 Hermitian 矩阵 $X>0$ 定义
$$
 \mathcal U_X(P,Q)=
      \tfrac12\bigl(\operatorname{Tr}(PX)+\operatorname{Tr}(QX^{-1})\bigr).
$$
这是同一正矩阵及其逆分别对两个状态进行加权后的均值。

**定理 22.1（根保真度的变分公式）。** 对任意正半定 $P,Q$，
$$
 f(P,Q)=\inf_{X>0}\mathcal U_X(P,Q).
 \tag{22.3}
$$
若 $P,Q$ 均正定，则下确界达到，唯一最优矩阵是
$$
 M=P^{-1/2}(\sqrt P Q\sqrt P)^{1/2}P^{-1/2},
 \qquad MPM=Q .
 \tag{22.4}
$$

**证明。** 首先取最佳幅度对齐的 $A,B$ 使 $AA^*=P,BB^*=Q$ 且实内积达到 $f(P,Q)$。对任何 $X>0$，
$$
 \begin{aligned}
 \|X^{1/2}A-X^{-1/2}B\|_{\rm F}^2
  &=\operatorname{Tr}(A^*XA)
       +\operatorname{Tr}(B^*X^{-1}B)
       -2\operatorname{Re}\operatorname{Tr}(A^*B)\\
  &=2\mathcal U_X(P,Q)-2 f(P,Q)\ge0.
 \end{aligned}
$$
这里 Frobenius 范数平方为 $\operatorname{Tr}(C^*C)$。所以每个 $X$ 都给上界。

若 $P,Q$ 正定，式 (22.4) 给出正定 $M$，直接相乘核对 $MPM=Q$。又
$$
 \operatorname{Tr}(PM)=
       \operatorname{Tr}(\sqrt P Q\sqrt P)^{1/2}=f(P,Q),
 \qquad
 \operatorname{Tr}(QM^{-1})=\operatorname{Tr}(MP)
       =f(P,Q).
$$
故 $X=M$ 取等。为证唯一性，有独立的配平方公式：用 $Q=MPM$ 展开
$$
 2(\mathcal U_X-\mathcal U_M)
      =\operatorname{Tr}\bigl(X^{-1}(X-M)P(X-M)\bigr)
      =\|P^{1/2}(X-M)X^{-1/2}\|_{\rm F}^2 .
 \tag{22.5}
$$
第一式可利用迹循环检查两交叉项各为 $-\operatorname{Tr}(PM)$，两个平方项为 $\operatorname{Tr}(PX)$、$\operatorname{Tr}(QX^{-1})$。第二式由矩阵乘积的伴随和迹循环得到。左右两侧的系数矩阵 $P^{1/2},X^{-1/2}$ 可逆，因而右式为零当且仅当 $X=M$。

最后处理奇异矩阵。对 $\epsilon>0$，置 $P_\epsilon=P+\epsilon I,Q_\epsilon=Q+\epsilon I$，两者正定。取其最优 $M_\epsilon$。由于 $M_\epsilon$ 与其逆均正定，
$$
 \inf_{X>0}\mathcal U_X(P,Q)
 \le \mathcal U_{M_\epsilon}(P,Q)
 \le \mathcal U_{M_\epsilon}(P_\epsilon,Q_\epsilon)
 = f(P_\epsilon,Q_\epsilon).
$$
正半定平方根在有限维上连续：对有界正半定矩阵族，可在包含全部特征值的紧区间上一致地用多项式逼近标量平方根，再由谱分解得到矩阵函数的一致误差，固定多项式计算则连续。因此 (22.1) 的 $f(P_\epsilon,Q_\epsilon)\to f(P,Q)$。将此上界与前面一般的下界夹合，得 (22.3)。

下确界必须写为 $\inf$。例如 $P=\operatorname{diag}(1,0),Q=\operatorname{diag}(0,1)$，有 $f=0$。取 $X_\delta=\operatorname{diag}(\delta,\delta^{-1})$，$\mathcal U_{X_\delta}=\delta$ 可趋零，但对任意正定 $X$，$\operatorname{Tr}(PX)>0$，且 $\operatorname{Tr}(QX^{-1})>0$，故不可能精确达到零。把奇异矩阵的广义逆直接代进 (22.4) 并宣称仍有正定最优解，将漏掉这种严格不取等的情况。

## 22.3　另一侧的半正定分块证书

考虑同阶一般矩阵 $Z$，不要求它 Hermitian，满足
$$
 \begin{pmatrix}P&Z\\Z^*&Q\end{pmatrix}\succeq0.
 \tag{22.6}
$$
我们用 $\operatorname{Re}\operatorname{Tr}Z$ 作为实线性目标。

**定理 22.2（分块矩阵最大化）。** 对任意正半定 $P,Q$，
$$
 f(P,Q)=
 \max\left\{\operatorname{Re}\operatorname{Tr}Z:
       \begin{pmatrix}P&Z\\Z^*&Q\end{pmatrix}\succeq0\right\}.
 \tag{22.7}
$$
这个最大值总能达到，包括秩有缺损的情形；它与式 (22.3) 的下确界组成上下界证书。

**证明。** 对任意可行分块矩阵取其正半定平方根（或任一 Gram 分解），写作
$$
 \begin{pmatrix}P&Z\\Z^*&Q\end{pmatrix}
   =\binom{A}{B}(A^*\ B^*).
$$
其中 $A,B$ 是行数均为 $d$ 的同宽矩阵。因此 $AA^*=P,BB^*=Q,Z=AB^*$。利用矩形乘积迹的循环性，$\operatorname{Re}\operatorname{Tr}Z=\operatorname{Re}\operatorname{Tr}(A^*B)$，故按 (22.2) 不超过 $f(P,Q)$。反过来，取最佳对齐幅度 $A,B$，将两者按此方式叠起来构造 Gram 矩阵，所得 $Z=AB^*$ 就是合法分块，且恰达到 $f(P,Q)$。所以这是取到的最大值，不必先调用一般半正定规划的强对偶定理。

也可直接构造上界证书。对 $X>0$，矩阵
$$
 \begin{pmatrix}X&-I\\-I&X^{-1}\end{pmatrix}
      =\binom{X^{1/2}}{-X^{-1/2}}
                         (X^{1/2}\ -X^{-1/2})
      \succeq0.
$$
两个正半定矩阵的乘积的迹非负（写成一个矩阵平方根夹另一矩阵即可）。将它与 (22.6) 相乘取迹，得到
$$
 \operatorname{Re}\operatorname{Tr}Z
     \le \tfrac12\operatorname{Tr}(PX+QX^{-1}).
 \tag{22.8}
$$
因此任何可行 $Z$ 和任何正定 $X$ 都能分别给出下界和上界。即使都不是最佳，二者差仍是一个明确的误差证书；无需仅依赖数值特征分解输出作为证明。

例如取 $P=\operatorname{diag}(1/4,3/4)$、$Q=\operatorname{diag}(9/16,7/16)$。因它们可交换，取 $Z=\sqrt P\sqrt Q$ 使分块可行。取 $X$ 对角元分别为 $\sqrt{Q_{ii}/P_{ii}}$，又使变分上界恰等于同一迹。于是
$$
 f(P,Q)=\frac{3+\sqrt{21}}8.
$$

## 22.4　联合凹性证明只需把共同的正定矩阵留下

**推论 22.3（联合凹性）。** 若 $P_i,Q_i\succeq0$，$\lambda_i\ge0$ 且 $\sum_i\lambda_i=1$（有限项），则
$$
 f\left(\sum_i\lambda_i P_i,\ \sum_i\lambda_i Q_i\right)
       \ge\sum_i\lambda_i f(P_i,Q_i).
 \tag{22.9}
$$

**证明。** 对任意固定 $X>0$，其上界目标对 $P,Q$ 线性，因此
$$
 \mathcal U_X\left(\sum_i\lambda_i P_i,\sum_i\lambda_i Q_i\right)
   =\sum_i\lambda_i\mathcal U_X(P_i,Q_i)
   \ge\sum_i\lambda_i f(P_i,Q_i).
$$
由于这对所有 $X$ 成立，左边对 $X$ 取下确界即得 (22.9)。也可用下界分块证书：对每对矩阵取达到 $f(P_i,Q_i)$ 的可行 $Z_i$，所有对应半正定分块矩阵的凸组合仍半正定，故 $\sum_i\lambda_iZ_i$ 是混合两矩阵的可行证书，其目标恰是右侧。这给出两个方向互相独立的证明。

联合凹性可以严格。例如 $P_1=|0\rangle\langle0|,Q_1=|1\rangle\langle1|$，$P_2=Q_1,Q_2=P_1$，两对根保真度各为零；取均匀权重混合后，$\bar P=\bar Q=I_2/2$，根保真度为一。这表明混合可以抹去原来由不同子对象产生的矩阵差异。不过联合凹性针对 $f$ 本身，不能仅将不等式两侧平方就断言平方后的函数对两个参数仍联合凹，因为右边平方不等于各平方值的凸组合。

## 习题

<div data-mb-exercise="ch22-ex01">

对 $P=\operatorname{diag}(1/4,3/4)$ 与 $Q=\operatorname{diag}(9/16,7/16)$，显式写出最优正定 $M$ 和一个最佳分块 $Z$，核对其两个目标值完全相同。

</div>

<div data-mb-exercise="ch22-ex02">

取未归一化矩阵 $P=\operatorname{diag}(2,1)$ 与 $M=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，令 $Q=MPM$。证明 $M$ 是变分式的唯一最优解，计算 $f(P,Q)$ 并比较选择 $X=I$ 所给的上界。

</div>

<div data-mb-exercise="ch22-ex03">

对正交的纯投影 $P=|0\rangle\langle0|,Q=|1\rangle\langle1|$，找一个变分上界序列趋于最佳值，证明不存在达到它的正定矩阵。再给出分块最大化的可行最佳解。

</div>

<div data-mb-exercise="ch22-ex04">

对任意两对正半定矩阵的混合，用分块证书而非变分上界证明根保真度联合凹性。再从正文的二阶投影例子找一个严格不等式。

</div>

<div data-mb-exercise="ch22-ex05">

设 $\rho,\omega$ 是任意密度矩阵，利用 $X=I$ 的变分上界得到 $f(\rho,\omega)\le1$。若 $\rho,\omega$ 都正定，证明等号当且仅当两者相同。

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
