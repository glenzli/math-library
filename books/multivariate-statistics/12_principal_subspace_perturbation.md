# 第十二章　数据变一点，主成分会转多远

同一排传感器早晚各采一次样，用每批的前三个主成分压缩原记录。两批算出的主轴若相差很大，有可能是设备变了，也有可能是第三、第四个方向本来就差不多。把每根特征向量逐个比较还会遇到一个麻烦：两根都保留的轴即便在平面里互换，也不影响重构。本章先找一种只比较保留空间的距离，再从协方差误差中分出两个判断：保留空间有没有转动，以及转动后究竟多丢了多少方差。

## 12.1 量保留空间，而不是给每根轴找同名的轴

设 $A,\widehat A=A+E$ 为实对称 $p\times p$ 矩阵，特征值由大到小记作 $\lambda_i,\widehat\lambda_i$。固定 $1\le k<p$，设 $PU=U$、$\widehat P\widehat U=\widehat U$，其中 $P=UU^\top$ 和 $\widehat P=\widehat U\widehat U^\top$ 是前 $k$ 个特征向量所张成空间的正交投影，$U,\widehat U$ 各有 $k$ 个正交单位列。令 $V$ 为 $U$ 的正交补的标准正交基矩阵。若并列跨过截断位置，选择任一组前 $k$ 特征向量；当
$$
\delta=\lambda_k-\lambda_{k+1}>0
$$
时，原空间唯一，即使其中几根轴仍能互换或旋转。

**命题 12.1（同维投影的偏离）。** 令 $X=V^\top\widehat U$，则
$$
\|\widehat P-P\|_{\rm op}=\|X\|_{\rm op},\qquad
\|\widehat P-P\|_F^2=2\|X\|_F^2.
$$
前一项是真实补空间能接收到的最大单位信号长度，介于 $0$ 和 $1$；后一项衡量每根估计轴漏进补空间的平方长度之和的两倍。

**证明。** Frobenius 恒等式来自 $\operatorname{tr}((P-\widehat P)^2)=2k-2\operatorname{tr}(P\widehat P)$，并且 $\|X\|_F^2=k-\|U^\top\widehat U\|_F^2$。对于算子范数，平方矩阵分成与 $P$ 和 $I-P$ 对应的两个块：$P(I-\widehat P)P$ 和 $(I-P)\widehat P(I-P)$。前者在 $U$ 的基中是 $I_k-CC^\top$，其中 $C=U^\top\widehat U$；后者在 $V$ 的基中是 $XX^\top$。而 $X^\top X=I_k-C^\top C$，$C^\top C$ 与 $CC^\top$ 有相同特征值（含零，因为 $C$ 为方阵）。所以两个块的最大特征值都为 $\|X\|_{\rm op}^2$。 $\square$

在二维，两个无向主轴的夹角若是 $0\le\theta\le\pi/2$，那么距离就是 $\sin\theta$。这项比较不受轴的正负号影响；保留多条轴时，更不必在两组轴之间硬配名字。

## 12.2 协方差误差除以哪一道间隔

**定理 12.2（截断处有间隔时的转角界）。** 设 $\epsilon=\|E\|_{\rm op}<\delta$。则
$$
\|\widehat P-P\|_{\rm op}\le\frac{\epsilon}{\delta-\epsilon},
\qquad
\|\widehat P-P\|_F\le\frac{\sqrt2\,\|V^\top E\widehat U\|_F}{\delta-\epsilon}.
$$
若 $\epsilon<\delta/2$，估计空间也唯一；当右边大于 $1$ 时，算子转角界仍可用 $1$ 替代。

**证明。** 特征值的极小极大原理对每个单位向量的二次型差使用 $|x^\top Ex|\le\epsilon$，给出 $|\widehat\lambda_j-\lambda_j|\le\epsilon$；特别地，$\widehat\lambda_k-\widehat\lambda_{k+1}\ge\delta-2\epsilon$。写 $A_\perp=V^\top A V$、$B=\operatorname{diag}(\widehat\lambda_1,\dots,\widehat\lambda_k)$、$F=V^\top E\widehat U$。将 $\widehat A\widehat U=\widehat U B$ 左乘 $V^\top$，得到 $XB-A_\perp X=F$。令 $a=\lambda_{k+1}$，则 $B-aI$ 的最小特征值至少为 $\delta-\epsilon$，$A_\perp-aI$ 的最大特征值至多为零。对 $e^{t(A_\perp-aI)}Xe^{-t(B-aI)}$ 求导、在 $[0,\infty)$ 积分；无穷端因谱间隔而消失，于是
$$
X=\int_0^\infty e^{t(A_\perp-aI)} F e^{-t(B-aI)}\,dt .
$$
两个指数的算子范数分别不超过 $1,e^{-t(\delta-\epsilon)}$。以算子范数或 Frobenius 范数估计被积式，再结合命题 12.1；最后 $\|F\|_{\rm op}\le\epsilon$，给出所述不等式。 $\square$

这是一种前 $k$ 个方向对其余方向的 Davis–Kahan 型估计。关键是两块谱之间分得开，而不是每个已保留的特征值都彼此不同。[Davis 与 Kahan 的原文](https://doi.org/10.1137/0707001)处理更一般的谱分离问题。

**例 12.3（一个小跨项比两个对角误差更值得留意）。** 取 $A=\operatorname{diag}(4,1)$，令 $E_{12}=E_{21}=\varepsilon$、对角为零，$0<\varepsilon<1$。最大投影方差的方向满足 $\tan(2\theta)=2\varepsilon/3$，因此 $\theta=\tfrac12\arctan(2\varepsilon/3)$。当 $\varepsilon$ 很小时，转角约为 $\varepsilon/3$；扩大两条轴的原始差距会减小转角。如果同样大小的误差全在对角，而且没有交换大小，主轴完全不动。两类误差在同一个范数尺度上，却不是同一种变形。

## 12.3 重构真正多损失多少方差

令 $A$ 为总体协方差，按[第三章](03_principal_components_sample.md)，多丢的重构方差为 $L=\operatorname{tr}(A(P-\widehat P))$。对任意秩 $k$ 的正交投影 $Q$，令 $c=\operatorname{tr}((I-P)Q)=\|P-Q\|_F^2/2$。

**命题 12.4（角度和损失的换算）。** 有
$$
\delta c\le \operatorname{tr}(A(P-Q))\le(\lambda_1-\lambda_p)c .
$$
当 $Q=\widehat P$，不要求 $\epsilon<\delta$ 也有
$$
0\le L\le 4k\epsilon^2/\delta\qquad(\delta>0).
$$

**证明。** 在 $A$ 的特征基中写 $q_i=Q_{ii}\in[0,1]$，则 $\sum_{i\le k}(1-q_i)=\sum_{i>k}q_i=c$。保留块丢失的方差是 $\sum_{i\le k}\lambda_i(1-q_i)$，补空间捡回的方差是 $\sum_{i>k}\lambda_i q_i$，分别用各块的最大最小特征值夹住便得首式。当 $Q=\widehat P$，估计协方差的最优性给 $\operatorname{tr}(\widehat A(\widehat P-P))\ge 0$，故 $L\le\operatorname{tr}(E(\widehat P-P))$。对 $\widehat P-P$ 作正交特征分解，其绝对特征值的和不超过 $\sqrt{2k}\|\widehat P-P\|_F$，因为秩至多 $2k$。于是 $L\le 2\epsilon\sqrt{kc}$。若 $c=0$，损失为零；否则和 $\delta c\le L$ 合并给 $c\le4k\epsilon^2/\delta^2$，代回上界即得。 $\square$

因此方向误差可以是一阶的，最优重构方差的损失却能是二阶的。另一个极端是第 $k$ 与第 $k+1$ 个特征值相同：一点点对角扰动就能选出完全不同的空间，两个空间的总体保留方差仍然一样。把[第十章](10_covariance_operator_norm_and_ridge.md)的总体中心已知高斯协方差算子界代入定理 12.2，会得到带失败概率的转角证书；若用样本中心，按[第四章](04_gaussian_sample_mean_and_wishart.md)把自由度换成 $n-1$。这些上界在误差相对间隔小的时候才说得实在。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 取 $A=\operatorname{diag}(4,2)$、$E=\operatorname{diag}(-e,e)$。分别在 $e=0.9,1.1$ 求主轴与原轴的投影距离。为什么仅由 $\|E\|_{\rm op}<\delta$ 不能保证所有数据的估计主轴唯一？

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 取 $A=\operatorname{diag}(5,4,1)$，$Q$ 投影到 $e_1$ 与 $\cos\theta\,e_2+\sin\theta\,e_3$ 张成的平面，$0\le\theta\le\pi/2$。求 $\|P-Q\|_{\rm op}$、$\|P-Q\|_F^2$、重构损失；命题 12.4 的哪侧取等？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 用 Frobenius 内积的柯西–施瓦茨不等式，证明命题 12.4 的样本投影还满足 $L\le 2\|E\|_F^2/\delta$。比较这个界与章中的算子范数界对秩一误差的常数。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 取 $A=\operatorname{diag}(9,9,3)$，比较 $E_+=\operatorname{diag}(e,-e,0)$ 和 $E_-=-E_+$，其中 $0<e<1$。两种扰动下首轴差多少？前两轴张成的空间差多少？这与取 $k=1,2$ 时的间隔怎样对应？

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 在总体中心已知的独立高斯样本中，取 $\|\Sigma\|_{\rm op}=4$、截断间隔 $\delta=2$、维数 $p=2$。用定理 10.2 在失败概率至多 $0.05$ 下，给出一个足够的样本量，使定理 12.2 认证算子投影距离不超过 $1/4$。可用 $\sqrt u+u\le 2\sqrt u$（$0\le u\le1$）方便取整数。

</div>
