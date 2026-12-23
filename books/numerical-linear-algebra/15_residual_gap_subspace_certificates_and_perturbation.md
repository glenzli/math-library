# 第十五章　残差很小，它到底靠近哪一块谱

给定一组候选向量，计算矩阵在它们张成的空间外漏了多少，比重新求整个谱便宜得多。但残差小只能说明这个空间近似不变；它也可能精确地对上了另一组不想要的特征向量。本章把第二份证据说清楚：候选空间内部的谱必须与不想要的那块谱隔开。间隔与残差一起，就能给出一个可以核对的空间角度界。

## 15.1 一条 Sylvester 方程给出通用界

设 $A$ 为实对称 $n$ 阶方阵，目标不变子空间有正交基 $U$，维数 $1\le k<n$。令 $V$ 为其正交补的一组正交特征基，$AV=VD$、$D=\operatorname{diag}(\nu_i)$。取任意列正交 $Q\in\mathbb R^{n\times k}$ 和实对称的内部模型 $B\in\mathbb R^{k\times k}$。它常取为 $Q^\top AQ$，但这一节暂不要求。定义
$$
R=AQ-QB,\qquad Z=V^\top Q,\qquad E=V^\top R.
$$
用 $V^\top A=DV^\top$ 左乘残差式，得
$$
DZ-ZB=E.
\tag{15.1}
$$
目标空间之外的偏差恰是 $\|(I-UU^\top)Q\|_2=\|Z\|_2$。

**定理 15.1（双侧间隔的残差界）。** 若 $\delta=\min_{i,j}|\nu_i-\theta_j|>0$，其中 $\theta_j$ 为 $B$ 的特征值，则
$$
\|Z\|_2\le\|Z\|_F\le\frac{\|R\|_F}{\delta}.
\tag{15.2}
$$

**证明。** 对称矩阵 $B$ 可由正交矩阵 $W$ 对角化。把 (15.1) 右乘 $W$，每个矩阵元就有
$(\nu_i-\theta_j)(ZW)_{ij}=(EW)_{ij}$。模平方相加给 $\|ZW\|_F\le\|EW\|_F/\delta$，而右乘 $W$ 保持这些范数，左乘 $V^\top$ 不增 Frobenius 范数。又谱范数不超过 Frobenius 范数，得到两道界。这里允许外谱落在候选内部谱的两侧，无须外谱全部较大或较小。

## 15.2 单侧间隔能直接控制谱范数

**定理 15.2（单侧间隔界）。** 若 $\max_i\nu_i\le a<b\le\min_j\theta_j$，则
$$
\|Z\|_2\le\frac{\|R\|_2}{b-a}.
\tag{15.3}
$$
若外谱和内部谱的角色大小恰相反，可对 $-A,-B$ 用同一结论。

**证明。** 对 $t\ge0$ 设 $F(t)=e^{t(D-aI)}E e^{-t(B-aI)}$。由两边对称矩阵的谱界，$\|F(t)\|_2\le e^{-(b-a)t}\|E\|_2$，所以积分收敛。记 $Y=-\int_0^\infty F(t)\,dt$；因 $F'(t)=DF(t)-F(t)B$，将其逐项积分得 $DY-YB=F(0)=E$，这里 $F(\infty)=0$。该 Sylvester 方程的齐次解由逐项非零谱间隔必为零，故 $Y=Z$。积分范数界给 $\|Z\|_2\le\|E\|_2/(b-a)\le\|R\|_2/(b-a)$。

两条结论的区别不只是符号。双侧间隔允许中间谱团，因而可认证一般选定空间；单侧间隔更强，才允许在这里不经过 Frobenius 范数而直接得到谱范数界。

## 15.3 把矩阵扰动直接写成残差

记实对称矩阵 $A$ 的特征值按代数值递减排列，设在第 $k$ 个后有间隔 $\gamma=\lambda_k(A)-\lambda_{k+1}(A)>0$。对称扰动为 $\tilde A=A+H$，记 $\epsilon=\|H\|_2$。令 $U$ 为 $A$ 的前 $k$ 维谱空间，$Q$ 由 $\tilde A$ 的前 $k$ 维谱空间给出，内部模型用 $B=Q^\top\tilde A Q$。

**Davis–Kahan 型推论。** 若 $\epsilon<\gamma/2$，两个前 $k$ 维谱空间的最大主角正弦满足
$$
\|(I-UU^\top)Q\|_2\le\frac{\epsilon}{\gamma-\epsilon}.
\tag{15.4}
$$

**证明。** 每个单位向量的 Rayleigh 商在扰动下改变至多 $\epsilon$；极小极大原理给 $\lambda_j(\tilde A)$ 和 $\lambda_j(A)$ 的差至多 $\epsilon$。因此 $\tilde A$ 的截断间隔至少为 $\gamma-2\epsilon>0$，前 $k$ 空间由这个间隔唯一指定。$B$ 的最小特征值为 $\lambda_k(\tilde A)\ge\lambda_k(A)-\epsilon$，而外谱的最大值为 $\lambda_{k+1}(A)$。又因为 $\tilde A Q=QB$，对 $A$ 的残差恰为 $-HQ$，范数至多 $\epsilon$。用 (15.3) 得证。

若没有指出要排除的谱块，小残差甚至可能等于零而方向全错。实际使用时，残差是数值证据，谱间隔与谱块归属是独立的识别证据。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 令 $A=\operatorname{diag}(4,1)$，目标为 $e_1$ 方向，$q=(\cos\theta,\sin\theta)^\top$，$0\le\theta<\pi/2$。取 $B=q^\top A q$，计算残差、单侧间隔与角度证书，和实际角度比较。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 对 $A=\operatorname{diag}(5,3,1)$，有人用 $q=e_3$、$B=1$ 报告零残差，声称已经找到了 $e_1$。哪条证书前提没满足？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 对 $A=\operatorname{diag}(-3,0,4)$，目标为中间特征值的方向 $e_2$，候选 $q=(3,4,0)^\top/5$。用 $B=q^\top Aq$ 计算双侧间隔、残差界及实际角度正弦。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** $A=\operatorname{diag}(8,5,1)$ 的目标取前两维。对任意 $\|H\|_2\le1/2$ 的对称扰动，给出 (15.4) 的数值上界，并核对扰动后仍能分开目标谱块。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 固定 $A,Q$，证明 $B=Q^\top A Q$ 在所有 $k$ 阶对称矩阵中唯一最小化 $\|AQ-QB\|_F$。这为什么不等于谱块已经选对？

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
