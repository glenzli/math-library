# 第二百二十一章 离散 Stein 方程、稳定性反向认证与幂传播界

第219章研究连续时间的 Lyapunov 方程。在离散系统 $y_{k+1}=Ay_k$ 中，稳定性需要控制的是矩阵幂而非矩阵指数。对应的矩阵方程称为 Stein 方程，也常称离散 Lyapunov 方程。它可以用一份正定候选的能量下降来认证离散稳定性，并把原方程残差转成解的误差。

## 221.1 稳定矩阵幂与级数解

设 $A$ 是实 $n$ 阶方阵，已认证其矩阵幂满足

$$
\|A^k\|_2\le M\rho^k,\qquad k\ge0,\quad M\ge1,\quad 0<\rho<1.
$$

如果 $A$ 的所有复特征值绝对值都严格小于1，即谱半径小于1，那么这样的常数一定存在。这可由 Jordan 形式证明：每个非零特征值的 Jordan 块的幂是有限次多项式因子乘指数衰减项，任取较大但仍小于1的衰减率就能吸收这些因子，零特征值的块则幂零；最后合入相似变换范数常数。数值分析中的困难在于认证可用的 $M,\rho$，而不仅是说明这组常数存在。

对实对称 $Q$，定义

$$
P=\sum_{j=0}^\infty(A^T)^j Q A^j .
$$

由矩阵幂界，级数的范数绝对和不超过 $M^2\|Q\|_2/(1-\rho^2)$。将级数平移一项可得

$$
P-A^TPA=Q.
$$

若另有一个解，两解之差 $D$ 满足 $D=A^TDA$，迭代得到 $D=(A^T)^k D A^k$。右侧范数随 $k\to\infty$ 趋零，故 $D=0$，解唯一。若 $Q\succeq0$，则每一项都半正定，故 $P\succeq0$；若 $Q\succ0$，级数首项就是 $Q$，因此 $P\succeq Q\succ0$。

若 $Q=BB^T$，则 $v^TPv=\sum_{j\ge0}\|B^TA^jv\|_2^2$。与连续情形类似，由 Cayley–Hamilton 定理，这份矩阵解严格正定当且仅当不存在同时满足 $B^TA^jv=0$（$j=0,\ldots,n-1$）的非零向量 $v$。

## 221.2 真实方程残差怎样给出误差界

对任意近似矩阵 $\widehat P$，定义原方程残差 $R=Q-\widehat P+A^T\widehat PA$，则误差方程为

$$
P-\widehat P-A^T(P-\widehat P)A=R.
$$

由相同的级数解，

$$
P-\widehat P=\sum_{j=0}^\infty(A^T)^j R A^j,
\qquad
\|P-\widehat P\|_2\le\frac{M^2}{1-\rho^2}\|R\|_2.
$$

若 $A$ 本身收缩，即 $\|A\|_2\le\rho<1$，可直接取 $M=1$。而对于非正规矩阵，谱半径小于1不代表 $\|A^k\|_2\le\rho^k$，例如 $A=\begin{pmatrix}1/2&L\\0&1/2\end{pmatrix}$、$L$ 较大时，一步矩阵幂就可能强烈放大某些方向。省略 $M^2$ 会严重低估方程求解误差。

## 221.3 正定候选反向认证离散稳定性

不预设矩阵稳定。设已经得到实对称候选 $\widehat P$，并认证

$$
lI\preceq\widehat P\preceq LI,\quad l>0,\qquad
Q\succeq q I,\quad q>0,
$$

且原方程残差满足 $\|Q-\widehat P+A^T\widehat PA\|_2\le r<q$。由于 $A^T\widehat PA\succeq0$，这些条件本身也保证 $q-r\le L$。

**定理（离散能量的带残差稳定认证）。** 若 $q-r<L$，则

$$
\|A^k\|_2\le\sqrt{L/l}\,\rho^k,\qquad
\rho=\sqrt{1-\frac{q-r}{L}}<1.
$$

**证明。** 对 $y_{k+1}=Ay_k$，令 $V_k=y_k^T\widehat P y_k$。原方程残差界给

$$
V_{k+1}\le V_k-(q-r)\|y_k\|_2^2
\le\left(1-\frac{q-r}{L}\right)V_k .
$$

最后一步使用 $V_k\le L\|y_k\|_2^2$，且 $q-r>0$。归纳得到 $V_k\le\rho^{2k}V_0$，再用正定谱下界和上界比较能量与欧氏范数即得传播证书。证毕。

若 $q-r=L$，上式直接迫使 $A^T\widehat PA=0$，因为它一方面半正定，另一方面不超过 $\widehat P-LI\preceq0$。由 $\widehat P\succ0$ 可知 $A=0$，离散系统一步后消失。若 $q-r>L$，则所给候选谱范围与残差证书不可能同时成立，应复核其数据或计算误差。

同第219章连续情形，这一论证先通过候选的正定性与残差严格证明稳定性，而不需要预先知道真实解。给定传播证书，真实解的存在唯一性也随之成立；将 $M^2=L/l$、$1-\rho^2=(q-r)/L$ 代入上一节，得到

$$
\|P-\widehat P\|_2\le\frac{L^2r}{l(q-r)}.
$$

在边界情形 $A=0$ 时，真实解为 $P=Q$，其误差直接等于残差范数，不需要一般的几何传播界。

## 221.4 有限时间求和与稳态误差并不相同

定义有限和 $P_N=\sum_{j=0}^{N-1}(A^T)^j Q A^j$。直接计算得到原 Stein 方程残差

$$
Q-P_N+A^T P_N A=(A^T)^N Q A^N .
$$

真正的尾部误差是

$$
P-P_N=(A^T)^N P A^N ,
$$

也可直接由级数得到较方便的充分误差证书

$$
\|P-P_N\|_2\le\frac{M^2\rho^{2N}}{1-\rho^2}\|Q\|_2.
$$

当 $Q\succeq0$ 时，有限和从下方逼近真实稳态解，尾部半正定。它对应只观察或积累前 $N$ 个时间步的量，而真实 Stein 解描述全部无限离散时间的积累。即便系统稳定、短期矩阵幂不会爆炸，若 $\rho$ 十分接近1，也可能需要相当长的时间长度才能认证稳态解。

## 习题

<div data-mb-exercise="ch221-ex01">

设 $A=\operatorname{diag}(1/2,1/3)$、$Q=I_2$。直接求 Stein 方程的解 $P$，并给定理使用真实 $P$ 时的传播常数 $M,\rho$。比较真实幂范数。

</div>

<div data-mb-exercise="ch221-ex02">

对于 $A=\begin{pmatrix}1/2&L\\0&1/2\end{pmatrix}$，计算 $A^k$（$k\ge1$）及其对第二标准基向量的作用。说明为何不能根据特征值直接取 $M=1,\rho=1/2$。

</div>

<div data-mb-exercise="ch221-ex03">

已证 $l=1,L=4,q=1,r=0.2$ 的正定候选及原残差条件。给出离散稳定性的传播认证和 Stein 解误差证书。

</div>

<div data-mb-exercise="ch221-ex04">

对于标量 $A=0.9,Q=1$，计算真实 Stein 解、$N$ 项有限和与真实尾部误差，并求保证尾部误差不超过0.01的最小整数 $N$。

</div>

<div data-mb-exercise="ch221-ex05">

已知 $Q=I$、$\widehat P=I$、实际原残差范数严格等于0。证明此时 $A=0$。若把候选改成负定而仍要求残差为零，能否举出不稳定标量系统反例？

</div>

[本章习题解答](SOLUTIONS.md#第二百二十一章)
