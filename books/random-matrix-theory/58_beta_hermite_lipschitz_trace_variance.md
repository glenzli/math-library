# 第五十八章　只改一个条目，谱迹最多能跳多少

多项式的谱迹可用有限闭路来分析，但用多项式逼近其他检验函数时，逐个特征值上的逼近误差相加，可能放大维数倍。要延续上章的中心极限定理，一个更合适的目标，是控制两种近似的中心化谱迹之差。三对角模型的独立坐标提供了这一点：改一个对角元只是一阶扰动，改一个连接元相当于两个一阶扰动。给各条目重新抽样并把平方误差加在一起，就不会遭遇线性的维数放大。

## 58.1　有序谱的绝对位移

令 $A$、$B$ 为同阶的实对称矩阵，特征值按从大到小排序。对实对称矩阵 $E$，写 $\|E\|_1=\sum_j|\lambda_j(E)|$，即迹范数；它不是矩阵逐条目绝对值的和。

**引理 58.1（有限秩位移的总量）。** 对任意实值的 Lipschitz 函数 $f$，
$$
|\operatorname{Tr}f(A)-\operatorname{Tr}f(B)|
\le\operatorname{Lip}(f)\|A-B\|_1.
\tag{58.1}
$$

**证明。** 先设 $A=B+t vv^\mathsf T$，$v$ 为单位向量。由极小极大原理，$t\ge0$ 时每个有序特征值 $\lambda_j(A)$ 不小于 $\lambda_j(B)$；$t<0$ 时每个移动都反向。因此
$$
\sum_j|\lambda_j(A)-\lambda_j(B)|
=|\operatorname{Tr}(A-B)|=|t|.
$$
对一般差 $A-B$，按其正交谱分解写成若干项 $t_i v_i v_i^\mathsf T$，逐项加入 $B$。将每一步同一排序位置的位移用三角不等式相加，给 $\sum_j|\lambda_j(A)-\lambda_j(B)|\le\sum_i|t_i|=\|A-B\|_1$。最后逐项使用 Lipschitz 不等式即可。证毕。

与第九章的平方谱位移不同，(58.1) 直接适合少量坐标改变的情形。改一项对角元 $t$ 的迹范数恰为 $|t|$；把一个连接元改动 $t$ 时，相关的二维块是 $\bigl(\begin{smallmatrix}0&t\\t&0\end{smallmatrix}\bigr)$，两个非零特征值的绝对值都是 $|t|$，所以迹范数为 $2|t|$。

## 58.2　只重抽一个坐标的方差法

**引理 58.2（独立坐标的重抽样方差界）。** 设 $X=(X_1,\ldots,X_d)$ 的坐标独立、$F(X)$ 实值且平方可积。令 $X^{(i)}$ 将 $X_i$ 换成与整个 $X$ 独立且同分布的副本，其余坐标保持。则
$$
\operatorname{Var}(F(X))\le\frac12\sum_{i=1}^d\mathbb E |F(X)-F(X^{(i)})|^2 .
\tag{58.2}
$$

**证明。** 记 $M_i=\mathbb E[F\mid X_1,\ldots,X_i]$，$M_0=\mathbb EF$。鞅差彼此正交，故方差是 $\sum_i\mathbb E|M_i-M_{i-1}|^2$。固定前 $i-1$ 个坐标后，令 $g(x)$ 是在后 $d-i$ 个坐标上平均得到的函数，则这一条件下第 $i$ 项的方差为 $\operatorname{Var}(g(X_i))$，也是 $\frac12\mathbb E|g(X_i)-g(X_i')|^2$。对这个差的后续坐标平均使用 Jensen，将平方移进同一份后续坐标的积分。解除条件后上界恰为 $\frac12\mathbb E|F(X)-F(X^{(i)})|^2$。求和即证。证毕。

**定理 58.3（任意全局 Lipschitz 检验函数的一致方差界）。** 对固定 $\beta>0$ 与第五十一章的 Hermite 三对角阵 $J_n$，
$$
\operatorname{Var}(\operatorname{Tr} f(J_n))\le\frac{18}{\beta}\operatorname{Lip}(f)^2
\tag{58.3}
$$
对每个实值全局 Lipschitz 函数 $f$ 成立。对固定 $f$，$n\to\infty$ 时右边常数可以在上极限中改为 $4/\beta$。

**证明。** 由于 $f$ 至多线性增长且 $J_n$ 条目各阶矩有限，谱迹平方可积。对独立坐标 $a_j,b_j$ 逐个应用引理 58.2 和 (58.1)：重抽一个对角元的平方差至多 $\operatorname{Lip}(f)^2|a_j-a'_j|^2$，重抽一个连接元的平方差至多 $4\operatorname{Lip}(f)^2|b_j-b'_j|^2$。对同分布独立副本，平方差期望是方差的两倍，所以合并得到
$$
\operatorname{Var}(\operatorname{Tr} f(J_n))
\le \operatorname{Lip}(f)^2\left(\sum_j\operatorname{Var}(a_j)+4\sum_{j<n}\operatorname{Var}(b_j)\right).
\tag{58.4}
$$
对角和为 $2/\beta$，而引理 54.1 给 $\operatorname{Var}(b_j)\le4/(\beta n)$，得到 (58.3)。另一方面，定理 56.2 的证明已验证 $\operatorname{Var}(\chi_d)\to1/2$ 且对所有正 $d$ 有一致上界；因此 $(1/n)\sum_{j<n}\operatorname{Var}(\chi_{\beta(n-j)})\to1/2$（普通 Cesàro 平均）。将连接元分布代回 (58.4)，得 $\limsup$ 的常数 $2/\beta+4(1/2)/\beta=4/\beta$。证毕。

## 58.3　谱落到固定紧集之外的代价

谱迹在一个固定区间上近似已足够，因为小概率地越出这个区间不会给多项式增长的检验函数留下均方贡献。以下将上一章用过的条目界改写成可用于截断的形式。

**推论 58.4（固定区间之外的谱迹可忽略）。** 对任意 $t>0$，
$$
\mathbb P(\|J_n\|>2+t)\le4n\exp(-\beta n t^2/36).
\tag{58.5}
$$
若 $M>2$，$f,g$ 是两个实值可测函数，均至多多项式增长且在 $[-M,M]$ 上一致，则
$$
\mathbb E\big|\operatorname{Tr} f(J_n)-\operatorname{Tr}g(J_n)\big|^2\longrightarrow0 .
\tag{58.6}
$$

**证明。** 上上章的冻结阵 $J_n^0$ 有范数不超过二，且 $\|J_n-J_n^0\|$ 不超过对角误差最大值加两倍连接误差最大值。对每个位置以 $t/3$ 为阈值，分别用高斯尾与 (54.1)，再加总失败概率便得 (58.5)。它也给任意固定 $k>0$ 的统一矩界 $\sup_n\mathbb E\|J_n\|^k<\infty$：对 $t\ge1$，$n\exp(-\beta n t^2/36)\le C_\beta\exp(-\beta t^2/72)$，因为可将指数平分并用 $\sup_n n\exp(-\beta n/72)<\infty$；其余有界区间的尾积分是有限的。

当谱在 $[-M,M]$ 上，迹差为零。在坏事件上，多项式增长给迹差至多 $C n(1+\|J_n\|^k)$。用 Cauchy–Schwarz，平方期望因此至多 $C' n^2\mathbb P(\|J_n\|>M)^{1/2}$，其中 $C'$ 有限且不依赖于 $n$，由上述统一高阶矩保证。以固定阈值 $t=M-2>0$ 代入 (58.5)，这个上界趋零。证毕。

推论 58.4 处理谱偶尔越界的问题；定理 58.3 处理近似误差对每个条目变化的敏感性。下一章将两者合起来，用导数的逼近误差控制中心化谱迹，从多项式过渡到一阶连续可微的检验函数。

## 习题

[查看本章题解](SOLUTIONS.md#第五十八章)

<div data-mb-exercise="ch58-ex01">

**练习 58.1（重抽样界何时取等）。** 若 $F(X)=\sum_i f_i(X_i)$ 且各项平方可积，证明 (58.2) 取等。指出非加和统计中，证明的哪一步可能丢掉信息。

</div>

<div data-mb-exercise="ch58-ex02">

**练习 58.2（两条相反的特征值位移）。** 对 $A=\begin{pmatrix}0&t\\t&0\end{pmatrix}$、$B=0$（$t\ne0$），取 $f(x)=|x|$，核对 (58.1) 取等。为什么只用 $|\operatorname{Tr}(A-B)|$ 不能代替迹范数？

</div>

<div data-mb-exercise="ch58-ex03">

**练习 58.3（剪掉四次函数的远尾）。** 定义 $g(x)=\min(|x|,3)^4$。用推论 58.4 证明 $\operatorname{Tr}(J_n^4)-\operatorname{Tr}g(J_n)$ 在 $L^2$ 中趋于零，并写出一个包含 $n$ 的显式衰减上界。

</div>

<div data-mb-exercise="ch58-ex04">

**练习 58.4（并非每个 Lipschitz 统计都已得到极限）。** 对 $f(x)=|x|$ 与 $f(x)=x$ 都用 (58.3) 给方差界，再算一次迹的精确方差。为什么 (58.3) 尚不能直接给 $\operatorname{Tr}|J_n|$ 的极限分布？

</div>

<div data-mb-exercise="ch58-ex05">

**练习 58.5（只控制两种统计的中心化差）。** 若 $f,g$ 均全局 Lipschitz 且 $f-g$ 的 Lipschitz 常数不超过 $\epsilon$，求 $\|T_n(f)-T_n(g)\|_{L^2}$ 的统一上界，其中 $T_n(f)=\operatorname{Tr}f(J_n)-\mathbb E\operatorname{Tr}f(J_n)$。如果 $f-g$ 本身是一个任意大的常数，会怎样？

</div>
