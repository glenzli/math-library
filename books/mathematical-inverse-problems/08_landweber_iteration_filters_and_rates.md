# 第八章　不求逆，逐步改正读数，也要知道何时停

从一张全零草图开始，把它送进测量模型，比较预测读数与实际读数，再把差异朝原变量的方向退回一小步。这种做法不必提前计算每个奇异向量，也不必一次解一个大方程。但多走一步未必就更接近真解：清楚的方向先被修好，响应该方向的信号很弱时，需要多次迭代才显出来；等它终于显出来，混在那里的误差也可能已经一样大。本章将逐步更新翻译成随迭代次数变化的一把谱滤波尺，并据此解释为什么步数本身就是正则化参数。

## 8.1 残差先退回参数空间

沿用第六、七章的实 Hilbert 空间、非零紧线性算子 $A:X\to Y$，与正奇异值 $\sigma_j$。记 $S=A^*A$、$T=AA^*$、$\lambda_j=\sigma_j^2>0$。真数据为 $y^\dagger=Ax^\dagger$，其中 $x^\dagger\in(\ker A)^\perp$ 为最小范数真解；观测 $y^\delta$ 满足 $\|y^\delta-y^\dagger\|\le\delta$。固定 $0<\omega\le\|A\|^{-2}$，定义
$$
x_0^\delta=0,\qquad
x_{k+1}^\delta=x_k^\delta+\omega A^*(y^\delta-Ax_k^\delta).
\tag{8.1}
$$
使用同一式处理真数据，记为 $x_k$。前进算子 $A$ 把候选解送到读数空间；伴随 $A^*$ 把残差送回参数空间。它恰是对平方损失 $\frac12\|Ax-y^\delta\|^2$ 做梯度步，因为方向导数为 $\langle Ax-y^\delta,Ah\rangle=\langle A^*(Ax-y^\delta),h\rangle$。本书取的步长使所有谱乘子保持非负，不等于说更大一步一定发散。

**命题 8.1（迭代的谱滤波与残差）。** 对 $k\ge1$，设
$$
r_k(\lambda)=(1-\omega\lambda)^k,\qquad
g_k(\lambda)=
\begin{cases}
(1-r_k(\lambda))/\lambda,&\lambda>0,\\
k\omega,&\lambda=0.
\end{cases}
$$
则 $x_k^\delta=g_k(S)A^*y^\delta$，并有
$$
y^\delta-Ax_k^\delta=(I-\omega T)^k y^\delta,\qquad
x^\dagger-x_k=(I-\omega S)^k x^\dagger.
\tag{8.2}
$$

**证明。** 将式（8.1）写为 $(I-\omega S)x_k^\delta+\omega A^*y^\delta$，从零初值反复代入，得到 $\omega\sum_{j=0}^{k-1}(I-\omega S)^jA^*y^\delta$，标量几何和恰为 $g_k$。将式（8.1）左乘 $A$ 并从 $y^\delta$ 中减掉，给残差递推 $(I-\omega T)$；用真数据时，$Ax^\dagger=y^\dagger$ 使误差递推为 $(I-\omega S)$，故有式（8.2）。在第 $j$ 个奇异方向上，观测系数的放大因子为 $\sigma_j g_k(\lambda_j)$，真系数已经被恢复的比例为 $1-r_k(\lambda_j)$；$Y$ 中与 $\overline{\operatorname{ran} A}$ 正交的读数从一开始就被 $A^*$ 消掉。

## 8.2 早期小奇异方向还没有被放大

**命题 8.2（偏差与噪声的分界）。** 对任意 $k\ge1$，
$$
\|x_k^\delta-x_k\|\le\delta\sqrt{k\omega}.
\tag{8.3}
$$
而对精确数据 $x_k\to x^\dagger$。如果还满足第七章的源条件 $x^\dagger=S^\nu w$、$\|w\|\le R$、$\nu>0$，则
$$
\|x_k^\delta-x^\dagger\|
 \le C_\nu R(k\omega)^{-\nu}+\delta\sqrt{k\omega},
 \qquad C_\nu=(\nu/e)^\nu .
\tag{8.4}
$$

**证明。** 对 $0<\lambda\le\|A\|^2$，由有限和及 $0\le1-\omega\lambda\le1$，有 $0\le g_k(\lambda)\le\min(k\omega,1/\lambda)$。所以 $\sqrt\lambda\,g_k(\lambda)\le\min(k\omega\sqrt\lambda,1/\sqrt\lambda)\le\sqrt{k\omega}$，在奇异坐标上求平方和即得式（8.3）。对精确数据，$r_k(\lambda_j)\to0$（每个正奇异值均固定），且 $0\le r_k\le1$。在 $x^\dagger$ 的平方可和系数上用支配收敛，式（8.2）给精确迭代收敛。

若有源条件，偏差不超过 $R\sup_\lambda \lambda^\nu(1-\omega\lambda)^k$。使用 $1-\omega\lambda\le e^{-\omega\lambda}$，以及 $\sup_{v\ge0} v^\nu e^{-v}=(\nu/e)^\nu$，给出 $C_\nu R(k\omega)^{-\nu}$。和式（8.3）合用三角不等式得式（8.4）。偏差与误差通常不正交，所以这里先分别控制范数，不把两项平方相加当成恒等式。

## 8.3 让两条误差线相交

**推论 8.3（已知源条件的先验步数）。** 若 $\delta>0$ 且 $(R/\delta)^{2/(2\nu+1)}\ge\omega$，取
$$
k=\left\lceil\omega^{-1}(R/\delta)^{2/(2\nu+1)}\right\rceil .
$$
则
$$
\|x_k^\delta-x^\dagger\|
 \le(C_\nu+\sqrt2)\, R^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)} .
\tag{8.5}
$$

**证明。** 记 $b=(R/\delta)^{2/(2\nu+1)}$，则 $b\le k\omega\le b+\omega\le2b$。在式（8.4）中将偏差用 $b$ 估计，将噪声用 $2b$ 估计，二者都带同一个 $R^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}$ 因子，便得结论。这里的估计对所有 $\nu>0$ 都成立；和第七章单次 Tikhonov 由滤波形状导致的饱和不同，这里的残差因子 $(1-\omega\lambda)^k$ 可以随步数不断削弱固定的谱方向。这个先验步数却用到了未知的 $\nu,R$，下一章改用已知噪声预算与可观测的残差决定何时停。

对固定不为零的噪声，$k$ 很大时 $g_k(\lambda)\to1/\lambda$（每个正 $\lambda$），于是迭代逐步解除对小奇异方向的保护。即使残差一直在变小，也不保证参数误差在变小；练习 8.4 给出一份固定噪声使无限次迭代的参数范数发散。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 取 $A=\operatorname{diag}(1,1/4)$、$y^\delta=(1,1)$、$\omega=1$。算出 $x_1^\delta,x_2^\delta$ 和 $k\ge1$ 的残差，解释这两个方向为什么恢复速度不同。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取 $A:\mathbb R^2\to\mathbb R^3$ 为 $A(x_1,x_2)=(x_1,x_2/2,0)$，$\omega=1$，$y^\delta=(a,b,c)$。求 $k\ge1$ 的残差及其范数极限。再说明数值迭代为什么不会试图用参数去拟合第三个读数。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对 $\nu=1/2$，用式（8.4）在实时间尺度 $t=k\omega$ 上平衡两项，求令两项相等的 $t$ 及其共同量级。再说明向上取整为步数后，怎样保证不改变 $\delta$ 的次幂。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 取 $\ell^2$ 上的对角算子 $\sigma_j=2^{-j}$（$j\ge1$），真解为零，观测为 $y^\delta_j=\delta\,2^{-j/2}$，其中 $\delta>0$。证明噪声满足给定预算；再证明在本章步长范围内，$\|x_k^\delta\|\to\infty$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 标量模型 $A=1$、读数 $y^\delta=1$。分别取 $\omega=3/2$ 和 $\omega=3$，求迭代与残差。比较这两种步长的符号、误差大小和收敛性，说明本章选取 $\omega\le1$ 的理由不应被误读为“超过一就一定发散”。

</div>
