# 第十三章　从过去输入到将来读数：Hankel 奇异值和平衡实现

一个多状态线性模型里，某个分量数值很小，可能仅仅是因为它的单位选得大。想要可靠地删减状态，得问过去的输入能不能把这个方向推起来，以及把输入关掉以后，这个方向能不能在未来输出里留下明显痕迹。这两件事分别由可达与可观测 Gram 矩阵衡量。本章将它们配成同一张对角表，证明表里的数字就是过去输入到未来输出的真正奇异值，因此不依赖原模型选用的状态坐标。

## 13.1 将输入和输出在零时刻分开

设连续线性系统为 $\dot x=Ax+Bu,\ y=Cx$，状态、输入和输出均为有限维实向量。假设 $A$ 为 Hurwitz，即所有复特征值实部严格为负。用[第三章](03_continuous_linear_evolution_and_reachability_gramian.md)的状态演化和[第四章](04_linear_stability_and_lyapunov_equations.md)的指数界，定义两个无穷段 Gram 矩阵：
$$
P=\int_0^\infty e^{tA}BB^{\mathsf T} e^{tA^{\mathsf T}}\,dt,
\qquad
Q=\int_0^\infty e^{tA^{\mathsf T}}C^{\mathsf T}C e^{tA}\,dt .
$$
本章的平衡构造假设 $P,Q$ 都正定。分别对被积项求导再积分，可得
$$
AP+PA^{\mathsf T}=-BB^{\mathsf T},\qquad
A^{\mathsf T}Q+QA=-C^{\mathsf T}C .
$$
两条方程的解唯一，沿用第四章的论证即可：齐次解夹在前后指数间不变却趋零。

只让输入在 $s<0$ 起作用，令
$$
\mathcal R u=\int_{-\infty}^0 e^{-sA}Bu(s)\,ds,\qquad
(\mathcal O x)(t)=Ce^{tA}x\quad(t>0).
$$
第一张映射给零时刻状态，第二张给将来没有输入时的读数。Cauchy–Schwarz 不等式和指数衰减使从过去输入到有限维状态、再由状态到将来输出的两张映射有界；它们的复合 $\mathcal H=\mathcal O\mathcal R$ 称为这里的 Hankel 算子。它的积分核是 $Ce^{(t-s)A}B$：以过去的反向时间 $r=-s$ 表示，核只依赖 $t+r$。

**命题 13.1（过去到将来的奇异值）。** 在 $P,Q\succ0$ 下，$\mathcal H$ 恰有 $n$ 个非零奇异值，按重数等于
$$
\sigma_j=\sqrt{\lambda_j(P^{1/2}QP^{1/2})},
$$
其中 $n$ 为状态维数，$\lambda_j$ 按从大到小排列。

**证明。** 积分定义和伴随关系给 $\mathcal R\mathcal R^*=P$、$\mathcal O^*\mathcal O=Q$。例如 $\mathcal R^*x$ 在 $s<0$ 的值是 $B^{\mathsf T}e^{-sA^{\mathsf T}}x$，代回后得到 $P$。令 $U=P^{-1/2}\mathcal R$、$V=\mathcal O Q^{-1/2}$，则 $UU^*=I$、$V^*V=I$。所以
$$
\mathcal H=V(Q^{1/2}P^{1/2}) U.
$$
$U$ 在 $\operatorname{ran}U^*$ 上把输入等距地送到状态空间，在其正交补上为零；$V$ 则等距地将状态嵌入输出空间。因而非零奇异值恰是中间有限矩阵的奇异值。它的伴随乘自身为 $P^{1/2}QP^{1/2}$，正定性给出全部 $n$ 个正值。

## 13.2 在同一坐标下衡量可达与可观测

**定理 13.2（内部平衡实现）。** 正定的 $P,Q$ 总能通过同一状态坐标变换 $x=S\tilde x$ 同时化为
$$
S^{-1}PS^{-\mathsf T}=S^{\mathsf T}QS
=\Sigma=\operatorname{diag}(\sigma_1,\ldots,\sigma_n).
$$

**证明。** 取正交矩阵 $W$ 使 $P^{1/2}QP^{1/2}=W\Sigma^2 W^{\mathsf T}$，并令 $S=P^{1/2}W\Sigma^{-1/2}$。代入左边第一项，$P$ 的两个平方根因子抵消成单位阵，得到 $\Sigma$；代入第二项，则得 $\Sigma^{-1/2}\Sigma^2\Sigma^{-1/2}=\Sigma$。在新坐标中演化矩阵、输入矩阵、输出矩阵分别为 $S^{-1}AS,S^{-1}B,CS$，按上述方式变换 Gram 矩阵正是用这些新矩阵从积分重算的结果。

在平衡坐标中，未来无输入时，一个单位状态 $\tilde x=e_j$ 产生的输出能量为 $\sigma_j$。而由全部过去输入送到该状态的最小输入能量为 $1/\sigma_j$：对 $\mathcal R u=x$，输入 $\mathcal R^*P^{-1}x$ 恰好达到目标，且与所有 $\ker\mathcal R$ 方向正交，因此最省能。小 $\sigma_j$ 同时表示难推动和难读出。它并不等同于某个特征值衰减得快；例如一个衰减慢但极弱地连接输入和输出的状态，也可以有小的 $\sigma_j$。平衡实现的背景可参照 [Moore 的原始论文](https://doi.org/10.1109/TAC.1981.1102568)。

## 习题

<div data-mb-exercise="ch13-ex01">

**习题 13.1。** 标量系统 $\dot x=-ax+bu,\ y=cx$ 中 $a>0,\ bc\ne0$。求 $P,Q,\sigma$ 及一个正的平衡坐标因子 $S$。

</div>

<div data-mb-exercise="ch13-ex02">

**习题 13.2。** 取 $A=\operatorname{diag}(-1,-4)$、$B=\operatorname{diag}(2,5)$、$C=\operatorname{diag}(1,1/5)$。求两项 Hankel 奇异值及一个平衡变换。第二种输入耦合更大，为什么不一定该优先保留第二个状态？

</div>

<div data-mb-exercise="ch13-ex03">

**习题 13.3。** 对任意可逆状态换基 $x=Tz$，从两个 Gram 矩阵的换基式证明 Hankel 奇异值不变；说明只看 $P$ 的特征值为何一般不行。

</div>

<div data-mb-exercise="ch13-ex04">

**习题 13.4。** 对习题 13.1，不经任何 Gram 矩阵，直接从 $Ce^{(t-s)A}B$ 的核求 $\mathcal H$ 的秩、范数和一个达到范数的过去输入。

</div>

<div data-mb-exercise="ch13-ex05">

**习题 13.5。** 取 $A=\operatorname{diag}(-1,-2)$、$B=(1,0)^{\mathsf T}$、$C=I_2$。验证观测 Gram 矩阵正定而可达 Gram 矩阵奇异，求过去到将来的 Hankel 秩。何种意义下可删去第二个状态？

</div>
