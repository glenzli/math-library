# 第十三章　原始扰动不服从正态，平滑的谱还能估准吗

记录机器振动时，单次冲击可能比正态扰动尖锐得多。熟悉的 Bartlett 平滑器不需要改变；需要重查的是原来用高斯平方和推出的误差界。如果冲击相互独立，只是经过一段会重叠的线性响应，记录本身就既不独立也未必正态，却仍有一条路可以计算方差。本章把谱估计还原成对原始冲击的二次型，找出新增的四阶矩项，再用一个共同振幅反例看清“谱平坦”和“能从一条长记录估准”为什么是两回事。

## 13.1 平滑器的二次型可以搬到原始扰动上

设实扰动 $\xi_t$（$t\in\mathbb Z$）独立同分布，均值为零、方差为 $\sigma^2>0$，四阶矩有限。设实滤波系数 $\psi_j$ 满足 $J=\sum_{j\in\mathbb Z}|\psi_j|<\infty$，取
$$
X_t=\sum_{j\in\mathbb Z}\psi_j\xi_{t-j},\qquad
\Psi(\omega)=\sum_{j\in\mathbb Z}\psi_j e^{-ij\omega}.
$$
有限截断在 $L^4$ 中收敛，由 Minkowski 不等式估尾即可。独立性给自协方差 $\gamma(h)=\sigma^2\sum_j\psi_j\psi_{j+h}$，且 $\sum_h|\gamma(h)|\le\sigma^2J^2$。按[第九章](09_periodogram_fejer_and_white_noise.md)的归一测度，谱密度是连续函数 $f(\omega)=\sigma^2|\Psi(\omega)|^2$：展开绝对收敛的乘积并积分，正好得到各滞后的自协方差。

沿用[第十章](10_bartlett_spectral_estimation_and_consistency.md)的 Bartlett 窗 $w_M$ 和二次型 $\widehat f_{n,M}(\omega)=X^\top AX$，其中 $A_{ij}=n^{-1}w_M(i-j)\cos((i-j)\omega)$，$0\le i,j<n$。如果滤波器只在有限范围非零，设 $T_{is}=\psi_{i-s}$，便能写成 $X=T\xi$、$\widehat f=\xi^\top B\xi$，其中 $B=T^\top AT$。无限滤波器可通过有限截断回到这个计算；每个 $X_i$ 的截断在 $L^4$ 中收敛，故固定 $n$ 时二次型在 $L^2$ 中收敛。

## 13.2 三对配对之外，还有一项四阶误差

令 $\kappa=\mathbb E\xi_0^4-3\sigma^4$，即扰动的四阶累积量。

**引理 13.1（独立扰动的二次型方差）。** 对有限实对称矩阵 $B$，
$$
\mathbb E(\xi^\top B\xi)=\sigma^2\operatorname{tr}B,\qquad
\operatorname{Var}(\xi^\top B\xi)=2\sigma^4\|B\|_F^2+\kappa\sum_s B_{ss}^2 .
$$

**证明。** 写成对角部分 $\sum_s B_{ss}\xi_s^2$ 和非对角部分 $2\sum_{s<t}B_{st}\xi_s\xi_t$。对角部分各项独立，方差和为 $(\mathbb E\xi_0^4-\sigma^4)\sum_sB_{ss}^2$；非对角部分的不同有序对至少留有一个不重复的指标，故协方差为零，方差和是 $4\sigma^4\sum_{s<t}B_{st}^2$。同样的单指标零均值论证使两部分互不相关，并给出期望公式。整理平方和得到结果。 $\square$

若扰动只取 $\pm \sigma$，对角部分完全确定，$\kappa=-2\sigma^4$；若扰动四阶矩与高斯相同，即使分布并非正态，二次型方差公式仍和高斯一样。方差等式没有声称二次型本身服从同一种分布。

**定理 13.2（非正态短记忆下的方差界）。** 对以上线性过程及 $1\le M<n$，
$$
\operatorname{Var}(\widehat f_{n,M}(\omega))
\ \le\ \frac{J^4}{n}\bigl[2\sigma^4(2M+1)+\max(\kappa,0)\bigr].
\tag{13.1}
$$
若 $M\to\infty$、$M/n\to0$，则 $\sup_\omega\mathbb E|\widehat f_{n,M}(\omega)-f(\omega)|^2\to0$。再假设 $\sum_j|j|\,|\psi_j|<\infty$，可取 $M$ 为 $n^{1/3}$ 的量级，使上式中的均方误差为 $O(n^{-2/3})$。

**证明。** 对有限滤波，$T$ 是把加权平移求和后限制在 $0,\ldots,n-1$ 的算子；每个平移保长度、限制不增范数，所以 $\|T\|_{\rm op}\le J$。因此 $\|B\|_F\le J^2\|A\|_F$，而 $\|A\|_F^2\le(2M+1)/n$。对角项还可单独估计：写 $b_s=\sum_{i=0}^{n-1}|\psi_{i-s}|$，则 $b_s\le J,\ \sum_s b_s=nJ$。从 $|A_{ij}|\le1/n$ 得 $|B_{ss}|\le b_s^2/n$，所以 $\max_s |B_{ss}|\le J^2/n$，且 $\sum_s|B_{ss}|\le J^2$。两者相乘给 $\sum_s B_{ss}^2\le J^4/n$。代入引理；负的四阶项可在求上界时略掉。对无限滤波器，以上上界不依赖截断长度，利用二次型的 $L^2$ 收敛便可取极限。

偏差由命题 10.3 和 $f$ 连续得一致趋零，故前两条件下的方差界给第一项断言。若记 $J_1=\sum_j|j|\,|\psi_j|$，则
$$
\sum_h |h|\,|\gamma(h)|
\le \sigma^2\sum_{j,\ell}|\ell-j|\,|\psi_j|\,|\psi_\ell|
\le 2\sigma^2 JJ_1.
$$
这时平方偏差至多为 $O(M^{-2})$，方差至多为 $O(M/n)$，取所述量级即得。 $\square$

四阶项总比这里的 $M/n$ 上界少一个 $M$；这不意味它可以在每个有限记录中忽略，更没有断言一条谱曲线处处同时落在某个置信带内。可参看 [Brillinger 的原文](https://doi.org/10.1093/biomet/56.2.375)对更一般的矩和渐近分布的研究。

## 13.3 白的自协方差，不等于一条记录足够

**反例 13.3（共同的随机振幅）。** 令 $R$ 独立于标准高斯白噪声 $(Z_t)$，等概率取 $1,2$，设 $X_t=RZ_t$。这是严格平稳过程，而且不同时间的协方差都为零，真实谱为常数 $\mathbb ER^2=5/2$。但每条记录的 $R$ 一旦抽中就在所有时刻保持一样。因为估计器是齐次二次型，$\widehat f_X(\omega)=R^2\widehat f_Z(\omega)$。用定理 10.4，在通常的带宽条件下 $\widehat f_Z$ 在每个确定频率依均方趋于 $1$；$R$ 有界，故 $\widehat f_X$ 依均方趋于随机量 $R^2$，而不是常数 $5/2$。甚至只拿一个频点，其相对真值的均方误差极限也为 $\operatorname{Var}(R^2)=9/4$。决定是否能从同一条记录平均掉这份误差的，是跨时间的依赖结构，不只是二阶谱的形状。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 设 $\xi$ 以概率 $2/3$ 取 $0$，以概率各 $1/6$ 取 $\pm\sqrt3$。计算前四阶相关的均值、方差与四阶累积量。引理 13.1 是否说明它的任意二次型与标准高斯有相同分布？用一维反例判断。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 取 $n=2,M=1,\omega=0$，$X_t=\xi_t$。先用等概率 $\pm1$ 扰动写出 $\widehat f_{2,1}(0)$ 的精确分布与方差；再改为标准高斯，用引理 13.1 比较两个方差。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 取 $X_t=\xi_t+\xi_{t-1}/2$，$\sigma^2=1$，求 $J,J_1,\sum_h|h||\gamma(h)|$。用定理 13.2 的条件判断 $M=\lfloor n^{1/4}\rfloor$ 与 $M=\lfloor n^{1/3}\rfloor$ 所得的均方上界分别是什么量级。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 对有限已知零均值样本，写出任意两个对称二次型 $\xi^\top B\xi$ 和 $\xi^\top C\xi$ 的协方差；从引理 13.1 的方差式推出，不需要重新逐项展开四个下标。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 在反例 13.3 中计算 $\mathbb E\widehat f_X(\omega)$ 和 $\operatorname{Cov}(X_s^2,X_t^2)$（$s\ne t$）。解释为什么“所有频点都无偏”和“增加记录长度就会更准”并不是同一回事。

</div>
