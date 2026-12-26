# 第九十四章　不交换的随机矩阵和：用高斯分部积分获得范数浓缩

若要求和的矩阵彼此可交换，可以在共同特征基上应用标量概率不等式；真正困难的是各个 Hermitian 项的特征方向不同。这里研究确定 Hermitian 矩阵乘以独立高斯标量后求和，通过迹矩的递推获得只依赖矩阵平方和的范数界。再比较高斯绝对值和随机符号，即可得到相同类型的 Rademacher 矩阵和浓缩。这些估计无需独立矩阵条目，也不要求各项可以同时对角化。

## 94.1　矩阵方差量与迹矩的分部积分

设 $B_1,\ldots,B_N$ 为确定的 $n$ 阶 Hermitian 矩阵，$g_i$ 为独立实标准正态。定义
$$
X=\sum_{i=1}^N g_i B_i,\qquad V=\sum_{i=1}^N B_i^2,\qquad v=\|V\|_{\mathrm{op}}.
$$
$V$ 正半定，且 $\mathbb E X^2=V$（不需要各 $B_i$ 交换）。若 $v=0$，则任意向量 $u$ 都有 $\sum_i\|B_i u\|^2=u^*Vu=0$，故所有 $B_i=0$，随机和恒零。以下通常考虑 $v>0$。

**引理 94.1（控制交错迹项）。** 对 Hermitian 矩阵 $B,X$、偶数 $r\ge0$、整数 $0\le q\le r$，
$$
\left|\operatorname{Tr}(B X^q B X^{r-q})\right|\le \operatorname{Tr}(B^2 |X|^r).
\tag{94.1}
$$
其中 $r=0$ 时约定矩阵零次幂为单位矩阵。

**证明。** 取酉基将 $X$ 对角化为实特征值 $\lambda_j$，在该基中 $B$ 仍 Hermitian。展开迹，
$$
\operatorname{Tr}(BX^qBX^{r-q})=\sum_{j,k}|B_{jk}|^2\lambda_k^q\lambda_j^{r-q}.
$$
对 $r>0$，取绝对值后用加权算术几何平均不等式
$$
|\lambda_k|^q|\lambda_j|^{r-q}
\le (q/r)|\lambda_k|^r+(1-q/r)|\lambda_j|^r
$$
（在 $q=0,r$ 的端点直接成立）。因 $|B_{jk}|^2=|B_{kj}|^2$，两加权和都等于 $\operatorname{Tr}(B^2|X|^r)$，得结论。$r=0$ 时是同一迹的等式。证毕。

**定理 94.2（Gaussian 矩阵和迹矩）。** 对整数 $p\ge1$，
$$
\mathbb E\operatorname{Tr}X^{2p}\le (2p-1)!!\,n v^p,
\qquad
\mathbb E\operatorname{Tr}X^{2p}\le(2p-1)^p\operatorname{Tr}V^p.
\tag{94.2}
$$

**证明。** 先写 $\operatorname{Tr}X^{2p}=\sum_i g_i\operatorname{Tr}(B_iX^{2p-1})$。实标准高斯分部积分公式 $\mathbb E[g_i f(g)]=\mathbb E[\partial_i f(g)]$ 对这些多项式成立（高斯密度的指数尾消去边界项）。对矩阵幂逐项微分，得到
$$
\mathbb E\operatorname{Tr}X^{2p}
=\sum_i\sum_{q=0}^{2p-2}\mathbb E\operatorname{Tr}(B_iX^qB_iX^{2p-2-q})
\le (2p-1)\mathbb E\operatorname{Tr}(V|X|^{2p-2}),
\tag{94.3}
$$
其中最后一步按 (94.1) 估计。由于 $V\preceq vI$，$|X|^{2p-2}$ 正半定，右端不超过 $(2p-1)v\mathbb E\operatorname{Tr}|X|^{2p-2}$。迭代至 $\operatorname{Tr}I=n$ 得第一式。

再证明第二式。$p=1$ 时 $\mathbb E\operatorname{Tr}X^2=\operatorname{Tr}V$。$p>1$ 时，仍取 $X$ 的特征基，标量 Hölder 不等式给
$$
\operatorname{Tr}(V|X|^{2p-2})=\sum_j V_{jj}|\lambda_j|^{2p-2}
\le \left(\sum_j V_{jj}^p\right)^{1/p}
\left(\operatorname{Tr}|X|^{2p}\right)^{(p-1)/p}.
$$
由于 $V\ge0$，将其按自身特征基分解，每个 $V_{jj}$ 是其特征值的凸组合；Jensen 不等式与酉矩阵列的归一性给 $\sum_j V_{jj}^p\le\operatorname{Tr}V^p$。设 $M_p=\mathbb E\operatorname{Tr}|X|^{2p}$。代入 (94.3)，并对指数 $(p-1)/p$ 的凹函数用 Jensen，
$$
M_p\le(2p-1)(\operatorname{Tr}V^p)^{1/p}M_p^{(p-1)/p}.
$$
若 $M_p=0$ 结论显然，否则移项并取 $p$ 次幂即得第二式。证毕。

这两条界控制的是不交换的矩阵平方和，而不是粗略地把每个 $B_i$ 的算子范数逐个相加。某些方向的方差弱时，$V$ 的谱确实可以提供比各项最坏范数更准确的信息。

## 94.2　由迹矩得到指数尾界

**推论 94.3（Gaussian 矩阵和范数尾界）。** 对 $v>0,t>0$，
$$
\Pr(\|X\|_{\mathrm{op}}\ge t)\le
\min\{1,2n e^{-t^2/(2v)}\},\qquad
\mathbb E\|X\|_{\mathrm{op}}\le\sqrt{2v\log(2n)}.
\tag{94.4}
$$

**证明。** $X$ 与 $-X$ 同分布，故 $\mathbb E\operatorname{Tr}e^{\theta X}=\mathbb E\operatorname{Tr}\cosh(\theta X)$。对 Hermitian 矩阵，$\cosh$ 的迹可展开为各非负偶次迹矩项；由单调收敛、定理 94.2 及 $(2p-1)!!/(2p)!=1/(2^pp!)$，
$$
\mathbb E\operatorname{Tr}e^{\theta X}
\le n\sum_{p\ge0}\frac{(\theta^2v/2)^p}{p!}
=n e^{\theta^2v/2}.
$$
这里指数迹的期望确实有限，因为 $e^{\theta X}\preceq2\cosh(\theta X)$。对 $\theta>0$，$e^{\theta\|X\|_{\mathrm{op}}}$ 不超过 $\operatorname{Tr}e^{\theta X}+\operatorname{Tr}e^{-\theta X}$，所以 Markov 不等式给尾界 $2n\exp(-\theta t+\theta^2v/2)$，取 $\theta=t/v$。再用 Jensen
$$
\mathbb E\|X\|_{\mathrm{op}}\le\frac{\log(2n)}{\theta}+\frac{\theta v}{2}.
$$
取 $\theta=\sqrt{2\log(2n)/v}$ 得期望界。证毕。

如果 $B_i$ 可同时酉对角化，这一尾界也可由每个特征方向的标量高斯尾及并集界得到；上述分部积分证明不要求存在这样的共同基，因而适用于一般 Hermitian 矩阵和。

## 94.3　从 Gaussian 转成随机符号矩阵和

令 $\epsilon_i$ 为独立对称随机符号（$\Pr(\epsilon_i=\pm1)=1/2$），记 $Y=\sum_i\epsilon_i B_i$。

**定理 94.4（Rademacher 矩阵和范数界）。** 对同一 $V,v>0$，
$$
\Pr(\|Y\|_{\mathrm{op}}\ge t)\le\min\{1,2n e^{-t^2/(\pi v)}\},\qquad
\mathbb E\|Y\|_{\mathrm{op}}\le\sqrt{\pi v\log(2n)} .
\tag{94.5}
$$

**证明。** 将独立标准实高斯表示为 $g_i=\epsilon_i r_i$，其中 $r_i=|g_i|$ 与符号相互独立，且 $\mathbb E r_i=c=\sqrt{2/\pi}$（从高斯密度积分）。故给定符号，$\mathbb E[X\mid(\epsilon_i)]=cY$。算子范数是凸函数，$\exp(\theta\|\cdot\|_{\mathrm{op}})$ 对 $\theta>0$ 亦凸（由范数凸性、指数单调凸性合成）。条件 Jensen 给
$$
\mathbb E e^{\theta\|Y\|_{\mathrm{op}}}\le
\mathbb E e^{(\theta/c)\|X\|_{\mathrm{op}}}
\le 2n e^{\theta^2v/(2c^2)}.
$$
最后一步为推论 94.3 的证明中得到的 Gaussian 范数指数矩界。指数 Markov 优化给 $2n\exp(-c^2t^2/(2v))=2n\exp(-t^2/(\pi v))$；同理 Jensen 与参数优化给 $\mathbb E\|Y\|\le\sqrt{2v\log(2n)}/c=\sqrt{\pi v\log(2n)}$。证毕。

当 $v=0$ 时两随机和恒零，上述范数期望不等式也自然成立。尾界中的 $2n$ 体现了同时控制多个方向的代价；它并不意味着任何矩阵族的真实范数都一定需要对数维数因子。下一章将利用随机符号估计控制有界向量的样本协方差，并给出确实需要这种量级的离散例子。

## 习题

[查看本章题解](SOLUTIONS.md#第九十四章)

<div data-mb-exercise="ch94-ex01">

**习题 94.1。** 若 $N=1$，$X=gB$，直接算出 $\mathbb E\operatorname{Tr}X^{2p}$，比较定理 94.2 的两种上界，并说明第一式在何种矩阵 $B$ 上取等号。

</div>

<div data-mb-exercise="ch94-ex02">

**习题 94.2。** 取两张二阶 Hermitian 矩阵 $B_1=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$、$B_2=\left(\begin{smallmatrix}1&0\\0&-1\end{smallmatrix}\right)$。求 $V$、$v$，并直接计算 $X^2$ 及 $\mathbb E\operatorname{Tr}X^4$，和定理 94.2 的上界比较。

</div>

<div data-mb-exercise="ch94-ex03">

**习题 94.3。** 令 $B_i=e_i e_i^*$、$i=1,\ldots,n$，写出高斯矩阵和的范数及平方和 $V$，再比较随机符号矩阵和的真实范数。

</div>

<div data-mb-exercise="ch94-ex04">

**习题 94.4。** 对给定失败概率 $0<\delta<1$，分别利用 (94.4)、(94.5) 写出 Gaussian 和 Rademacher 矩阵和范数的显式高概率上界，并比较两个常数。

</div>

<div data-mb-exercise="ch94-ex05">

**习题 94.5。** 若 $V$ 的秩为 $r$，$v>0$，证明所有 $B_i$ 在 $\ker V$ 上为零，且保持 $(\ker V)^\perp$ 不变。因此解释为什么 (94.4) 与 (94.5) 可以在这种情况下将维数因子 $n$ 替换为 $r$。

</div>
