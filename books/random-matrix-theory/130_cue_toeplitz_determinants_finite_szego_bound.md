# 第一百三十章　Toeplitz 行列式与 CUE：从 Schur 基得到有限维指数矩界

在第一百二十四章中，Haar 酉特征角的密度是 Fourier Vandermonde 行列式的模平方；第一百二十五章则用 Schur 正交性精确求出了稳定幂迹矩。这两件事结合起来可以处理一类不同的行列式：由圆周函数 Fourier 系数构造的 Toeplitz 行列式。我们将证明它等于圆形酉系综某个谱统计的指数矩，并利用 Schur 多项式的降维性质得到对所有矩阵维数都有效的指数矩上界。

## 130.1　从特征角积分到 Toeplitz 行列式

对圆周可积函数 $g$（实或复值），设
$$
\widehat g(k)=\int_0^{2\pi}g(\theta)e^{-ik\theta}\frac{d\theta}{2\pi},
\qquad T_N(g)=[\widehat g(j-k)]_{j,k=0}^{N-1},
\qquad D_N(g)=\det T_N(g).
$$
这是一个沿平行对角线保持常数的 Toeplitz 矩阵。若 $g$ 非负，则 $T_N(g)$ 是关于加权圆周测度的若干 Fourier 函数的 Gram 矩阵（或其转置），所以非负定。

**定理 130.1（Heine–Szegő 行列式恒等式）。** 若 $U_N$ 为 Haar 酉阵、$\theta_1,\ldots,\theta_N$ 为其特征角，则
$$
D_N(g)=\mathbb E\prod_{j=1}^N g(\theta_j).
\tag{130.1}
$$
特别地，对实函数 $f$ 若 $e^f$ 可积，令 $L_N(f)=\sum_j f(\theta_j)$，则 $D_N(e^f)=\mathbb E e^{L_N(f)}$。

**证明。** 由定理 124.1，右边可写成
$$
\frac1{N!}\int \det[e^{i(j-1)\theta_k}]_{k,j=1}^N
\,\overline{\det[e^{i(j-1)\theta_k}]_{k,j=1}^N}
\,\prod_{k=1}^N g(\theta_k)\frac{d\theta_k}{2\pi}.
$$
由于 Fourier 指数函数有界、$g$ 可积，两个有限行列式展开后每项绝对可积，Fubini 定理合法。展开为两个排列，重新排序其中一个排列给出的积分变量，并将另一个排列化为相对排列，得到 $N!$ 倍单个行列式积分的求和，前面 $1/N!$ 恰好抵消。余下正是
$$
\det\left[\int e^{ij\theta}e^{-ik\theta}g(\theta)\frac{d\theta}{2\pi}\right]_{j,k=0}^{N-1}
=\det[\widehat g(k-j)]_{j,k=0}^{N-1}.
$$
这是 $T_N(g)$ 的转置，行列式相同，得 (130.1)。代入 $g=e^f$ 即得指数统计关系。证毕。

例如 $g$ 为弧段指示函数时，(130.1) 是全部特征角进入该弧段的概率；若 $g$ 是正函数，右侧可以理解为对特征角重新加权后的归一化常数。对于 $g=e^f$，期望中每个谱点的相对权重由 $\exp f(\theta)$ 决定，而不是独立地改变整个谱的各点分布。

## 130.2　Schur 多项式在维数减少时的精确行为

第一百二十五章定义了 Schur 多项式 $s_\lambda^{(N)}(z_1,\ldots,z_N)$，其中整数分拆 $\lambda$ 的长度不超过 $N$。在两个不同维数之间作比较时，需要控制把多余变量置为零后这些多项式如何变换。以下约定当 $\ell(\lambda)>N$ 时 $s_\lambda^{(N)}$ 为零多项式。

**引理 130.2（零坐标特化）。** 对 $\ell(\lambda)\le N$，
$$
s_\lambda^{(N)}(z_1,\ldots,z_{N-1},0)=
\begin{cases}
s_\lambda^{(N-1)}(z_1,\ldots,z_{N-1}),
&\ell(\lambda)\le N-1,\\
0,&\ell(\lambda)=N.
\end{cases}
\tag{130.2}
$$

**证明。** 在行列式商 (125.1) 中先取互不相同且非零的前 $N-1$ 个变量。当 $\lambda_N>0$，分子最后一行全部指数严格正，于是置 $z_N=0$ 后分子最后一行全零；分母此时非零，故商为零。若 $\lambda_N=0$，分子及分母最后一行只有末列指数零，其值为一。沿最后一行展开可将两行列式都缩到大小 $N-1$；剩余各行的指数比对应维数 $N-1$ 的 Schur 行列式均多一，因此分子分母各自提取 $\prod_{i=1}^{N-1}z_i$ 后抵消，正好得到较小维数的 Schur 多项式。由于二者都是多项式，该等式在一般变量上也成立。证毕。

反复应用此引理，从较大维数置若干末尾坐标为零时，只留下分拆长度未超过目标维数的 Schur 基元素。这是一项比稳定次数下的幂迹矩更细的结构：即使次数超过矩阵阶数，也能通过比较较大维数的同一个对称多项式来得到范数上界。

## 130.3　固定维数指数矩的统一上界

取实三角多项式
$$
f(\theta)=f_0+\sum_{k=1}^{K}(a_k e^{ik\theta}+\overline{a_k}e^{-ik\theta}),
\qquad f_0\in\mathbb R,
$$
定义中心化统计 $X_N(f)=L_N(f)-N f_0$。由于特征角的模一性质，有
$$
e^{X_N(f)}=\left|\exp\left(\sum_{k=1}^K a_k p_k(z(U_N))\right)\right|^2.
$$
将右侧指数中的解析函数按总次数展开，是证明的关键。

**定理 130.3（有限维 Szegő 型指数矩界及单调性）。** 对上述实三角多项式，$\mathbb E e^{X_N(f)}$ 随正整数 $N$ 单调不减，且
$$
1\le \mathbb E e^{X_N(f)}
\le \exp\left(\sum_{k=1}^K k|a_k|^2\right).
\tag{130.3}
$$
进一步，
$$
\lim_{N\to\infty}\mathbb E e^{X_N(f)}
=\exp\left(\sum_{k=1}^K k|a_k|^2\right).
\tag{130.4}
$$

**证明。** 对每个粒子数 $N$，写解析对称函数
$$
\exp\left(\sum_{k=1}^K a_k p_k(z)\right)=\sum_{m\ge0}P_m^{(N)}(z),
$$
其中 $P_m^{(N)}$ 是总次数为 $m$ 的齐次多项式。由指数级数逐项展开，
$$
P_m^{(N)}(z)=
\sum_{\substack{r_1,\ldots,r_K\ge0\\ \sum k r_k=m}}
\left(\prod_{k=1}^K\frac{a_k^{r_k}}{r_k!}\right)
\prod_{k=1}^K p_k(z)^{r_k}.
\tag{130.5}
$$
在 $|z_j|\le1$ 的固定 $N$ 维闭多圆盘上，整个展开一致绝对收敛，因为 $|p_k(z)|\le N$、所有项的绝对值总和被 $\exp(N\sum_k|a_k|)$ 控制。因此取有限次数截断在 Haar 圆谱的 $L^2$ 上也收敛。不同总次数的多项式因整体相位旋转不变性相互正交，所以
$$
\mathbb E e^{X_N(f)}
=\sum_{m\ge0}\|P_m^{(N)}\|_N^2 ,
\tag{130.6}
$$
其中 $\|P\|_N^2=\mathbb E|P(z(U_N))|^2$。

固定 $m$，在某个维数 $L\ge m,N$ 中，以正交归一 Schur 基展开 $P_m^{(L)}$。因为 (130.5) 只用幂和，末尾坐标置零时正好变成较小维数的 $P_m^{(N)}$；由引理 130.2，这一步删去展开中长度大于 $N$ 的 Schur 元素且保留其余系数。正交归一性遂给 $\|P_m^{(N)}\|_N^2$ 随 $N$ 非减（比较任意两个 $N$ 可在共同更大维数 $L$ 作此操作），且当 $N\ge m$ 时全部长度不超过 $N$，范数已经稳定。

在稳定范围 $L\ge m$，由 (125.4) 的幂和正交，式 (130.5) 中不同指数计数对应不同整数分拆，其平方范数精确为
$$
T_m=\sum_{\substack{r_1,\ldots,r_K\ge0\\ \sum k r_k=m}}
\prod_{k=1}^K \frac{(k|a_k|^2)^{r_k}}{r_k!}.
$$
所以对所有 $N$，$0\le\|P_m^{(N)}\|_N^2\le T_m$，且 $N\ge m$ 后等号成立。将 $T_m$ 对 $m$ 求和，因项非负，可直接按独立的 $r_k$ 求和：
$$
\sum_{m\ge0}T_m=\prod_{k=1}^K
\sum_{r\ge0}\frac{(k|a_k|^2)^r}{r!}
=\exp\left(\sum_{k=1}^K k|a_k|^2\right).
$$
由 (130.6) 得上界和随 $N$ 的单调性。下界至少一来自 $m=0$ 的常数项（也可由 Jensen 不等式及 $\mathbb E X_N=0$ 得到）。最后逐项范数在 $N\ge m$ 时达到稳定值，以可求和的 $T_m$ 为支配，得到 (130.4)。证毕。

这个上界严格控制所有矩阵维数的整个指数矩，而不仅仅是有限次数 Taylor 系数。因此下一章可以把固定三角多项式的结论延伸到一般具有平方可和加权 Fourier 系数的实函数。

## 130.4　用确定行列式重读谱极限

由 (130.1)，$\mathbb E e^{X_N(f)}=e^{-Nf_0}D_N(e^f)$。定理 130.3 等价于
$$
1\le e^{-Nf_0}D_N(e^f)\le
\exp\left(\sum_{k=1}^K k|a_k|^2\right)
$$
的有限维界，以及归一化 Toeplitz 行列式趋于右端常数。在第一百二十五章中，$X_N(f)$ 的高斯极限方差为 $2\sum_{k\ge1}k|a_k|^2$，所以该常数正好等于极限中心高斯的指数矩。这里不仅仅通过分布收敛猜测矩极限，而是给出了有限维指数矩的单调性和上界。这与对未有界测试函数直接交换弱分布极限和期望有本质区别。

## 习题

[查看本章题解](SOLUTIONS.md#第一百三十章)

<div data-mb-exercise="ch130-ex01">

**习题 130.1。** 取 $g(\theta)=1+\varepsilon\cos\theta$，$|\varepsilon|<1$。写出 $T_2(g)$ 并计算 $D_2(g)$，结合 (130.1) 说明它对应于 Haar 两个特征角的什么期望。

</div>

<div data-mb-exercise="ch130-ex02">

**习题 130.2。** 用 (125.1) 写出两变量下的 $s_{(2)}$ 和 $s_{(1,1)}$，再将第二变量置零，核对引理 130.2。

</div>

<div data-mb-exercise="ch130-ex03">

**习题 130.3。** 取 $f(\theta)=2t\cos\theta$，$t$ 为实数。证明式 (130.6) 中稳定的第 $m$ 项上界为 $t^{2m}/m!$，并核对有限维指数矩上界与极限。

</div>

<div data-mb-exercise="ch130-ex04">

**习题 130.4。** 在上一题 $N=1$ 时，直接展开 $e^{t e^{i\theta}}$ 并取模平方的均匀角度积分，得到 $\mathbb E e^{X_1(f)}$ 的级数，证明当 $t\ne0$ 时它严格小于大维数上界。

</div>

<div data-mb-exercise="ch130-ex05">

**习题 130.5。** 取 $f(\theta)=\cos\theta+\sin(2\theta)$，计算 $\mathbb E e^{tX_N(f)}$ 的统一上界及其极限，核对极限中心高斯的方差。

</div>
