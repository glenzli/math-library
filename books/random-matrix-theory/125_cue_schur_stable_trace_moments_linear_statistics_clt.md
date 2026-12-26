# 第一百二十五章　酉矩阵幂迹的高斯极限：Schur 正交性与稳定联合矩

上一章证明固定阶幂迹的协方差对于足够大的维数已经精确等于阶数。但零协方差不足以推出联合高斯分布。本章将通过对称多项式中的 Schur 基与 Cauchy 恒等式，将 Haar 特征角的积分问题转成精确的幂和多项式正交性。这样得到的有限维矩恒等式在维数超过总阶数后完全稳定，并且可以推广出圆周光滑线性统计的中心极限定理。

## 125.1　Schur 多项式的圆周正交性

整数分拆 $\lambda=(\lambda_1,\ldots,\lambda_\ell)$ 是从大到小排列的正整数列表，$|\lambda|=\sum_j\lambda_j$ 为其大小，长度记为 $\ell(\lambda)=\ell$。对于 $\ell(\lambda)\le N$，添零使 $\lambda$ 长度为 $N$。对复变量 $z_1,\ldots,z_N$ 定义 Schur 多项式
$$
s_\lambda(z)=
\frac{\det(z_i^{\lambda_j+N-j})_{i,j=1}^N}
{\det(z_i^{N-j})_{i,j=1}^N}.
\tag{125.1}
$$
分母为 Vandermonde 交替行列式；分子也是交替多项式，若 $z_i=z_j$ 即为零，故被每个 $z_i-z_j$ 整除。因这些线性因子在多项式环中两两互素，分子被分母整除，商是具有实系数的对称齐次多项式，次数为 $|\lambda|$。

**命题 125.1（Schur 基在 Haar 圆谱上精确正交）。** 记 $z(U)$ 为 Haar 酉矩阵的特征值表，对 $\ell(\lambda),\ell(\mu)\le N$，
$$
\mathbb E\,s_\lambda(z(U))\overline{s_\mu(z(U))}=\delta_{\lambda\mu}.
\tag{125.2}
$$
对每个固定总次数 $m$，所有 $|\lambda|=m,\ell(\lambda)\le N$ 的 Schur 多项式构成该齐次对称多项式空间的一组正交归一基。

**证明。** 定理 124.1 的密度分子为 Vandermonde 模平方，恰好消除上述两个商的分母，积分变成
$$
\frac1{N!}\int\det(z_i^{\lambda_j+N-j})
\overline{\det(z_i^{\mu_j+N-j})}
\prod_i d\lambda(\theta_i).
$$
这里两组指数各自严格递减，展开两个行列式并利用圆周指数函数的正交性，只有指数多重集合完全相同才可能有非零配对。因为指数各自严格递减，集合相同当且仅当 $\lambda=\mu$，此时两个排列必须相同，共有 $N!$ 个同号贡献。因此积分为所述 Kronecker 符号。齐次对称多项式空间的维数是大小为 $m$、长度至多 $N$ 的整数分拆数：按单项式指数的排列轨道取轨道单项式和给一组明显的基。Schur 多项式具有同样数目且由正交性线性独立，所以构成基。证毕。

## 125.2　Cauchy 恒等式与稳定的幂和基

记幂和 $p_k(z)=\sum_i z_i^k$，以及 $p_\rho(z)=\prod_j p_{\rho_j}(z)$。定义
$$
z_\rho=\prod_{k\ge1} k^{m_k(\rho)}m_k(\rho)!,
\qquad m_k(\rho)=\#\{j:\rho_j=k\}.
$$
下面证明两个基之间的平方和恒等式。它会把幂和的内积直接转成对角形式。

**引理 125.2（Cauchy 双变量恒等式）。** 在两组 $N$ 个变量 $x_i,y_i$ 中，
$$
\sum_{\ell(\lambda)\le N}s_\lambda(x)s_\lambda(y)
=\prod_{i,j=1}^N(1-x_i y_j)^{-1}
=\sum_{\rho}\frac{p_\rho(x)p_\rho(y)}{z_\rho}.
\tag{125.3}
$$
这是每个双次数上逐项有限的形式级数恒等式，不要求变量落在单位圆内部。第二个求和遍历全部整数分拆（包括空分拆）。

**证明。** 从 (125.1) 的两行列式出发，严格递减的非负指数 $\lambda_j+N-j$ 正好遍历大小为 $N$ 的互异非负指数集。有限截断到所有指数小于 $M$，Cauchy–Binet 公式将分子积求和化为 $\det[\sum_{k=0}^{M-1}x_i^k y_j^k]$。逐阶令 $M\to\infty$，得到 $\det[(1-x_i y_j)^{-1}]$。这个行列式满足
$$
\det[(1-x_i y_j)^{-1}]
=\frac{\det(x_i^{N-j})\det(y_i^{N-j})}
{\prod_{i,j}(1-x_i y_j)} .
$$
为证明该式，乘以所有分母后得到分别在 $x,y$ 中交替的多项式，每个单变量次数至多 $N-1$（每行或每列的一个因子被抵消）。它可分别整除两个 Vandermonde，多项式商为常数。由前述 Cauchy–Binet 展开，最低总次数项来自指数集 $\{0,\ldots,N-1\}$，恰为两 Vandermonde 之积，因此常数是一。这也验证了方向符号。于是除去分母中的 Vandermonde，得到 (125.3) 第一式（可先对一般变量作有理函数字面运算，再逐阶看作形式级数）。

对右侧乘积取形式对数再指数化：
$$
\prod_{i,j}(1-x_i y_j)^{-1}
=\exp\left(\sum_{k\ge1}\frac{p_k(x)p_k(y)}k\right)
=\prod_{k\ge1}\sum_{r\ge0}
\frac{p_k(x)^r p_k(y)^r}{k^r r!}.
$$
选定每个 $k$ 的指数 $r=m_k(\rho)$，分拆 $\rho$ 与这种选择一一对应，其系数即 $1/z_\rho$。每个双次数只涉及有限个 $k$ 和有限分拆，所以形式展开合法，得第二式。证毕。

**定理 125.3（稳定齐次幂迹矩）。** 对整数分拆 $\rho,\sigma$，若 $|\rho|=|\sigma|\le N$，则 Haar 酉矩阵满足
$$
\mathbb E[p_\rho(z(U))\overline{p_\sigma(z(U))}]
=\delta_{\rho\sigma} z_\rho .
\tag{125.4}
$$
若 $|\rho|\ne|\sigma|$，该内积为零，无需次数上界。

**证明。** 取固定齐次次数 $m\le N$。大小为 $m$ 的所有整数分拆长度自然不超过 $N$。在这一齐次空间中，幂和积 $p_\rho$ 形成一组基。具体地，将各幂和的和式展开并按所用变量指标是否相同分类：全体指标不同的项组成分拆 $\rho$ 的单项式对称函数，系数为 $\prod_k m_k(\rho)!>0$。其余项因某些指标相同而合并若干指数，得到长度严格更短的分拆所对应的单项式对称函数。按分拆长度排序，展开系数矩阵为带非零对角的三角矩阵，故是基。

令 $e_\rho=p_\rho/\sqrt{z_\rho}$。将 Cauchy 恒等式取双次数 $(m,m)$，得到
$$
\sum_{|\lambda|=m}s_\lambda(x)s_\lambda(y)=\sum_{|\rho|=m}e_\rho(x)e_\rho(y).
$$
以 Schur 基展开 $e_\rho=\sum_\lambda A_{\lambda\rho}s_\lambda$，因为两者实系数，$A$ 为实可逆方阵。比较两边在双变量基 $s_\lambda(x)s_\mu(y)$ 中的系数，得 $AA^\mathsf T=I$。因此 $A^\mathsf TA=I$，在正交归一 Schur 基的 Haar 内积下，$e_\rho$ 也是正交归一基，得到 (125.4)。

若 $|\rho|\ne|\sigma|$，将 $U$ 乘单位圆标量 $e^{it}$，Haar 不变性使该期待不变，但它又被乘因子 $e^{it(|\rho|-|\sigma|)}$，取合适 $t$ 便知其必为零。证毕。

这是有限维的精确稳定公式，条件 $m\le N$ 不能删去：例如上章二阶矩公式在 $k>N$ 后方差为 $N$ 而非 $k$；此时单分拆 $(k)$ 的大小已经超出稳定范围。

## 125.3　固定阶矩阵幂迹的联合高斯极限

**定理 125.4（固定幂迹的联合复高斯）。** 固定 $K\ge1$，当 $N\to\infty$，
$$
\left(\frac{\operatorname{Tr}U}{\sqrt1},
\frac{\operatorname{Tr}U^2}{\sqrt2},\ldots,
\frac{\operatorname{Tr}U^K}{\sqrt K}\right)
\xrightarrow{d}(Z_1,\ldots,Z_K),
\tag{125.5}
$$
其中 $Z_k$ 相互独立，且每个 $Z_k=(G_{k,1}+iG_{k,2})/\sqrt2$，$G_{k,i}$ 为独立标准实高斯。

**证明。** 对任给非负整数 $r_k,s_k$，幂迹与共轭的联合矩对应于两个分拆：第一个分拆含 $r_k$ 个大小 $k$ 的部分，第二个含 $s_k$ 个。当维数超过两总次数时，定理 125.3 给出该矩为零，除非 $r_k=s_k$ 对所有 $k$；相等时未归一化矩是 $\prod k^{r_k}r_k!$，归一化后为 $\prod r_k!$。另一方面标准复高斯 $Z$ 的极坐标密度为 $\pi^{-1}e^{-|z|^2}$，故由相位正交性与 Gamma 积分有 $\mathbb E Z^r\overline Z^s=\mathbf1_{r=s}r!$，独立向量的联合矩正是上述值。

因此任何实线性组合 $Y_N$ 的全部固定阶矩都趋于对应实高斯线性组合的矩。下面说明这确实推出弱收敛：二阶矩有界给紧性，对任意弱子列的极限，用更高偶阶矩控制多项式尾部，便能传递每个阶的矩。若极限具有均值零、方差 $\sigma^2$ 的实高斯全部矩，则其偶阶矩为 $\sigma^{2j}(2j)!/(2^j j!)$；由非负项积分，$\int\cosh(t x)d\lambda(x)=\sum_j t^{2j}\sigma^{2j}/(2^j j!)=e^{\sigma^2t^2/2}$，且 $e^{|t x|}\le2\cosh(t x)$，故指数矩有限。于是其特征函数可由绝对可积的 Taylor 展开按矩计算，和对应高斯一致，分布唯一。若 $\sigma^2=0$ 则由二阶矩直接识别为零点。故 $Y_N$ 依分布收敛到该实高斯组合。通过 Cramér–Wold 定理得到 (125.5)。证毕。

该结论不仅给出协方差极限，而且给每个固定维数向量的独立极限。它并不直接断言当 $K$ 与 $N$ 同时增长时仍有完整联合独立性。

## 125.4　圆周 $H^{1/2}$ 线性统计的高斯极限

**推论 125.5（光滑圆周线性统计 CLT）。** 设实值 $f\in L^2(d\lambda)$ 满足
$$
\sigma_f^2=\sum_{k\in\mathbb Z}|k|\,|\widehat f(k)|^2<\infty.
$$
则
$$
L_N(f)-N\widehat f(0)\xrightarrow{d}\mathcal N(0,\sigma_f^2).
\tag{125.6}
$$

**证明。** 若 $f$ 为三角多项式，中心化统计是
$2\operatorname{Re}\sum_{k=1}^K\widehat f(k)p_k$。由定理 125.4，它趋于相互独立的复高斯线性组合，其实方差为 $2\sum_{k=1}^K k|\widehat f(k)|^2=\sigma_f^2$。一般情形取截断到 $\lvert k\rvert\le K$ 的实三角多项式 $f_K$。推论 124.4 给对所有 $N$ 一致的中心化二阶误差估计
$$
\mathbb E\left|[L_N(f)-N\widehat f(0)]-[L_N(f_K)-N\widehat f_K(0)]\right|^2
\le \sum_{|k|>K}|k||\widehat f(k)|^2\to0.
$$
中心化后的截断量依分布趋于方差 $\sigma_{f_K}^2$ 的实高斯，且 $\sigma_{f_K}^2\to\sigma_f^2$。例如对任意实数 $t$，利用 $|e^{itx}-e^{ity}|\le |t||x-y|$，上面的二阶误差给两个特征函数之差可被其均方根乘 $|t|$ 控制。先固定 $K$ 令 $N\to\infty$，再令 $K\to\infty$，即得到完整统计的特征函数趋于 $e^{-\sigma_f^2t^2/2}$，由特征函数收敛定理得 (125.6)。证毕。

这个结论的方差不随矩阵阶数发散，与第十三章窗口指示函数的对数增长不同。后一函数不满足 $H^{1/2}$ 条件，其高斯极限需要依照发散方差重新归一化，不能直接套用 (125.6)。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十五章)

<div data-mb-exercise="ch125-ex01">

**习题 125.1。** 对 $N\ge3$，计算 $\mathbb E|\operatorname{Tr}U|^6$、$\mathbb E|\operatorname{Tr}U^3|^2$，并说明这两个结果分别对应哪个整数分拆的 $z_\rho$。

</div>

<div data-mb-exercise="ch125-ex02">

**习题 125.2。** 对 $N\ge4$，计算 $\mathbb E(|p_1(U)|^4|p_2(U)|^2)$ 及 $\mathbb E(p_1(U)^2\overline{p_2(U)})$，并说明后一个内积为零是否来自总次数不同。

</div>

<div data-mb-exercise="ch125-ex03">

**习题 125.3。** 在 $N=2$ 时写出次数二的 Schur 多项式 $s_{(2)}$、$s_{(1,1)}$，用 (125.2) 独立推出 $p_1^2,p_2$ 的内积以及各自二阶绝对矩。

</div>

<div data-mb-exercise="ch125-ex04">

**习题 125.4。** 对实函数 $f(\theta)=\cos\theta+\sin(3\theta)$，求中心化 Haar 线性统计的高斯极限方差，并直接用固定幂迹联合极限解释它。

</div>

<div data-mb-exercise="ch125-ex05">

**习题 125.5。** 设 $f$ 为圆周上的一个非平凡弧段的指示函数。计算其非零 Fourier 系数并说明为什么 $H^{1/2}$ 半范数发散；举出一个不同于此例但适用于 (125.6) 的非三角多项式函数。

</div>
