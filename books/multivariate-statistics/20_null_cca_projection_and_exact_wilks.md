# 第二十章　两组读数本来独立，样本却会凑出多大的典型相关

在同一批产品上记录两组互不相关的指标，再分别从每组里挑一条最能配合另一组的线性方向，样本也可能给出很高的相关。因为被挑中的已经不是事前指定的两条轴，单变量相关系数的标尺不能照搬。本章不只说明这份偶然相关从何而来，还给它一条精确的零假设标尺。中心化后，一组读数张成的子空间是投影面；把另一组高斯数据切成落在面上和离开面的两部分，就能计算典型相关的总体证据，并看清什么时候满分只是维数强迫出来的。

## 20.1　先扣掉一个维度，再分成两份散布

有 $n$ 条独立同分布的联合实高斯观测 $(X_i,Y_i)$，坐标维数分别为 $p,q$，两个块内协方差均正定，均值未知。检验
$$
H_0:\operatorname{Cov}(X_i,Y_i)=0 .
$$
联合高斯下，这等价于两块独立。与[第九章](09_sample_cca_and_ridge_regularization.md)一致，样本中先扣共同均值方向。写 $m=n-1$，在 $\mathbf1^\perp$ 选一组正交基，再把中心化的两块数据用这组基表示为 $m\times p$ 与 $m\times q$ 的矩阵 $X,Y$。各自乘可逆的块内白化矩阵不改变列空间，所以不改变典型相关。在 $H_0$ 下可取 $X,Y$ 元素均为独立标准正态：对完整高斯行作正交变换后，丢掉均值方向，剩下 $m$ 个独立坐标行。这解释了未知均值的情形为什么用 $m$ 而非 $n$。

设 $1\le p,q\le m$，令 $P_X$ 投影到 $X$ 的列空间，记
$$
A=Y^\mathsf T P_XY,\qquad B=Y^\mathsf T(I-P_X)Y,\qquad S=A+B=Y^\mathsf TY .
$$

**命题 20.1（典型相关的双 Wishart 表示）。** 在 $H_0$ 下，$A\sim W_q(p,I_q)$、$B\sim W_q(m-p,I_q)$，且二者独立。矩阵
$$
C=S^{-1/2}AS^{-1/2}
\tag{20.1}
$$
的特征值是平方样本典型相关（若 $q>p$，在 $q$ 维写法中保留相应的额外零根）。几乎必然，$C$ 中恰有 $(p+q-m)_+$ 个根等于一、$(q-p)_+$ 个根等于零。

**证明。** 给定 $X$ 后，它几乎必然秩为 $p$。选择正交坐标，把 $P_X$ 写成前 $p$ 坐标的投影。条件于 $X$，$Y$ 独立、标准高斯、左正交不变；新坐标中的前 $p$ 行和后 $m-p$ 行分别独立给出两份 Gram 矩阵，即所述 Wishart。条件律不依赖 $X$，故去条件化后仍独立。其次，$Q_Y=YS^{-1/2}$ 是 $Y$ 列空间的正交列基，$C=Q_Y^\mathsf T P_XQ_Y$，其根是 $Q_X^\mathsf TQ_Y$ 的奇异值平方（在 $q$ 维写法下含零）。由于 $S$ 几乎必然正定，
$$
\operatorname{rank}(C)=\operatorname{rank}(A)=\min(p,q),\qquad
\operatorname{rank}(I-C)=\operatorname{rank}(B)=\min(m-p,q).
$$
两个秩来自各自独立高斯行的维数，便给根为零及为一的准确重数。

只要 $p+q>m$，即便两组读数严格独立，最大典型相关仍恒为一；这不是“样本刚好发现很强的联系”。若 $m\ge p+q$，便没有被强迫为一的根，接下来才能用非退化的 Wilks 比值。

## 20.2　精确的有限样本证据

定义
$$
\Lambda_{\mathrm{CCA}}=\det(I-C)=\frac{\det B}{\det(A+B)}
 =\prod_{j=1}^q(1-\lambda_j(C)).
\tag{20.2}
$$
这不仅是一个方便的统计量。在 $m\ge p+q$ 时，它也来自似然：联合样本散布矩阵的两个对角块是 $X^\mathsf TX$ 与 $Y^\mathsf TY$。自由模型用完整散布除以 $n$ 估协方差，零假设模型只保留这两个对角块再分别除以 $n$；两种模型的均值估计均为样本均值。由正定高斯散布的极大化（同[第十八章](18_manova_projection_and_exact_wilks_lambda.md)），最大似然之比是散布行列式比的 $n/2$ 次方。对 $X^\mathsf TX$ 作 Schur 补后，这个行列式比正是 (20.2)。所以小的 $\Lambda_{\mathrm{CCA}}$ 相应于拒绝原假设的低尾。

**定理 20.2（Wilks 比值的精确零分布）。** 当 $H_0$ 成立且 $m-p\ge q$，
$$
\Lambda_{\mathrm{CCA}}\ \overset d=\ \prod_{j=1}^q L_j,\qquad
L_j\ \text{独立},\qquad
L_j\sim\operatorname{Beta}\!\left(\frac{m-p-j+1}{2},\,\frac p2\right).
\tag{20.3}
$$
第一份散布 $A$ 可以奇异；只需 $B$ 几乎必然正定。

**证明。** 命题 20.1 给独立的 $B\sim W_q(m-p,I_q)$ 与 $A\sim W_q(p,I_q)$，而 (20.2) 的分子是 $B$，分母是 $A+B$。这正是[定理 18.4](18_manova_projection_and_exact_wilks_lambda.md)证明的两份独立 Gram 矩阵行列式比，将它的维数换成 $q$，分子的行数换成 $m-p$，另一份的行数换成 $p$，即得 (20.3)。这些独立 Beta 是 Gram 行列式消元过程的比值，不能当成独立的 $1-\lambda_j(C)$。

**例 20.3（一个响应是多元回归的投影检验）。** 若 $q=1$，(20.3) 直接给 $\lambda_1(C)\sim\operatorname{Beta}(p/2,(m-p)/2)$，故 $\frac{m-p}{p}\frac{\lambda_1(C)}{1-\lambda_1(C)}\sim F_{p,m-p}$。这把所有 $p$ 个预测变量组成的投影一起比较。若两边都只有一列，就回到样本相关系数平方的熟悉分布。

## 20.3　固定维数时的近似，以及它没说什么

**命题 20.4（固定维数的卡方极限）。** 若 $p,q$ 固定、$n\to\infty$、$H_0$ 成立，则 $-m\log\Lambda_{\mathrm{CCA}}\Rightarrow\chi^2_{pq}$。

**证明。** 在标准高斯坐标下，$S/m=Y^\mathsf TY/m\to I_q$ 依概率。另一方面，$A$ 始终具有同一个 $W_q(p,I_q)$ 分布，因此 $m C=(S/m)^{-1/2}A(S/m)^{-1/2}$ 的迹与 $\operatorname{tr}A$ 之差趋零，且 $C$ 的谱范数为 $O_{\mathbb P}(m^{-1})$。对有限个根使用 $-\log(1-u)=u+O(u^2)$ 在零附近的展开，得 $-m\log\Lambda_{\mathrm{CCA}}=\operatorname{tr}A+o_{\mathbb P}(1)$。$\operatorname{tr}A$ 是 $pq$ 个独立标准正态的平方和。这个推导不要求 $A$ 与 $S$ 独立，也不覆盖 $p,q$ 随 $n$ 比例增长的情形。

若只想在一条最相关的轴上找异常，单有 (20.3) 还不够，因为一个乘积不能恢复最大根。[下一章](21_real_jacobi_roots_and_largest_root_test.md)计算整个零谱的密度。关于双 Wishart 模型及高维最大根可参见 [Johnstone（2008）](https://arxiv.org/abs/0803.3408)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 取 $n=11,p=3,q=1$，均值未知。写出 $\lambda_1(C)$ 及化成的 $F$ 统计量的零分布。若均值原本已知为零，则相应自由度如何变化？

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 取 $n=8,p=4,q=5$，求 $q$ 维表示中根为一、为零及严格位于 $(0,1)$ 的个数，以及 $\Lambda_{\mathrm{CCA}}$ 的值。能否用 (20.3) 检验？

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 在 $H_0$ 下取 $m=12,p=3,q=2$。算出 (20.3) 的两组 Beta 参数和 $\mathbb E\Lambda_{\mathrm{CCA}}$；再交换 $p,q$，让新的 $q$ 维写法多出一个零根，核对均值没有变化。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 证明对 $X,Y$ 分别作可逆坐标变换时，$\Lambda_{\mathrm{CCA}}$ 不变。为什么这一结论不能用来证明非高斯数据也有同一个精确零分布？

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 在命题 20.4 的条件下，计算 $\operatorname{tr}(mC)$ 极限的均值和方差。若 $p+q>m$ 或维数随样本等比增长，分别指出证明中的哪一步需要改变。

</div>
