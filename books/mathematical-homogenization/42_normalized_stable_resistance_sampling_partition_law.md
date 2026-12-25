# 第四十二章　厚尾热阻集中在随机原子上，按其质量抽取的位置会怎样聚成一组组

第四十一章构造了稳定 Poisson 热阻测度，并将每一处热阻除以总热阻得到随机原子概率测度。这一章从另一个角度描述其权重：若按照各原子的相对质量独立抽取若干位置，有时多次抽取会落到同一个原子。我们精确算出所有这种分块出现的概率，并由此给出增加一次抽样时的条件规律。这个抽样只是研究随机测度质量结构的一种数学方法，不意味着热阻在一次抽样后实际发生变化。

## 42.1　由随机原子得到样本分块

固定 $0<\alpha<1$。沿用 (41.1)–(41.2)，Poisson 点的大小强度为
$$
 \nu(dr)=\alpha r^{-1-\alpha}dr,\quad r>0,\qquad
 Z=\sum_j J_j,\quad p_j=J_j/Z .
$$
其中 $0<Z<\infty$ 几乎必然，所有 $p_j>0$ 且和为一；总量的 Laplace 变换为
$$
 \mathbb E e^{-tZ}=e^{-c_\alpha t^\alpha},\qquad c_\alpha=\Gamma(1-\alpha).
 \tag{42.1}
$$
空间位置 $X_j$ 来自独立的均匀标记，几乎必然互不相同。令 $\mathcal P=\sum_j p_j\delta_{X_j}$。给定这份随机概率测度，独立取 $n$ 个样本 $Y_1,\dots,Y_n$；对标签集合 $\{1,\dots,n\}$，若两个样本位置相同便归入同一块。这定义了一个随机划分 $\mathfrak P_n$。它可交换：样本标签的任意置换不改变联合分布。

固定一个具体划分，其 $k$ 个非空块大小依次为 $n_1,\dots,n_k$（给块选任一固定顺序即可），$\sum_{\ell=1}^k n_\ell=n$。条件于 $\mathcal P$，这一**指定划分**的概率为
$$
 \sum_{j_1,\dots,j_k}^{\ne}\prod_{\ell=1}^k p_{j_\ell}^{n_\ell}.
 \tag{42.2}
$$
求和遍历有序互异的原子指标：同一块内所有标签必须命中同一位置，不同块必须命中不同位置。注意没有乘上多项式系数；如果问所有具有同一大小分布的划分的概率，就要另行计数标签划分数。

## 42.2　Poisson 多点求和恒等式

上一章在推导单原子幂和时使用了条件于有限强度带点数的 Poisson 求和。这里需要有序多点版本。

**引理 42.1（有序互异的多点指数和）。** 对正整数 $n_\ell$ 及 $t>0$，
$$
 \mathbb E\!\sum_{j_1,\dots,j_k}^{\ne}
 e^{-tZ}\prod_{\ell=1}^k J_{j_\ell}^{n_\ell}
 =e^{-c_\alpha t^\alpha}
            \prod_{\ell=1}^k\big[\alpha\Gamma(n_\ell-\alpha)t^{\alpha-n_\ell}\big].
 \tag{42.3}
$$

**证明。** 先只让被选的 $k$ 个点位于某个有限强度带 $[\varepsilon,M]$，总量 $Z$ 仍含所有点。记带内强度为 $\lambda$。条件于带内 $N$ 个点，它们的大小独立且服从 $\nu/\lambda$ 的限制，选取有序互异的 $k$ 点共有 $N(N-1)\cdots(N-k+1)$ 种。余下 $N-k$ 点都以指数因子 $e^{-tr}$ 积分。对 Poisson 概率求和，使用
$$
 (N)_k\mathbb P(N=m)\big|_{N=m}
       =\lambda^k\mathbb P(N=m-k)\quad(m\ge k)
$$
得到带内 Laplace 变换乘 $k$ 个所选点的原始强度积分；带外独立贡献再乘进去，得到全部 Laplace 变换。最后令有限带逐渐扩大到所有正大小，左侧的有序和及右侧的强度积分均非负单调增加。由 Tonelli 和 (42.1)，右侧成为
$$
 e^{-c_\alpha t^\alpha}\prod_{\ell=1}^k
              \int_0^\infty \alpha r^{n_\ell-1-\alpha}e^{-tr}dr.
$$
因每个 $n_\ell\ge1>\alpha$，Gamma 积分有限，并给 (42.3)。证毕。

这个公式没有假设归一化原子权重彼此独立。它先对未归一化的 Poisson 点求和，再由总量的指数因子引入共同归一化的影响。

## 42.3　精确的抽样划分概率及顺序预测

**定理 42.2（稳定原子划分概率）。** 对任意指定的非空块大小为 $n_1,\ldots,n_k$ 的划分，
$$
 p_\alpha(n_1,\dots,n_k)=
 \frac{\alpha^{k-1}\Gamma(k)}{\Gamma(n)}
       \prod_{\ell=1}^k\frac{\Gamma(n_\ell-\alpha)}{\Gamma(1-\alpha)}.
 \tag{42.4}
$$

**证明。** 对 (42.2) 取期望，利用 $p_j=J_j/Z$ 和正数恒等式
$Z^{-n}=\Gamma(n)^{-1}\int_0^\infty t^{n-1}e^{-tZ}dt$。交换非负积分，将 (42.3) 代入得
$$
 \frac{\alpha^k}{\Gamma(n)}\prod_\ell\Gamma(n_\ell-\alpha)
              \int_0^\infty t^{k\alpha-1}e^{-c_\alpha t^\alpha}dt .
$$
换元 $u=c_\alpha t^\alpha$，积分等于 $\Gamma(k)/(\alpha c_\alpha^k)$，得到 (42.4)。证毕。

该函数既对块的顺序对称，又确实是一个概率划分模型的指定划分概率，故称可交换划分概率函数。对于 $k=1$ 情形，所有样本落在同一原子的概率与 (41.6) 的 $q=n$ 完全一致。$n=1$ 时 (42.4) 等于一。

**推论 42.3（增加一个样本的条件分块律）。** 给定前 $n$ 个标签的实际划分，其块大小为 $n_1,\dots,n_k$，下一个标签进入已有块 $\ell$ 的条件概率为
$$
 \frac{n_\ell-\alpha}{n},\qquad
 \text{形成新块的条件概率为 }\frac{k\alpha}{n}.
 \tag{42.5}
$$

**证明。** 某个具体已有块的扩展概率由 $p_\alpha(n_1,\dots,n_\ell+1,\dots,n_k)$ 除以前一指定划分的概率给出。用 $\Gamma(x+1)=x\Gamma(x)$，各共同因子消去后为 $(n_\ell-\alpha)/n$。若下个标签单独成一新块，块数从 $k$ 变为 $k+1$、增加一个大小一的块，故比值为 $\alpha k/n$。所有结果非负，和为 $(n-k\alpha+k\alpha)/n=1$。证毕。

例如头两个标签落在同一块的概率为 $1-\alpha$，不同块概率为 $\alpha$。若已有两块均大小一，则下一个标签分别加入两个旧块的概率为 $(1-\alpha)/2$，新块概率为 $\alpha$；若前两标签已经落在同一块，则新块概率仅为 $\alpha/2$。这不是原子权重发生改变，而是已观测的分块结构提供了关于随机测度权重的信息。

## 42.4　能发现多少个不同热阻原子

记 $K_n$ 为 $n$ 个样本发现的不同原子数，$K_1=1$。

**推论 42.4（发现数的均值与大尺度）。**
$$
 \mathbb E K_n=\frac{\Gamma(n+\alpha)}
                       {\Gamma(1+\alpha)\Gamma(n)}
            \sim\frac{n^\alpha}{\Gamma(1+\alpha)} .
 \tag{42.6}
$$

**证明。** 由 (42.5)，给定当前划分，$K_{n+1}=K_n$ 或 $K_n+1$，第二种事件概率 $K_n\alpha/n$。故 $\mathbb E[K_{n+1}\mid\mathfrak P_n]=(1+\alpha/n)K_n$。取期望并迭代，从 $K_1=1$ 得
$$
 \mathbb E K_n=\prod_{j=1}^{n-1}(1+\alpha/j)
 =\frac{\Gamma(n+\alpha)}{\Gamma(1+\alpha)\Gamma(n)}.
$$
由固定参数的 Gamma 比值渐近（Stirling 公式直接给出）得后一结果。证毕。

它远小于 $n$ 的线性尺度，反映许多采样重复落在较大的原子上。还可求第二阶上升阶乘矩。令 $F_2(n)=\mathbb E[K_n(K_n+1)]$，当新块出现时 $K(K+1)$ 增加 $2(K+1)$；由条件概率得
$$
 F_2(n+1)=(1+2\alpha/n) F_2(n),\qquad F_2(1)=2 .
$$
所以
$$
 \mathbb E[K_n(K_n+1)]
   =\frac{2\Gamma(n+2\alpha)}
                  {\Gamma(1+2\alpha)\Gamma(n)} .
 \tag{42.7}
$$
由此得到 $\operatorname{Var}(K_n)=F_2(n)-\mathbb E K_n-(\mathbb E K_n)^2$，可见均值的幂律并不意味着发现数集中到某个确定值。更完整地描述各原子质量的随机排列，需下一章的按质量选择表示。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 求三个样本全部落在同一原子、恰有两个相同、三个互不相同的无条件概率，核对总和为一。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 给定五个样本的划分块大小为 $(3,2)$，求第六个样本落入第一块、第二块、新块的概率。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 计算四个样本形成两个大小均为二的块（不指定标签分配）的概率。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 证明 $n$ 个样本都落在互异原子的概率为 $\alpha^{n-1}$，并说明该结果与原子数量是否为有限相区别。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 计算 $K_3$ 的期望与方差，分别用 (42.6)–(42.7) 及练习42.1 的三种情况核对。

</div>
