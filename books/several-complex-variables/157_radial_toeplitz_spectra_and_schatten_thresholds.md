# 第一百五十七章　径向 Toeplitz 谱与 Schatten 类临界指数

正 Toeplitz 算子的有界、紧性和迹类判据都可以由测度质量表达。对球上径向测度，可以更进一步：单项式构成精确的特征基，特征值只依赖总次数，计算问题变成一维矩问题。由此同时得到全部 Schatten 类的权重临界指数，而非仅迹类或紧性。计算的关键是把不同单项式的球面积分与同一个径向积分分开，再把相同次数的重数计入谱求和；否则只计算一条单项式序列可能得到错误的临界指数。

## 157.1　径向测度的单项式对角化

沿用 $\mathbb B^n$ 上 $A^2_\alpha$（$\alpha>-1$）。称正 Borel 测度 $\mu$ 为径向的，若在所有酉变换下不变。令 $\rho$ 为其在 $t=|z|^2\in[0,1)$ 上的推前测度，$\sigma$ 为单位球面的酉不变概率测度。对任意非负可测函数 $\varphi$，
$$
             \int_{\mathbb B^n}\varphi(z)d\mu(z)
                =\int_{[0,1)}\int_{S^{2n-1}}\varphi(\sqrt t\,\xi)
                                                       d\sigma(\xi)\,d\rho(t).
\tag{157.1}
$$
理由是先在紧酉群上按 Haar 概率测度取平均，不变性与 Tonelli 允许交换，再利用酉群在每个固定半径球面上的传递性及唯一不变概率测度；$t=0$ 时不管 $\xi$ 如何都取同一点，允许原点质量。

对单项式 $z^\nu,z^\gamma$，若 $\nu\ne\gamma$，总有某个坐标指数不同，转动该坐标会使 $\int z^\nu\overline{z^\gamma}d\mu$ 乘一个不为 $1$ 的相位，所以此积分为零（假设其有限，例如 $\mu$ 是 Carleson 测度）。因此 (156.2) 的矩阵在 Bergman 归一化单项式基中对角。设 $k=|\nu|$，定义 $b_\nu=\int|\xi^\nu|^2d\sigma(\xi)>0$。从 (157.1)，
$$
                 \int|z^\nu|^2d\mu=b_\nu\int_{[0,1)}t^k\,d\rho(t).
$$
原 Bergman 测度 $dV_\alpha$ 的径向推前为
$$
                         d\rho_\alpha(t)=
                           \frac{\pi^n}{\Gamma(n)}
                                 t^{n-1}(1-t)^\alpha\,dt ,
$$
由实 $2n$ 维球面的面积 $2\pi^n/\Gamma(n)$ 和换元 $t=r^2$ 得到。因此单项式范数平方为 $b_\nu \pi^n B(k+n,\alpha+1)/\Gamma(n)$，其中 $B(x,y)=\int_0^1t^{x-1}(1-t)^{y-1}dt$。两者的比值消去了 $b_\nu$，故
$$
                   \lambda_k=
                        \frac{\Gamma(n)}{\pi^n}
                         \frac{\int_{[0,1)} t^k\,d\rho(t)}
                                                   {B(k+n,\alpha+1)} .
\tag{157.2}
$$
所以 $T_\mu$ 在所有总次数 $k$ 的单项式上有同一个特征值 $\lambda_k\ge0$。对应重数为
$$
                             N_k=\binom{n+k-1}{n-1},
\tag{157.3}
$$
即将 $k$ 分配给 $n$ 个非负整数的数量（星隔计数）。如果不同次数碰巧有相等特征值，真正特征空间是相应次数空间的直和；(157.3) 表示每个次数贡献的重数。

## 157.2　矩判据与 Schatten 范数

对径向局部有限正测度，如果右侧 (157.2) 的所有 $\lambda_k$ 有限且 $\sup_k\lambda_k<\infty$，则 $\mu$ 自动为 Carleson 测度。事实上全纯函数 $f=\sum_\nu a_\nu z^\nu$ 的球面级数在任一半径小于 $1$ 的球面上一致绝对收敛，角向正交给球面 $|f|^2$ 平均值为各次数/单项式的平方和。再按 (157.1) 积分，Tonelli 给
$$
                           \int|f|^2d\mu
                                     =\sum_\nu \lambda_{|\nu|}
                                                |a_\nu|^2\|z^\nu\|_\alpha^2
                                     \le(\sup_k\lambda_k)\|f\|_\alpha^2 .
$$
反向若 Carleson 有界，则在归一化单项式上测试得到 $\sup_k\lambda_k<\infty$。因而径向 Toeplitz 算子的有界性完全由矩序列决定，范数恰为 $\sup_k\lambda_k$。在此有界情况下，紧性当且仅当 $\lambda_k\to0$：若趋零，截断到总次数至多 $K$ 的有限维空间 gives 一个有限秩算子，余项范数为 $\sup_{k>K}\lambda_k\to0$；反向若不趋零，从相应次数各取一个单位单项式，所得正交序列弱趋零而算子像范数保持正下界，违背紧性。

对任意 $s>0$，Schatten 类 $\mathcal S_s$ 是紧算子中奇异值序列满足 $\sum_j s_j(T)^s<\infty$ 的那些算子（当 $s<1$ 时相应量并非通常范数，但求和判据仍适用）。因为 $T_\mu$ 非负自伴随，奇异值正是其非负特征值，按重数计。故对径向测度
$$
                            T_\mu\in\mathcal S_s
                         \quad\Longleftrightarrow\quad
                               \sum_{k\ge0}N_k\lambda_k^s<\infty .
\tag{157.4}
$$
这一判据本身保证 $\lambda_k\to0$ 及有界性，因为 $N_k\ge1$，所以不需另加紧性假设。$s=1$ 为迹类，$s=2$ 为 Hilbert–Schmidt 类。

## 157.3　幂权测度的精确特征值与临界指数

特别取 $\mu=dV_\beta=(1-|z|^2)^\beta dV$，$\beta>-1$。将 $\rho_\beta$ 代入 (157.2) 给
$$
                   \lambda_k=\frac{B(k+n,\beta+1)}{B(k+n,\alpha+1)}
                       =\frac{\Gamma(\beta+1)}{\Gamma(\alpha+1)}
                          \frac{\Gamma(k+n+\alpha+1)}
                               {\Gamma(k+n+\beta+1)} .
\tag{157.5}
$$
对于固定实数参数 $a,b$，Gamma 函数的标准 Stirling 渐近式给 $\Gamma(k+a)/\Gamma(k+b)\sim k^{a-b}$ 当 $k\to\infty$（将两个 Stirling 公式相除，或在对数表达中展开 $\log(k+a)=\log k+O(k^{-1})$ 得到）。因此
$$
                              \lambda_k\sim
                         \frac{\Gamma(\beta+1)}{\Gamma(\alpha+1)}
                                       k^{-(\beta-\alpha)} .
\tag{157.6}
$$
这立即核对了前章 Carleson 条件：$\beta<\alpha$ 时序列无界（故没有有界 Toeplitz 算子），$\beta=\alpha$ 时所有特征值精确为 $1$（恒等算子），$\beta>\alpha$ 时特征值趋零（紧算子）。

进一步 $N_k\sim k^{n-1}/(n-1)!$，所以 (157.4) 的一般项与 $k^{n-1-s(\beta-\alpha)}$ 可比。由 $p$ 级数判据，得到准确临界条件
$$
                          \boxed{T_{dV_\beta}\in\mathcal S_s
                                  \quad\Longleftrightarrow\quad
                                      s(\beta-\alpha)>n .}
\tag{157.7}
$$
在等号临界 $s(\beta-\alpha)=n$ 时，对应调和级数，仍然发散，因此严格大于号不可改为大于等于。特别地，迹类要求 $\beta-\alpha>n$，Hilbert–Schmidt 类要求 $\beta-\alpha>n/2$。紧性只要求 $\beta-\alpha>0$，于是可取任意非常小的正权重差来产生紧而非指定 Schatten 类的算子。

同一迹类条件还可从第 156.3 节直接检查：$K_\alpha(z,z)\asymp\delta(z)^{-p}$，故积分相当于 $\int_{\mathbb B^n}\delta(z)^{\beta-p}dV(z)$，在边界附近等价于一维 $\int_0^1 (1-t)^{\beta-p}\,dt$，有限恰要求 $\beta-p>-1$，即 $\beta-\alpha>n$。

## 157.4　迹的闭式计算及球面测度例子

当 $\beta-\alpha>n$ 时，可由对角核精确积分比对特征值求和。由 (154.2) 与径向体积，
$$
\begin{aligned}
 \operatorname{Tr}T_{dV_\beta}
   &=\frac{\Gamma(p)}{\pi^n\Gamma(\alpha+1)}
                          \frac{\pi^n}{\Gamma(n)}
                            B(n,\beta-p+1)\\
   &=\frac{\Gamma(n+\alpha+1)\Gamma(\beta-\alpha-n)}
                            {\Gamma(\alpha+1)\Gamma(\beta-\alpha)}.
\end{aligned}
\tag{157.8}
$$
这体现径向谱的无限求和与再生核积分的一致性。比如 $n=1,\alpha=0,\beta=2$，$(157.5)$ 给 $\lambda_k=2/((k+2)(k+3))$，每次数重数为一，逐项拆分为 $2(1/(k+2)-1/(k+3))$，总和为 $1$，与 (157.8) 一致。

另取固定 $0<R<1$ 的 Euclidean 小球面上的归一化概率测度，其径向推前是位于 $R^2$ 的点质量。由 (157.2)，
$$
               \lambda_k=\frac{\Gamma(n)}{\pi^n}
                                    \frac{R^{2k}}{B(k+n,\alpha+1)} .
$$
由于 $B(k+n,\alpha+1)\asymp k^{-(\alpha+1)}$，特征值具有指数衰减 $R^{2k}$ 乘多项式因子，因此属于每个 $\mathcal S_s$（$s>0$）。这和其支撑紧、自同构边界小球质量消失相符，并给出更强的谱衰减。支撑在球内的正测度若不径向，则紧性仍由前章处理，但不能直接使用本章的对角特征值公式。

## 习题

<div data-mb-exercise="ch157-ex01">

**练习 157.1。** 对径向测度证明不同多重指标的单项式正交，并从球面分解写出同一总次数的特征值公式 (157.2)。

</div>

<div data-mb-exercise="ch157-ex02">

**练习 157.2。** 当 $n=2,\alpha=0,\beta=2$ 时，计算 $\lambda_k$ 的有理式、重数，并判定有界性、紧性、迹类与 Hilbert–Schmidt 类。

</div>

<div data-mb-exercise="ch157-ex03">

**练习 157.3。** 对 $n=3,\alpha=1,\beta=2$，根据 (157.7) 判断哪些 $s>0$ 使得算子属于 $\mathcal S_s$，特别讨论 $s=3$ 的临界情况。

</div>

<div data-mb-exercise="ch157-ex04">

**练习 157.4。** 当 $n=1,\alpha=1,\beta=3$，用 (157.5) 算出 $\lambda_k$ 并直接级数求迹，再核对 (157.8)。

</div>

<div data-mb-exercise="ch157-ex05">

**练习 157.5。** 对 $\rho=\delta_0$（原点单位点质量）分别求 $k=0$ 和 $k>0$ 的特征值，说明算子秩，并用第 156 章的核对角公式独立核对迹。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十七章)
