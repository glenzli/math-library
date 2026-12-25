# 第四百二十四章　有效电阻重要性采样与矩阵 Chernoff 估计：怎样同时为所有顶点向量保证谱稀疏化？

上一章把图的谱稀疏化转化为独立半正定矩阵样本的平均值是否接近恒等算子。每次有效电阻采样虽无偏且最大特征值受维数限制，但我们需要的是同一次抽样结果对全体方向的统一保证，不能分别对固定向量使用标量概率界再直接推广到无穷多个单位向量。本章利用迹指数控制极端特征值，证明适用于各向同性样本的矩阵 Chernoff 界，并据此导出 $O(n\log n/\varepsilon^2)$ 边数的谱稀疏化定理。

## 424.1 各向同性半正定样本

设 $X_1,\ldots,X_s$ 为独立随机实对称 $r$ 阶矩阵（$r\ge1$），满足

$$
 0\preceq X_j\preceq R I,\qquad
 \mathbb E X_j=I,\qquad
 R\ge1.
 \tag{424.1}
$$

这里只要求它们独立且满足共同的有界性和均值条件，不必是完全相同的分布。目标是控制样本均值 $s^{-1}\sum_jX_j$ 的最小与最大特征值，即何时有

$$
 (1-\varepsilon)I\preceq\frac1s\sum_{j=1}^sX_j
        \preceq(1+\varepsilon)I
 \qquad(0<\varepsilon<1).
$$

有效电阻采样中的归一化样本恰满足该条件，且 $R=r=n-1$。我们采用一个基础矩阵分析不等式作为前置工具：对于实对称矩阵 $A,B$，Golden–Thompson 迹不等式断言

$$
 \operatorname{tr}e^{A+B}\le\operatorname{tr}(e^A e^B).
 \tag{424.2}
$$

指数按谱分解定义。这是不交换矩阵的标准迹不等式，本章使用其已知形式，而不会错误地将矩阵恒等式写成 $e^{A+B}=e^Ae^B$；一般不交换矩阵并不满足后者。以下概率界的论证显式保留了迹与矩阵序条件。

## 424.2 单个样本的矩阵矩母函数

归一化 $Y_j=X_j/R$，则 $0\preceq Y_j\preceq I$，$\mathbb E Y_j=I/R$。由于实函数 $x\mapsto e^{\theta x}$ 对任意实数 $\theta$ 都凸，它在 $[0,1]$ 上不超过连接两端点的弦：

$$
 e^{\theta x}\le1+(e^\theta-1)x \qquad(0\le x\le1).
$$

对 $Y_j$ 作正交谱分解，逐个特征值应用标量不等式，得到矩阵序不等式

$$
 e^{\theta Y_j}\preceq I+(e^\theta-1)Y_j.
$$

再取期望，

$$
 \mathbb E e^{\theta Y_j}
 \preceq \left(1+\frac{e^\theta-1}{R}\right)I
 \preceq \exp\left(\frac{e^\theta-1}{R}\right) I.
 \tag{424.3}
$$

其中最后一步来自标量不等式 $1+a\le e^a$。包括 $\theta<0$ 时，$R\ge1$ 使中间标量为正，且上述谱函数弦界仍成立。不论矩阵样本怎样变化，其期望指数都被一个标量倍数的恒等矩阵控制，这是均值精确为 $I/R$ 的有利结构。

## 424.3 控制矩阵和的迹指数期望

记 $S_s=\sum_{j=1}^sY_j$，以及标量 $c_\theta=\exp((e^\theta-1)/R)$。对于前 $s-1$ 项固定，式 (424.2) 给出

$$
 \operatorname{tr}e^{\theta S_s}
 \le\operatorname{tr}\left(e^{\theta S_{s-1}}e^{\theta Y_s}\right).
$$

由于 $Y_s$ 与此前的矩阵独立，条件取期望后右侧为

$$
 \operatorname{tr}\left(e^{\theta S_{s-1}}\mathbb E e^{\theta Y_s}\right)
 \le c_\theta\,\operatorname{tr}e^{\theta S_{s-1}}.
$$

最后一步使用式 (424.3) 以及以下简单事实：对半正定 $P$ 与 $Q\preceq Q'$，有 $\operatorname{tr}(PQ)\le\operatorname{tr}(PQ')$，因为差值是 $\operatorname{tr}(P^{1/2}(Q'-Q)P^{1/2})\ge0$。这里 $e^{\theta S_{s-1}}$ 是正定矩阵。

再对前 $s-1$ 项取期望并迭代，直到空和 $S_0=0$，得到

$$
 \boxed{\mathbb E\operatorname{tr}e^{\theta S_s}
        \le r\exp\left(\frac{s}{R}(e^\theta-1)\right)
       \qquad(\theta\in\mathbb R).}
 \tag{424.4}
$$

这一步只利用 Golden–Thompson 处理最后一个矩阵，并在独立条件下每次将它的期望指数由一个标量恒等矩阵控制；没有假设 $Y_1,\ldots,Y_s$ 彼此可交换。标量常数 $r$ 来自空和的迹指数 $\operatorname{tr}I=r$，这也说明后续概率界中维数以 $\log r$ 的形式进入样本量。

## 424.4 极端特征值的矩阵 Chernoff 界

对任意 $\theta>0$，若 $\lambda_{\max}(S_s)\ge(1+\varepsilon)s/R$，则

$$
 \operatorname{tr}e^{\theta S_s}\ge
 \exp\left(\theta(1+\varepsilon)s/R\right).
$$

对非负的迹指数应用 Markov 不等式，结合式 (424.4) 得

$$
 \Pr\{\lambda_{\max}(S_s)\ge(1+\varepsilon)s/R\}
 \le r\exp\left(\frac{s}{R}
       [e^\theta-1-\theta(1+\varepsilon)]\right).
$$

取 $\theta=\log(1+\varepsilon)$，括号变成 $-\big((1+\varepsilon)\log(1+\varepsilon)-\varepsilon\big)$。函数

$$
 h_+(\varepsilon)=(1+\varepsilon)\log(1+\varepsilon)-\varepsilon
$$

满足 $h_+(0)=h_+'(0)=0$，且在 $[0,1]$ 上 $h_+''(\varepsilon)=1/(1+\varepsilon)\ge1/2$，两次积分得到 $h_+(\varepsilon)\ge\varepsilon^2/4$。故上尾概率至多 $r\exp(-s\varepsilon^2/(4R))$。

对于下尾，使用 $\theta>0$ 和迹 $\operatorname{tr}e^{-\theta S_s}$。若 $\lambda_{\min}(S_s)\le(1-\varepsilon)s/R$，则此迹至少为 $\exp(-\theta(1-\varepsilon)s/R)$。Markov 不等式与式 (424.4) 的负指数形式给出

$$
 \Pr\{\lambda_{\min}(S_s)\le(1-\varepsilon)s/R\}
 \le r\exp\left(\frac{s}{R}
       [e^{-\theta}-1+\theta(1-\varepsilon)]\right).
$$

取 $\theta=-\log(1-\varepsilon)>0$，括号变为 $-[\varepsilon+(1-\varepsilon)\log(1-\varepsilon)]$。对应函数 $h_-(\varepsilon)$ 在零处的值与一阶导数均为零，二阶导数 $1/(1-\varepsilon)\ge1$，所以 $h_-(\varepsilon)\ge\varepsilon^2/2$。下尾概率至多 $r\exp(-s\varepsilon^2/(2R))$。

最后，$s^{-1}\sum_jX_j=(R/s)S_s$。合并两尾并使用共同较保守的指数常数，得到

$$
 \boxed{
 \Pr\left\{\frac1s\sum_jX_j
 \notin[(1-\varepsilon)I,(1+\varepsilon)I]\right\}
 \le 2r\exp\left(-\frac{s\varepsilon^2}{4R}\right).
 }
 \tag{424.5}
$$

方括号表示 Loewner 序的矩阵区间，而不是逐条矩阵元素的数值区间。这一保证同时控制所有站在单位球面上的二次型方向。

## 424.5 谱稀疏化定理及样本量

回到第 423 章的加权连通无向图 $G$，顶点数 $n\ge2$，在 $U=\mathbf1^\perp$ 上的维数 $r=n-1$。对每条非自环正权边，设 $\ell_e=w_eR_e$，按 $p_e=\ell_e/r$ 独立抽取 $s$ 条边并重新赋权。由式 (423.11)，在 $U$ 上归一化样本满足式 (424.1)，其中 $R=r$。

**定理。** 给 $0<\varepsilon,\eta<1$，若

$$
 s\ge\frac{4(n-1)}{\varepsilon^2}
           \log\left(\frac{2(n-1)}{\eta}\right),
 \tag{424.6}
$$

则有效电阻重要性采样所得的加权子图以至少 $1-\eta$ 概率满足

$$
 (1-\varepsilon)L\preceq\widetilde L
                   \preceq(1+\varepsilon)L.
 \tag{424.7}
$$

所得图最多有 $s$ 条不同边，并保留原顶点集。

**证明。** 由式 (424.5)，取 $R=r=n-1$ 后，归一化矩阵

$$
 M=L^{-1/2}\widetilde LL^{-1/2}
$$

不满足 $(1-\varepsilon)I_U\preceq M\preceq(1+\varepsilon)I_U$ 的概率至多 $2(n-1)\exp(-s\varepsilon^2/[4(n-1)])\le\eta$。在成功事件上，对该不等式合同乘以 $L^{1/2}$，即得式 (424.7) 在 $U$ 上成立。由于原图与重新赋权图的 Laplacian 均消去常数向量，这也恰是全顶点空间上的不等式。

每次样本只保留并增加一条原边的权重，共 $s$ 次；若有重复，合并其权重可减少不同边数，故最多 $s$ 条不同边。证毕。

对于固定失败概率 $\eta$，样本量为 $O(n\log n/\varepsilon^2)$。这样当原图边数很大时，可用远少于原边数的重赋权子图同时近似全部二次型。若公式给出的 $s$ 超过原边数，直接保留原图当然已经是精确谱近似，不需要为了“稀疏化”而加入不必要的重复样本。

## 424.6 成功证书与算法代价的区别

定理使用的是准确的有效电阻杠杆分数，因此首先需要计算 $L^+b_e$ 或相应的线性方程组。若直接形成广义逆再求全部边端点电阻，预处理本身可能非常昂贵；本章的概率证明只给出样本数和边数的上界，不主张这一朴素实现已经是最佳求解器。实际使用近似有效电阻和快速 Laplacian 求解可以进一步降低开销，但必须核对相应采样分布仍能保证归一化样本的范数上界。

对于一份具体抽样结果，可以计算 $M=L^{-1/2}\widetilde LL^{-1/2}$ 在 $U$ 上的极端特征值，验证它们是否落在 $[1-\varepsilon,1+\varepsilon]$。若精确验证成功，就得到一份确定的谱近似证书；若失败，可重新抽样。概率定理描述的是随机构造的成功率，不等同于未验证的单次结果一定成功。

在保留边上的权重允许重新调整，是谱稀疏化结果的重要前提。例如均匀完全图可能只保留少部分原边，但这些边需承载较大的新权重，才能使每一个顶点向量的能量仍然近似原始全连接图。

## 习题

<div data-mb-exercise="ch424-ex01">

设 $r=1$，独立标量样本满足 $X_j\equiv1$（故可取 $R=1$）。计算样本平均，说明式 (424.5) 的概率上界是否必须总能达到。核对其协方差实际为零。

</div>

<div data-mb-exercise="ch424-ex02">

证明若 $P,Q$ 半正定，则 $\operatorname{tr}(PQ)\ge0$，从而说明第 424.3 节在不要求两个矩阵可交换时，仍可从 $\mathbb E e^{\theta Y_s}\preceq c_\theta I$ 推出相应的条件期望迹界。

</div>

<div data-mb-exercise="ch424-ex03">

给连通加权图 $n=101$ 个顶点，要求谱相对误差 $\varepsilon=1/4$、失败概率至多 $\eta=1/10$。由式 (424.6) 求一个充分的整数样本量，可保留自然对数和向上取整表示。

</div>

<div data-mb-exercise="ch424-ex04">

给 $K_4$，所有原始边权为一。有效电阻均匀采样时，若抽取六次且恰每条不同边各出场一次，求每条新边权、比较新旧 Laplacian。此抽样结果是否成功？若只抽到一条边六次呢？

</div>

<div data-mb-exercise="ch424-ex05">

设改用另一个正采样分布 $q_e$，它满足每条边 $q_e\ge p_e/C$，其中 $p_e=\ell_e/(n-1)$ 为有效电阻分布、$C\ge1$。证明使用权重 $w_e/(s q_e)$ 时归一化样本仍无偏，且范数上界可改用 $R=C(n-1)$；给出由式 (424.5) 导致的新的充分样本量。

</div>
