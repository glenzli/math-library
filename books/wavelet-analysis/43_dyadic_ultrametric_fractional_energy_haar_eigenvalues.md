# 第四十三章　如果距离改由二分树决定，分数差分能量如何在 Haar 基上精确对角化

第十章讨论了实线上通常平移距离定义的分数 Sobolev 能量，并且证明 Haar 层权重只在半阶以下与它等价。第三十七至四十二章进一步研究了二分均值、Haar 系数、平方函数和变换。本章提出一个相关但不同的问题：如果用两个点首次属于同一二分格的长度来定义距离，而不直接用它们的欧氏距离，那么分数差分能量会怎样变化？我们将得到完整的 Haar 特征值公式，甚至无需借助通常 Sobolev 能量估计。这个结果还会成为下一章构造二分 Markov 半群的谱基础。

## 43.1　二分树给出的超度量

在概率空间 $[0,1)$ 上取 Lebesgue 测度，记第 $j$ 层二分区间集合为

$$
 \mathcal D_j=\{[k2^{-j},(k+1)2^{-j}):0\le k<2^j\},
         \quad j=0,1,\ldots .
$$

每一点在每层属于唯一半开区间。若 $x\ne y$，定义 $\delta_d(x,y)$ 为包含两点的最小二分区间的长度；令 $\delta_d(x,x)=0$。两点总同属根区间 $[0,1)$，而当区间长度小于 $|x-y|$ 时不可能同属一个区间，所以该最小区间存在。

此距离满足更强的三角不等式

$$
 \delta_d(x,z)\le
        \max\{\delta_d(x,y),\delta_d(y,z)\}.
 \tag{43.1}
$$

因为包含 $x,y$ 的最小区间与包含 $y,z$ 的最小区间相交，而任意两个相交的二分区间必嵌套。较大的一个同时包含 $x,y,z$；其长度恰为右侧最大值。故 $\delta_d$ 是超度量（即满足 (43.1) 的度量函数）。它随二分网格而定，并且 $\delta_d(x,y)\ge|x-y|$；靠近某个粗层网格边界的两个点，虽然欧氏距离极小，也可能具有很大的二分距离。

给定 $s>0$，定义二分分数能量

$$
 \mathcal E_s(f)=\frac12\int_0^1\int_0^1
       \frac{|f(x)-f(y)|^2}{\delta_d(x,y)^{1+2s}}\,dx\,dy
             \qquad (f\in L^2[0,1)).
 \tag{43.2}
$$

对角线零测，积分中可约定该处被积函数为零。能量允许为 $+\infty$，且只依赖 $f$ 的几乎处处等价类。这里 $s$ 并没有预先限制在 $1/2$ 以下，因为距离和第十章实线平移距离不同。

## 43.2　有限截断核及其 Haar 特征向量

记欧氏 $L^2$ 归一化 Haar 函数

$$
 h_I=|I|^{-1/2}(\mathbf1_{I^-}-\mathbf1_{I^+}),
   \quad I\in\mathcal D_j .
$$

其中 $I^-,I^+$ 分别为 $I$ 的左、右子区间。所有 $h_I$ 连同根区间的常数函数一形成标准正交基。令 $\beta=2^{2s}>1$。为了避免直接处理可能无穷的积分算子，先对整数 $N\ge0$ 截断核，

$$
 K_{s,N}(x,y)=
  \mathbf1_{\{x\ne y,\ \delta_d(x,y)\ge2^{-N}\}}
                \delta_d(x,y)^{-1-2s},
 \quad L_{s,N}f(x)=\int_0^1 [f(x)-f(y)]K_{s,N}(x,y)\,dy .
$$

该核在有限概率空间上有界且对称。因此 $L_{s,N}$ 是有界自伴算子，由交换积分有

$$
 \langle f,L_{s,N}f\rangle
       =\frac12\int\!\!\int |f(x)-f(y)|^2K_{s,N}(x,y)\,dx\,dy.
 \tag{43.3}
$$

对复值函数也成立：交换 $x,y$ 后将两项平均，分子成为 $|f(x)-f(y)|^2$。现在计算 Haar 函数在这个算子下的谱。

**定理 43.1（有限截断的 Haar 特征值）。** 对 $I\in\mathcal D_j$，$L_{s,N}h_I=\lambda_{j,N}h_I$，其中

$$
 \lambda_{j,N}=
 \begin{cases}
 \beta^j+\dfrac12\displaystyle\sum_{k=0}^{j-1}\beta^k,
                                  &j\le N,\\[4pt]
 \dfrac12\displaystyle\sum_{k=0}^N\beta^k,&j>N.
 \end{cases}
 \tag{43.4}
$$

而常数函数特征值为零。空和约定为零。

**证明。** 首先若 $x\notin I$，则当 $y\in I$ 时 $\delta_d(x,y)$ 不依赖 $y$ 在 $I$ 内的位置。事实上最小共同格必须包含整个 $I$，取其祖先链上首次包含 $x$ 的区间即可；因此截断核也不依赖 $y$。又 $\int_I h_I(y)dy=0$，所以 $L_{s,N}h_I(x)=0$。

设 $x\in I$。当 $y$ 属于 $I$ 内与 $x$ 同一个子区间时，Haar 函数值相同，不贡献；当 $y$ 属于相反子区间时，差值恰为 $2h_I(x)$，距离为 $|I|=2^{-j}$，集合长度 $|I|/2$。若 $j\le N$，这部分积分贡献

$$
 2h_I(x)\cdot\frac{|I|}{2}\cdot|I|^{-1-2s}
                                      =\beta^j h_I(x);
$$

若 $j>N$，该距离被截断，不贡献。

当 $y\notin I$，其取值为零。对每个 $0\le k<j$，在 $I$ 的第 $k$ 层祖先中，与 $I$ 所在子区间相反的半区间长度为 $2^{-k-1}$；该集合中的点与 $x$ 的最小共同格就是第 $k$ 层祖先。因此若 $k\le N$，该区域对积分的贡献为

$$
 h_I(x)2^{-k-1}(2^{-k})^{-1-2s}
                               =\tfrac12\beta^k h_I(x).
$$

所有外部区域恰由这些祖先的相反半区间分划组成。把被保留的项相加即得 (43.4) 两个分支。常数函数的所有差值为零，故特征值零。证毕。

这里每个尺度的特征值被分为本格内部的对半差分和全部粗尺度外部差分；这两类贡献都不能从只计算同一格内的局部能量直接得到。

## 43.3　去掉截断后的精确能量公式

对 $f\in L^2$，设 $\bar f=\int_0^1 f$，Haar 系数 $a_I=\langle h_I,f\rangle$（复值情形取通常复 Hilbert 内积，对绝对值平方没有约定差异）。将 $f$ 按基展开并用自伴谱对角化，对有限 $N$ 有

$$
 \langle f,L_{s,N}f\rangle
     =\sum_{j\ge0}\lambda_{j,N}
                         \sum_{I\in\mathcal D_j}|a_I|^2 .
$$

因为 $L_{s,N}$ 有界，公式可先对有限展开证明再取 $L^2$ 极限。对固定 $j$，各 $\lambda_{j,N}$ 随 $N$ 增大不减，且在 $N\ge j$ 后稳定为

$$
 \lambda_j=\beta^j+\frac12\sum_{k=0}^{j-1}\beta^k
         =\beta^j+\frac{\beta^j-1}{2(\beta-1)}.
 \tag{43.5}
$$

下面取截断极限。

**定理 43.2（二分分数能量的完整谱表示）。** 对任意 $f\in L^2[0,1)$、$s>0$，允许两边为无穷，

$$
 \mathcal E_s(f)
   =\sum_{j=0}^\infty\lambda_j
                       \sum_{I\in\mathcal D_j}|a_I|^2 .
 \tag{43.6}
$$

**证明。** 非负积分核 $K_{s,N}$ 逐点不减趋于 (43.2) 的核（对角线已约定为零），且 (43.4) 的特征值逐个不减至 (43.5)。在式 (43.3) 和其 Haar 系数表示的两边分别使用单调收敛定理（右侧使用计数测度），得到 (43.6)。证毕。

特别若记层细节 $d_j=\sum_{I\in\mathcal D_j}a_I h_I$，由正交性和 (43.5)，

$$
 \sum_{j\ge0}\beta^j\|d_j\|_2^2
 \le\mathcal E_s(f)\le
    \left(1+\frac1{2(\beta-1)}\right)
                           \sum_{j\ge0}\beta^j\|d_j\|_2^2.
 \tag{43.7}
$$

所以二分能量与按 Haar 层加权的平方和在任意正阶 $s$ 都等价，不只半阶以下。这个结论精确属于 $\delta_d$ 定义的几何；并不声称第十章的真实欧氏分数 Sobolev 范数在任意 $s$ 下也可由同一个 Haar 权重刻画。

## 43.4　闭二次型、自伴算子及谱隙

由 (43.6) 可以将有限能量空间配备范数

$$
 \|f\|_{\mathcal V_s}^2=\|f\|_2^2+\mathcal E_s(f)
     =|\bar f|^2+\sum_{j,I}(1+\lambda_j)|a_I|^2 .
$$

右侧是加正权的平方可和序列范数，故空间完备，$\mathcal E_s$ 是稠密定义的闭非负二次型，有限 Haar 展开稠密（对于该范数可直接用系数尾和截断）。与之相应的对角算子 $L_s$ 可直接定义为

$$
 \begin{aligned}
 \operatorname{dom}L_s
   &=\{f\in L^2:\sum_{j,I}\lambda_j^2|a_I|^2<\infty\},\\
 L_s f&=\sum_{j,I}\lambda_j a_I h_I .
 \end{aligned}
 \tag{43.8}
$$

常数分量映到零。此算子自伴且非负：在正交基坐标中它是实非负对角乘法；对伴随定义分别测试各基向量，可知其伴随必须乘相同系数，且结果属于平方可和序列恰要求相同的平方加权条件。对 $f\in\operatorname{dom}L_s$ 有 $\langle f,L_s f\rangle=\mathcal E_s(f)$，而闭二次型由更宽的平方根定义域 $\sum\lambda_j|a_I|^2<\infty$ 给出。应区分算子定义域与二次型定义域。

由 (43.5)，$\lambda_0=1$ 且 $\lambda_j$ 随 $j$ 严格增加。因此正交于常数的第一特征值为一，得到锐 Poincaré 不等式

$$
 \|f-\bar f\|_2^2\le \mathcal E_s(f),
 \tag{43.9}
$$

在 $f$ 为常数加根 Haar 函数倍数时取等。特别整个谱隙的常数与 $s$ 无关，而细尺度的特征值增长依赖 $s$。下一章将直接在这些特征值上指数化，构造具有正核的动力学演化。

**小结。** 二分超度量按最小共同祖先长度衡量两点距离。有限截断差分核可在 Haar 基上精确对角化，去掉截断后用单调收敛得到全谱能量公式。由这些显式特征值，可以无需额外正则性假设地构造闭型及非负自伴算子，并得到最优谱隙。

## 习题

<div data-mb-exercise="ch43-ex01">

取 $s=1/2$，即 $\beta=2$。计算 $\lambda_0,\lambda_1,\lambda_2,\lambda_3$，并写出 $\lambda_j$ 的化简式。

</div>

<div data-mb-exercise="ch43-ex02">

仍取 $\beta=2$，对截断 $N=1$ 求 $\lambda_{0,1},\lambda_{1,1},\lambda_{2,1},\lambda_{3,1}$。解释为什么高层特征值可以小于上一层。

</div>

<div data-mb-exercise="ch43-ex03">

令 $f=\mathbf1_{[0,1/2)}$。直接利用 (43.2) 计算 $\mathcal E_s(f)$，并用 Haar 系数核查。结果为何不依赖 $s$？

</div>

<div data-mb-exercise="ch43-ex04">

对每个 $j$ 选一个 $I_j\in\mathcal D_j$，令 $f=\sum_{j\ge0}\beta^{-j}h_{I_j}$。证明此级数在 $L^2$ 收敛，且 $\mathcal E_s(f)<\infty$，但 $f\notin\operatorname{dom}L_s$。

</div>

<div data-mb-exercise="ch43-ex05">

证明定理43.2 的不等式 (43.9) 的等号条件正是 $f$ 属于常数函数和根 Haar 函数张成的空间。

</div>
