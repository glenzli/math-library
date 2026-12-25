# 第一百一十六章 正交随机双点梯度与非凸驻点复杂度

上一章的单方向估计在高维空间的方差较大。本章用随机正交方向替换独立方向，建立显式方差、依赖误差下的下降证明，以及函数值评价预算。正交框架让同一批方向不重复探索同一维度。其理想梯度估计等于真梯度在随机子空间上的投影乘以维数比例，因此可以直接用投影的二阶矩分离几何方差和有限差分误差。

## 116.1 随机正交框架

设 $1\le k\le d$，取 Haar 均匀正交矩阵的前 $k$ 列 $u_1,\dots,u_k$，记 $P=\sum_{j=1}^ku_ju_j^T$。每列边缘分布均为球面均匀分布，但列之间并不独立。$P=P^T=P^2$ 且 $\mathbb E P=(k/d)I$。实际采样可以对独立标准高斯向量作 Gram–Schmidt 正交化；几乎必然不退化，旋转不变性确保所得框架具有所需分布。

理想梯度估计和有限差分估计分别定义为

$$
G_{0,k}=\frac dk Pg,\qquad
\widetilde G_{\delta,k}(x)=\frac dk\sum_{j=1}^k\widetilde D_\delta(x;u_j)u_j.
$$

当 $k=d$，理想估计确实逐样本等于 $g$。

**定理（理想方差与独立方向比较）。** 有

$$
\mathbb E G_{0,k}=g,\qquad
\mathbb E\|G_{0,k}\|^2=\frac dk\|g\|^2,\qquad
\mathbb E\|G_{0,k}-g\|^2=\left(\frac dk-1\right)\|g\|^2.
$$

**证明。** 均值由 $\mathbb E P$ 给出。利用 $P^TP=P$，

$$
\mathbb E\|G_{0,k}\|^2
=\left(\frac dk\right)^2g^T\mathbb E Pg
=\frac dk\|g\|^2.
$$

减去均值平方即得方差。若改用 $k$ 个独立球面方向，平均后的方差为 $(d-1)\|g\|^2/k$，正交批次减少了 $(k-1)\|g\|^2/k$。两种估计使用的理想方向导数次数相同。

## 116.2 相关误差与有限半径

继续使用前章 $L$、$\delta$、$\nu$、$e=L\delta/2+\nu/\delta$、$B=L\delta+\sqrt d\nu/\delta$ 的定义。其中 $L>0$，每次查询的误差绝对值不超过 $\nu$，允许同一批次误差任意相关。

**定理（正交双点估计界）。** 对固定 $x$，

$$
\|\mathbb E\widetilde G_{\delta,k}-g\|\le B,\qquad
\mathbb E\|\widetilde G_{\delta,k}\|^2\le
\frac{2d}{k}\|g\|^2+\frac{2d^2}{k}e^2.
$$

**证明。** 无噪声时由每一列均匀分布，估计均值仍是 $\nabla f_\delta$。设 $\eta_j$ 为第 $j$ 对查询的噪声差商，对于任意单位 $v$，

$$
\left|\frac dk\sum_j\mathbb E(\eta_j v^Tu_j)\right|
\le\frac dk\sum_j\frac{\nu}{\delta}\sqrt{\mathbb E(v^Tu_j)^2}
=\sqrt d\frac{\nu}{\delta}.
$$

再由球体平滑界得均值断言。写 $r_j=\widetilde D_\delta(x;u_j)-g^Tu_j$，则 $|r_j|\le e$，正交性给出逐样本恒等式

$$
\|\widetilde G_{\delta,k}-G_{0,k}\|^2
=\frac{d^2}{k^2}\sum_j r_j^2\le \frac{d^2}{k}e^2.
$$

将 $\widetilde G_{\delta,k}$ 分解为理想估计与误差，并使用前节二阶矩，得到所需不等式。误差的独立性或无偏性在证明中都不需要。

## 116.3 非凸下降

设 $f$ 全局具有 $L$-Lipschitz 梯度，且 $f_*= \inf_x f(x)>-\infty$。给定确定起点 $x_0$，每步独立于过去抽样一个新的随机正交框架，采用

$$
x_{i+1}=x_i-\alpha\widetilde G_{\delta,k}(x_i),\qquad
\alpha=\frac{k}{4Ld}.
$$

查询误差可适应历史及当前框架，但不能超过指定界。记条件期望 $\mathbb E_i$ 为给定当前迭代点及此前历史的期望。前节界在此条件期望下仍成立，因为新的框架条件分布不变。

**定理（平均梯度平方界）。** 对整数 $N\ge1$，记 $\Delta=f(x_0)-f_*$，则

$$
\frac1N\sum_{i=0}^{N-1}\mathbb E\|\nabla f(x_i)\|^2
\le \frac{2\Delta}{\alpha N}+2B^2+\frac d2 e^2.
$$

**证明。** 下降引理给出 $f(x_{i+1})\le f(x_i)-\alpha g_i^T\widetilde G_{\delta,k}+L\alpha^2\|\widetilde G_{\delta,k}\|^2/2$。由 $B\|g_i\|\le \|g_i\|^2/4+B^2$ 和二阶矩界，

$$
\begin{aligned}
\mathbb E_i f(x_{i+1})
&\le f(x_i)-\frac{3\alpha}{4}\|g_i\|^2+\alpha B^2
 +\frac{L\alpha^2d}{k}\|g_i\|^2+\frac{L\alpha^2d^2}{k}e^2\\
&= f(x_i)-\frac\alpha2\|g_i\|^2
+\alpha\left(B^2+\frac d4e^2\right).
\end{aligned}
$$

全局梯度 Lipschitz 还给出 $\|\nabla f(x)\|\le\|\nabla f(0)\|+L\|x\|$，所以结合二阶矩界可归纳证明每个 $x_i$ 有有限二阶矩；函数值绝对值至多二次增长，故期望均有定义。全期望后求和、用 $f(x_N)\ge f_*$ 并除以 $\alpha N/2$ 得结论。

## 116.4 精度选择与评价次数

欲使均匀随机选取的输出 $x_J$（独立的 $J\in\{0,\ldots,N-1\}$）满足 $\mathbb E\|\nabla f(x_J)\|^2\le\varepsilon^2$，一种保守而显式的选择为

$$
\delta=\frac{\varepsilon}{8L\sqrt d},\qquad
0\le \nu\le\frac{\varepsilon^2}{64Ld}.
$$

此时 $\nu/\delta\le\varepsilon/(8\sqrt d)$，故

$$
B\le \varepsilon/4,\qquad e\le 3\varepsilon/(16\sqrt d),\qquad
2B^2+\frac d2e^2\le (1/8+9/512)\varepsilon^2<\varepsilon^2/4.
$$

取 $N=\max\{1,\lceil4\Delta/(\alpha\varepsilon^2)\rceil\}$，平均梯度平方界便小于 $\varepsilon^2$。每步使用 $2k$ 次查询，总数不超过

$$
2k+32Ld\Delta/\varepsilon^2.
$$

因此在这个上界内，增大 $k$ 并不会降低主要的总查询数量级，却能减少顺序迭代次数，并降低理想方向噪声。若同批查询可并行，墙钟时间还取决于并行容量以及正交化开销。算法只查询函数值；上述梯度范数是分析目标，而非无需额外信息即可判断的停止依据。给定固定噪声界时，任意小的目标精度也未必能达到。

## 习题

<div data-mb-exercise="ch116-ex01">

证明由独立高斯列经 Gram–Schmidt 生成的正交框架具有左旋转不变性；给出 $\mathbb E P=(k/d)I$ 的另一证明。

</div>

<div data-mb-exercise="ch116-ex02">

对二维二次函数 $f(x)=\|x\|^2/2$，比较 $k=1$、$k=2$ 的理想估计方差、一步精确期望函数值及每步查询次数（统一用本章步长）。

</div>

<div data-mb-exercise="ch116-ex03">

设 $f=0$，每个方向噪声差商均为 $\nu/\delta$。计算正交框架估计的逐样本平方范数；此例是否需要各方向独立？

</div>

<div data-mb-exercise="ch116-ex04">

用本章二阶矩界，在一般步长 $\alpha>0$ 下推出一阶平均界，并找出保证梯度平方系数正的步长范围。

</div>

<div data-mb-exercise="ch116-ex05">

若希望输出以至少 $1-\rho$ 的概率满足 $\|\nabla f(x_J)\|\le\varepsilon$，其中 $0<\rho<1$，在本章结果下如何修改参数？写出评价次数及噪声上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
