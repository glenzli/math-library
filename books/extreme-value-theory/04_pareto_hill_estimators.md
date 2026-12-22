# 第四章　用排在最前面的样本估计尾巴有多厚

十年的观测里，排名第一的水位可能明显高于第二名。只盯着这两次，下一批数据到来时，得到的尾部估计会大幅变动。多用几名能够降低这种波动，却又会把离尾部很远的日子混进来。本章从精确的 Pareto 尾开始，算出用前 $k$ 名时误差有多大，再给出一个有二阶偏移的模型，说明即使前 $k$ 名越来越多，增长得太快也可能让偏差盖过随机误差。

## 4.1 把比值变成对数间距

设 $X_1,\ldots,X_n$ 是独立同分布的正样本，按从小到大排列为 $X_{(1)}\le\cdots\le X_{(n)}$。对整数 $1\le k<n$，以第 $k+1$ 大样本为随机门槛，定义 **Hill 估计量**
$$
H_{n,k}=\frac1k\sum_{j=1}^k\log\frac{X_{(n-j+1)}}{X_{(n-k)}}.
\tag{4.1}
$$
它无量纲：若整体换了计量单位，分子分母乘同一常数，估计不变。对精确 Pareto 模型，记尾指数 $\xi>0$：
$$
\mathbb P(X>x)=(x_0/x)^{1/\xi}\quad (x\ge x_0),\qquad x_0>0 .
$$
于是 $Z_i=\log(X_i/x_0)$ 服从率 $1/\xi$ 的指数分布。

**引理 4.1（指数顺序统计量的间距）。** 取 $Z_{(0)}=0$，$D_i=Z_{(i)}-Z_{(i-1)}$（$1\le i\le n$）。则各 $D_i$ 相互独立，$D_i$ 的率为 $(n-i+1)/\xi$。

**证明。** 连续独立样本的有序向量在 $0<z_1<\cdots<z_n$ 上的密度为 $n!\xi^{-n}\exp[-\sum_i z_i/\xi]$，因为 $n!$ 个不同排序有相同的无序密度。变到 $d_i=z_i-z_{i-1}>0$，线性变换的 Jacobian 绝对值为 $1$，且 $\sum_i z_i=\sum_{i=1}^n(n-i+1)d_i$。常数 $n!\xi^{-n}=\prod_i(n-i+1)/\xi$ 正好是各指数密度的常数组合，故密度逐项分解。

## 4.2 精确模型下，一个门槛给出一份精确置信区间

**定理 4.2（精确 Pareto 的有限样本律）。** 在上述精确 Pareto 模型中，对 $1\le k<n$，
$$
\frac{kH_{n,k}}{\xi}\sim\operatorname{Gamma}(k,1),\qquad
\mathbb E H_{n,k}=\xi,\qquad
\operatorname{Var}(H_{n,k})=\frac{\xi^2}{k}.
\tag{4.2}
$$
这里 Gamma 的参数是形状 $k$、率 $1$。而且 $H_{n,k}$ 与随机门槛 $X_{(n-k)}$ 独立。

**证明。** 将式（4.1）分子中的对数代换为 $Z$，求和时，间距 $D_i$（$i=n-k+1,\ldots,n$）恰出现 $n-i+1$ 次，所以
$$
k H_{n,k}=\sum_{i=n-k+1}^n(n-i+1)D_i.
$$
除以 $\xi$ 后，每项是独立的率一指数变量，由指数密度的卷积或 Laplace 变换可知其和为形状 $k$ 的 Gamma 变量。第一、二矩由求和得到。门槛仅由 $D_1,\ldots,D_{n-k}$ 决定，与右侧的间距独立。

令 $q_\gamma$ 为这个 Gamma 分布的 $\gamma$ 分位数。对 $0<\delta<1$，一个覆盖概率恰为 $1-\delta$ 的区间为
$$
\left[\frac{kH_{n,k}}{q_{1-\delta/2}},\
      \frac{kH_{n,k}}{q_{\delta/2}}\right].
\tag{4.3}
$$
理由是 $q_{\delta/2}\le kH_{n,k}/\xi\le q_{1-\delta/2}$，解出 $\xi$ 时分位数的位置要互换。这里的精确覆盖需要精确 Pareto 模型，且在抽样前固定 $k$。看完一组 Hill 值再挑 $k$，不能仍用同一条 Gamma 概率陈述。

**例 4.3（相同的前几名，画出来并不是独立的点）。** 固定 $n$，从最大的间距往回编号 $E_r=rD_{n-r+1}/\xi$，$1\le r<n$。它们是独立的率一指数变量，且 $H_{n,k}=\xi k^{-1}\sum_{r=1}^k E_r$。所以 $k\le\ell<n$ 时，$H_{n,k}$ 和 $H_{n,\ell}$ 的协方差是 $\xi^2/\ell$。用几乎相同样本段得到的两次估计很接近，并不等于做了两次彼此独立的试验。

## 4.3 尾部有二阶偏移时，为什么不能把 $k$ 加得太快

下一模型用尾分位坐标明确分开主项和偏移。令 $T$ 服从标准 Pareto，$\mathbb P(T>t)=1/t$（$t\ge1$），取
$$
X=U(T),\qquad U(t)=C t^{\xi}\exp(\eta t^{-\rho}),\qquad
C,\xi,\rho>0,\quad \eta\in\mathbb R,\quad \eta\rho<\xi .
\tag{4.4}
$$
最后一个不等式让 $\log U(t)$ 对 $\log t$ 的导数 $\xi-\eta\rho t^{-\rho}$ 严格为正；故排序保持。主项 $C t^\xi$ 对应精确 Pareto，指数因子趋于一，但统计误差的尺度也在变小。

**定理 4.4（一个可计算的二阶偏差）。** 设样本来自式（4.4），$k=k_n\to\infty$、$k/n\to0$。则 $H_{n,k}\to\xi$ 于概率。若还满足 $\sqrt k(k/n)^\rho\to\ell\in[0,\infty)$，则
$$
\sqrt k(H_{n,k}-\xi)\ \Rightarrow\
\mathcal N\left(-\eta\frac{\rho}{1+\rho}\ell,\,\xi^2\right).
\tag{4.5}
$$

**证明。** 写 $T_\star=T_{(n-k)}$。因为 $1/T_i$ 是独立均匀变量，$1/T_\star$ 是第 $k+1$ 小者。对任意 $\varepsilon\in(0,1)$，在两个刻度 $(1-\varepsilon)k/n$ 与 $(1+\varepsilon)k/n$ 分别数均匀点。二项计数的均值与 $k$ 各差 $\varepsilon k$，方差都至多是各自均值，故用 Chebyshev 不等式，两个刻度夹不住第 $k+1$ 小者的概率趋于零。这证明 $(k/n)T_\star\to1$ 于概率。

在对数 $T$ 的尺度，顶端 $k$ 个样本相对门槛的差，作为有序向量，和 $k$ 个率一指数样本的有序向量同分布，并与门槛独立。理由是引理 4.1：最后 $k$ 个间距的率依次为 $k,k-1,\ldots,1$，恰好是 $k$ 个新指数样本的间距率。记那些可用来计算分布的无序指数样本为 $E_1,\ldots,E_k$，于是式（4.4）给出如下联合构造下的表示：
$$
H_{n,k}=\xi A_k+\eta T_\star^{-\rho}(B_k-1),
\quad A_k=k^{-1}\sum_{j=1}^k E_j,\quad
B_k=k^{-1}\sum_{j=1}^k e^{-\rho E_j}.
$$
由大数定律，$A_k\to1$ 且 $B_k\to1/(1+\rho)$ 于概率；$T_\star^{-\rho}\to0$，因此相合。由中心极限定理 $\sqrt k(A_k-1)\Rightarrow\mathcal N(0,1)$。又
$\sqrt k T_\star^{-\rho}
 =\sqrt k(k/n)^\rho[(k/n)T_\star]^{-\rho}\to\ell$ 于概率。
将第二项与 $B_k-1$ 的极限相乘，应用 Slutsky 定理即得式（4.5）。

这里对偏差的定量结论来自显式模型（4.4），不能无条件推广到仅知尾形近似幂律的总体。$k$ 太小会保留较大的抽样波动；$k$ 太大可以降低波动，却没有自动消掉偏差。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 对样本 $(1,2,4,8,32)$ 求 $H_{5,2}$ 与 $H_{5,3}$，并说明所有数乘以 $100$ 后估计为何不变。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 对精确 Pareto 样本且 $k=2$，求 $\mathbb P(H_{n,2}>\xi)$。再写出置信系数 $1-\delta$ 的区间端点由哪两个方程求得，不需要把它们化为初等函数。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 有时用 $\alpha=1/\xi$ 作为幂指数。由 Gamma 密度证明 $1/H_{n,k}$ 的期望在 $k>1$ 时为 $\alpha k/(k-1)$，在 $k=1$ 时无穷。给出 $k>1$ 的无偏改法，并说明其方差何时有限。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 设 $1\le k\le\ell<n$，求精确 Pareto 模型中 $H_{n,k}$ 与 $H_{n,\ell}$ 的相关系数。计算 $k=20,\ell=25$ 的值并解释其含义。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 在式（4.4）中取 $\rho=1/2$、$\eta\ne0$。比较 $k=\lfloor n^{1/3}\rfloor,\ \lfloor c\sqrt n\rfloor,\ \lfloor n^{2/3}\rfloor$（$c>0$）三个规则在根号 $k$ 尺度下的行为。第三种情形可把定理证明里的等式再除以 $k/\sqrt n$，判断偏差的方向。

</div>
