# 用平方根给概率变化量长度

给一枚硬币的正面概率加上 $0.01$，从 $0.49$ 到 $0.50$ 和从 $0.01$ 到 $0.02$，在通常数轴上走过一样远。但第二种改变使一个原本很少出现的结果变成原先的两倍。要让几何测量反映概率模型自身的变化，可以用对数概率的变化来加权。对有限分布，这个度量沿平方根坐标会变成球面的通常度量。

## 从对数概率得到内积

固定整数 $m\ge2$，记完全支持在 $\{1,\ldots,m\}$ 上的概率向量空间为

$$
 \Delta^\circ_{m-1}=\{p\in\mathbb R^m:p_i>0,\ \sum_{i=1}^m p_i=1\}.
$$

它是一个仿射超平面中的开集，切向量为 $u\in\mathbb R^m$ 且 $\sum_i u_i=0$。沿一条在 $p$ 处速度为 $u$ 的曲线，第 $i$ 个结果的对数概率变化为 $u_i/p_i$。它的均值是 $\sum_i p_i(u_i/p_i)=0$。用原概率对这组变化求协方差，就得到下面的内积。

**定义 1.1（Fisher 度量）。** 在 $p$ 处，对两个切向量 $u,v$ 规定

$$
 g_p(u,v)=\sum_{i=1}^m\frac{u_i v_i}{p_i}.
$$

各分母正，所以对任意非零切向量 $u$，$g_p(u,u)>0$。这些内积的系数随 $p$ 光滑，因此给出黎曼度量。若用局部参数 $\theta=(\theta^1,\ldots,\theta^d)$ 描述一个光滑分布族 $p(\theta)$，其诱导度量矩阵为

$$
 g_{ab}(\theta)=\sum_{i=1}^m
  p_i(\theta)\,\partial_a\log p_i(\theta)\,\partial_b\log p_i(\theta).
$$

这是把参数方向经微分送到各概率坐标，再代入 $g_p$ 所得，所以换参数按通常的双线性形式变换。若 $Dp(\theta)$ 在某点有非零核，则某些参数方向并不改变分布，矩阵在那些方向上会退化。

对 Bernoulli 分布 $p,1-p$，$0<p<1$，沿概率方向的速度为 $(dp,-dp)$，因此度量写成 $dp^2/(p(1-p))$。固定很小的概率增量，在 $p$ 较靠近零时可以给出更大的局部长度。

## 平方根映射把单纯形送到球面

**命题 1.2（平方根等距）。** 映射

$$
 \Phi(p)=(2\sqrt{p_1},\ldots,2\sqrt{p_m})
$$

把 $\Delta^\circ_{m-1}$ 微分同胚到半径为 $2$ 的球面中所有分量为正的部分，并把 Fisher 度量送到球面由欧氏内积诱导的度量。

**证明。** 因为 $\sum_i p_i=1$，所以 $\|\Phi(p)\|^2=4$，且每项正。给定这样一个球面点 $x$，$p_i=x_i^2/4$ 恰为反解。两方向都光滑。微分把 $u$ 送到 $(u_i/\sqrt{p_i})_i$，所以两切向量的欧氏内积是 $\sum_i u_i v_i/p_i$。又 $\sum_i u_i=0$ 确保像切向量与 $\Phi(p)$ 正交，所以该内积正是球面切空间的内积。$\square$

**定理 1.3（有限分布的 Fisher–Rao 距离）。** 以分段光滑曲线长度的下确界定义单纯形的内在距离。对 $p,q\in\Delta^\circ_{m-1}$，有

$$
 d_F(p,q)=2\arccos\!\left(\sum_{i=1}^m\sqrt{p_iq_i}\right).
$$

**证明。** 令 $P=(\sqrt{p_i})_i$、$Q=(\sqrt{q_i})_i$，它们为单位向量。若 $p=q$，常路径给结论。否则其夹角 $\alpha=\arccos(P\cdot Q)$ 属于 $(0,\pi/2)$，因为所有分量为正且两个向量不同。

取任一从 $P$ 到 $Q$ 的分段光滑单位球面路径 $x(t)$。设 $a(t)=P\cdot x(t)$。由于 $x'(t)$ 垂直于 $x(t)$，可写
$a'(t)=(P-a(t)x(t))\cdot x'(t)$，从而 $|a'(t)|\le\sqrt{1-a(t)^2}\|x'(t)\|$。为处理端点 $a=1$，取 $0<\varepsilon<1$，对 $\arccos((1-\varepsilon)a(t))$ 求导。导数的绝对值不超过

$$
 \frac{(1-\varepsilon)\sqrt{1-a(t)^2}}
 {\sqrt{1-(1-\varepsilon)^2a(t)^2}}\,\|x'(t)\|
 \le\|x'(t)\|.
$$

分段积分后令 $\varepsilon\to0$，得到夹角 $\alpha$ 不超过任意这种路径的长度。

相反，令 $V=(Q-\cos\alpha\,P)/\sin\alpha$，则 $P,V$ 正交且为单位向量。路径 $x(t)=\cos(t\alpha)P+\sin(t\alpha)V$（$0\le t\le1$）以恒定速度 $\alpha$ 连接 $P$ 和 $Q$。由正弦差角公式，它也可写成

$$
 x(t)=\frac{\sin((1-t)\alpha)}{\sin\alpha}\,P
       +\frac{\sin(t\alpha)}{\sin\alpha}\,Q .
$$

系数非负且不同时为零，故路径的每个分量都正。于是最短球面弧确实留在对应的球面部分。由命题 1.2，Fisher 长度等于半径为 $2$ 的球面长度，因而为单位球面长度的两倍。上下界相同，得到所求。$\square$

平方根的尺度决定了式中的因子 $2$。若用普通单位球面而保留定义 1.1，就仍需把球面长度乘以二。边界上的零概率不在本章的流形内，因为定义 1.1 的分母在那里失去意义。

**延伸阅读。** Nielsen 的讲义在有限概率单纯形上用同一平方根模型计算 Rao 距离。本章给出内积变换和最短弧保持正分量的证明。[Nielsen，*Information Geometry: An Introduction for Machine Learning*，第 12 页](https://franknielsen.github.io/SlidesVideo/InvitationIG4ML-NeuripsMeetupJapan-14DEC2021.pdf#page=12)

## 练习

<div data-mb-exercise="fgm01-simplex-matrix">

**1.1。** 对三结果分布 $(a,b,c)$，令 $c=1-a-b$，用 $(a,b)$ 为局部坐标。求 Fisher 矩阵并证明其行列式为 $1/(abc)$。

</div>

<div data-mb-exercise="fgm01-bernoulli-distance">

**1.2。** 用 $p=\sin^2 s$（$0<s<\pi/2$）把 Bernoulli 度量化成常系数，求两参数 $p=1/4$ 与 $q=3/4$ 的 Fisher 距离。

</div>

<div data-mb-exercise="fgm01-product-coordinates">

**1.3。** 令两个独立 Bernoulli 变量的成功概率为 $p,q\in(0,1)$。该四结果模型的概率为 $(pq,p(1-q),(1-p)q,(1-p)(1-q))$。用任意两个参数方向的对数概率变化计算 Fisher 矩阵，说明为什么交叉项为零。

</div>

<div data-mb-exercise="fgm01-merge-outcomes">

**1.4。** 把三结果模型中的前两个结果合并。证明任意切向量的 Fisher 平方范数不会增大，并求等号成立的条件。

</div>

<div data-mb-exercise="fgm01-explicit-spherical-path">

**1.5。** 对 $p=(1/2,1/4,1/4)$ 与 $q=(1/4,1/2,1/4)$ 求 Fisher 距离。若 $P,Q$ 是其单位平方根向量，用 $P+Q$ 表示最短路径中点的单位平方根向量，并说明为什么它仍对应完全支持的分布。

</div>
