# 第二十一章　同时规定两种数量，前因子由方差还是由面积决定

若一个字既贡献长度又贡献重量，指定长度的词多，不代表还能同时满足给定重量。上一章的一维方差只能说明单项有多分散；两种要求会相关，甚至只有同奇偶的组合才可能。我们先把所有指定数量同时变成一个新分布的均值，再分别计算高斯形状与实际能落下的整数格密度。

## 21.1 用对数半径同时匹配多个均值

设 $S\subset\mathbb Z^d$ 有限且仿射张成 $\mathbb R^d$，$c_s>0$，写 $P(z)=\sum_{s\in S}c_s z^s$，其中 $z^s=\prod_jz_j^{s_j}$；可允许负整数指数，因为只在各半径非零的环面取系数。对 $\theta\in\mathbb R^d$ 定义
$$
L(\theta)=\log P(e^\theta),\qquad
\pi_\theta(s)=c_s e^{\theta\cdot s-L(\theta)}.
\tag{21.1}
$$
向量 $e^\theta$ 按坐标取指数。记均值为 $m(\theta)$，协方差为 $\Sigma(\theta)$。

**引理 21.1（内部目标的唯一倾斜）。** 有 $\nabla L(\theta)=m(\theta)$ 及 $\nabla^2L(\theta)=\Sigma(\theta)>0$（正定）。对每个 $m$ 在 $\operatorname{conv}(S)$ 的内部，存在唯一 $\theta$ 使 $m(\theta)=m$；内部紧集上的目标给出有界的一族 $\theta$。

**证明。** 微分归一权重得到 $\partial_j\pi_\theta(s)=\pi_\theta(s)(s_j-m_j)$，先求梯度，再求 Hessian 就得到协方差。任何非零方向上的投影不可能对仿射张成的 $S$ 恒定，且 $\pi_\theta$ 全部为正，所以其方差严格正。令 $m+\delta B$ 包含于凸包（$B$ 为闭单位球，$\delta>0$），则
$$
L(\theta)-m\cdot\theta
\ge \log\min_s c_s+\max_s\theta\cdot(s-m)
\ge\log\min_s c_s+\delta\|\theta\|.
$$
故严格凸的 $L(\theta)-m\cdot\theta$ 有唯一的全局最小值，那里梯度为零，正是匹配方程。对内部紧集可选共同的 $\delta$；将最小值与 $\theta=0$ 时的值比较，即得所有匹配参数的共同界。

## 21.2 两个作用不同的行列式

固定 $a\in S$。令 $\Lambda$ 为由所有支撑差 $s-a$ 生成的整数加法子群。仿射满维使 $\Lambda$ 满秩；以整数矩阵 $U$ 的列为它的一组基，记 $I_\Lambda=[\mathbb Z^d:\Lambda]=|\det U|$。基可按坐标归纳构造：第一坐标的投影是某个非零的 $b\mathbb Z$，先取投影为 $b$ 的向量，再取零投影子群在剩余坐标的一组基；按第一坐标余数分层也得到上述指标公式。

**定理 21.2（多元大次幂系数）。** 当 $k/n$ 落在 $\operatorname{conv}(S)$ 内部的一个固定紧集上，如果 $k-na\notin\Lambda$，则 $[z^k]P(z)^n=0$。如果 $k-na\in\Lambda$，令 $\theta$ 匹配 $m(\theta)=k/n$，则
$$
[z^k]P(z)^n=
\frac{I_\Lambda\,P(e^\theta)^n e^{-\theta\cdot k}}{(2\pi n)^{d/2}\sqrt{\det\Sigma(\theta)}}\,\bigl(1+O(n^{-1})\bigr).
\tag{21.2}
$$
余项对这个紧集一致。指标是可达整数格的体积因子；协方差行列式反映拉伸和相关，二者不能混用。

**证明。** 先设 $\Lambda=\mathbb Z^d$。按第 20 章的权重论证，系数除以 $P(e^\theta)^n e^{-\theta\cdot k}$，等于 $n$ 次独立取值和恰为 $k$ 的概率。多元 Fourier 正交把它写成 $(2\pi)^{-d}$ 乘环面 $[-\pi,\pi]^d$ 上中心化特征函数的 $n$ 次幂积分。未中心化的特征函数模达到一，当且仅当 $t\cdot(s-a)\in2\pi\mathbb Z$ 对所有支撑点成立；差生成整个整数格，因此环面上只有零这一处。紧性给主弧以外统一的严格模界。

在零附近，中心化对数展开为 $-\frac12t^\mathsf T\Sigma t-\frac{i}{6}\mathbb E_\theta[t\cdot(Y-m)]^3+O(\|t\|^4)$，其中 $Y$ 服从 $\pi_\theta$。有限支撑与引理 21.1 使余项一致，$\Sigma$ 的最小特征值也有严格正的统一下界。与第 20 章类似，在 $\|t\|\ge n^{-2/5}$ 的近零区域，高斯模界给指数小贡献；在球 $\|t\|\le n^{-2/5}$ 内，提出 $e^{-nt^\mathsf T\Sigma t/2}$，一次三次修正关于 $t\mapsto-t$ 为奇，积分为零。剩余相对误差的被积因子由 $O(n\|t\|^4+n^2\|t\|^6)$ 控制。令 $t=w/\sqrt n$ 并使用高斯可积矩，误差积分是 $O(n^{-d/2-1})$。主项延到全空间，按 $\Sigma$ 的特征方向作线性替换，得到高斯积分 $(2\pi/n)^{d/2}/\sqrt{\det\Sigma}$；再乘 $(2\pi)^{-d}$ 给式（21.2）。

一般情况下，若 $k-na\notin\Lambda$，支撑结构已经排除了它。否则用整数坐标 $Y'=U^{-1}(Y-a)$，其支撑差生成全整数格；要估的是 $\sum Y'_i=U^{-1}(k-na)$。新分布仍为同一有限支撑权重的倾斜，参数为 $U^\mathsf T\theta$，目标均值在对应凸包的内部紧集。其协方差为 $U^{-1}\Sigma U^{-\mathsf T}$，行列式的平方根比原来少一个 $|\det U|$ 倍。概率因此在前因子多出 $I_\Lambda$，而回到原系数的乘数 $P(e^\theta)^ne^{-\theta\cdot k}$ 未变。

若支撑只落在一条有理直线上，不仅需要检查目标落在线上，真正的高斯部分也只占一个维度。此时协方差奇异，将它硬塞进式（21.2）的二维分母没有意义。

## 习题

[本章习题解答](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $P(x,y)=1+x+y$，设 $(\alpha,\beta)=(k/n,l/n)$ 在概率三角形的内部紧集。求两半径、协方差行列式和系数主式；指出相关性的符号。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 对 $P(x,y)=(1+x)(1+y)$，用目标 $(p,q)=(k/n,l/n)$ 计算联合协方差与式（21.2）。为什么它恰等于用第 20 章分别估两个系数再相乘？

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 对 $P(x,y)=1+x^2+y^2$，找出允许的格。取 $n$ 为三的倍数、$k=l=2n/3$，计算格指标和高斯行列式，给出系数主式。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 对 $P(x,y)=1+xy+y^2$，写出格成员的同余条件与实际非负计数约束。对 $n$ 为三的倍数、$(k,l)=(n/3,n)$，用格基变换算出系数主式。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 对 $P(x,y)=1+xy$，直接确定什么时候系数能非零、非零时是什么；在 $k=l=n/2$ 且 $n$ 偶数时给出首项。解释为什么此例的重心虽在支撑相对内部，也不能用二维公式。

</div>
