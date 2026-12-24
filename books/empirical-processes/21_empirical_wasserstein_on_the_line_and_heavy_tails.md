# 第二十一章　一维经验分布的搬运距离，尾部怎样拖慢收敛

把一批包裹的测量重量各放一颗等重的砂粒，再把总体重量分布画成一条铺在数轴上的沙带。要把这堆砂粒移动成那条沙带，最少需要多远？与分布函数的最大竖直差相比，这个量还在乎差错出在哪里：错一小块质量，若要从极远处把它搬回来，费用未必很小。本章先证明数轴上的搬运可以直接看累积分布面积，再拆开普通计数区和样本几乎看不到的远尾区。

## 21.1　排序配对实现最短路

对实线上的概率 $\mu,\nu$，假定两者都有有限一阶矩。定义
$$
W_1(\mu,\nu)=\inf\mathbb E|X-Y|,
\tag{21.1}
$$
其中下确界对一切边际为 $\mu,\nu$ 的共同分布（耦合）取。令 $F,G$ 为其分布函数，分位函数取 $F^{-1}(u)=\inf\{x:F(x)\ge u\}$，$0<u<1$，对 $G^{-1}$ 同理。允许原子，不要求密度或严格递增。

**定理 21.1（累积分布面积公式）。** 有
$$
W_1(\mu,\nu)=\int_{\mathbb R}|F(x)-G(x)|\,dx
=\int_0^1|F^{-1}(u)-G^{-1}(u)|\,du .
\tag{21.2}
$$
用同一个均匀变量 $U$，取 $(X,Y)=(F^{-1}(U),G^{-1}(U))$，即达到此下确界。

**证明。** 任意实数 $x,y$ 的距离等于 $\int_{\mathbb R}|\mathbf1_{\{x\le t\}}-\mathbf1_{\{y\le t\}}|\,dt$，因为两个指标不同的那些 $t$ 恰好是两数之间。故对任意耦合，Tonelli 定理和绝对值的凸性给 $\mathbb E|X-Y|\ge\int |F(t)-G(t)|\,dt$。取共同均匀变量时，$\{F^{-1}(U)\le t\}=\{U\le F(t)\}$，同对 $G$。这两个事件相互包含，因此指标之差对每个 $t$ 不会出现正负抵消，绝对值期望恰好是 $|F(t)-G(t)|$。于是下界取等；再直接对均匀变量积分，得到最后一个式子。绝对不连续、跳跃与平坦段都不妨碍相互包含的论证。

## 21.2　普通区域为什么是根号样本量

设 $X_1,\ldots,X_n$ 独立同分布于 $\mu$，经验分布函数为 $F_n$，经验测度为 $\mu_n$。固定 $x$ 时，$nF_n(x)\sim\operatorname{Bin}(n,F(x))$，不同 $x$ 的这些计数当然不独立；对面积取期望却只需要各个点的边际。

**命题 21.2（有限尾积分给出确切常数）。** 令 $J_F=\int_{\mathbb R}\sqrt{F(x)(1-F(x))}\,dx$，允许 $+\infty$。则
$$
\mathbb E W_1(\mu_n,\mu)\le J_F/\sqrt n .
\tag{21.3}
$$
若 $J_F<\infty$，$\sqrt n\,\mathbb E W_1(\mu_n,\mu)\to\sqrt{2/\pi}\,J_F$；若 $J_F=\infty$，左侧趋于无穷。

**证明。** 二项方差与 Cauchy–Schwarz 给
$\sqrt n\,\mathbb E|F_n(x)-F(x)|\le\sqrt{F(x)(1-F(x))}$。代入面积公式并积分得上界。固定 $x$，二项中心极限定理给 $\sqrt n(F_n(x)-F(x))$ 的中心正态极限；若 $F(x)=0$ 或 $1$，该量恒为零。其二阶矩固定为 $F(x)(1-F(x))$，所以取绝对值后的期望也收敛到 $\sqrt{2/\pi}\sqrt{F(x)(1-F(x))}$。若 $J_F$ 有限，由支配收敛可把极限放进积分。若它无限，Tonelli 与 Fatou 不等式给归一化均值的下极限为无穷。

**推论 21.3（随机极限也可看成面积）。** 当 $J_F<\infty$ 时，$\sqrt n W_1(\mu_n,\mu)\Rightarrow \int_{\mathbb R}|B(F(x))|\,dx$，其中 $B$ 是标准布朗桥。

**证明。** 令 $X_i=F^{-1}(U_i)$，$U_i$ 独立均匀，设 $G_n$ 为其经验分布函数，则 $F_n(x)=G_n(F(x))$。由[第三章的经验过程定理](03_empirical_bridge_functional_limit.md)，$A_n=\sqrt n(G_n-\mathrm{id})$ 的分段线性插值 $T_n$ 在 $C[0,1]$ 中弱收敛到布朗桥，且 $\|A_n-T_n\|_\infty=o_p(1)$。固定 $R<\infty$ 时，映射 $g\mapsto\int_{-R}^R|g(F(x))|\,dx$ 对一致范数是 $2R$-Lipschitz；对 $T_n$ 用连续映射定理，再用这个插值误差替回 $A_n$，得到截断积分的分布收敛。未截断的两条尾巴，在归一化经验积分中的期望至多为 $J_F$ 在 $[-R,R]$ 之外的积分；桥那边用正态绝对值期望也有同样的可积控制。因此两端尾积分都能由 Markov 不等式统一去掉。具体地，用有界 Lipschitz 测试函数比较截断与未截断两种随机量，差由尾部期望控制，先让 $n\to\infty$ 再让 $R\to\infty$，便得结论。

紧区间上这个积分条件自动成立。更一般地，若 $\mathbb E|X|^{2+\epsilon}<\infty$，两条尾的平方根由 Markov 界落在可积幂次下；单说一阶矩有限不能得到 (21.3) 的根号速率。

## 21.3　一条 Pareto 尾，三种收敛阶

**定理 21.4（Pareto 尾的三种尺度）。** 设 $\alpha>1$ 且 $\mathbb P(X>x)=x^{-\alpha}$（$x\ge1$），$X\ge1$ 几乎必然。则当 $n\to\infty$，有双边同阶界
$$
\mathbb EW_1(\mu_n,\mu)\asymp
\begin{cases}
n^{1/\alpha-1}, & 1<\alpha<2,\\
n^{-1/2}\log n,&\alpha=2,\\
n^{-1/2},&\alpha>2 .
\end{cases}
\tag{21.4}
$$
表示同阶的上下常数可以依赖 $\alpha$，但不依赖 $n$。

**证明。** 对给定的 $x\ge1$，令 $p=x^{-\alpha}$，$K$ 为样本中超过它的点数。于是 $|F_n(x)-F(x)|=|K/n-p|$。由非负性和二项方差，
$$
\mathbb E|K/n-p|\le\min\{2p,\sqrt{p/n}\}.
\tag{21.5}
$$
在 $R=n^{1/\alpha}$ 切分积分。$[1,R]$ 上用根号界，$[R,\infty)$ 上用 $2p$，因此前一段不超过 $n^{-1/2}\int_1^R x^{-\alpha/2}\,dx$，后一段不超过 $2R^{1-\alpha}/(\alpha-1)$。将幂函数积分按 $\alpha$ 是否为二展开，得到三种上界。

下界需区分两类失误。第一，当 $p\le1/(2n)$，无一点超过 $x$ 的概率至少 $1-np\ge1/2$；因此 $\mathbb E|K/n-p|\ge p/2$。从 $(2n)^{1/\alpha}$ 一直积分到无穷，可得 $n^{1/\alpha-1}$ 量级，已与 $1<\alpha<2$ 的上界相合。第二，在 $p\le1/2$ 且 $np\ge1$ 的区域，记 $V=np(1-p)\ge1/2$。独立 Bernoulli 中心和的四阶矩为 $3V^2+V(1-6p(1-p))\le5V^2$；这由把四次幂展开，只保留同一项的四次方与两项平方相乘的项即可。将 Paley–Zygmund 不等式用于 $(K-np)^2$，得 $\mathbb P(|K-np|\ge\sqrt{V/2})\ge1/20$，从而 $\mathbb E|K/n-p|\ge c\sqrt{p/n}$。对 $\alpha=2$，在 $[2^{1/\alpha},R]$ 积分给 $n^{-1/2}\log n$ 的下界。对 $\alpha>2$，只在这个区间中的一个固定子区间上积分，便给 $n^{-1/2}$。这两种下界都用到了「有足够多机会看见超阈值点」的区域，和更远处的空窗损失不同。

一维的尾问题暂告一段落。[下一章](22_dyadic_empirical_transport_and_dimension_rates.md)把分布限制在单位立方体里，看当远尾已经消失，空间维数仍如何改变搬运速度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** $\mu$ 在 $-1,2$ 的质量为 $1/3,2/3$，$\nu$ 在 $0,3$ 的质量为 $2/3,1/3$。分别按面积与分位耦合算 $W_1$。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 对公平 Bernoulli 分布，用四个独立样本。将 $W_1(\mu_4,\mu)$ 写为成功次数的函数，再求它的精确期望。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 对 $\alpha=3/2$ 的 Pareto 模型，分别算 (21.5) 给的两段积分界，并对远尾给出明确正的同阶下界。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 对 $\alpha=2$，说明为什么仅积分最远的无样本区域只能给 $n^{-1/2}$ 下界。要看到多一个对数，应在什么范围用二项波动下界？

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 若 $\mu$ 为 $[0,1]$ 上均匀分布，算 $\lim_n\sqrt n\,\mathbb EW_1(\mu_n,\mu)$；再解释把同一模型整体平移和整体放大三倍对这个极限各有什么影响。

</div>

## 继续阅读

Sergey G. Bobkov 与 Michel Ledoux，[One-Dimensional Empirical Measures, Order Statistics, and Kantorovich Transport Distances](https://www-users.cse.umn.edu/~bobko001/papers/2019_Memoirs%20BL%20One-dimensional%20Empirical%20Measures.pdf)，2019，研究经验分布在一维运输距离下的更一般上下界。
