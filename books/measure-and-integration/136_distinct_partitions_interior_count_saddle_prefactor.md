# 第一百三十六章　互异正整数分拆的定部件数计数渐近与大偏差原理

上一章证明了双参数倾斜 Gibbs 分布的参数一致二维局部极限定理。本章选择鞍点参数，使指定 $(n,k)$ 位于能量与部件数的中心邻域，由此得到 $k/\sqrt n$ 在可行区间内部时分拆数的精确相对渐近，并证明固定能量条件下部件数的大偏差原理。

## 136.1 可行范围与鞍点参数的唯一性

对 $n\ge1$，一个含 $k$ 个互异正整数的分拆的能量的最小值为 $1+\cdots+k=k(k+1)/2$，所以 $1\le k\le(\sqrt{8n+1}-1)/2$ 为必要条件。当 $k$ 在这个范围时，取集合 $\{1,\ldots,k\}$，将实际能量与最小能量之差加至最大部件，便得到合法分拆，故也是充分条件。于是缩放部件数 $\kappa=k/\sqrt n$ 处于 $(0,\sqrt2]$，其所有可能极限恰为 $[0,\sqrt2]$：内部可取 $k=\lfloor\kappa\sqrt n\rfloor$（充分大 $n$ 时可行），两个端点分别取单部件数与最大可行部件数。

沿用第135章 $C(b),L(b),A(b),\Delta(b)$，令

$$
\kappa(b)=\frac{L(b)}{\sqrt{C(b)}}.
$$

因为 $C'=L$、$L'=A$，

$$
\kappa'(b)=\frac{A(b)C(b)-L(b)^2/2}{C(b)^{3/2}}
=\frac{\Delta(b)}{2C(b)^{3/2}}>0.
$$

导数为正由第135章协方差矩阵正定性保证。其两端极限如下。

当 $b\to-\infty$，$L(b)\sim e^b$，且
$e^{-b}\log(1+e^{b-x})\to e^{-x}$ 并受 $e^{-x}$ 支配，故 $C(b)\sim e^b$，所以 $\kappa(b)\sim e^{b/2}\to0$。当 $b\to+\infty$，将积分分段于 $x=b$，使用 $\log(1+e^{y})=y+\log(1+e^{-y})$ 对 $y\ge0$，得到

$$
\begin{aligned}
C(b)&=\int_0^b (b-x)dx+\int_0^b\log(1+e^{-(b-x)})dx
+\int_b^\infty\log(1+e^{-(x-b)})dx\\
&=b^2/2+O(1).
\end{aligned}
$$

两个误差积分各由常数 $\int_0^\infty e^{-y}dy$ 控制。$L(b)=b+O(e^{-b})$，所以 $\kappa(b)\to\sqrt2$。因此 $b\mapsto\kappa(b)$ 是 $\mathbb R$ 到 $(0,\sqrt2)$ 的严格递增光滑双射，导数非零，逆函数记为 $b=b(\kappa)$，亦光滑。属于内部紧区间的 $\kappa$ 所对应的参数也构成紧区间。

## 136.2 内部鞍点处的分拆数精确渐近

设 $\kappa=k/\sqrt n$ 落在 $(0,\sqrt2)$ 的任意固定紧区间 $I$。选

$$
b=b(\kappa),\qquad t=\sqrt{C(b)/n}.
$$

由定义得 $L(b)/t=k$ 且 $C(b)/t^2=n$。由第135章均值渐近，

$$
t^{1/2}(k-k_{t,b})=O(t^{1/2}),\qquad
t^{3/2}(n-m_{t,b})=O(t^{3/2}),
$$

对 $I$ 中的 $\kappa$ 一致成立。因为 $C(b)$ 在相应紧区间有统一正下界和有限上界，所以 $t\asymp n^{-1/2}$ 一致趋零。由上一章参数一致局部极限及协方差正定，

$$
\mathbb P_{t,b}(K=k,X=n)
=t^2\left(\frac1{2\pi\sqrt{\Delta(b)}}+o(1)\right)
=\frac{C(b)}{2\pi n\sqrt{\Delta(b)}}(1+o(1)),
$$

其中相对误差一致，因为中心密度关于紧区间中的参数连续且严格正。

另一方面 $\log Z(t,b)=C(b)/t-L(b)/2+O(t)$，而计数关系
$Q(n,k)=Z(t,b)e^{tn-bk}\mathbb P_{t,b}(K=k,X=n)$ 给

$$
\boxed{
Q(n,k)=\frac{C(b)e^{-L(b)/2}}{2\pi n\sqrt{\Delta(b)}}
\exp\!\left(2\sqrt{C(b)n}-bk\right)(1+o(1)),\qquad
b=b(k/\sqrt n).
}
$$

这是在任意固定内部紧区间上的一致相对渐近。若参数靠近端点，上一章的统一条件可能失败，故不能由此断言此公式在 $k/\sqrt n\to0$ 或 $k/\sqrt n\to\sqrt2$ 时仍有一致相对渐近。

在中心 $\kappa(0)=\log2/\sqrt{C(0)}$ 附近考察 $(k-\kappa(0)\sqrt n)/n^{1/4}$ 有界的情形，下节的二阶展开将给出第134章的中心高斯极限对应的密度形状。$C(0)=\pi^2/12$，$A(0)=1/2$，$\Delta(0)=C(0)-(\log2)^2$。

## 136.3 熵函数及其二阶中心展开

对 $0<\kappa<\sqrt2$，定义熵函数

$$
S(\kappa)=2\sqrt{C(b(\kappa))}-b(\kappa)\kappa.
$$

由 $d(2\sqrt{C(b)})/db=L(b)/\sqrt{C(b)}=\kappa(b)$，对 $\kappa$ 求导时含有 $b'$ 的两项相消，故

$$
S'(\kappa)=-b(\kappa),\qquad
S''(\kappa)=-b'(\kappa)
=-\frac{2C(b)^{3/2}}{\Delta(b)}<0.
$$

于是它严格凹，唯一最大点为 $b(\kappa)=0$，即 $\kappa_0=L(0)/\sqrt{C(0)}$；最大值 $S(\kappa_0)=2\sqrt{C(0)}=\pi/\sqrt3$。下面验证向端点的连续扩展：当 $b\to-\infty$，$\sqrt{C(b)}$ 与 $|b|\kappa(b)$ 都趋零；当 $b\to+\infty$，写
$S(\kappa(b))=(2C(b)-bL(b))/\sqrt{C(b)}$，分子为 $O(1)+O(be^{-b})$ 而分母趋无穷，故也趋零。定义 $S(0)=S(\sqrt2)=0$。

对固定实数 $z$，若整数 $k$ 满足 $\kappa=\kappa_0+z n^{-1/4}+o(n^{-1/4})$，由二阶 Taylor 展开得

$$
\sqrt n(S(\kappa)-S(\kappa_0))\to
\tfrac12 S''(\kappa_0)z^2.
$$

第134章极限分布的方差参数为 $\tau^2/\sqrt{C(0)}$，其中 $\tau^2=\frac12-(\log2)^2/(2C(0))=\Delta(0)/(2C(0))$，所以

$$
-\frac1{S''(\kappa_0)}
=\frac{\Delta(0)}{2C(0)^{3/2}}
=\frac{\tau^2}{\sqrt{C(0)}}.
$$

由此可见熵函数的中心曲率与条件高斯极限的方差参数一致。进一步，第2节前因子在该窗口与下式相对渐近等价： $C(0)e^{-L(0)/2}/(2\pi\sqrt{\Delta(0)}\,n)$，结合第132章的总数相对渐近式 $Q(n)\sim e^{2\sqrt{C(0)n}}/(4\,3^{1/4}n^{3/4})$，所得条件局部前因子恰为 $n^{-1/4}$ 乘方差 $\Delta(0)/(2C(0)^{3/2})$ 的高斯中心密度（使用 $C(0)=\pi^2/12$ 与 $e^{-L(0)/2}=2^{-1/2}$）。故中心高斯局部极限定理与内部鞍点公式的中心二阶展开相符。

## 136.4 全可行区间的对数计数上界

在全体互异部件分拆中均匀取样，令 $Z_n=\mathsf K_n/\sqrt n$。第2节在内部紧集给

$$
\frac1{\sqrt n}\log\mathbb P(Z_n=k/\sqrt n)
=S(k/\sqrt n)-2\sqrt{C(0)}+o(1)
$$

一致成立，因为前因子在该区间有正常数倍的上、下界，量级为 $n^{-1}$，而 $Q(n)$ 具有第132章指数主项。

证明端点上界无须假设鞍点渐近前因子在端点有效。由精确 Gibbs 计数关系及概率不超过一，对任意固定 $b\in\mathbb R$、$t=\sqrt{C(b)/n}$，

$$
Q(n,k)\le Z(t,b)e^{tn-bk},\qquad
\frac1{\sqrt n}\log Q(n,k)\le2\sqrt{C(b)}-b(k/\sqrt n)+o(1).
$$

采用 $\log0=-\infty$ 的约定。这里误差只依赖固定 $b$，对 $k$ 一致。对于任意 $\kappa\in(0,\sqrt2)$，函数 $b\mapsto 2\sqrt{C(b)}-b\kappa$ 的导数是 $\kappa(b)-\kappa$ ，严格递增且恰有一个零点，故其唯一最小值为 $S(\kappa)$。当 $\kappa=0$ 时，函数严格递增、$b\to-\infty$ 时函数值趋零，故下确界为零；当 $\kappa=\sqrt2$ 时，严格递减且 $b\to+\infty$ 时 $2\sqrt{C(b)}-\sqrt2 b\to0$，故下确界亦零。因此

$$
S(\kappa)=\inf_{b\in\mathbb R}(2\sqrt{C(b)}-b\kappa)
\quad(0\le\kappa\le\sqrt2).
$$

对一列可行整数 $k_n$ 满足 $k_n/\sqrt n\to\kappa$，先取固定 $b$ 的上界与 $n\to\infty$ 极限，再对 $b$ 取下确界，得到
$\limsup n^{-1/2}\log Q(n,k_n)\le S(\kappa)$。此对数上界同样适用于两个端点，无须端点的相对计数渐近。

## 136.5 部件数的大偏差原理

定义速率函数（以下采用 $\inf\varnothing=+\infty$、$\log0=-\infty$ 的约定）

$$
I(\kappa)=
\begin{cases}
2\sqrt{C(0)}-S(\kappa),&0\le\kappa\le\sqrt2,\\
+\infty,&\text{其他}.
\end{cases}
$$

它非负，在唯一中心 $\kappa_0$ 取零；在紧可行区间连续，故为良好速率函数（各有限次水平集紧）。证明 $Z_n$ 满足速度 $\sqrt n$ 的大偏差原理：

$$
\begin{aligned}
\limsup_{n\to\infty}\frac1{\sqrt n}\log\mathbb P(Z_n\in F)
&\le-\inf_{\kappa\in F}I(\kappa)\qquad(F\text{ 闭}),\\
\liminf_{n\to\infty}\frac1{\sqrt n}\log\mathbb P(Z_n\in G)
&\ge-\inf_{\kappa\in G}I(\kappa)\qquad(G\text{ 开}).
\end{aligned}
$$

**上界。** 可行 $k$ 数量至多 $\sqrt{2n}+1$，其对数除以 $\sqrt n$ 趋零。若某些 $n$ 没有落入 $F$ 的可行 $k$，相应概率为零；对其他 $n$，选落入 $F$ 中使 $Q(n,k)$ 最大者，记 $k_n$。把概率和至多估计为可行点数乘最大计数再除 $Q(n)$。沿实现上极限的子列进一步抽取 $\kappa_n=k_n/\sqrt n$ 在紧区间 $[0,\sqrt2]$ 的收敛子列；因 $F$ 闭，极限 $\kappa\in F$。应用第4节点计数上界及 $Q(n)$ 对数主项得上界为 $S(\kappa)-2\sqrt{C(0)}\le-\inf_F I$。若闭集与可行区间不交，则概率恒零。

**下界。** 对任意 $\kappa\in G\cap(0,\sqrt2)$，取整数 $k_n$ 使 $k_n/\sqrt n\to\kappa$；它最终可行且落入 $G$（因为 $\kappa$ 严格内部，$k_n(k_n+1)/(2n)\to\kappa^2/2<1$），并位于一个内部紧窗口。由第2节精确计数式，单点概率的对数归一化极限为 $S(\kappa)-2\sqrt{C(0)}=-I(\kappa)$，而集合概率至少此单点概率。对所有这些内部点取上确界即得下界；若开集包含可行端点，因开放性同时含趋近端点的内部点，且 $S$ 在端点连续，所以不漏掉端点的率。若开集与可行区间不交，则右端为负无穷，结论自动成立。

在内部紧区间内， $Q(n,k)$ 有一致相对渐近；全可行区间的大偏差原理仅需点计数指数上界与内部可达性。后者并不蕴含端点附近的精确渐近前因子。

![内部熵函数与大偏差速率的参数曲线](assets/figures/ch136-entropy-rate-function.svg)

图136.1　通过双参数积分计算 κ(b) 与 S(κ)，数值绘制其参数曲线及 I(κ)=π/√3−S(κ)。圆点表示精确端点和中心值；曲线用于说明严格凹性、唯一中心与端点有限速率，不替代解析证明。

## 136.6 习题

<div data-mb-exercise="ch136-ex01">

证明 $b\mapsto L(b)/\sqrt{C(b)}$ 严格递增及其两端极限，从而得到内部指定部件数参数的唯一性。

</div>

<div data-mb-exercise="ch136-ex02">

使用双参数局部极限和热迹常数项，推导 $k/\sqrt n$ 位于内部紧区间的精确分拆数前因子。

</div>

<div data-mb-exercise="ch136-ex03">

建立 $S'(\kappa)=-b(\kappa)$、严格凹性、端点连续扩展及典型中心二阶方差与第134章一致性。

</div>

<div data-mb-exercise="ch136-ex04">

从任意固定倾斜参数的 Gibbs 计数上界推导包含端点的点计数上极限，并证明参数熵函数的下确界表示。

</div>

<div data-mb-exercise="ch136-ex05">

证明缩放部件数的全大偏差原理，包括闭集上界和开集下界，并解释为什么无需端点相对渐近。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十六章)
