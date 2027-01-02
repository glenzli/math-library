# 第一百零二章　Kakutani 表示定理与保单位格同态

上一章证明序单位 Banach 格的极端态恰为实数值的保单位格同态，且原范数可由极端态确定。本章据此构造从原空间至极端态空间上连续函数的评价映射。一般序单位空间的类似表示只能得到某个连续函数空间的子空间，但在 Banach 格的情形，该映射的像为向量子格。由格形式的 Stone–Weierstrass 定理及完备性，证明该映射的像为整个连续函数空间。这就是带序单位 AM 空间的 Kakutani 表示。

## 102.1 极端态空间与等距格嵌入

设 $X$ 为实 Banach 格，$e>0$ 是序单位，且范数为相应的序单位范数。记 $S(X)$ 为全部态的集合，它在弱星拓扑下非空紧凸。令

$$
K=\operatorname{ext}S(X).
$$

一般凸集的极点集合未必闭；但由上一章极端态的格模刻画得

$$
K=\bigcap_{x\in X}\{f\in S(X): f(|x|)=|f(x)|\}.
$$

对每个固定向量 $x$，两个评价函数均弱星连续，且实数的绝对值函数连续，故对应等式确定的集合为闭集。因而 $K$ 是 $S(X)$ 的闭子集，在弱星拓扑下为非空紧 Hausdorff 空间。非空性由上一章的结论或 Krein–Milman 定理保证。

定义评价映射

$$
J:X\longrightarrow C(K;\mathbb R),\qquad
(Jx)(f)=f(x)\quad(f\in K).
$$

弱星连续性说明 $Jx$ 是连续函数，由评价的线性性知映射线性，且 $Je$ 为恒一函数。对任意 $x$，上一章的极端态范数表示得

$$
\|Jx\|_\infty=\sup_{f\in K}|f(x)|=\|x\|.
$$

因此 $J$ 等距且单射。由于每个 $f\in K$ 保持格模，有 $J|x|=|Jx|$ 逐点成立；借助格上、下确界公式，$J$ 亦保持有限格上、下确界。又若 $(Jx_n)$ 在一致范数下收敛至 $g\in C(K;\mathbb R)$，由等距性知 $(x_n)$ 在 $X$ 中为 Cauchy 序列，完备性给出其极限 $x$。由 $J$ 的连续性及极限唯一性知 $g=Jx$。故 $JX$ 为闭向量子格。

## 102.2 格形式的 Stone–Weierstrass 定理与 Kakutani 表示

**引理。** 若 $K$ 为非空紧 Hausdorff 空间，实连续函数空间中的向量子格 $V\subset C(K)$ 含全部常数函数，并且分离 $K$ 的点，则 $V$ 在 $C(K)$ 的一致范数中稠密。

证明：给定 $h\in C(K;\mathbb R)$ 与 $\varepsilon>0$。对不同点 $a,b\in K$，由分离性可选 $u\in V$ 使 $u(a)\ne u(b)$。构造 $v_{a,b}=h(a)\mathbf1+\frac{h(b)-h(a)}{u(b)-u(a)}(u-u(a)\mathbf1)$，它属于 $V$，且 $v_{a,b}(a)=h(a)$、$v_{a,b}(b)=h(b)$；当 $a=b$ 时令 $v_{a,a}=h(a)\mathbf1$。固定 $a$，各开集 $\{t:v_{a,b}(t)>h(t)-\varepsilon\}$ 包含相应点 $b$，故构成 $K$ 的开覆盖。取有限子覆盖对应的 $b_1,\ldots,b_m$，令 $g_a=\bigvee_{j=1}^m v_{a,b_j}\in V$。因覆盖性质，在每个 $t\in K$ 有 $g_a(t)>h(t)-\varepsilon$，且 $g_a(a)=h(a)$，故由连续性知开集 $\{t:g_a(t)<h(t)+\varepsilon\}$ 包含 $a$。

令 $a$ 遍历 $K$，后一族开集亦覆盖 $K$，由紧性选取有限子覆盖所对应的 $a_1,\ldots,a_l$，令 $g=\bigwedge_{j=1}^l g_{a_j}\in V$。有限个函数均在每个点严格大于 $h-\varepsilon$，故其最小值亦如此；而每个点至少属于某一上方约束邻域，因而最小值在该点小于 $h+\varepsilon$。于是

$$
h-\varepsilon<g<h+\varepsilon.
$$

因此 $\|g-h\|_\infty\le\varepsilon$；实际由于 $|g-h|$ 连续且在非空紧空间上达到最大值，此处严格小于 $\varepsilon$，也可先用任意更小的误差参数。故所需一致范数稠密性成立。

将引理应用于 $V=JX$：它含常数；若 $f_1,f_2\in K$ 不同，作为线性泛函，存在某个 $x\in X$ 使其评价不同，故 $Jx$ 分离这两个点；格性质已在 102.1 证明。由引理像空间稠密，且像已证明为闭集，故 $JX=C(K)$，从而

$$
\boxed{X\ \cong\ C(K;\mathbb R)}
$$

为等距格同构，且将序单位映为恒一函数。即带序单位的实 AM 空间表示（这里假定范数由序单位给出）。对上一章的主理想 $(I_u,\|\cdot\|_u)$，满足全部假设，故亦有相应表示。

## 102.3 连续函数空间的极端态与点评价

给定一个非空紧 Hausdorff 空间 $L$，在 $C(L)$ 上的每个点评价 $\delta_a:h\mapsto h(a)$（$a\in L$）都是保持格模的态，因而极端。反过来，设 $f$ 是 $C(L)$ 上的极端态。任取有限个函数 $h_1,\ldots,h_m\in C(L)$，令

$$
g=\sum_{i=1}^m|h_i-f(h_i)\mathbf1|.
$$

它非负且连续。由保持格模以及 $f(\mathbf1)=1$，$f(g)=0$。若 $g$ 在 $L$ 上处处严格正，则由紧性它的最小值为正数 $\varepsilon$，于是 $f(g)\ge\varepsilon>0$，矛盾。因此存在 $a\in L$ 使 $g(a)=0$，即 $h_i(a)=f(h_i)$ 对所有 $i$ 均成立。于是所有闭集

$$
\{a\in L:h(a)=f(h)\}\quad(h\in C(L))
$$

具有有限交性质，紧性保证交集非空。选取交集中的一点 $a$，即有 $f(h)=h(a)$ 对所有 $h$ 成立，所以 $f=\delta_a$。该点唯一，因为紧 Hausdorff 空间中的不同点可由连续函数分离。映射 $a\mapsto\delta_a$ 从 $L$ 到极端态空间连续（由评价拓扑），又是从紧空间到 Hausdorff 空间的双射，故为同胚。因此此构造所得 $K$ 与原紧空间同胚。

## 102.4 正算子与保单位格映射

设 $K,L$ 为非空紧 Hausdorff 空间，并在实连续函数空间 $C(K;\mathbb R)$、$C(L;\mathbb R)$ 上使用逐点序及一致范数。令 $T:C(K;\mathbb R)\to C(L;\mathbb R)$ 为处处定义的正线性算子。记两空间的恒一函数均为 $\mathbf1$（由所在空间区分）。对任意 $h$，$-\|h\|_\infty\mathbf1\le h\le\|h\|_\infty\mathbf1$，作用 $T$ 得 $|Th|\le\|h\|_\infty T\mathbf1$。由格范数单调性可得 $\|Th\|_\infty\le\|h\|_\infty\|T\mathbf1\|_\infty$，故 $T$ 有界且 $\|T\|\le\|T\mathbf1\|_\infty$。因 $K$ 非空，取单位向量 $h=\mathbf1$ 得反向不等式，所以

$$
\|T\|=\|T\mathbf1\|_\infty.
$$

特别是保单位的正算子范数为一。

若更有 $T\mathbf1=\mathbf1$ 且 $T|h|=|Th|$（对所有 $h$ 成立），则存在唯一连续映射 $\phi:L\to K$ 使 $Th=h\circ\phi$。事实上，对每个 $b\in L$，定义实线性泛函 $f_b(h)=(Th)(b)$。该泛函为正、归一、保持格模，故由101.4为极端态。由102.3，存在唯一 $\phi(b)\in K$ 使对所有 $h$ 有 $f_b(h)=h(\phi(b))$，从而 $Th=h\circ\phi$。由于所有评价 $b\mapsto f_b(h)=(Th)(b)$ 连续，映射 $b\mapsto f_b$ 在弱星拓扑下连续；结合102.3所证点评价映射的同胚，得到 $\phi$ 连续，且逐点唯一性给出映射的唯一性。反之，任一连续映射 $\phi:L\to K$ 的拉回 $h\mapsto h\circ\phi$ 是正的实线性算子，并保持单位及格模。

## 102.5 习题

<div data-mb-exercise="ch102-ex01">

证明极端态集 $K$ 在弱星拓扑中紧，并证明 $Jx:f\mapsto f(x)$ 为等距格嵌入且像闭。

</div>

<div data-mb-exercise="ch102-ex02">

独立证明格形式的 Stone–Weierstrass 引理，并用它完成 $JX=C(K)$ 的论证。

</div>

<div data-mb-exercise="ch102-ex03">

在 $c_0$ 中取 $u_n=1/n$，利用主理想的序单位范数证明 $(I_u,\|\cdot\|_u)$ 与 $\ell^\infty$ 等距格同构。并说明上述同构不蕴涵 $I_u$ 在原 $c_0$ 范数下等于整个 $c_0$。

</div>

<div data-mb-exercise="ch102-ex04">

对非空紧 Hausdorff 空间 $L$，证明 $C(L)$ 的所有极端态都是唯一的点评价，并证明点评价映射是同胚。

</div>

<div data-mb-exercise="ch102-ex05">

设 $K,L$ 为非空紧 Hausdorff 空间，$T:C(K)\to C(L)$ 正线性且保单位。证明 $\|T\|=1$；若还保持格模，证明 $T$ 必来自连续映射的拉回。若 $K=L=[0,1]$ 且 $(Th)(t)=\tfrac12(h(t)+h(1-t))$，说明它虽保单位、正却不是格同态。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
