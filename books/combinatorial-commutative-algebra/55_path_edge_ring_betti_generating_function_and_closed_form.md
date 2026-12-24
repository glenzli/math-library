# 第五十五章　路径图边理想的 Betti 闭式：从叶边递推到有理生成函数

路径图的边理想看起来只是相邻变量的乘积，但不同长度的路径在自由分解中会产生逐渐变多的分次。逐个做符号消元不容易看出整个规律，上一章的精确叶边递推则把每种长度的问题化成两个更短路径。由于内部点的度固定为二，这一递推具有常系数：用一枚新变量记录路径长度，再将全部 Betti 多项式合成一个有理生成函数，就可直接读出每个分次 Betti 数的二项式系数公式，以及投射维数、正则度和深度怎样随长度变化。这里的闭式描述商环的完整总分次自由分解，而非仅仅给出最大的次数差。

## 55.1 路径长度的常系数递推

令 $G_n$ 为有 $n$ 个依次相连顶点的路径图，$n=0$ 表示空图。记 $B_n=B_n(u,t)$ 为其面环 $K[\operatorname{Ind}(G_n)]$ 的 Betti 多项式。无边的初始情形给
$$
 B_0=B_1=1,\qquad B_2=1+ut^2.
$$
对 $n\ge3$，取首端点为叶子。删首端点得到 $G_{n-1}$，删第二个点的闭邻域得到 $G_{n-3}$。第二个点的度为二，故由[第五十四章](54_private_variable_tor_splitting_and_leaf_edge_recurrence.md)的递推，
$$
 B_n=B_{n-1}+ut^2(1+ut)B_{n-3}.
$$
为简记，设 $A=ut^2(1+ut)$。前几项为
$$
\begin{aligned}
 B_3&=1+2ut^2+u^2t^3,\\
 B_4&=1+3ut^2+2u^2t^3,\\
 B_5&=1+4ut^2+3u^2t^3+u^2t^4+u^3t^5.
\end{aligned}
$$
其中 $u^i t^j$ 的系数就是 $\beta_{i,j}$；公式与底域特征无关。

## 55.2 有理生成函数及直接系数公式

引入路径长度变量 $z$，令
$$
 F(z)=\sum_{n\ge0} B_n(u,t)z^n .
$$
将递推两边乘 $z^n$ 后在 $n\ge3$ 上求和，得到
$$
\begin{aligned}
 F(z)-1-z-(1+ut^2)z^2
 &=z(F(z)-1-z)+Az^3F(z),\\
 F(z)&=\frac{1+ut^2z^2}{1-z-Az^3}.
\end{aligned}
$$
这是形式幂级数恒等式，不涉及把变量代入某个收敛域。把分母展开为
$$
 \frac1{1-z-Az^3}
 =\sum_{k\ge0}\frac{A^k z^{3k}}{(1-z)^{k+1}},
$$
且 $[z^h](1-z)^{-k-1}=\binom{h+k}k$ 对 $h\ge0$ 成立；若 $h<0$ 则系数为零。于是
$$
 B_n=
 \sum_{0\le3k\le n}\binom{n-2k}k A^k+
 ut^2\sum_{0\le3k\le n-2}\binom{n-2-2k}k A^k.
$$
第二项在 $n<2$ 时理解为空和。该公式在计算某个指定 $n$ 时不需要先生成前面所有长度的 Betti 表。

还可将 $A^k$ 展开：
$$
 A^k=\sum_{\ell=0}^k\binom k\ell u^{k+\ell}t^{2k+\ell}.
$$
设要求 $\beta_{i,j}$，则第一次和中的对应参数须满足 $k=j-i,\ \ell=2i-j$；第二次和中有额外因子 $ut^2$，参数须满足 $k=j-i-1,\ \ell=2i-j$。因此
$$
 \beta_{i,j}(G_n)=
 \binom{n-2k}k\binom k\ell+
 \binom{n-2-2(k-1)}{k-1}\binom{k-1}\ell,
 \qquad k=j-i,\ \ell=2i-j.
$$
约定当二项式上标为负、下标为负或下标超过上标时，该二项式为零。这个约定将原两项和的全部取值限制保留下来，且包含 $\beta_{0,0}=1$。

## 55.3 投射维数、正则度与深度的阶梯增长

设 $r_n=\operatorname{reg}(G_n)$，$p_n=\operatorname{pd}(G_n)$，仍是自然环中的商环不变量。递推各项非负，故对 $n\ge3$，
$$
 r_n=\max(r_{n-1},1+r_{n-3}),\qquad
 p_n=\max(p_{n-1},2+p_{n-3}).
$$
初值为 $r_0=r_1=p_0=p_1=0$，$r_2=p_2=1$。由归纳得到
$$
 r_n=\left\lfloor\frac{n+1}3\right\rfloor,\qquad
 p_n=\left\lfloor\frac{2n}3\right\rfloor.
$$
证明只须观察候选闭式均随 $n$ 非减，且 $n\ge3$ 时，$r_n=1+r_{n-3}$ 与 $p_n=2+p_{n-3}$ 对候选式严格成立。因此给出的候选式满足初值及递推，而递推唯一决定序列。

自然多项式环有 $n$ 个变量，Auslander–Buchsbaum 公式进一步给出
$$
 \operatorname{depth}K[\operatorname{Ind}(G_n)]
 =n-\left\lfloor\frac{2n}3\right\rfloor
 =\left\lceil\frac n3\right\rceil .
$$
这些阶梯公式同时能在闭式中看到：每新增一个 $A$ 因子，最多新增一个正则度单位和两个投射维数单位，成本是增加三个路径顶点。若只要求一个达到正则度的 Betti 项，也可以回到诱导匹配的几何解释；而完整闭式能进一步给出这种次数差上总共有多少项。

## 习题

<div data-mb-exercise="ch55-ex01">

从递推算出 $B_6$ 并列出其全部非零 Betti 数。核对最大 $u$ 指数与最大次数差。

</div>

<div data-mb-exercise="ch55-ex02">

取 $n=7,i=3,j=5$，使用二项式闭式计算 $\beta_{3,5}$，再通过递推独立核对。

</div>

<div data-mb-exercise="ch55-ex03">

将 $u=t=1$ 代入路径长度生成函数，得到总 Betti 数的生成函数，并算出路径长度零至五的总 Betti 数。

</div>

<div data-mb-exercise="ch55-ex04">

用投射维数、正则度和深度阶梯公式分别计算 $n=10,11,12$ 三种路径的对应数值，说明哪个不变量在这三次长度变化中每次都增长。

</div>

<div data-mb-exercise="ch55-ex05">

从二项式闭式或诱导子图中的匹配直接证明，对任意 $n\ge2$，$\beta_{1,2}=n-1$。再用闭式求 $n\ge3$ 时的 $\beta_{2,3}$。

</div>
