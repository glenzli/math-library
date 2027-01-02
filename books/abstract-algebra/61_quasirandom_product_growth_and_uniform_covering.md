# 第六十一章　拟随机群的乘积增长：从混合误差到全群覆盖

本章应用乘积混合不等式研究有限拟随机群中子集的乘积增长。首先以两个子集乘积的补集作为第三个子集，估计乘积集密度；随后考察固定目标元素的表示次数，获得三个乃至多个子集的乘积覆盖全群的充分条件。多因子结论利用中心化卷积的结合律与算子范数估计。

## 61.1 两个集合的乘积集补集有多大

设 $G$ 是有限 $D$-拟随机群，记 $N=|G|$，并沿用[第五十九章归一化记号](59_quasirandom_groups_convolution_and_product_triples.md)。设两个非空子集为 $A,B$，密度为
$$
 \alpha=\frac{|A|}{N}>0,\qquad \beta=\frac{|B|}{N}>0 .
$$
它们的乘积集为 $AB=\{ab:a\in A,b\in B\}$。一般不能交换 $A,B$ 的次序。

**定理（两因子乘积增长）。** 有
$$
 \boxed{\frac{|AB|}{N}\ge
 \frac{D\alpha\beta}{D\alpha\beta+(1-\alpha)(1-\beta)}.}
 \tag{61.1}
$$

**证明。** 令 $C=G\setminus AB$，记其密度为 $\gamma$。若 $\gamma=0$，则左端为一，结论显然。若 $\gamma>0$，由 $C$ 的定义不存在 $a\in A,b\in B$ 使 $ab\in C$，所以乘积混合计数的比例为零。第五十九章的混合不等式 (59.4) 给
$$
 \alpha\beta\gamma\le
 D^{-1/2}\sqrt{\alpha(1-\alpha)\beta(1-\beta)\gamma(1-\gamma)} .
$$
两边均非负，平方并利用 $\alpha\beta\gamma>0$ 约去该因子：
$$
 D\alpha\beta\gamma\le(1-\alpha)(1-\beta)(1-\gamma).
$$
移项即得
$$
 \gamma\le
 \frac{(1-\alpha)(1-\beta)}
      {D\alpha\beta+(1-\alpha)(1-\beta)}.
$$
分母严格为正，因为 $D\alpha\beta>0$。于是 $|AB|/N=1-\gamma$ 满足 (61.1)。证毕。

例如若 $\alpha,\beta$ 都至少为固定 $\varepsilon>0$，便得到
$$
 \frac{|G\setminus AB|}{N}
 \le\frac{1}{D\varepsilon^2}.
$$
因此，如果两个子集的密度均有固定正下界 $\varepsilon$，则其乘积集补集的密度至多为 $1/(D\varepsilon^2)$，随 $D$ 增大而趋于零。该估计并不自动保证全群覆盖；只有当所得补集大小上界严格小于一时，利用补集基数为非负整数才能推出补集为空。

## 61.2 三个集合的每个目标元素都有表示

对三个非空子集 $A,B,C$，记密度为 $\alpha,\beta,\gamma$。对任意 $x\in G$，定义表示计数
$$
 r_{A,B,C}(x)=\#\{(a,b,c)\in A\times B\times C:abc=x\}.
$$
对于每个 $(a,b)\in A\times B$，满足 $abc=x$ 的群元素唯一，为 $c=(ab)^{-1}x$。由于乘积顺序不可交换，$c\in C$ 等价于 $ab=xc^{-1}$ 对某个 $c\in C$ 成立，即 $ab\in xC^{-1}$。取逆与左乘均为双射，故 $xC^{-1}$ 的密度为 $\gamma$，从而
$$
 \frac{r_{A,B,C}(x)}{N^2}
 =\tau(A,B,xC^{-1}).
$$
应用三元混合定理得
$$
 \boxed{\left|\frac{r_{A,B,C}(x)}{N^2}-\alpha\beta\gamma\right|
 \le D^{-1/2}
 \sqrt{\alpha(1-\alpha)\beta(1-\beta)\gamma(1-\gamma)}}
 \tag{61.2}
$$
对任意 $x$ 同时成立。注意每个三元组在群中有唯一乘积，因此 $\sum_{x\in G}r_{A,B,C}(x)=|A||B||C|$；式 (61.2) 的主项 $\alpha\beta\gamma N^2=|A||B||C|/N$ 恰为表示次数在全群上的平均值。

**推论（三因子覆盖）。** 若
$$
 D\alpha\beta\gamma>(1-\alpha)(1-\beta)(1-\gamma),
 \tag{61.3}
$$
则 $ABC=G$。尤其 $\alpha\beta\gamma>1/D$ 是充分条件。

**证明。** 因密度均为正，式 (61.3) 等价于 $\alpha\beta\gamma$ 严格大于式 (61.2) 的误差界（两端平方并约去正因子）。因此每个 $x$ 都有 $r_{A,B,C}(x)>0$，从而属于 $ABC$。若 $\alpha\beta\gamma>1/D$，则左边大于一，右边至多一，故满足 (61.3)。证毕。

特别地，如果单个非空集合 $A$ 的密度满足
$$
 \alpha>\frac1{1+D^{1/3}},
$$
则令三个子集均为 $A$，有 $D\alpha^3>(1-\alpha)^3$，因此 $A^3=G$。与上一章的无积集合上界相比，该条件不仅保证集合内部出现一个乘积关系，还保证每个群元素均可表示为该集合中三个元素的乘积。定义中 $A^3$ 允许同一元素重复出现在多个因子中。

## 61.3 多因子的中心化卷积

先证明归一化群卷积的结合律。对任意三个函数 $f,g,h$，有
$$
 ((f*g)*h)(x)=\frac1{N^2}\sum_{y,z}f(y)g(y^{-1}z)h(z^{-1}x).
$$
令 $u=y^{-1}z$，则 $z=yu,z^{-1}x=u^{-1}y^{-1}x$。对各个固定 $y$，这是有限群的双射换元，因此
$$
 ((f*g)*h)(x)=\frac1{N^2}\sum_{y,u}f(y)g(u)h(u^{-1}y^{-1}x)
 =(f*(g*h))(x).
$$
于是多因子卷积与括号位置无关（但一般与各因子顺序有关）。

对于 $\ell\ge2$ 个非空集合 $A_1,\ldots,A_\ell$，密度记 $\alpha_j$，令
$$
 f_j=\mathbf1_{A_j}-\alpha_j
$$
为对应的中心化函数。任意常数函数与平均零函数的卷积为零，而常数函数之间的卷积等于其常数的乘积。由于卷积的平均值等于各因子平均值之积，任意多个中心化因子的卷积均具有零均值。因此展开各指标函数时，仅保留全常数项及全中心化项：
$$
 \mathbf1_{A_1}*\cdots*\mathbf1_{A_\ell}
 =\prod_{j=1}^{\ell}\alpha_j+f_1*\cdots*f_\ell.
 \tag{61.4}
$$
确切地说，对任一展开项，若同时包含常数与中心化因子，则先卷积一对类型不同的相邻因子，该卷积为零；再与其余因子作卷积，结果仍为零。全常数项等于相应乘积。

根据 (59.3)，对所有平均为零的 $f_1,\ldots,f_\ell$，
$$
 \|f_1*\cdots*f_\ell\|_2
 \le D^{-(\ell-1)/2}\prod_{j=1}^\ell\|f_j\|_2 .
 \tag{61.5}
$$
由结合律对因子数归纳证明 (61.5)。令 $p_j=f_1*\cdots*f_j$，其中 $p_1=f_1$；卷积平均值的乘法性保证 $\mathbb E p_j=0$。式 (59.3) 给 $\|p_{j+1}\|_2\le D^{-1/2}\|p_j\|_2\|f_{j+1}\|_2$，从 $j=1$ 归纳至 $j=\ell-1$ 即得。要估计逐点值而非二范数，则最后一步改用 Cauchy–Schwarz：
$$
 |(p*q)(x)|
 =\left|\frac1N\sum_{y}p(y)q(y^{-1}x)\right|
 \le\|p\|_2\|q\|_2.
$$
最后一个不等式利用 $y\mapsto y^{-1}x$ 是群上的双射，故 $q$ 的二范数在该换元下不变。以下将 $p$ 取为前 $\ell-1$ 个因子的卷积，将 $q$ 取为最后一个因子；若 $\ell>2$，对 $p$ 使用 (61.5)，若 $\ell=2$，直接取 $p=f_1$，两种情形均得到
$$
 \boxed{\|f_1*\cdots*f_\ell\|_\infty
 \le D^{-(\ell-2)/2}\prod_{j=1}^\ell\|f_j\|_2.}
 \tag{61.6}
$$
$\ell=2$ 时不使用拟随机群的卷积界，指数为零；当 $\ell=3$ 时对应三因子统一表示误差的指数 $D^{-1/2}$。

## 61.4 多因子表示计数与覆盖

记
$$
 r(x)=\#\{(a_1,\ldots,a_\ell)\in A_1\times\cdots\times A_\ell:
                                  a_1\cdots a_\ell=x\}.
$$
由 (59.1) 的定义对因子数归纳得
$$
 r(x)/N^{\ell-1}=(\mathbf1_{A_1}*\cdots*\mathbf1_{A_\ell})(x);
$$
前式的归一化次数公式可由如下归纳验证。对于 $\ell=2$，给定第一因子 $a_1$，第二因子唯一确定为 $a_1^{-1}x$。当由 $\ell-1$ 个因子增加至 $\ell$ 个时，令前 $\ell-1$ 个因子的乘积为 $y$，并令 $r_{\ell-1}(y)$ 为对应表示次数，则 $r(x)=\sum_{y\in G}r_{\ell-1}(y)\mathbf1_{A_\ell}(y^{-1}x)$；除以 $N^{\ell-1}$ 并使用归纳假设，就是相应归一化卷积。再结合 (61.4)、(61.6) 及 $\|f_j\|_2=\sqrt{\alpha_j(1-\alpha_j)}$，得到
$$
 \boxed{\left|\frac{r(x)}{N^{\ell-1}}
                  -\prod_{j=1}^\ell\alpha_j\right|
 \le D^{-(\ell-2)/2}\prod_{j=1}^\ell
                    \sqrt{\alpha_j(1-\alpha_j)}}
 \tag{61.7}
$$
对每个 $x$ 同时成立。因此当
$$
 D^{\ell-2}\prod_{j=1}^\ell\alpha_j
  >\prod_{j=1}^\ell(1-\alpha_j)
 \tag{61.8}
$$
时，主项严格大于误差界（平方后除以 $\prod_j\alpha_j>0$），每一 $x$ 均有至少一种表示，故 $A_1\cdots A_\ell=G$。

特别地，设全部子集均为 $A$，密度为 $\alpha>0$，固定 $D>1$。若 $\alpha<1$，充分条件写成
$$
 D^{\ell-2}\left(\frac{\alpha}{1-\alpha}\right)^\ell>1 .
$$
设 $0<\alpha<1$，记 $R=D\alpha/(1-\alpha)$，则上式左侧为 $D^{-2}R^\ell$。若 $\alpha>1/(D+1)$，即 $R>1$，则任意整数 $\ell\ge2$ 且 $\ell>2\log D/\log R$ 都满足充分条件，故 $A^\ell=G$。若 $\alpha=1$，则 $A=G$，无需使用比值。若 $0<\alpha\le1/(D+1)$，该估计在任意 $\ell\ge2$ 都不能保证覆盖（因为此处 $D>1$ 且 $R\le1$）；但这不意味着具体子集的乘积必不覆盖。

这种多因子估计与概率随机游走的收敛相似，但本章研究的是任意给定子集的确定性笛卡尔乘积与卷积，并未引入随机生成元假设。随着 $D$ 增大，表示维数下界控制中心化误差。

## 习题

<div data-mb-exercise="ch61-ex01">

设群的拟随机度 $D\ge50$，两个集合的密度都为 $1/5$。用式 (61.1) 求它们的乘积集密度下界，并给出补集密度上界。

</div>

<div data-mb-exercise="ch61-ex02">

设 $D=64$，三个非空子集的密度都等于 $1/4$。用式 (61.3) 判断其乘积是否必为全群，再利用 (61.2) 给出每个目标元素的归一化表示次数 $r(x)/N^2$ 的正下界。

</div>

<div data-mb-exercise="ch61-ex03">

证明若 $A\subseteq G$ 的密度为 $\alpha>0$ 且 $D\alpha^3>(1-\alpha)^3$，则 $A^3=G$。并说明将严格不等式替换为等式时，该证明为何不能保证全群覆盖。

</div>

<div data-mb-exercise="ch61-ex04">

在归一卷积的结合律证明中，写出有限求和及换元的完整计算。再利用卷积平均值公式，解释为什么中心化分解展开式中的混合项（同时含常数及零均值因子）均为零。

</div>

<div data-mb-exercise="ch61-ex05">

设 $D=16$，一个子集 $A$ 密度为 $1/4$。分别检验三因子与四因子的充分覆盖条件 (61.8)，指出该充分条件保证覆盖所需的最小因子数。

</div>
