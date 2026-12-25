# 第一百六十七章　Cartan 定理与全局解析插值

在拟凸域内，一群局部解可以有很复杂的关系，但我们往往需要一个在整个域上全纯的解。上一章用相干层刻画了邻域上的有限方程和有限关系。本章说明 Stein 域如何为这些对象提供全局解与全局生成元：Cartan 定理 A 解决生成元的问题，定理 B 则消除局部提升拼接时的上同调障碍。我们将把这两条定理的内容、使用范围以及实际能推出的插值形式分别说清楚，也将它们与前面直接用 Dolbeault 求解得到的结果作比较。

## 167.1　两条额外定理的准确含义

以下取 $D\subset\mathbb C^n$ 为拟凸域，对这种域，Levi 问题的结论与 Stein 理论的标准刻画保证它是 Stein 流形。我们在此范围应用以下经典的结果（更一般地它们适用于任意 Stein 复空间的相干解析层）。本章将这些定理作为外部输入，并不从第 165 章的 Bezout 特例直接推出或声称已证明它们。

**外部输入定理（Cartan A）。** 若 $\mathcal F$ 是 Stein 流形 $X$ 上的相干解析层，则对每个点 $x\in X$，芽模 $\mathcal F_x$ 由全局截面 $\Gamma(X,\mathcal F)$ 在 $x$ 的芽生成。

**外部输入定理（Cartan B）。** 若 $\mathcal F$ 是 Stein 流形 $X$ 上的相干解析层，则层上同调群满足 $H^q(X,\mathcal F)=0$ 对所有 $q\ge1$ 成立。

其中 $\Gamma(X,\mathcal F)=\mathcal F(X)=H^0(X,\mathcal F)$ 为全局截面模。层上同调是全局截面左正合函子的右导出函子，可等价地使用内射或软层分解计算。在低次，$H^1$ 度量局部截面之间的加法拼接障碍。对正合列 $0\to\mathcal K\to\mathcal E\to\mathcal F\to0$ 有长正合列的前一段

$$
 0\to\Gamma(X,\mathcal K)\to\Gamma(X,\mathcal E)
 \to\Gamma(X,\mathcal F)\xrightarrow{\partial}
             H^1(X,\mathcal K)\to H^1(X,\mathcal E)\to\cdots .
\tag{167.1}
$$

连接同态的局部解释是：给 $\mathcal F$ 的全局截面，局部提升到 $\mathcal E$，各提升的差落入核层 $\mathcal K$；差在三重交集上满足加法余循环关系。若其障碍类消失，就可以由核层局部截面修正提升，使它们彼此一致并拼为全局提升。上式表达了这一准则，无需先假设能够在整个域提升。

当 $\mathcal F=\mathcal O$ 或有限秩自由层时，第 48 章的 Dolbeault 消失性与 Dolbeault 分解给出了定理 B 的相应特例。对任意相干解析层，它不一定有全纯向量丛的局部自由框架，不能仅从逐分量的标量 $\bar\partial$ 求解立即推导。所以定理 B 是更强的输入。

## 167.2　全局生成与全局截面正合性

先证明定理 A 的邻域版本。在 $x$ 处，选有限个全局截面 $s_1,\ldots,s_r$，使其芽生成 $\mathcal F_x$。这是可行的：相干层芽有限生成，每个指定芽只需有限个全局芽的组合表达，取所有有限列表的并即可。令 $\mathcal Q$ 为这些全局截面所诱导映射 $\mathcal O_X^r\to\mathcal F$ 的余核。由第 166 章，$\mathcal Q$ 相干且 $\mathcal Q_x=0$。局部有限生成的层在某点芽为零时，在该点某邻域上为零：先取邻域上的有限生成元，其每一项的芽为零就意味着在更小邻域该截面恒零，取有限交即得。故所选的 $s_i$ 在 $x$ 的一个邻域的每个芽处同时生成 $\mathcal F$。

由此，给定任意紧集 $K\subset X$，对各点取上述邻域，用紧性选择有限个，取这些邻域各自用到的全局截面之并，就得有限个全局截面同时在 $K$ 的所有点附近生成 $\mathcal F$。不过这一论证没有给出全非紧集合 $X$ 上统一有限列表，不能从定理 A 的陈述本身直接把有限数量的紧覆盖改成整个 $X$ 的有限覆盖。

**定理 167.1。** 若 $X$ 为 Stein 流形，$0\to\mathcal K\to\mathcal E\to\mathcal F\to0$ 为相干解析层短正合列，则全局截面序列

$$
 0\longrightarrow\Gamma(X,\mathcal K)\longrightarrow
       \Gamma(X,\mathcal E)\longrightarrow
       \Gamma(X,\mathcal F)\longrightarrow0
\tag{167.2}
$$

仍正合。

**证明。** (167.1) 的前一段给左端及中间的正合性，而 $\mathcal K$ 相干，定理 B 给 $H^1(X,\mathcal K)=0$，所以最后一个全局截面映射满射。证毕。此结论是 Cartan B 的核心使用方法。注意即使 $\mathcal E,\mathcal F$ 相干，也要确认核层相干；第 166 章的封闭性定理正好提供这一点。

## 167.3　从局部理想成员关系得到全局系数

设 $D$ 为拟凸域，$f_1,\ldots,f_m\in\mathcal O(D)$，令 $\mathcal I$ 是它们生成的理想层。给定 $g\in\mathcal O(D)$，假设对每个点 $x\in D$，$g_x$ 属于 $\mathcal I_x$，即在每个点附近可写成 $\sum_j f_j a_j$ 的形式（系数可依邻域不同）。

**定理 167.2。** 在上述条件下，存在全局全纯函数 $a_1,\ldots,a_m$，使 $g=\sum_j f_j a_j$ 在整个 $D$ 上成立。

**证明。** 由局部成员关系，$g$ 定义了 $\mathcal I$ 的全局截面（理想层是 $\mathcal O$ 的子层，局部属于其中的截面可拼合）。以 $\mathcal K$ 记矩阵行 $(f_1,\ldots,f_m):\mathcal O^m\to\mathcal I$ 的核；由第 166 章，$\mathcal K,\mathcal I$ 相干。施加定理 167.1 于

$$
 0\longrightarrow\mathcal K\longrightarrow\mathcal O^m
            \xrightarrow{(f_1,\ldots,f_m)}\mathcal I\longrightarrow0
$$

即知 $\Gamma(D,\mathcal O^m)\to\Gamma(D,\mathcal I)$ 满射，故 $g$ 有全局原截面，取其分量就是所求 $a_j$。证毕。

当 $f_j$ 无公共零点时，各局部理想均为整个芽环，于是可取 $g=1$，这恢复第 165 章的全纯 Bezout 等式。若存在公共零点，则不能仅由 $g$ 在所有公共零点上取零就断言局部理想成员关系；例如在圆盘上 $f=z^2$、$g=z$，虽然 $g$ 在零点 $0$ 为零，却不在原点的理想 $(z^2)$ 中，当然也不能全局写成 $z^2a$。

## 167.4　闭解析子空间上的函数与任意阶 Taylor 插值

设 $\mathcal I\subset\mathcal O_D$ 是定义闭解析子空间的相干理想层。记 $\mathcal Q=\mathcal O_D/\mathcal I$，其截面可视作该子空间上的全纯函数（若理想非根理想，仍保留厚化数据）。由定理 167.1，

$$
 \Gamma(D,\mathcal O_D)\longrightarrow\Gamma(D,\mathcal Q)
                                  \quad\text{满射}.
\tag{167.3}
$$

因此子空间上任意全局全纯截面可延拓为环境域的全纯函数。不唯一性正由核 $\Gamma(D,\mathcal I)$ 描述，而不是任意在子空间点集上取零的函数；后者只有在层理想由这种零值条件刻画时才等同。

例如在整个复平面 $D=\mathbb C$ 上，取 $Z=\mathbb Z$、$\mathcal I=(\sin(\pi z))$，这是相干主理想层。$Z$ 无内部聚点，$\sin(\pi z)$ 在每个整数具有简单零点，在其他点不为零。于是 $\mathcal Q$ 在非整数点的芽为零；在整数 $j$ 处，该主理想等于 $(z-j)$，故商芽可用一个复数刻画。给任意复数序列 $(c_j)_{j\in\mathbb Z}$，在每个整数的小互不相交圆盘内将 $c_j$ 视作商截面，在 $\mathbb C\setminus Z$ 上取零商截面；在重叠中商层为零，故这些截面自动拼合为 $\mathcal Q$ 的全局截面。由 (167.3)，有整函数 $F$ 满足

$$
                             F(j)=c_j\qquad (j\in\mathbb Z).
\tag{167.4}
$$

允许 $(c_j)$ 任意增长，因为这里没有规定 $F$ 的增长阶或范数。

进一步对固定 $r\ge1$ 取 $\mathcal I=(\sin(\pi z)^r)$。在整数 $j$ 处局部理想是 $((z-j)^r)$，商芽是 Taylor 截断

$$
 \sum_{\ell=0}^{r-1} c_{j,\ell}(z-j)^\ell .
$$

给任意复数数组 $c_{j,\ell}$，如前在互不相交小圆盘用该多项式代表，再在补集上取零商截面，即得全局商截面。由 (167.3) 存在整函数 $F$ 使

$$
                  F^{(\ell)}(j)=\ell!c_{j,\ell},
                         \qquad j\in\mathbb Z,\quad 0\le\ell<r .
\tag{167.5}
$$

这就是以相干商层解释离散集的全局 Hermite 型插值。它与有限点多项式插值不同：点数可以无限，只要集合在域内没有聚点。若需要再加有界性，甚至仅要求控制增长速度，便应另设条件，而不能把上述存在性当作范数估计。

## 习题

<div data-mb-exercise="ch167-ex01">

**练习 167.1。** 用 Cartan A 和相干层局部有限生成性证明，给定紧集 $K$，存在有限个全局截面在 $K$ 各点的某邻域内生成该层。

</div>

<div data-mb-exercise="ch167-ex02">

**练习 167.2。** 给短正合列 $0\to\mathcal K\to\mathcal E\to\mathcal F\to0$，以长正合列解释为什么 $H^1(X,\mathcal K)=0$ 足以保证任意全局 $\mathcal F$ 截面可提升到 $\mathcal E$；并给出应用 Cartan B 的所需假设。

</div>

<div data-mb-exercise="ch167-ex03">

**练习 167.3。** 在任意拟凸域 $D\subset\mathbb C^n$，若全纯函数 $f_j$ 没有公共零点，利用本章的相干层正合列恢复全局 Bezout 等式；如果它们有公共零点，解释为什么不能取 $g=1$。

</div>

<div data-mb-exercise="ch167-ex04">

**练习 167.4。** 在 $\mathbb C$ 上证明存在整函数 $F$ 满足对所有 $j\in\mathbb Z$ 有 $F(j)=(-1)^j,\ F'(j)=j^2$；说明 Cartan B 的存在性论证为何无需预先控制 $j^2$ 的增长。

</div>

<div data-mb-exercise="ch167-ex05">

**练习 167.5。** 取圆盘 $D=\mathbb D$，点列 $a_j=1-1/(j+1)$、$j\ge1$。在不要求有界的前提下，用相干层商的插值思路证明存在 $F\in\mathcal O(\mathbb D)$ 使 $F(a_j)=j$。说明为何不可能再要求 $F$ 有界。提示：直接局部定义有限生成的理想层，不必先知道具有这些零点的全局乘积。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十七章)
