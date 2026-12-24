# 第十九章　把两份随机整数流叠在一起，自旋相关为何出现平方

上一章每条边只有开或闭。在另一种展开中，可以给同一条边放任意多份标记；边数本身不重要，重要的是每个顶点接到的份数奇偶。把两份独立的标记叠起来以后，能沿路径交换它们的颜色。这个操作不改总流，却会搬动两个奇点，给出两点相关的平方和四点相关的一个严格符号。

## 19.1 展开指数，奇偶留下哪些项

沿用有限的连通无向图和正耦合 $\beta_e$。称一组 $\mathbf n=(n_e)_{e\in E}$、$n_e\in\mathbb Z_{\ge0}$ 为一个**流**，它的源集合 $\partial\mathbf n$ 是所接总份数 $\sum_{e\ni x}n_e$ 为奇数的顶点集。记
$$
w(\mathbf n)=\prod_e\frac{\beta_e^{n_e}}{n_e!},\qquad
Z(A)=\sum_{\partial\mathbf n=A}w(\mathbf n).
$$
每条边的指数可逐项展开成 $\sum_{n_e\ge0}(\beta_e^{n_e}/n_e!)(\sigma_x\sigma_y)^{n_e}$。这些和在有限图上绝对收敛；将其相乘，再乘上 $\sigma_A$，对全部自旋求和。每个顶点的幂次数为偶数才有贡献，个数合起来是 $2^{|V|}$。用 $\langle\cdot\rangle$ 记零场 Ising 期望，则
$$
\langle \sigma_A\rangle=\frac{Z(A)}{Z(\varnothing)}.
\tag{19.1}
$$
$Z(\varnothing)>0$，因为全零流在内。对连通图的任一偶数点集 $A$，可把点配成对、每对放一条路径上的单位流；相加的源为 $A$，故 $Z(A)>0$。下文 $\Pr_{A,B}$ 表示两流独立，分别在约束 $\partial\mathbf n_1=A,\partial\mathbf n_2=B$ 下以 $w$ 归一后取样。

## 19.2 固定总流，沿路径切换颜色

令 $\mathbf m=\mathbf n_1+\mathbf n_2$，写 $x\leftrightarrow_{\mathbf m}y$ 表示总流的正数边中有从 $x$ 到 $y$ 的路。源集合的加法是对称差，记作 $\triangle$。

**引理 19.1（两点切换）。** 设 $x\ne y$。在加权求和 $\sum_{\partial\mathbf n_1=A,\partial\mathbf n_2=B} w(\mathbf n_1)w(\mathbf n_2)$ 中，若乘上任意非负函数 $g(\mathbf m)\mathbf1_{\{x\leftrightarrow_{\mathbf m} y\}}$，则同时把两个源集合改为 $A\triangle\{x,y\}$、$B\triangle\{x,y\}$ 不改变求和结果。

**证明。** 固定总流 $\mathbf m$。把边 $e$ 的 $m_e$ 份编号，红色计入第一流，蓝色计入第二流。给定两流的份数，恰有 $\prod_e\binom{m_e}{n_{1,e}}$ 份编号染色。由
$$
w(\mathbf n_1)w(\mathbf n_2)=w(\mathbf m)\prod_e\binom{m_e}{n_{1,e}},
$$
固定总流的求和就是对这些染色逐一计数，每份共同权重 $w(\mathbf m)$。若 $x,y$ 有路，按照只依赖 $\mathbf m$ 的规则固定一条简单路径，并在其每条边上固定一份编号。将这些份反色：内点改两次奇偶、两个端点各改一次，红蓝两个源集同时在端点翻转。总流不变，重复操作恢复原状，得到双射。没有连通性的总流乘着零，故不需切换。

任意一份流的每个正数边分量内都有偶数个源，这是把该分量的顶点度数加起来必为偶数。因此若一份流的源恰是 $x,y$，它的正数边一定连通这两个点。取 $A=B=\varnothing$ 后使用切换，引理右侧的两流均以 $x,y$ 为源，指标便可去掉；除以 $Z(\varnothing)^2$，有
$$
\Pr_{\varnothing,\varnothing}(x\leftrightarrow_{\mathbf n_1+\mathbf n_2}y)
=\langle\sigma_x\sigma_y\rangle^2 .
\tag{19.2}
$$
左边不是一份随机簇模型的连通率。上一章的连通率给相关的一次方；这里比较的是**两份无源流的并**。

## 19.3 四点的配对和，多出来的恰是四点相通

**命题 19.2（四点的截断相关）。** 设 $a,b,c,d$ 两两不同，$A=\{a,b,c,d\}$。则
$$
\begin{aligned}
\langle\sigma_A\rangle
&-\langle\sigma_a\sigma_b\rangle\langle\sigma_c\sigma_d\rangle
-\langle\sigma_a\sigma_c\rangle\langle\sigma_b\sigma_d\rangle\\
&-\langle\sigma_a\sigma_d\rangle\langle\sigma_b\sigma_c\rangle
=-2\langle\sigma_A\rangle\,\Pr_{A,\varnothing}(a,b,c,d
\text{ 属于同一个总流分量})\le0 .
\end{aligned}
\tag{19.3}
$$

**证明。** 在源为 $A,\varnothing$ 的两流上加指标 $a\leftrightarrow_{\mathbf m} b$，沿 $a,b$ 切换使源变为 $\{c,d\},\{a,b\}$。后者的第二流自动让 $a,b$ 连通，故
$$
\langle\sigma_a\sigma_b\rangle\langle\sigma_c\sigma_d\rangle
=\langle\sigma_A\rangle\,\Pr_{A,\varnothing}(a\leftrightarrow_{\mathbf m}b).
$$
另外两种配对分别对应 $a$ 与 $c$、$d$ 相连。总流源为 $A$，所以包含 $a$ 的正数边分量内，$A$ 中的点恰有两个或四个；三个连通指标的和分别为一或三。减去它们就只剩四点相通时的 $-2$，从而得到（19.3）。

## 习题

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 图只有一条耦合为 $\beta$ 的边。求 $Z(\varnothing)$ 和 $Z(\{x,y\})$。直接算两份无源流叠加后连通的概率，核对（19.2）。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 在树上删去任一边会分成两块。证明该边的流份数奇偶由一块内的源数决定。再直接在两份无源流上算 $x,y$ 的连通概率。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 图为单边，固定总流数为二。列出源均为空和源均为 $\{x,y\}$ 的两种编号染色，展示切换双射。若再要求第一流的份数为零，引理还能应用吗？

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 在四点路径 $a-b-c-d$ 中，令三边的 $\tanh\beta_e$ 分别为 $t_1,t_2,t_3$。用上一章的树上公式计算（19.3）左边，再用总流边奇偶来核对右边。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 假设 $c,d$ 之间有一条边，而且 $a,b,c,d$ 互异。用一次切换证明 $\partial_{\beta_{cd}}\langle\sigma_a\sigma_b\rangle\ge0$，并把这个导数写成带源总流上的事件概率乘一个相关值。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
