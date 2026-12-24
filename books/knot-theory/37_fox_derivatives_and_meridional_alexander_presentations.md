# 第三十七章　沿关系词逐字走，为什么 Fox 导数就是覆盖的边界矩阵

计算结外部的无限循环覆盖，不必先画出它无穷多份的样子。关系词把一个二胞腔的边界写成了一串有方向的字母；每遇到一个字母，只需记它在哪一层走过了哪条边。Fox 导数把这种沿途记账做成了一个可复用的法则。对由子午线生成的呈示，两个边界算子的任务也能分得很清楚：一个保证链闭合，另一个规定哪些闭链变成边界。

## 37.1 把自由群的字看成行走指令

设自由群的生成元为 $x_1,\ldots,x_n$。对字 $w$ 和生成元 $x_j$，以群环 $\mathbb Z[F_n]$ 为值定义
$$
\partial_j x_i=\delta_{ij},\qquad
\partial_j(uv)=\partial_j u+u\,\partial_j v,\qquad
\partial_j(x_i^{-1})=-x_i^{-1}\delta_{ij}.
\tag{37.1}
$$
$\partial_j 1=0$。正字母 $x_j$ 在它的前缀处开始走边，所以贡献前缀；反字母 $x_j^{-1}$ 在前一层结束，贡献负的“前缀乘这一步的逆元”。这两个规则在插入 $x_i x_i^{-1}$ 或 $x_i^{-1}x_i$ 时正好相消，因此只依赖群元素，不依赖未约化的写法。这就是 Fox 导数。对群环元素可再作 $\mathbb Z$ 线性延拓；这里的乘积公式直接用于群元素。

若所有生成元都是定向子午线，采用同态 $\phi(x_i)=1$ 到 $\mathbb Z$，将群环的前缀替换为 $t$ 的总指数次幂。写 $\overline w=t^{\phi(w)}$ 及 $\overline{\partial_j w}$ 表示这个替换的结果。令 $\Lambda=\mathbb Z[t,t^{-1}]$，$t$ 把覆盖层号增加一。在第 $k$ 层向正向走一条 $x_j$ 边，贡献 $t^k e_j$；向负向走到第 $k-1$ 层，则贡献 $-t^{k-1}e_j$。所以从零层开始的提升边链是
$$
\sum_j \overline{\partial_j w}\,e_j,\qquad
(t-1)\sum_j\overline{\partial_j w}=t^{\phi(w)}-1 .
\tag{37.2}
$$
最后一式也就是把每条边的终点减起点后，途中层号相互消掉。

## 37.2 先取闭链空间，再用关系词取商

对呈示 $\langle x_1,\ldots,x_n\mid r_1,\ldots,r_m\rangle$，假定 $\phi(r_i)=0$。其呈示二复形有一个顶点、每个生成元一条边、每个关系词一个附着二胞腔。给每个胞腔选零层的标准提升，得到
$$
\Lambda^m\xrightarrow{\partial_2}\Lambda^n\xrightarrow{\partial_1}\Lambda,\qquad
\partial_2=\bigl(\overline{\partial_jr_i}\bigr)_{j,i},\qquad
\partial_1=(t-1)(1,\ldots,1).
\tag{37.3}
$$
因为每个关系词提升成闭路，(37.2) 保证 $\partial_1\partial_2=0$。只要这个呈示给出结群，且其 $\phi$ 是结的链接同态，就可以计算[结外部的一次 Alexander 模](08_infinite_cyclic_cover_and_alexander_polynomial.md)：两种循环覆盖的一次同调都是 $\ker\phi$ 的阿贝尔化，而层移作用由同一个群元素的共轭诱导。不必额外主张呈示复形同伦等价于整个结外部。

闭链空间是
$$
K=\{(v_1,\ldots,v_n): \textstyle\sum_i v_i=0\},
$$
因为 $\Lambda$ 没有零因子，且 $t-1\ne0$。基向量可取 $f_i=e_i-e_n$，$1\le i<n$；把一列关系放进此基时，只要保留其前 $n-1$ 个坐标。于是 $K/\operatorname{im}\partial_2$ 的呈示矩阵比原 Fox 矩阵少一行；若再证明某个关系列由其余列生成，便可以删去那一列。不能无条件随意删掉一条关系。

## 37.3 三叶结的三条子午线

以 $x,y,z$ 表示标准三叶结图的三条子午线，按正交叉的共轭关系取
$$
r_1=xyx^{-1}z^{-1},\quad
r_2=yzy^{-1}x^{-1},\quad
r_3=zxz^{-1}y^{-1}.
$$
三列在原边基下分别为 $(1-t,t,-1)$、$(-1,1-t,t)$、$(t,-1,1-t)$；列和为零。改到 $e_x-e_z,e_y-e_z$ 后，用前两列即可呈示一次模。该二阶行列式为
$$
\det\begin{pmatrix}1-t&-1\\t&1-t\end{pmatrix}=1-t+t^2.
$$
这与三叶结的 Alexander 多项式一致，仍只定到 $\Lambda$ 的单位 $\pm t^k$。这里是由图的关系直接算出来的，没有选 Seifert 曲面，也没有把整个原矩阵的零行列式错当成结的多项式。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 求字 $x^{-1}yx$ 对 $x,y$ 的投影 Fox 导数，并用实际的层号行走复核。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $\langle x,y\mid xyx^{-1}y^{-1}\rangle$，令两生成元的层移都为一，求循环覆盖的一次同调模。它不必是结群，仍可使用同样的链计算。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 在总指数为零的关系词 $r=y^2x^{-2}$ 中，计算两个投影导数，并核对所得列是闭链。以此为唯一关系时，求 $K/\operatorname{im}\partial_2$。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 若把关系词 $r$ 换成 $u r u^{-1}$，证明循环覆盖的关系列只乘一个单位；又若换成 $r^{-1}$，会发生什么？

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 对不同的三个子午线 $u,v,w$，写出关系词 $u^\epsilon v u^{-\epsilon} w^{-1}$ 的三个投影导数，其中 $\epsilon=\pm1$。核对每个符号下其和皆为零。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
