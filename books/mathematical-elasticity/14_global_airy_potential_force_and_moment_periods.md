# 第十四章　有孔区域的 Airy 势：合力、合矩与绕路增量

一块有孔的平板可以在材料内部处处平衡，却仍沿孔边向另一部分材料传递合力或合矩。第七章用 Airy 势自动满足局部平衡；现在问的是，沿孔走一圈之后，那个局部势还能不能回到原值。梯度的两个增量可从合力读出，势本身还可能多一个常数，对应合矩。本章证明这三个读数不是只提供必要条件，而是全局单值 Airy 势的完整判据。

## 14.1 合力和合矩都是沿闭路的积分

设 $\Omega\subset\mathbb R^2$ 为连通开集，$\Sigma\in C^2(\Omega;\operatorname{Sym}_2)$，按行的散度为零。沿用[第七章](07_planar_compatibility_and_airy_potentials.md)的
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
有向闭路上取右法向，即法向乘弧长元为 $n\,ds=J^{\mathsf T}dx=(dx_2,-dx_1)^{\mathsf T}$。对一般闭路这只是方向约定；沿实际区域外边界逆时针行走时，它是外法向。记牵引积分元 $df=\Sigma J^{\mathsf T}dx$，沿闭路 $\gamma$ 的合力与关于原点的合矩记为
$$
F_\gamma=\oint_\gamma df,\qquad
M_\gamma=\oint_\gamma (x_1\,df_2-x_2\,df_1).
$$
符号 $df$ 只是向量值一形式，并不预设已是某个全局函数的微分。

**定理 14.1（全局 Airy 势的力与矩判据）。** 存在单值 $\Phi\in C^4(\Omega)$ 使 $\Sigma=J^{\mathsf T} D^2\Phi J$，当且仅当所有分段光滑闭路上都有 $F_\gamma=0$、$M_\gamma=0$。若存在，势只相差一个仿射函数。

**证明。** 写
$$
p_1=\Sigma_{22}dx_1-\Sigma_{12}dx_2,\qquad
p_2=-\Sigma_{12}dx_1+\Sigma_{11}dx_2 .
$$
它们是 $J\Sigma J^{\mathsf T}$ 的两行，一形式的闭性正是两条平衡方程；而 $df=J^{\mathsf T}(p_1,p_2)^{\mathsf T}=(p_2,-p_1)^{\mathsf T}$。若所有合力为零，则两形式的全部周期为零，可以逐条积分成单值 $dg_1=p_1,\ dg_2=p_2$。矩阵对称给 $\partial_2g_1=\partial_1g_2$，故 $g_1\,dx_1+g_2\,dx_2$ 是闭形式。在闭路上积分乘积的微分，得到
$$
M_\gamma=-\oint_\gamma (x_1\,dg_1+x_2\,dg_2)
=\oint_\gamma (g_1\,dx_1+g_2\,dx_2).
$$
故合矩也全部为零时，这最后一个形式可以再次积成单值 $\Phi$，其 Hessian 恰为 $J\Sigma J^{\mathsf T}$，正则性从 Hessian 的 $C^2$ 性得到。反过来，若 $\Phi$ 已全局存在，$p_j=d(\partial_j\Phi)$，上面两个积分的层次都是恰当微分，因而所有 $F_\gamma,M_\gamma$ 都为零。两个势之差的 Hessian 为零，所以在连通区域上是仿射函数。

合力的两个分量及关于固定原点的合矩都是闭一形式的周期。合矩的一形式为 $-x_1 p_1-x_2 p_2$，由 $dp_1=dp_2=0$ 及 $dx_1\wedge p_1+dx_2\wedge p_2=0$ 可直接核对其闭性。所以在圆环中只需检查一条绕孔一圈的圆周：每条闭路在环域中同伦于这条圈的某个整数次绕行（由提升极角读出绕数），而闭形式的积分同伦不变。

## 14.2 经过闭路，局部势会多出什么

**推论 14.2（仿射绕路增量）。** 沿闭路继续第七章得到的局部 Airy 势，回来后它与原势之差为 $b\cdot x+c$，其中
$$
F_\gamma=J^{\mathsf T}b,\qquad M_\gamma=c.
$$
这里合矩仍关于写这条仿射式所用坐标的原点。

**证明。** 沿路可依次积分 $p_1,p_2$ 和所得梯度形式，故局部势可以延到每一段。回来后 Hessian 未变，两份势相差仿射函数，梯度增量为常向量 $b=(\oint p_1,\oint p_2)$，所以第一式成立。沿路令 $g$ 为正在继续的梯度，仍有 $dg=(p_1,p_2)^{\mathsf T}$ 和 $d\Phi=g\cdot dx$。对基点 $x_0$，$x\cdot g$ 的增量是 $x_0\cdot b$，$\Phi$ 本身的增量是 $x_0\cdot b+c$。把乘积求导式写入 $M_\gamma=-\oint x\cdot dg$ 便得到 $c$。

这说明平衡是对每个小盘都可核对的性质，合力与合矩则允许绕孔后出现非零读数。它们不等于材料的应变相容性。即使全局 Airy 势存在，依据本构反推的应变仍要通过第七章的位移周期判据。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 把合矩的参考原点移到 $a\in\mathbb R^2$，求新合矩和原合矩的关系。闭路改成反向又怎样？

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 圆环 $1<|x|<2$ 中，在局部取 $\Phi=\vartheta/(2\pi)$，其中 $\vartheta$ 是极角。说明由它产生的应力为何单值，求沿逆时针圆周的 $F_\gamma,M_\gamma$。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 把上题的局部势改成 $\Phi=(b\cdot x+c)\vartheta/(2\pi)$。计算逆时针一圈的合力与合矩，并判断是否存在产生同一应力的全局单值势。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 取全局势 $\Phi=\log r$，$r=|x|$。求圆周上关于右法向的牵引，并直接积分核对合力、合矩皆为零。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 在圆环上，只检验一条绕孔一次的圆周为何足够？若应力延拓到两条边界，把它们都取区域在左的方向，力和矩周期怎样相关？

</div>
