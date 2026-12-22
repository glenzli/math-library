# 第八章　超曲面的平坦形变与一阶空间

平面曲线 $xy=0$ 是两条交叉的轴。把方程改成 $xy+\varepsilon g(x,y)=0$ 后，$g$ 的哪些系数真的改变了曲线？先要排除另一种可能：新商环除了改方程，还偷偷丢了原来的自由方向。一个关于单方程的分解同时回答平坦性和坐标等价的问题。

## 8.1　提升一个方程不会丢掉模基

固定一个域 $k$。设 $R$ 是有限维局部交换 $k$-代数，极大理想为 $\mathfrak m$，带有指定的剩余映射 $R\to k$；设 $\mathfrak m^N=0$。记 $S=k[x_1,\ldots,x_n]$，$S_R=R[x_1,\ldots,x_n]$。若谈形式邻域，则用 $k[[x_1,\ldots,x_n]]$ 和 $R[[x_1,\ldots,x_n]]$，给后者 $(\mathfrak m,x_1,\ldots,x_n)$-进拓扑。因为 $R$ 在 $k$ 上有限维，即使在形式情形，也有模的等式 $S_R=R\otimes_k S$：对一组有限的 $k$-基逐个收集系数即可。

**引理 8.1（沿用原超曲面的模基）。** 设 $f\in S$ 非零且不是单位，$F\in S_R$ 还原为 $f$。若 $W$ 是 $fS$ 在 $S$ 中的一个 $k$-线性补空间，则商映射诱导同构
$$
R\otimes_k W\xrightarrow{\ \sim\ }S_R/(F)
$$
作为 $R$-模。特别地，$F$ 在 $S_R$ 中是非零因子，$S_R/(F)$ 平坦，其特殊纤维是 $S/(f)$。这里不说 $W$ 在乘法下封闭。

**证明。** $S$ 是整环，所以 $(h,w)\mapsto fh+w$ 给出 $S\oplus W\cong S$。张量上 $R$，得到一个 $R$-线性同构 $T_0$。把 $f$ 换成 $F$ 得到另一个映射 $T(h,w)=Fh+w$。在原域上它们相同，故 $D=T_0^{-1}T-\operatorname{id}$ 把整个定义域送入 $\mathfrak m$ 倍的定义域。由 $R$-线性，$D$ 把第 $j$ 个 $\mathfrak m$-幂送入下一幂，所以 $D^N=0$。于是 $T=T_0(1+D)$ 可逆，逆中只需有限和 $1-D+D^2-\cdots+(-D)^{N-1}$。单射说明 $Fh=0$ 蕴含 $h=0$，唯一分解说明取商时只剩 $R\otimes_k W$。自由模平坦；把系数还原到 $k$，关系正好变回 $f=0$。$\square$

这个证明不要求 $F$ 关于某个变量首一。若确有首一方向，可以用通常的除法直接找出 $W$。例如 $f=y^2-x^3$ 可取 $W=k[x]\oplus k[x]y$；即使添上某个系数在 $\mathfrak m$ 中的高次 $y$ 项，也可以沿用这组模基。

**定理 8.2（仿射超曲面的平坦形变仍由单方程给出）。** 令 $S=k[x_1,\ldots,x_n]$，并固定 $A=S/(f)$。设 $B$ 是平坦交换 $R$-代数，给定标记 $B/\mathfrak mB\cong A$。任取 $x_i$ 在 $B$ 中的提升便定义满射 $\Phi:S_R\to B$；存在一个还原为 $f$ 的 $F$，使 $\Phi$ 诱导带标记同构 $S_R/(F)\cong B$。

**证明。** 令 $C$ 为 $\Phi$ 的像。模 $\mathfrak m$ 后，生成元 $x_i$ 的像生成 $A$，故 $C+\mathfrak m B=B$。于是 $B/C=\mathfrak m(B/C)$；迭代 $N$ 次得到 $B=C$。原多项式 $f$ 的像在 $\mathfrak m B$ 中，可由某个 $G\in\mathfrak m S_R$ 提升，所以 $F=f-G$ 在核中。令 $D=S_R/(F)$，引理 8.1 给出平坦性及 $\bar D=A$，并已有诱导满射 $D\to B$，模 $\mathfrak m$ 是恒等。

对任一平坦 $R$-模 $M$，把理想包含 $\mathfrak m^j\hookrightarrow R$ 与 $M$ 张量，得到 $\mathfrak m^j\otimes_RM\cong\mathfrak m^jM$。对相邻两幂取商，得
$$
\mathfrak m^jM/\mathfrak m^{j+1}M
\cong (\mathfrak m^j/\mathfrak m^{j+1})\otimes_k(M/\mathfrak m M).
$$
后一式中底环可换成 $k$，因为第一个因子已被 $\mathfrak m$ 零化。故 $D\to B$ 在每层上都是同构。若核有非零元，取它所在的最后一个非零层，它的类不可能映成零。故核为零。$\square$

由此，固定原仿射超曲面后，检验存在性时可以写方程，不必逐项填写无限维的乘法表。下一步还需要检验两个方程是否只差一次换坐标。

## 8.2　双数上，坐标变化和方程单位分别消掉什么

设 $R=k[\varepsilon]/(\varepsilon^2)$。记 $\partial_i f=\partial f/\partial x_i$。对 $g\in S$ 令 $A_g=S_R/(f+\varepsilon g)$，标记是系数还原。记
$$
T_f=S/(f,\partial_1 f,\ldots,\partial_n f).
$$
该商通常称为 $f$ 的 Tjurina 代数；此处也用它的底层 $k$-向量空间记录一阶形变类。

**定理 8.3（一阶带标记等价）。** 对多项式情形，带标记的平坦交换 $R$-代数形变同构类由 $[g]\in T_f$ 一一参数化。对形式幂级数，结论同样分类上述单方程商之间的带标记连续 $R$-代数同构。这里将方程 $f$ 以及原坐标固定；不是把特殊纤维的任意自同构也除掉。

**证明。** 仿射形变都有所述表示，由定理 8.2；任一表示的平坦性由引理 8.1。给定 $A_g\to A_{g'}$ 的带标记同构，提升每个 $x_i$ 在目标商中的像。其还原和 $x_i$ 在 $S/(f)$ 中相同，所以可减去目标关系 $f+\varepsilon g'$ 的适当倍数，把提升改成 $x_i+\varepsilon a_i$。这在 $S_R$ 上给出代换 $\Psi$；形式情形下各代换值属于 $(\varepsilon,x_1,\ldots,x_n)$，故代换连续。$\Psi$ 是同构，其逆是 $x_i\mapsto x_i-\varepsilon a_i$，因为双数的二次项为零。

源关系在目标商中消失，故
$$
\Psi(f+\varepsilon g)=U(f+\varepsilon g')
$$
于 $S_R$ 中成立。还原给出 $f=\bar U f$，因此 $\bar U=1$。写 $U=1+\varepsilon b$。逐单项式展开并只取一次项，得到
$$
f+\varepsilon\Bigl(g+\sum_i a_i\partial_i f\Bigr)
=f+\varepsilon(g'+bf).
$$
于是 $g'-g=\sum_i a_i\partial_i f-bf$，两者在 $T_f$ 中相同。这一展开对幂级数也成立，因为每个有限次数截断只需有限个单项式。

反之，若 $g'-g$ 有上式的表达，取相应的代换和单位 $1+\varepsilon b$，两式完全相等，因此代换把两个主理想互换，给出所需同构。$\square$

不能漏掉 $f$ 这一项：乘单位不改变所定义的商环。若 $f$ 是加权齐次的，记单项式权重为 $\sum_i w_i\alpha_i$（$x^\alpha$ 的权重），同一非零权重为整数 $d$，则逐单项式得到 $d f=\sum_i w_i x_i\partial_i f$。若 $d$ 在 $k$ 中可逆，$f$ 可从生成元中去掉；在特征整除 $d$ 时不能靠这个等式去掉。

## 8.3　在几个具体方程上比较

**例 8.4（交叉轴、尖点和正则情形）。** 对 $f=xy$，$T_f=k[x,y]/(x,y)\cong k$。所以只须问 $g(0,0)$：含 $x$ 或 $y$ 的项全部是坐标变化能动到的方向。对 $f=y^2-x^3$ 且 $\operatorname{char}k\notin\{2,3\}$，偏导生成 $(x^2,y)$，已经包含 $f$，因此只剩 $1,x$ 两个方向。对 $f=y-h(x_1,\ldots,x_{n-1})$，$\partial_y f=1$，所以全部一阶变化都是平凡的。这三种情况反映的不是单项式的数目，而是偏导能覆盖哪些余项。

**例 8.5（多写一条关系会破坏平坦性）。** 令 $A=k[x]/(x^2)$，$B=R[x]/(x^2,\varepsilon x)$。它还原后同样是 $A$，但 $B$ 不平坦。若平坦，把包含 $(\varepsilon)\hookrightarrow R$ 与 $B$ 张量就应得到单射。利用 $(\varepsilon)\cong k$（$1$ 对应 $\varepsilon$），该箭头是 $B/\varepsilon B\to B,\ \bar b\mapsto\varepsilon b$。此处非零的 $\bar x$ 进入核。仅检验特殊纤维不够；引理 8.1 保证的是只提升原来的一个关系，不能把额外的幂零关系当作无影响的记号。

## 习题

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 设 $R=k[t]/(t^3)$，$B=R[x,y]/(x^2+txy+t^2y)$。给出它作为 $R$-模的一组基，并在这组基上写出 $x^3,x^4$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 对 $xy=0$，证明 $xy+\varepsilon g=0$ 带标记平凡的充要条件是 $g(0,0)=0$。给出显式双数代换，把 $xy+\varepsilon(x^2+y^2+xy+1)$ 送到 $xy+\varepsilon$。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 分别在特征 $2$ 和特征 $3$ 计算 $y^2-x^3$ 的 $T_f$，给出一组基，并说明在特征 $3$ 时为什么不能只商掉偏导。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 在特征零下令 $f=x^2+y^3+z^4$。给出 $T_f$ 的一组基。对 $g=xz+y^2z+z^3+yz^2$，找一个由这些基向量线性组合而成的代表，并写出实现等价的坐标代换。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 令 $R=k[\varepsilon]/(\varepsilon^2)$，$S=k[x_1,\ldots,x_n]$，$f\in S$ 非零非单位。设 $B=S_R/(f,\varepsilon h)$，$h\in S$。证明 $B$ 平坦当且仅当 $h\in(f)$，并说明该判定只依赖 $h$ 在特殊纤维中的类。

</div>
