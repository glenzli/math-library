# 第十八章　底概形不动时，向量丛怎样改过渡矩阵

前两章形变的是概形本身；现在固定底概形，只改它上面的向量丛。每张仿射图上的变形仍能选到平凡坐标，但旧的向量丛过渡矩阵未必是恒等。因此从不同图拿来的修正不能直接相加：必须先把它们运到同一张图。这一步正是自同态层进入形变分类的原因。射影直线的例子将说明，底概形的刚性和其上向量丛的刚性须分别检验。

## 18.1　局部基可以提升，旧过渡必须保留

设 $X$ 是域 $k$ 上分离的有限型概形，$E$ 是秩 $r$ 的向量丛，即局部自由秩 $r$ 的 $\mathcal O_X$-模。给定局部 Artin $k$-代数 $R$（剩余域是 $k$），只考虑固定底 $X_R=X\times_k\operatorname{Spec}R$ 上的秩 $r$ 向量丛 $E_R$ 及其特殊纤维到 $E$ 的标记。这里不允许更改 $X_R$，同构也须保持标记。取 $X$ 的有限有序仿射覆盖 $(U_i)$，各图都把 $E$ 平凡化；因为 $X$ 分离，各重交仍仿射。

在 $U_i=\operatorname{Spec}A_i$ 上，一个提升的向量丛是 $A_i\otimes_k R$ 上的有限投射模 $P$。把标记给定的一组基逐项抬升到 $P$，得自由模到 $P$ 的映射。模 $\mathfrak m_R$ 后是同构，故线性余核模 $\mathfrak m_R$ 为零；迭代 $\mathfrak m_R$ 的幂零性知余核为零。映射满且 $P$ 投射，故它分裂；模 $\mathfrak m_R$ 后仍分裂正合，核的还原为零，再用同一幂零性得核为零。于是平凡框架确可抬升。更一般地，若 $R'\twoheadrightarrow R$ 的核为 $I$，且已经指定 $E_{R'}$ 在 $R$ 上的一组平凡框架，把上面论证的 $\mathfrak m_R$ 换成 $I$，就可提升这个指定框架。

令 $g^0_{ij}$ 为固定的旧框架过渡，方向从图 $j$ 的坐标到图 $i$ 的坐标。在交集上有 $g^0_{ij}g^0_{j\ell}=g^0_{i\ell}$。一般 $R$ 上的过渡矩阵 $g_{ij}$ 还原为 $g^0_{ij}$，并满足同样的乘法关系；反之，满足关系的矩阵可把平凡模层按「局部截面经这些矩阵相等」拼成向量丛。

## 18.2　Čech 差分里为什么要先作共轭

在 $U_i$ 中，一个 $E$ 的自同态以矩阵表示。若其在 $U_j$ 内的矩阵是 $D$，则在交集的 $i$ 坐标内是
$$
\operatorname{Ad}_{ij}(D)=g^0_{ij}D(g^0_{ij})^{-1}.
$$
称 $\mathcal E nd(E)$ 为这些矩阵按共轭拼成的自同态层。用覆盖计算它的 Čech 复形时，每个交集上的量都可用第一个指标对应的图写出来。换到同一张图后，通常的交错差分是
$$
(\delta v)_{ij}=\operatorname{Ad}_{ij}(v_j)-v_i,\qquad
(\delta b)_{ij\ell}=\operatorname{Ad}_{ij}(b_{j\ell})-b_{i\ell}+b_{ij}.
$$
共轭的复合关系保证这是同一层的限制与差分，而不是另一种上同调。$\mathcal E nd(E)=E^\vee\otimes E$ 局部自由，故拟凝聚；仿射覆盖计算其层上同调（[Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)）。

**定理 18.1（一阶分类）。** 固定底概形时，$E$ 在双数 $k[\varepsilon]/(\varepsilon^2)$ 上的带标记形变由 $H^1(X,\mathcal E nd(E))$ 分类，平凡形变为零。任一这样形变的带标记自同构群是 $H^0(X,\mathcal E nd(E))$ 的加法群。

**证明。** 用抬升的框架写 $g_{ij}=(1+\varepsilon b_{ij})g^0_{ij}$，其中 $b_{ij}$ 在 $i$ 坐标中。由 $\varepsilon^2=0$，有
$$
g_{ij}g_{j\ell}
=(1+\varepsilon(b_{ij}+\operatorname{Ad}_{ij}(b_{j\ell})))g^0_{i\ell}.
$$
所以精确拼接等价于 $\delta b=0$。每个这样的 $b$ 都可定义过渡，因为 $1+\varepsilon b_{ij}$ 可用 $1-\varepsilon b_{ij}$ 求逆。换框架 $a_i=1+\varepsilon v_i$ 时，过渡改为 $a_i g_{ij}a_j^{-1}$，故 $b$ 替换成 $b-\delta v$。任一保持标记的同构都在这些局部框架中给出如此的 $a_i$，所以同构等价正是模去边界。相对自同构保持原过渡，故 $\delta v=0$；这就是一个全局自同态，而两个修正在双数底上按加法复合。$\square$

在这个分类下，取行列式丛的一阶映射由 $\mathcal E nd(E)\xrightarrow{\operatorname{tr}}\mathcal O_X$ 诱导。因为按行展开行列式，至多留一个 $\varepsilon$ 项，得到 $\det(1+\varepsilon b)=1+\varepsilon\operatorname{tr}(b)$；迹与共轭无关，所以确实给自同态层到函数层的映射。当 $E$ 已经是线丛时，这个自同态层本来就是 $\mathcal O_X$。

## 18.3　射影直线上仍有可变的向量丛

取 $X=\mathbf P^1_k$、$E=\mathcal O\oplus\mathcal O(2)$，用 $x=T_1/T_0$ 的图 $U_0$ 与 $w=x^{-1}$ 的图 $U_\infty$。旧过渡 $g^0_{0\infty}=\operatorname{diag}(1,x^2)$。共轭给对角元权零；矩阵 $(1,2)$ 元是 $\operatorname{Hom}(\mathcal O(2),\mathcal O)=\mathcal O(-2)$ 的截面，$(2,1)$ 元是 $\mathcal O(2)$ 的截面。对 $\mathcal O(a)$，交集上的 Laurent 系数中可被两张图提供的部分分别是 $k[x]$ 与 $x^a k[x^{-1}]$。所以唯一的一阶缺项来自 $\mathcal O(-2)$ 的 $x^{-1}$：
$$
H^1(X,\mathcal E nd(E))=k\,[x^{-1}E_{12}],
\qquad
\dim_k H^0(X,\mathcal E nd(E))=1+1+3+0=5 .
$$
其中 $E_{12}$ 表示第 $(1,2)$ 元为一的矩阵。该一阶方向的迹为零，故不能通过行列式丛发现它。射影直线作为概形没有一阶形变（第十六章），却承载这样的非平凡向量丛一阶形变。下一章问的是后者能否沿更厚的 Artin 底继续拼接。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 在 $\mathcal O\oplus\mathcal O(2)$ 的例子里，把 $w$ 图上的自同态 $D_\infty=w E_{12}+E_{21}$ 共轭成 $x$ 图的矩阵。分别说明两个非对角项为何都能来自 $w$ 图，却无法产生 $x^{-1}E_{12}$。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 对 $E=\mathcal O\oplus\mathcal O(a)$（$a\ge0$），计算 $H^1(\mathbf P^1,\mathcal E nd(E))$ 与 $H^0(\mathbf P^1,\mathcal E nd(E))$ 的维数，并写出 $a\ge2$ 时一阶方向的一组 Laurent 代表。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 把 $\mathcal O\oplus\mathcal O(2)$ 的旧过渡改为 $(1+\varepsilon x^{-1}E_{12})g^0_{0\infty}$。写出过渡矩阵的四个元素，验证丛的一阶形变非平凡，而它的行列式丛仍与平凡提升相同。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 在第十六章的光滑双覆盖曲线（本题记为 $C$）上取任一线丛 $L$。求其一阶形变空间以及每个一阶形变的相对自同构群，说明为什么这个答案与 $L$ 的次数无关，并给出使用交集函数 $x^{-1}y$ 的非平凡方向。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 若不要求核幂零，带指定旧框架的提升结论可能失效。用 $\mathbb Z\to\mathbb Z/5\mathbb Z$ 和秩一自由模找出一个明确的例子，并指明证明中失败的那一步。

</div>
