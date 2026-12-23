# 第二十二章　普通结点的平滑方向与两支切线

同一个结点可以写成 $xy=0$，也可以先把两支的坐标分别放大再写成同样的式子。拿 $xy=\varepsilon c$ 描述一阶平滑时，换坐标会改那个系数 $c$，所以把它称为一个天然的数并不准确。本章先辨认 $c$ 所在的内在直线，再看不能平滑结点的向量场怎样沿正规化两边行走。这样下一章拼局部形变时，能分清「改变结点」和「移动粘合数据」各是什么。

## 22.1　完成环里怎样消掉非常数修正

本章在代数闭域 $k$ 上工作。普通结点 $p$ 的完成局部环是
$$
A=k[[x,y]]/(xy).
$$
令 $R=k[\varepsilon]/(\varepsilon^2)$。带标记的一阶完成形变是平坦的完备局部 $R$-代数，附有与 $A$ 的特殊纤维识别。小写 $x,y$ 是两条局部分支的参数；下文有时也用大写 $X,Y$ 记它们的一组提升。

**命题 22.1（局部一阶形变）。** 每份这样的形变皆可写成
$$
R[[X,Y]]/(XY-\varepsilon c),\qquad c\in k,
\tag{22.1}
$$
且固定特殊纤维的 $x,y$ 后，不同 $c$ 无标记同构。

**证明。** 取 $x,y$ 的完成局部提升，得到 $R[[X,Y]]$ 到形变环的满射：特殊纤维满射后，任何剩余误差在 $\varepsilon$ 倍中，再提升对应的特殊纤维余项即可。设核为 $I$。平坦性使 $I/\varepsilon I$ 识别成原方程理想 $(xy)$，故可取一条 $XY-\varepsilon F$ 生成它；因为 $\varepsilon^2=0$，该提升也生成整个 $I$。这是[第八章](08_flat_hypersurface_deformations_and_tjurina_space.md)的单方程计算在完成环里的版本。

将 $F$ 的特殊纤维系数按常数项与 $(X,Y)$ 的部分拆开，写 $F=c+Xu+Yv$。由 $\varepsilon^2=0$，替换 $X'=X-\varepsilon v$、$Y'=Y-\varepsilon u$ 得 $X'Y'=XY-\varepsilon(Xu+Yv)$，所以方程变成 (22.1)。这些替换模 $\varepsilon$ 是恒等，因平方零而可逆。反过来，(22.1) 平坦：若 $\varepsilon b$ 在原幂级数环中等于 $a(XY-\varepsilon c)$，模 $\varepsilon$ 后 $0=\overline a\,xy$，所以 $\overline a=0$。写 $a=\varepsilon a_1$，可知 $b-a_1XY$ 被 $\varepsilon$ 整除；在商里这等价于 $b$ 被 $\varepsilon$ 整除。由此乘 $\varepsilon$ 的核恰为 $\varepsilon$ 倍，正是双数底的平坦判据。

若一个保持标记的同构换 $X,Y$ 为 $X+\varepsilon v_1,Y+\varepsilon u_1$，乘积只会增加 $\varepsilon(xu_1+yv_1)$。在平坦环中 $\varepsilon$ 倍通过乘 $\varepsilon$ 识别回特殊纤维 $A$；比较其中的常数项得到 $c$ 不变。这也直接显示其 Jacobian 余核为 $A/(x,y)=k$。

## 22.2　换两支参数时，常数属于哪条线

记正规化为 $\nu:\widetilde C\to C$。在 $p$ 上方的两个点写成 $p^+,p^-$，它们可以在同一个或不同的连通分量上。局部平滑方向的直线不是带默认生成元的 $k$，而是
$$
S_p=T_{p^+}\widetilde C\otimes_k T_{p^-}\widetilde C .
\tag{22.2}
$$
具体地，以 $x$ 作正支参数、$y$ 作负支参数时，$c$ 对应 $c\,\partial_x\otimes\partial_y$。若重选保留支序的参数，写 $\widetilde x=xU(x)$、$\widetilde y=yV(y)$，令 $U(0)=a\ne0$、$V(0)=b\ne0$。取相同表达式作新提升，由 $XY=\varepsilon c$ 知乘积为 $\varepsilon c\,U(x)V(y)$，其平滑类的常数项为 $abc$。改变提升只添上一阶的 $(x,y)$ 项，对这个结果没有影响。同时切向基变为 $a^{-1}\partial_x,b^{-1}\partial_y$，所以张量不变。交换两条支只是交换两个张量因子。由此无论课本用哪一支先写，(22.2) 都给同一个内在方向。这里的局部比较只控制一阶；关于结点的多阶正式模型可对照[第九章](09_formal_morse_lemma_and_node_parameters.md)。

## 22.3　保结点的导子在每条支都消失

将 $A$ 识别为纤维积 $k[[x]]\times_k k[[y]]$：两份级数的常数相同。对连续 $k$-导子 $D$，写 $D(x)=(f(x),g(y))$、$D(y)=(h(x),\ell(y))$。由
$$
D(xy)=yD(x)+xD(y)=(xh(x),yg(y))=0,
$$
知 $g=h=0$，再由常数相同，得到 $f(0)=\ell(0)=0$；反之这两份向量场确实给一个导子。这里导子具有所需连续性，因为 Leibniz 公式使它把第 $n$ 次极大理想幂送进至少第 $n-1$ 次幂。因此它由两个生成元上的取值决定。

对一般约化射影结点曲线 $C$，记 $\Delta$ 为 $\widetilde C$ 上所有结点两支前像的和（每个前像一次），就有
$$
\mathcal T_C=\nu_*\bigl(\mathcal T_{\widetilde C}(-\Delta)\bigr).
\tag{22.3}
$$
在光滑处正规化是同构；在结点附近，正规化函数的条件正是两支剩余值相同，因此两边都在支点消失的向量场将下推函数保持在这个子层中，给出从右到左的自然映射。结点完成后，由上面的计算它是同构；两边都是有限型模，完成局部环忠实平坦，可以把同构读回原局部环。这里用到结点的正规化有限、其完成模型为两个正规支，标准背景见 [Stacks Project 的结点曲线条目](https://stacks.math.columbia.edu/tag/0C58)。特别地，单独选择一支上不消失的切方向，通常不是曲线的导子。

## 22.4　正规化也数出隐藏的亏格

设 $C$ 连通，有 $\delta$ 个结点与 $m$ 个正规化分量，分量的光滑亏格为 $g_i$。局部纤维积说明，从 $\nu_*\mathcal O_{\widetilde C}$ 到各结点的剩余值差的映射满射，核为 $\mathcal O_C$。所以
$$
0\longrightarrow\mathcal O_C\longrightarrow\nu_*\mathcal O_{\widetilde C}
\longrightarrow\bigoplus_{p\text{ 为结点}}k_p\longrightarrow0 .
\tag{22.4}
$$
同样可在完成中检验。正规化有限，因此直像计算同一上同调；两边取 Euler 示性数，用连通射影约化曲线的全局函数只有一个常数方向，得到算术亏格
$$
g_a(C)=\sum_i g_i+\delta-m+1.
\tag{22.5}
$$
后一项是连通对偶图的回路数，包含自环。若两条射影直线在两个不同点对接，$m=\delta=2$、各 $g_i=0$，得 $g_a=1$。每条支上的切线丛扣去两个标记点成为 $\mathcal O(0)$，所以曲线还有两个独立的无穷小自同构方向。这解释了为什么只满足「有结点」而不满足稳定性，后面不能直接套稳定维数。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 在 $k[[x,y]]/(xy)$ 中检查 $D(x)=x+x^2,D(y)=y^2$ 给出导子；证明规定 $D(x)=1,D(y)=0$ 却不能成为导子。将前者写成两个分支向量场。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 在特征零时把 $xy=\varepsilon c$ 的标记坐标改成 $\widetilde x=2y+y^2,\widetilde y=3x+x^2$。求新坐标下的平滑系数，并直接核对切线张量对应同一个元素。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 将一条射影直线的两个不同点识别成一个结点，求算术亏格以及切层的 $H^0,H^1$；解释正规化上的哪个向量方向在 $H^0$ 中留下。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 两条射影直线在三对不同点处粘为一条结点曲线。算其算术亏格和切层的 $H^0,H^1$，并判断有没有无穷小自同构。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 将 $xy+\varepsilon(xu+yv+c)=0$ 化成标准结点形变，其中 $u,v$ 为幂级数。求其平滑系数，以及它何时与平凡形变带标记同构。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十二章)
