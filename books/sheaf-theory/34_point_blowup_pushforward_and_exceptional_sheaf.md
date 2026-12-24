# 第三十四章　把平面一点吹起后，哪一份层是新增的

把一点替换成一条射影直线，几何上多了一整个方向空间；但原曲面的函数与层有没有随之改变，不能只从那条曲线的形状看出来。本章在吹起的两张仿射图中计算结构层推前。旧层的导出拉回仍完全记住原本的态射，却看不见一份支撑在例外曲线上的层。为了找到正确的那一份，要特别跟踪例外曲线上的线丛是 $-1$ 而不是 $+1$。

## 34.1　重叠图上一条 Laurent 单项式属于哪边

令 $X=\mathbf P^2_k$，$p\in X(k)$，$\pi:Y=\operatorname{Bl}_pX\to X$。在含 $p$ 的仿射图选坐标 $x,y$，令 $p=(0,0)$。吹起在这张图上由 $xT=yS$ 写在 $\mathbb A^2\times\mathbf P^1_{[S:T]}$ 中，因而有两张仿射图
$$
U_x=\operatorname{Spec}k[x,t],\quad y=xt,\qquad
U_y=\operatorname{Spec}k[u,y],\quad x=uy,
$$
其中 $t=T/S$、$u=S/T$。它们的交是 $\operatorname{Spec}k[x,t,t^{-1}]$，并有 $u=t^{-1}$、$y=xt$。离开原点，方向唯一，$\pi$ 是同构。

**命题 34.1（结构层推前）。** 自然单位给同构 $\mathcal O_X\simeq R\pi_*\mathcal O_Y$。

**证明。** 在上述仿射图上，$\pi_*\mathcal O_Y$ 与高阶推前由两图 Čech 复形计算。交图上的单项式 $x^a t^b$ 满足 $a\ge0$、$b\in\mathbb Z$。第一张图给出 $b\ge0$ 的所有这些单项式；第二张图的 $u^iy^j$ 写成 $x^j t^{j-i}$，给出 $b\le a$ 的所有这些单项式。因 $a\ge0$，每个 $b$ 都落在至少一边，故两图之差映射到交图的截面环是满射，一阶 Čech 上同调为零。共同截面由 $0\le b\le a$ 基元张成，而 $x^at^b=x^{a-b}y^b$，交恰为 $k[x,y]$。两图及其交仿射，没有更高项。在原仿射图的各基本开集上，这个复形是上述复形的相应局部化，所以这些结论给出所述层同构，不只是全局截面的巧合。其余开集离开 $p$，$\pi$ 为同构。$\square$

**推论 34.2（旧层的拉回全忠实）。** 导出拉回 $L\pi^*:D^b_{\rm coh}(X)\to D^b_{\rm coh}(Y)$ 全忠实。

**证明。** $X$ 上的有界相干复形是完美复形；在这里也可以用[第三十章](30_projective_plane_diagonal_and_beilinson_filtration.md)的生成结论，因为生成的线丛皆完美，取有限多个锥与移位保持完美。自然单位 $F\to R\pi_*L\pi^*F$ 对线丛可在其局部平凡化图上通过命题 34.1 直接核对；单位与有限直和、移位与三角相容，故由这些线丛的生成性对任意 $F$ 为同构。伴随 $L\pi^*\dashv R\pi_*$ 于是将两份拉回之间的态射同原来的态射识别，且对所有移位也成立。这里上推保持有界相干：相干性由 [Stacks Project，Proposition 30.19.1](https://stacks.math.columbia.edu/tag/02O5) 的适当态射推前定理给出，有界性可用上面两张仿射图的计算逐层检查。$\square$

## 34.2　例外曲线的那个负一次线丛

记 $i:E\hookrightarrow Y$ 为例外曲线。第一张图内它由 $x=0$ 给出，第二张图内由 $y=0$ 给出；故 $E\simeq\mathbf P^1_k$。交图上 $y=tx$，所以余法线丛的两局部生成元满足 $\overline y=t\overline x$，对应于 $\mathcal O_E(1)$ 的齐次标架变换。因此 $\mathcal O_Y(E)|_E=\mathcal O_E(-1)$。设
$$
T_E=i_*\mathcal O_E(-1).
$$
给有效 Cartier 除子 $E$ 的截断列张量 $\mathcal O_Y(E)$，得
$$
0\to\mathcal O_Y\longrightarrow\mathcal O_Y(E)
\longrightarrow T_E\to0.
\tag{34.1}
$$

**命题 34.3（例外对象及正交方向）。** 有
$$
R\operatorname{Hom}_Y(T_E,T_E)\simeq k[0],\qquad
R\pi_*T_E=0,\qquad
R\operatorname{Hom}_Y(L\pi^*F,T_E)=0
$$
对所有 $F\in D^b_{\rm coh}(X)$ 成立。

**证明。** 对 (34.1) 应用 $R\operatorname{Hom}_Y(-,T_E)$。从 $\mathcal O_Y(E)$ 到 $T_E$ 的导出 Hom 是 $R\Gamma(E,\mathcal O_E)$，因为逆扭转把 $-1$ 改成零；从 $\mathcal O_Y$ 到 $T_E$ 的导出 Hom 为 $R\Gamma(E,\mathcal O_E(-1))=0$。由三角得到第一式，且恒等对应零次的一个非零标量。第二式来自 $\pi i$ 将 $E$ 收为 $p$，其推前在 $p$ 处取 $R\Gamma(E,\mathcal O_E(-1))$。第三式是导出伴随的直接结果。$\square$

所以 $T_E$ 自己不是零对象，而所有从旧层拉回到它的态射都为零，连所有次数的扩张也如此。箭头方向不可换：下一章将出现从 $T_E$ 到旧层的非零一阶 Ext，并证明这一个例外对象已经补齐整个吹起的导出范畴。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 对交图的 $x^3t^2$、$x^2t^{-3}$、$x^2t^4$，分别判定它们来自哪张图的截面环，把能来自第二图的单项式换成 $u,y$ 并解释共同截面的那一项。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 用标架 $1/x,1/y$ 直接核对 $\mathcal O_Y(E)|_E$ 的变换因子，并说明从 $\mathcal O_Y\to\mathcal O_Y(E)$ 的余核为什么是 $T_E$。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 计算 $R\operatorname{Hom}_Y(\mathcal O_Y(E),T_E)$、$R\operatorname{Hom}_Y(\mathcal O_Y(-E),T_E)$。二者分别在哪个 Ext 次数非零？

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 借助 (34.1) 和 $0\to\mathcal O_Y(-E)\to\mathcal O_Y\to i_*\mathcal O_E\to0$，计算 $R\pi_*\mathcal O_Y(E)$ 和 $R\pi_*\mathcal O_Y(-E)$。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 记 $H=\pi^*\mathcal O_X(1)$。分别计算 $R\operatorname{Hom}_Y(H,\mathcal O_Y)$、$R\operatorname{Hom}_Y(\mathcal O_Y,H)$ 和 $R\operatorname{Hom}_Y(H,T_E)$。指出前两者为何来自平面直算而第三个不需计算 $H$ 自己的上同调。

</div>
