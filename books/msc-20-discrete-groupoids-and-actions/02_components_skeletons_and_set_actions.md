# 第二章　每个分支怎样由一个代表对象恢复

在共轭作用群胚里，三条换位属于同一个分支。选定其中一条以后，可以把其余换位和它之间的运输箭头先记下来。任意一条旧箭头就能沿着这两端的运输，变成代表对象上的一个自同构。这个办法既能整理整个群胚，也能回答一个实际的重建问题。若只给出代表对象上的集合与稳定子作用，能否恢复原来每个对象上的集合和每条箭头的作用？

## 2.1　把箭头运回代表对象

沿用[第一章](01_discrete_groupoids_and_action_arrows.md)的复合约定。设 $\mathcal G$ 是小群胚。为每个连通分支 $C$ 选一个代表对象 $b_C$，并对其中每个 $x$ 选一条运输箭头

$$
u_x:b_C\longrightarrow x,\qquad u_{b_C}=1_{b_C}.
$$

对一般小群胚可以使用选择公理作这些选择。记 $b(x)=b_C$，$H_b=\operatorname{Aut}_{\mathcal G}(b)$。对任意 $a:x\to y$，$x,y$ 在同一分支，因而

$$
r_u(a)=u_y^{-1}a u_x\in H_{b(x)}
$$

是从代表对象回到自己的箭头。

**命题 2.1（连通分支的直接积表示）。** 设 $C$ 是一个连通分支，$b$ 为其代表对象，$X_C$ 为其对象集合。选取以上运输箭头后，$C$ 与 $\mathbf B H_b\times\mathcal P(X_C)$ 同构。给定 $x,y\in X_C$，同构在箭头上的坐标是

$$
a:x\to y \longmapsto \bigl(r_u(a),(y,x)\bigr).
$$

**证明。** 直接积群胚的对象是两个因子对象的有序对，这里可写成 $x$，因为第一因子只有一个对象。其箭头也逐坐标复合。对 $a:x\to y$、$c:y\to z$，

$$
r_u(ca)=u_z^{-1}ca u_x
=(u_z^{-1}c u_y)(u_y^{-1}a u_x)=r_u(c)r_u(a).
$$

并且 $r_u(1_x)=1_b$，所以给出的映射是函子。对任何 $h\in H_b$ 和 $x,y\in X_C$，反向公式是 $(h,(y,x))\mapsto u_yh u_x^{-1}$，和原公式互逆。对象上的映射也是双射，所以得到同构。$\square$

若固定代表对象，更换为 $u'_x:b_C\to x$，令 $k_x=(u'_x)^{-1}u_x\in H_{b(x)}$，那么

$$
r_{u'}(a)=k_y\,r_u(a)\,k_x^{-1}.
$$

这是将 $u_x=u'_x k_x$ 与 $u_y=u'_y k_y$ 代入得到的公式。它给出两个坐标同构之间的逐对象比较。一般地，若 $F,F'$ 是两个函子，**自然同构**从 $F$ 到 $F'$ 由每个对象上的同构 $\eta_x:F(x)\to F'(x)$ 构成，并要求对任意 $a:x\to y$ 有 $\eta_y F(a)=F'(a)\eta_x$。这里的自然同构分量就是 $(k_x,(x,x))$，因为上式恰给出这一关系。

## 2.2　去掉重复对象，保留对象群

若两个范畴之间有函子 $F$ 与反向函子 $J$，且 $JF$ 和 $FJ$ 分别自然同构于相应的恒等函子，称这两个范畴**等价**。这样的 $J$ 称为拟逆。若能让两个复合都等于恒等函子，则两个范畴同构。

**定理 2.2（骨架与等价分类）。** 取 $\mathcal G$ 中由所有 $b_C$ 作为对象的全子群胚 $\mathcal S$，即保留这些对象之间的全部箭头。则 $\mathcal S$ 是群胚的一个骨架，并有

$$
\mathcal S\cong\bigsqcup_{C\in\pi_0(\mathcal G)}\mathbf B H_{b_C},
\qquad
\mathcal G\simeq\mathcal S .
$$

两个小群胚等价，当且仅当其分支之间有双射，且对应分支的代表对象群同构。

**证明。** 两个不同的代表对象属于不同分支，相互之间没有箭头，因此 $\mathcal S$ 正是所写的单对象群胚的不交并。它在每个对象同构类中保留一个对象，这就是骨架的含义。

令 $i:\mathcal S\to\mathcal G$ 为包含函子。用 $r:\mathcal G\to\mathcal S$ 表示 $x\mapsto b(x)$、$a\mapsto r_u(a)$。命题 2.1 的复合计算说明 $r$ 是函子，且 $ri=\operatorname{id}_{\mathcal S}$，因为 $u_{b_C}=1_{b_C}$。从 $ir$ 到 $\operatorname{id}_{\mathcal G}$ 的自然同构在 $x$ 处取 $u_x:b(x)\to x$。自然性就是 $a u_x=u_y r_u(a)$。因此包含给出范畴等价。若只更换运输箭头，两个 $r$ 之间的自然同构在 $x$ 处正是上节的 $k_x$。

现在设 $F:\mathcal G\to\mathcal H$ 给出范畴等价，$J$ 是其拟逆，记自然同构为 $\eta:JF\to\operatorname{id}_{\mathcal G}$ 与 $\epsilon:FJ\to\operatorname{id}_{\mathcal H}$。在对象同构类集合上，两个函子诱导的映射互逆，因为自然同构在每个对象处给出一条同构箭头。$F$ 也在每个箭头集上给出双射。若 $F(a)=F(a')$，先用 $J$，再用 $\eta$ 的自然性，得到 $a=a'$。同理 $\epsilon$ 的自然性说明 $J$ 在每个箭头集上单射。对 $c:F(x)\to F(y)$，定义 $a=\eta_y J(c)\eta_x^{-1}$。由 $\eta$ 的自然性，

$$
JF(a)=\eta_y^{-1}a\eta_x=J(c).
$$

因 $J$ 单射于对应箭头集，得 $F(a)=c$。特别地，$F$ 给出相应对象群的同构。若另选代表对象，用命题 1.1 的共轭即可在同一分支内比较对象群。

反过来，若分支双射且原选代表对象群逐个同构，各骨架的不交并因而同构。将两边各自的包含函子及其拟逆与此骨架同构复合，便得到群胚之间的等价。$\square$

## 2.3　每个对象上的集合也能恢复

一个群胚的**集合值作用** $S$ 给每个对象 $x$ 一个集合 $S_x$，给每条箭头 $a:x\to y$ 一个映射 $S(a):S_x\to S_y$，满足

$$
S(1_x)=\operatorname{id}_{S_x},\qquad S(ca)=S(c)S(a).
$$

因箭头可逆，$S(a^{-1})$ 是 $S(a)$ 的反函数。这就是协变函子 $\mathcal G\to\mathbf{Set}$。两个作用之间的映射是一个自然变换，即映射族 $f_x:S_x\to T_x$，满足 $f_y S(a)=T(a)f_x$。分量不必双射才能成为作用之间的映射。

**定理 2.3（从对象群的作用恢复整个作用）。** 固定每个分支的代表对象。把集合值作用限制到这些代表对象，就给出作用范畴的等价

$$
\mathbf{Set}^{\mathcal G}\simeq
\prod_{C\in\pi_0(\mathcal G)} H_{b_C}\text{-}\mathbf{Set},
$$

其中右边由各 $H_{b_C}$ 的左作用及等变映射组成。为每个对象选运输箭头后，可以写出反向构造和比较不同选择的自然同构。

**证明。** 对作用 $S$，限制到 $S_b$ 并让 $h\in H_b$ 通过 $S(h)$ 作用，给出一个左 $H_b$-集合。作用之间的自然变换限制到这些对象就给出等变映射。记这个限制函子为 $R$。

反向地，给定每个 $H_b$ 的左作用 $A_b$，定义 $E_u(A)_x=A_{b(x)}$，让箭头 $a:x\to y$ 按 $r_u(a)$ 的左作用送 $E_u(A)_x$ 到 $E_u(A)_y$。这是协变作用，因为 $r_u(ca)=r_u(c)r_u(a)$。给定各 $A_b$ 之间的等变映射，在 $x$ 处采用 $b(x)$ 那一项即可，它与每条箭头的作用交换。这样得到反向函子 $E_u$。由于代表对象上的运输箭头是恒等，有 $RE_u=\operatorname{id}$。

对作用 $S$，从 $E_uR(S)$ 到 $S$ 的自然同构在 $x$ 处为

$$
S(u_x):S_{b(x)}\longrightarrow S_x.
$$

它是双射，且 $S(a)S(u_x)=S(u_y)S(r_u(a))$，证明沿箭头的自然性。给定作用之间的自然变换 $f:S\to T$，在箭头 $u_x$ 处的条件正是 $f_x S(u_x)=T(u_x)f_{b(x)}$，所以这一同构也自然地依赖于 $S$。由此 $E_u$ 是 $R$ 的拟逆。

若保留代表对象，只改变运输箭头为 $u'_x$，从 $E_u(A)$ 到 $E_{u'}(A)$ 的自然同构在 $x$ 处取 $s\mapsto k_x\cdot s$，其中 $k_x=(u'_x)^{-1}u_x$。因为 $k_y r_u(a)=r_{u'}(a)k_x$，两种顺序送出的结果相同，且等变映射与这些分量交换。

若改用代表对象 $b'_C$，对每个分支选 $\sigma_b:b_C\to b'_C$。用共轭识别对象群，即 $h'\in H_{b'_C}$ 在原集合 $A_b$ 上通过 $\sigma_b^{-1}h'\sigma_b$ 作用。对一个原有作用 $S$，此时 $S(\sigma_b):S_b\to S_{b'_C}$ 给出两种限制的等变同构，因为 $S(h')S(\sigma_b)=S(\sigma_b)S(\sigma_b^{-1}h'\sigma_b)$。它对 $S$ 自然，由作用之间的自然变换在 $\sigma_b$ 处的条件可知。若还选择 $u'_x:b'_C\to x$ 作反向构造，则从旧构造到新构造的分量在底层集合 $A_b$ 上为

$$
s\longmapsto\bigl(\sigma_b^{-1}(u'_x)^{-1}u_x\bigr)\cdot s .
$$

括号内是 $b\to b$ 的箭头。设 $a:x\to y$，将其作用与这个分量按两种次序复合，得到的群元素都是 $\sigma_b^{-1}(u'_y)^{-1}a u_x$，因为中间的 $u_yu_y^{-1}$ 或 $u'_x(u'_x)^{-1}$ 消去。每个分量都是某个 $H_b$ 元素所作的作用，也就与等变映射交换。这些分量给出所述自然同构。$\square$

## 习题

<div data-mb-exercise="gpd-02-conjugation-skeleton">

**2.1　给 $S_3$ 的共轭群胚选一个骨架。** 用例 1.4 写出骨架。在换位分支取 $b=(12)$，令从 $b$ 到 $(23)$ 的运输箭头由 $(123)$ 给出。若从 $b$ 到 $(23)$ 的另一条箭头由 $(13)$ 给出，求它在骨架中的 $r_u$ 值。

</div>

<div data-mb-exercise="gpd-02-equivalent-not-isomorphic">

**2.2　对象数能否由等价恢复。** 比较 $\mathbf B C_2$ 与 $\mathbf B C_2\times\mathcal P(\{x,y\})$。证明它们等价，并判断它们是否同构。

</div>

<div data-mb-exercise="gpd-02-explicit-transport-change">

**2.3　换一条运输以后。** 在 $\mathbf B C_3\times\mathcal P(\{x,y\})$ 中，以 $x$ 为代表，将模 $3$ 的元素写作箭头的群坐标。先取 $u_y$ 的群坐标为 $0$，再取 $u'_y$ 的群坐标为 $1$，并在 $x$ 处都取恒等。对一条群坐标为 $k$ 的 $a:x\to y$，求 $r_u(a),r_{u'}(a)$。令 $C_3$ 通过平移作用在 $\mathbb Z/3\mathbb Z$ 上，写出两个重建作用之间在 $x,y$ 处的自然同构分量，并对 $a$ 验证自然性。

</div>

<div data-mb-exercise="gpd-02-pair-groupoid-actions">

**2.4　对象对群胚只需一个集合。** 设 $X$ 非空，固定 $b\in X$。证明 $\mathcal P(X)$ 的任意集合值作用与一个处处取同一集合、每条箭头都作恒等的作用自然同构。再说明两个这样的常值作用之间的所有映射如何由一条集合映射给出。

</div>

<div data-mb-exercise="gpd-02-regular-action-automorphisms">

**2.5　左正则作用的自同构。** 在连通群胚上，从一个代表对象的群 $H$ 的左正则作用 $H\curvearrowright H$ 重建集合值作用。证明该作用的自然自同构都由代表对象处的右乘 $r_a(h)=ha$ 唯一决定。计算 $r_a\circ r_b$，并给出自然自同构群与 $H^{\mathrm{op}}$ 的关系。

</div>
