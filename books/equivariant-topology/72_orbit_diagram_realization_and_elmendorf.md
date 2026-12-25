# 第七十二章　从固定点轨道图重建等变同伦型

给二阶群 $C_2$ 设计一套固定点数据。忘掉群作用后，希望得到一个可缩空间，要求全群固定的点恰有两个。若让两个固定点沿唯一的限制箭头都指向单点，再把这两个关系直接做成粘合，结果只有一个固定点。自由可缩空间 $EC_2$ 的非约化悬挂可以保留两点，其中悬挂两极固定，其余点继承自由作用。本章给任意有限群的一张固定点轨道图构造这样的实现，并证明它在每个子群处给出所要求的弱同伦型。

## 72.1 把固定点及其限制作为同一张图

设 $G$ 为有限群，作用均在左边。使用[第二十章](20_orbit_categories_and_bredon_cellular_cohomology.md)的轨道范畴 $\mathcal O_G$，对象是左陪集集 $G/H$（$H\le G$），箭头是等变映射。记 $\iota:\mathcal O_G\to G\mathbf{sSet}$ 为协变函子，把轨道送到自身作为离散单纯 $G$ 集，箭头仍是原轨道映射。这里 $\mathbf{sSet}$ 的对象是从标准有限全序集 $[n]=\{0,\ldots,n\}$（$n\ge0$）及保序映射组成的范畴 $\Delta$ 到集合的反变函子。单纯 $G$ 集是每次均有 $G$ 作用、且单纯算子等变的单纯集。拓扑版本取紧生成 Hausdorff 空间以及其紧生成乘积。

**定义 72.1（固定点图与轨道图）。** 对单纯 $G$ 集 $X$，其固定点图是
$$
\Phi(X):\mathcal O_G^{\mathrm{op}}\longrightarrow\mathbf{sSet},
\qquad
\Phi(X)(G/H)=X^H=\operatorname{Map}_G(G/H,X).
\tag{72.1}
$$
右端逐单纯次数是到 $X_q$ 的等变映射的集合，以在单位陪集求值给出等式。箭头 $u:G/H\to G/K$ 沿着预合成把 $X^K$ 送到 $X^H$。若 $u(eH)=aK$，则上述映射在单位陪集的坐标中是 $x\mapsto ax$。一般轨道图 $D$ 是任意函子 $\mathcal O_G^{\mathrm{op}}\to\mathbf{sSet}$。允许空值，图的映射是自然变换。用拓扑空间取值时沿用同样的定义。

称单纯集映射为**弱等价**，若其几何实现对道路分支给双射，对每个基点的所有正次同伦群给同构。称轨道图映射为**逐项弱等价**，若其在每个轨道对象上的分量都是弱等价。称 $G$ 映射为**等变弱等价**，若对每个 $H\le G$，$X^H\to Y^H$ 都是弱等价。空固定集按道路分支的条件处理。图同构则要求各分量可逆为单纯集映射，且逆分量组成自然变换。

**命题 72.2（几何实现的固定点）。** 对单纯 $G$ 集 $X$，自然映射
$$
|X^H|\longrightarrow |X|^H
\tag{72.2}
$$
为同胚，并与轨道箭头的预合成相容。$|X|$ 有 $G$-CW 结构，每条 $q$ 维胞腔轨道由一个非退化 $q$ 单纯形的稳定子 $K$ 确定，具有特征圆盘 $G/K\times D^q$。

**证明。** 几何实现中的点唯一写成 $[x,t]$，其中 $x$ 非退化，$t$ 的重心坐标全部为正。这一标准坐标描述来自逐次去面和去退化，详见 [《代数拓扑与同伦论》第十三章 §13.2](https://github.com/glenzli/math-library/blob/4e424bfd7d3a7fe12658f447555e66127c606e8b/books/algebraic-topology/13_simplicial_sets_and_realization.md)。$h\in H$ 作用为 $[x,t]\mapsto[hx,t]$，而且 $hx$ 仍非退化。由唯一性，固定该点等价于固定 $x$。若一个 $H$-固定单纯形在 $X$ 中是低维单纯形的退化，沿退化满射的任一保序截面取面可恢复那个低维单纯形，故该低维单纯形也被 $H$ 固定。于是 $|X^H|$ 正是由固定的非退化单纯形组成的 CW 子复形。子复形的 CW 拓扑等于子空间拓扑，所以 (72.2) 为同胚。稳定一个非退化单纯形的群元保持其整个参数单形逐点不动，故胞腔轨道有上述特征圆盘。轨道箭头作用于单纯形坐标，取实现与这些作用交换。证毕。

## 72.2 直接取余端会在哪里合并固定点

沿用[第五十六章](56_bredon_homology_and_orbit_coends.md)平衡关系的方差。对轨道图 $D$，可在每个单纯次数取如下余端：
$$
L(D)=\left(\coprod_{O\in\mathcal O_G} O\times D(O)\right)\Big/\sim,\qquad
(u(x),a)\sim (x,D(u)a)
\tag{72.3}
$$
其中 $u:O\to P$、$x\in O$、$a\in D(P)_q$，商中左对写在 $P$ 的分量，右对写在 $O$ 的分量。$G$ 只作用于轨道坐标。一个从 $L(D)$ 到 $X$ 的 $G$ 映射等价于一族向 $X$ 求值的等变映射 $O\times D(O)\to X$，它们在 (72.3) 的两种代表上相合。这恰好是自然变换 $D\to\Phi(X)$。因此 $L$ 是 $\Phi$ 的左伴随。

**命题 72.3（直接粘贴的显式读数）。** 写 $A=G/\{1\}$，并取基点 $e\in A$。$L(D)$ 的底层单纯集自然同构于 $D(A)$，由右平移 $u_g:A\to A$ 诱导的左作用为 $g\cdot a=D(u_g)a$。

**证明。** 对 $x\in O$，令 $v_x:A\to O$ 为把 $e$ 送到 $x$ 的等变箭头。映射 $[x,a]\mapsto D(v_x)a$ 满足 (72.3)，因为 $v_{u(x)}=u\circ v_x$。其逆映射为 $a\mapsto[e,a]$，因为 (72.3) 给出 $[x,a]=[e,D(v_x)a]$。又有 $v_{gx}=v_x\circ u_g$，取 $D$ 后得到所述作用。右平移的复合 $u_h\circ u_g=u_{gh}$ 配上 $D$ 的逆变性，给出左作用的乘法律。证毕。

**例 72.4（指定两点却粘成一点）。** 取 $G=C_2$，记 $B=G/G$。取离散图 $D(A)=\{*\}$、$D(B)=\{p,q\}$，从 $D(B)$ 到 $D(A)$ 的限制为唯一映射，自同构在 $D(A)$ 上恒等。命题 72.3 给 $L(D)^G=\{*\}$。伴随产生的 $D(B)\to L(D)^G$ 把两点合并，在 $\pi_0$ 上已经失去一个分支。为保留它们，需要把箭头的数据做成单纯形，再以面公式记录原来的粘贴。

## 72.3 用箭头链替代直接粘贴

**定义 72.5（轨道图的两侧 bar）。** 记 $p,q\ge0$。对图 $D$，定义双单纯 $G$ 集
$$
B_{p,q}(D)=
\coprod_{O_0\xrightarrow{\alpha_1}O_1\to\cdots
                \xrightarrow{\alpha_p}O_p} O_0\times D(O_p)_q .
\tag{72.4}
$$
每个指标包括箭头本身。$G$ 作用于首轨道 $O_0$，图值在末轨道上，沿末箭头反向变化。竖直单纯算子只作用于 $D(O_p)$。水平第零面删除 $O_0$ 并将首坐标 $x$ 换成 $\alpha_1(x)$，中间面复合相邻箭头，最后一面删除 $O_p$ 并把值 $a$ 换成 $D(\alpha_p)a$。退化在指定对象插入一个恒等箭头。取对角单纯 $G$ 集 $R(D)$，即 $R(D)_n=B_{n,n}(D)$，其单纯算子在两个方向上同时作用。

一般地，对保序映射 $\theta:[p']\to[p]$，水平算子取子序列 $O_{\theta(0)},\ldots,O_{\theta(p')}$。首坐标沿原链推到 $O_{\theta(0)}$，末值沿 $O_{\theta(p')}\to O_p$ 拉回。各段箭头用复合，重号对应恒等。这一规则服从复合，且因 $D$ 的箭头都是单纯集映射，它同竖直算子交换，证明 (72.4) 给出双单纯结构。$R$ 在自然变换上的作用是逐项把末值送到新图值，因而是函子。

固定 $S=G/H$。由于 $G$ 只作用在 $O_0$，$R(D)^H_n$ 的一个单纯形可写为
$$
\bigl(S\xrightarrow{\xi}O_0\xrightarrow{\alpha_1}\cdots
       \xrightarrow{\alpha_n}O_n,\ a\in D(O_n)_n\bigr),
\tag{72.5}
$$
其中 $(O_0)^H$ 已用单位陪集识别为 $\operatorname{Hom}(S,O_0)$。把 $a$ 沿整条链拉回，得到
$$
\eta_D(S):R(D)^H\longrightarrow D(S),\qquad
(\xi,\alpha_1,\ldots,\alpha_n,a)\longmapsto
D(\alpha_n\circ\cdots\circ\alpha_1\circ\xi)(a).
\tag{72.6}
$$
这个公式同单纯算子交换，因为在改变末对象时，剩余的拉回与已实施的拉回复合成原拉回。沿轨道箭头 $S'\to S$，固定点限制将 $\xi$ 与该箭头预合成。故 (72.6) 组成自然的图映射 $\eta_D:\Phi R(D)\to D$。

**命题 72.6（固定分量的收缩）。** 每个 $\eta_D(S)$ 都是单纯同伦等价。它有逐对象的截面，将 $a\in D(S)_n$ 送到所有对象都是 $S$、所有箭头均为恒等的单纯形，末值为 $a$。

**证明。** 记该截面为 $\sigma_S$。依定义 $\eta_D(S)\sigma_S=\operatorname{id}$。为构造 $\sigma_S\eta_D(S)$ 到恒等的同伦，给 (72.5) 配一个 $\Delta[1]$ 的 $n$ 单形，即保序映射 $\tau:[n]\to[1]$。对每个满足 $\tau(i)=0$ 的前缀位置，把 $O_i$ 换成 $S$。只要前缀非空，前缀内部和首标 $\xi$ 均取恒等。若有未替换的位置，从新前缀跨到第一个原对象 $O_j$ 的箭头取原复合 $S\to O_j$，末值仍为 $a$。若所有对象都被替换，末值取 (72.6) 的读数。若 $\tau$ 恒为一，保留 (72.5) 原样。

为检验这是单纯映射 $R(D)^H\times\Delta[1]\to R(D)^H$，沿任意保序索引取子序列。删去中间位置时复合的箭头仍是原链的复合。删去原来的末位置时，末值沿被删的一段拉回。若取子序列以后剩余位置全被替换，这次拉回与前缀到新末位置的拉回正好合成为 (72.6)。删去全部替换位置时，新首标就是沿原链推到第一个保留位置的复合。重复的位置引入恒等箭头。因此先按 $\tau$ 替换再取子序列，与先取子序列再按限制的 $\tau$ 替换相同。系数单纯算子也与拉回交换。两端 $\tau\equiv0$、$\tau\equiv1$ 分别给 $\sigma_S\eta_D(S)$ 和恒等，故为所需同伦。证毕。

这条同伦在几何实现上给普通同伦：对任一单纯集 $Z$，$|Z\times\Delta[1]|\cong |Z|\times[0,1]$。标准 $q$ 单形的棱柱由 $q+1$ 个按顶点顺序排列的单形三角剖分，退化与面上的剖分相容，因而逐单形粘贴得到这个同胚。这里选择的截面只用于证明每个分量的同伦型，定理所用的自然图映射是 (72.6)。

## 72.4 从逐项比较得到固定点图实现定理

**定理 72.7（有限群的 Elmendorf 实现）。** 对有限群 $G$，任意轨道图 $D$ 都有自然的逐项弱等价 $\Phi R(D)\to D$。对任意单纯 $G$ 集 $X$，存在自然的等变弱等价 $R\Phi(X)\to X$。分别把两类范畴的等变弱等价和逐项弱等价形式地变为可逆态射，$\Phi$ 与 $R$ 在所得范畴上互逆至自然同构。

**证明。** 第一条由命题 72.6。对第二条，在 (72.4) 的对角次数 $n$，若末值 $a$ 是等变映射 $O_n\to X_n$，定义
$$
\varepsilon_X:R\Phi(X)\longrightarrow X,\qquad
(x,\alpha_1,\ldots,\alpha_n,a)
\longmapsto a\bigl((\alpha_n\circ\cdots\circ\alpha_1)(x)\bigr).
\tag{72.7}
$$
评价和轨道箭头等变，且同水平首端推送、末端预合成及竖直单纯算子交换，所以这是自然的单纯 $G$ 映射。在 $H$ 固定点上，写 $x=\xi(eH)$，(72.7) 就是 $\eta_{\Phi(X)}(G/H)$ 在单位陪集的读数。故每个固定分量都是弱等价。

若 $D\to E$ 是逐项弱等价，自然性给出由 $\Phi R(D)\to D$、$\Phi R(E)\to E$ 和该映射组成的交换方块。逐项用弱等价的二取三性质，得 $\Phi R(D)\to\Phi R(E)$ 也是逐项弱等价，故 $R(D)\to R(E)$ 为等变弱等价。$\Phi$ 依定义将等变弱等价送到逐项弱等价。于是两函子都能通过局部化的泛性质下降。自然的 (72.6)、(72.7) 在局部化后成为自然同构，给出所述范畴等价。证毕。

**外部输入定理（奇异单纯集的实现）。** 对紧生成 Hausdorff 空间 $Y$，奇异单纯集 $\operatorname{Sing}Y$ 的 $q$ 单形是连续映射 $|\Delta[q]|\to Y$。标准评价 $|\operatorname{Sing}Y|\to Y$ 是自然弱同伦等价。见 [Goerss–Jardine, Simplicial Homotopy Theory, I.11, Theorem 11.4 前的评价比较](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Goerss-Jardine2.pdf#page=78)。

对拓扑空间值的图 $T$，先逐项取 $\operatorname{Sing}$，然后取 $|R(\operatorname{Sing}T)|$。由 (72.2)、(72.6) 和评价得到从这个空间的固定点图到 $T$ 的逐项弱等价。反向对 $G$ 空间 $Y$，有 $(\operatorname{Sing}Y)^H=\operatorname{Sing}(Y^H)$：奇异单形被逐点固定，恰表示它的整个像落在固定集。于是 (72.7) 与评价给 $|R(\operatorname{Sing}\Phi(Y))|\to Y$ 的等变弱等价。这给出同样的拓扑局部化结论，并且实现空间具有命题 72.2 的良性 $G$-CW 结构。本章的有限群模型可与 [Elmendorf, Systems of Fixed Point Sets, 1983, Theorem 1 与 §3](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/elmendorf-fixed.pdf#page=2) 的原始拓扑 bar 构造对照。

在例 72.4 中可另取一个直观实现。令 $EC_2$ 为对象集 $C_2$、任意两对象之间恰有一条箭头的范畴的 nerve 的实现。左平移在每个单形上自由。选任一对象作终对象，沿到它的唯一箭头给恒等函子到常值函子的自然变换，其 nerve 把空间收缩为一点。非约化悬挂 $\Sigma EC_2$ 在离开两极处保留自由作用，两极由全群固定，整个悬挂因 $EC_2$ 可缩而可缩。固定点图到例 72.4 的 $D$ 在自由轨道上把悬挂压到一点，在全群轨道上把两极分别标成 $p,q$。它与限制箭头相容，并在两处都是弱等价。这里同一个底层弱同伦型允许实现两点的全群固定空间，正是固定点图需要记录的额外数据。

## 习题

[查看本章题解](SOLUTIONS.md#第七十二章)

<div data-mb-exercise="ch72-ex01" data-mb-answer="ch72-ex01-answer">

**练习 72.1。** 取 $G=C_4=\langle g\rangle$、$H=\langle g^2\rangle$，令 $A=G/\{1\}$、$B=G/H$、$C=G/G$。对离散 $G$ 集 $X=B$ 写出三处固定点。令 $u:A\to B$ 把 $e$ 送到 $H$，比较 $\Phi(X)(u)$ 和 $\Phi(X)(u\circ u_g)$，其中 $u_g:A\to A$ 为右平移。写出预合成 $u_g$ 对两条 $A\to B$ 箭头的作用。

</div>

<div data-mb-exercise="ch72-ex02" data-mb-answer="ch72-ex02-answer">

**练习 72.2。** 给定 (72.5) 的二单纯形，简记为 $(\xi,\alpha,\beta,a)$。在对角 bar 中写出三个面并说明各末值所属的集合。验证 $\eta_D(S)$ 与第零面和最后一面交换。

</div>

<div data-mb-exercise="ch72-ex03" data-mb-answer="ch72-ex03-answer">

**练习 72.3。** 令 $P_K(O)=\operatorname{Hom}_{\mathcal O_G}(O,G/K)$ 为离散可表图。构造 $R(P_K)\to G/K$ 的等变截面。对给定的 $\tau:[n]\to[1]$，利用末端箭头把满足 $\tau(i)=1$ 的后缀换成 $G/K$，证明该评价是 $G$-单纯同伦等价。

</div>

<div data-mb-exercise="ch72-ex04" data-mb-answer="ch72-ex04-answer">

**练习 72.4。** 取 $G=C_2$。设两张离散图在自由轨道上都取 $\{a,b\}$，自同构均平凡，在全群轨道上都取 $\{p,q\}$。第一张的限制将 $p,q$ 都映到 $a$，第二张将其分别映到 $a,b$。证明这两张图之间连逐项弱等价的折线也无法连通。它们的实现给什么结论？

</div>

<div data-mb-exercise="ch72-ex05" data-mb-answer="ch72-ex05-answer">

**练习 72.5。** 设 $\mathcal F$ 是对子群与共轭封闭的一族子群。令 $D_{\mathcal F}(G/H)=*$ 当 $H\in\mathcal F$，否则取 $\varnothing$。给出 $\mathcal O_G^{\mathrm{op}}$ 上的箭头并证明是函子。求 $|R(D_{\mathcal F})|^H$ 的同伦型。取 $\mathcal F=\{\{1\}\}$ 时，解释为何这是自由可缩的 $G$ 空间。

</div>
