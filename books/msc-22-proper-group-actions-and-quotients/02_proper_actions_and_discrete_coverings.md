# 第二章　用紧输运子找到覆盖的片

在实直线上作整数平移时，一个有界区间只会和有限个自己的平移相交。缩小区间以后，还可以除去剩余的相交，得到圆周上一小段的各个互不相交的提升。若允许任意局部紧群作用，第一步应由紧输运子来表达。本章证明这个条件如何保证轨道关系闭，再精确说明哪些额外条件使商投影成为覆盖。

## 2.1　从两个紧集读出一个群参数集合

设 $G$ 为局部紧 Hausdorff 拓扑群，$X$ 为非空局部紧 Hausdorff 空间，且 $G$ 连续左作用在 $X$ 上。这里局部紧指每点有紧邻域。定义

$$
\Phi:G\times X\longrightarrow X\times X,\qquad
\Phi(g,x)=(gx,x).
$$

本章称一个连续映射是**真映射**，如果任意紧集的逆像都是紧集。若 $\Phi$ 为真映射，称这个作用为**真作用**。$\Phi$ 记录一次移动的起点与终点。与此同时，对 $A,B\subseteq X$ 定义从 $A$ 到 $B$ 的**输运子**

$$
T(A,B)=\{g\in G:gA\cap B\ne\varnothing\}.
$$

这个集合忘掉被移动的具体点，只保留可能的群元素。若 $K$ 紧且 $L$ 闭，则 $T(K,L)$ 闭。确实，它是闭集 $\{(g,k)\in G\times K:gk\in L\}$ 在 $G$ 中的投影。沿紧因子 $K$ 投影保闭，由[第一章](01_compact_actions_and_orbit_spaces.md)引理 1.2 可知。

**定理 2.1（紧输运子判据）。** 在以上假设下，下面三项等价。

1. $G$ 在 $X$ 上的作用是真作用。
2. 对任意两个紧集 $K,L\subseteq X$，$T(K,L)$ 是 $G$ 中的紧集。
3. 对任意 $x,y\in X$，存在开邻域 $U\ni x,V\ni y$，使 $T(U,V)$ 在 $G$ 中的闭包紧。

**证明。** 若作用真，$\Phi^{-1}(L\times K)$ 紧。这个逆像记录了起点落在 $K$、终点落在 $L$ 的移动。向 $G$ 投影正好得到 $T(K,L)$，它是紧集的连续像。

反过来，若所有紧集的输运子紧，设 $C\subseteq X\times X$ 紧，$L$ 和 $K$ 分别为第一和第二投影。则

$$
\Phi^{-1}(C)\subseteq T(K,L)\times K.
$$

右边紧。因 $X\times X$ Hausdorff，$C$ 闭，故 $\Phi^{-1}(C)$ 在这个紧子空间里闭，也就紧。于是作用真。

现在若 2 成立，对 $x,y$ 取紧邻域 $K,L$，在其中各取一个开邻域 $U,V$。$T(U,V)$ 包含于紧集 $T(K,L)$，后者在 Hausdorff 群 $G$ 中闭，所以前者的闭包紧。若 3 成立，对紧集 $K,L$，用 3 中的乘积邻域 $U\times V$ 覆盖 $K\times L$，选有限子覆盖。任何 $g\in T(K,L)$ 都有 $k\in K$ 使 $gk\in L$，因此 $(k,gk)$ 落在某个 $U\times V$ 中，$g$ 属于对应的 $T(U,V)$。故 $T(K,L)$ 包含在这些输运子的闭包的有限并中。已证 $T(K,L)$ 闭，故它紧。若有一个紧集为空，输运子为空集，结论照样成立。$\square$

特别是紧群 $G$ 的作用满足条件 2，因为 $T(K,L)$ 是闭集而 $G$ 紧。若 $G$ 为离散群，则它的紧集恰为有限集，因为可用单点开集覆盖。这时条件 2 就是每两个紧集只有有限个输运元素。

## 2.2　真作用怎样把轨道关系闭起来

**引理 2.2（真映射在局部紧目标上保闭）。** 设 $f:Z\to Y$ 连续，$Y$ 局部紧且 Hausdorff。若每个紧集的逆像紧，则 $f$ 是闭映射。

**证明。** 取闭集 $F\subseteq Z$ 与 $y\notin f(F)$，再取 $y$ 的紧邻域 $C$。$F\cap f^{-1}(C)$ 闭于紧集 $f^{-1}(C)$，因此紧。其像紧且在 $Y$ 中闭，且这个像正是 $f(F)\cap C$。从 $C$ 的内部去掉这个闭集，便得到 $y$ 的一个开邻域，与 $f(F)$ 不交。$\square$

**定理 2.3（真作用的商与单条轨道）。** 若作用真，则轨道关系 $R$ 闭，$G\backslash X$ 局部紧且 Hausdorff。每个稳定子 $G_x$ 紧，每条轨道 $Gx$ 在 $X$ 中闭，且 $G/G_x\to Gx$、$gG_x\mapsto gx$ 是同胚。

**证明。** $X\times X$ 局部紧且 Hausdorff，因为点的紧邻域可取两个紧邻域的积。引理 2.2 说明 $\Phi$ 闭，故其像 $R$ 闭。命题 1.1 给出商空间 Hausdorff，轨道投影仍为开映射。取 $x$ 的紧邻域 $K$ 及开集 $x\in U\subseteq K$，则 $q(K)$ 是 $q(x)$ 的紧邻域，因为它含有开邻域 $q(U)$。稳定子等于 $T(\{x\},\{x\})$，由定理 2.1 为紧集。

设 $\omega_x:G\to X$、$\omega_x(g)=gx$。对任意紧集 $L\subseteq X$，$\omega_x^{-1}(L)$ 与 $\Phi^{-1}(L\times\{x\})$ 通过 $g\mapsto(g,x)$ 同胚，故为紧集。再用引理 2.2，$\omega_x$ 是闭映射，其像 $Gx$ 闭。映射 $G/G_x\to Gx$ 连续且双射，与第一章的证明相同。对 $G/G_x$ 的闭集 $D$，它在商投影 $G\to G/G_x$ 下的逆像闭于 $G$，被 $\omega_x$ 映到 $D$ 对应的轨道子集。因此该子集在 $X$ 中闭，在 $Gx$ 中也闭。这个连续双射于是为闭映射，故是同胚。$\square$

## 2.3　从有限相交到不交的片

称作用**自由**，若每个稳定子只含单位元。连续满射 $p:Y\to Z$ 称为**覆盖映射**，若每个 $z\in Z$ 有开邻域 $V$，使得 $p^{-1}(V)$ 是一族两两不交的开集的并，且每个开集经 $p$ 都同胚到 $V$。

**定理 2.4（自由离散真作用给出覆盖）。** 设 $\Gamma$ 是离散群，连续左作用在局部紧 Hausdorff 空间 $X$ 上。若作用自由且真，则 $q:X\to\Gamma\backslash X$ 是覆盖映射。

**证明。** 固定 $x\in X$，取紧邻域 $K$ 及开集 $x\in U_0\subseteq K$。由真性，$F=T(K,K)$ 紧，在离散群中因而有限。每个 $g\in F\setminus\{e\}$ 都满足 $gx\ne x$，由 Hausdorff 性可取不交开集 $A_g\ni x,B_g\ni gx$。于是

$$
W_g=A_g\cap g^{-1}B_g
$$

是 $x$ 的开邻域，且 $W_g\cap gW_g=\varnothing$。取 $U=U_0\cap\bigcap_{g\in F\setminus\{e\}}W_g$。这是 $x$ 的开邻域。若 $hU\cap U\ne\varnothing$，因 $U\subseteq K$ 有 $h\in F$，而 $h\ne e$ 会与 $U\subseteq W_h$ 矛盾。故只有 $e$ 能使 $hU$ 与 $U$ 相交。

所以全部 $gU$ 两两不交，因为 $gU\cap hU\ne\varnothing$ 会给出 $h^{-1}gU\cap U\ne\varnothing$，迫使 $g=h$。$q(U)$ 开，$q^{-1}(q(U))$ 恰是这些 $gU$ 的并。$q|_{gU}$ 连续且满到 $q(U)$。若两个点在 $gU$ 内同轨道，搬到 $U$ 内便得到一个把 $U$ 送去碰到 $U$ 的群元素，故两点相等。因 $gU$ 本身开且 $q$ 开，限制 $q|_{gU}$ 也开，故同胚到 $q(U)$。这给出所需的覆盖。$\square$

**例 2.5（整数平移）。** $\mathbb Z$ 在 $\mathbb R$ 上按 $n\cdot x=x+n$ 作用。两个紧集的差 $L-K=\{l-k:l\in L,k\in K\}$ 有界，$T(K,L)=\mathbb Z\cap(L-K)$ 有限，作用真。作用自由，故得到覆盖。$x\mapsto e^{2\pi i x}$ 下降成 $\mathbb Z\backslash\mathbb R\to S^1$ 的连续双射。商空间由 $[0,1]$ 的轨道像覆盖，所以紧，故此双射同胚。局部覆盖的片可直接取任一长度小于 $1$ 的开区间的所有整数平移。

**例 2.6（固定点处的折叠）。** 二阶群在 $\mathbb R$ 上通过 $x\mapsto -x$ 作用，群有限所以作用真。投影由 $x\mapsto |x|$ 识别为到 $[0,\infty)$ 的商。正点有两个原像，零点只有一个。假若零点有被覆盖映射均匀覆盖的开邻域，则邻域中每点的纤维都恰有一个点来自每一片，因而纤维大小恒定。但零点的每个开邻域都包含正点，所以该投影不是覆盖。

**例 2.7（无理旋转）。** 取 $\alpha\in\mathbb R\setminus\mathbb Q$，离散群 $\mathbb Z$ 在 $S^1$ 上按 $n\cdot z=e^{2\pi i n\alpha}z$ 作用。作用自由，因为 $e^{2\pi i n\alpha}=1$ 蕴含 $n=0$。整个 $S^1$ 紧，而 $T(S^1,S^1)=\mathbb Z$ 无限，故作用不真。

还能直接看出此时轨道关系不闭。对任意正整数 $N$，把 $0,\alpha,\ldots,N\alpha$ 的小数部分放入 $[0,1)$ 的 $N$ 个等长区间，由抽屉原理取得两个互不相同、距离小于 $1/N$ 的小数部分。取正的差 $\delta$，得 $0<\delta<1/N$，且 $\delta$ 模 $1$ 是 $\alpha$ 的一个整数倍。对任意 $t\in[0,1)$，有一个整数 $j\ge0$ 使 $j\delta\le t<(j+1)\delta$，于是模 $1$ 的旋转轨道上出现距离 $t$ 不到 $1/N$ 的点。故任一轨道稠密。轨道可数而 $S^1$ 不可数，因此轨道不是闭集，商空间甚至有非闭的单点。

## 习题

<div data-mb-exercise="action-02-lattice-covering">

**2.1　两坐标的整平移。** 令 $\mathbb Z^2$ 按逐坐标加法作用在 $\mathbb R^2$ 上。证明作用自由且真，并识别其覆盖投影的底空间为 $S^1\times S^1$。

</div>

<div data-mb-exercise="action-02-projection-not-closed">

**2.2　真作用的投影可以不闭。** 令 $\mathbb R$ 左作用于 $\mathbb R^2$，$t\cdot(x,y)=(x+t,y)$。证明作用真，并把轨道投影识别为 $(x,y)\mapsto y$。找一个闭集，使其在轨道空间中的像不闭，并判断该投影是否为覆盖。

</div>

<div data-mb-exercise="action-02-trivial-noncompact-group">

**2.3　两种真性有不同的对象。** 令非紧局部紧 Hausdorff 群 $G$ 在非空局部紧 Hausdorff 空间 $X$ 上作平凡作用。分别判断轨道投影 $q$ 与作用映射 $\Phi$ 是否为真映射，并说明此时轨道空间是否 Hausdorff。

</div>

<div data-mb-exercise="action-02-closed-subgroup">

**2.4　限制到子群。** 证明真作用限制到一个带子空间拓扑的闭子群后仍然真。再将 $\mathbb R$ 对自身的平移作用沿连续单射 $\mathbb Q_{\mathrm{disc}}\to\mathbb R$ 限制。算 $T([0,1],[0,1])$ 并说明与闭子群结论有何不同。

</div>

<div data-mb-exercise="action-02-multiplicative-cover">

**2.5　把放缩化成平移。** 令 $\mathbb Z$ 作用在 $(0,\infty)$ 上，$n\cdot x=2^n x$。证明作用自由且真，写出到圆周的覆盖映射，并写出一点的完整纤维。

</div>
