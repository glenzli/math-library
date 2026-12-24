# 第二十三章　Gleason 覆盖与紧 Hausdorff 空间的投射性

正则开集代数总是完备，所以它的 Stone 空间总具有开集闭包仍开的性质。一个自然问题是，这个新空间和原来的紧空间之间有没有直接联系。答案是一张连续满映射：一个超滤子选中互相相容的正则开集，把这些开集的闭包全部相交，恰剩原空间中的一点。新空间有时在原来的一个点上放进多个点，但不会包含可以整块删去而仍覆盖原空间的闭子集。这种最小性正是它能承担投射提升的关键。

## 23.1 用正则开集的超滤子定位一点

本章所有空间均为紧 Hausdorff，构造覆盖时设 $X\ne\varnothing$。令
$$
 G(X)=S(\operatorname{RO}(X)).
$$
第十三章和第二十二章分别给出 $\operatorname{RO}(X)$ 完备，及 $G(X)$ 极端不连通。记基本开闭集为 $[U]=\{\mathfrak u:U\in\mathfrak u\}$，其中 $U\in\operatorname{RO}(X)$。

**定理（Gleason 覆盖的构造）。** 对每个 $\mathfrak u\in G(X)$，
$$
 \bigcap_{U\in\mathfrak u}\overline U
$$
恰有一点，记为 $\pi(\mathfrak u)$。这给出连续满射 $\pi:G(X)\to X$，且对任意正则开集 $U$，有
$$
 \pi^{-1}(U)\subseteq[U]\subseteq\pi^{-1}(\overline U).
 \tag{23.1}
$$

**证明。** 超滤子的有限个成员的交仍在其中，而且非空，所以这些成员的闭包有有限交性质。由紧性总交非空。若总交有 $x\ne y$，利用紧 Hausdorff 空间的正则性，可取正则开集 $U$ 使 $x\in U,\ y\notin\overline U$：先取闭包含在避开 $y$ 的邻域内的小开集，再取闭包的内部。若 $U\in\mathfrak u$，总交不能含 $y$；若 $U\notin\mathfrak u$，则 $\neg U=X\setminus\overline U\in\mathfrak u$，而 $\overline{\neg U}=X\setminus U$，总交又不能含 $x$，矛盾。这证唯一性。

(23.1) 的右边来自定义。若 $\pi(\mathfrak u)\in U$ 但 $U\notin\mathfrak u$，同样用 $\neg U\in\mathfrak u$，推出 $\pi(\mathfrak u)\in X\setminus U$，故左边也成立。给定开集 $O$ 和 $\pi(\mathfrak u)\in O$，可取正则开集 $V$ 使 $\pi(\mathfrak u)\in V\subseteq\overline V\subseteq O$。由 (23.1)，$[V]$ 是 $\mathfrak u$ 在 $\pi^{-1}(O)$ 内的开邻域，所以 $\pi$ 连续。任一非空开集 $O$ 都含某个非空正则开集 $V$ 且 $\overline V\subseteq O$；相应 $[V]$ 非空并映入 $O$。因 $\pi(G(X))$ 是紧集、在 $X$ 中闭，它既稠密又闭，故等于 $X$。

## 23.2 不是所有满射都保留同一种最小性

称连续满射 $p:Y\to X$ **不可约**，若没有真闭子集 $F\subsetneq Y$ 满射到 $X$。对开集 $W\subseteq Y$，定义
$$
 p^\# W=X\setminus p(Y\setminus W)
       =\{x\in X:p^{-1}(x)\subseteq W\}.
$$
它是开集，因为紧集 $Y\setminus W$ 的像闭。故不可约等价于每个非空开集 $W$ 都有 $p^\#W\ne\varnothing$：把 $W$ 换成真闭集的补就得到这句话。对构造的 $\pi$，若 $W$ 非空，取基本集 $\varnothing\ne[U]\subseteq W$。式 (23.1) 给 $U\subseteq\pi^\# W$，所以 $\pi$ 不可约。

**引理。** 若 $p:Y\to X$ 不可约，则对开集 $W\subseteq Y$ 有 $p(W)\subseteq\overline{p^\# W}$。若目标 $X$ 极端不连通，则 $p$ 是同胚。

**证明。** 对 $y\in W$ 及 $p(y)$ 的任一开邻域 $O$，$p^{-1}(O)\cap W$ 是非空开集。不可约性给一条完整纤维落在其中，其像点在 $O\cap p^\# W$。这证明闭包包含关系。现在若 $y_1\ne y_2$ 有同像，取分离它们的不交开集 $W_1,W_2$。由于纤维非空，$p^\#W_1,p^\#W_2$ 是不交开集。在极端不连通空间里，不交开集的闭包仍不交：第一个开集的闭包开且闭，第二个开集不与它相交，故第二个的闭包也不相交。由第一部分，同像将同时在这两个闭包里，矛盾。所以 $p$ 一一，紧到 Hausdorff 的连续双射是同胚。

不可约性不等于映射本身是开映射。在 Gleason 覆盖中，一个基本开闭集的像可能恰是原空间中不开放的闭包。

## 23.3 投射性从哪里来

称紧 Hausdorff 空间 $P$ **投射**，若每给定一个连续映射 $f:P\to X$ 和连续满射 $q:Z\to X$，都有连续 $g:P\to Z$ 使 $qg=f$。

**定理（Gleason 投射性判据）。** 紧 Hausdorff 空间是投射的，当且仅当它极端不连通。因而每个非空紧 Hausdorff 空间的上述覆盖都是一个不可约的投射覆盖。

**证明。** 先设 $P$ 极端不连通。对任何满射 $h:K\to P$，可选一个仍满射到 $P$ 的极小闭子集 $K_0\subseteq K$。具体地，任一递减链的交仍映满：固定 $p\in P$ 后，这条链与紧纤维 $h^{-1}(p)$ 的交有有限交性质。因此按逆包含用 Zorn 引理可得极小闭集。$h|_{K_0}$ 不可约，且目标极端不连通，故由上一引理它是同胚；逆再接包含映射便给 $h$ 的一个连续截面。

给定定义中的任意 $f,q$，令
$$
 K=\{(p,z)\in P\times Z:f(p)=q(z)\}.
$$
由 $X$ 的对角线闭，$K$ 是紧 Hausdorff，且 $K\to P$ 为满射。其截面再接到 $Z$ 的投影就给 $g$。所以 $P$ 投射。反过来若 $P$ 投射且非空，将恒等映射穿过 $\pi:G(P)\to P$ 提升，得到连续截面。截面的像紧闭且仍映满 $P$，不可约性迫使它等于 $G(P)$。因此 $P\cong G(P)$ 极端不连通。空空间直接满足两条件。最后 $G(X)$ 本身极端不连通，故投射覆盖的结论成立。

这个判据从闭包、纤维和紧性直接得到；更一般的范畴表述及早期证明见 [Gleason 的原始论文](https://projecteuclid.org/euclid.ijm/1255454110)。

## 习题

<div data-mb-exercise="ch23-ex01">

证明 $\pi([U])=\overline U$ 对每个正则开集 $U$ 成立。若 $x\in X$ 是孤立点，说明 $\pi^{-1}(x)$ 恰是一个点。

</div>

<div data-mb-exercise="ch23-ex02">

令 $X=\mathbb N\cup\{\infty\}$ 是离散自然数的一点紧化。证明 $\operatorname{RO}(X)\cong\mathcal P(\mathbb N)$，并描述 $\pi^{-1}(\infty)$ 中的超滤子。

</div>

<div data-mb-exercise="ch23-ex03">

在 $X=[0,1]$ 上，证明 $1/2$ 在 Gleason 覆盖中至少有两个不同原像。可用它左右两个互补正则开集。

</div>

<div data-mb-exercise="ch23-ex04">

对第 2 题的 $X$，证明 $\pi$ 不是开映射，也没有连续截面。分别说明这与不可约性、投射性没有矛盾。

</div>

<div data-mb-exercise="ch23-ex05">

设 $p:P\to X,\ q:Q\to X$ 都是从紧 Hausdorff 投射空间出发的不可约满射。证明存在唯一同胚 $h:P\to Q$，使 $qh=p$。唯一性要对底空间 $X$ 上的映射核对，不能只说两个抽象空间同胚。

</div>

[查看本章题解](SOLUTIONS.md#第二十三章)
