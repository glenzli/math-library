# 第十四章　极不连通空间与投射覆盖

离散集合的 Stone–Čech 紧化把每个子集变成一个明确的开闭集。若把许多这样的开闭集联合起来，它们的并未必闭，但闭包仍然开闭。这个看似局部的性质会对连续满射产生作用：一个以这种空间为目标的紧 Hausdorff 满射能够选出连续截面。接下来还要反过来，从任意紧空间的开集构造这样一个覆在它上方的空间。

## 14.1 极不连通和完全性

称空间**极不连通**，如果每个开集的闭包仍然开。紧 Hausdorff 且极不连通的空间有开闭基：在每个开邻域内取一个闭包仍留在其中的较小开邻域，再取其闭包。

对有开闭基的紧 Hausdorff 空间 $X$，极不连通等价于 $\operatorname{Clop}(X)$ 是完备 Boolean 代数，即任意一族元素都有最小上界。若 $X$ 极不连通，一族开闭集的并为开，其闭包开闭，显然是含所有成员的最小开闭集。反过来，将任意开集 $O$ 写成开闭集的并，取这些开闭集在代数中的最小上界 $W$。它是含 $O$ 的闭集，因此 $\overline O\subseteq W$。若 $W\setminus\overline O$ 非空，则这个开集含一个非空开闭集 $D$。从 $W$ 删去 $D$ 仍得到所有原成员的开闭上界，严格更小，矛盾。故 $W=\overline O$ 开。由于幂集代数完备，$\beta D$ 极不连通。

Cantor 空间 $C=\{0,1\}^{\mathbb N_{\ge1}}$ 有开闭基。令 $D_j$ 为第一个 $1$ 恰出现在第 $j$ 位的串组成的开闭集，取 $U=\bigcup_{j\text{ 偶}} D_j$。任意固定长度的零前缀都可接上足够靠后的偶数位 $1$，所以全零串在 $\overline U$ 中。若串的第一个 $1$ 在奇数位，它属于与 $U$ 不交的开集 $D_j$。因此 $\overline U=U\cup\{0^\infty\}$。然而全零串的每个前缀邻域也含有某个 $D_j$ 中的串，其中 $j$ 为奇数，故全零串在 $C$ 中没有包含于 $\overline U$ 的开邻域。这给出了一个 profinite 空间上的开集，其闭包不开。

## 14.2 极不连通与投射性

在紧 Hausdorff 空间范畴中，称 $E$ **投射**，若对每张连续满射 $q:Z\to Y$ 和每张 $f:E\to Y$，都有连续提升 $\ell:E\to Z$ 满足 $q\ell=f$。取纤维积 $Z\times_Y E$，它是紧 Hausdorff 积的闭子空间，因为由 $Y$ 的闭对角定义。因此投射性等价于以 $E$ 为目标的每张连续满射都具有连续截面。一个方向取 $f=\operatorname{id}_E$；反方向对纤维积到 $E$ 的满射取截面，再投影回 $Z$。

若连续满射 $q:Z\to Y$ 的定义域与值域紧 Hausdorff，可以找一个仍满射的极小闭子空间 $K\subseteq Z$。在这样的闭子集上按反包含用 Zorn 引理。对递降链，固定 $y$ 后，各闭子集与纤维 $q^{-1}(y)$ 相交而构成递降的非空紧集族，故它们的交仍碰到该纤维。因此链的交是所需上界。称不允许再缩小闭定义域的满射为不可约满射。

若 $q:K\to E$ 是不可约满射，且 $E$ 极不连通，则 $q$ 为同胚。对非空开集 $U\subseteq K$，记 $U^\#=E\setminus q(K\setminus U)$，这是由整条纤维都落在 $U$ 的点组成的开集。它非空，否则真闭子集 $K\setminus U$ 仍覆盖 $E$。给定 $x\in U$，任取 $q(x)$ 的开邻域 $O$，$U\cap q^{-1}(O)$ 非空且开，其对应的 $\#$ 集含于 $U^\#\cap O$。故 $q(x)\in\overline{U^\#}$。若同一纤维有两个不同点，可以围绕它们取不交开邻域 $U,V$。$U^\#,V^\#$ 不交，因为纤维非空；在极不连通空间中不交开集的闭包也不交：$\overline{U^\#}$ 为开且避开 $V^\#$，故也避开 $\overline{V^\#}$。但共同的像按刚才的结论落在两个闭包内，矛盾。由此 $q$ 单射，所以是同胚。

现在若 $E$ 极不连通，对任意指向它的满射先取不可约闭限制，再取该限制的逆回到原定义域，就得截面，所以 $E$ 投射。反之，若 $E$ 投射，对开集 $U\subseteq E$ 考察满射 $\overline U\amalg(E\setminus U)\to E$，两片都是紧空间。截面将 $U$ 送入第一片，因为这些点在第二片没有原像。第一片的逆像开闭、包含 $U$ 且包含于 $\overline U$，故恰是 $\overline U$。于是 $E$ 极不连通。在 $E=\varnothing$ 的情况下提升唯一，且闭包条件也成立。

对上面的 $C$ 和 $U$，同一构造得到从 $\overline U\amalg(C\setminus U)$ 到 $C$ 的连续满射。源的两片都是 $C$ 的闭子空间，故源和目标都 profinite。若存在连续截面，第一片的逆像会使 $\overline U$ 成为开集，已知不可能。这说明即使把满射限制在 profinite 空间之间，连续提升也需要额外条件。

## 14.3 正则开集与 Gleason 覆盖

对开集 $U\subseteq X$，写 $r(U)=\operatorname{int}\overline U$，称 $U$ 正则开当且仅当 $r(U)=U$。有 $U\subseteq r(U)\subseteq\overline U$，故 $r(r(U))=r(U)$。正则开集组成完备 Boolean 代数 $\operatorname{RO}(X)$。交是普通的有限交，因为 $r(U\cap V)\subseteq r(U)\cap r(V)=U\cap V$，而反向包含自动成立。任意族的上确界为 $r(\bigcup_i U_i)$，因为 $r$ 保序且其值正则开。否定取 $X\setminus\overline U$，它的闭包为 $X\setminus U$，故仍正则开，且它与 $U$ 不交、两者的并稠密。分配性可由
$$
W\cap r(U\cup V)=r((W\cap U)\cup(W\cap V))
$$
看出。右侧因单调性包含于左侧。反向，若 $x$ 在左侧，则它的任意开邻域 $O$ 与 $W$ 的交仍是 $x$ 的开邻域。因为 $x\in\overline{U\cup V}$，有 $O\cap W\cap(U\cup V)\ne\varnothing$。所以左侧包含于 $\overline{(W\cap U)\cup(W\cap V)}$。左侧本身开，故也包含于该闭包的内部。这验证了分配性，连同上面的补和任意上确界，给出完备 Boolean 代数。

对紧 Hausdorff 空间 $X$，构造 $E=\operatorname{Stone}(\operatorname{RO}(X))$。这个空间紧 Hausdorff 且极不连通。对每个超滤子 $u$，闭集族 $\{\overline U:U\in u\}$ 的有限交非空，因为 $u$ 中的有限交是非空正则开集。取全交中的点。它唯一：若有两个不同点 $x,y$，由正则性可选正则开集 $V$ 含 $x$ 而 $\overline V$ 避开 $y$。若 $V\in u$，$y$ 被排除；若 $\neg V\in u$，其闭包 $X\setminus V$ 排除 $x$。记唯一点为 $p(u)$。

若 $x=p(u)\in O$ 且 $O$ 开，选正则开 $V$ 使 $x\in V\subseteq\overline V\subseteq O$。因 $\overline{\neg V}$ 避开 $x$，有 $V\in u$；而任意 $w\in[V]$ 映到 $\overline V$，故 $[V]$ 是 $u$ 在 $p^{-1}(O)$ 中的开邻域。这证明连续。给定 $x$，由所有含 $x$ 的正则开邻域生成滤子并延拓成超滤子。对每个含 $x$ 的开邻域，可缩小到闭包包含于其中的正则开邻域，故 $p(u)$ 必落在所有含 $x$ 的开邻域里，由 Hausdorff 性等于 $x$。故 $p$ 满射。最后，$E$ 中任一非空开集含有某个非空 $[V]$，选 $x\in V$，则所有在 $x$ 上方的超滤子都包含 $V$，所以这条纤维在 $[V]$ 内。于是 $p$ 不可约。这样构造的 $E\to X$ 是紧 Hausdorff 空间的 Gleason 投射覆盖；若 $X$ 为空，正则开集代数只有一元，覆盖仍是空到空。

把这个结果和第 12 章合用，$E$ 有开闭基，故任意紧 Hausdorff 空间有一个 profinite 空间、甚至极不连通空间来的满射。下一门层论会用这些满射组织测试对象及匹配条件。

## 14.4 覆盖的唯一性与有限联合满射

设 $p:E\to X$ 与 $p':E'\to X$ 都是从投射空间出发的不可约满射。由 $E$ 投射，可沿 $p'$ 提升 $p$，得到 $u:E\to E'$。$u(E)$ 紧且在 $E'$ 中闭，且 $p'$ 将它满射到 $X$；不可约性迫使 $u(E)=E'$。由 $E'$ 投射，$u$ 有一个截面 $v:E'\to E$。由于 $p\,v=p'uv=p'$，$v(E')$ 也是满射到 $X$ 的闭子集，故为 $E$。因此 $uv=1$ 且 $v$ 满射，$u$ 为同胚。

这个同胚在 $X$ 上唯一。若 $u_1,u_2$ 是两个这样的同胚，则 $h=u_2u_1^{-1}$ 是 $E'$ 上保持 $p'$ 的同胚。若存在 $e$ 使 $h(e)\ne e$，取不交开邻域 $U\ni e$、$V\ni h(e)$，令 $W=U\cap h^{-1}V$，它非空。不可约性给出一整条纤维包含于 $W$。取该纤维上一点 $z$，则 $h(z)$ 仍在此纤维，因而在 $W\subseteq U$；另一方面 $z\in h^{-1}V$ 又迫使 $h(z)\in V$，矛盾。所以 $h=1$。

再设有有限个紧 Hausdorff 空间 $T_i$ 张成的联合满射族 $T_i\to X$。先取极不连通覆盖 $E\to X$。有限余并
$$
Z=\coprod_i (T_i\times_X E)
$$
紧 Hausdorff，因为各纤维积是紧 Hausdorff 积的闭子集。自然映射 $Z\to E$ 满射：对每点 $e$，它在 $X$ 中的像至少由某个 $T_i$ 的一点覆盖，便得到一个纤维积点。投射性给出连续截面 $s:E\to Z$。取各余并分支在 $s$ 下的逆像 $E_i$，得到 $E$ 的有限开闭分割（允许空块）。每个 $E_i$ 仍极不连通：子空间中的开集也是 $E$ 中开，在 $E_i$ 中的闭包是原闭包与 $E_i$ 的交，因而在 $E_i$ 中开。截面再投影到 $T_i$ 给出 $E_i\to T_i$，与到 $X$ 的箭头相容。所以原有限覆盖可在极不连通测试空间上逐片提升，这一具体细化将在层比较中用到。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="extremal-cantor">

**练习 14.1.** 在二元串空间中找一个开集的闭包不再开。

</div>

<div data-mb-exercise="projective-finite-discrete">

**练习 14.2.** 直接证明有限离散空间 $E$ 具有投射性。

</div>

<div data-mb-exercise="gleason-irreducible-fixed">

**练习 14.3.** 若 $X$ 已极不连通，证明本章构造的 Gleason 覆盖 $p:E\to X$ 为同胚。

</div>
