# 第四十九章　可数等价类如何分解成一组会互换的 Borel 动作

在有限截面里，可以先列出达到统一上界的那些名单。若允许无限可数截面，就可能连第一项都不好找。例如实数通常顺序下的 $\{1/n:n\ge1\}$ 没有最小元。要同时给所有参数排出 Borel 名单，可以改问每个候选在哪个阶段开始与其他候选分开。这样的名单一旦建立，就能把可数等价关系拆成部分双射，再把这些双射扩成会来回交换两点的动作。

## 49.1 可数截面定理给的是若干部分图

**定理（Lusin–Novikov 统一化）。** 设 $X,Y$ 为标准 Borel 空间，$R\subseteq X\times Y$ 是 Borel 关系，每个 $R_x=\{y\in Y:(x,y)\in R\}$ 至多可数，允许有限或为空。则存在一列部分函数 $f_n:X\rightharpoonup Y$，每个定义域 $D_n$ 都是 $X$ 的 Borel 子集，$f_n:D_n\to Y$ 是 Borel 可测函数，并且
$$
R=\bigcup_{n\ge0}\operatorname{graph}(f_n).
$$
这些部分图还可选为两两不交。特别地，$\pi_X(R)=\bigcup_n D_n$ 是 Borel，并且在这个域上有 Borel 选择函数。定理的经典陈述见 [Kechris，《Classical Descriptive Set Theory》（1995），第 18 章第 123 页，定理 18.10](https://link.springer.com/chapter/10.1007/978-1-4612-4190-4_18)。

### 闭图中的树恰好编码原来的截面

**证明。** 先用[定理 11.2](11_standard_borel_spaces_and_cardinality_classification.md)把 $X,Y$ 分别识别成 $\mathcal N=\mathbb N^{\mathbb N}$ 的闭子集，使原来的 Borel 结构对应于这些闭子集的 Borel 结构。关系 $R$ 作为 $X\times Y$ 的 Borel 子集，本身是标准 Borel 空间。设 $p:R\to X$、$q:R\to Y$ 为两坐标投影。取 $R$ 上一个相容 Polish 拓扑，由[推论 10.5](10_polish_topology_refinement_and_borel_observables.md)将它细化为零维 Polish 拓扑，使 $p$ 连续，且 $R$ 上的 Borel $\sigma$-代数不变。$q$ 仍是 Borel 映射。再用定理 11.2 取一个闭集 $B\subseteq\mathcal N$，以及从 $B$ 到这个细化后的 $R$ 的同胚 $h$。

令 $C=\{(p(h(u)),u):u\in B\}\subseteq\mathcal N\times\mathcal N$。若 $(p(h(u_i)),u_i)\to(x,u)$，因 $B$ 闭有 $u\in B$，由 $p\circ h$ 连续得 $x=p(h(u))$，所以 $C$ 闭。对每个 $x\in X$，$u\mapsto q(h(u))$ 将 $C_x$ 一一对应地送到 $R_x$，因为一个 $u$ 编码的是关系中的整个点 $(x,y)$，且 $h$ 是双射。闭化保留了截面的大小。对 $x\in\mathcal N\setminus X$，$C_x$ 为空。

沿用第七章的空串 $o$ 和前缀柱集 $[s]$，令
$$
T_x=\{s\in\mathbb N^{<\mathbb N}:C\cap([x\upharpoonright |s|]\times[s])\ne\varnothing\}.
$$
这是一棵树，截短一个节点只会扩大用来检查的双柱集。对固定 $s$，节点资格只依赖 $x$ 的前 $|s|$ 位，因此 $x\mapsto T_x$ 连续，尤其 Borel。若 $u$ 是 $T_x$ 的分支，则 $(x,u)$ 的每对同长度前缀都与 $C$ 相容。这些双柱集形成 $(x,u)$ 的邻域基，由 $C$ 闭可知 $(x,u)\in C$。反向由定义立即得到，故 $[T_x]=C_x$。接下来可以在树代码上找分支，无需先投影 $C$ 来判断哪些前缀已有无限扩张。

### 在所有树上用同一个可数阶段停止分裂

若两个有限串互不为前缀，称它们不相容。对自然数树 $T$，定义分裂导数
$$
\partial T=\{s\in T:s\text{ 在 }T\text{ 中有两个不相容的扩张}\}.
$$
若 $s$ 有相应的两个扩张，则 $s$ 的每个前缀也有，故 $\partial T$ 仍是树。令 $\partial^0T=T$，在后继阶段再取一次 $\partial$，在非零极限阶段取此前各树的交。对每个可数序数 $\alpha$ 和有限串 $s$，条件 $s\in\partial^\alpha T$ 是关于 $T$ 的 Borel 条件。对 $\alpha$ 作超限归纳，初始阶段是成员资格，后继阶段只须在可数个有限串对中找一个见证，极限阶段只用可数交。这里的 $\partial$ 作用于原树的分裂，下面仍用第七章普通剪叶给另一棵树定义节点秩。

为一棵 $T$ 构造测试树 $S(T)$。它的节点记录完整的有限二叉分裂：给每个长度至多为 $k$ 的二元串 $t$ 指定标签 $u_t\in T$，根标签为 $o$；对每个 $|t|<k$，要求 $u_{t^\frown0},u_{t^\frown1}$ 是 $u_t$ 的两个不相容扩张。深度 $k$ 的记录按照层次编码成长度为 $k$ 的自然数串，每层的有限标签表记作一个自然数。加一层就是走向测试树的一个直接后继，删去最后一层就是取前缀。若 $T$ 为空，则 $S(T)$ 也为空。固定一个记录，它是否合格只需读取 $T$ 中有限多个节点的成员资格，故 $T\mapsto S(T)$ 连续。

若 $S(T)$ 有无限分支，就能同时为每个有限二元串取得相容的标签。对任一 $\xi\in2^{\mathbb N}$，沿 $\xi$ 的标签严格延长，其并是一条 $T$ 的无限分支。两条不同的 $\xi$ 在首次分岔后使用不相容的标签，得到不同的分支。于是 $2^{\mathbb N}$ 单射进 $[T]$。所以对每个 $x$，$[T_x]$ 可数保证 $S(T_x)$ 良基。

对其中任意一棵原树 $T=T_x$，我们证明：若测试树的一个节点 $v$ 的记录中，最末层的所有标签均在 $\partial^\alpha T$ 中，则 $v$ 在 $S(T)$ 中的节点秩至少为 $\alpha$。对 $\alpha$ 作超限归纳。阶段零只用秩非负。若最末层标签都在 $\partial^{\alpha+1}T$ 中，可为每个标签选两个在 $\partial^\alpha T$ 中的不相容扩张，从而一次补足新的一层。新记录的秩由归纳假设至少为 $\alpha$，所以原记录的秩至少为 $\alpha+1$。若 $\lambda$ 是极限阶段，所有标签都在每个 $\partial^\alpha T$（$\alpha<\lambda$）中，原记录的秩也至少为每个 $\alpha<\lambda$，故至少为 $\lambda$。

现在 $x\mapsto S(T_x)$ 连续，因此其像是解析树族。例如把这一映射的闭图换成先记树、再记参数的顺序，就得到该树族的闭见证。由[定理 8.3](08_boundedness_for_analytic_families_of_trees.md)，存在可数序数 $\theta$，使所有非空测试树的根秩都严格小于 $\theta$。若 $\partial^\theta T_x$ 非空，它作为一棵树必含 $o$。于是 $S(T_x)$ 的根记录在最末层只有一个标签 $o\in\partial^\theta T_x$，按刚才的秩下界，其根秩至少为 $\theta$，矛盾。因此对每个 $x$ 都有 $\partial^\theta T_x=\varnothing$。

### 从分支首次消失的阶段读出单点图

对每个 $\alpha<\theta$ 和每个有限串 $s$，取关系
$$
C_{\alpha,s}=\{(x,u): u\in[\partial^\alpha T_x],\
s\preceq u,\ s\notin\partial^{\alpha+1}T_x\}.
$$
它是 Borel 集。事实上，$u\in[\partial^\alpha T_x]$ 要求对每个 $n$，在每个长度为 $n$ 的柱集 $[t]$ 内检查相应的条件 $t\in\partial^\alpha T_x$。按 $t$ 取可数并，再按 $n$ 取可数交，得到 Borel 关系。其余两个条件也都是 Borel。若同一截面内有两条不同的 $u$，它们在 $s$ 之后会给出两个仍在 $\partial^\alpha T_x$ 中的不相容扩张，迫使 $s\in\partial^{\alpha+1}T_x$。所以每个截面至多一点。

这些单点图覆盖 $C$。给定 $(x,u)\in C$，令 $\gamma\le\theta$ 是使 $u\notin[\partial^\gamma T_x]$ 的最早阶段。$\gamma$ 不为零，因为 $u\in[T_x]$。它也不能是极限序数：若此前每一阶段都保留 $u$ 的全部前缀，取交仍保留全部前缀。所以 $\gamma=\alpha+1$，并有某个 $s\preceq u$ 在该阶段被去掉，故 $(x,u)\in C_{\alpha,s}$。

将第一坐标投影限制在 $C_{\alpha,s}$ 上，是 Borel 单射。由[推论 5.4 的单值投影结论](05_borel_injections_and_lusin_souslin.md)，它的像是 Borel，且在该像上读取唯一的第二坐标 $u$ 给出部分 Borel 函数。将其值换成 $q(h(u))$，得到原关系 $R$ 中的一张部分 Borel 图。$\theta$ 和有限串集都可数，所以可将所得部分函数列成 $(f_n)_{n\ge0}$，用空图补足有限或空的名单。

若同一个 $(x,f_n(x))$ 已出现在更早的图里，就从第 $n$ 张图删去这份重复。具体把 $f_n$ 限制在
$$
D_n^*=D_n\setminus
\bigcup_{k<n}\{x\in D_n\cap D_k:f_n(x)=f_k(x)\}.
$$
所用的等式是可测映射对 Borel 对角线的原像，所以这些域仍为 Borel。每个关系点保留在最早列出它的图，因而得到不交的图并。非空截面的参数集是定义域的可数并。在其上选择最早有定义的函数值，就是沿可数个 Borel 块拼成的 Borel 选择。

### 不交的名单可以逐截面计数与求和

改用不交名单后，对于 Borel 集 $A\subseteq Y$，定义 $E_n=\{x\in D_n^*:f_n(x)\in A\}$。条件 $|R_x\cap A|\ge k$ 对 $k\ge1$ 等价于 $x$ 落在至少 $k$ 个不同的 $E_n$ 中，可用有限交的可数并表示。因此 $x\mapsto |R_x\cap A|$ 是取值于 $\mathbb N\cup\{\infty\}$ 的 Borel 函数，其中 $\infty$ 表示可数无穷。更一般地，若 $w:R\to[0,\infty]$ 是非负 Borel 权重，则
$$
x\longmapsto \sum_{y\in R_x} w(x,y)
$$
也是 Borel。把每个 $w(x,f_n(x))$ 在其定义域外补零，再取部分和的递增极限即可。空截面的和为零；允许同一个关系点在多个槽中出现时，直接按槽求和会重复计入这些点。

[第十二章](12_analytic_uniformization_by_prefixes.md)从一般解析关系中选择一个点，使用的是由解析集生成的 $\sigma$-代数在投影上的迹。这里的关系须为 Borel 且截面可数，因此能在原有 Borel 结构下枚举整个截面，投影域也为 Borel。仅要求截面可数但关系解析，结论就会失败。第十二章的 $P\times\{0^\infty\}$ 每条截面至多一点，却以非 Borel 的解析集 $P$ 为投影。反过来，仅要求关系闭而不控制截面，第三章的闭见证关系也可能有非 Borel 投影。

## 49.2 先枚举正向图，再枚举每张图的逆纤维

令 $E\subseteq X\times X$ 是标准 Borel 空间上的可数 Borel 等价关系，即每个等价类可数。先将 $E$ 写成部分 Borel 函数 $f_n$ 的图之并。固定 $n$ 后，$f_n$ 未必单射，但若 $f_n(x)=y$，则 $x$ 落在 $y$ 的等价类内。所以对应逆关系的 $y$ 截面可数，它的图是转置的 Borel 图。再应用统一化，取部分函数 $g_{n,m}$ 枚举 $f_n^{-1}(\{y\})$。

定义
$$
D_{n,m}=\{x\in\operatorname{dom}(f_n):
  f_n(x)\in\operatorname{dom}(g_{n,m}),\
  g_{n,m}(f_n(x))=x\}.
$$
条件是 Borel，且对每个固定 $n$，这些集合覆盖 $\operatorname{dom}(f_n)$。在固定的 $D_{n,m}$ 上，如果 $f_n(x)=f_n(x')=y$，就有 $x=g_{n,m}(y)=x'$，所以 $f_n$ 的限制为单射。Lusin–Souslin 又保证它的像为 Borel、逆也 Borel。总计可数多个限制，它们的图仍覆盖 $E$。若需要纤维中的指定编号，这里的两个索引分别管正向图和逆纤维，不得在相同像 $y$ 的比较中改变后一个索引 $m$。

## 49.3 定义域碰到像时，先用分离表拆开

一个部分 Borel 双射 $f:D\to f[D]$ 不一定可直接扩为交换两边的对合，因为定义域和像可能重叠。忽略固定点（恒等映射自然覆盖对角线），取 $X$ 上一个可数的 Borel 分离族 $(A_k)_{k\ge0}$。对每个固定的 $k$，切出两块
$$
D_k^+=\{x\in D:x\in A_k,\ f(x)\notin A_k\},\qquad
D_k^-=\{x\in D:x\notin A_k,\ f(x)\in A_k\}.
$$
每个非固定点至少落在某块；每一块 $B$ 和它的像 $f[B]$ 不相交，因为两者落在 $A_k$ 的相反侧。限制在该块的逆是 Borel，故以下分段映射也是 Borel：
$$
s_B(x)=
\begin{cases}
f(x),&x\in B,\\
(f|_B)^{-1}(x),&x\in f[B],\\
x,&x\notin B\cup f[B].
\end{cases}
$$
这三个定义域不交，检查两遍就回到 $x$，即 $s_B^2=\mathrm{id}_X$。如果 $f$ 原图包含于 $E$，该对合的每个动作也在 $E$ 内；反向一步用的是等价关系的对称性，外部固定点用的是自反性。

**定理 49.1（Feldman–Moore 的轨道表示）。** 任一标准 Borel 空间上的可数 Borel 等价关系，都是某个可数群的 Borel 作用的轨道关系。

**证明。** 依两次统一化与上述分割，得到可数多个对合，原关系中的每一非对角边都在其中某个对合的图上。令 $G$ 为这些 Borel 双射生成的群；有限字只有可数多个，所以 $G$ 可数。群中任意元素都是这些动作的有限复合，每一步是等价关系内的边，故轨道边仍在 $E$ 内。反之，每个非对角的 $E$ 边已由某个生成元实现，对角边由恒等实现，所以轨道与 $E$ 相同。$G$ 取可数离散 Borel 结构时，作用整体 Borel，因为每个群元切片上的动作都是 Borel。$\square$

轨道表示不要求找每一轨道的代表；这两个目标区别很大。原结论及其更远处的应用见 [Feldman 与 Moore (1977)](https://doi.org/10.2307/1997924)。

## 49.4 能看成群轨道，不等于可以按类编号

称 $E$ 平滑，若有 Borel 映射 $r:X\to Y$ 到某个标准 Borel 空间，使 $xEy$ 当且仅当 $r(x)=r(y)$。对此处的可数关系，平滑性等价于有一个 Borel 横截集，在每一类恰有一个点。

有平滑编码时，对 $R=\{(z,x):r(x)=z\}\subseteq Y\times X$ 应用可数截面统一化。每个 $z\in r[X]$ 取最先有定义的一条部分函数的值，这是 Borel：第 $n$ 条的定义域只需去掉在更早编号已定义的部分。于是将该值复合 $r$ 得到 Borel 代表映射 $s:X\to X$，横截集为 $\{x:s(x)=x\}$。反过来若有 Borel 横截集 $A$，将 $E$ 限制到 $X\times A$，每个截面恰一个点，Lusin–Souslin 即给 Borel 的唯一代表函数，从而 $E$ 平滑。第十四章已知 $E_0$ 不平滑，所以虽可用有限次变动坐标的群动作描述，仍然不能得到 Borel 横截集。

## 49.5 习题

[查看本章题解](SOLUTIONS.md#第四十九章)

<div data-mb-exercise="ch49-ex01">

**49.1** 设 $f:X\to Y$ 为 Borel 且纤维可数。用对逆关系的一次可数截面统一化，把 $X$ 分成可数个 Borel 集，在每个上面 $f$ 单射。若统一化给出的图有重叠，怎样得到真的分割？

</div>

<div data-mb-exercise="ch49-ex02">

**49.2** 对 $\mathbb Z$ 上的平移 $f(n)=n+1$，其定义域和像完全重合。用奇偶分割将它拆为两份可各自扩成对合的部分图，直接写出两条对合并核对各迭代两次。

</div>

<div data-mb-exercise="ch49-ex03">

**49.3** 若 $s:X\to X$ 本身为 Borel 对合，给出它生成的轨道关系的 Borel 横截集。用任意固定 Borel 全序描述，说明固定点怎样计入。

</div>

<div data-mb-exercise="ch49-ex04">

**49.4** 在 $2^{\mathbb N}$ 中令第 $k$ 个生成元只翻转第 $k$ 位。证明这些 Borel 对合生成的轨道关系恰为 $E_0$（仅有限个坐标不同）。根据第十四章，解释为何这不能推出存在 Borel 横截集。

</div>

<div data-mb-exercise="ch49-ex05">

**49.5** 设一个可数 Borel 等价关系已有平滑编码 $r:X\to Y$。使用部分函数的定义域写出“最早可用的编号等于 $n$”的 Borel 集合，并说明其选择值为何在同一等价类上不改变。

</div>

<div data-mb-exercise="ch49-ex06">

**49.6** 考虑树 $T=\{0^n:n\ge0\}\cup\{(0^n)^\frown(1):n\ge0\}$，其中 $0^n$ 表示由 $n$ 个零组成的有限串，$0^0=o$。分别计算前两轮普通剪叶 $D$ 和分裂导数 $\partial$，求唯一无限分支首次从哪一轮的分裂树中消失。说明原树的分裂检查为何也会看到最终不延长成无限分支的节点。

</div>

<div data-mb-exercise="ch49-ex07">

**49.7** 在 $2^{\mathbb N}\times\mathbb N$ 中取关系 $R=\{(x,n):x(n)=1\}$，目标 $\mathbb N$ 取离散拓扑。判断 $R$ 是否开闭，给出它的一份不交部分图名单，写出截面无限的参数集。若 $w(x,n)=2^{-n-1}$，证明相应的逐截面加权和甚至是连续函数。

</div>

<div data-mb-exercise="ch49-ex08">

**49.8** 设 $X=2^{\mathbb N}$、$Y=\{0,1\}$、$R=X\times Y$，三条全域函数依次为 $f_0(x)=0$、$f_1(x)=x(0)$、$f_2(x)=1$。按第 49.1 节的规则去重，求三个新定义域。取 $w(x,y)=1+y$，比较按截面求和和未去重时按三个槽直接求和的结果。

</div>
