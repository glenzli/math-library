# 第三章　解析集：投影、通用集合与对角线

一个点 $(x,y)$ 符合条件，当且仅当 $x$ 在 $y(0)$ 指出的坐标不是零。要知道这一对记录是否合格，只需读 $y(0)$ 和那个坐标的 $x$，所以合格集既开又闭。但忘掉 $y$ 后，得到的是「$x$ 至少有一个非零坐标」，这个集合不闭：把唯一的非零项移得越来越远，$x$ 会趋于全零，原先作证的坐标却越来越大。第二章的紧见证定理没有失效；这里恰恰没有把见证限制在一个紧空间里。

## 3.1 闭条件下的存在量词

对任意正整数 $d$，在 $X^d$ 上用乘积拓扑，Borel 集仍按定义 1.10 由开集生成。柱集矩形构成可数基，而且每个矩形既开又闭。

**定义 3.1（解析与余解析）。** 设 $Z=X^d$。若某个闭集 $C\subseteq Z\times X$ 满足
$$
A=\pi_Z(C)=\{z\in Z:\exists y\in X,\ (z,y)\in C\},
$$
则称 $A$ 为解析集，记作 $A\in\Sigma^1_1(Z)$。若 $Z\setminus A$ 解析，则称 $A$ 为余解析集，记作 $A\in\Pi^1_1(Z)$。上标 $1$ 区别于第一章的 Borel 有限层 $\Sigma^0_n,\Pi^0_n$。此处的「解析」是集合类的名称，与函数是否可展开为幂级数无关。

当 $Z=X$ 时，第二章的配对树把证人条件写成逐步可检查的关系。给定闭集 $C$ 的配对前缀树 $S$，对每个 $x\in X$ 定义
$$
T_x=\{t\in\mathbb N^{<\mathbb N}:(x\upharpoonright |t|,t)\in S\}.
$$
它对取前缀封闭，且 $(x,y)\in C$ 当且仅当 $y\in[T_x]$。因此 $x\in A$ 恰好意味着 $T_x$ 有无限分支。仅说「每个深度单独找得到一个有限见证」一般不够，例题 2.3 的无限分叉已经展示了原因。

## 3.2 把很多份见证写进一个序列

要把解析集当作一类集合来使用，先要知道集合运算会怎样改变见证。例如，要同时满足一列条件，原先为第一项准备的见证未必能给第二项使用；可以给每项各留一个见证，再把它们交错写进一条序列。

**命题 3.2（解析集的封闭性）。** 解析集对连续原像、可数并与可数交封闭。这里的空间都是 $X$ 的有限正次幂。若 $A\subseteq Z\times X$ 解析，则 $\pi_Z(A)$ 解析。

**证明。** 若 $A=\pi_Z(C)$ 且 $f:W\to Z$ 连续，则 $f^{-1}(A)$ 由闭集
$$
\{(w,y)\in W\times X:(f(w),y)\in C\}
$$
投影得到。闭性来自 $(w,y)\mapsto(f(w),y)$ 连续。

设 $A_n=\pi_Z(C_n)$，每个 $C_n\subseteq Z\times X$ 闭。对可数并，把所选的编号记在 $w(0)$，其余坐标组成见证 $\operatorname{tail}w$。令
$$
D_{\cup}=\{(z,w):(z,\operatorname{tail}w)\in C_{w(0)}\}.
$$
在固定 $w(0)=n$ 的开闭片内，违例是连续映射下的开集；这些违例对所有 $n$ 取并就是 $D_\cup$ 的补集，所以 $D_\cup$ 闭。其投影正是 $\bigcup_n A_n$。

对可数交，固定配对编号 $\langle n,i\rangle=(n+i)(n+i+1)/2+i$。同一对角线上的 $n+i$ 固定，末尾的 $i$ 依次编号；不同对角线对应连续而不重叠的编号段，所以这是 $\mathbb N^2$ 到 $\mathbb N$ 的双射。置 $w_n(i)=w(\langle n,i\rangle)$。给定 $w_n$ 的有限前缀只需读取 $w$ 的有限多个坐标，因此 $w\mapsto w_n$ 连续。于是
$$
D_{\cap}=\bigcap_{n\in\mathbb N}\{(z,w):(z,w_n)\in C_n\}
$$
闭。若 $z$ 在其投影中，所有条件都满足；反过来，若 $z\in\bigcap_n A_n$，为每个 $n$ 选一个 $C_n$ 中的见证 $y_n$，令 $w(\langle n,i\rangle)=y_n(i)$。这里采用通常的经典集合论，可作可数次选择。空并与空交分别为 $\varnothing$ 与 $Z$，本来就是闭投影。

最后，若 $A$ 是闭集 $E\subseteq Z\times X\times X$ 的投影，则 $z\in\pi_Z(A)$ 意味着存在 $(x,y)$ 使 $(z,x,y)\in E$。用 $w(2i)=x(i)$、$w(2i+1)=y(i)$ 编码这一对。两种方向都由有限坐标读取保证连续；在 $Z\times X$ 上拉回 $E$ 得到闭关系，它的投影即 $\pi_Z(A)$。

**推论 3.3（Borel 集在两类中）。** 每个 Borel 子集 $B\subseteq Z$ 都既解析又余解析。而且 $Z\times X$ 中 Borel 集的第一坐标投影仍是解析集。

**证明。** 闭集 $F$ 是 $F\times X$ 的投影；开集是可数个开闭矩形的并，故也解析。于是「集合与其补集都解析」这一族含所有开集，对补集封闭；对可数并也封闭，因为并本身解析，而并的补集是解析集的可数交。由 Borel 集的最小性得到前一结论。后一结论把前一结论用在 $Z\times X$，再用命题 3.2 的投影性质。

**命题 3.4（非空解析集是连续像）。** 对非空 $A\subseteq X^d$，$A$ 解析当且仅当存在连续映射 $g:X\to X^d$，其像为 $A$。

**证明。** 先设 $A=\pi_Z(C)$ 且 $C$ 闭。把 $C\subseteq X^{d+1}$ 按 $z_i(j)$ 写入第 $(d+1)j+i$ 个坐标，通过交错得到 $X$ 的非空闭子集。交错及拆回都连续，因为有限坐标要求只涉及有限多个坐标。由定理 2.6，这个闭集是 $X$ 的连续像，再拆回并接上投影即得 $g$。反过来，连续 $g$ 的关系 $\{(z,y):z=g(y)\}$ 闭：若 $z\ne g(y)$，有一个坐标不同，在 $z$ 侧固定这个坐标，在 $y$ 侧用连续性保持 $g$ 的这一坐标不变，就得到避开关系的矩形邻域。其投影为 $g(X)$。空集也是解析集，但不是非空空间 $X$ 的映射像。

## 3.3 给所有闭关系统一编号

到现在为止，闭投影可能不闭，但这还没有证明它会超出 Borel 集。要找出真正超出的例子，需要一张能列出所有解析集的表。这里的「表」不是可数列表：一个索引本身也是自然数序列，可以记录一个树中无穷多个节点的取舍。

固定一个双射
$$
e:\bigcup_{n\in\mathbb N}(\mathbb N^n\times\mathbb N^n)\longrightarrow\mathbb N.
$$
例如，先按共同长度加上两串所有项之和分组，每组有限，再在组内依共同长度与两串的字典序排出，便得到编号。对 $p,x,y\in X$，设
$$
(p,x,y)\in V
\quad\Longleftrightarrow\quad
\forall n\in\mathbb N,\ p(e(x\upharpoonright n,y\upharpoonright n))>0.
$$

**命题 3.5（通用闭关系与通用解析集）。** 集合 $V\subseteq X^3$ 闭，且每个闭集 $C\subseteq X\times X$ 都是某个截面
$$
V_p=\{(x,y):(p,x,y)\in V\}.
$$
因此集合
$$
U=\{(p,x):\exists y,\ (p,x,y)\in V\}
$$
解析，并且它的截面 $U_p=\{x:(p,x)\in U\}$ 恰好遍历 $X$ 的所有解析集。

**证明。** 若 $(p,x,y)$ 不满足 $V$ 的条件，取一个违例的 $n$。固定两串在该层的前缀后，所查的编号 $e(x\upharpoonright n,y\upharpoonright n)$ 已定；再固定 $p$ 的这一个坐标为零，得到一个仍违例的开邻域。因此 $V$ 闭。给定闭集 $C$，将它的配对前缀树 $S$ 写入参数 $p$：属于 $S$ 的前缀对在该处写 $1$，否则写 $0$。这时 $V_p=[S]=C$，包括用全零参数表示空关系的情形。并非所有参数都要给出前缀树，只需每个闭集能找到一个合用的参数。

按定义 3.1，$U$ 是闭集 $V$ 的投影，所以解析。固定参数是连续操作，命题 3.2 给出每个 $U_p$ 解析；若 $A$ 由某个闭关系 $C$ 投影而来，取对应的 $p$ 即得 $A=U_p$。

**例题 3.6（把开头的关系写成参数）。** 对 $C=\{(x,y):x(y(0))>0\}$，空前缀对可延长为 $C$ 的点。对长为 $n\ge1$ 的前缀对 $(s,t)$，令 $k=t(0)$。若 $k<n$，已写下的 $s(k)$ 必须大于零；若 $k\ge n$，可以在尚未填到的第 $k$ 项填 $1$，因此总能延长。令 $p$ 恰在这些可延长的前缀对编号处取 $1$，在其余处取 $0$。那么 $V_p=C$，$U_p=X\setminus\{\mathbf 0\}$。这个计算也解释了为什么闭关系可以用任意长的有限检查写出，即使见证中的坐标号一开始很大。

## 3.4 对角线避开每一个截面

**定理 3.7（有解析而非 Borel 的集合）。** 对上述 $U$，集合
$$
D=\{x\in X:(x,x)\notin U\}
$$
余解析但不解析。其补集 $X\setminus D$ 解析但不是 Borel 集。

**证明。** 对角映射 $x\mapsto(x,x)$ 连续，所以由命题 3.2，$X\setminus D$ 解析。如果 $D$ 也解析，命题 3.5 给出某个 $p$ 使 $D=U_p$。但在 $p$ 这一点上，
$$
p\in D
\quad\Longleftrightarrow\quad (p,p)\notin U
\quad\Longleftrightarrow\quad p\notin U_p
\quad\Longleftrightarrow\quad p\notin D,
$$
矛盾。因此 $D$ 不解析。若 $X\setminus D$ 为 Borel，其补集 $D$ 也为 Borel，由推论 3.3 应当解析；这又矛盾。

这里不是用一个开集反例去猜测更大一层，而是让对角集合与编号为 $p$ 的截面在点 $p$ 上必然不同。推论 3.3 证明了 Borel 集同时属于两类；如何从「同时解析与余解析」反过来得到 Borel 描述，则需要另一个分离定理。经典点集类的进一步背景见 [Anush Tserunyan, *Introduction to Descriptive Set Theory*，第 13 节](https://www.math.mcgill.ca/atserunyan/Teaching_notes/dst_lectures.pdf#page=48)。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 令 $E=\{x\in X:x(i)=1\text{ 对无穷多个 }i\text{ 成立}\}$。写出一个 $G_\delta$ 表示；另外，分别为 $E$ 和 $X\setminus E$ 给出闭投影见证。对 $E$ 可让见证列出严格递增的坐标，对补集可令见证的第一项指定起点。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 令 $C\subseteq X\times X$ 由如下两种情形组成：$x=\mathbf 0$ 且 $y(0)=0$；或者 $y(0)\ge1$ 且 $x(y(0)-1)>0$。证明 $C$ 闭，且每个 $x$ 都有见证。是否存在连续映射 $s:X\to X$，对每个 $x$ 都给出一个满足 $(x,s(x))\in C$ 的见证？

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 设 $f:X\to X$ 是 Borel 可测的，即每个开集的原像都是 Borel 集。用逐坐标等式证明其图像 $\{(x,y):f(x)=y\}$ 是 Borel 集。再证明对任意解析集 $A\subseteq X$，$f(A)$ 解析。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 证明不存在 Borel 集 $B\subseteq X\times X$，使每个 Borel 子集 $A\subseteq X$ 都等于某个 $B_p=\{x:(p,x)\in B\}$。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 另固定一个编号双射 $e_0:\mathbb N^{<\mathbb N}\to\mathbb N$。用 $0,1$ 序列记录树的成员资格，令 $\mathrm{Tr}\subseteq X$ 为所有树代码（允许空树），$\mathrm{IF}\subseteq\mathrm{Tr}$ 为有无限分支的树代码。证明 $\mathrm{Tr}$ 在 $X$ 中闭，$\mathrm{IF}$ 作为 $X$ 的子集是解析集。对任一解析集 $A\subseteq X$，构造连续映射 $\varphi:X\to\mathrm{Tr}$ 使 $A=\varphi^{-1}(\mathrm{IF})$。由此证明 $\mathrm{IF}$ 甚至不是 $\mathrm{Tr}$ 的相对 Borel 子集。

</div>
