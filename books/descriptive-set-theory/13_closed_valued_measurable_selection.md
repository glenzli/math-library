# 第十三章　从可测的命中测试，构造一列稠密选择

面对每个参数的一整块闭集，知道它是否真的和一个小开球相交，往往比直接给出一个点容易。若这些小开球的命中条件都可测，就可以一步步把候选范围缩紧。这次不必扩充 $\sigma$-代数；而且换一个起始开集重复同样的选择，能得到一列在每个闭值中稠密的点。

## 13.1　闭值的开集命中

令 $(\Omega,\mathscr M)$ 为可测空间，$Y$ 为 Polish 空间。赋给每个 $\omega\in\Omega$ 一个非空闭集 $F(\omega)\subseteq Y$。对 $Y$ 的开集 $U$，记
$$
D_U=\{\omega:F(\omega)\cap U\ne\varnothing\}.
$$
若每个 $D_U$ 均在 $\mathscr M$ 中，称 $F$ **开集命中可测**，也常称弱可测或 Effros 可测。验证一组可数拓扑基的命中集即可，因为任意开集是可数个基开集的并。若 $F$ 由一个关系给出，这个条件是在要求某些投影已属于原来的 $\sigma$-代数；[上一章](12_analytic_uniformization_by_prefixes.md)的解析一致化并不自动保证这一点。

**定理 13.1（Kuratowski–Ryll-Nardzewski 可测选择）。** 满足上述条件的 $F$ 存在一个 $\mathscr M$-可测函数 $s:\Omega\to Y$，使 $s(\omega)\in F(\omega)$。

**证明。** 固定 $Y$ 上一个完备相容度量，枚举以一组稠密点为中心、有正有理半径的开球 $B_0,B_1,\ldots$。对每个参数，递归选择一个编号最小的球 $B_{j_n(\omega)}$：它命中 $F(\omega)$，直径至多 $2^{-n}$，且其闭包在上一步的开球内；第一步的上一个开集取为 $Y$。存在性来自度量拓扑：在上一步命中的一点附近，可选闭包仍在那个开集里的、任意小的基球。

编号的可测性由归纳得到。在固定了上一步编号的参数块上，哪些编号满足「尺度与闭包包含」只取决于已固定的球，不再取决于参数。对这些候选选最小的命中编号，可用一个可测命中集去掉此前编号的可测命中集，得到可测参数块。每个新编号的集合是这些块按上一步编号的可数并，仍可测。

令 $c_n(\omega)$ 是被选球的中心。这是可数值可测函数，且对 $m\ge n$，$c_m(\omega)$ 都在第 $n$ 个球的闭包内，两点距离不超过其直径。完备性给出极限 $s(\omega)$。第 $n$ 个球也命中闭集 $F(\omega)$，故 $\operatorname{dist}(s(\omega), F(\omega))\le2^{-n}$，令 $n\to\infty$ 得 $s(\omega)\in F(\omega)$。为见可测性，对非平凡开集 $U$，实函数 $\operatorname{dist}(c_n(\omega),Y\setminus U)$ 可测并收敛到 $\operatorname{dist}(s(\omega),Y\setminus U)$，其严格为正当且仅当 $s(\omega)\in U$。空集与全空间立即可判定。于是 $s$ 的开集原像可测。

该证明用的是选定的完备度量，不是任意一个给出同样拓扑的度量。闭包嵌套确定的 Cauchy 序列必须确实在 $Y$ 中收敛，才能保证不把候选点选到空间外。

## 13.2　一列可测点能恢复整个闭集

**命题 13.2（Castaing 稠密表示）。** 上述条件下存在一列可测选择 $s_j$，使
$$
F(\omega)=\overline{\{s_j(\omega):j\in\mathbb N\}}.
\tag{13.1}
$$
反过来，若闭值族有这样的表示，则它开集命中可测。

**证明。** 先用定理 13.1 取一个通用选择 $s$。对基开集 $U_j$，在可测参数域 $D_{U_j}$ 上用相同的缩球构造，只是第一步要求闭包落在 $U_j$ 内。所得极限落在 $F(\omega)\cap U_j$，且仍在这个参数域上可测；在其余参数处定义 $s_j=s$。分块后各 $s_j$ 都可测。若某开集命中 $F(\omega)$，它里面有一个基开集也命中 $F(\omega)$，相应的 $s_j(\omega)$ 就落在该开集里。于是这些点在 $F(\omega)$ 中稠密，闭性得到 (13.1)。反过来，开集与闭包相交当且仅当与原来的点集相交，故 $D_U=\bigcup_j\{\omega:s_j(\omega)\in U\}$ 可测。

由 (13.1)，固定 $y\in Y$ 时 $\operatorname{dist}(y,F(\omega))=\inf_j d(y,s_j(\omega))$。这个实函数可测，等式抹掉了某个单独选择如何编号。只知道一条选择并不能恢复闭值；稠密的一列才提供了全部命中信息。

## 13.3　闭关系在紧纤维方向上的直接推论

**命题 13.3。** 设 $X,Y$ 为 Polish 空间，$Y$ 是可数个紧集的并，且 $C\subseteq X\times Y$ 闭。则 $D=\pi_X(C)$ 是 Borel 集，并且存在 Borel 可测的 $s:D\to Y$，使 $(x,s(x))\in C$。

**证明。** 若 $K\subseteq Y$ 紧，则 $\pi_X(C\cap(X\times K))$ 闭。事实上，若 $x$ 不在像中，$\{x\}\times K$ 与闭集 $C$ 不交；对每个 $y\in K$ 找一个避开 $C$ 的乘积邻域，再用紧性取有限多个，交这些邻域的第一坐标就得到仍避开像的开邻域。由 $Y$ 的可数紧覆盖，$D$ 是可数个闭像的并，故 Borel。

任一开集 $U\subseteq Y$ 也可以写成可数个紧集的并：若 $U\ne Y$，把原来的各个紧集与闭条件 $\operatorname{dist}(y,Y\setminus U)\ge1/n$ 相交，再对 $n\ge1$ 取并即可；若 $U=Y$ 直接用原覆盖。因而 $\{x:C_x\cap U\ne\varnothing\}$ 同样是可数个闭像的并。限制到 $D$ 后，闭值 $C_x$ 非空且满足开集命中可测，定理 13.1 给出 Borel 选择。

例如取 $X=\mathbb R$ 与离散的 $Y=\{0,1\}$，关系由 $(-\infty,0]\times\{0\}$ 和 $[0,\infty)\times\{1\}$ 组成。它是闭的，存在一个在零处选定任意一侧值的 Borel 选择，却没有连续选择：左右半轴的值被迫不同。这个小例子区分了 Borel 选择与连续选择。命题 13.3 的假设是**整个**目标空间可数紧覆盖，不能仅从“每个截面闭”就推出其投影 Borel；在 Baire 空间上上一章已有反例。

术语与原始出处：K. Kuratowski、C. Ryll-Nardzewski，*A general theorem on selectors*，《Bull. Acad. Polon. Sci.》13 (1965), 397–403。稠密表示也可与[多值分析的 Castaing 表示讲义](https://cdn.docs.univr.it/documenti/OccorrenzaIns/matdid/matdid023819.pdf#page=117)对照。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 对 $F(x)=[x,x+1]$（$x\in\mathbb R$），直接写出一列 Borel 可测选择，使它们在每个闭值中稠密。再用这些选择说明开集命中可测。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 对第 13.3 节的两值闭关系，列出所有选择，检查它们是否 Borel 可测，证明没有连续选择。取 $x_n=1/n$ 和 $x_n=-1/n$ 可以看出什么？

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 设 $P$ 是第十二章所用的非 Borel 解析集，$C$ 为它的闭见证关系。若把这个关系的目标 $\mathcal N$ 换成某个可数紧覆盖的 Polish 空间，而要求新关系仍闭、投影仍恰为 $P$，这是否可能？

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 若闭值 $F(\omega)$ 有 (13.1) 的稠密可测选择，证明 $(\omega,y)\mapsto\operatorname{dist}(y,F(\omega))$ 对乘积 $\sigma$-代数可测，并推出 $F$ 的成员关系图可测。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 设 $X$ 是 Polish 空间，$Y$ 是紧度量空间，$C\subseteq X\times Y$ 为闭关系，$g:Y\to\mathbb R$ 连续。在非空截面的参数上定义 $m(x)=\min_{y\in C_x}g(y)$。先证 $m$ Borel 可测，再证明可以 Borel 可测地选择达到这个最小值的点。

</div>
