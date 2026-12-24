# 第五十八章　函数空间的乘法为何需要紧生成：k 积、求值与指数律

第十一章介绍紧开拓扑时，在输入空间局部紧 Hausdorff 的条件下证明了求值连续和指数律。本章将这个条件重新放到任意 Hausdorff 紧生成空间的框架中，先给出一个明确的失败例子：在无穷维 Hilbert 空间上，普通紧开拓扑不能保证函数与输入同时变化时求值连续。然后利用 $k$ 化，将普通积和紧开函数空间都调整到紧生成拓扑。这样即使输入空间不局部紧，也可以重新建立连续映射的参数化等价。

## 58.1　乘积在局部紧因子存在时不必调整

若 $X,Y$ 都是 Hausdorff $k$ 空间，定义它们的 $k$ 积为
$$
X\times_kY=k(X\times Y),
\tag{58.1}
$$
其中括号内采用普通积拓扑，再按上一章作 $k$ 化。这个定义不改变底集和任何原有紧子空间的拓扑。

**定理 58.1（局部紧因子与普通积）。** 若 $X$ 为 Hausdorff $k$ 空间，$Y$ 为局部紧 Hausdorff 空间，则普通积 $X\times Y$ 已为 $k$ 空间。因此与 $X\times_kY$ 的拓扑相同。

**证明。** 设 $A\subseteq X\times Y$，其与任意紧子集的交均相对闭。给定 $(x,y)\notin A$，先考察纤维
$$
A_x=\{v\in Y:(x,v)\in A\}.
$$
对任意紧 $L\subseteq Y$，集合 $\{x\}\times L$ 紧，故 $A_x\cap L$ 在 $L$ 中闭。由于 $Y$ 局部紧 Hausdorff 而为 $k$ 空间，得 $A_x$ 在 $Y$ 中闭。于是可取一个含 $y$ 的开邻域 $V$，使其闭包 $K=\overline V$ 紧且 $K\cap A_x=\varnothing$。

定义投影集合
$$
P_K=\{u\in X:\text{ 存在 }v\in K,\ (u,v)\in A\}.
$$
任给紧子集 $C\subseteq X$，集合 $C\times K$ 紧，根据假设 $A\cap(C\times K)$ 为紧空间中的闭子集，故紧。其到 $C$ 的第一坐标投影恰为 $P_K\cap C$，后者紧且在 Hausdorff 空间 $C$ 中闭。由于此结论对任意紧 $C$ 成立，$X$ 的 $k$ 性质推出 $P_K$ 闭。又因 $K\cap A_x=\varnothing$，有 $x\notin P_K$。于是
$$
(X\setminus P_K)\times V
$$
是含 $(x,y)$ 的开邻域且与 $A$ 不交。故 $A$ 闭，从而普通积为 $k$ 空间，证毕。

因此若参数是闭区间、有限维局部紧流形等，往往仍可直接使用普通积；若两个因子都不局部紧，使用 $k$ 积则给出统一的保证。这里并不声称后一情形中的每个普通积都必然失败，而是将紧生成作为需要明确检查的性质。

## 58.2　普通紧开拓扑中的求值失败例子

回忆若 $Y,Z$ 为拓扑空间，记 $C(Y,Z)$ 为连续映射集合。其紧开拓扑由以下集合为子基：
$$
[K,U]=\{f:f(K)\subseteq U\},\quad K\subseteq Y\text{ 紧},
\ U\subseteq Z\text{ 开}.
\tag{58.2}
$$
当 $Z$ Hausdorff 时，这个函数空间也是 Hausdorff：若 $f,g$ 为不同的函数，取一点 $y$ 使 $f(y)\ne g(y)$，在 $Z$ 中为二值选不交开邻域，就可利用紧单点 $\{y\}$ 的两组子基集分离两个函数。

令 $Y=\ell^2(\mathbb N)$，取通常的平方可和范数拓扑，$Z=\mathbb R$，于是 $Y,Z$ 都为度量空间而且也是 $k$ 空间。考察通常拓扑下的映射
$$
\operatorname{ev}:C(Y,\mathbb R)\times Y\to\mathbb R,\qquad
(f,y)\longmapsto f(y).
$$

**定理 58.2（求值未必连续）。** 采用普通紧开拓扑及普通积拓扑，以上求值映射在零函数和零向量组成的点 $(0,0)$ 不连续。

**证明。** 设有包含零函数与零向量的任意基本积邻域 $\mathcal U\times V$，其中 $\mathcal U$ 是含零函数的有限个紧开子基集的交：
$$
\mathcal U=\bigcap_{j=1}^{r}[K_j,U_j].
$$
令 $K=\bigcup_jK_j$，为紧集。若其中某个 $K_j$ 非空，则 $U_j$ 必包含零。由于 $V$ 是零向量的开邻域，包含一个正半径球。这个球不可能包含在 $K$ 中：取球内固定正长度的无限多个正交基向量倍数，其两两距离相同且正，这个点列无收敛子列，与紧度量空间序列紧致矛盾。因此存在 $y\in V\setminus K$。

若 $K$ 非空，因它闭且 $y\notin K$，到 $K$ 的距离 $\operatorname{dist}(y,K)$ 为正。定义
$$
g(w)=\frac{2\operatorname{dist}(w,K)}{\operatorname{dist}(y,K)}.
$$
到非空闭集的距离函数是 $1$ Lipschitz 连续，故 $g:Y\to\mathbb R$ 连续。它在 $K$ 上为零，在 $y$ 处等于 $2$。所以 $g\in[K_j,U_j]$ 对每个 $j$ 成立，因而 $g\in\mathcal U$；若 $K$ 为空，可直接取恒为 $2$ 的连续函数，此时所有子基条件无非空点要求。

最后 $(g,y)\in\mathcal U\times V$，但是求值为 $2$，不属于 $(-1,1)$。任意含 $(0,0)$ 的基本积邻域都存在如此见证，故求值在该点不连续。证毕。

普通紧开拓扑确实控制函数在每个事先指定的紧集上的值。但在无穷维空间的任何小开球中，总有一些点逃出这些有限指定紧集的并；求值的输入点可能恰好跑到那里，产生不受控制的值。下一节用紧生成拓扑修正这一问题。

## 58.3　紧生成函数空间与求值

定义紧生成函数空间
$$
C_k(Y,Z)=k(C(Y,Z)),
\tag{58.3}
$$
括号内采用紧开拓扑。令 $Y,Z$ 均为 Hausdorff $k$ 空间，则 $C(Y,Z)$ Hausdorff，因此上述构造有意义，且 $C_k(Y,Z)$ 是 Hausdorff $k$ 空间。

**定理 58.3（k 意义下的求值连续）。** 映射
$$
\operatorname{ev}:C_k(Y,Z)\times_kY\to Z,
\quad (f,y)\mapsto f(y)
$$
连续。

**证明。** 按上一章命题 57.1，只需在定义域任意紧子集 $L$ 上检查连续性。由 $k$ 化不改变紧子集及其诱导拓扑，$L$ 在普通积 $C_k(Y,Z)\times Y$ 中紧。它在第二因子中的投影
$$
D=\{y\in Y:(f,y)\in L\text{ 对某个 }f\}
$$
紧且 Hausdorff。

考虑限制映射 $r:C_k(Y,Z)\to C(D,Z)$，右侧采用普通紧开拓扑。它连续：对紧 $K\subseteq D$ 和开 $U\subseteq Z$，$K$ 也作为 $Y$ 的子集紧，而 $r^{-1}([K,U])$ 正是普通 $C(Y,Z)$ 的相应紧开子基集，在更强的 $C_k(Y,Z)$ 中开。因此映射
$$
L\longrightarrow C(D,Z)\times D,\qquad
(f,y)\longmapsto(f|_D,y)
$$
连续。因 $D$ 为紧 Hausdorff 空间，所以局部紧，适用第十一章的普通紧开求值连续性定理。与该求值复合便得到 $\operatorname{ev}|_L$ 连续。任意紧 $L$ 上均如此，定义域又是 $k$ 空间，因此整个求值连续。证毕。

该证明的关键不是试图为原来无限维输入空间构造局部紧邻域，而是对每个紧探测参数集 $L$，它实际使用的输入值只组成一个紧 Hausdorff 子空间 $D$，在这个子空间上原本的局部紧版本已经足够。

## 58.4　连续参数族与连续二元函数的指数律

对 Hausdorff $k$ 空间 $X,Y,Z$，分别记 $\operatorname{Cont}(X,Z)$ 为连续映射的集合。在这里先讨论集合层面的自然双射，不额外声称函数空间本身的拓扑同胚。

**定理 58.4（紧生成指数律）。** 有自然双射
$$
\operatorname{Cont}(X\times_kY,Z)
\cong
\operatorname{Cont}(X,C_k(Y,Z)).
\tag{58.4}
$$
对应方向分别为
$$
F\longmapsto\big(x\mapsto[y\mapsto F(x,y)]\big),
\qquad
g\longmapsto\big((x,y)\mapsto g(x)(y)\big).
$$

**证明。** 先设 $F:X\times_kY\to Z$ 连续。对固定 $x$，映射 $Y\to X\times Y$、$y\mapsto(x,y)$ 在普通积中连续。由于 $Y$ 是 $k$ 空间，上一章命题 57.2 说明到 $k$ 积中也连续，所以 $F(x,-):Y\to Z$ 连续，赋值 $\Phi(x)=F(x,-)$ 有意义。

为证 $\Phi:X\to C_k(Y,Z)$ 连续，取任意紧 $C\subseteq X$。先证明 $\Phi|_C:C\to C(Y,Z)$ 对普通紧开拓扑连续。给定子基 $[D,U]$ 及 $x_0\in C$ 满足 $F(x_0,D)\subseteq U$。如果 $D$ 为空，无需证明。若非空，则 $C\times D$ 是普通积中的紧 Hausdorff 子空间，故其到 $X\times_kY$ 的包含映射连续（由紧生成化保留原紧子空间）。因此 $F|_{C\times D}$ 连续。

在 $C\times D$ 中，$F^{-1}(U)$ 的相对原像开且包含 $\{x_0\}\times D$。对于每个 $y\in D$，选含 $(x_0,y)$ 的积开邻域 $V_y\times W_y$ 包含于此相对原像；由 $D$ 紧，可取有限个 $W_y$ 覆盖 $D$，交叠对应的 $V_y$ 得 $C$ 中含 $x_0$ 的开邻域 $V$，且 $F(V\times D)\subseteq U$。于是 $\Phi(V)\subseteq[D,U]$。这证明 $\Phi|_C$ 到普通紧开空间连续。又 $C$ 为紧 Hausdorff 所以是 $k$ 空间，上一章命题 57.2 立即给出 $\Phi|_C:C\to C_k(Y,Z)$ 连续。最后 $X$ 为 $k$ 空间，紧子空间连续性判据得 $\Phi$ 连续。

反方向给定 $g:X\to C_k(Y,Z)$ 连续，普通积映射 $(x,y)\mapsto(g(x),y)$ 连续。对其源和目标作 $k$ 化仍然连续（上一章命题 57.2 后的结论），因此得到连续映射
$$
X\times_kY\longrightarrow C_k(Y,Z)\times_kY.
$$
再与定理 58.3 的求值复合，得到 $(x,y)\mapsto g(x)(y)$ 连续。两种操作在每个 $x,y$ 上互逆，由定义直接得到所述自然双射。证毕。

这个结论将“带参数的连续变形”与“在函数空间中连续移动”联系起来。需要记住，普通积和原始紧开拓扑在缺少局部紧条件时并不必然满足此连续性互换；目前证明的是作紧生成调整后的版本。

## 习题

[查看本章题解](SOLUTIONS.md#第五十八章)

<div data-mb-exercise="ch58-ex01" data-mb-answer="ch58-ex01-answer">

**练习 58.1（紧参数时不用修改积）。** 设 $X$ 为 Hausdorff $k$ 空间，$T=[0,1]$。证明 $X\times T$ 与 $X\times_kT$ 的拓扑相同。若 $Z$ 为 Hausdorff $k$ 空间，解释一个普通连续同伦 $H:X\times T\to Z$ 如何给出 $X\to C_k(T,Z)$ 的连续映射。

</div>

<div data-mb-exercise="ch58-ex02" data-mb-answer="ch58-ex02-answer">

**练习 58.2（无限维空间的紧障碍）。** 在 $\ell^2(\mathbb N)$ 中取标准单位向量 $e_n$。证明 $\|r e_n-r e_m\|_2=\sqrt2\,r$ 对 $n\ne m$ 成立。进一步证明任意含零的开球不包含于任何紧集，并说明为何到紧集的距离函数可用于构造求值反例。

</div>

<div data-mb-exercise="ch58-ex03" data-mb-answer="ch58-ex03-answer">

**练习 58.3（紧集上的限制）。** 设 $Y,Z$ 为 Hausdorff $k$ 空间、$D\subseteq Y$ 紧。严格证明限制映射 $C_k(Y,Z)\to C(D,Z)$ 对普通目标紧开拓扑连续，再利用紧生成化的映射性质证明到 $C_k(D,Z)$ 也连续。

</div>

<div data-mb-exercise="ch58-ex04" data-mb-answer="ch58-ex04-answer">

**练习 58.4（一个明确连续参数族）。** 固定 $v\in\ell^2(\mathbb N)$，令 $F(t,y)=t\langle y,v\rangle$（实 Hilbert 空间）。证明 $F:[0,1]\times\ell^2\to\mathbb R$ 在普通积拓扑连续，再用指数律证明参数映射 $t\mapsto(y\mapsto t\langle y,v\rangle)$ 到 $C_k(\ell^2,\mathbb R)$ 连续。

</div>

<div data-mb-exercise="ch58-ex05" data-mb-answer="ch58-ex05-answer">

**练习 58.5（单点投影的检验）。** 设 $X$ 为 Hausdorff $k$ 空间，$Y$ 局部紧 Hausdorff，$A\subseteq X\times Y$ 满足与所有紧子集交均闭的条件。按照定理 58.1 的证明，取任意紧 $K\subseteq Y$，严格证明 $P_K=\{x:A\cap(\{x\}\times K)\ne\varnothing\}$ 在 $X$ 中闭，并指出紧性与 Hausdorff 性分别在哪一步使用。

</div>
