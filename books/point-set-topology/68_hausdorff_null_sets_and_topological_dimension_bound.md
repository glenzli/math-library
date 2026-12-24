# 第六十八章　从 Hausdorff 零量到覆盖维数上界：逐层推出单纯形内部

上一章已证明度量上很小的集合经过 Lipschitz 映射不会突然变成正 Hausdorff 量集合，并展示相同拓扑可以具有不同 Hausdorff 维数。本章的核心目标是证明，对于紧度量空间，覆盖维数永远不超过 Hausdorff 维数。我们将使用之前的神经复形映射：如果原空间的某个整数指数 Hausdorff 量为零，那么映到有限神经复形中的像同样为零。由于一块足够高维的单纯形内部具有正量，可以在每块内部选一个避开该像的中心点，并将剩下的点径向推到边界。不断降低像所在的复形维数，最终得到所需的开覆盖重数上界。

## 68.1　距离归一化权重的 Lipschitz 性

设 $(X,d)$ 为紧度量空间，$\mathcal U=\{U_1,\ldots,U_r\}$ 为有限非空开覆盖。第六十章用距离给出未归一化权重
$$
\psi_j(x)=
\begin{cases}
d(x,X\setminus U_j),&U_j\ne X,\\
1,&U_j=X,
\end{cases}
\qquad
\phi_j=\frac{\psi_j}{S},\quad S=\sum_{i=1}^r\psi_i.
$$
每个非恒定距离函数为 $1$ Lipschitz，因为三角不等式给出 $d(x,F)\leq d(x,y)+d(y,F)$，交换 $x,y$ 再组合便得 $|d(x,F)-d(y,F)|\leq d(x,y)$。恒定权重也满足这个 Lipschitz 上界。因此 $S$ 为 Lipschitz 函数，常数至多 $r$。因各点至少一个权重正，且 $X$ 紧，存在 $c>0$ 使 $S(x)\geq c$ 对所有点成立；各 $\psi_j$ 也一致有界，记 $M=\max_j\sup_x\psi_j(x)$。

**引理 68.1（神经映射为 Lipschitz 映射）。** 映射 $f:X\to|N(\mathcal U)|$、$f(x)=(\phi_1(x),\ldots,\phi_r(x))$ 对目标标准欧氏度量为 Lipschitz。

**证明。** 对任意两点 $x,y$，
$$
\begin{aligned}
|\phi_j(x)-\phi_j(y)|
&\leq \frac{|\psi_j(x)-\psi_j(y)|}{S(x)}
+\psi_j(y)\left|\frac1{S(x)}-\frac1{S(y)}\right|\\
&\leq \left(\frac1c+\frac{Mr}{c^2}\right)d(x,y).
\end{aligned}
$$
因此所有坐标都是 Lipschitz，且共有限个，从而标准欧氏坐标映射也 Lipschitz，常数至多 $\sqrt r(1/c+Mr/c^2)$。第六十章已经证明正系数的下标构成神经复形的单纯形，所以像的值域确实落在其几何实现中。证毕。

如果 $\mathcal H^s(X)=0$，则由定理 67.1，像集 $f(X)$ 的 $\mathcal H^s$ 也为零。同时 $f(X)$ 因 $X$ 紧而为紧集。这样便拥有两个重要条件：它不可能填满足够高维的任何单纯形内部，且它与被选来避开的中心点之间存在正的距离下界。

## 68.2　单纯形内避开一个点的径向推出

在标准坐标实现中，考虑一个闭单纯形
$$
\sigma=\{z\in[0,1]^J:\textstyle\sum_{i\in J}z_i=1\},
$$
其中 $J$ 为有限非空顶点集，其他环境坐标统一为零。取相对内部一点 $q$，即 $q_i>0$ 对 $i\in J$ 成立。对 $z\in\sigma\setminus\{q\}$ 定义
$$
\rho(z)=\max_{i\in J}\left(1-\frac{z_i}{q_i}\right),\qquad
R_q(z)=q+\frac{z-q}{\rho(z)}.
\tag{68.1}
$$
因为 $z,q$ 的坐标和均为一且两者不同，至少一个 $z_i<q_i$，故 $\rho(z)>0$；又所有 $z_i$ 非负，故 $\rho(z)\leq1$。当 $z$ 位于边界时，某个 $z_i=0$，因此 $\rho(z)=1$，$R_q(z)=z$。

**引理 68.2（远离中心的径向推出）。** $R_q:\sigma\setminus\{q\}\to\partial\sigma$ 连续，边界上恒等，并且在任何不含 $q$ 的紧子集 $E\subseteq\sigma$ 上为 Lipschitz 映射。

**证明。** 各坐标函数 $1-z_i/q_i$ 连续且 Lipschitz，有限个函数的最大值也 Lipschitz，因为
$$
|\max_i a_i-\max_i b_i|\leq\max_i|a_i-b_i|.
$$
再因 $\rho>0$，式 (68.1) 在定义域内连续。对任意 $i$，由 $1-z_i/q_i\leq\rho(z)$ 得
$$
(R_q(z))_i=q_i+\frac{z_i-q_i}{\rho(z)}\geq0.
$$
至少一个坐标实现有限最大值，在该坐标上正好有 $(R_q(z))_i=0$。又输出各坐标和为一，因此 $R_q(z)$ 落在单纯形边界。前面已经验证边界处 $\rho=1$，故边界保持不变。

给定非空紧集 $E$ 且 $q\notin E$，连续正函数 $\rho$ 在 $E$ 上取得正最小值 $\rho_0$。取 $\rho$ 的一个 Lipschitz 常数 $L_\rho$，对 $z,w\in E$ 得
$$
\begin{aligned}
\|R_q(z)-R_q(w)\|_2
&\leq\frac{\|z-w\|_2}{\rho_0}
+\|w-q\|_2\frac{|\rho(z)-\rho(w)|}{\rho(z)\rho(w)}\\
&\leq \left(\frac1{\rho_0}
+\frac{\operatorname{diam}(\sigma)L_\rho}{\rho_0^2}\right)\|z-w\|_2.
\end{aligned}
$$
因此在 $E$ 上 Lipschitz。空集情形自动满足，证毕。

注意径向推出在中心 $q$ 本身未定义，因此不能对整个单纯形无条件使用。但下一步只需在一个不经过中心的紧像集上进行，这时不会遇到分母趋零导致失控的问题。

## 68.3　同时处理有限复形中的所有高维单纯形

记 $\operatorname{sk}_d L$ 为有限单纯复形 $L$ 的 $d$ 骨架，即维数不超过 $d$ 的所有单纯形的几何实现并。若 $L$ 最大单纯维数为 $d$，则 $|L|=\operatorname{sk}_d L$。

**命题 68.1（零集可逐层推出高维内部）。** 设 $s\geq1$ 为整数，$E\subseteq|L|$ 为紧集，满足 $\mathcal H^s(E)=0$。若 $d\geq s$ 且 $E\subseteq\operatorname{sk}_d L$，则存在连续映射
$$
r:E\to \operatorname{sk}_{d-1}L
$$
满足 $\mathcal H^s(r(E))=0$。此外，它在 $E$ 中原来属于任何低维单纯形的点上保持恒等，并将每个高维单纯形中的点送到该单纯形自身的边界。因此映射不会向一个点的最小原单纯形中添加任何新顶点下标。

**证明。** 对 $L$ 中每个 $d$ 维单纯形 $\sigma$，其相对内部含有一个 $d$ 维相对开球。由于 $d\geq s$，上一章引理 67.2 的推论说明该相对内部不能为 $\mathcal H^s$ 零集。可是 $E$ 的量为零，故不可能包含全部相对内部。于是可为每个这样的 $\sigma$ 选一个 $q_\sigma\in\operatorname{relint}(\sigma)\setminus E$。

在 $E\cap\sigma$ 上使用 $R_{q_\sigma}$ 推出，将点送到 $\partial\sigma$；在 $E\cap\operatorname{sk}_{d-1}L$ 上取恒等映射。这些定义在交集上相容：两个不同的 $d$ 维单纯形最多交于共同的真面，而各自径向推出都固定边界；因此也与在低维骨架上取恒等相容。所有这些分块都是 $E$ 的闭子集，共有限多个，且覆盖 $E$，由有限闭集拼接引理得到连续映射 $r$。其值域包含于低一维骨架。

对于每个 $d$ 维 $\sigma$，分块 $E\cap\sigma$ 紧并避开所选中心，所以由引理 68.2 在它上面的径向推出为 Lipschitz；据定理 67.1，该分块的像仍为 $\mathcal H^s$ 零集。低维分块保持恒等，量仍为零。整个像为有限个这类零集的并，故为零。最后每个点的移动始终在其所在单纯形之内或直接固定，因而不会增加其最小单纯形的顶点集合，证毕。

这里不需要断言拼接后的整个 $r$ 在全体 $E$ 上具有一个统一 Lipschitz 常数。为了保持零量，仅需每个有限闭分块上的 Lipschitz 性，以及有限零集的并仍为零集。这样避免了控制跨单纯形边界的距离估计。

## 68.4　Hausdorff 零量推出覆盖维数上界

**定理 68.1（紧度量空间的维数比较）。** 设 $X$ 为非空紧度量空间，$n$ 为非负整数。若
$$
\mathcal H^{n+1}(X)=0,
$$
则 $\dim X\leq n$。特别地
$$
\dim X\leq\dim_H X.
\tag{68.2}
$$

**证明。** 固定任意有限非空开覆盖 $\mathcal U=\{U_1,\ldots,U_r\}$，利用引理 68.1 构造 Lipschitz 神经映射 $f:X\to|N(\mathcal U)|$。其像 $E=f(X)$ 紧，并由定理 67.1 满足 $\mathcal H^{n+1}(E)=0$。

若神经复形单纯维数已不超过 $n$，则直接令 $g=f$。否则设最大单纯维数为 $d>n$，应用命题 68.1（$s=n+1$）将 $E$ 推入 $(d-1)$ 骨架，所得像仍紧且具有零 $\mathcal H^{n+1}$ 量。依次重复这个过程，有限次后得到连续映射
$$
g:X\longrightarrow \operatorname{sk}_n N(\mathcal U)
$$
且每个点的正坐标下标包含于原 $f$ 的正坐标下标。理由是每一步径向推出都只在其原有单纯形内改变其内部点、固定其边界点；因而不会出现原来未使用的顶点。

将 $g$ 写成标准重心坐标 $(g_1,\ldots,g_r)$，令
$$
V_j=\{x:g_j(x)>0\}\qquad(1\leq j\leq r).
$$
这些集合均在 $X$ 中开；因 $g$ 每点的坐标和为一，删去空集后它们仍覆盖 $X$。若 $x\in V_j$，则由正坐标的包含关系，$f_j(x)>0$，因而 $x\in U_j$，这证明 $\{V_j\}$ 加细原覆盖。另一方面 $g(x)$ 位于 $n$ 骨架中，故每点最多有 $n+1$ 个正坐标，即覆盖重数不超过 $n+1$。任何有限开覆盖都能这样细化，得 $\dim X\leq n$。

最后若 $\dim_H X=D<\infty$，取 $n=\lfloor D\rfloor$，则 $n+1>D$，由 Hausdorff 维数定义及指数变化引理，有 $\mathcal H^{n+1}(X)=0$，故 $\dim X\leq n\leq D$。若 $\dim_H X=\infty$，相应上界自动成立。证明完成。证毕。

这个论证说明度量零量之所以能产生拓扑维数上界，并不只是因为空间“很小”，而是因为零量性质允许我们一次次在神经复形的高维内部找到缺点，再把像推出该层。每次推出保持原覆盖成员的标签限制，最后才真正生成一个重数受控的开加细。

## 68.5　用两种维数分别提供上下界

若 $X$ 为非退化连通紧度量空间，定理 59.1 给出 $\dim X\geq1$。由定理 68.1 得 $\dim_H X\geq1$，这意味着其任何兼容度量都不能让 Hausdorff 维数降到一以下。

另一方面第五十九章的零维 Cantor 型空间并不被强制拥有零 Hausdorff 维数，覆盖维数只提供了下界。上一章的雪花区间已经给出严格不等式：覆盖维数为一，Hausdorff 维数可通过指数 $\alpha$ 调到 $1/\alpha$。因此一般不能将定理 68.1 反转为从高 Hausdorff 维数推出同样高的覆盖维数。

对于某些对象，如果可以用显式 Lipschitz 上界独立估计 $\dim_H X\leq n$，同时能在其中找到一个覆盖维数为 $n$ 的闭子空间，则由闭子空间维数单调性和式 (68.2)，可立即得到 $\dim X=n$ 及 $\dim_H X=n$。这种把拓扑下界和度量上界分别建立再夹逼的策略，在包含光滑片段的紧空间上经常特别自然。

## 习题

[查看本章题解](SOLUTIONS.md#第六十八章)

<div data-mb-exercise="ch68-ex01" data-mb-answer="ch68-ex01-answer">

**练习 68.1（径向推出的数值）。** 在 $\Delta^2$ 中取 $q=(1/3,1/3,1/3)$，令 $z=(1/2,1/3,1/6)$。计算式 (68.1) 的 $\rho(z)$ 和 $R_q(z)$，验证输出正好落在边界。

</div>

<div data-mb-exercise="ch68-ex02" data-mb-answer="ch68-ex02-answer">

**练习 68.2（边界不增加顶点标签）。** 设 $q$ 为某个标准单纯形的内部点。若 $z$ 在原单纯形的一个真面上，证明 $R_q(z)=z$；若 $z$ 在内部且 $z\ne q$，证明其像仍在同一单纯形且至少失去一个正坐标。

</div>

<div data-mb-exercise="ch68-ex03" data-mb-answer="ch68-ex03-answer">

**练习 68.3（高维内部必须避开零量集）。** 设 $E\subseteq\Delta^3$ 为紧集且 $\mathcal H^2(E)=0$。证明可以选择一点 $q$ 在三维单纯形的相对内部而不属于 $E$。再说明径向推出以后像集仍具有零 $\mathcal H^2$ 量。

</div>

<div data-mb-exercise="ch68-ex04" data-mb-answer="ch68-ex04-answer">

**练习 68.4（维数比较的整数边界）。** 若紧度量空间 $X$ 的 Hausdorff 维数为 $3/2$，证明覆盖维数至多一。若已知它连通且有两个不同点，证明覆盖维数恰为一。

</div>

<div data-mb-exercise="ch68-ex05" data-mb-answer="ch68-ex05-answer">

**练习 68.5（小量假设如何给出零维）。** 若非空紧度量空间 $X$ 满足 $\mathcal H^1(X)=0$，用定理 68.1 和第五十九章的零维判据证明每个点的任意开邻域内都能找到开闭邻域。若再假设 $X$ 连通，说明它只能有一个点。

</div>
