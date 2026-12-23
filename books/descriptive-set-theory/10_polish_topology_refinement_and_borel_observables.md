# 第十章　不改变 Borel 集的 Polish 拓扑细化

把实数轴上的有理点都涂黑。普通拓扑下一段区间总同时含黑点和非黑点，所以指示函数 $\mathbf 1_{\mathbb Q}$ 到离散空间 $\{0,1\}$ 不连续。但 $\mathbb Q$ 早已是 Borel 集。能否增加一些开集，让这个函数连续，同时既不增加任何 Borel 集，也不丢掉完备可分的度量？答案是肯定的；要小心的是，随意加开集并不能保证可完备度量化。

## 10.1　把一块切开，仍然完备

称一个拓扑为 **Polish**，若它由某个完备可分度量诱导，不要求原来写下的那个度量完备。用 $\mathcal B(\tau)$ 表示拓扑 $\tau$ 生成的 Borel $\sigma$-代数，写 $\tau'\supseteq\tau$ 表示原先的开集在新拓扑里仍然开。

**引理 10.1（闭、开及 $G_\delta$ 子空间）。** Polish 空间中的闭集及可数个开集的交，在相对拓扑中仍是 Polish。

**证明。** 闭集继承原来的完备度量；度量空间中的子空间具有由原空间可数基限制来的可数基，所以可分。对于开集 $U$，$U$ 为空或全空间时直接成立。其他情形在原空间 $X$ 上固定一个完备可分度量 $d$，把 $U$ 写成图像
$$
x\longmapsto\left(x,\frac1{d(x,X\setminus U)}\right)\quad\text{于 }X\times\mathbb R .
\tag{10.1}
$$
分母在 $U$ 中为正，图像参数映射连续，逆是第一坐标投影。若图像中的点列收敛到 $(x,t)$，$x\notin U$ 会使距离趋零、第二坐标趋于 $+\infty$，与有限实数 $t$ 矛盾。若 $x\in U$，第二坐标按连续性等于图像所规定的值。故图像闭。

若 $A=\bigcap_{n\ge0}U_n$，对每个非平凡的 $U_n$ 同时记录 (10.1) 的第二坐标。在 $X\times\mathbb R^{\mathbb N}$ 中，“第 $n$ 个坐标与第一坐标组成相应闭图像”仍为闭条件，因此记录的像闭。全空间的 $U_n$ 可用恒零坐标代替；空的 $U_n$ 使 $A=\varnothing$。参数映射连续，逆仍为第一投影。这里用到可数个 Polish 空间的积是 Polish：取各分量的完备度量 $d_n$，以 $\sum_{n\ge0}2^{-n-1}\min(1,d_n)$ 度量其积，Cauchy 列逐坐标收敛、尾和一致有界，得完备性；积有可数个有限坐标柱基，故可分。

**引理 10.2（沿开集或闭集切开）。** 若 $A$ 原来是开或闭，则保留 $A$ 和 $X\setminus A$ 上的原相对拓扑，并宣布两块都是开集，得到更细的 Polish 拓扑，且 Borel 集不变。

**证明。** 两块原来分别为开、闭子空间，故都 Polish。把两块上的完备度量截在 $1$，不同块各点间距离定为 $2$；Cauchy 列最终只在一块，因而收敛。这给出所称拓扑。若 $O$ 是新开集，可写作 $(A\cap U)\cup((X\setminus A)\cap V)$，其中 $U,V$ 原来开，故 $O$ 原来已是 Borel。原开集均为新开集，两个方向合起来给 Borel 集相等。

例如只把 $\{0\}$ 从 $\mathbb R$ 中切开，新拓扑仍保留任意不含 $0$ 的子空间上原有的局部开集。原来 $1/k$ 趋向 $0$，新拓扑下却不能：$\{0\}$ 已成为一个开邻域。Borel 集相同不意味着收敛列相同。

## 10.2　同时满足可数个拓扑要求

**引理 10.3（可数次细化有共同细化）。** 设 $\tau_n$ 均为同一集合 $X$ 上的 Polish 拓扑，且都比给定的 Polish 拓扑 $\tau$ 更细。由 $\bigcup_n\tau_n$ 生成的拓扑 $\widehat\tau$ 仍然 Polish。若每个 $\mathcal B(\tau_n)=\mathcal B(\tau)$，则 $\mathcal B(\widehat\tau)=\mathcal B(\tau)$。

**证明。** 把 $X$ 经 $x\mapsto(x,x,\ldots)$ 送到 $\prod_n(X,\tau_n)$。在积空间中，要求第 $n$ 坐标与第 $0$ 坐标作为集合 $X$ 的元素相等，这是闭条件：坐标到粗拓扑 $(X,\tau)$ 的恒等映射连续，而粗拓扑中的对角线因 Hausdorff 性而闭。取所有这些条件的交，得到一个闭子空间，正好是对角线的像。拉回积拓扑就是 $\widehat\tau$，故它 Polish。为核对 Borel 集，取每个 $\tau_n$ 的可数基；这些基元素的有限交给 $\widehat\tau$ 的可数基，均原来 Borel。任意新开集是可数个这样的基元素的并，因此原来 Borel。反向包含显然。

可数基这一步不能省略。以任意多的原 Borel 集生成拓扑，新开集可能需要不可数并，原 $\sigma$-代数并不承诺包含这样的并。

**定理 10.4（同时将 Borel 集变成开闭集）。** 若 $A_0,A_1,\ldots\in\mathcal B(\tau)$，则存在更细的 Polish 拓扑 $\tau'$，使所有 $A_n$ 均为开闭集，且 $\mathcal B(\tau')=\mathcal B(\tau)$。可以进一步使 $\tau'$ 零维，即有一个由开闭集组成的基。

**证明。** 先看单个集合。令 $\mathscr D$ 为可以用保留 Borel 集的 Polish 细化变成开闭的集合。引理 10.2 显示 $\mathscr D$ 包含全部闭集，定义显然与取补相容。若 $A_n\in\mathscr D$，分别选取细化，并以引理 10.3 取共同细化。在共同细化中 $A=\bigcup_n A_n$ 是开集；再用引理 10.2 切开 $A$ 与其补集，便使 $A$ 开闭。两次操作都保留原 Borel 集，所以 $\mathscr D$ 对可数并封闭。它是包含闭集的 $\sigma$-代数，而且若一个集合在保留 Borel 集的细化后开闭，它原先已 Borel。故 $\mathscr D=\mathcal B(\tau)$。由引理 10.3 把可数个单集细化合起来，即得同时开闭。

为得到零维拓扑，从已满足全部 $A_n$ 要求的拓扑 $\tau_0$ 开始。第 $k$ 步列出 $\tau_k$ 的可数基，对这批基元素使用刚证的同时开闭结论，得到 $\tau_{k+1}$。最终取所有 $\tau_k$ 的共同细化。因拓扑逐步变细，任意有限交落在某一个 $\tau_k$ 内，只需用该级的基细分。所有这些基元素在下一级已开闭，故在最终拓扑里仍开闭，并给出所需的基。引理 10.3 又保证最终拓扑 Polish 且 Borel 集不变。

## 10.3　让指定的 Borel 读数连续

**推论 10.5。** 设 $(X,\tau)$ Polish，且对每个 $k\ge0$，$f_k:X\to Y_k$ 是到第二可数拓扑空间的 Borel 映射。可在 $X$ 上选一个更细的零维 Polish 拓扑，保留原 Borel 集，并使所有 $f_k$ 同时连续。

**证明。** 对每个 $Y_k$ 取可数基 $\{U_{k,\ell}\}_{\ell\ge0}$（有限基可重复编号）。所有 $f_k^{-1}(U_{k,\ell})$ 都是原 Borel 集，且待处理的集合按 $(k,\ell)$ 有可数多个。用定理 10.4 将它们都变为开闭集。任意目标开集是基元素的并，故每个 $f_k$ 都连续。

例如 $\mathbb Q$ 是闭单点的可数并，所以可在 $\mathbb R$ 上让 $\mathbf1_{\mathbb Q}$ 连续，并仍保留通常的 Borel 集。另一方面，若要求对每个 $a\in\mathbb R$ 都让 $\mathbf1_{\{a\}}$ 连续，所有单点就会变成开集，所得只能是不可数离散拓扑，不可分。可数性是结论的实质条件，不只是写法上的方便。进一步的拓扑变换可与 [Anush Tserunyan，《Introduction to Descriptive Set Theory》第 12 节](https://www.math.mcgill.ca/atserunyan/Teaching_notes/dst_lectures.pdf#page=46) 对照。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在 $(0,1)$ 上给出一个与通常相对拓扑相同的完备度量。展示一列在通常距离下 Cauchy、在新距离下却不是 Cauchy 的点。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 切开 $\{0\}$ 与 $\mathbb R\setminus\{0\}$。刻画在新拓扑下一个实数列收敛到 $0$、收敛到非零 $a$ 的条件，并找一个只在新拓扑下连续的到离散空间 $\{0,1\}$ 的函数。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对每个 $q\in\mathbb Q$，只切开 $\{q\}$ 和其补集，再取这些拓扑的共同细化。证明每个有理点都孤立，$\mathbb Q$ 开，却仍不是闭集。为什么这不反驳定理 10.4？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 用 $\mathbb Q$ 的离散拓扑和无理数的通常相对拓扑拼成 $\mathbb R$ 上的拓扑。验证它 Polish、保留 Borel 集，并使 $\mathbf1_{\mathbb Q}$ 以及 $x\mapsto\lfloor x\rfloor$（值域为离散 $\mathbb Z$）同时连续。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 比较通常拓扑和从 $\{0\}$ 切开的拓扑中，集合 $\{0\}$ 是否无处稠密、是否为稀少集。由此说明 Borel 结构不决定哪一些集合稀少。

</div>
