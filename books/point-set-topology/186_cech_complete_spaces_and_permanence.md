# 第一百八十六章　Čech 完备空间的 Baire 性、乘积与完全可度量性

上一章给出了 Čech 完备性的定义和紧化无关性。它既涵盖局部紧空间，也可以表达非局部紧空间中的完备性质。本章证明 Čech 完备空间是 Baire 空间，且对可数乘积保持这一完备性；最后在可度量空间中证明，它恰等价于存在相容的完备度量。这建立了非度量紧化描述与熟悉的度量完备性之间的联系。

## 186.1 Baire 性

称空间 $X$ 为 Baire，若任意可数族稠密开集的交仍然稠密（第139章）。紧 Hausdorff 空间为 Baire 空间；证明可取一系列非空开邻域的闭包逐级嵌套，利用紧性保证闭包有公共点。

**定理186.1。** 每个非空 Čech 完备空间都是 Baire 空间。

**证明。** 由定义，取紧 Hausdorff 紧化 $K$，使
$$
X=\bigcap_{n\ge1}U_n,\qquad U_n\text{ 在 }K\text{ 中开}.
$$
每个 $U_n$ 包含稠密 $X$，故在 $K$ 中稠密。给定一族 $X$ 中稠密开集 $V_n$，由子空间拓扑可选 $K$ 中开集 $W_n$ 使 $V_n=X\cap W_n$。因为 $V_n$ 在 $X$ 中稠密且 $X$ 在 $K$ 中稠密，$V_n$ 在 $K$ 中也稠密，故包含它的 $W_n$ 稠密。

紧 Hausdorff 的 Baire 性给出
$$
Z=\left(\bigcap_{n\ge1}U_n\right)\cap
\left(\bigcap_{n\ge1}W_n\right)
$$
在 $K$ 中稠密。由于 $Z\subseteq X$ 且 $Z=\bigcap_n V_n$，它在子空间 $X$ 中也稠密：任意非空相对开子集是 $X\cap O$（某个 $K$ 中开集 $O$），其中 $O$ 非空，$Z$ 与 $O$ 相交的点属于 $X$，故命中该相对开子集。因此 $X$ 为 Baire。$\square$

这意味着不存在非空 Čech 完备空间同时写成可数个无处稠密子集的并。例如通常拓扑下的有理数空间 $\mathbb Q$ 不是 Čech 完备：它由可数个没有内部的闭单点构成，因而不是 Baire。这也表明 Čech 完备性不对所有子空间保持，即便原空间 $\mathbb R$ 局部紧且 Čech 完备。

## 186.2 可数乘积的保持性

**定理186.2。** 任意可数族非空 Čech 完备空间的乘积仍为 Čech 完备。

**证明。** 对每个 $X_n$ 选紧 Hausdorff 紧化 $K_n$，使 $X_n=\bigcap_{j\ge1}U_{nj}$，其中 $U_{nj}$ 在 $K_n$ 中开。由 Tychonoff 定理，$K=\prod_{n\ge1}K_n$ 紧 Hausdorff。乘积 $X=\prod_nX_n$ 以原积拓扑嵌入 $K$；它稠密，因为 $K$ 的任一非空基本开集只限制有限个坐标，在每个受限坐标中可选 $X_n$ 与相应开集的交点，在其他坐标任取 $X_n$ 中的点，即得到 $X$ 的点落在该基本开集内。因此 $K$ 为 $X$ 的紧化。

记 $\pi_n:K\to K_n$ 为坐标投影，则
$$
X=\bigcap_{n\ge1}\bigcap_{j\ge1}\pi_n^{-1}(U_{nj}).
\tag{186.1}
$$
每项是开集，且指标集合 $\mathbb N\times\mathbb N$ 可数，故 $X$ 为 $K$ 中 $G_\delta$ 集，即 Čech 完备。$\square$

有限乘积是同一论证的特例（或者与若干单点空间作可数乘积）。对于不可数乘积，式 (186.1) 的开集族不再保证可数，所以不能直接由此推断不可数乘积都保持 Čech 完备。另一方面，任意多个紧 Hausdorff 空间的乘积仍紧 Hausdorff，当然是 Čech 完备。这些是不同范围的结论。

## 186.3 可度量空间：从紧化中的 $G_\delta$ 到完备度量

称可度量空间 $X$ 为完全可度量空间，若它存在一个诱导原拓扑的完备度量。这里不要求所有相容度量都完备。

**定理186.3。** 非空可度量空间 Čech 完备，当且仅当它完全可度量。

先证必要性：如果 $X$ 可度量且 Čech 完备，任选一个相容度量 $d$，取其度量完备化 $\widehat X$（第11章）。则 $X$ 等距稠密嵌入 $\widehat X$，而 $\widehat X$ 为度量空间、完全正则 Hausdorff，故存在 $\beta\widehat X$。因为 $X$ 在 $\widehat X$ 中稠密，$\widehat X$ 又在 $\beta\widehat X$ 中稠密，故 $X$ 在 $\beta\widehat X$ 中稠密，且嵌入拓扑仍为原拓扑。因此 $\beta\widehat X$ 也是 $X$ 的一个紧化。由定理185.2，$X$ 在此紧化中为 $G_\delta$ 集。将其开集表示限制到 $\widehat X$，得到 $X$ 是完备度量空间 $\widehat X$ 中的 $G_\delta$ 子空间。第25章中的 $G_\delta$ 子空间完备可度量化方法在这里同样适用；以下简述构造，完全不需要假设 $\widehat X$ 可分。

为解释这一最后步骤与普通闭子集判据的区别，设 $X=\bigcap_j O_j$，$O_j$ 开于完备度量空间 $\widehat X$。若去掉空的补集指标，用 $f_j(x)=1/d(x,\widehat X\setminus O_j)$ 在 $X$ 中记录接近相应边界的尺度，则可将 $X$ 嵌为 $\widehat X\times\mathbb R^{\mathbb N}$ 中的闭图形子空间。一个在该图形上的收敛点若第一坐标趋于某个 $\widehat X\setminus O_j$，对应 $f_j$ 必趋于无穷，从而不可能有有限坐标极限；故第一坐标仍在 $X$，且连续性确保所有坐标对应 $f_j$。可数完备度量积仍完备，闭子空间也完备，于是得到相容完备度量。这是第25章方法的基本机制，并不要求 $X$ 在原先选定的完备化中闭。

## 186.4 从完备度量回到紧化中的 $G_\delta$

现在证明定理186.3的充分性，而且直接证明 $X$ 在任意紧 Hausdorff 紧化中为 $G_\delta$。

设 $d$ 为 $X$ 的某个相容完备度量，$K$ 为任意紧 Hausdorff 紧化。对每个整数 $n\ge1$，令
$$
U_n=\bigcup\{O\subseteq K:O\text{ 开},\ O\cap X\ne\varnothing,\
\operatorname{diam}_d(O\cap X)\le 1/n\}.
\tag{186.2}
$$
这里直径是相对于 $X$ 的度量 $d$，不是紧空间 $K$ 的某个度量（$K$ 未必可度量）。$U_n$ 开，且 $X\subseteq U_n$：任取 $x\in X$，它的小度量球是相对子空间开集，可用 $K$ 中开邻域 $O$ 表示该球的相交迹；选小球使直径至多 $1/n$ 即可。

设 $z\in\bigcap_n U_n$，对每个 $n$ 选择一个含 $z$ 的开集 $O_n$，其与 $X$ 的交的直径至多 $1/n$。由于有限交 $\bigcap_{i=1}^n O_i$ 是包含 $z$ 的非空开集，而 $X$ 稠密于 $K$，可选
$$
x_n\in X\cap\bigcap_{i=1}^n O_i.
$$
对 $m,n\ge j$，两点 $x_m,x_n$ 都落在 $O_j\cap X$，故距离不超过 $1/j$。所以 $(x_n)$ 是 $d$-Cauchy 序列，由完备性存在 $x\in X$ 使 $x_n\to x$。

若 $z\ne x$，取 $K$ 中分别含 $z,x$ 的不交开邻域 $V,W$。因为 $W\cap X$ 是含 $x$ 的 $d$-开集，存在 $\varepsilon>0$ 使 $B_d(x,\varepsilon)\subseteq W\cap X$。取足够大的 $n$ 使 $1/n<\varepsilon/2$ 且 $d(x_n,x)<\varepsilon/2$。此时对任意 $y\in O_n\cap X$，因 $x_n\in O_n$，有
$$
d(y,x)\le d(y,x_n)+d(x_n,x)<\varepsilon,
$$
所以 $O_n\cap X\subseteq W$。但 $O_n\cap V$ 是含 $z$ 的非空开集，必与 $X$ 相交，这将产生属于 $W\cap V$ 的点，矛盾。
因此 $z=x\in X$，证明 $\bigcap_nU_n=X$。由定义，$X$ 为 Čech 完备，定理186.3充分性成立。

这一证明处理了一个重要区别：完备度量 $d$ 只负责描述 $X$ 的自身拓扑，并不需要连续延拓到任意紧化上。借助具有小直径的开集迹，仍然可以恢复原空间作为紧化中可数交的准确位置。

## 习题

<div data-mb-exercise="ch186-ex01">

**186.1** 证明可数的非空无孤立点 Hausdorff 空间不能是 Čech 完备空间，并给出有理数空间作为例子。

</div>

<div data-mb-exercise="ch186-ex02">

**186.2** 证明 $\mathbb R^{\mathbb N}$ 采用积拓扑时是 Čech 完备，并说明它为何不是局部紧空间。

</div>

<div data-mb-exercise="ch186-ex03">

**186.3** 若 $X$ 是 Čech 完备空间，$Y_n$ 为 $X$ 中一列稠密开集，证明其交若记作 $Y$，则 $Y$ 稠密非空并且 Čech 完备。

</div>

<div data-mb-exercise="ch186-ex04">

**186.4** 开区间 $(0,1)$ 的通常度量不完备，证明它仍为 Čech 完备，并给出一个相容完备度量的具体公式。

</div>

<div data-mb-exercise="ch186-ex05">

**186.5** 设 $X$ 为完全可度量空间，$Y$ 是它的非空 $G_\delta$ 子空间。用本章和上一章的定理证明 $Y$ 完全可度量，并解释为什么不要求 $Y$ 在给定完备度量中闭。

</div>
