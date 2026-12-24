# 第三十六章　若保留有向角动量而擦去两根基向量，得到另一边的泊松商

前两章将位置、动量同时旋转的自由度擦去，留下三个 Gram 标量以及一个面积平方。反过来，如果保留完整的有向面积双向量，而不记录构成它的那一对基向量，就得到了另一个商。前一个商的纤维由旋转生成，后一个商的纤维由两列之间的保面积线性变换生成；这两组纤维不仅相互关联，它们还在辛形式的意义下彼此正交。

## 36.1 有向面积确定的是一张二维平面及其面积

设 $n\ge3$，沿用[第三十四章](34_rotation_gram_cone_and_sl2_poisson_bracket.md)的典范括号

$$
\{F,G\}=\partial_qF\cdot\partial_pG-\partial_pF\cdot\partial_qG,
\qquad \omega=\sum_{i=1}^n dq_i\wedge dp_i.
$$

只考虑秩二开集 $U=\{(q,p):q,p\text{ 线性无关}\}$。把两向量排成矩阵 $Q=(q,p)$，定义两个映射

$$
g(Q)=Q^{\mathsf T}Q=\begin{pmatrix}2a&b\\b&2c\end{pmatrix},
\qquad
L(Q)=q\wedge p\in\Lambda^2\mathbb R^n ,
$$

其中 $L_{ij}=q_i p_j-q_jp_i$（反对称延拓至所有 $i,j$）。$g(U)$ 是正定二阶对称矩阵锥，$L(U)$ 是非零可分解双向量空间

$$
\mathcal D=\{u\wedge v:u,v\text{ 线性无关}\}.
$$

赋予 $\Lambda^2\mathbb R^n$ 由 Euclidean 内积诱导、使 $e_i\wedge e_j$（$i<j$）正交单位的内积，则

$$
\ell=\|L\|=\sqrt{\det g}>0.
$$

一个非零可分解双向量唯一记录其张成的二维平面、由楔积给出的定向以及长度 $\ell$；反过来指定这三者得到唯一 $L=\ell u\wedge v$，其中 $(u,v)$ 是该平面的任意正向正交单位标架。

所以 $\mathcal D$ 是 $\mathbb R_{>0}\times\operatorname{Gr}^+_2(\mathbb R^n)$，后者记有向二平面 Grassmannian，维数 $2(n-2)$（局部用从二维平面向其正交补的线性图参数化）。这些参数化及局部正交化也给出双向量模型与这个产品的光滑同一，而非只作集合层面的识别。

## 36.2 两组变换分别作用在行和列

对 $R\in SO(n)$，同时旋转两向量的左作用 $Q\mapsto RQ$ 保持 $g$；第三十四章已证明 $g$ 的每个纤维恰为一个 $SO(n)$ 轨道。

令 $T\in SL(2,\mathbb R)$，右作用 $Q\mapsto QT$。若 $T=\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}$，则两列分别变成 $\alpha q+\gamma p$ 和 $\beta q+\delta p$，其楔积为 $(\alpha\delta-\beta\gamma)q\wedge p=L$。若 $Q,Q'$ 在 $U$ 内给出同一个 $L$，它们的列张成同一个二维平面，故有唯一可逆二阶矩阵 $T$ 使 $Q'=QT$；楔积相等迫使 $\det T=1$。于是 $L$ 的每个纤维恰为一个自由的右 $SL(2,\mathbb R)$ 轨道。

两种作用均保持 $\omega$。左作用由 $R^{\mathsf T}R=I$ 验证，右作用令每个 $(q_i,p_i)$ 的二形式乘以 $\det T=1$。它们彼此交换，但左作用通常不是自由的：两向量正交补中的旋转都固定该相点。因而不能把左侧商和右侧商说成同一个自由作用。

为确认两个商的微分关系，若 $H=H^{\mathsf T}$ 是任意小 Gram 变化，取 $\delta Q=\tfrac12 Qg^{-1}H$ 即得 $dg(\delta Q)=H$，故 $dg$ 满射。对 $dL(\delta q,\delta p)=\delta q\wedge p+q\wedge\delta p$，将 $\delta q,\delta p$ 各自分解为平面内外两部分；若 $dL=0$，平面外项彼此独立（对每条外向轴分别用 $q,p$ 作基），故必须都为零；平面内项相加为 $\operatorname{tr}(B)L$，其中 $\delta Q=QB$。因此

$$
\ker dL=\{QB:\operatorname{tr}(B)=0\},
\qquad \dim\ker dL=3,\quad \dim\ker dg=2n-3.
$$

这与 $\dim\mathcal D=2n-3$ 一致，说明 $L$ 也是每点微分满射的下沉映射。局部可分别选用正交化后的标架或两列基来构造光滑截面，因此两个轨道商在这个正则开集上也与其相应光滑商空间一致。

## 36.3 另一边的线性泊松括号

由典范括号直接利用乘积法则，有

$$
\boxed{
\{L_{ij},L_{kl}\}=
\delta_{ik}L_{jl}-\delta_{il}L_{jk}
-\delta_{jk}L_{il}+\delta_{jl}L_{ik}.}
\tag{36.1}
$$

例如对于 $i,j,k$ 互异，$\{L_{ij},L_{jk}\}=-L_{ik}$，而 $\{L_{ij},L_{ik}\}=L_{jk}$。这就是以此角动量符号选取的 $\mathfrak{so}(n)^*$ 线性泊松括号。它也可由矩阵交换子推得，在整个反对称坐标空间上满足 Jacobi 恒等式。因为 $L$ 是到 $\mathcal D$ 的满射下沉映射，且生成量的括号闭合，若环境中的两个光滑函数在 $\mathcal D$ 上一致，它们拉回的函数相等，相应括号的限制也一致。因此 (36.1) 给出 $\mathcal D$ 上的泊松结构。

$L_{ij}$ 对典范坐标的 Hamilton 方程 $\dot q=\{q,L_{ij}\},\dot p=\{p,L_{ij}\}$ 同时转动 $i,j$ 两坐标。于是 $\mathcal D$ 中由生成量驱动的 Hamilton 轨道恰为 $SO(n)$ 的轨道：它们是长度 $\ell$ 固定的全部有向二平面。生成量的微分张成目标余切空间，因此其 Hamilton 场的张成空间就是泊松张量的像。由 $SO(n)$ 连通及其在有向二平面上的传递作用，这些轨道正是连通辛叶。注意在 $n=2$，无额外维度可在固定平面时反转补空间，$SO(2)$ 不能交换两种定向；本章统一取 $n\ge3$。

## 36.4 两个纤维的辛正交性

三个 Gram 生成量 $a,b,c$ 都是 $SO(n)$ 不变量，因而

$$
\{a,L_{ij}\}=\{b,L_{ij}\}=\{c,L_{ij}\}=0.
$$

也可直接从乘积法则验证。它们的 Hamilton 场分别给 $\dot p=-q$、$\dot q=q,\dot p=-p$、$\dot q=p$（未写出的另一分量为零），正好张成列变换的全部无迹生成元。因此这些场张成 $\ker dL$。从辛形式角度看，对任意一组独立光滑函数 $g_i$，$\ker dg$ 的辛正交补是其 Hamilton 场的张成空间（由辛形式非退化性将微分组成的线性空间送到该正交补；选择 Hamilton 场整体符号不改变张成空间）。故在 $U$ 的每个点有

$$
\boxed{(\ker dg)^\omega=\ker dL,\qquad
(\ker dL)^\omega=\ker dg.}
\tag{36.2}
$$

这就是本例的正则辛对偶对。两个目标泊松流形分别是前两章的正定 Gram 锥和可分解双向量锥；两边都带 Casimir $\ell^2=\det g=\|L\|^2$，但 Casimir 之外留下的运动自由度不同：Gram 叶二维，另一边的有向二平面叶维数 $2n-4$。从两边纤维有一个共同的切向交集并不违反 (36.2)，因为辛正交补不是 Euclidean 正交补；下一章将具体找到这一维共同方向。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在 $\mathbb R^3$ 中取 $q=e_1,p=2e_2$，用右矩阵 $T=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ 生成 $Q'$，求新 Gram 矩阵及新双向量，核查两个商如何不同。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 由乘积法则求 $\{L_{12},L_{23}\}$、$\{L_{12},L_{13}\}$、$\{L_{13},L_{23}\}$，并证明 $\{a,L_{12}\}=0$。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 在 $(q,p)=(e_1,e_2)$ 处写出 $\ker dg$、$\ker dL$ 的切向量坐标条件以及它们的交集。检验交集是一维。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 对 $n=4$，分别求 $U$ 和两个商的维数。固定 $\|L\|=2$ 的辛叶维数是多少？为什么不能把 Gram 叶与双向量叶同胚？

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 离开秩二条件后，取 $(q,p)=(e_1,0)$ 与 $(e_2,0)$。它们的双向量相同，是否仍可通过右 $SL(2,\mathbb R)$ 的作用相连？说明为何正则对偶的假设不能直接删去。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
