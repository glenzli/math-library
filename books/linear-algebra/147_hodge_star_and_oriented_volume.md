# 第一百四十七章　实外幂空间的 Hodge 星算子与有向体积

可分解外向量表述由向量组确定的有向面积或有向体积。在指定取向的实内积空间中，非零纯外积对应于正交补的互补次数纯外积，相应符号由全空间取向决定。这种对应称为 Hodge 星算子。本章从有序正交归一基和外积定义星算子，证明其平方、范数和正交变换下的行为，并由星算子构造三维叉积。

## 147.1 取向和外幂的内积

设 $V$ 为 $n$ 维实内积空间（$n\ge1$），并指定其一个取向。选择与该取向一致的正交归一基 $e_1,\ldots,e_n$，令
$$
\Omega=e_1\wedge\cdots\wedge e_n\in\bigwedge^n V
$$
为单位有向体积元素。因为任何另一个与取向一致的正交归一基与原基相差一个行列式为一的正交变换，而顶次外幂变换按行列式作用，故 $\Omega$ 不依赖于具体的正向正交归一基的选择。

对每个 $0\le k\le n$，沿用第18章的外幂内积：若 $I=(i_1<\cdots<i_k)$ 取遍 $k$ 元递增指标集，令
$$
e_I=e_{i_1}\wedge\cdots\wedge e_{i_k},
$$
则 $\{e_I\}$ 为 $\bigwedge^k V$ 的正交归一基。$k=0$ 时采用 $\bigwedge^0 V=\mathbb R$，且 $e_\varnothing=1$。在纯外积上，这个内积满足
$$
\langle v_1\wedge\cdots\wedge v_k,\,
w_1\wedge\cdots\wedge w_k\rangle
=\det(\langle v_i,w_j\rangle)_{i,j=1}^k.
$$
这一表达式也表明内积与所选择的正交基无关，右端仅依赖原空间内积。

## 147.2 Hodge 星算子的定义与唯一刻画

对每个 $k$ 元指标集 $I$，令 $I^c$ 为其按升序排列的补集，定义符号 $\varepsilon_I\in\{1,-1\}$，使
$$
e_I\wedge e_{I^c}=\varepsilon_I\Omega.
$$
该符号即将连接序列 $(I,I^c)$ 重排为标准顺序 $(1,\ldots,n)$ 的符号。定义 Hodge 星算子
$$
*_k:\bigwedge^kV\to\bigwedge^{n-k}V,\qquad
*_k e_I=\varepsilon_I e_{I^c},
\tag{147.1}
$$
并线性延拓。源外幂次数明确时直接记为 $*$。

**定理 147.1（Hodge 星的特征恒等式）。** 星算子由恒等式
$$
\alpha\wedge *_k\beta=\langle\alpha,\beta\rangle\Omega
\qquad(\alpha,\beta\in\bigwedge^k V)
\tag{147.2}
$$
唯一刻画。因此它不依赖正向正交归一基的选择，且是等距线性同构。

**证明。** 先取 $\alpha=e_I,\beta=e_J$。若 $I=J$，则
$$
e_I\wedge *_k e_I=\varepsilon_I e_I\wedge e_{I^c}=\Omega.
$$
若 $I\ne J$，则 $I$ 至少有一个元素属于 $J^c$；其对应基向量在 $e_I\wedge e_{J^c}$ 中重复，所以该外积为零。由双线性延拓，得到 (147.2)。

若另一个线性算子 $L$ 也满足同一恒等式，则对任意 $\beta$ 有 $\alpha\wedge(L\beta-*_k\beta)=0$ 对所有 $\alpha$ 成立。将差在补次数的基 $\{e_{I^c}\}$ 中展开后，依次取 $\alpha=e_I$，可逐项确定相应系数，故全部为零。这证明唯一性。由于 (147.2) 仅依赖内积和取向所确定的 $\Omega$，它不依赖于所选正向正交归一基。最后 (147.1) 将正交归一基按带符号的一一对应映到补次数的正交归一基，故是等距同构。$\square$ 对非零纯外积 $\omega=v_1\wedge\cdots\wedge v_k$（$1\le k\le n$），设 $u_1,\ldots,u_k$ 为其因子张成空间的一组正交归一基，补成正向正交归一基 $u_1,\ldots,u_n$。存在非零实数 $c$ 使 $\omega=c u_1\wedge\cdots\wedge u_k$，由基无关性得 $*_k\omega=c u_{k+1}\wedge\cdots\wedge u_n$，且 $|c|=\|\omega\|$。这给出非零纯外积与其正交补的精确对应；当 $k=n$ 时补外积按约定为一。

若将原空间的取向反转，$\Omega$ 变成 $-\Omega$，由 (147.2) 的唯一性知所有星算子都变成原算子的相反数。因此星算子不仅取决于内积，还取决于取向。

## 147.3 Hodge 星的平方及正交变换公式

**命题 147.2（Hodge 星的平方）。** 对所有 $0\le k\le n$，
$$
*_{n-k}*_k=(-1)^{k(n-k)}I_{\bigwedge^kV}.
\tag{147.3}
$$

**证明。** 对基向量 $e_I$，直接应用定义，得到
$$
*_{n-k}*_k e_I=\varepsilon_I\varepsilon_{I^c}e_I.
$$
另一方面交换两个外积因子组时，相当于将 $k$ 个因子逐个跨过另外 $n-k$ 个因子，因此
$$
e_{I^c}\wedge e_I=(-1)^{k(n-k)}e_I\wedge e_{I^c}.
$$
所以 $\varepsilon_{I^c}=(-1)^{k(n-k)}\varepsilon_I$，两个排列符号之积为 $(-1)^{k(n-k)}$。线性延拓得结论。边界 $k=0,n$ 时同样成立，符号都为正。$\square$

对任意正交变换 $Q:V\to V$，记其第 $k$ 次外幂作用为 $\bigwedge^kQ$。

**命题 147.3（正交变换下的 Hodge 星）。** 有
$$
*_k(\bigwedge^kQ)=\det(Q)(\bigwedge^{n-k}Q)*_k.
\tag{147.4}
$$

**证明。** 固定 $\beta\in\bigwedge^k V$，对任意 $\alpha\in\bigwedge^k V$，在整个外积上作用 $Q$，得到
$$
(\bigwedge^kQ\,\alpha)\wedge
(\bigwedge^{n-k}Q\, *_k\beta)
=\det(Q)(\alpha\wedge *_k\beta)
=\det(Q)\langle\alpha,\beta\rangle\Omega.
$$
因为 $\bigwedge^kQ$ 正交，$\langle\alpha,\beta\rangle=\langle\bigwedge^kQ\,\alpha,\bigwedge^kQ\,\beta\rangle$。又 $\det(Q)^2=1$，所以将右端候选算子乘以 $\det(Q)$，得到与 (147.2) 相同的特征式。由于 $\bigwedge^kQ$ 可逆，检验向量 $\bigwedge^kQ\,\alpha$ 遍历全空间，按唯一性即得 (147.4)。$\square$

因此保取向的正交变换与星算子在相应次数间交换，而反取向的正交变换产生额外的负号。

## 147.4 广义法向量与叉积

设 $n\ge2$，给定 $n-1$ 个向量 $v_1,\ldots,v_{n-1}$。令
$$
N=*_{n-1}(v_1\wedge\cdots\wedge v_{n-1})\in V.
$$
对于任意 $w\in V$，根据基定义或 (147.2) 有
$$
(v_1\wedge\cdots\wedge v_{n-1})\wedge w
=\langle N,w\rangle\Omega.
\tag{147.5}
$$
具体地，对任意 $(n-1)$ 次基向量 $e_I$ 和一次基向量 $e_j$，等式两端只有当 $j$ 是唯一的补指标时才非零，这时其系数均为 $\varepsilon_I$，故由双线性成立。若 $w=v_i$，左侧重复出现一个向量而为零，所以 $N$ 与每个 $v_i$ 正交。由等距性质以及外幂的 Gram 行列式公式，
$$
\|N\|^2=\det(\langle v_i,v_j\rangle)_{i,j=1}^{n-1}.
\tag{147.6}
$$
因此该向量是由取向确定的广义法向量，若这组向量线性无关，其范数恰为它们所张成的 $(n-1)$ 维平行多面体的体积；若向量线性相关，则该 $(n-1)$ 维体积约定为零，外积与法向量亦均为零。

特别地，在有取向的三维欧氏空间中，取 $n=3$，可定义叉积 $v\times w=*_2(v\wedge w)$。由 (147.5) 与 (147.6)，它垂直于 $v,w$，平方长度为 $\|v\|^2\|w\|^2-\langle v,w\rangle^2$，且
$$
\langle v\times w,z\rangle\Omega=v\wedge w\wedge z.
$$
这给出通常叉积的方向与有向体积公式，并由 (147.4) 说明反取向正交变换下的额外符号。

## 习题

<div data-mb-exercise="ch147-ex01">

**147.1** 在具有标准取向的 $\mathbb R^3$ 中，求 $*_1 e_1,*_1 e_2,*_1 e_3$，再分别应用 $*_2$ 验证星算子平方的符号。

</div>

<div data-mb-exercise="ch147-ex02">

**147.2** 在标准取向的 $\mathbb R^4$ 中，计算 $*_2(e_1\wedge e_3)$ 与 $*_2(e_2\wedge e_4)$，验证两次取星的结果和符号。

</div>

<div data-mb-exercise="ch147-ex03">

**147.3** 在标准取向的 $\mathbb R^3$ 中取 $v=(1,2,0)^{\mathsf T}$、$w=(0,1,3)^{\mathsf T}$。通过外积和星算子求叉积，再计算其范数平方并与二阶 Gram 行列式核对。

</div>

<div data-mb-exercise="ch147-ex04">

**147.4** 在 $\mathbb R^3$ 中取反射 $Q=\operatorname{diag}(-1,1,1)$。以 $\alpha=e_1\wedge e_2$ 直接验证 (147.4) 在 $k=2$ 时的符号关系。

</div>

<div data-mb-exercise="ch147-ex05">

**147.5** 在具有标准取向的 $\mathbb R^4$ 中，设 $v_1=e_1+e_4,v_2=e_2,v_3=e_3$。求 $*(v_1\wedge v_2\wedge v_3)$，验证所得法向量与三个原向量正交。

</div>
