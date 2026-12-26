# 第二章　积分后所有可能的值组成什么集合

每次从容许集合中选择一点，然后把得到的向量函数积分，就得到一个可达的积分值。沿着某个方向把积分尽量推远，似乎只需要把每次选择都推到相应的边界。上一章的可测极大选择让这一步真正可以执行。还要确定收敛的积分有没有相应的选择，以及怎样在两个积分之间实现中间值。凸的逐点容许值允许直接插值，而区间上的测度有时也能通过分配不同选择发生的时段来获得中间值。

## 2.1 把方向上的上界变成可达值

给定有限测度空间 $(X,\Sigma,\mu)$。设 $F:X\to\mathcal K_d$ 命中可测，且 $r_F(x)=\max_{z\in F(x)}|z|$ 可积。定义 **Aumann 积分**为

$$
\mathcal I_\mu(F)=\left\{\int_X s\,d\mu:
s:X\to\mathbb R^d\ \text{可测},\quad s(x)\in F(x)\text{ 对 }\mu\text{ 几乎处处成立}\right\}.
$$

这里的向量按坐标积分。每个选择都满足 $|s|\le r_F$ 几乎处处，因此可积。第一章给出逐点可测的选择，所以积分集合非空。其每个元素的范数都不超过 $\int r_F\,d\mu$。

**定理 2.1（积分的支撑公式）。** 对每个 $p\in\mathbb R^d$，$h_F(\cdot,p)$ 可积，并且

$$
\max_{a\in\mathcal I_\mu(F)}\langle p,a\rangle=\int_X h_F(x,p)\,d\mu(x).
$$

**证明。** $|h_F(x,p)|\le |p|r_F(x)$ 给出可积性。任何选择都满足 $\langle p,s(x)\rangle\le h_F(x,p)$ 几乎处处，积分后得到上界。定理 1.2 提供一个方向极大选择 $s_p$，对它逐点成立等式，因而上界在 $\int s_p\,d\mu$ 取得。$\square$

**推论 2.2（由方向读数恢复闭凸包）。** 令 $K=\overline{\operatorname{conv}\mathcal I_\mu(F)}$，则

$$
K=\left\{a\in\mathbb R^d:\langle p,a\rangle\le \int_X h_F(x,p)\,d\mu(x)\ \text{ 对所有 }p\in\mathbb R^d\right\}.
$$

**证明。** 每个方向的上界对凸组合及其极限保留。反过来，若 $a\notin K$，因 $K$ 非空有界闭，存在使到 $a$ 的距离最小的点 $z_0\in K$。对 $z\in K$，线段 $z_0+t(z-z_0)$ 在 $0\le t\le1$ 属于 $K$。在 $t=0$ 对距离平方取右导数，得到 $\langle a-z_0,z-z_0\rangle\le0$。因此取 $p=a-z_0$ 时，$\sup_{z\in K}\langle p,z\rangle=\langle p,z_0\rangle<\langle p,a\rangle$。这个上确界等于原积分集合的同一方向上确界，因为线性函数保持凸组合且连续。定理 2.1 给出被 $a$ 违反的方向不等式。$\square$

## 2.2 凸紧值时极限也能实现

**定理 2.3（凸紧值的积分）。** 在上述条件下，若 $F(x)$ 几乎处处为凸集，则 $\mathcal I_\mu(F)$ 为非空紧凸集。在推论 2.2 中可取 $K=\mathcal I_\mu(F)$。

**证明。** 给两个可测选择作常系数凸组合，在两个选择约束与 $F(x)$ 凸性同时成立的满测集上仍是选择。其积分为原积分的凸组合。

为证明闭性，设 $a_j=\int s_j\,d\mu$ 收敛到 $a$。设 $w=1+r_F$，令 $d\eta=w\,d\mu$。这是与 $\mu$ 有相同零集的有限测度。于是 $u_j=s_j/w$ 属于 Hilbert 空间 $H=L^2(\eta;\mathbb R^d)$，且 $|u_j|\le1$ 几乎处处，故 $\|u_j\|_H\le\eta(X)^{1/2}$。以下两点给出极限选择。

**有界序列可取弱收敛子列。** 在 $(u_j)$ 的闭线性张成中，对这列向量作正交化，得到有限或可数的完备正交单位系。逐坐标取子列，若坐标无穷多个则取对角子列。每个有限坐标平方和由序列范数平方共同控制，因而坐标极限的平方和有限，定义这个闭张成中的一个向量 $u$。对有限单位向量的线性组合能逐坐标通过极限。再用有限和逼近任意测试向量在闭张成中的正交投影，并用 $\|u_j\|_H$ 的一致界，即得 $\langle u_{j_k},v\rangle_H\to\langle u,v\rangle_H$ 对每个 $v\in H$ 成立。闭张成为零空间时取 $u=0$。

**逐点约束对这个弱极限保留。** 令

$$
\mathcal C=\{u\in H:w(x)u(x)\in F(x)\text{ 对 }\eta\text{ 几乎处处成立}\}.
$$

$\mathcal C$ 非空且凸。若 $v_j\in\mathcal C$ 在 $H$ 中收敛到 $v$，选子列使 $\|v_{j_k}-v\|_H^2\le2^{-3k}$。由切比雪夫不等式，$\{|v_{j_k}-v|>2^{-k}\}$ 的 $\eta$ 测度至多 $2^{-k}$。这些事件的尾并测度趋于零，故 $v_{j_k}\to v$ 几乎处处。合并可数个例外零集，利用 $F(x)$ 的闭性，得到 $v\in\mathcal C$。所以 $\mathcal C$ 在范数下闭。

为看出弱闭性，若 $y\notin\mathcal C$，取 $\mathcal C$ 中到 $y$ 的距离趋于最小的序列 $(z_i)$。中点在 $\mathcal C$，设 $d_0=\inf_{z\in\mathcal C}\|y-z\|_H$，平行四边形恒等式给出

$$
\|z_i-z_j\|_H^2\le 2\|y-z_i\|_H^2+2\|y-z_j\|_H^2-4d_0^2.
$$

右端趋于零。由完备性和范数闭性，极限 $z_0\in\mathcal C$ 达到距离 $d_0$。沿 $z_0+t(z-z_0)$ 取距离平方的单侧导数，得 $\langle y-z_0,z-z_0\rangle_H\le0$ 对每个 $z\in\mathcal C$ 成立。若 $\mathcal C$ 中一列向量弱收敛到 $y$，以 $y-z_0$ 测试后便得到 $\|y-z_0\|_H^2\le0$，与 $y\notin\mathcal C$ 矛盾。因此 $u_{j_k}$ 的弱极限 $u$ 属于 $\mathcal C$。

取 $u$ 的一个可测代表并设 $s=wu$。它是可测选择，故可积。每个常坐标向量 $e_i$ 属于 $H$，因为 $\eta$ 有限。弱收敛给出

$$
\left\langle e_i, \int_X s\,d\mu\right\rangle
=\langle u,e_i\rangle_H
=\lim_{k\to\infty}\langle u_{j_k},e_i\rangle_H
=\langle e_i,a\rangle.
$$

所以 $a=\int s\,d\mu\in\mathcal I_\mu(F)$。积分集合已知有界，因闭性及有限维性，便是紧集。$\square$

例如在 Lebesgue 区间 $[0,1]$ 上，$F(x)=[1-x,1+x]$ 给出 $\mathcal I_\mu(F)=[1/2,3/2]$。每个选择的积分受两个端点函数的积分控制。对 $-1\le t\le1$，用 $s_t(x)=1+tx$ 可取到 $1+t/2$，覆盖这个区间。

## 2.3 在无原子的区间上分配有限候选值

设 $\lambda$ 为 $[0,1]$ 上的 Lebesgue 测度，$E$ 可测。函数 $t\mapsto\lambda(E\cap[0,t])$ 在 $[0,1]$ 上连续且非降，因为 $0\le s\le t$ 时两处读数之差至多 $t-s$。其端点值分别为 $0$ 和 $\lambda(E)$。给定有限列非负质量，总和等于 $\lambda(E)$，可依次在这个函数上取各累积质量对应的非降截点。用连续的半开区间截 $E$ 就得到相应质量的可测分割，端点零测的遗漏可并入第一块。

**命题 2.4（有限分块上的有限值）。** 设 $[0,1]$ 由有限个可测集 $E_j$ 分割，且对 $x\in E_j$，$F(x)=A_j$，其中 $A_j$ 是 $\mathbb R^d$ 中的非空有限集。则

$$
\mathcal I_\lambda(F)=\sum_j\lambda(E_j)\operatorname{conv}(A_j),
$$

其中右边是从每个集合各取一点再相加所得到的集合。

**证明。** 写 $A_j=\{b_{j,1},\dots,b_{j,m_j}\}$。对可测选择 $s$，$E_{j,i}=E_j\cap\{s=b_{j,i}\}$ 给出几乎处处覆盖 $E_j$ 的可测分割。因此它在 $E_j$ 上的积分是 $\sum_i\lambda(E_{j,i})b_{j,i}$，属于 $\lambda(E_j)\operatorname{conv}(A_j)$。反之，若给出 $\sum_i\lambda(E_j)\alpha_{j,i}b_{j,i}$，其中 $\alpha_{j,i}\ge0$ 且 $\sum_i\alpha_{j,i}=1$，可按上一段把 $E_j$ 分成质量 $\lambda(E_j)\alpha_{j,i}$ 的块。在每块上令 $s=b_{j,i}$，合并得到可测选择及所给的总积分。$\square$

例如取 $E_1=[0,1/3]$ 及其补块 $E_2=(1/3,1]$，并在两块分别给出 $\{0,3\}$ 与 $\{0,6\}$。第一块积分可取任意 $[0,1]$ 中的数，第二块积分可取任意 $[0,4]$ 中的数。两块的总积分集合是 $[0,5]$。

若底空间只有一个质量为 $1$ 的原子，常值 $F=\{0,1\}$ 的 Aumann 积分就是 $\{0,1\}$。命题 2.4 的分块机制在这个空间失效，例如质量 $1/2$ 的候选块不存在。推论 2.2 此时恢复的闭凸包为 $[0,1]$，其中内点没有相应的选择。命题 2.4 的证明只覆盖它所陈述的有限分块和有限值情形。

## 习题

<div data-mb-exercise="aumann-02-vertical-integral">

**2.1　积分后的竖线段。** 在 $[0,1]$ 的 Lebesgue 测度下，求第一章 $F(x)=\{(x,t):-x\le t\le2-x\}$ 的 Aumann 积分集合。给出取到每个积分值的选择，并算方向 $(2,-1)$ 的支撑读数。

</div>

<div data-mb-exercise="aumann-02-two-atoms">

**2.2　两原子上有哪些可达值。** 在两个原子上分别有质量 $1/3$ 和 $2/3$，容许集分别是 $\{0,2\}$ 和 $\{-1,1\}$。列出全部可达积分，求支撑函数，并给出闭凸包中一个取不到的值。

</div>

<div data-mb-exercise="aumann-02-intervals">

**2.3　可测区间的积分。** 在有限测度空间上，设 $a,b$ 是可积的实可测函数且逐点 $a\le b$。证明 $F(x)=[a(x),b(x)]$ 命中可测，并算出其 Aumann 积分。

</div>

<div data-mb-exercise="aumann-02-constant-nonconvex">

**2.4　三个离散候选变成三角形。** 取常值 $F(x)=\{(-1,0),(1,0),(0,1)\}$。分别算出 $[0,1]$ 的 Lebesgue 测度与一个质量为 $1$ 的点上的积分集。具体写出区间上积分为 $(0,1/2)$ 的选择，再检查单点能否取得这一积分。

</div>

<div data-mb-exercise="aumann-02-integrable-not-square-integrable">

**2.5　可积控制与平方可积。** 令 $F(x)=[0,x^{-1/2}]$，$x\in(0,1]$，取 Lebesgue 测度。验证 $r_F$ 可积但平方不可积，求 Aumann 积分集。对实现积分 $1$ 的一个选择 $s$，说明为何 $s/(1+r_F)$ 落在定理 2.3 的加权 $L^2$ 中。

</div>
