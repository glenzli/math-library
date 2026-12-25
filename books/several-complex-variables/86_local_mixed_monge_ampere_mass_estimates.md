# 第八十六章　混合 Monge–Ampère 的局部质量估计

上一章的对数正则化在很小的球中集中大量曲率，说明单靠函数值无法直接控制每一点的二阶导数。但是对局部总质量的估计却有希望：把导数移到固定的光滑截断函数上，就能避开势的二阶导数。在多复变中，利用闭正形式反复积分分部，能够将行列式型质量归约到普通的体积。这一机制不仅适合单个函数，而且可以估计不同函数的复 Hessian 的混合外积，为连续势的极限理论提供基本工具。

## 86.1　闭性与混合正性

固定与 (84.1) 相同的算子 $\mathcal D=\frac{i}{2\pi}\partial\bar\partial$，记 $\beta=\mathcal D\|z\|^2$。若 $u_1,\ldots,u_p$ 是域 $D\subset\mathbb C^n$ 上光滑的 psh 函数，$0\le p\le n$，定义
$$
       T=\mathcal D u_1\wedge\cdots\wedge
                  \mathcal D u_p\wedge\beta^{n-p}.
\tag{86.1}
$$
这是闭的顶次形式，也是非负测度。闭性来自每个 $\mathcal D u_j$ 与 $\beta$ 都同时 $\partial$、$\bar\partial$ 闭，并利用外积的 Leibniz 公式。正性不要求不同 Hessian 可同时酉对角化：分别将每个半正定形式分解为非负系数秩一形式的和，再展开外积。每一项若非零，其顶次系数为非负常数乘上复线性形式系数行列式的模平方。这也证明，用一个新的半正定形式替换任意一个因子，所得顶次形式仍非负。

若 $A$ 是光滑实 $(1,1)$ 形式，在紧集上以 Hermitian 形式的序有 $-C\beta\le A\le C\beta$，而 $S$ 是由 $n-1$ 个半正定 $(1,1)$ 形式组成的外积，则
$$
       -C\beta\wedge S\le A\wedge S\le C\beta\wedge S.
\tag{86.2}
$$
这是由于 $(C\beta\pm A)\wedge S$ 都非负。紧集上这样的 $C$ 总存在，因为 $\beta$ 正定，且 $A$ 的矩阵系数连续有界。

## 86.2　把导数移到截断函数上

若 $S$ 是光滑 $(n-1,n-1)$ 形式，满足 $\partial S=\bar\partial S=0$，$u$ 光滑且 $\chi\in C_c^\infty(D,\mathbb R)$，则
$$
 \int_D\chi\,\mathcal D u\wedge S
                    =\int_D u\,\mathcal D\chi\wedge S.
\tag{86.3}
$$
这里没有域边界处的假设，因为被积分的原形式具有紧支撑。为验证符号，对 $\partial(\chi\bar\partial u\wedge S)$ 用 Stokes 得
$$
 \int_D\chi\,\partial\bar\partial u\wedge S
     =-\int_D\partial\chi\wedge\bar\partial u\wedge S .
$$
再对 $\bar\partial(u\partial\chi\wedge S)$ 使用 Stokes。因 $\bar\partial u\wedge\partial\chi=-\partial\chi\wedge\bar\partial u$，且 $\bar\partial\partial\chi=-\partial\bar\partial\chi$，故刚才的右侧等于 $\int_Du\,\partial\bar\partial\chi\wedge S$。乘 $i/(2\pi)$ 即得 (86.3)。

设 $K\subset\operatorname{int}L$，两者均紧含于 $D$。取 $0\le\chi\le1$，$\chi$ 光滑，等于 $1$ 于 $K$ 的邻域，支撑在 $\operatorname{int}L$。若 $S$ 是闭半正定因子的外积（次数如上），$u$ 为光滑 psh，选择 $C$ 使 $-C\beta\le\mathcal D\chi\le C\beta$ 于 $L$，由 (86.2)–(86.3) 有
$$
 \begin{aligned}
 \int_K\mathcal D u\wedge S
 &\le\int_D\chi\,\mathcal D u\wedge S\\
 &=\int_D u\,\mathcal D\chi\wedge S
 \le C\sup_L |u|\int_L\beta\wedge S .
 \end{aligned}
\tag{86.4}
$$
最后的不等式是先用 (86.2) 控制顶次形式的绝对值，再乘 $\sup_L|u|$。不需要假设 $u$ 本身非负。

## 86.3　反复积分分部的局部估计

**命题 86.1（光滑局部混合质量估计）。** 固定 $K\subset\operatorname{int}L$，两者均为 $D$ 的紧子集。对于任意 $1\le p\le n$，存在仅依赖于 $K,L,p,n$ 的常数 $C$，使任意 $p$ 个光滑 psh 函数满足
$$
  \int_K\mathcal D u_1\wedge\cdots\wedge
              \mathcal D u_p\wedge\beta^{n-p}
               \le C\prod_{j=1}^p\sup_L|u_j|.
\tag{86.5}
$$

**证明。** 在 $K$ 与 $L$ 之间选一列紧集 $K=L_0\subset\operatorname{int}L_1\subset L_1\subset\cdots\subset\operatorname{int}L_p\subset L$。对 $K=L_0$ 和 $L_1$ 用 (86.4)，将 $\mathcal D u_1$ 换成 $\beta$，代价是常数与 $\sup_L|u_1|$。对 $L_1,L_2$ 将 $\mathcal D u_2$ 换成 $\beta$，重复至 $p$ 次。最终积分不超过 $\int_L\beta^n=(n!/\pi^n)\operatorname{Vol}(L)$。将一次次的常数及这个体积合并即得 (86.5)。证毕。

这是通常称为 Chern–Levine–Nirenberg 型局部估计的光滑版本。它用零阶局部函数值控制混合曲率质量。尤其对一个局部一致有界的光滑 psh 函数族 $\{u_\alpha\}$，取 $p=n$ 并将全部 $u_j$ 置为同一个成员，可推出它们的 $\mathrm{MA}(u_\alpha)$ 在每个紧集上有统一的质量上界。本章不将这个结论误用于不局部有界的奇异势，也不从质量有界直接推断唯一的测度极限。

## 习题

<div data-mb-exercise="ch86-ex01">

**练习 86.1。** 若光滑函数 $v$ 本身紧支撑于 $D$，且 $S$ 是闭的 $(n-1,n-1)$ 形式，证明 $\int_D\mathcal D v\wedge S=0$。为什么不要求域的边界光滑？

</div>

<div data-mb-exercise="ch86-ex02">

**练习 86.2。** 在 $\mathbb C^2$ 中设 $u=a|z_1|^2+b|z_2|^2$、$v=c|z_1|^2+d|z_2|^2$，四个系数非负。计算 $\mathcal D u\wedge\mathcal D v$ 的密度与单位球内的质量，并从展开 $\mathrm{MA}(u+v)$ 独立验证。

</div>

<div data-mb-exercise="ch86-ex03">

**练习 86.3。** 固定 $n,p$，利用标量伸缩及 (86.5) 在同心球上证明：若 $u_j$ 光滑 psh 于 $B(0,2r)$ 的某邻域，$r>0$，则
$$
 \int_{B(0,r)}\mathcal D u_1\wedge\cdots\wedge
                 \mathcal D u_p\wedge\beta^{n-p}
 \le C_{n,p}r^{2(n-p)}\prod_j\sup_{\overline B(0,2r)}|u_j|.
$$

</div>

<div data-mb-exercise="ch86-ex04">

**练习 86.4。** 设 $n\ge2$，$F$ 为全纯函数，$u=|F|^2$。利用第八十四章对 $H_u$ 的计算，证明 $\mathcal D u\wedge\mathcal D u\wedge\beta^{n-2}=0$，而 $\mathcal D u\wedge\beta^{n-1}$ 在 $dF\ne0$ 的点为正。

</div>

<div data-mb-exercise="ch86-ex05">

**练习 86.5。** 设 $u_{j,k}$（$1\le j\le p$，$k\ge1$）是光滑 psh 函数，每一族在任意紧集上关于 $k$ 一致有界。证明混合质量 $\int_K\mathcal D u_{1,k_1}\wedge\cdots\wedge\mathcal D u_{p,k_p}\wedge\beta^{n-p}$ 对独立选择的下标 $k_1,\ldots,k_p$ 一致有界。

</div>

[本章习题解答](SOLUTIONS.md#第八十六章)
