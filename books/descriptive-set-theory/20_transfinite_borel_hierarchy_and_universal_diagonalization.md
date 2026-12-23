# 第二十章　可数次并补怎样跨过所有有限层

设输入序列的第一项是 $n$，其余各项交给第 $n$ 条判定规则。每条规则单独只有有限层，但让 $n$ 取遍自然数，所需的有限层数就可能没有共同上界。[第一章的有限层级](01_descriptive_set_theory_foundations.md)还不足以回答两件事：取完所有可数层是否恰好得到 Borel 集？是否每次给出一个新层，都真有旧层表示不了的集合？

## 20.1　用每个可数序数给层级编号

以下 $X$ 可以是 Baire 空间 $\mathbb N^{\mathbb N}$ 或 Cantor 空间 $2^{\mathbb N}$，都以有限前缀的柱集为可数开闭基。有限乘积空间也同样有这类基。给定 $1\le\alpha<\omega_1$，令 $\Sigma_1^0$ 是开集族、$\Pi_1^0$ 是闭集族。对 $\alpha>1$，定义
$$
\Sigma_\alpha^0(X)
=\left\{\bigcup_n A_n:\ A_n\in\Pi^0_{\gamma_n}(X),\ 1\le\gamma_n<\alpha\right\},
\qquad
\Pi_\alpha^0(X)=\{X\setminus A:A\in\Sigma_\alpha^0(X)\}.
\tag{20.1}
$$
记 $\Delta_\alpha^0=\Sigma_\alpha^0\cap\Pi_\alpha^0$。在 $\alpha$ 为极限序数时，一列 $\gamma_n$ 不必有共同的小于 $\alpha$ 的上界，不能把 (20.1) 改成「先找低于 $\alpha$ 的固定层，再用同一层取并」。

**命题 20.1（层次包含、连续原像与全部 Borel 集）。** 对 $1\le\alpha<\beta<\omega_1$，
$$
\Sigma_\alpha^0(X)\cup\Pi_\alpha^0(X)\subseteq\Delta_\beta^0(X).
\tag{20.2}
$$
连续原像保持 $\Sigma_\alpha^0,\Pi_\alpha^0$ 的层次；$\Sigma_\alpha^0$ 对可数并和有限交封闭，$\Pi_\alpha^0$ 对可数交和有限并封闭。全部可数层的并恰好是 Borel 集族。

**证明。** 取 $\Pi_\alpha^0$ 集合重复用作 (20.1) 的各项，得到 $\Pi_\alpha^0\subseteq\Sigma_\beta^0$；取补集便有 $\Sigma_\alpha^0\subseteq\Pi_\beta^0$。对同号包含，$\alpha>1$ 时直接沿用 (20.1) 的低层并表示；若 $\alpha=1$，开集是可数个开闭柱集的并，仍可作为 $\beta>1$ 的表示。同号的另一个方向由补集给出。这也说明后继层 $\Sigma_{\alpha+1}^0$ 可只用 $\Pi_\alpha^0$ 集合的可数并，有限情形与第一章一致。

连续原像从开集开始，和补、并交换，因此沿序数递推保持层次。$\Sigma_\alpha^0$ 对可数并的封闭性，$\alpha=1$ 时直接成立，$\alpha>1$ 时把可数列的可数并展开成一列即可；对偶得到 $\Pi_\alpha^0$ 的可数交封闭性。对 $\Sigma_\alpha^0$ 的有限交，开集情形已知；若 $\alpha>1$，对两个表示逐项分配。任两项的交落在它们较高的 $\Pi_\gamma^0$ 层，因为在该层对交封闭；再取可数并仍为 $\Sigma_\alpha^0$。取补集得到另一条封闭性。

各层只从开集经可数并补产生，因此都在 Borel 族里。反过来，取所有 $\Sigma_\alpha^0$ 的并，包含开集，补集至多用下一层即可容纳。若 $A_n\in\Sigma_{\alpha_n}^0$，可先放入 $\Pi_{\alpha_n+1}^0$，再选一个严格大于全部 $\alpha_n+1$ 的可数序数 $\gamma$，例如取其上确界再加一。于是 $\bigcup_n A_n\in\Sigma_\gamma^0$。这份所有层的并已经是含开集的 $\sigma$ 代数，故等于 Borel 族。

## 20.2　一个集合能同时携带同层的所有规则

称 $U_\alpha\subset X\times X$ 是 $\Sigma_\alpha^0$ 的**通用集**，如果它自身在乘积里属于 $\Sigma_\alpha^0$，且每个 $\Sigma_\alpha^0(X)$ 集合都等于某个截面 $(U_\alpha)_p=\{x:(p,x)\in U_\alpha\}$。通用性不是说每个集合有唯一代码，而是保证每个集合有代码，且总表没有偷偷升到更复杂的层。

**定理 20.2（每个可数层都有通用集）。** 对上述两种空间与每个 $1\le\alpha<\omega_1$，均存在这样的 $U_\alpha$。

**证明。** 枚举全部基柱为 $[s_0],[s_1],\ldots$。令
$$
U_1=\{(p,x):\exists n\ (p(n)\ne0\ \land\ x\in[s_n])\}.
$$
这是可数个开闭矩形的并，故开；任意开集都可用一份 $0,1$ 序列勾选所需柱集，所以每个开集是截面。对于 $\alpha>1$，取 $1\le\beta_n<\alpha$ 的非递减序列，使每个 $\gamma<\alpha$ 都被某个 $\beta_n$ 支配。后继层取常值上一层，极限层取可数共尾序列；非递减保证每个 $\gamma$ 之上的位置有无穷多个。将参数 $p$ 视为一列参数 $(p_n)_n$：用固定双射 $\mathbb N^2\to\mathbb N$ 重排坐标即可，读出任一坐标是连续的，且每一列参数都可被编码。令
$$
U_\alpha=\bigcup_n\{(p,x):(p_n,x)\notin U_{\beta_n}\}.
\tag{20.3}
$$
由归纳假设和连续原像保层，每项都是乘积中的 $\Pi_{\beta_n}^0$，故 (20.3) 位于 $\Sigma_\alpha^0$。若给定 $A=\bigcup_j A_j$，其中 $A_j\in\Pi_{\gamma_j}^0$、$\gamma_j<\alpha$，按顺序为每项挑不同编号 $n_j$ 满足 $\beta_{n_j}\ge\gamma_j$。由层次包含和归纳假设，选 $p_{n_j}$ 使 $(U_{\beta_{n_j}})_{p_{n_j}}=X\setminus A_j$；其余编号编码全空间，使其在 (20.3) 中贡献空集。重排合成的 $p$ 就有 $(U_\alpha)_p=A$。这处理了极限层不同项处在不同低层的问题。

## 20.3　用同一个对象同时做代码和测试点

**定理 20.3（每层都严格分开）。** 对每个 $1\le\alpha<\omega_1$，都存在 $\Pi_\alpha^0$ 但非 $\Sigma_\alpha^0$ 的集合，取补集也得同层的反方向例子。

**证明。** 令 $D_\alpha=\{x:(x,x)\notin U_\alpha\}$。对角映射连续，故 $D_\alpha\in\Pi_\alpha^0$。若它属于 $\Sigma_\alpha^0$，由通用性取参数 $p$ 使 $(U_\alpha)_p=D_\alpha$。此时 $p\in D_\alpha$ 等价于 $(p,p)\in U_\alpha$；而定义又要求等价于 $(p,p)\notin U_\alpha$，矛盾。对角线必须把参数与测试点放在同一空间，这是[第三章解析通用集](03_analytic_sets_and_universal_projection.md)的对角论证在 Borel 内部的逐层版本：不能用一份更复杂的总表去证明原层的严格性。

在 Baire 空间还可把跨有限层的例子具体拼在不同柱中。令 $x^-=(x(1),x(2),\ldots)$，取
$$
A=\bigcup_{n\ge1}\{x:x(0)=n,\ x^-\in D_n\}.
$$
各项是 $\Pi_n^0$（与开闭集取交不升层），故 $A\in\Sigma_\omega^0$。若 $A$ 落在任一有限 $\Sigma_k^0$ 或 $\Pi_k^0$，取 $n>k$，以连续映射 $y\mapsto (n,y)$ 取原像得到 $D_n$，由 (20.2) 它就应在 $\Sigma_n^0$，矛盾。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 设 $U\subseteq X\times X$ 为 $\Pi^0_\alpha$，证明每个固定参数截面仍在 $\Pi^0_\alpha$。再证明若 $U$ 的全体截面已经包含所有 $\Sigma_\alpha^0$ 集合，这与定理 20.3 的哪一边矛盾？

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 在 Cantor 空间用 $U_1$ 的开闭柱编码得到集合 $[0]\cup[11]$，并指出怎样分别编码空集和全空间。说明为什么只需每个参数坐标取 $0$ 或 $1$。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 对任意可数 $\alpha\ge1$，证明 $\Sigma_\alpha^0$ 与 $\Pi_\alpha^0$ 互不包含，但二者的并严格包含在 $\Delta_{\alpha+1}^0$ 中或等于它？请判断并给出证据。

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 若把参数空间换成一个可数集合，即便放弃 $U$ 本身的层次要求，是否还能让截面列出 Cantor 空间的所有开集？用两两不交的柱集族证明。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 给定可数族 Borel 集 $(B_j)_j$，证明存在一个可数序数 $\gamma$ 使每个 $B_j$ 都在 $\Delta_\gamma^0$；再说明为什么这种 $\gamma$ 不能独立于给定的可数族。

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
