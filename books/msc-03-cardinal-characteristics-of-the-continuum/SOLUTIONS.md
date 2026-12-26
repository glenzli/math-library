# 习题解答

## 第一章

[返回本章习题](01_eventual_domination_and_bounding.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 若 $f\le^*g$ 且 $g\le^*f$，取两次比较的阈值最大者。从该位置起两个不等式都成立，故其后的值全相等。反之，若只在有限多个输入处不同，越过这些位置后两种不等式都成立。记此等价关系为 $\sim$。在商上令 $[f]\preceq[g]$ 当且仅当 $f\le^*g$。因为 $\le^*$ 传递，替换 $f,g$ 为等价的代表元不改变真假。商上的关系仍自反、传递。若两向都成立，就有 $f\sim g$，所以两类相同，得到反对称性。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 固定 $n$ 时，$f_i(n)=n+i(n+1)$ 随 $i$ 严格增加，所以在 $0\le i\le n$ 中取 $i=n$ 得最大值
$$
g(n)=f_n(n)=n^2+2n .
$$
对任意固定 $i$，当 $n\ge i$ 有 $f_i(n)\le g(n)$。若整族有逐点上界 $h$，则在 $n=0$ 有 $i=f_i(0)\le h(0)$ 对每个 $i$ 成立，矛盾。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 对 $f\in\omega^\omega$，令 $\widehat f(n)=n+1+\max_{j\le n}f(j)$。取最大值的集合随 $n$ 增大，且 $n+1$ 严格增加，故 $\widehat f$ 严格递增并且逐点大于 $f$。把一个大小为 $\mathfrak b$ 的无界族逐个换成 $\widehat f$，得到大小至多 $\mathfrak b$ 的严格递增函数族。若后者有共同最终上界，则原族也有该界，矛盾。把大小为 $\mathfrak d$ 的支配族同样替换，任何原来被 $f$ 最终支配的函数都被 $\widehat f$ 最终支配，故仍为支配族。两个限制后的最小值分别至多 $\mathfrak b$、$\mathfrak d$。反向不等式由限制后的族也是原定义所允许的族得到。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 对每个 $\alpha<\lambda$ 取 $h_\alpha$ 作 $\mathcal F_\alpha$ 的最终上界。$\{h_\alpha:\alpha<\lambda\}$ 的大小小于 $\mathfrak b$，所以由定义可取共同最终上界 $g$。若 $f$ 在并集中，选 $\alpha$ 使 $f\in\mathcal F_\alpha$，即有 $f\le^*h_\alpha\le^*g$。因此并集最终有界。空并集也满足条件。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 列举无界族为 $(f_\alpha)_{\alpha<\mathfrak b}$。在第 $\alpha$ 步，把所有已经构造的 $g_\beta$（$\beta<\alpha$）与当前的 $f_\alpha$ 放成一族，其大小小于 $\mathfrak b$。取它的共同最终上界 $h_\alpha$，定义 $g_\alpha(n)=h_\alpha(n)+1$。于是对每个 $\beta<\alpha$，在充分大的 $n$ 有 $g_\beta(n)\le h_\alpha(n)<g_\alpha(n)$，并且 $f_\alpha\le^*g_\alpha$。若有单个 $h$ 最终支配所有 $g_\alpha$，由传递性它也最终支配所有 $f_\alpha$，与原族无界矛盾。

</div>

## 第二章

[返回本章习题](02_splitting_reaping_and_interval_comparisons.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 只要某个 $n$ 不在 $(A\triangle A')\cup(S\triangle S')$ 中，它在 $A$ 与 $A'$ 的成员身份相同，在 $S$ 与 $S'$ 的成员身份也相同。故 $A\cap S$ 与 $A'\cap S'$ 的对称差有限，同样 $A\setminus S$ 与 $A'\setminus S'$ 的对称差有限。增减有限个点不改变无限性，所以两侧分别无限的条件在替换后保持。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 因为 $g(t_k)=2t_k+1\ge t_k$，递推为 $t_{k+1}=2t_k+2$。由 $t_0=0$ 归纳得 $t_k=2^{k+1}-2$。对 $n\ge1$ 令 $2^j$ 是最小的不小于 $n$ 的 $2$ 的幂。若 $j=0$，则 $n=1$ 且 $u_A(n)=1$。若 $j\ge1$，则 $2^{j-1}<n$，故 $u_A(n)=2^j<2n$。两种情形均有 $u_A(n)\le 2n+1=g(n)$，所以 $u_A\le^*g$。引理 2.2 说明用这些区间得到的 $S_g$ 分裂 $A$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 在第 $n$ 阶段，依次处理 $i=0,\ldots,n$。从 $A_i$ 中取两个迄今未用过的不同点 $x_{n,i},y_{n,i}$，分别作入选点和排除点。由于每次只用过有限多个点，而 $A_i$ 无限，这一选择始终可做。令 $S$ 为全部入选点的集合。由于所有被选的点互异，每个排除点都不在 $S$。对固定的 $i$，每个 $n\ge i$ 都提供一个 $A_i\cap S$ 中的点与一个 $A_i\setminus S$ 中的点，而且分别互异。因此 $S$ 同时分裂每个 $A_i$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 对 $A=2\omega$，当 $n$ 偶时 $u_A(n)=n$，当 $n$ 奇时 $u_A(n)=n+1$。所以 $g(n)\le n+1$ 对所有 $n$ 成立，错写的递推就变成 $t_{k+1}'=t_k'+1$。故 $t_k'=k$，交错区间是所有偶数 $k$ 的单点区间 $[k,k+1)$，其并恰为 $2\omega$。取奇数 $k$ 时，$u_A(t_k')=k+1=t_{k+1}'$，该点被半开区间排除。$u_A\le^*g$ 虽处处成立，错构造得到的集合却不能分裂 $A$。式 (2.2) 中的加一给出严格上界，避免了这个问题。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 由定理 1.4，$\aleph_1\le\mathfrak b\le\mathfrak d\le\mathfrak c=\aleph_1$，所以 $\mathfrak b=\mathfrak d=\aleph_1$。由命题 2.1 与定理 2.4，$\aleph_1\le\mathfrak s\le\mathfrak d=\aleph_1$，所以 $\mathfrak s=\aleph_1$。由定理 2.4 和式 (2.1) 后的存在性构造，$\aleph_1=\mathfrak b\le\mathfrak r\le\mathfrak c=\aleph_1$，所以 $\mathfrak r=\aleph_1$。

</div>
