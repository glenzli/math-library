# 第十章　整扩张中的素理想链与纤维

在多项式环 $k[T]$ 中，$(0)\subsetneq(T)$ 是一条素理想链。把两项收缩到常数域 $k$，却都得到 $(0)$。因此环的包含本身并不能保住链的长度。本章要看的是，改用整扩张之后，为什么这样的重合不再发生；再加上把小环中的链提升到大环，就能比较两边的维数。

## 10.1 从一个已经选定的素理想继续往上

本章沿用第九章的约定：环交换含幺，环同态保持 $1$，允许零环。用 $\mathfrak q$ 躺在 $\mathfrak p$ 上方表示 $f^{-1}(\mathfrak q)=\mathfrak p$。箭头 $f:A\to B$ 的方向与谱映射的方向相反；这里的“往上”指的是理想变大，不是改变箭头方向。

[第九章定理 9.5](09_lying_over_for_integral_extensions.md)保证整扩张中每个素理想都有一个上方点。但如果已经选定了一个上方点，接下来不能重新从头任选。必须在它所包含的关系之上延长链，这正是把已选理想取商的用途。

**定理 10.1（上升定理）。** 设 $f:A\to B$ 为整同态。给定 $\mathfrak p\subsetneq\mathfrak p'$，其中 $\mathfrak p,\mathfrak p'\in\operatorname{Spec}A$，以及躺在 $\mathfrak p$ 上方的 $\mathfrak q\in\operatorname{Spec}B$，存在 $\mathfrak q'\in\operatorname{Spec}B$，使 $\mathfrak q\subsetneq\mathfrak q'$ 且 $\mathfrak q'$ 躺在 $\mathfrak p'$ 上方。

**证明。** 按第九章引理 9.3，以 $\mathfrak q$ 取商给出整的单射 $A/\mathfrak p\hookrightarrow B/\mathfrak q$。在这个扩张中，对素理想 $\mathfrak p'/\mathfrak p$ 应用躺在上方定理。所得的素理想 $\bar{\mathfrak q}'$ 拉回到 $B$，得到包含 $\mathfrak q$ 的素理想 $\mathfrak q'$。对 $a\in A$，$f(a)\in\mathfrak q'$ 当且仅当 $f(a)+\mathfrak q\in\bar{\mathfrak q}'$，也就是 $a+\mathfrak p\in\mathfrak p'/\mathfrak p$。所以收缩是 $\mathfrak p'$。两次收缩不同，包含必为严格。

题 9.5 已用这一操作逐项提升有限链。它保留的是给定的起点，终点由证明选出，不能同时任意指定。注意 $f$ 在定理 10.1 中不必单射：给定的 $\mathfrak q$ 已使 $\ker f$ 落在 $\mathfrak p$ 内，取商后才得到单射。

## 10.2 固定收缩之后，纤维里还有什么

一个上方点可以继续到收缩更大的点，但能不能继续到收缩不变的点？要判断这一点，最好把同一收缩的全部点放到同一个环里。令 $S=A\setminus\mathfrak p$，按第八章命题 8.10 写出纤维环
$$
F_{\mathfrak p}
=S^{-1}B/\mathfrak p S^{-1}B
\cong B\otimes_A\kappa(\mathfrak p).
$$
这里 $S^{-1}B$ 是把 $f(S)$ 变成单位得到的局部化。剩余域 $\kappa(\mathfrak p)=A_{\mathfrak p}/\mathfrak p A_{\mathfrak p}$ 的作用来自 $A\to B$。不同于直接取 $B/\mathfrak p B$，局部化这一步排除了收缩严格大于 $\mathfrak p$ 的素理想。

**命题 10.2（纤维的点与包含关系）。** 对任意环同态 $f:A\to B$ 和任意 $\mathfrak p\in\operatorname{Spec}A$，沿 $B\to F_{\mathfrak p}$ 取逆像，给出 $\operatorname{Spec}F_{\mathfrak p}$ 与躺在 $\mathfrak p$ 上方的素理想集合的一一对应。对应保持并反映包含关系。在后者带有 $\operatorname{Spec}B$ 的子空间拓扑时，它也是同胚。

**证明。** 商环的素理想对应于 $S^{-1}B$ 中包含 $\mathfrak p S^{-1}B$ 的素理想。再用第三章命题 3.3 的局部化对应，就是 $B$ 中包含 $\mathfrak pB$、同时不交 $f(S)$ 的素理想。第一项使收缩包含 $\mathfrak p$，第二项排除 $\mathfrak p$ 外的所有元素，两项合起来恰好是收缩等于 $\mathfrak p$。商映射的取逆像与局部化的扩张、收缩都保持包含，且这些对应有同样保序的逆映射。若 $F_{\mathfrak p}=0$，两边都没有点。

设 $b\in B$，记其在纤维环中的像为 $\bar b$。主开集 $D_{F_{\mathfrak p}}(\bar b)$ 对应于 $D_B(b)$ 在上方点集合上的限制。另一方面，每个纤维元素都可写成 $b/f(s)$ 的类，分母是单位，因此它确定的主开集也是某个 $D_{F_{\mathfrak p}}(\bar b)$。两边的开集基由此对应。

**引理 10.3（整于域的整环是域）。** 设 $K$ 是域，$D$ 是整环，且 $K\hookrightarrow D$ 是整扩张，则 $D$ 是域。

**证明。** 取 $0\ne d\in D$，在消去 $d$ 的首一多项式中选次数最小的一个，记为 $T^n+a_{n-1}T^{n-1}+\cdots+a_0$，其中 $n\ge 1$。若 $a_0=0$，把它写成 $TQ(T)$，由 $dQ(d)=0$ 和整环消去律得 $Q(d)=0$，与次数最小矛盾。于是 $a_0\ne0$；把整方程改写为
$$
d\left(-a_0^{-1}\sum_{j=1}^{n}a_jd^{j-1}\right)=1,
\qquad a_n=1,
$$
便得到 $d$ 在 $D$ 中的逆元。

**定理 10.4（不可比性）。** 设 $f:A\to B$ 为整同态。若 $\mathfrak q\subseteq\mathfrak q'$ 为 $B$ 的两个素理想且 $f^{-1}(\mathfrak q)=f^{-1}(\mathfrak q')$，则 $\mathfrak q=\mathfrak q'$。

**证明。** 设公共收缩为 $\mathfrak p$。引理 9.3 保证局部化后仍整。将 $S^{-1}B$ 中的首一方程降到 $F_{\mathfrak p}$，其系数由 $\kappa(\mathfrak p)$ 作用，所以 $F_{\mathfrak p}$ 整于这个域。对任意 $\mathfrak n\in\operatorname{Spec}F_{\mathfrak p}$，整环 $F_{\mathfrak p}/\mathfrak n$ 整于 $\kappa(\mathfrak p)$；域到这个非零商环的保幺同态必为单射。引理 10.3 使该商环成为域，故 $\mathfrak n$ 极大。命题 10.2 把 $\mathfrak q\subseteq\mathfrak q'$ 变成纤维中两个极大理想的包含，只能相等。再沿对应取回即可。

这里排除的是纤维**内部**的严格链，不是说纤维只有一个点，也不是说纤维环没有幂零元。想控制点数，需要额外的有限性。

**命题 10.5（有限态射的纤维点数上界）。** 若 $B$ 作为 $A$-模可由 $n$ 个元素生成，则躺在任意 $\mathfrak p\in\operatorname{Spec}A$ 上方的素理想至多有 $n$ 个。

**证明。** 第八章命题 8.6 保证 $f$ 整，命题 8.10 给出 $\dim_{\kappa(\mathfrak p)}F_{\mathfrak p}\le n$。若纤维为空，结论成立。否则在纤维中任取有限个不同的点 $\mathfrak n_1,\ldots,\mathfrak n_m$。它们都是极大理想，故任意两个之和都等于整个纤维环：若两者之和是真理想，则由 $\mathfrak n_i$ 极大，该和只能等于 $\mathfrak n_i$，从而 $\mathfrak n_j\subseteq\mathfrak n_i$，矛盾。

对每对 $i\ne j$，由此可取 $c_{ij}\in\mathfrak n_j$，其模 $\mathfrak n_i$ 的类为 $1$。令 $e_i=\prod_{j\ne i}c_{ij}$，空乘积取 $1$。那么 $e_i$ 在第 $i$ 个商环中为 $1$，在其余商环中为零。把各个剩余类任选代表元 $a_i$，元素 $\sum_i e_i a_i$ 就同时映到这些剩余类。这证明
$$
F_{\mathfrak p}\longrightarrow\prod_{i=1}^m F_{\mathfrak p}/\mathfrak n_i
$$
为满的 $\kappa(\mathfrak p)$-线性映射。每个非零商域至少有一维，故 $m\le n$。若存在多于 $n$ 个点，就能选出 $n+1$ 个，与此矛盾。

## 10.3 把两边的维数放到一起

**定义 10.6（Krull 维数与高度）。** 对 $\operatorname{Spec}A$ 中一条有限的严格包含链
$$
\mathfrak p_0\subsetneq\cdots\subsetneq\mathfrak p_r,
$$
其长度是严格包含的次数 $r$，不是理想的个数。**Krull 维数** $\dim A$ 是所有这类长度的上确界，长度没有有限上界时取 $+\infty$；对零环约定 $\dim 0=-\infty$。素理想 $\mathfrak p$ 的**高度** $\operatorname{ht}_A(\mathfrak p)$ 是以 $\mathfrak p$ 为终点的严格链长度的上确界。第三章的局部化对应使 $\operatorname{ht}_A(\mathfrak p)=\dim A_{\mathfrak p}$：$A_{\mathfrak p}$ 的素理想对应于包含在 $\mathfrak p$ 中的素理想，任一不到终点的链都可补上 $\mathfrak p$。

**定理 10.7（整扩张保持 Krull 维数）。** 设 $f:A\to B$ 为整同态，则 $\dim B=\dim(A/\ker f)$。特别地，若 $A\hookrightarrow B$ 是整扩张，则 $\dim B=\dim A$。

**证明。** 用 $A/\ker f$ 代替 $A$ 后仍整，且成为单射；只需证明这个情形。若 $A=0$，由保幺性 $B=0$。否则，$B$ 中每条严格链沿 $f$ 收缩后仍严格，因为收缩保持包含，且定理 10.4 排除了相邻两项收缩相同。由此 $\dim B\le\dim A$。反过来，给定 $A$ 中任意有限严格链，定理 9.5 先给出起点上方的素理想；反复用定理 10.1 提升其余各项，每一步都是严格包含。所以 $\dim A\le\dim B$。论证比较了所有有限链的长度，也覆盖长度无界的情形。

两条不等式用的是不同的事实：上升给出从小环到大环的同长链，不可比性给出从大环到小环的同长链。它们不要求两边的谱成为双射。

**例题 10.8（两个点合成一个，整体维数不变）。** 设 $k$ 是域，$A=k[u]$，$B=A[v]/(v(v-u))$。求 $\operatorname{Spec}B\to\operatorname{Spec}A$ 在 $(u-a)$ 处（$a\in k$）的纤维，以及在 $(0)$ 处的纤维。计算 $\dim B$。

**解。** 模首一二次式相除，每个元素恰有表示 $b_0(u)+b_1(u)v$；唯一性来自非零倍数的多项式次数至少为二。故 $A\to B$ 单射，$B$ 是秩二的自由 $A$-模，特别是整扩张。在 $(u-a)$ 处纤维环为 $k[v]/(v(v-a))$。若 $a\ne0$，取值同态 $h\mapsto(h(0),h(a))$ 满射，因为一次函数可以取任意一对值；其核为 $(v(v-a))$，因为同时为零的 $h$ 可先约去因子 $v$，再由 $a\ne0$ 约去 $v-a$。所以纤维环是 $k\times k$，有两个点且约化。若 $a=0$，纤维环是 $k[v]/(v^2)$；$v$ 的类非零、平方为零，故每个素理想都含它，而模去它所得的域 $k$ 只给出这一个点。

在 $(0)$ 处，$\kappa((0))=k(u)$，纤维环为 $k(u)[v]/(v(v-u))$。这里 $u$ 是非零单位，同样用两个不同取值 $0,u$，得到 $k(u)\times k(u)$。所以连底空间的非闭点上方也可能有两个点。无论在哪个纤维，点数都没有超过模的秩二。

最后 $k[u]$ 是一元多项式环，非零素理想由不可约多项式生成，都是极大理想。链 $(0)\subsetneq(u)$ 给出 $\dim k[u]=1$，故定理 10.7 给出 $\dim B=1$。例如 $B$ 中 $(v)\subsetneq(u,v)$ 正是一条长度为一的链：对前者取商得到 $k[u]$，对后者取商得到 $k$。这条链的两个点分属不同纤维。

[下一章](11_noether_normalization_and_dimension.md)把“保持维数”变成计算办法：给定由有限个元素生成的 $k$-代数，在其中选出一个多项式子环，使整个代数对这个子环有限。

对照资料：[The Stacks Project：整扩张](https://stacks.math.columbia.edu/tag/00GH)、[环同态与维数](https://stacks.math.columbia.edu/tag/00OG)。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1**　设 $A=k[u]$，$B=A\times k$，以 $a\mapsto(a,a(0))$ 使 $B$ 成为 $A$-代数。证明这个包含有限。证明 $B$ 的素理想 $\mathfrak q=A\times(0)$ 躺在 $(u)$ 上方，但不存在严格包含在 $\mathfrak q$ 中且躺在 $(0)$ 上方的素理想。解释这与上升定理为什么不冲突。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2**　令 $A=k[s,t]$、$B=k[t,z]/(z^2)$，取 $s\mapsto0$、$t\mapsto t$。验证这个同态有限，计算其核及 $\dim B$。分别求它在 $(0)$、$(s)$、$(s,t)$ 处的纤维环，以及各纤维的点数。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3**　设 $r\ge1$、$m\ge1$，且 $B=k^r\times k[T]/(T^m)$ 以对角常数映射成为 $k$-代数。求其唯一底点上方的素理想数和 $\dim_k B$。命题 10.5 按最小模生成元数给出的上界何时取到？说明理由。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4**　令 $k=\mathbb F_2$、$B=\prod_{i\ge1}k$，采用对角常数映射 $k\to B$。证明它整但不有限；通过不同的坐标投影展示唯一纤维中的无穷多个点，并求这个纤维的 Krull 维数。不必分类全部素理想。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5**　设 $f:A\to B$ 整，$\mathfrak q$ 躺在 $\mathfrak p$ 上方。证明 $\operatorname{ht}_B(\mathfrak q)\le\operatorname{ht}_A(\mathfrak p)$，且 $\dim B/\mathfrak q=\dim A/\mathfrak p$。用练习 10.1 的例子说明第一个不等式可以严格。

</div>
