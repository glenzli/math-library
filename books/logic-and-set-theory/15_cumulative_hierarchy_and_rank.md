# 第十五章　从空集一层层往上，为什么每个集合都有秩

从空集起，每次加进上一层能取出的所有子集。前几层很小，算得出；到了第一个极限序数，不再自造下一份幂集，而把已经得到的层都放到一起。这样的搭建顺序能覆盖每个集合吗？本章先给一个集合的全部成员、成员的成员排成可处理的一堆，再用正则公理证明它们都有秩，最后由秩读出集合第一次出现的确切层数。以下在 ZF 中工作，不使用选择公理。

## 15.1 先收集一个集合之下的所有成员

集合 $T$ 称为**传递的**，若 $z\in y\in T$ 总推出 $z\in T$。给定集合 $x$，令 $T_0=\{x\}$、$T_{m+1}=T_m\cup\bigcup T_m$，其中 $m$ 为自然数，再取
$$
T(x)=\bigcup_{m<\omega}T_m .
$$
自然数上的递归与替代公理给出这一列，故它的并也是集合。若 $y\in T_m$，每个 $z\in y$ 都在 $T_{m+1}$，所以 $T(x)$ 传递。任何传递集合只要包含元素 $x$，由归纳就包含每个 $T_m$。因此 $T(x)$ 是包含 $x$ 的最小传递集合，也就是 $\{x\}$ 的传递闭包。这里 $x\in T(x)$，并非只收进 $x$ 的严格后代。

**定理 15.1（按成员递归定义秩）。** 每个集合 $x$ 都有唯一一致的序数秩 $\operatorname{rk}(x)$，满足
$$
\operatorname{rk}(x)=\sup\{\operatorname{rk}(y)+1:y\in x\}.
\tag{15.1}
$$
空集的秩为零，且 $y\in x$ 蕴涵 $\operatorname{rk}(y)<\operatorname{rk}(x)$。

**证明。** 在固定的传递集合 $T(x)$ 上，正则公理保证每个非空子集有一个在该子集内无成员前驱的元素。因此可按成员关系作归纳：若一个性质从所有成员递推到集合本身，却仍有反例，则取反例集合的一个成员极小者即可矛盾。

先看唯一性和拼接。两份序数值函数若分别定义在传递的子集上，且各自满足 (15.1)，则它们在交集一致。否则在不一致的元素中取一个成员极小者；它的所有成员都在交集中且值已一致，两边的上确界便也一致，矛盾。

现对 $t\in T(x)$ 证明，存在该递归在 $T(t)$ 上的一份解。对每个 $s\in t$，归纳假设给 $T(s)$ 上的解，且前一段证明它唯一。由替代公理，这些函数形成集合；它们在重叠处一致，故可并在一起。它们的定义域之并正是 $t$ 的所有严格后代。$t$ 不可能属于自己的严格后代，否则出现一个有限的成员循环；对循环元素构成的集合应用正则公理，就会得到矛盾。因此可在合并后的函数上添 $t$，赋值为其成员秩的后继的上确界。这个上确界是序数，因为成员是一集合、成员值有集合像；若成员为空就取零。所得函数在整个 $T(t)$ 满足 (15.1)。归纳完成后取 $t=x$。对不同起点，传递定义域的交集上已有唯一性，所以得到全局一致的秩记号。最后的严格不等式直接由上确界包含 $\operatorname{rk}(y)+1$ 得到。关于良基递归的通常写法，可对照 [Andrew Marks 的集合论讲义](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf)。

## 15.2 累积层级怎样把秩变成出现次序

用第十三章的超限递归构造
$$
V_0=\varnothing,\qquad V_{\beta+1}=\mathcal P(V_\beta),\qquad
V_\lambda=\bigcup_{\beta<\lambda}V_\beta
 \quad(\lambda\text{ 为非零极限序数}).
\tag{15.2}
$$
每个 $V_\alpha$ 是集合，极限处用替代公理取得先前各层构成的集合再取并。各层都传递且随序数递增：若 $V_\beta$ 传递，则其中每个集合都是它的子集，因而 $V_\beta\subseteq V_{\beta+1}$。若 $z\in y\in V_{\beta+1}$，则 $y\subseteq V_\beta$，于是 $z\in V_\beta\subseteq V_{\beta+1}$。极限阶段对递增传递集合取并仍传递，并包含所有先前层，完成归纳。

**定理 15.2（层和秩的精确对应）。** 对任意序数 $\alpha$，
$$
x\in V_\alpha\quad\Longleftrightarrow\quad\operatorname{rk}(x)<\alpha .
\tag{15.3}
$$
特别地，$x$ 第一次出现于 $V_{\operatorname{rk}(x)+1}$，每个集合都会出现。

**证明。** $\alpha=0$ 时两边都不成立。到后继 $\beta+1$，$x\in V_{\beta+1}$ 等价于每个 $y\in x$ 都在 $V_\beta$。由归纳等价于所有这些 $y$ 满足 $\operatorname{rk}(y)<\beta$，即其秩的后继都不超过 $\beta$。由 (15.1)，等价于 $\operatorname{rk}(x)\le\beta$。到非零极限 $\lambda$，$x$ 属于并集等价于在某个 $\beta<\lambda$ 满足 $\operatorname{rk}(x)<\beta$；恰等价于 $\operatorname{rk}(x)<\lambda$，因为若后者成立，可取 $\beta=\operatorname{rk}(x)+1<\lambda$。这就完成了归纳。

**例 15.3（序数与自身所在的层）。** 序数 $\alpha$ 的成员恰为 $\beta<\alpha$ 的序数，所以超限归纳由 (15.1) 给 $\operatorname{rk}(\alpha)=\sup_{\beta<\alpha}(\beta+1)=\alpha$。因此 $\alpha$ 恰不在 $V_\alpha$ 内，而在下一层中。所有 $\beta<\alpha$ 却都在 $V_\alpha$，所以 (15.1)、(15.3) 一起给 $\operatorname{rk}(V_\alpha)=\alpha$。每层都是集合不等于有一个集合收录所有层：若全体集合构成集合 $C$，就有 $C\in C$，将违反定理 15.1 的严格下降。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 写出 $V_0,V_1,V_2,V_3$ 的成员，并求 $V_4$ 的基数。指出第一个包含 von Neumann 序数 $2$ 的层。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 计算 $\{x,y\}$、Kuratowski 有序对 $(x,y)=\{\{x\},\{x,y\}\}$ 和 $\mathcal P(x)$ 的秩，分别用 $\operatorname{rk}(x)$、$\operatorname{rk}(y)$ 表示。给出幂集情形的上下界来源。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 若 $\operatorname{rk}(x)=\beta+1$，证明 $\operatorname{rk}(\bigcup x)=\beta$；若 $\operatorname{rk}(x)$ 为非零极限序数，证明 $\operatorname{rk}(\bigcup x)=\operatorname{rk}(x)$。指出两种情况的差别。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 不使用「任意可数个有限集的并都可数」，证明 $V_\omega$ 可数无限。提示：按秩递归定义 $b(x)=\sum_{y\in x}2^{b(y)}$，再用二进制展开的唯一性。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 设 $A$ 是一个序数集合。比较 $\sup A$ 与 $\operatorname{rk}(A)$，分别说明 $A$ 有最大元素、无最大元素及为空集时的关系，并解释为什么不存在「所有序数」组成的集合。

</div>
