# 第二十二章　迫使名称与原子真值引理

泛型滤子还只是偏序中的一族条件。要在它扩出的集合世界里使用一个对象，得先在旧模型里写一份名称：哪些子名称被选中，取决于哪些条件进入了滤子。名称看似只是在推迟取值，但它也让旧模型能提前读出新的成员关系。本章把这一点落实到等号和属于关系上，并用同一个递归明确区分「由条件保证」与「只对某一份已选滤子碰巧成立」。

## 22.1　名称是一份带条件的递归清单

沿用[第二十一章](21_generic_filters_and_cohen_reals.md)的传递模型、偏序方向与泛型滤子，另假定 $\mathbb P$ 有最弱条件 $1_{\mathbb P}$。在 $M$ 中递归称一个集合 $\tau$ 为 $\mathbb P$ 名称，如果它的所有元素都形如 $(\sigma,p)$，其中 $p\in\mathbb P$，而 $\sigma$ 是更早生成的名称。取名称秩
$$
\rho(\tau)=\sup\{\rho(\sigma)+1:(\sigma,p)\in\tau\};
$$
这不是编码有序对之后的普通集合秩。对 $M$ 上泛型 $G$，在外部再沿名称秩递归取值：
$$
\tau^G=\{\sigma^G:\text{存在 }p\in G,\ (\sigma,p)\in\tau\},
\qquad M[G]=\{\tau^G:\tau\text{ 是 }M\text{ 中的名称}\}.
\tag{22.1}
$$
选择条件不决定元素的值，它只决定是否纳入这个更短名称；不同名称也可能取同一个值。

对 $a\in M$，定义 $\check a=\{(\check b,1_{\mathbb P}):b\in a\}$，则 $\check a^G=a$，按成员关系归纳即可，因为 $1_{\mathbb P}\in G$。因此 $M\subseteq M[G]$。若 $b\in\tau^G$，定义就给 $b=\sigma^G$，故 $M[G]$ 传递。普通集合秩满足 $\operatorname{rank}(\tau^G)\le\rho(\tau)$，因为每个被选中的子名称都比母名称低。名称秩是 $M$ 内的序数，递归对传递模型和外部一致（每一步只取同一组序数的上确界）。若某个序数 $\alpha$ 在 $M[G]$ 中，则 $\alpha=\operatorname{rank}(\alpha)\le\rho(\tau)$；传递性给 $\alpha\in M$。所以不添新序数。以上没有证明 $M[G]$ 满足所有 ZFC 公理；不加新序数与保持所有旧基数亦是两件事。

在 Cohen 偏序中把实数视为自然数子集。名称
$$
\dot c=\{(\check n,p): n\in\omega,\ p\in\mathbb P,\ p(n)=1\}
$$
确在 $M$ 内（未定义处自然不出现），且取值得到 $\{n:(\bigcup G)(n)=1\}$。这里旧模型有的是对应的条件清单，不是原来没有的实数本身。

## 22.2　由更小的名称定义原子迫使

写 $p\Vdash\tau\in\sigma$，若集合
$$
\{q\le p:\ \exists(\rho_0,r)\in\sigma,\ q\le r
          \text{ 且 }q\Vdash\tau=\rho_0\}
\tag{22.2}
$$
在 $p$ 以下稠密。为定义等号，先用辅助关系 $p\Vdash\tau\subseteq\sigma$ 表示：
$$
\text{对每个 }(\rho_0,r)\in\tau\text{ 及每个 }q\le p,r,\
\text{存在 }u\le q\text{ 使 }u\Vdash\rho_0\in\sigma .
\tag{22.3}
$$
然后 $p\Vdash\tau=\sigma$ 当且仅当两个方向的包含都被 $p$ 迫使。条件 $q\le p,r$ 表示同时强于二者；若它们不相容，相关要求为空。

这些不是循环定义。在两个名称的秩上，以「较大秩、较小秩」的字典序作为递归指标；将任一名称换成直接子名称，排序后的秩对严格减小。式 (22.2) 调用的是较低秩对的等号，(22.3) 调用的是较低秩对的成员关系；同一秩对的等号只在两个包含已定义之后读取。对给定两个名称和其子名称闭包，这些递归运行在 $M$ 中的一个集合上；比较的量词只扫描该集合、$\mathbb P$ 和名称的元素。故所定义的条件集合属于 $M$，而且可以在外部照同样的式子检验。特别地，所有三个关系都随条件加强而保持：密集性在更强的锥中仍成立，(22.3) 的全称范围只收窄。

## 22.3　原子式真的在扩展里成立，当且仅当某条条件已保证它

**定理 22.1（原子真值引理）。** 对 $M$ 中的名称 $\tau,\sigma$ 和 $M$ 上泛型滤子 $G$，
$$
\begin{aligned}
\tau^G\in\sigma^G &\quad\Longleftrightarrow\quad
   \exists p\in G,\ p\Vdash\tau\in\sigma,\\
\tau^G=\sigma^G &\quad\Longleftrightarrow\quad
   \exists p\in G,\ p\Vdash\tau=\sigma .
\end{aligned}
\tag{22.4}
$$
包含也有相应等价。此处的实际成员关系是外部集合之间的关系，由 $M[G]$ 传递性亦是其中的原子语义。

**证明。** 仍按排序后的秩对归纳。先证明成员关系的两个方向。
* 若 $p\in G$ 且 $p\Vdash\tau\in\sigma$，泛型遇到 (22.2) 的集合，取得 $q\in G$ 和见证 $(\rho_0,r)$。因为 $q\le r$，$r\in G$；较低秩对的等号给 $\tau^G=\rho_0^G$，所以按 (22.1) 有所需成员关系。
* 若 $\tau^G\in\sigma^G$，先由取值找出 $(\rho_0,r)\in\sigma$、$r\in G$ 且 $\tau^G=\rho_0^G$。低阶等号方向找出 $q\in G$ 迫使等号，再在滤子里找共同加强 $p\le q,r$。任何比 $p$ 强的条件都可用同一个 $(\rho_0,r)$ 覆盖 (22.2) 的要求，所以 $p$ 已迫使成员关系。

现在证包含。若 $p\in G$ 迫使包含，任取 $\tau^G$ 中的元素 $\rho_0^G$ 及见证 $(\rho_0,r)\in\tau$、$r\in G$。在 $G$ 中选 $q\le p,r$；按 (22.3)，迫使 $\rho_0\in\sigma$ 的条件在 $q$ 以下稠密，故在 $G$ 中遇到它；低阶成员关系方向给 $\rho_0^G\in\sigma^G$。

反方向，考虑 $M$ 中由以下两类条件组成的集合 $D$：

1. $p\Vdash\tau\subseteq\sigma$；
2. 有 $(\rho_0,r)\in\tau$ 使 $p\le r$，且任何 $u\le p$ 都不迫使 $\rho_0\in\sigma$。

$D$ 全局稠密：若一条条件不属第一类，否定 (22.3) 就给出它的一个更强条件属于第二类。故 $G$ 遇到 $D$。若实际有 $\tau^G\subseteq\sigma^G$，不能遇到第二类：那会先给 $\rho_0^G\in\tau^G$，再由实际包含得 $\rho_0^G\in\sigma^G$；归纳假设给 $G$ 中一条迫使这项成员关系的条件，把它和第二类条件一起加强就产生矛盾。因此 $G$ 中有条件迫使包含。最后实际等号给两个包含，各选一条条件，再用滤子的有向性取共同加强以迫使等号；迫使等号的正确性则由两个包含的正确性得到。归纳闭合。

这个证明把「某个有用条件存在」和「泛型必然遇到可用条件」分成两步。若把 (22.2) 的稠密性替换成「有一个延长」，另一个泛型完全可能走向与那份延长冲突的分支。原子关系之外的量词迫使、扩展的 ZFC 验证与完整相对一致性论证，是另外需要完成的工作。可对照 [Andrew Marks，《Set Theory》，原子迫使与原子真值引理](https://www.math.ucla.edu/~marks/notes/set_theory_notes_2.pdf#page=95)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 对 Cohen 名称 $\dot c$ 与给定 $n\in\omega$，证明 $p\Vdash\check n\in\dot c$ 当且仅当 $p(n)=1$，其中「未定义」不是 1。证明时使用 (22.2) 与原子真值引理。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 若 $\{q\le p:q\Vdash\tau\in\sigma\}$ 在 $p$ 以下稠密，证明 $p$ 自己便迫使该成员关系。指出两次稠密性分别在哪一步使用。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 令 $p_0=\{(0,0)\}$、$p_1=\{(0,1)\}$ 是两个 Cohen 条件，$\tau=\{(\check0,p_0),(\check0,p_1)\}$。证明空条件已迫使 $\tau=\check{\{0\}}$，尽管它不强于 $p_0,p_1$ 中任何一个。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 用名称写出泛型滤子本身，证明它确属于 $M[G]$；对 Cohen 偏序再证明它不属于 $M$。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 在 Cohen 偏序中取单条件 $p_1=\{(0,1)\}$。写出一个秩为 2 的固定名称，使它在含 $p_1$ 的滤子中取值的集合秩为 2，而在含 $p_0=\{(0,0)\}$ 的滤子中取值秩为 0。用此例说明名称秩界为什么只是上界。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十二章)
