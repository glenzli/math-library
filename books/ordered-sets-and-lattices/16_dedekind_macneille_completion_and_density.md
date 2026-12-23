# 第十六章　用上下界补齐偏序

设 $a,b$ 互不可比，$u,v$ 也是互不可比，但 $a,b$ 都在 $u,v$ 下方。若只保留这四个点，$\{a,b\}$ 没有最小上界，$\{u,v\}$ 也没有最大下界。是分别补两个点，还是同一个点可以同时填补两处空缺？把一个点两侧能比较的旧点都记下来，就能不用任意选代表地回答这个问题。所得格也不会拆散旧偏序本来就有的上、下确界。

## 16.1　从下方向上看，再回到下方

对偏序集 $P$ 和任意 $S\subseteq P$，记
$$
S^u=\{y\in P:(\forall x\in S)\ x\le y\},\qquad
S^\ell=\{x\in P:(\forall y\in S)\ x\le y\}.
$$
两种操作都是反单调。$B\subseteq A^u$ 正是说 $A$ 中每个点都不超过 $B$ 中每个点，亦即 $A\subseteq B^\ell$；这就是[第四章](04_galois_connections_and_closures.md)的反单调 Galois 连接。令 $c(S)=(S^u)^\ell$，亦记 $S^{u\ell}$。

**命题 16.1（双界闭包）。** $c$ 是 $\mathcal P(P)$ 中的闭包算子。其不动点恰是形如 $B^\ell$ 的集合，也即任意族主下集的交。

**证明。** 两次反单调给出单调性，每个 $s\in S$ 都不超过 $S$ 的每个上界，所以 $S\subseteq c(S)$。又有 $c(S)^u=S^u$：一边由包含 $S\subseteq c(S)$ 得到，另一边因为 $S^u$ 中每个点按定义都在 $c(S)$ 的上方。这给出 $c(c(S))=c(S)$。每个不动点已经写成 $(S^u)^\ell$。反过来，若 $S=B^\ell$，则 $B\subseteq S^u$，故 $c(S)\subseteq B^\ell=S$；结合扩张性即得不动性。最后 $B^\ell=\bigcap_{b\in B}\downarrow b$；空交取 $P$，符合“所有 $b\in\varnothing$”的空条件。

定义 **Dedekind–MacNeille 完备化** $\operatorname{DM}(P)=\{A\subseteq P:c(A)=A\}$，按包含关系排序；其中的 $A$ 称为**切割**，另一侧记录是 $A^u$。由命题 16.1，不动点在任意交下封闭，因为任意多个主下集交的交仍是这样的交。对任何切割族 $(A_i)_{i\in I}$，
$$
\bigwedge_{i\in I} A_i=\bigcap_{i\in I} A_i,\qquad
\bigvee_{i\in I} A_i=c\!\left(\bigcup_{i\in I}A_i\right).
\tag{16.1}
$$
第一式是包含意义的最大共同下界；第二式因为闭包给出包含并集的最小切割：若切割 $B$ 含这个并集，单调性给 $c(\bigcup_i A_i)\subseteq c(B)=B$。所以 $\operatorname{DM}(P)$ 是完备格，其最大元为 $P$，最小元为 $c(\varnothing)=P^\ell$。若 $P$ 有最小元 $p_0$，$P^\ell=\{p_0\}$；若 $P$ 无最小元，则 $P^\ell=\varnothing$。当 $P=\varnothing$，仅有 $\varnothing$ 一个切割，照样是完备格。

## 16.2　已有的确界不会被补坏

**定理 16.2（保持旧确界）。** 映射 $j:P\to\operatorname{DM}(P)$，$j(p)=\downarrow p$，是序嵌入，并保持 $P$ 中已经存在的任意上确界与下确界，包括存在的空确界。

**证明。** 主下集是切割。若 $p\le q$，则 $\downarrow p\subseteq\downarrow q$；若有此包含，利用 $p\in\downarrow p$ 得 $p\le q$。设 $S\subseteq P$ 的下确界为 $m$，则 $\bigcap_{s\in S}\downarrow s$ 是 $S$ 的全体下界，恰是 $\downarrow m$。若上确界为 $v$，那么 $\bigcup_{s\in S}\downarrow s$ 的上界与 $S$ 的上界相同，因为 $S$ 包含在并集内，且每个元素位于某个 $s$ 下方（$S=\varnothing$ 时两个集合都空）。共同上界族因而为 $\uparrow v$，其全体下界为 $\downarrow v$。结合 (16.1)，两个等式给出所求保确界性质。

**例 16.3（同一个缺口的上下两侧）。** 回到开头的四点偏序，主下集是 $\{a\}$、$\{b\}$、$\{a,b,u\}$、$\{a,b,v\}$。列出任意交，再加入空交 $P$，恰得
$$
\varnothing,\ \{a\},\ \{b\},\ \{a,b\},\ \{a,b,u\},\ \{a,b,v\},\ P .
$$
新点 $\{a,b\}$ 是 $j(a),j(b)$ 的并，也是 $j(u),j(v)$ 的交；因此只需一个点就同时填补两处缺口。若只把所有下集按包含排列，虽然此例的两个运算也碰巧得这个点，但一般会保不住原上确界。例如 $P$ 由两个底点 $a,b$ 和共同顶点 $t=a\vee b$ 组成，所有下集中 $\{a\},\{b\}$ 的并 只是 $\{a,b\}$；在 $\operatorname{DM}(P)$ 中该集合取闭包后得到 $\downarrow t$。

## 16.3　双向稠密确定补全

称 $i:P\hookrightarrow L$ 的像在完备格 $L$ 内**并稠密**，若每个 $\lambda\in L$ 都是其下方所有 $i(p)$ 的上确界；称**交稠密**，若它也是其上方所有 $i(p)$ 的下确界。这两条分别说“从旧点向上恢复”和“从旧点向下恢复”，不涉及任何拓扑。空族也允许，空并、空交分别是 $L$ 的最小、最大元。

**定理 16.4（双稠密刻画）。** $j(P)$ 在 $\operatorname{DM}(P)$ 中并稠密且交稠密。若另一序嵌入 $i:P\hookrightarrow L$ 在完备格中也同时具有两种稠密性，则存在唯一的完备格同构 $\Phi:L\to\operatorname{DM}(P)$，满足 $\Phi(i(p))=j(p)$。

**证明。** 对切割 $A$，因 $A$ 是下集，$\bigcup_{p\in A}\downarrow p=A$，所以 $A=\bigvee_{p\in A}j(p)$。另一方面 $A=(A^u)^\ell=\bigcap_{q\in A^u}\downarrow q=\bigwedge_{q\in A^u}j(q)$，所以双稠密。

对任一 $\lambda\in L$，设 $A_\lambda=\{p\in P:i(p)\le\lambda\}$。由并稠密，
$$
A_\lambda^u=\{q\in P:\lambda\le i(q)\}.
$$
确实若 $q$ 是 $A_\lambda$ 的上界，$i(q)$ 压住所有 $i(p)$，也压住其并 $\lambda$；反向由序嵌入直接得到。由交稠密，$p$ 低于所有 $A_\lambda^u$ 中的旧点恰当 $i(p)\le\lambda$，故 $(A_\lambda^u)^\ell=A_\lambda$。映射 $\lambda\mapsto A_\lambda$ 保序，也反映序，因为 $\lambda=\bigvee i[A_\lambda]$。对任意切割 $A$，取 $\lambda=\bigvee i[A]$。显然 $A\subseteq A_\lambda$；对每个 $q\in A^u$ 都有 $\lambda\le i(q)$，所以 $A_\lambda\subseteq(A^u)^\ell=A$。因此这映射满射，是所求序同构，自动保持一切确界。唯一性也由 $\lambda$ 是其下方旧点的并得到：同构在这些旧点的像已给定，只能把 $\lambda$ 送到它们的并。

最后的满射构造其实还提供一个方向的“最小性”：对**任意**序嵌入 $i:P\hookrightarrow L$，不必假设稠密，$A\mapsto\bigvee i[A]$ 都仍是 $\operatorname{DM}(P)$ 到 $L$ 的序嵌入，因为上述 $A_{\bigvee i[A]}=A$ 的计算只用了 $A$ 是切割。它不一定保持 $L$ 中所有确界，也不保证每个原嵌入都能扩张成完备格同态。练习 16.4 会直接给出失败的例子。有关经典构造见 [H. M. MacNeille, *Partially Ordered Sets*](https://doi.org/10.1090/S0002-9947-1937-1501929-X)。

**例 16.5（有理数切出扩充实数）。** 对 $P=\mathbb Q$ 取通常序。若切割 $A$ 非空且在实数中有上界，设 $x=\sup_{\mathbb R}A$。有理上界恰是所有 $q\in\mathbb Q$ 满足 $q\ge x$ 的点；其全体有理下界是 $A_x=\{q\in\mathbb Q:q\le x\}$，因为任何 $q>x$ 与 $x$ 之间还可插入一个有理上界。于是 $A=A_x$；同一计算也证明每个实数 $x$ 都给一个这样的切割。空切割、无上界切割分别为 $\varnothing,\mathbb Q$，对应 $-\infty,+\infty$。因此 $\operatorname{DM}(\mathbb Q)$ 与 $[-\infty,+\infty]$ 序同构；有理点 $r$ 直接对应主下集 $\downarrow r$。常见的实数 Dedekind 切法会在有理端点选无最大元的一侧，这里切割采用双界闭包，在有理端点会包含端点；两种记账方式不能混用。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 求具有 $n\ge2$ 个点的反链的 MacNeille 完备化。$n=3$ 时证明它不是分配格；再检查 $n=1$ 或 $n=0$ 时为什么不能直接沿用 $n\ge2$ 的元素个数公式。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在例 16.3 的四点偏序上再加一个顶点 $t$，使 $u,v<t$，不另加其余严格比较（只取传递闭包）。列出全部切割，并计算 $j(a)\vee j(b)$、$j(u)\wedge j(v)$、$j(u)\vee j(v)$。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 在通常序 $(\mathbb Q,\le)$ 中取 $I=\{q:q<0\}$。证明 $I$ 是[第五章](05_principal_ideals_and_ideal_completion.md)意义的理想但不是 MacNeille 切割，求 $c(I)$。在 $\operatorname{Idl}(\mathbb Q)$ 与 $\operatorname{DM}(\mathbb Q)$ 中分别求 $\{\downarrow q:q<0\}$ 的上确界。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 设 $P=\{a,b\}$ 是反链，把它嵌入 $L=\mathcal P(\{1,2,3\})$，令 $i(a)=\{1\}$、$i(b)=\{2\}$。说明 $i$ 保持 $P$ 中所有已有确界，但不存在保持任意并和交（含空族）的 $F:\operatorname{DM}(P)\to L$ 延拓 $i$。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 证明 $A\mapsto A^u$ 把 $\operatorname{DM}(P)$ 反序同构到 $\operatorname{DM}(P^{\mathrm{op}})$。说明它怎样作用于主下集，并解释上确界在这个对应下变成什么。

</div>
