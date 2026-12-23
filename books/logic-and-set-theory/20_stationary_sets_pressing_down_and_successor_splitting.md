# 第二十章　把每一点往下标记，会不会有一个标记一直出现

在 $\omega_1$ 的所有后继序数上，把 $\beta+1$ 标成 $\beta$。标号总在原对象的下方，却没有哪个标号出现两次。现在换一类序数：不只要求它们在 $\omega_1$ 中走得任意高，而要求它们与任何一种闭无界的取点规则都相遇。还能为每个点选一个不同的下方标号吗？

这个问题由「驻集」表达。其强度不在点数比无界集更多，而在不能被任一闭无界集避开。第十九章的对角交让我们把每个标号各自的回避规则拼成一条闭无界规则；如果点的标号低于点本身，那条拼合规则正好会检查它。

## 20.1 驻集不是无界集的另一种叫法

固定正则不可数 $\kappa$。称 $S\subseteq\kappa$ 为**驻集**，若它与每个 club 都相交。非驻集则有一个 club 与它不交。任一驻集无界：若 $S$ 有界，就可取其上方的 club 尾段避开它。反过来后继序数的集合无界，却和非零极限序数的 club 不交。后者闭由其定义，无界可在任一下界后取 $\beta+\omega<\kappa$，因为这种加法并没有把序数的基数增到 $\kappa$。

**命题 20.1（指定共尾性的驻集）。** 若 $\nu<\kappa$ 是无限正则基数，则
$$
S_\nu^\kappa=\{\alpha<\kappa:\operatorname{cf}(\alpha)=\nu\}
$$
是驻集。

**证明。** 给任意 club $C$，用其无界性和 $\kappa$ 的正则性，构造 $C$ 中长为 $\nu$ 的严格递增序列 $(c_i)_{i<\nu}$：每次选得比先前项的上确界更大。令 $\alpha=\sup_{i<\nu}c_i<\kappa$，则 $\alpha\in C$，且共尾性至多 $\nu$。若存在大小小于 $\nu$ 的共尾集 $T$，为每个 $t\in T$ 取 $i_t<\nu$ 使 $t<c_{i_t}$。由 $\nu$ 正则，全部 $i_t$ 统一小于某个 $j<\nu$；于是 $T$ 被 $c_j<\alpha$ 界住，矛盾。故 $\alpha$ 的共尾性恰为 $\nu$，所以 $S_\nu^\kappa$ 与任意 $C$ 相交。

由于 $\nu$ 可以取不同的无限正则基数，驻性并不是「包含所有足够大的点」。例如在 $\omega_2$ 中，共尾性 $\omega$ 与共尾性 $\omega_1$ 的两类点，各自都与每个 club 相交，却互不相交。

## 20.2 压低函数的一个纤维必须仍驻

**定理 20.2（Fodor 压低引理）。** 设 $S\subseteq\kappa\setminus\{0\}$ 是驻集，且 $f:S\to\kappa$ 满足 $f(\alpha)<\alpha$，称为压低函数。则存在 $i<\kappa$，使 $\{\alpha\in S:f(\alpha)=i\}$ 仍是驻集。

**证明。** 假定每个纤维都非驻，则对每个 $i<\kappa$ 可选一个 club $C_i$ 避开第 $i$ 个纤维。第十九章的定理 19.3 给出 club $D=\Delta_{i<\kappa}C_i$。取 $\alpha\in S\cap D$，令 $i=f(\alpha)$。因为 $i<\alpha$，对角集合条件要求 $\alpha\in C_i$；因为 $\alpha$ 就在第 $i$ 个纤维，又必须 $\alpha\notin C_i$，矛盾。该证明采用了对角交，而不是通常可能为空的 $\kappa$ 项普通交。历史来源见 [Fodor 的原论文](https://acta.bibl.u-szeged.hu/13806/)。

结论只保证有一个完整纤维仍驻，不断言 $f$ 最终到处恒定。作为另一种看法，每个非驻集都允许挑一个 club 避开它；不足 $\kappa$ 个非驻集的并仍非驻，因为这些 club 可以普通相交。到了恰 $\kappa$ 个非驻集时，若先把第 $i$ 个集合只计入大于 $i$ 的点，再做并集，也仍非驻：可以改用对角交。

## 20.3 在后继基数上，把一份驻集拆成许多份

**定理 20.3（后继基数的驻集分拆）。** 设 $\lambda$ 是无限基数，$\kappa=\lambda^+$，$S\subseteq\kappa$ 是驻集，则 $S$ 可以划分成 $\kappa$ 个两两不交的驻集。

**证明。** $\kappa$ 在 ZFC 中正则。对每个 $\lambda\le\beta<\kappa$，取双射 $e_\beta:\lambda\to\beta$；$\beta$ 的基数正是 $\lambda$。固定 $\xi<\kappa$，把 $S$ 截到 $\beta>\max(\lambda,\xi)$ 的尾部，仍是驻集：给任意 club 先与这个 club 尾段相交。对每个这样的 $\beta$，唯一存在 $i<\lambda$ 使 $e_\beta(i)=\xi$，记作 $f_\xi(\beta)$。因 $i<\lambda<\beta$，这是压低函数，于是有一个 $i_\xi<\lambda$ 使
$$
S_\xi=\{\beta\in S:\beta>\max(\lambda,\xi),\ e_\beta(i_\xi)=\xi\}
$$
仍驻。$i_\xi$ 最多有 $\lambda$ 个值，而 $\xi$ 有 $\kappa=\lambda^+$ 个，故有一个固定值 $i_*$ 在 $\kappa$ 多个 $\xi$ 上出现：否则每一类至多 $\lambda$，总数至多 $\lambda\cdot\lambda=\lambda$。取这些 $\xi$ 对应的 $S_\xi$。它们互不相交，因为同一 $\beta$ 时 $e_\beta(i_*)$ 不会同时等于两个不同的 $\xi$。还未被分入的 $S$ 中的点并到其中一个集合即可，仍不影响各集合的驻性。

这里后继基数用于给各 $\beta$ 选同一大小的指标集 $\lambda$；不是从 Fodor 单独就能直接推出一般正则基数的分拆。这个例子说明压低引理可先逐行保证驻性，再借基数比较在同一列中安排互不冲突的许多子集。

## 习题

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 若 $S$ 驻、$C$ 是 club，证明 $S\cap C$ 仍驻。再从中推出 $S$ 的任意尾部仍驻。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 说明为什么 $S_{\omega}^{\omega_2}$ 与 $S_{\omega_1}^{\omega_2}$ 各自驻且互不相交。这排除了「两个驻集的交总是驻」的哪个理由？

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 证明任何驻集上都不能有单射压低函数；再举一个无界但非驻的域，使单射压低函数确实存在。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 假设每个 $S_i$（$i<\kappa$）都非驻。证明 $\{\alpha<\kappa:\exists i<\alpha,\alpha\in S_i\}$ 非驻，但它可以无界。给出一个具体例子。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 令 $S$ 是 $\omega_1$ 中的非零极限序数集。解释如何先把它分成 $\omega_1$ 份驻集，再把它分成任意指定的非零基数 $\nu\le\omega_1$ 份驻集。区分「选了若干互不交子集」和「已经分完原集」。

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
