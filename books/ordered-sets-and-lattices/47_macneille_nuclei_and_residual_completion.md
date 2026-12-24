# 第四十七章　先补全上下界，再乘起来，什么时候仍然算得对

双界切割知道一个下集的所有上界，因此补好以后不会改变旧偏序原先的确界。但它向下集里添了新点：如果先给两个因子各添一些点，再把它们相乘，会不会比“先乘、最后添点”跑得更远？剩余运算给出了一种逐侧控制新点的方法，也指出缺少它时哪里可能失手。下文会给两种乘法不同记号，因为即使闭包相容，两个闭对象的普通乘积也未必已经闭。

## 47.1 与乘法相容的闭包

沿用[第四十六章](46_downset_quantales_and_ordered_multiplication.md)。设 $Q$ 为有单位 quantale，闭包算子 $j:Q\to Q$ 单调、扩张、幂等。若
$$
 j(a)j(b)\le j(ab)\qquad (a,b\in Q),
 \tag{47.1}
$$
称 $j$ 为乘法核。它不要求两个已闭对象直接相乘后仍闭。记 $Q_j=\{a:j(a)=a\}$，拟在其中定义
$$
 a\odot b=j(ab),\qquad \mathbf 1_j=j(1),\qquad
 \bigvee\nolimits_j a_i=j\!\left(\bigvee_i a_i\right).
 \tag{47.2}
$$

**命题 47.1。** (47.2) 使 $Q_j$ 成为有单位 quantale。若目标 $c\in Q_j$，原 quantale 中的左右剩余 $a\backslash c$、$c/a$ 已经闭，因而对 $a,c\in Q_j$ 不需重算剩余。

**证明。** 扩张性与 (47.1) 夹出
$$
 j(j(a)b)=j(ab)=j(aj(b)).
 \tag{47.3}
$$
以左式为例，$ab\le j(a)b$ 给一个方向；而 $j(a)b\le j(a)j(b)\le j(ab)$，对两侧取闭包给反向。由 (47.3)，双重乘积的最后一步等于 $j((ab)c)=j(a(bc))$，故结合；单位也用 (47.3) 去掉内层的 $j$。已闭族的交在原格逐项求，而 (47.2) 的并正是含全部 $a_i$ 的最小闭上界。对任意一族 $x_i$ 还恒有 $j(\bigvee_i x_i)=j(\bigvee_i j(x_i))$：闭的共同上界对这两族是同一批。利用这条等式、(47.3) 及原乘法的保并性，
$$
 a\odot\bigvee\nolimits_j b_i
   =j\!\left(a\bigvee_i b_i\right)
   =j\!\left(\bigvee_i ab_i\right)
   =\bigvee\nolimits_j(a\odot b_i),
$$
对左变量亦然。这也覆盖空并。

任意 quantale 中，$a\backslash c$ 可取满足 $ax\le c$ 的所有 $x$ 的并，因为左乘保并使这个并仍满足约束。若 $c$ 已闭，令 $r=a\backslash c$。由 (47.1)，$a\,j(r)\le j(a)j(r)\le j(ar)\le c$，于是 $j(r)\le r$，即 $r$ 闭。右余量同理。在 $Q_j$ 内，$j(ab)\le c$ 当且仅当 $ab\le c$，所以余量等价式在闭对象间保持。$\square$

## 47.2 MacNeille 闭包如何从两侧守住同一个上界

回顾[第十六章](16_dedekind_macneille_completion_and_density.md)，在下集上定义双界闭包 $\gamma(D)=D^{u\ell}=\bigcap_{u\in D^u}\downarrow u$。若 $D$ 无上界则取空交 $P$；闭对象就是 $\operatorname{DM}(P)$ 的切割。

**定理 47.2。** 若 $P$ 是有剩余的有序幺半群，则 $\gamma$ 是 $\mathcal D(P)$ 的乘法核。故 MacNeille 完备化可取乘法 $D\odot E=\gamma(D*E)$，并且保持原来的旧确界、乘法、单位以及两个剩余。

**证明。** 固定 $D,E$ 和任一 $u\in(D*E)^u$。要证 $\gamma(D)*\gamma(E)\subseteq\gamma(D*E)$，取任意固定的 $a\in\gamma(D),b\in\gamma(E)$，检验 $ab\le u$ 即可。对于每个固定的 $e\in E$，由 $de\le u$ 对所有 $d\in D$ 成立，得 $u/e$ 是 $D$ 的上界。于是 $a\le u/e$，即 $ae\le u$。现在让 $e$ 在 $E$ 中变动，得到 $a\backslash u$ 是 $E$ 的上界，所以 $b\le a\backslash u$，即 $ab\le u$。这样 $ab$ 压在每个 $u\in(D*E)^u$ 以下，也包括没有任何上界而无需检验的情形。取生成点的下闭，给出 (47.1)。

由命题 47.1 得到完备乘法与剩余。在主下集上，(46.1) 的乘积仍是主下集，已经闭；单位也是主下集。两种剩余在第四十六章已算成原剩余的主下集，而闭目标下不需重新取闭包。原有任意确界的保持是第十六章的双界闭包性质。$\square$

这两个余量分别承担不同任务：先对固定的右因子 $e$ 用 $u/e$ 控制所有左因子，才可以对固定的左因子 $a$ 用 $a\backslash u$ 控制所有右因子。若两边合成一个不分次序的“商”，在非交换情形中推导就失去依据。

## 47.3 单调乘法为什么还不够

设 $P=[0,1]$ 为实数链，定义 $ab=\min\{a,b\}$ 若 $\max\{a,b\}=1$，否则为 $0$。它有单位 $1$，单调，且结合：三个因子都为 $1$ 时乘积为 $1$，恰有一个小于 $1$ 时乘积为那个数，有至少两个小于 $1$ 时为 $0$，与括号无关。可是对固定 $0<a<1$，条件 $ax\le0$ 恰在 $x<1$ 时成立，没有最大的可行 $x$，所以这个乘法没有相应剩余。

取 $D=[0,1)$ 与 $E=\downarrow a$。它们的下集乘积只有 $\{0\}$，已闭；但 $\gamma(D)=P$，且 $\gamma(E)=E$。此时 $\gamma(D)*\gamma(E)$ 含 $1a=a>0$，不包含于 $\gamma(D*E)$。所以即使旧乘法已经结合、交换、单调，双界闭包也不是自动相容的乘法核。

## 习题

<div data-mb-exercise="ch47-ex01">

**47.1** 在有限链 $P=\{0,1,2,3,4\}$ 上令 $ab=\max\{0,a+b-4\}$。验证其为有剩余的有序幺半群，计算 $\downarrow2\odot\downarrow3$ 与 $(\downarrow2)\backslash(\downarrow1)$。下集格中什么对象在 MacNeille 补全后消失了？

</div>

<div data-mb-exercise="ch47-ex02">

**47.2** 在集合 $S$ 的幂集格上以交作乘法。对固定子集 $C\subseteq S$，令 $j(A)=A\cup C$。验证它是乘法核，并在闭对象之间写出并、乘法、最小元、单位及余量。若 $C$ 非空，底元怎样改变，何时才与单位重合？

</div>

<div data-mb-exercise="ch47-ex03">

**47.3** 在 §47.3 的实数链反例中，先求下集余量 $E\backslash\{0\}$，其中 $E=\downarrow a$、$0<a<1$。再说明若在切割格内仍试图保留旧乘法，它为何不能拥有该余量，对照命题 47.1 的结论。

</div>

<div data-mb-exercise="ch47-ex04">

**47.4** 证明在 $\mathcal D(P)$ 的所有固定每个主下集的闭包中，MacNeille 闭包逐点最大。若 $P$ 已有剩余，这能否说明每一个这样的闭包也是乘法核？请区分“最大闭包的性质”与“被它逐点界住”的作用。

</div>

<div data-mb-exercise="ch47-ex05">

**47.5** 令 $P=\mathbb Q\cap[0,1]$，用通常序和最小值乘法。把切割格具体识别为实区间 $[0,1]$，再求完成后的乘法与左余量。解释切割端点可以是无理数，而公式仍与有理端点的计算相容。

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
