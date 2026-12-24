# 第二十四章　怎样让一整棵 Haar 树只留下少数值得看的区间

二进鞅变换会给每个 Haar 系数换一个符号，本身在平方范数上不会放大。要同时看懂它怎样对待权重或另一测试函数，直接把全树的各尺度累加却不合适：同样一小块质量可能在许多祖先区间上一再被数到。此时应同时看输入与测试函数，找到两者任一个平均值猛涨的地方，只在那些区间继续递归。剩下的尺度由一次平方范数控制；最终保留下来的区间各自还有大块互不重叠的空间，可以用来吸收权重。

## 24.1 局部鞅变换与稀疏形式

在固定二进区间 $Q_0$ 中取二进子区间族 $\mathscr D(Q_0)$，设
$$
 h_I=|I|^{-1/2}(\mathbf 1_{I_l}-\mathbf 1_{I_r}),\qquad
 \langle |f|\rangle_I=\frac1{|I|}\int_I|f|.
$$
这里 $I_l,I_r$ 是等长左右子区间。取只在有限多个二进区间上非零的 $\epsilon_I$，且 $|\epsilon_I|\le1$；对 $f,g\in L^1(Q_0)$，局部双线性配对为
$$
 \Lambda_Q(f,g)=
  \sum_{I\in\mathscr D(Q)}\epsilon_I
                   \langle f,h_I\rangle\,\overline{\langle g,h_I\rangle}.
 \tag{24.1}
$$
复情形内积对第一变量线性。有限支撑使这个式子的每项都能直接积分。

称区间族 $\mathcal S$ 为 $\eta$-稀疏，若可给每个 $I\in\mathcal S$ 指定可测 $E_I\subset I$，使 $|E_I|\ge\eta |I|$ 且各 $E_I$ 两两不交。它对应的非负形式为
$$
        \mathcal A_{\mathcal S}(f,g)
            =\sum_{I\in\mathcal S}|I|\langle |f|\rangle_I \langle |g|\rangle_I .
 \tag{24.2}
$$
全体 $I$ 不必不交，实际保留的是每个区间内没有交给下一代的那部分地方。

## 24.2 同时停止两个平均值

**定理 24.1（鞅变换的双线性稀疏支配）。** 对上面的 $f,g,\epsilon$，存在有限的 $1/2$-稀疏二进族 $\mathcal S\subset\mathscr D(Q_0)$，满足
$$
                |\Lambda_{Q_0}(f,g)|
                      \le 8\,\mathcal A_{\mathcal S}(f,g).
 \tag{24.3}
$$

**证明。** 在一个当前区间 $Q$ 内记 $a=\langle|f|\rangle_Q$、$b=\langle|g|\rangle_Q$；若其一为零，则配对为零，可直接停止。取所有极大的真二进子区间 $P\subsetneq Q$，使
$$
          \langle|f|\rangle_P>4a\quad\text{或}\quad
          \langle|g|\rangle_P>4b .
$$
它们两两不交，对分别由 $f$、$g$ 触发的区间用质量估计，合并得到 $\sum_P|P|\le |Q|/4+|Q|/4=|Q|/2$。每个极大 $P$ 的父区间在 $Q$ 内且没有越过任一阈值（若恰是 $Q$ 也成立）。因父子长度比为二，故在每个 $P$ 上同时有 $\langle|f|\rangle_P\le8a$、$\langle|g|\rangle_P\le8b$，而不是只对触发停止的那个函数有界。

令 $f^Q$ 在 $Q\setminus\bigcup P$ 上还是 $f$，在每个 $P$ 上改为 $f$ 的有符号平均；定义 $g^Q$ 类似。在剩余点，所有包含它的子区间都未过阈值，由二进微分知 $|f|\le4a,|g|\le4b$ 几乎处处。因此 $\|f^Q\|_\infty\le8a$，且 $\int_Q |f^Q|\le\int_Q |f|=a|Q|$，得到 $\|f^Q\|_2^2\le8a^2|Q|$；对 $g^Q$ 同理。

若 $I$ 没有被某个坏区间 $P$ 包含，它与各 $P$ 或不交，或严格包含 $P$。后一情形 $h_I$ 在 $P$ 上为常数，所以将 $f$ 在 $P$ 上换成它的平均不改变这项 Haar 系数；对 $g$ 同样。若 $I\subset P$，改后的函数在 $I$ 上恒定，Haar 系数为零。由此有精确拆分
$$
 \Lambda_Q(f,g)=\Lambda_Q(f^Q,g^Q)+\sum_P\Lambda_P(f,g).
 \tag{24.4}
$$
用 Haar 正交性和 Cauchy–Schwarz 估计首项，绝对值至多 $\|f^Q\|_2\|g^Q\|_2\le8|Q|ab$。

从 $Q_0$ 开始重复这一过程，只保留含有非零乘子索引的坏区间作为下一代。乘子索引有限，故有效递归在有限深度终止。每个保留区间 $Q$ 取 $E_Q$ 为 $Q$ 除去其保留孩子后的部分，其测度至少 $|Q|/2$；不同节点的这些剩余部分两两不交。迭代 (24.4) 并对各项取绝对值，即得 (24.3)。$\square$

切掉坏区间的关键，不是坏区间本身很小，而是大尺度 Haar 函数在其每个严格子块上是常量。因此可以替换坏区间上的详细数据，却保持所有未递归的大尺度读数；真正的细节只在下一层继续处理。

## 24.3 和直接平方估计相比，多保留了什么

若 $f,g$ 都平方可积，直接正交便有 $|\Lambda|\le\|f\|_2\|g\|_2$。稀疏形式仍然有同量级的平方界，但它多保留了两份信息：每个局部平均分别属于哪个区间，以及哪个大集合已经被留给这一尺度。下一章会将两个平均换为关于互逆权的平均，再利用剩余集合的不交性把各尺度加起来。这里不需要预先假定 $f,g$ 平方可积；只有经过停止、把局部尖点换成平均值后，用到的函数才进入平方空间。

关于更一般的稀疏支配原理，可参看 [Lerner 等的研究论文](https://u.math.biu.ac.il/~lernera/op-free.pdf)；此章只用了二进 Haar 的局部常值性质。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1** 若 $\mathcal S$ 是 $\eta$-稀疏，证明对任意二进区间 $J$，
$$
                   \sum_{\substack{I\in\mathcal S\\ I\subset J}}|I|
                              \le \eta^{-1}|J|.
$$
说明为什么允许区间 $I$ 重叠而结论仍成立。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2** 令 $f=g=\mathbf1_{Q_l}$，只令 $Q$ 自己的 Haar 乘子为一，其他为零。求 $\Lambda_Q(f,g)$ 与只有 $Q$ 的形式 (24.2)，并说明停止阈值四为何没有删去任何子区间。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3** 若停止阈值分别改为 $A_f\langle|f|\rangle_Q$ 与 $A_g\langle|g|\rangle_Q$，其中 $A_f,A_g>1$ 且 $A_f^{-1}+A_g^{-1}<1$，求证明给出的稀疏比例以及局部配对的常数。若固定比例，怎样分配两个阈值使这份常数最小？

</div>

<div data-mb-exercise="ch24-ex04">

**24.4** 固定真二进子区间 $P\subsetneq Q$。证明把 $f$ 在 $P$ 上改为它的平均，会保留所有未包含在 $P$ 中的 $I\in\mathscr D(Q)$ 上的 Haar 系数；并说明对于 $I=P$，为什么一般不会保留。给出一个明确例子。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5** 能否找到一份事先固定的有限二进族 $\mathcal S\subset\mathscr D(Q_0)$ 与固定 $C$，对所有有限 Haar 乘子和所有 $f,g$ 都有 $|\Lambda_{Q_0}(f,g)|\le C\mathcal A_{\mathcal S}(f,g)$？提示：测试一个远小于 $\mathcal S$ 全部区间的 Haar 函数，并只保留它对应的那个乘子。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
