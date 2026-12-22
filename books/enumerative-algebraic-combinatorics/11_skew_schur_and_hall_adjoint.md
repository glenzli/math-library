# 第十一章　斜 Schur 函数与乘法的伴随

要找 $s_{(2,1)}^2$ 里 $s_{(3,2,1)}$ 的系数，不必先展开整个乘积。从 $(3,2,1)$ 里挖掉 $(2,1)$，只剩三个互不在同行同列的格子。三格各自填一个字母，权和是 $h_1^3$。本章证明为什么这次挖图形能把所求的系数转移到 $h_1^3$ 上，再将同一方法用来证明斜 Cauchy 恒等式。

前置：[第四章](04_young_tableaux_and_jacobi_trudi.md)的斜杨表、[第五章](05_schur_basis_and_pieri_rule.md)的 Schur 基和 Pieri 规则，以及[第六章](06_cauchy_identity_and_hall_pairing.md)的 Cauchy 核与 Hall 内积。$X,Y,Z$ 等表示相互独立的字母表（变量组），$X\sqcup Y$ 表示它们拼接成的一组变量。每次都按固定的齐次次数比较式子，必要时取足够多的变量读出稳定 Schur 系数。

## 11.1　先截出小字母，再填剩下的斜图形

设 $\eta\subseteq\lambda$，并约定 $s_{\lambda/\eta}=0$ 当 $\eta\nsubseteq\lambda$，$s_{\eta/\eta}=1$。由第四章的填表定义，放入一个新变量再令其为零不会改变旧的权和，所以每个 $s_{\lambda/\eta}$ 也给出稳定对称函数。

**定理 11.1（分字母表）。** 对两个互不重叠的字母表，
$$
s_{\lambda/\eta}(X\sqcup Y)=
\sum_{\eta\subseteq\mu\subseteq\lambda}
s_{\mu/\eta}(X)\,s_{\lambda/\mu}(Y).
\tag{11.1}
$$

**证明。** 在填表时，规定 $X$ 中的字母全部排在 $Y$ 中的字母之前。一个填了 $X$ 字母的格子，其左侧和上方仍在 $\lambda/\eta$ 内的格子也必须填 $X$。因此这些格子加上原来挖掉的 $\eta$，形成一个向左、向上封闭的图形，恰是某个划分 $\mu$ 的杨图。把表分开得到一张形状 $\mu/\eta$ 的 $X$ 表和一张形状 $\lambda/\mu$ 的 $Y$ 表。

反过来，合并这两张表时，同一行跨越边界总是先 $X$ 后 $Y$；同一列跨越边界总是 $X$ 在上，$Y$ 在下。因此边界上的行弱增和列严格增均自动满足，各自内部的条件也没有改变。分割、合并相互逆，且原权等于两表权的积。求和即得 (11.1)。

当 $Y=(z)$ 只有一个字母，斜图形里若有一列超过一格就填不下；若每列至多一格，恰有全填 $z$ 的一种方法。也就是说，只有横条 $\lambda/\mu$ 会给出 $s_{\lambda/\mu}(z)=z^{|\lambda|-|\mu|}$，其余为零。横条的条件可以逐行写成
$$
\lambda_1\ge\mu_1\ge\lambda_2\ge\mu_2\ge\lambda_3\ge\cdots.
\tag{11.2}
$$
其中 $\mu_i\le\lambda_i$ 表示包含；若 $\mu_i<\lambda_{i+1}$，则第 $i,i+1$ 行在第 $\mu_i+1$ 列都有斜格。反过来，若两个相邻行有共同列 $j$，就有 $\mu_i<j\le\lambda_{i+1}$。一列的斜格连续，所以排除相邻两行同列的情况已经足够。于是增加一个字母的过程可写成逐次添加横条的递推；书上其他地方若把字母表拆成三组，只需再用一次 (11.1)。

## 11.2　一边相乘，另一边挖掉一块

把稳定 Schur 乘法系数记作
$$
s_\mu s_\nu=\sum_\lambda c^\lambda_{\mu,\nu}s_\lambda.
$$
由于乘积齐次，$c^\lambda_{\mu,\nu}$ 在 $|\lambda|\ne|\mu|+|\nu|$ 时为零。第五章的整系数基定理已经保证这些数是整数。以下要认出同一个数如何出现在一个斜图形里。

**定理 11.2（斜函数读出乘法系数）。** 对任意划分 $\lambda,\mu,\nu$，
$$
c^\lambda_{\mu,\nu}
=\langle s_\lambda,s_\mu s_\nu\rangle
=\langle s_{\lambda/\mu},s_\nu\rangle,\qquad
s_{\lambda/\mu}=\sum_\nu c^\lambda_{\mu,\nu}s_\nu.
\tag{11.3}
$$
也就是说，乘以 $s_\mu$ 的算子在 Hall 内积下的伴随，把 $s_\lambda$ 送到 $s_{\lambda/\mu}$。

**证明。** 写 $K(X,Z)=\prod_{x\in X,z\in Z}(1-xz)^{-1}$，看同一个式子
$$
K(X\sqcup Y,Z)=K(X,Z)K(Y,Z).
$$
在左边先用普通 Cauchy 恒等式，再在 $s_\lambda(X\sqcup Y)$ 上用 (11.1)，得到
$$
\sum_{\lambda,\mu}s_\mu(X)s_{\lambda/\mu}(Y)s_\lambda(Z).
$$
在右边分别用两次普通 Cauchy 恒等式，得到
$$
\sum_{\mu,\nu}s_\mu(X)s_\nu(Y)\bigl(s_\mu(Z)s_\nu(Z)\bigr).
$$
现在读取 $s_\mu(X)s_\nu(Y)s_\lambda(Z)$ 的系数。三组变量独立，每个所需次数取足够多变量即可用 Schur 基唯一读取；每个齐次分量只涉及有限的划分。左边读出 $s_{\lambda/\mu}$ 的 $s_\nu$ 系数，右边读出 $c^\lambda_{\mu,\nu}$，所以二者相等。Hall 内积让各个 Schur 基向量的坐标可直接读取，故 (11.3) 的两个内积都等于同一系数。线性扩展即得伴随描述。

**例题 11.3（看到一个系数等于二）。** $(3,2,1)/(2,1)$ 的格子恰为 $(1,3),(2,2),(3,1)$。没有任何同行同列约束，所以 $s_{(3,2,1)/(2,1)}=h_1^3$。Pieri 规则给出
$$
h_1^2=s_{(2)}+s_{(1,1)},\qquad
h_1^3=s_{(3)}+2s_{(2,1)}+s_{(1,1,1)} .
$$
因此 $c^{(3,2,1)}_{(2,1),(2,1)}=2$。这里的两份 $s_{(2,1)}$ 分别来自中间图形 $(2)$ 与 $(1,1)$。一般的 $c^\lambda_{\mu,\nu}$ 称为 Littlewood–Richardson 系数；(11.3) 提供一种读法，但没有给出一般情形的正计数规则。小图形可以先用斜 Jacobi–Trudi 行列式，再用已经掌握的 Pieri 规则计算。

交换两个乘数不改变乘积，故 $c^\lambda_{\mu,\nu}=c^\lambda_{\nu,\mu}$。结合斜函数在不包含时为零，也可立即看出只有 $\mu\subseteq\lambda$ 且 $\nu\subseteq\lambda$ 才可能有非零系数。两边都包含只是一道筛选条件，不保证系数非零。

## 11.3　斜 Cauchy：两个挖去的形状仍保留在式子里

**定理 11.4（斜 Cauchy 恒等式）。** 固定划分 $\mu,\nu$，则
$$
\sum_\lambda s_{\lambda/\mu}(X)s_{\lambda/\nu}(Y)
=
K(X,Y)\sum_\kappa s_{\nu/\kappa}(X)s_{\mu/\kappa}(Y).
\tag{11.4}
$$
右边只需对同时包含在 $\mu,\nu$ 内的 $\kappa$ 求和；左边虽有无限多个形状，每个给定双次数却只牵涉有限多项。

**证明。** 引入额外字母表 $U,V$，从 $K(U\sqcup X,V\sqcup Y)$ 中读取 $s_\mu(U)s_\nu(V)$ 的系数。先把核展开为 $\sum_\lambda s_\lambda(U\sqcup X)s_\lambda(V\sqcup Y)$，再对这两个因子分别使用 (11.1)。于是读到左边。

另一个方法是把同一个核拆成 $K(X,Y)K(X,V)K(U,Y)K(U,V)$，第一项不含 $U,V$。在后三项中逐项使用普通 Cauchy 恒等式，得到
$$
K(X,Y)\sum_{\alpha,\beta,\kappa}
s_\alpha(X)s_\beta(Y)
\bigl(s_\beta(U)s_\kappa(U)\bigr)
\bigl(s_\alpha(V)s_\kappa(V)\bigr).
$$
取 $U,V$ 的指定系数，等于乘上 $c^\mu_{\beta,\kappa}c^\nu_{\alpha,\kappa}$。固定 $\kappa$，分别对 $\alpha,\beta$ 求和，再由 (11.3) 将两组系数合为 $s_{\nu/\kappa}(X)$、$s_{\mu/\kappa}(Y)$，即得右边。$\mu=\nu=\varnothing$ 时，右边只有 $\kappa=\varnothing$，还原为通常的 Cauchy 恒等式。斜恒等式在把不同形状作为边界的计数里很有用，例如 [Borodin–Rains 论文第 2 节](https://arxiv.org/pdf/math-ph/0409059#page=10)用它逐段求和。

观察 (11.4) 的变量：左边 $X$ 贴着 $\lambda/\mu$，右边却贴着 $\nu/\kappa$。这是普通 Cauchy 核的交叉项 $K(X,V)$ 造成的，不是记号交换。检验这个方向的一个简便方法是看两边的次数差：左边的 $X$ 次数减 $Y$ 次数恒为 $|\nu|-|\mu|$；右边的核只成对增加次数，亦保留这个差。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 令 $X=(x),Y=(y)$。仅用式 (11.1) 与横条条件求 $s_{(3,2)}(x,y)$，并用填表解释为什么不会出现 $x^4y$。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 从斜 Jacobi–Trudi 行列式求 $s_{(3,2)/(1)}$ 的 Schur 展开。用 (11.3) 解释其中两项，并用给 $s_\nu$ 加一格的 Pieri 规则各复核一次。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 分别求 $s_{(2,2)}s_{(2)}$ 与 $s_{(2,2)}s_{(1,1)}$ 中 $s_{(3,3)}$、$s_{(4,2)}$ 的系数。只比较两个挖去 $(2,2)$ 后的小图形，不展开整个乘积。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 对 $\eta\subseteq\lambda$ 写出分成三个字母表 $X,Y,Z$ 的斜函数公式，并说明先在 $X,Y$ 之间切或先在 $Y,Z$ 之间切为什么给出同一个二重和。利用公式算 $s_{(3,2)/(2)}(x,y,z)$ 中 $xyz$ 的系数，列出每条中间形状链。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 对式 (11.4) 取 $\mu=(1),\nu=(2),X=(x),Y=(y)$。左边列出所有可能的 $\lambda$ 后求和；右边列出 $\kappa$ 求和。核对变量的方向不能换。

</div>
