# 第十章　开关的两个端点与合局的温度

一个开关局面里，左方若先动便能把局面锁到一个较大的数；右方若先动，便能把同一个局面锁到一个较小的数。两个端点的平均数描述整体偏向，端点之间的一半距离描述争夺先手的价值。只知道平均数不能判胜负，也不能把两个开关的先手价值相加：在一个分局抢先以后，另一方可以立刻抢走另一个分局。本章把这两件事分别落实为递归比较、选项支配和两个开关的精确算例。

## 10.1 开关不是夹在两端的数

沿用第四章有限非公平正常规则和比较符号 $\ge,\le,\equiv$，以及第五章的二进有理数标准局面 $\mathbf q$。对二进有理数 $a\ge b$，称 $G=\{\mathbf a\mid\mathbf b\}$ 为一个**开关**，记
$$
S(m,t)=\{\mathbf{m+t}\mid\mathbf{m-t}\},\quad
m=\tfrac12(a+b),\quad t=\tfrac12(a-b)\ge0 .
$$
$m$ 称中心，$t$ 称温度。$t=0$ 时仍是一个合法开关，左右各有一条动作，不能直接替换成 $\mathbf m$。若原来的 $a<b$，则第五章的最简单数原则适用，本章不将那种局面称作开关。

**命题 10.1（开关与数的比较）。** 对任意标准数 $\mathbf q$，若 $G=\{\mathbf a\mid\mathbf b\}$ 且 $a\ge b$，则
$$
G\ge\mathbf q\quad\Longleftrightarrow\quad q<b,\qquad
G\le\mathbf q\quad\Longleftrightarrow\quad q>a.
\tag{10.1}
$$
特别地，在闭区间 $[b,a]$ 中的所有数与 $G$ 都不可比。

**证明。** 若 $q\ge b$，$G$ 的右方选项 $\mathbf b$ 满足 $\mathbf b\le\mathbf q$，按递归比较判据 4.8 排除 $G\ge\mathbf q$。若 $q<b$，这个右方选项不会阻止比较。对 $\mathbf q$ 的任一左方选项 $\mathbf{q'}$，都有 $q'<q<b\le a$；而 $G$ 有左方选项 $\mathbf a\ge\mathbf{q'}$，故同一判据排除 $G\le\mathbf{q'}$。所以 $G\ge\mathbf q$。对 $-G=\{\mathbf{-b}\mid\mathbf{-a}\}$ 用第一式，再按第四章取负反序，得第二式。端点处的否决来自允许恰好走到那个等值数，故公式用的是严格不等号。

**命题 10.2（两个开关的比较与数值平移）。** 若 $G=\{\mathbf a\mid\mathbf b\}$、$H=\{\mathbf c\mid\mathbf d\}$ 是开关，则
$$
G\ge H\quad\Longleftrightarrow\quad a\ge c\text{ 且 }b\ge d .
\tag{10.2}
$$
对二进数 $u$，$G+\mathbf u\equiv\{\mathbf{a+u}\mid\mathbf{b+u}\}$。特别地，写 $T_t=S(0,t)$，则 $S(m,t)\equiv\mathbf m+T_t$，且 $T_t=-T_t$、$T_t+T_t\equiv0$。

**证明。** 判据 4.8 中，右方可用 $\mathbf b\le H$ 否决 $G\ge H$，按 (10.1) 这恰在 $b<d$ 时成立；另一项否决条件 $G\le\mathbf c$ 恰在 $c>a$ 时成立。于是双端点的坐标比较给出 (10.2)。

在 $G+\mathbf u$ 中，若动开关，左、右选项分别等值于 $\mathbf{a+u}$、$\mathbf{b+u}$。若左方改动数值分局，得到 $G+\mathbf{u'}$，其中 $u'<u$。由于 $a+u-u'>a$，(10.1) 给 $G\le\mathbf{a+u-u'}$；两边加 $\mathbf{u'}$，知这个左方选项被 $\mathbf{a+u}$ 支配。类似地，若右方在数值分局动到 $u''>u$，则 $b+u-u''<b$，所以 $G+\mathbf{u''}\ge\mathbf{b+u}$，也被动开关的右方选项支配。用第六章删除被支配选项的规则，得到所需平移公式。对中心为零的开关，取负后选项完全一样，故其和自己相加等值于零（引理 4.4）。

## 10.2 两个开关：先抢较热的那一个

**命题 10.3（较热动作具有支配关系）。** 若 $t\ge s\ge0$，在 $T_t+T_s$ 中，左方在 $T_t$ 的动作不劣于在 $T_s$ 的动作；右方同理。此比较在再加任何搭配后仍成立。

**证明。** 左方的两种后继分别是 $\mathbf t+T_s$ 和 $\mathbf s+T_t$。由命题 10.2，左端点同为 $t+s$，右端点分别为 $t-s$ 和 $s-t$。既然 $t\ge s$，(10.2) 给
$$
\mathbf t+T_s\ \ge\ \mathbf s+T_t .
$$
右方的两种后继是它们的负局面，顺序反过来，故右方也偏好较热开关。平移保持比较，所以在其他分局上加同样的搭配不会改变这个支配结论。若两个开关带各自的中心，通过平移公式先把中心都抽出，再加到两种后继即可。

**定理 10.4（两个不同温度的比较区间）。** 设 $t>s\ge0$，记 $\Delta=t-s$。对 $G=T_t+T_s$，
$$
G\ge\mathbf q\quad\Longleftrightarrow\quad q\le-\Delta,\qquad
G\le\mathbf q\quad\Longleftrightarrow\quad q\ge\Delta .
\tag{10.3}
$$
与单个开关不同，这里两个阈值本身可比。若 $t=s$，则两个局面抵消，$G\equiv0$。

**证明。** 由命题 10.3 删去受支配的动作，只留左方选项 $P=\mathbf t+T_s$ 和右方选项 $Q=\mathbf{-t}+T_s$。$Q$ 的两端是 $-t+s=-\Delta$ 和 $-t-s$，故按 (10.1)，$Q\le\mathbf q$ 当且仅当 $q>-\Delta$。这个不等式一成立就排除 $G\ge\mathbf q$。若 $q\le-\Delta$，只需再检查 $\mathbf q$ 的每个左方选项 $\mathbf{q'}$：因 $q'<q\le-\Delta<\Delta$，而 $P$ 的右端点为 $\Delta$，所以 $P\ge\mathbf{q'}$。因此 $G$ 有左方选项否决 $G\le\mathbf{q'}$，得到第一式。$G$ 等值于 $-G$，取负给第二式。$t=s$ 的情形由命题 10.2 已知。

**例 10.5。** 对 $S(1,2)+S(-1,1/2)$，两个中心相消，$\Delta=3/2$。故该和自身仍是先手胜；再加 $\mathbf{3/2}$，它严格大于零，左方无论先后手都赢；再加 $\mathbf{-3/2}$，右方无论先后手都赢。作为对比，中心为零、温度同为 $3/2$ 的单开关在加 $\mathbf{3/2}$ 后仍先手胜。于是只记「不确定区间有多宽」没有把端点的胜负一起记下来。开关与温度的经典背景见 [Berlekamp、Conway 与 Guy 的教材第一卷](https://www.routledge.com/Winning-Ways-for-Your-Mathematical-Plays-Volume-1/Berlekamp-Conway-Guy/p/book/9781568811307)。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对 $G=\{\mathbf{7/4}\mid\mathbf{-1/4}\}$，求中心与温度，并分别判定它与 $\mathbf{-1/2},\mathbf{-1/4},\mathbf0,\mathbf{7/4},\mathbf2$ 的比较。说出两端点处是哪一个选项迫使比较失败。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 取 $G=\{\mathbf3\mid\mathbf{-1}\}$、$H=\{\mathbf2\mid\mathbf0\}$。它们能否比较？对哪些二进数 $c$ 有 $H+\mathbf c\ge G$？在边界值处，两个局面是否等值？

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 证明两个温度相同的开关之和等值于中心的和。用此计算 $\{\mathbf5\mid\mathbf1\}+\{\mathbf0\mid\mathbf{-4}\}$ 的等值类与胜负。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 令 $X=\mathbf c+T_3+T_1$。分别对 $c=-5/2,-2,-1,0,2,5/2$ 判定正常规则的四类胜负，并同 $\mathbf c+T_2$ 作端点处的比较。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 比较 $A=\{\mathbf0\mid\mathbf{1/4}\}$、$B=\{\mathbf{1/4}\mid\mathbf{1/4}\}$、$C=\{\mathbf{1/4}\mid\mathbf0\}$。哪个等值于标准数？哪个等值于一个标准数加上 $*$？求各自和 $\mathbf{-1/8}$ 相加的结果，说明只看平均值哪里会出错。

</div>
