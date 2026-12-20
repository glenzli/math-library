# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解**　两个式的类型都是 $P\to P$。在 $\Gamma[x:P]$ 中，由定义 1.2 的假设规则，$f$ 有类型 $P\to(P\to P)$，而 $x,a$ 都有类型 $P$。先用消去规则得到 $f\,x:P\to P$，再消去一次得到 $(f\,x)\,x:P$。把这两次消去中的实参都换成 $a$，也得到 $(f\,a)\,a:P$。对各自的体用一次标记为 $x$ 的引入，即得所求类型。

按定义 1.1，第一个引入解除两片 $x$ 叶，留下自由标记 $\{f\}$；第二个式没有 $x$ 叶，引入没有解除任何叶子，留下 $\{f,a\}$。删去 $a:P$ 后，剩下的表在 $\{f\}$ 上未变，由引理 1.6，第一个式仍有原类型。第二个式不能这样做，因为同一引理要求它的自由标记 $a$ 在前提表中。同型的 $x$ 和 $a$ 并不会被一起解除。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解**　在 $\Gamma[x:P]$ 下检查 $M$ 的左支：进入引入的体时，$x$ 的条目被设为 $Q\to P$，所以这片 $x$ 叶有类型 $Q\to P$，左支有类型 $(Q\to P)\to(Q\to P)$。在右支的体内，更新的是 $y$，$x$ 仍有类型 $P$，所以右支有类型 $Q\to P$。由定义 1.2 的消去规则，$\Gamma[x:P]\vdash M:Q\to P$。在 $\Gamma$ 下，$f$ 有类型 $Q\to P$，$y$ 有类型 $Q$，一次消去给出 $\Gamma\vdash N:P$。

左支的 $x$ 已由这一支自己的引入解除，定义 1.5 不进入左支做替换。右支的 $x$ 是自由的，而 $y\in\operatorname{FV}(N)$，所以先把右支的引入标记换成新名 $z$。结果是
$$
M[N/x]=(\lambda x:Q\to P.x)\,(\lambda z:Q.f\,y).
$$
由命题 1.8，它在 $\Gamma$ 下仍有类型 $Q\to P$。如果不改名，右支会变成 $\lambda y:Q.f\,y$。这个右支按定义 1.2 也有类型 $Q\to P$，但它只有自由标记 $f$。正确的右支还要用开放前提 $y:Q$。这里公式相同，类型检查并不能代替对叶子归属的检查。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解**　由 $\Gamma[x:P]\vdash b:Q$ 引入得左支的类型 $P\to Q$；由 $\Gamma[u:P]\vdash u:P$ 引入得 $\lambda u:P.u$ 的类型 $P\to P$。后一式与 $a$ 消去，给出 $T$ 的右支的类型 $P$，再与左支消去即得 $\Gamma\vdash T:Q$。这里各步都用定义 1.2。

按定义 1.9，$T$ 中符合形状的子式只有整个式和右支，因此有且只有以下两种一步选择：
$$
\begin{aligned}
T&\rightsquigarrow b,\\
T&\rightsquigarrow(\lambda x:P.b)\,a\rightsquigarrow b.
\end{aligned}
$$
规约整个式时，$x$ 不在 $b$ 中自由出现，由定义 1.5，替换直接返回 $b$。先规约右支时，则把 $a$ 放入单叶 $u$ 的位置。$b$ 是叶子，没有绕路。由定义 1.1，$\operatorname{FV}(T)=\{a,b\}$，而 $\operatorname{FV}(b)=\{b\}$。在 $\{b:Q\}$ 下，$b$ 由假设规则有类型 $Q$；$T$ 则因缺少自由标记 $a$ 的条目，按引理 1.6 不可能有这一类型。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解**　不能反过来。取原子式 $P$、不同的标记 $a,x$ 和前提表 $\Gamma=\{a:P\}$。按定义 1.5 和定义 1.9，
$$
(\lambda x:P\to P.x)\,a\rightsquigarrow a.
$$
两式的自由标记集合都是 $\{a\}$，右式由假设规则有类型 $P$。如果左式有类型，末规则一定是消去。按定义 1.2，左支的引入注记要求这个消去的右支有类型 $P\to P$。但右支是单叶 $a$，在 $\Gamma$ 下只能由假设规则取得类型 $P$。原子式 $P$ 与蕴涵式 $P\to P$ 不同，故该消去无法成立。这个例子之所以可以写出规约，是因为定义 1.9 本身不要求起点已是有类型的推导。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解**　对 $M$ 的结点数归纳，使用定义 1.1 和定义 1.5。若 $x\notin\operatorname{FV}(M)$，按替换的第一条，结果就是 $M$。以下设 $x\in\operatorname{FV}(M)$。

若 $M$ 是叶子，它必为 $x$，替换结果是 $N$，而 $\operatorname{FV}(M)\setminus\{x\}$ 是空集。若 $M=R\,S$，对两支应用归纳假设。每一支都贡献自己的自由标记去掉 $x$ 后的集合；原来含有自由 $x$ 的支还贡献 $\operatorname{FV}(N)$。至少一支含有自由 $x$，所以取并集，恰得 $(\operatorname{FV}(M)\setminus\{x\})\cup\operatorname{FV}(N)$。

若 $M=\lambda y:C.R$，则 $y\ne x$。以 $\lambda w:C.R'$ 表示定义 1.5 中递归进入体之前的式：不换名时，$w=y$、$R'=R$；换名时，$w=z$、$R'=\pi R$。交换标记不改变叶子与内层引入的配对，只把自由标记一起交换。换名时 $z$ 原先不在 $R$ 中，所以去掉改名后的 $z$，效果与原先去掉 $y$ 相同。两种情形都有
$$
\operatorname{FV}(R')\setminus\{w\}=\operatorname{FV}(M),
\qquad w\notin\operatorname{FV}(N).
$$
因为 $x\in\operatorname{FV}(M)$，也有 $x\in\operatorname{FV}(R')$。对较小的 $R'$ 用归纳假设，再按定义 1.1 计算外层引入的效果：
$$
\begin{aligned}
\operatorname{FV}(M[N/x])
&=\operatorname{FV}(R'[N/x])\setminus\{w\}\\
&=\bigl((\operatorname{FV}(R')\setminus\{x\})
       \cup\operatorname{FV}(N)\bigr)\setminus\{w\}\\
&=(\operatorname{FV}(M)\setminus\{x\})\cup\operatorname{FV}(N).
\end{aligned}
$$
最后一步用到 $w$ 不在 $\operatorname{FV}(N)$ 中，所以外层引入不会减掉这份新带进来的自由标记。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 按定义 2.2，先用三条恒等式和两次蕴涵左规则：
$$
\dfrac{
 Q\Rightarrow Q
 \quad
 \dfrac{P\Rightarrow P\quad R\Rightarrow R}
 {P\to R,P\Rightarrow R}\;(\to\mathrm{L})
}{H,Q,P\Rightarrow R}\;(\to\mathrm{L}).
$$
外层左规则用 $Q\Rightarrow Q$ 供应 $H$ 的第一个输入，并把右支中 $P\to R$ 的位置换成 $H,Q$；原来最后一项 $P$ 留在原处。接下来三步是：
$$
\dfrac{
 \dfrac{
  \dfrac{H,Q,P\Rightarrow R}{H,P,Q\Rightarrow R}\;(\mathrm{E})
 }{S,H,P,Q\Rightarrow R}\;(\mathrm{W})
}{S,H,P\Rightarrow Q\to R}\;(\to\mathrm{R}).
$$
交换的是 $Q$ 和 $P$，弱化在最左边插入 $S$，最后解除的是最右边的 $Q$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 弱化可从 $\Rightarrow P$ 得到 $P\Rightarrow P$。下方的 $P\Rightarrow P$ 由恒等规则可导，上方的 $\Rightarrow P$ 却不可导：恒等规则、蕴涵左规则和三条结构规则的结论左边都非空，而蕴涵右规则的结论右边不是原子。这排除了定义 2.2 中所有可能的末步。

在 $L$ 中，收缩的反方向可以用弱化实现：在 $\Gamma,A,\Delta$ 中紧接原有的 $A$ 插入一项 $A$，便得到所需的序列。

删去弱化后，取 $P\Rightarrow P$ 和 $P,P\Rightarrow P$ 作比较。前者仍由恒等规则可导，后者不可导。更具体地说，对推导高度归纳：若 $P^m\Rightarrow P$ 可导，则 $m=1$。恒等规则给出 $m=1$；两条蕴涵规则都不能作为末步，因为末式中没有箭头。若末步是交换，上方仍是 $P^m\Rightarrow P$，归纳假设给出 $m=1$。若末步是收缩，则 $m\ge 1$，且上方为 $P^{m+1}\Rightarrow P$；归纳假设要求 $m+1=1$，矛盾。故 $m=2$ 的序列不可导，收缩的反方向在这里不成立。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 在 $L$ 中，从例 2.3 的第一小段 $F,P\Rightarrow Q$ 出发，交换得到 $P,F\Rightarrow Q$。两次用定义 2.2 的蕴涵右规则，先取走右端的 $F$，再取走 $P$：
$$
\dfrac{
 \dfrac{P,F\Rightarrow Q}{P\Rightarrow F\to Q}\;(\to\mathrm{R})
}{\Rightarrow P\to(F\to Q)}\;(\to\mathrm{R}).
$$

删去交换后，空前提的目标只能以蕴涵右规则收尾，所以上方必须是 $P\Rightarrow F\to Q$。下面对推导高度归纳，排除所有 $P^m\Rightarrow F\to Q$，其中 $m\ge 0$。恒等规则不能给出这种左右不同的式子，蕴涵左规则也不能用于全是原子的左栏。若末步是弱化或收缩，上方仍是这一类，已由归纳假设排除。若末步是蕴涵右规则，上方必须是 $P^m,F\Rightarrow Q$。这正是命题 2.6 的交换部分所排除的第二类序列中取 $n=1$ 的情形。因此 $P\Rightarrow F\to Q$ 不可导，原目标也不可导。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 只删收缩时，条件是 $n\ge k$。先对 $k$ 归纳构造 $F_k,P^k\Rightarrow Q$。当 $k=0$ 时，这是恒等式 $Q\Rightarrow Q$。归纳步骤用定义 2.2 的蕴涵左规则：
$$
\dfrac{P\Rightarrow P\quad F_k,P^k\Rightarrow Q}
{F_{k+1},P^{k+1}\Rightarrow Q}\;(\to\mathrm{L}).
$$
因此 $n=k$ 时两种系统都可导；若还保留弱化，$n>k$ 时可用弱化在右端逐项补足。

为证只删收缩时的必要性，在引理 2.5 中取 $w(P)=1$、$w(Q)=k$，其余原子取零。对 $0\le i\le k$，由重量递推式归纳得到 $w(F_i)=k-i$，特别是 $w(F_k)=0$。于是目标的左边重量为 $n$，右边为 $k$，所以 $n\ge k$。

同时删去弱化和收缩时，条件是 $n=k$。还需排除 $n>k$，为此改用可以为负的整数值 $v$。令 $v(P)=1$，其余原子取零，递推规定 $v(A\to B)=v(B)-v(A)$，列的值仍按各项求和。按推导高度归纳，每个可导的 $\Gamma\Rightarrow D$ 都满足 $v(\Gamma)=v(D)$：恒等式两边等值，交换不改总值；蕴涵右规则把 $v(\Gamma)+v(A)=v(B)$ 改写成 $v(\Gamma)=v(A\to B)$；蕴涵左规则用 $v(A\to B)+v(\Sigma)$ 替换右支中的 $v(B)$，而左支等式 $v(\Sigma)=v(A)$ 保证替换前后等值。这已检查全部保留的规则。现在 $v(F_k)=-k$，目标必须满足 $-k+n=v(Q)=0$。这些构造和等式同样适用于空的 $P^n$，以及 $F_0=Q$ 的情形。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。**

1. 写 $\Pi=(A_1,\ldots,A_n)$。若 $n=0$，起点和目标相同，不用加任何规则。否则，用定义 2.2 的相邻交换，把第二段的 $A_1$ 向左移过第一段的 $A_2,\ldots,A_n$，直到它紧跟第一段的 $A_1$，然后收缩。此时已保留一个 $A_1$，后面是两份相邻的尾列 $(A_2,\ldots,A_n)$。依次对 $A_2,\ldots,A_n$ 做同样的操作，就只剩一份 $\Pi$，而 $\Gamma,\Delta$ 从未移动。即使某几项公式相同，这个过程也能按位置进行。
2. 第一次切指定右支中标出的第一个 $A$，第二次切指定还未替换的那个 $A$：
   $$
   \dfrac{\Pi\Rightarrow A\quad\Gamma,A,A,\Delta\Rightarrow D}
   {\Gamma,\Pi,A,\Delta\Rightarrow D}\;(\mathrm{Cut})
   \qquad
   \dfrac{\Pi\Rightarrow A\quad\Gamma,\Pi,A,\Delta\Rightarrow D}
   {\Gamma,\Pi,\Pi,\Delta\Rightarrow D}\;(\mathrm{Cut}).
   $$
   两次都用同一份 $\Pi\Rightarrow A$ 的推导，各接入一份副本。第二次切的不是 $\Pi$ 里可能同样写作 $A$ 的位置。最后用第 1 问得到 $\Gamma,\Pi,\Delta\Rightarrow D$，这与先收缩再切的结论相同。这里展示的是怎样移动这一次切，而不是怎样消掉所有切。

</div>
