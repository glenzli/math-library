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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解答。** 下面每个双箭头都表示两边的序列有无切推导这件事等价。对第一种括号写法，命题 3.5 先拆最外层，再拆 $B\land C$：
$$
\Gamma,A\land(B\land C),\Delta\Rightarrow F
\quad\Longleftrightarrow\quad
\Gamma,A,B\land C,\Delta\Rightarrow F
\quad\Longleftrightarrow\quad
\Gamma,A,B,C,\Delta\Rightarrow F.
$$
对另一种写法，先拆最外层，再拆 $A\land B$：
$$
\Gamma,(A\land B)\land C,\Delta\Rightarrow F
\quad\Longleftrightarrow\quad
\Gamma,A\land B,C,\Delta\Rightarrow F
\quad\Longleftrightarrow\quad
\Gamma,A,B,C,\Delta\Rightarrow F.
$$
例如要从第一种改成第二种，就沿第一行向右，再沿第二行向左；向左的两次合并分别使用 $\land L$。每一步都只作用在指定位置，不要求三个分量或表中其他公式互不相同。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解答。** 两个规则都能实现。第一个先在指定的 $A$ 后弱化插入 $B$，第二个先在指定的 $B$ 前弱化插入 $A$。两种做法都得到 $\Gamma,A,B,\Delta\Rightarrow F$，随后使用 $\land L$。

两个规则都不可逆。取互异原子 $P,Q$，令 $A=P$、$B=Q$，两侧表均为空。对第一个规则取 $F=Q$。结论 $P\land Q\Rightarrow Q$ 有例 3.3 中的推导，逆向却要求 $P\Rightarrow Q$。对第二个规则取 $F=P$。结论 $P\land Q\Rightarrow P$ 同样有推导，逆向却要求 $Q\Rightarrow P$。按例 3.8 的原子判据，两条所要求的前提都不可证。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解答。** 不再可逆。取互异原子 $P,Q$，令 $D=P\land Q$。$D\Rightarrow D$ 仍是恒等公理，但 $P,Q\Rightarrow D$ 不可证。

若后者有推导，从结论向上走，在遇到逻辑规则之前，只能经过交换和收缩。交换只重排，逆向经过收缩只复制一项。因此每一行的表仍只含原子，而且仍同时含有 $P,Q$。这样的表不能配合右侧的 $D$ 构成恒等公理，也没有可供左规则操作的复合公式。有限推导必须在某处遇到 $\land R$；该步的两个前提仍使用同时含有 $P,Q$ 的同一张原子表。

但任何一张同时含有 $P,Q$ 的原子表都不能在无弱化系统中推出原子 $P$。从这样的序列向上走，左右都是原子，只能经过交换和收缩，两种原子始终都在表里，不能到达唯一可能的叶子 $P\Rightarrow P$。于是所需的 $\land R$ 前提没有推导，矛盾。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解答。** 沿引理 3.4 的构造对 $h$ 归纳。$h=0$ 时，未标记的恒等公理保持不动；带标记的恒等公理改成两支各做一次弱化，再用一次 $\land R$，高度为 $2$。

若 $h\ge 1$，各直接子推导的原高度至多为 $h-1$，所以按归纳假设，改写后的高度都至多为 $3(h-1)+2$。在这些子推导下面，末步为逻辑规则时至多再添一步。末步为弱化时至多添两步；末步为交换时也至多添两步，因为两个位置都被标记时，拆出的两段同为 $A,B$，无需交换。末步为收缩时，最多添一次交换和两次收缩，共三步。高度取各支的最大值而不是相加，因此所得高度至多为
$$
3(h-1)+2+3=3h+2.
$$

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解答。** 例 3.3 构造 $H,D\Rightarrow R$ 时，只用了恒等、弱化、$\land L$、$\to L$ 和收缩，没有用交换。现在证明拆开的序列不可证。

令 $K=P\to R$。先证明一个观察：如果前提表的各项都在 $\{P,Q,R,H,K\}$ 中，但没有 $P$，就不能推出 $P$；将 $P$ 换成 $Q$ 也成立。若有推导，沿保持右侧原子的路径向上走。弱化只删去一项，收缩只复制一项；遇到 $\to L$ 就走第二前提，删去主箭头右边那段供应输入的表，并把 $H$ 换成 $K$，或把 $K$ 换成 $R$。这些操作都不会补入缺少的 $P$ 或 $Q$。右侧是原子、左侧没有合取，不能走其余逻辑规则。有限路径却必须到达该原子的恒等公理，矛盾。

若有 $H,P,Q\Rightarrow R$ 的推导，沿保持 $R$ 的路径向上走。在第一次 $\to L$ 以前，逆向的弱化和收缩只会改变三个连续段各自的项数，顺序还是若干 $H$、再若干 $P$、再若干 $Q$。必须遇到一次 $\to L$ 才能得到含 $R$ 的前提；这一步只能使用某份 $H$。它的第一前提是 $\Gamma\Rightarrow Q$，其中 $\Gamma$ 紧接在该份 $H$ 之后。由上面的观察，$\Gamma$ 必须含一项 $Q$，因此已经越过并包含当前表中的所有 $P$。

走到第二前提后，表内没有 $P$，也没有 $R$。继续逆向走时，弱化、收缩不会补入它们；用 $H$ 只会添入 $K$。对 $K$ 使用 $\to L$ 则需要第一前提从无 $P$ 的表推出 $P$，这已由观察排除。因此路径不能到达 $R\Rightarrow R$，矛盾。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1。** 令 $K=p\wedge q$。所用切步的端序列是 $K,q\wedge r\Rightarrow p\wedge r$。在 $E$ 中标记独立的一份 $p$。按命题 4.3 穿过 $\wedge\mathrm L$ 向上时，$q,r$ 都不带标记。穿过 $\wedge\mathrm R$ 时，两个分支各保留一份带标记的 $p$。

左支加入 $q,r$ 的两次弱化都保留。在叶子处用例题 4.5 的 $D$ 替换 $p\Rightarrow p$，再加回 $q,r$，得到 $K,q,r\Rightarrow p$。右支的最后一次弱化加入的是带标记的 $p$，所以到它上方的子树 $q,r\Rightarrow r$ 时，标记数变为零。保留这棵子树，在下面用 $\mathrm W$ 加入一份 $K$，得到 $K,q,r\Rightarrow r$，不加回 $p$。

把这两棵树放在下式的两个上方位置，就完成了无切推导：
$$
\frac{\dfrac{K,q,r\Rightarrow p\qquad K,q,r\Rightarrow r}
                  {K,q,r\Rightarrow p\wedge r}\;(\wedge\mathrm R)}
     {K,q\wedge r\Rightarrow p\wedge r}\;(\wedge\mathrm L).
$$

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2。** $D_p$ 从 $p\Rightarrow p$ 出发，用 $\mathrm W$ 加 $q$，再用 $\wedge\mathrm L$；$D_q$ 从 $q\Rightarrow q$ 出发，用 $\mathrm W$ 加 $p$，再用 $\wedge\mathrm L$。构造 $E$ 时，把 $p,q\Rightarrow q$ 放在左支，$p,q\Rightarrow p$ 放在右支，各自通过一次弱化从相应的初始序列得到。按定义 4.2，两次切的端序列依次是
$$
K,q\Rightarrow q\wedge p,\qquad K,K\Rightarrow q\wedge p.
$$

先消去 $p$ 上的切。在 $E$ 的左支，$p$ 由弱化引入。按命题 4.3，越过该步后保留 $q\Rightarrow q$，改用弱化加入 $K$，得到 $K,q\Rightarrow q$。在右支，$p$ 来自初始序列，于是用 $D_p$ 替换初始序列，再弱化加入未标记的 $q$，得到 $K,q\Rightarrow p$。用 $\wedge\mathrm R$ 合并这两支。

再消去 $q$ 上的切，只标记新的右树前件里独立的一份 $q$，不标记 $K$ 中的合取项。这次左支从 $q\Rightarrow q$ 经弱化加入 $K$，所以替换初始序列为 $D_q$，再加一份 $K$，得到 $K,K\Rightarrow q$。右支从 $D_p$ 经弱化加入 $q$，所以去掉这次弱化，在 $D_p$ 下方改加一份 $K$，得到 $K,K\Rightarrow p$。最后用 $\wedge\mathrm R$ 得到 $K,K\Rightarrow q\wedge p$。若另要得到 $K\Rightarrow q\wedge p$，须在下方再用一次 $\mathrm C$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3。** 记 $M=\max\{h(D),|\Gamma|\}$，对 $h(E)$ 归纳，按命题 4.3 的构造区分情形。

若 $m=0$，构造在 $E$ 下方接上恰好 $|\Gamma|$ 次弱化，所以 $h(T)=h(E)+|\Gamma|\le h(E)+M$。若 $m>0$ 且 $E$ 是叶子，$T=D$，于是 $h(T)=h(D)\le h(E)+M$。

其余情况下，每棵被递归处理的上方树 $E_i$ 都满足 $h(E_i)\le h(E)-1$，归纳假设给出其替代树的高度至多为 $h(E_i)+M$。若保留末步，就取这些替代树的最大高度再加 $1$，至多为 $h(E)+M$。若去掉末步，即去掉一次引入标记的弱化或一次留下标记的收缩，构造直接返回那棵替代树，连这一步的高度都不必加。两种情形都满足所求上界。

不能一律去掉 $|\Gamma|$ 这一项。取 $D$ 为 $p\Rightarrow p$ 的初始序列，$E$ 为 $q\Rightarrow q$ 的初始序列，且 $m=0$。两棵树的高度都是 $0$，但构造须经一次弱化得到 $p,q\Rightarrow q$，所得高度为 $1$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4。** 对 $\Theta\Rightarrow a$ 的无切推导高度归纳。若末步是 $\mathrm{Id}$，前件就是一份 $a$。若末步是 $\mathrm W$，上方已有满足条件的公式，加进另一份公式不会使它消失。若末步是 $\mathrm C$，即使满足条件的公式恰是被收缩的公式，下方也仍留有一份。

若末步是 $\wedge\mathrm L$，上方的见证公式若在其余上下文中，下方仍保留它；若它是被合并的 $u,v$ 之一，则它本身就是 $a$，因为 $u,v$ 都是原子。所形成的 $u\wedge v$ 因而含有 $a$ 这一项。最后，$\wedge\mathrm R$ 不可能产生原子后件 $a$。这就证明了必要条件。

要证明充分性，若见证是一份独立的 $a$，从恒等公理出发，逐项弱化补齐 $\Theta$ 的其余位置。若见证是一份含 $a$ 的合取，则从同一公理弱化补入另一个分量，再用 $\wedge\mathrm L$ 合出指定的合取，最后弱化补足其余位置。两分量同为 $a$ 时也先补出第二份。

若前件对 $u,v$ 都满足判据，把上述两份原子后件的推导用 $\wedge\mathrm R$ 合并即可。反过来，给每个公式标记它含有哪些原子，给前件标记各项所含原子的并集。沿定义 4.1 的树，任一步的后件所含原子都是前件所含原子：原子恒等成立；弱化只会扩大并集，收缩和合取左步不改并集；合取右步取两个后件的原子并集，两份前件原子集合相同。因此 $\Theta\Rightarrow u\wedge v$ 可导时，$\Theta$ 中必须既能找到 $u$，又能找到 $v$。

取左前提 $p\wedge p\Rightarrow p$，由 $p\Rightarrow p$ 弱化加入一份 $p$，再用 $\wedge\mathrm L$ 得到。取右前提 $q,p\Rightarrow q$，由 $q\Rightarrow q$ 弱化加入 $p$ 得到。在 $p$ 上切，结论是 $p\wedge p,q\Rightarrow q$。若删去未标记的上下文 $\Delta=\{q\}$，就得到 $p\wedge p\Rightarrow q$，违反刚证明的必要条件。因此删去后的序列没有无切推导；由推论 4.4，允许原子切也不能推出它。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5。** 从 $p\Rightarrow p$ 弱化加入 $r$，再用 $\wedge\mathrm L$，得到 $K\Rightarrow p$。弱化加入 $q$，得到 $K,q\Rightarrow p$。另一支从 $q\Rightarrow q$ 弱化加入 $K$，得到 $K,q\Rightarrow q$。两支应用 $\wedge\mathrm R$，便构成 $D:K,q\Rightarrow A$。题设的 $E$ 则从 $q\Rightarrow q$ 弱化加入 $p$，再用 $\wedge\mathrm L$ 得到。

在 $E$ 的末步，带标记的 $A$ 恰是这一步形成的公式。它的上方是 $p,q\Rightarrow q$，没有一份完整的 $A$ 可以继续标记。命题 4.3 的合取左情形要求该步形成的合取不带标记，才能在替换其他前提之后把它原样接回。这里若原样接回，反而会重新引入本该替换的 $A$。

这说明原来的归纳步骤不能照抄，不说明这个端序列不可证。假想切步的端序列是 $K,q\Rightarrow q$，直接从初始序列 $q\Rightarrow q$ 用一次 $\mathrm W$ 加入 $K$ 即得。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 对每个公式 $E$，记它在 $\Gamma_i$ 中的重数为 $m_i(E)$。公共左端 $\Sigma$ 必须同时容纳两个原上下文，所以 $E$ 在 $\Sigma$ 中至少有 $\max(m_1(E),m_2(E))$ 份。令 $\Sigma$ 的重数恰为这些最大值。只有有限多个公式的重数非零，因而这确是一个有限上下文，并且不大于任何满足要求的公共左端。

对第 $i$ 棵树，按重数之差取 $\Delta_i$，使 $\Gamma_i,\Delta_i=\Sigma$。命题 5.4 适用于这两棵 $\mathcal S$ 推导，分别得到高度仍为 $h_1,h_2$ 的新分支。它们具有公共左端 $\Sigma$，接上 $\land R$ 后高度为 $1+\max(h_1,h_2)$。这里的最小性限于只向指定分支添入前提的做法，并不是说任意证明 $A\land B$ 的推导都需要这个上下文。

具体到题中的例子，$\Sigma=p,p,F,F$。左分支原来是初始式 $p,p,F\Rightarrow p$，给它添一份 $F$；右分支原来由 $p,F,q,r\Rightarrow q$ 经一次 $\land L$ 得到 $p,F,F\Rightarrow q$，给它添一份 $p$。拼出的树是

$$
\frac{
  \overline{p,p,F,F\Rightarrow p}\;(\mathrm{Id})
  \qquad
  \dfrac{\overline{p,p,F,q,r\Rightarrow q}\;(\mathrm{Id})}
       {p,p,F,F\Rightarrow q}\;(\land L)
}{p,p,F,F\Rightarrow p\land q}\;(\land R).
$$

它的高度为 $2$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 设 $v$ 是一步 $\land L$ 的结论节点，$u$ 是其直接前提节点。若原结论左端为 $\Gamma,A\land B$，那么在保留原主公式的条件下，新规则要求前提左端为 $\Gamma,\Delta_v,A,B$。实际添出的左端却是 $\Gamma,A,B,\Delta_u$。对每种公式分别消去两边原有的重数，得到 $\Delta_v=\Delta_u$。

若 $v$ 是一步 $\land R$ 的结论节点，原规则的三个左端都是同一个 $\Gamma$。对它的每个直接前提节点 $u$，新规则都要求 $\Gamma,\Delta_u=\Gamma,\Delta_v$，仍得到 $\Delta_u=\Delta_v$。因此每条边的两端所添的上下文都相同。每个节点都能沿树边走到末序列所在的节点，所以所有 $\Delta_v$ 相同。若树只有一个节点，条件自动满足。反过来，所有 $\Delta_v$ 相同时，命题 5.4 的构造给出的正是这棵新树，并且保留了每一步 $\land L$ 所选的原主公式。

要看不固定主公式时的情形，取互异的 $p,q$。原树由初始式 $p,q\Rightarrow p$ 经 $\land L$ 得到 $p\land q\Rightarrow p$。给叶子添 $p\land q$，给结论添 $q\land p$，得到

$$
\frac{\overline{p,q,p\land q\Rightarrow p}\;(\mathrm{Id})}
     {p\land q,q\land p\Rightarrow p}\;(\land L).
$$

这棵树合法，因为新选的主公式是 $q\land p$，原来的 $p\land q$ 成了旁项。两个新增上下文不同。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 由公式树的定义，
$d_p(A\land B)=1+\min(d_p(A),d_p(B))$，其中 $1+\infty=\infty$。

先证明每棵 $\Gamma\Rightarrow p$ 的推导高度都至少是 $d_p(\Gamma)$。对高度归纳。高度为 $0$ 时，初始式的左端有原子 $p$，故 $d_p(\Gamma)=0$。高度为 $h>0$ 时，右端是原子，末步只能是 $\land L$。写其左端的变化为从前提的 $\Theta,A,B$ 到结论的 $\Theta,A\land B$，令

$$
t=d_p(\Theta),\qquad u=\min(d_p(A),d_p(B)).
$$

归纳假设给出 $\min(t,u)\le h-1$。而结论左端的值满足

$$
d_p(\Theta,A\land B)
=\min(t,1+u)
\le \min(1+t,1+u)
=1+\min(t,u)
\le h.
$$

这也证明了 $d_p(\Gamma)=\infty$ 时没有推导。

再对有限值 $k=d_p(\Gamma)$ 归纳，构造高度恰为 $k$ 的推导。若 $k=0$，左端有原子 $p$，直接用初始式。若 $k>0$，选一份达到最小值 $k$ 的公式。它不是原子，故可写成 $A\land B$。将它拆成 $A,B$ 后，两者中较小的深度是 $k-1$，而其余前提的深度都不小于 $k$。因此拆开后的上下文之值恰为 $k-1$。归纳假设给出高度为 $k-1$ 的前提树，再接一次 $\land L$ 就得到高度为 $k$ 的推导。

最后取原子 $q\ne p$，置 $T_0=p$、$T_{j+1}=T_j\land q$。由深度的递推式，$d_p(T_j)=j$。取只含 $T_{n+1}$ 的上下文，原最小高度为 $n+1$；添入 $p\land q$ 后，最小高度变成 $\min(n+1,1)=1$，恰好下降 $n$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 对带标记的树的节点总数归纳。每个直接前提的子树都更小，即使它与结论节点所记的高度相同。

若末步是 $\mathrm{Id}$，原样保留即可，高度为 $0$。若末步是 $\land L$，先由归纳假设替换前提树；它的末序列不变，所以原规则仍能接上，高度仍是前提所记高度加 $1$。若末步是 $\land R$，分别替换两棵前提树；两棵树的末序列都不变，特别是共有的左端不变，可以接回 $\land R$，高度是两棵替换树的高度取最大值再加 $1$。

若末步是 $W$，归纳假设给出一棵真正属于 $\mathcal S$ 的 $\Gamma\Rightarrow C$ 的推导，其高度等于原前提树所记的高度。现在才对这棵不含 $W$ 的推导用命题 5.4，添入 $\Delta$，得到末序列为 $\Gamma,\Delta\Rightarrow C$ 的 $\mathcal S$ 推导。它的高度等于替换后的前提高度，也就等于原树在 $W$ 节点所记的高度。

不能直接对所记高度作通常的归纳，因为末步是 $W$ 时，直接前提没有更小的所记高度；节点总数则在这一步也严格减少。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 先看只添原子的情形。可以逐节点做命题 5.4 中的改动。对 $\land L$，新增的原子在前提和结论中都是同样的旁项，原主公式不变；对 $\land R$，两个分支和结论仍有相同的左端。到初始式时，原左端全是原子，添进去的也全是原子，所以仍满足 $\mathcal S_{\mathrm a}$ 的限制。这一改动保留了每一步，因而高度不变。

现在从 $\Delta_0=\Delta$ 出发，每次将其中一份合取式拆成两个直接成分，记所得上下文为 $\Delta_{i+1}$。每次恰好消去一个合取号；只要还存在合取号，就有一个可以拆开的成员。因此恰经 $c(\Delta)$ 次拆分，得到全由原子组成的 $\Delta_{c(\Delta)}$。在原推导中统一添入这个原子上下文，得到高度为 $h$ 的 $\Gamma,\Delta_{c(\Delta)}\Rightarrow C$ 的推导。再按拆分的相反顺序接回 $\land L$：由 $\Gamma,\Delta_{i+1}\Rightarrow C$ 推出 $\Gamma,\Delta_i\Rightarrow C$。接了 $c(\Delta)$ 层以后，就得到所需的推导。若 $c(\Delta)=0$，没有合取规则需要接回。

为说明上界可以达到，取互异的原子 $p,q$，令 $U_0=q$，$U_{j+1}=U_j\land q$。从高度为 $0$ 的 $p\Rightarrow p$ 出发，添入一份 $U_m$，此时 $c(\Delta)=m$。在任何 $p,U_m\Rightarrow p$ 的推导中，右端始终是原子 $p$：从末序列往上，只能遇到保持右端不变的 $\land L$，直到到达初始式。因此整棵树是一条链。沿链往上每步消去一个合取号，而初始式的左端没有合取号，所以必经恰好 $m$ 步。上界的构造保证这条链确实存在，故最小高度为 $m$。

</div>


## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 先在前件 $A,p,q$ 下用两个高度为 $0$ 的初始式得到 $q$ 和 $p$，用 $\land R$ 得到 $A,p,q\Rightarrow q\land p$，高度为 $1$。接一次 $\land L$，得到 $A,A\Rightarrow q\land p$，高度为 $2$。

两条序列的右端都是复合式，所以均不是初始式。对 $A,A\Rightarrow q\land p$，若末步是 $\land L$，其前提仍以后件合取结束，不可能高为 $0$；若末步是 $\land R$，其两个前提分别以后件 $q$、$p$ 结束，却只有前件 $A,A$，同样不能是初始式。所以最小高度分别是 $2$ 和 $1$。对上面构造的第一棵树，应用引理 6.1 的左拆分到末步合上的那份 $A$，直接取回 $A,p,q\Rightarrow q\land p$，另一份 $A$ 留在原处。随后应用右拆分，取回 $A,p,q\Rightarrow q$ 和 $A,p,q\Rightarrow p$ 两个高度为 $0$ 的初始式。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 对 $A$ 的构造归纳，允许 $\Gamma$ 任意。若 $A$ 为原子，所需树就是初始式，高度 $0=2d(A)$。若 $A=B\land E$，用归纳假设分别在前件 $\Gamma,E$、$\Gamma,B$ 上作恒等扩展，得到同左端的 $\Gamma,B,E\Rightarrow B$ 与 $\Gamma,B,E\Rightarrow E$。用 $\land R$ 合出右端 $B\land E$，再用 $\land L$ 合回左端相邻书写的那两项 $B,E$。总高度至多 $2+\max(2d(B),2d(E))=2d(A)$，前件的重数也正好符合要求。

取 $\Gamma$ 为空、$A=p\land q$ 且 $p\ne q$。$A\Rightarrow A$ 不可能高度为 $0$；若高度为 $1$，末步为 $\land L$ 时前提的右端仍是合取，末步为 $\land R$ 时前提的左端只有 $A$ 而没有所求原子，均不能是高度 $0$ 的初始式。由前面的构造可得高度 $2$，故达到上界。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 用两个初始式 $p,p,p,p\Rightarrow p$ 经 $\land R$ 得 $p,p,p,p\Rightarrow A$，再用两次 $\land L$，先得 $A,p,p\Rightarrow A$，后得 $A,A\Rightarrow A$。整树高度 $3$，最后形成的 $A$ 是被标的两份之一。按照定理 6.2，把前提里剩余的 $A$ 拆成 $p,p$：在这棵例题的树里，它就是倒读上一次 $\land L$、取回 $p,p,p,p\Rightarrow A$。原来被拆除的一份和新拆的一份分别供应两次原子出现。收缩一对后有三份 $p$，收缩另一对后有两份 $p$，得 $p,p\Rightarrow A$。这两份是最后一次 $\land L$ 的两个输入；即使同写为 $p$，合取 $p\land p$ 的两项也对应两个出现位置。最后合回得 $A\Rightarrow A$。在这个例子里，收缩后的 $p,p\Rightarrow A$ 可直接用两个初始式和 $\land R$ 做到高度 $1$，所以最终替代树高 $2$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 第一棵树在左支把 $p\land r$ 拆开，从初始式 $p,r,q\Rightarrow p$ 得 $\Gamma\Rightarrow p$；右支 $\Gamma\Rightarrow q$ 是初始式。用 $\land R$ 接成 $\Gamma\Rightarrow p\land q$。第二棵树在同一个前件 $s,p,q$ 下分别取出 $q,p,s$，先合出 $p\land s$，再合出 $q\land(p\land s)$，最后把左端的 $p,q$ 合回。两树确实在切位上分别以 $\land R,\land L$ 结束。

先用 $\Gamma\Rightarrow p$ 对 $s,p,q\Rightarrow q\land(p\land s)$ 切 $p$，端序列为 $\Gamma,s,q\Rightarrow q\land(p\land s)$。再用 $\Gamma\Rightarrow q$ 切去来自原右树的那一份 $q$，得到 $\Gamma,\Gamma,s\Rightarrow q\land(p\land s)$，不能把先前由 $\Gamma$ 新带进的 $q$ 也删掉。对 $p\land r$ 和 $q$ 各收缩一次，目标是 $\Gamma,s\Rightarrow q\land(p\land s)$。一棵具体无切树为
$$
\frac{
 \dfrac{
  \overline{p,r,q,s\Rightarrow q}\;(\mathrm{Id})
  \qquad
  \dfrac{
   \overline{p,r,q,s\Rightarrow p}\;(\mathrm{Id})
   \qquad
   \overline{p,r,q,s\Rightarrow s}\;(\mathrm{Id})
  }{p,r,q,s\Rightarrow p\land s}\;(\land R)
 }{p,r,q,s\Rightarrow q\land(p\land s)}\;(\land R)
}{p\land r,q,s\Rightarrow q\land(p\land s)}\;(\land L).
$$

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 从 $p,q,q\Rightarrow p$ 先合回 $p\land q$、再合回 $K$，得到高 $2$ 的 $K\Rightarrow p$。从初始式 $p\Rightarrow p$ 的各份副本出发，先合出 $p\land p$，再与另一支 $p\Rightarrow p$ 合出 $p\Rightarrow C$，也高 $2$。一次切接成 $K\Rightarrow C$，高度是 $1+\max(2,2)=3$。

要证无切下界，沿树从端序列向上选择一条分支。每遇到拆 $C$ 的 $\land R$，就选含指定最深 $p$ 叶子的分支。这样到初始式之前必须经过两次 $\land R$，因为初始式的右端必须是原子。与此同时，左端确实出现可由初始式使用的原子 $p$，在此之前必须依次拆开 $K$ 与 $p\land q$，至少两次 $\land L$；任何右规则都不改变左端。这是同一分支上的四个不同推步，故整个树至少高 $4$。反向先把前件拆到 $p,q,q$，再在此共同前件下用高 $2$ 的两层右规则得到 $C$，最后合回两层左规则，得到高度 $4$，故下界达到。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 正向先在 $p,q$ 下分别由初始式取出 $p,q$，用 $\land R$ 得 $p\land q$，再用 $\lor R_1$ 得目标析取。在 $p,r$ 下同理先得到 $p\land r$，再用 $\lor R_2$ 得同一析取。把所得两棵支树依次记作 $D_q,D_r$，并记 $X=(p\land q)\lor(p\land r)$、$Y=p\land(q\lor r)$。合回时这两棵子树的位置是
$
\frac{
 \dfrac{D_q:p,q\Rightarrow X\qquad D_r:p,r\Rightarrow X}
       {p,q\lor r\Rightarrow X}\;(\lor L)
}{Y\Rightarrow X}\;(\land L).
$

反向记 $F=p\land(q\lor r)$。前件 $p,q$ 有高度 $0$ 的初始式证明 $p$，也可由 $q$ 经 $\lor R_1$ 得 $q\lor r$；接 $\land R$ 得 $p,q\Rightarrow F$，再由 $\land L$ 得 $p\land q\Rightarrow F$。前件 $p,r$ 做同样的树，但用 $\lor R_2$ 从 $r$ 得 $q\lor r$，最后得 $p\land r\Rightarrow F$。把两棵支树在合回合取之前分别记为 $E_q:p,q\Rightarrow F$ 和 $E_r:p,r\Rightarrow F$，整树为
$
\frac{
 \dfrac{E_q:p,q\Rightarrow F}{p\land q\Rightarrow F}\;(\land L)
 \qquad
 \dfrac{E_r:p,r\Rightarrow F}{p\land r\Rightarrow F}\;(\land L)
}{(p\land q)\lor(p\land r)\Rightarrow F}\;(\lor L).
$
反向的左析取恰好是最后一步，正向的左析取是在最后一层合取左步上面。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 取 $\Gamma$ 为空、$A=C=p$、$B=q$。假规则的前提 $p,q\Rightarrow p$ 是初始式，因而可靠；其结论 $p\lor q\Rightarrow p$ 在 $v(p)=0,v(q)=1$ 时失败。正确左规则还需要 $q\Rightarrow p$，恰好堵住这个反例。

当 $\Gamma$ 全为原子，先算 $v_\Gamma(A)$ 和 $v_\Gamma(B)$。可证性及可靠性说明 $v_\Gamma(A\lor B)=1$，所以至少有一个分量取 $1$。引理 7.4 对该分量直接给出一个 $\Gamma$ 下的证明，再选它所对应的右规则。若两项都为真，两条规则都可用；若两项都假，$v_\Gamma$ 直接反驳原序列。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 先用 $\land L$ 向上拆出 $p\lor q,r\lor s$，再把两个析取都各自按 $\lor L$ 分开。四个左端及其最小赋值在下表中用“恰好为真的原子”表示；不在表里为真的原子一律取 $0$。

| 原子前件 | 取 $1$ 的原子 | 后件真值 |
| --- | --- | --- |
| $p,r,t$ | $p,r,t$ | $1$，因为 $p\land r$ 为真 |
| $p,s,t$ | $p,s,t$ | $0$，两项都假 |
| $q,r,t$ | $q,r,t$ | $0$，两项都假 |
| $q,s,t$ | $q,s,t$ | $1$，因为 $q\land s$ 为真 |

四个赋值都满足原来前件，因为 $p,q$ 中有一项为真、$r,s$ 中有一项为真、$t$ 为真。第二、第三个使原后件为假，任一个都能作为反赋值。搜索只须遇到一个失败分支就可返回这个结果。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 按定义，$D_n$ 与 $C_k$ 在每个赋值下都与 $p$ 同真同假，可分别对 $n,k$ 归纳：$p$ 与自己作析取或合取不改变真值。故 $D_n\models C_k$。又有 $w(D_n)=n$、$d(C_k)=k$，定理 7.5 给出高不超过 $n+k$ 的无切树。

为证下界，从任一无切树的端序列向上选分支。只要当前是 $D_i\Rightarrow C_j$，左端若非原子就只可能用 $\lor L$，选择前件 $D_{i-1}$ 的那一支；右端若非原子就只可能用 $\land R$，选择后件 $C_{j-1}$ 的那一支。没有合取左规则或析取右规则可作这条序列的末步。选到的叶子只有在 $i=j=0$ 时才是初始式 $p\Rightarrow p$，因为 $\mathrm{Id}$ 要求右侧为原子且同一原子显式在左端。每一步仅把 $i,j$ 中之一减 $1$，所选路径有 $n+k$ 步；所以整树高度至少为 $n+k$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 左前提从 $p\Rightarrow p$ 用 $\lor R_1$ 得 $p\Rightarrow p\lor r$；右前提 $p,p\lor r\Rightarrow p$ 是带旁项的初始式。以 $p\lor r$ 为切公式，端序列就是 $p,p\Rightarrow p$。这里 $r$ 出现在切公式内，但不在端序列内。任何不含切的推导，由推论 7.7 的子公式性质，只能出现端序列里的原子 $p$ 的子公式，即 $p$ 本身，所以不会出现 $r$。同端序列本身正是一片 $\mathrm{Id}$ 叶，可直接用作无切推导。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 在 $p,r$ 分支中，证明 $p$ 的初始式所用的 $p$ 在第二边，故取 $\top$；证明 $r$ 的初始式所用的 $r$ 在第一边，故取 $r$。用 $\land R$ 合成 $p\land r$ 时，消息为 $\top\land r$；随后用 $\lor R_1$，消息不变。在 $q,r$ 分支同理，两个初始式分别抽出 $\top,r$，经过合取及 $\lor R_2$ 后仍得 $\top\land r$。最后的 $\lor L$ 处理第二边的 $p\lor q$，故
$$
I=(\top\land r)\land(\top\land r).
$$
它只含公共字母 $r$。也可直接选用 $I'=r$。左证 $r\Rightarrow r$ 是初始式；右证 $p\lor q,r\Rightarrow(p\land r)\lor(q\land r)$ 就是上述两棵支树用 $\lor L$ 合成的树。这么选不要求声称算法会自动对输出式作化简。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 两例的公共字母集合均为空。因此任何合格 $I$ 不含原子，其值只由常元和联结词决定，在每个赋值下相同。

第一例要求 $p\Rightarrow I$。取一个使 $p$ 为真的赋值，由可靠性知 $I$ 在此赋值下真，故恒真。最简单可取 $\top$，$p\Rightarrow\top$ 用 $\top R$，$q,\top\Rightarrow q$ 用 $\mathrm{Id}$。第二例要求 $I\Rightarrow q$。若 $I$ 恒真，取 $q$ 为假的赋值即反驳这个序列，所以 $I$ 必恒假。最简单取 $\bot$，$\bot\Rightarrow\bot$ 和 $\bot\Rightarrow q$ 都用 $\bot L$。在不含常元、只含两种二元联结词的语言中，每个公式有至少一个原子叶，不能表达这两个分割要求的无字母消息。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 令
$$
P=\operatorname{At}(\Gamma_1)\setminus\bigl(\operatorname{At}(\Gamma_2)\cup\operatorname{At}(C)\bigr).
$$
令 $I$ 是将 $F$ 中所有 $P$ 的字母换成 $\top$ 后得到的式。它的原子字母符合所求限制。给任一赋值 $v$，写 $v^+$ 为把 $P$ 的字母改为 $1$、其余值保持的赋值。按公式结构归纳，$v(I)=v^+(F)$：被替换叶都取 $1$，其他叶及联结词不变。又因常元的值固定、两个联结词均单调，若 $v(F)=1$，就有 $v^+(F)=1$。这说明 $\Gamma_1\models I$。

若 $v$ 使 $\Gamma_2$ 和 $I$ 都真，则 $v^+$ 仍使 $\Gamma_2$ 真，且 $v^+(F)=v(I)=1$，故也使 $\Gamma_1$ 真。原后承给出 $v^+(C)=1$。但 $C$ 不含 $P$ 的字母，所以 $v(C)=1$。从而 $\Gamma_2,I\models C$。两条语义后承分别用引理 8.2 得到无切推导。

具体例子中只忘掉 $q$，结果是 $(p\land\top)\lor r$，与 $p\lor r$ 同真同假。这里向 $\top$ 的替换是利用正片段的单调性；在有否定的语言中，任意统一换成 $\top$ 不能普遍保证原式推出替换后的式。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 公共字母为 $p,q$。可以分别取 $I_1=p$、$I_2=q$。第一边拆掉 $p\land(q\land r)$ 的两层合取，在原子前件 $p,q,r$ 下，分别用 $\mathrm{Id}$ 得 $p$ 或 $q$，再合回左端。第二边：对于 $p,s$，先用 $\mathrm{Id}$ 与 $\lor R_1$ 得 $p\lor q$，另一支取出 $s$，由 $\land R$ 得目标；对 $q,s$ 重做同一构造，改用 $\lor R_2$。取 $v(p)=1,v(q)=0$，其余任意，两式的真值分别为 $1,0$。插值要求的是两段可推导性和字母限制，不要求消息在所有情形下唯一。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 按原树高度归纳。若 $h=0$，每个新树都由一个初始式构成，高度 $0$。若 $h>0$，每棵直接前提树的高度至多 $h-1$，故归纳后各新子树高至多 $2(h-1)$。一个前提的情形最多接一步。右合取时，左证只接一次 $\land R$；右证的每个分支因添前件而不升高，再接 $\land L,\land R$，总计最多两层。左析取落在第一边时，左证最多接 $\lor R_i,\lor L$ 两层，右证只接 $\lor L$；落在第二边时，左证只接 $\land R$，右证弱化不升高，再接 $\land L,\lor L$ 两层。故两棵结果树的高度不超过 $2(h-1)+2=2h$。

取 $p,q\Rightarrow p\land q$ 的树，由两个初始式接 $\land R$，故 $h=1$。两份前提都在第一边。按算法，两个分支各抽出 $p,q$，合成 $I=p\land q$。右证从 $p\Rightarrow p$、$q\Rightarrow q$ 分别弱化成 $p,q\Rightarrow p$、$p,q\Rightarrow q$，仍高 $0$；每支接一次 $\land L$ 把左端换成 $p\land q$，再合用 $\land R$ 得 $p\land q\Rightarrow p\land q$，高度正好是 $2$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** $N:P$，并且在添入 $x:P$ 后，$g\,x:P\to P$、$(g\,x)\,x:P$。所以原抽象有类型 $P\to P$，整个应用有类型 $P$。根部优先的路径为
$$
(\lambda x:P.(g\,x)\,x)\,N
\rightsquigarrow (g\,N)\,N
\rightsquigarrow (g\,a)\,N
\rightsquigarrow (g\,a)\,a.
$$
第一步复制了实参，后面两步分别规约一份，长度为 $3$。实参优先则为
$$
(\lambda x:P.(g\,x)\,x)\,N
\rightsquigarrow(\lambda x:P.(g\,x)\,x)\,a
\rightsquigarrow(g\,a)\,a,
$$
长度为 $2$。所有中间式按定理 1.10 仍有类型 $P$。共同末式以变量 $g$ 为头，两实参都是变量，没有可规约位置。在这里不同路径到同一末式，步数仍不同。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 首例有两个自由的 $x$，所以
$$
(f\,N)\,N\rightsquigarrow (f\,a)\,N\rightsquigarrow(f\,a)\,a.
$$
也可以先做右边那份。恰一步不能到达目标：$f$ 是变量，两个含 $N$ 的实参位置互不嵌套，而两个位置各有一处红式；一步只改其中之一。

第二例中的 $x$ 已被绑定，没有自由的 $x$，所以 $M[N/x]=\lambda x:P.x=M[a/x]$。这里是零步，而且这棵树没有一步结果。第一个例子需要复制一步到不同位置，第二个例子不需做那一步，都说明要用多步关系 $\rightsquigarrow^*$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 取任意 $U\in\mathcal R_P$，先把第二层绑定标记 $y$ 改成不在 $U$ 中出现的名字。令 $K=\lambda x:P.\lambda y:Q.x$。要证 $K\,U\in\mathcal R_{Q\to P}$，先检验它的根部结果 $L=\lambda y:Q.U$。任取 $V\in\mathcal R_Q$，有 $U,V\in\mathrm{SN}$。因 $y$ 不自由出现于 $U$，有 $U[V/y]=U\in\mathcal R_P$。对体 $U$ 与实参 $V$ 用引理 9.6，得 $L\,V\in\mathcal R_P$，故 $L\in\mathcal R_{Q\to P}$。

现在对外层红式 $K\,U$ 再用引理 9.6：它的体 $\lambda y:Q.x$ 已是正规式，因而强正规化；实参 $U$ 按引理 9.4 也强正规化；根部结果就是已检验的 $L$。因此 $K\,U\in\mathcal R_{Q\to P}$。由于 $U$ 是任取的，$K\in\mathcal R_{P\to(Q\to P)}$，所用都是集合定义和展开引理。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 对固定类型 $A$，用 $\sum_{i=1}^k\eta(N_i)$ 归纳，空和为零。变量带实参的式是中性的，并且其函数位置各层的头都是同一个变量；那里没有根部红式。所以每一步只能改动某个 $N_i$。若有一步，应用后的实参仍强正规化，且总和严格下降；由归纳假设，得到的新式属于 $\mathcal R_A$。引理 9.4 的性质 3 将原式也纳入 $\mathcal R_A$。若总和为零，每个实参都是正规式，便没有要检查的一步结果，直接用同一性质；这也包括 $k=0$ 的变量情形。

$\mathcal R_A$ 按规约行为定义，不是类型判断。比如 $\Gamma=\{z:Q\}$ 且原子类型 $P,Q$ 不同时，虽然 $z\in\mathcal R_P$，假设规则却不能判出 $\Gamma\vdash z:P$。定理 9.7 只从类型推到集合成员关系，没有给出一个反向的类型检查准则。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 闭合正规式不能以变量为头，否则这个头变量自由，和闭合矛盾。故它是抽象。类型为 $P\to P$ 迫使它形如 $\lambda x:P.R$，并且 $R$ 正规而在前提表 $\{x:P\}$ 下有原子类型 $P$。$R$ 不能是抽象，否则它的类型有最外层蕴涵；所以有一个变量头。它唯一可能的自由头是 $x$；$x$ 的类型是原子，不能用作任何一次蕴涵消去的函数项，故没有实参。于是 $R=x$，闭合正规式只能是 $\lambda x:P.x$（直到绑定改名）。

任一闭合 $P\to P$ 式的所有持续规约路径都有限，由保类型及上述分类，每条走到不能再走的路径都到达这个正规式。对单个给定式，最大长度存在；但不存在所有这种类型的式通用的步数上界，例如用 $\lambda f:P\to P.f$ 对 $\lambda x:P.x$ 嵌套应用 $n$ 次，可以做足 $n$ 次根部规约。也不要求同一式的两条路径恰好等长：在 $\lambda a:P.(\lambda x:P.a)((\lambda y:P.y)\,a)$ 内可先略去未用的实参，或先规约该实参再略去，分别用一步和两步。这里只分类了一个类型的闭合正规式，不能据此声称任意类型、任意开放式的一般合流性。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 记 $\Gamma'=\Gamma\cup\{q\to r\}$。在 $\Gamma'$ 下，取初始式 $\Gamma'\Rightarrow p$、$\Gamma',q\Rightarrow q$，以 $p\to q$ 作主式得到 $\Gamma'\Rightarrow q$。再将它与 $\Gamma',r\Rightarrow r$ 用 $q\to r$ 左规则合为 $\Gamma'\Rightarrow r$。最后在原 $\Gamma$ 下，以 $\Gamma\Rightarrow p$ 为第一支、刚得到的 $\Gamma'\Rightarrow r$ 为第二支，用 $p\to(q\to r)$ 左规则得到 $\Gamma\Rightarrow r$。若变量分别是 $x:p,f:p\to q,h:p\to(q\to r)$，正规项为 $(h\,x)(f\,x)$。相同前提 $p$ 在两个初始式中各读一次；在项里同一个 $x$ 出现两次，不需要假设有两种独立的 $p$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 用 $x:p,f:p\to q,g:q\to r$。第一支读为 $f\,x:q$；第二支读为 $g\,z:r$，其中 $z:q$ 是借用的假设。切就是把 $f\,x$ 代入 $z$，得到 $g(f\,x)$。令 $T=\{p,p\to q,q\to r\}$。取 $T\Rightarrow p$ 与 $T,q\Rightarrow q$ 两个初始式，以 $p\to q$ 左规则得 $T\Rightarrow q$；再与 $T,r\Rightarrow r$ 以 $q\to r$ 左规则得 $T\Rightarrow r$。这棵树没有切节点；它只是把原本单独提供的 $q$ 写成最后一条左规则的第一支。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 左向右是直接的 $\to R$。右向左设已有 $\Gamma\Rightarrow A\to B$。在前件 $\Gamma,A,A\to B$ 下，可以证明 $A$（读初始式）；在该前件另加 $B$ 后，可证明 $B$（仍读初始式）。用 $A\to B$ 左规则得到 $\Gamma,A,A\to B\Rightarrow B$。以 $A\to B$ 作切公式，将它与原先的 $\Gamma\Rightarrow A\to B$ 相接，得到 $\Gamma,A\Rightarrow B$。推论 10.4 把这棵含切树转换成无切树。就自然演绎而言，这一步是在多一个 $A$ 假设时把已证的函数应用于该假设。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 若有无切树，按定理 10.3 及第九章正规化，有只用 $f:p\to q,z:r$ 的正规项，类型为原子 $q$。它不能是抽象，只能是变量头接正规参数。$z$ 的类型是不同的原子 $r$，既不能带参数，结果也不是 $q$；故只能是 $f\,t$，其中 $t$ 是类型 $p$ 的正规项。但两种可用头变量分别只可能产生类型 $p\to q$、$q$ 或 $r$，没有任何一种得到 $p$。因此不存在该 $t$，与假设矛盾。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 取 $\Gamma=\{p\to p\}$，令 $A=B=C=p$。错误左规则允许以两份 $\Gamma,p\Rightarrow p$ 初始式接成 $\Gamma\Rightarrow p$，树高一。然而若正确演算能推出它，就有一个仅用 $f:p\to p$ 的 $p$ 型正规项。任取一个最小语法树大小的此类正规项；它必须是 $f\,t$，且 $t$ 也是同上下文中的 $p$ 型正规项，语法树更小。这不可能。错误规则正是在尚未得到 $p$ 时，已把它用于证明该用蕴涵去得到的 $p$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 零轮在 $\Gamma$ 下可读 $p$，但 $q,r$ 不在其中。第一轮使用 $p\to q$，前提格子是 $(\Gamma,p)$ 和 $(\Gamma\cup\{q\},q)$，都已经在零轮标记，故添上 $(\Gamma,q)$。第二轮以它和 $(\Gamma\cup\{r\},r)$ 走 $q\to r$ 左规则，添上 $(\Gamma,r)$。若想在第一轮标记 $r$，最后一步不是 $\to R$（$r$ 是原子），故只能是两种左规则之一。以 $p\to q$ 为主时，第二支 $(\Gamma\cup\{q\},r)$ 非初始式；以 $q\to r$ 为主时，第一支 $(\Gamma,q)$ 非初始式。因此两者都不能在第一轮完成。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 写 $d=p\to q$。闭合集为
$$
\varnothing,\quad\{p\},\quad\{d\},\quad\{q,d\},\quad\{p,q,d\}.
$$
确实，$q$ 可经右规则推出 $d$，所以 $\{q\}$ 与 $\{p,q\}$ 未闭合；$p,d$ 可用左规则推出 $q$，所以 $\{p,d\}$ 未闭合。对列表中的集合，可以下列单世界赋值说明没有额外推论：空集下，全假的赋值排除两个原子，$p$ 真、$q$ 假排除 $d$；同一个 $p$ 真、$q$ 假的赋值排除 $\{p\}$ 下的 $q,d$；全假赋值满足 $d$，排除 $\{d\}$ 中新增原子；$p$ 假、$q$ 真排除 $\{q,d\}$ 中新增 $p$。最后一个集合已含全部公式。含 $d$ 的三个世界强迫 $d$，而 $\varnothing$ 与 $\{p\}$ 都有扩张 $\{p\}$，该扩张强迫 $p$ 而不强迫 $q$，因此这两个世界不强迫 $d$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 在 $w_1$，由 $p$ 成立、$q$ 不成立，$p\to q$ 失败；由于 $w_1$ 是 $w_0$ 的扩张，$p\to q$ 在 $w_0$ 也失败。因此整个链中没有世界强迫 $p\to q$，从而 $D=(p\to q)\to p$ 在两处都成立。$w_0$ 自己满足 $D$ 而不满足 $p$，所以它见证外层 $D\to p$ 失败。若只有一个世界，蕴涵按经典真值计算：若 $p$ 真，外层后件真；若 $p$ 假，则 $p\to q$ 真、$D$ 假，外层仍真。故一个世界不能给反例。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 零轮若有 $A\in T$，则 $A\in U$，结论成立。下一轮的旧标记用归纳假设即可。若新标记来自 $\to R$，其前提在 $T,B$ 下；这一集合包含于 $U,B$，前提可在上一轮同步扩大，于是右规则给扩大后的标记。若来自 $\to L$，主式还在 $U$ 中，两个前提背景分别从 $T$ 与 $T,B$ 扩为 $U$ 与 $U,B$，都在上一轮已有；重新应用左规则即得扩大后的结论。这没有利用另一次额外的饱和轮次。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 给 $\Gamma\Rightarrow C$ 增加前提 $r$ 用引理 10.2 即可。反过来，用推论 10.4 把 $\Gamma,r\Rightarrow C$ 的证明写成无切树。沿树从根向上，除单独的前提 $r$ 外，所有公式都不含 $r$；更具体地，所有后件都不含 $r$：右规则只分解已有后件，左规则的主式必为蕴涵，不可能是原子 $r$，因而取出的两个分量也不含 $r$。所以没有一片叶子用 $r$ 来证明后件，也没有左规则选 $r$ 为主式。删除每个前件集合中的 $r$ 后，初始式的归属关系仍真，两种规则也都能原样接上，得到 $\Gamma\Rightarrow C$ 的树。此论证假设 $r$ 在端序列的其余公式中完全不出现，而不只是它没有单独列为另一个前提。

</div>
