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

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 一棵树为
$$
\frac{\displaystyle\frac{p\Rightarrow p}{\Rightarrow p,\neg p}}
     {\Rightarrow p\lor\neg p}.
$$
最上是共有原子 $p$ 而闭合；从第一行到第二行用右否定，将左侧的 $p$ 变成后件的 $\neg p$，右边原有的 $p$ 保留；最后用右析取配成一个公式。中间的后件同时有 $p,\neg p$，正是单后件系统不允许的步。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 第一步的前提是 $p,p\to q,q\to r\Rightarrow r$。拆左侧 $p\to q$ 得 $p,q\to r\Rightarrow r,p$ 与 $p,q,q\to r\Rightarrow r$。前者两边都有 $p$，闭合；后者拆 $q\to r$，得 $p,q\Rightarrow r,q$ 与 $p,q,r\Rightarrow r$，又分别由共同的 $q$ 和 $r$ 闭合。将这些叶子按原规则向下合并，即得到所问的无切树。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 拆开右蕴涵得 $q,p\to q\Rightarrow p$，再拆左蕴涵得 $q\Rightarrow p,p$ 与 $q,q\Rightarrow p$。任选一片叶子，都可取 $q$ 真、$p$ 假使左全真、右全假。在这个赋值下，$p\to q$ 为真而 $q\to p$ 为假，所以原相继式确实无效。两个分支都给同一赋值是本题的特例，判定不要求每片叶子都能反驳。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** $w_0$ 不强迫 $p$，因为给模型的原子强迫只在 $w_1$。直觉主义下 $w_0$ 强迫 $p\to\bot$ 要求每个 $w\ge w_0$ 一旦强迫 $p$ 就强迫 $\bot$，但 $w_1$ 强迫 $p$ 而不强迫 $\bot$，所以这一蕴涵也不在 $w_0$ 强迫。只有已经强迫某一个分支时，状态才强迫析取，所以 $w_0$ 不强迫 $p\lor\neg p$。无矛盾：练习 12.1 的系统是经典二值多后件，模型和推理规则均不要求支持直觉主义的单后件强迫语义。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 前一个相继式由叶子 $p,q\Rightarrow p$ 经左合取得出，后一个由叶子 $p\Rightarrow p,r$ 经右析取得出。将 $p$ 当作切公式，前式后件的 $p$ 与后式前件的 $p$ 一起消去，得 $p\land q\Rightarrow p\lor r$。直接的无切树可写为
$$
\frac{\displaystyle\frac{p,q\Rightarrow p,r}{p\land q\Rightarrow p,r}}
     {p\land q\Rightarrow p\lor r}.
$$
叶子由共有的 $p$ 闭合；两步依次是左合取和右析取。出现的公式只有 $p,q,r,p\land q,p\lor r$，全部是结论的子公式，不需要任何表外公式。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** 代 $p=0$ 时第一析取支为假，第二支等价于 $r$；代 $p=1$ 时第二支为假，第一支等价于 $q$。故存在补全对应 $D_{\{p\}}A\equiv q\lor r$，全体补全对应 $U_{\{p\}}A\equiv q\land r$。取 $I=q\lor r$。使 $A$ 为真便有 $q$ 或 $r$ 为真，故 $A\models I$；使 $I$ 为真也自动使 $q\lor r\lor s$ 为真。$q,r$ 恰是两边的共同字母，$I$ 只用它们。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 先作 $D_J$ 后，内部公式不含 $J$ 中任何字母，故外层 $D_H$ 实际只可能改变 $H\setminus J$ 中的值。对 $H\cup J$ 外的任意赋值，先存在一种在 $H\setminus J$ 的补全，再存在一种在 $J$ 的补全，与存在一种在它们的并 $H\cup J$ 的补全等价。因此 $D_H D_J A$ 与 $D_{H\cup J}A$ 等价。对两个 $U$ 用相同的拼接，但把“存在一种”全换成“所有”，结论同样成立。

取所给的 $A$ 时，$A$ 为真恰当 $p,q$ 真值相等。任给固定的 $p$，都有 $q$ 使它们不等，所以 $U_{\{q\}}A$ 恒假，再作 $D_{\{p\}}$ 仍恒假。反过来，对任意 $q$，都可选 $p=q$ 使 $A$ 为真，所以 $D_{\{p\}}A$ 恒真，再作 $U_{\{q\}}$ 仍恒真。这说明两个同向的存在操作可合并，却不能随意交换存在和全称的次序。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 固定 $H$ 外的赋值。存在一份补全使 $A\lor C$ 为真，恰是存在补全使 $A$ 真或者存在补全使 $C$ 真，因此 $D_H(A\lor C)\equiv D_H A\lor D_H C$。所有补全使 $A\land C$ 真，恰是所有补全使 $A$ 真且所有补全使 $C$ 真，所以 $U_H(A\land C)\equiv U_H A\land U_H C$。

反例取 $H=\{p\}$，$A=p,C=\neg p$。两支各自都有某份真补全，故 $D_H A\land D_H C$ 为真；但同一补全不能使 $p\land\neg p$ 为真，故 $D_H(A\land C)$ 为假。另一方面每份补全都使 $p\lor\neg p$ 为真，故 $U_H(A\lor C)$ 为真；但 $U_H A,U_H C$ 分别为假，其析取仍为假。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 若 $A$ 可满足且 $B$ 不是重言，先选一份在 $A$ 的字母上使 $A$ 为真的赋值，再选一份在 $B$ 的字母上使 $B$ 为假的赋值。两份分配的字母集合不交，所以可拼成一个使 $A$ 真而 $B$ 假的赋值，矛盾。故两种情形至少发生一种。若 $A$ 不可满足，取 $I=\bot$，两步蕴涵都成立；若 $B$ 重言，取 $I=\top$，两步也成立。若二者都发生，则这两个常量及与其中某个常量等价的无字母公式都可以作插值式；按经典等价恰有真、假两类。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 所有字母 $p,q$ 都是共同字母。链 $p\land q\models p\models p\lor q$ 成立，因而链中的左端、中间和右端都满足两边蕴涵。取 $p=1,q=0$ 可区分 $p\land q$ 与 $p$；取 $p=0,q=1$ 可区分 $p$ 与 $p\lor q$；后一个赋值也区分 $p\land q$ 与 $p\lor q$。没有矛盾：Craig 插值式只需夹在这一对已给定的 $A,B$ 之间，而定理 13.1 说的是对所有 $H$-自由后果都具有同一种强度的公式，当中最强的后果在等价意义下唯一。本题 $H$ 为空，那个最强后果就是 $A$；另两个 Craig 插值式并未承诺保留 $A$ 的所有后果。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 深度零只有 $c$，所以 $N_0=1$。深度至多 $d+1$ 的项按最外符号分成互不相交的三类：一个常量、$N_d$ 个一元函数项和 $N_d^2$ 个有序二元函数项。故 $N_{d+1}=1+N_d+N_d^2$，得 $N_1=3,N_2=13$。二元函数的两个输入位置有序；交换位置会改变语法树，语言里也未假设 $g$ 交换，所以所列两项不同，不能合并。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 取四条地公式
$$
P(c),\quad P(c)\to P(f(c)),\quad
P(f(c))\to P(f(f(c))),\quad \neg P(f(f(c))).
$$
前两条迫使 $P(f(c))$ 真，再传到 $P(f(f(c)))$ 真，和末条矛盾。若删第一条过渡式，令 $P(c)$ 真而 $P(f(c)),P(f(f(c)))$ 假，剩下都真；若删第二条过渡式，令 $P(c),P(f(c))$ 真、$P(f(f(c)))$ 假，也满足剩余各式。其余未出现原子可任取真值。这里的可满足性只针对删减后的有限地实例，不是声称原全称句也在这些局部赋值下成立。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 对任意闭项 $t$，$t$ 与 $f(t)$ 的语法树不同，因为后者多一个根节点。所以赋 $P(t)$ 真、$P(f(t))$ 假，可反驳该项的唯一见证式；任何一项都不可能永真。正文已用 $c,f(c)$ 给了两份的永真析取，所以两份是最小数目。在每一个结构里，两份中的至少一份为真，但哪一份为真可随结构变化。存在有效性只需要每个结构有某一见证，不需要同一个闭项在所有结构里作见证。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 论域用 $c,f(c),f^2(c),\ldots$，函数 $f$ 使指数加一。令 $P,Q$ 都恰在指数至少为一的项上为真。对 $x=c$，第一句由 $Q(f(c))$ 为真而成立；对所有其他项则 $P(x)$ 已为真。第二句在 $c$ 处成立，第三句因 $Q$ 与 $P$ 同真同假而成立。再加 $\neg P(f(c))$ 后，只需取
$$
P(c)\lor Q(f(c)),\quad \neg P(c),\quad
Q(f(c))\to P(f(c)),\quad \neg P(f(c)).
$$
第一二式迫使 $Q(f(c))$ 真，第三式迫使 $P(f(c))$ 真，与第四式冲突。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 若把三个原子 $c=d,P(c),P(d)$ 当独立字母，可分别赋真、真、假，于是三个公式一起真。但在标准等号的结构里，$c=d$ 要求两个名词解释为同一个个体；一元关系 $P$ 对同一个个体不能既真又假。被忽略的是相等个体可互相替换而不改变关系真值，即关系必须尊重等号同余。这一例子恰说明无等号的项模型不能直接照搬。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 按外层 $f$ 拆成 $x=g(z)$ 和 $g(y)=g(a)$，再由后一式得 $y=a$。两次消元不改 $z$，所以最一般合一器可取 $[x\mapsto g(z),y\mapsto a]$；任何合一器还可对 $z$ 作代换，但前两式已决定 $x,y$ 在该代换下的值。加上 $z=x$ 后，用第一项消元将它变成 $z=g(z)$，发生自身出现在真子项中的冲突，所以没有有限项合一器。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 第一步用 $p\lor q$ 与 $\neg p\lor r$ 对 $p$ 归结，得到 $q\lor r$。第二步用 $q\lor r$ 和 $\neg q$ 对 $q$ 归结，得到单位子句 $r$。末步用 $r$ 与 $\neg r$ 对 $r$ 归结，得到 $\Box$。每一步都是上一结果与一条原始子句组成的新根，按这个顺序连接即得到所需有限归结树。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 第一步对 $Q(f(x))$ 与 $\neg Q(f(y))$ 归结。对应的原子方程经拆解成为 $x=y$，可取合一器 $[y\mapsto x]$，余部为 $\neg P(x)$。第二步拿它与 $P(c)$ 归结，用 $[x\mapsto c]$ 得 $\Box$。第一步只是一个关于变量的关系，无须指定某个项深；第二步才由原事实 $P(c)$ 固定代换。若回头写地版本，只需要 $c$ 与 $f(c)$，没有从更深项中选见证的步骤。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 在非空论域任选一个元素 $a$，把第一条的两变量都赋成 $a$，得 $P(a)$；第二条的两变量同样赋成 $a$，得 $\neg P(a)$。所以不可满足。因子化分别用 $[y\mapsto x]$ 和 $[v\mapsto u]$，得到单位式 $P(x)$ 和 $\neg P(u)$，再用 $[u\mapsto x]$ 归结出 $\Box$。

若不用因子化或独立代换，归纳证明每个得出的子句仍由两个以不同变量为参数的一元文字组成。开始两式如此。两父式的变量先重命名为不交，消掉的两个枢轴变量合一而从式中删除；两个剩余变量均没出现在合一方程里，不会被该规则改动，仍互异，所以仍有两个不同文字。即使极性相反，也不能合成一个字面相同的文字。归纳便排除了空子句。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 地父式分别是 $P(c)\lor A(d)$ 和 $\neg P(c)\lor B(c)$，对 $P(c)$ 归结得 $A(d)\lor B(c)$。在变量层先以 $[x\mapsto y]$ 因子化第一式为 $P(y)\lor A(z)$，再以 $[u\mapsto y]$ 与第二式归结，得母子句 $A(z)\lor B(y)$。用 $z=d,y=c$ 得到指定的地归结式。若不因子化而直接以 $[u\mapsto x]$ 归结，结果为 $P(y)\lor A(z)\lor B(x)$，用给定的地代换仍留着 $P(c)$。这恰是地层原先合并了两份正枢轴所造成的差别。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 整数平移 $n\mapsto n-5$ 把右侧的 $2,5$ 分别送到左侧的 $-3,0$，并保序，逆平移也保序，所以它是约化之间的同构。这一步只比较共同语言加两个共用名字，未给右边加左侧私有的 $c$。经重标号可把共用元素记为 $A=\{-3,0\}$。在右图中，$u=3,v=4$ 见证所要求的有限次序条件；平移后可在左边解释这两个新名字为 $-2,-1$，确有 $-3<-2<-1<0$。左图里私有常量 $c=0$ 和全部旧名字无需改变。这也表明共用名字要逐项固定，不能只说两份无参数理论一样。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 两个两点集合在纯等号语言下同构，因而初等等价。取其中一个作联合结构，两个双射都是初等嵌入。另一方面，任何接受任一初等嵌入的结构都满足原集合中的句子 $\exists x\exists y\,(x\ne y\land\forall z\,(z=x\lor z=y))$，因而仍只有两点。两个嵌入都是单射，各自的像已占满论域，所以不仅不能互不相交，而且像必相同。定理没有把「各自保真」加强成「各自使用不同的新点」。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 对每个 $a\in A$ 加一个全新的公共常量 $d_a$，在第 $i$ 侧解释为 $f_i(a)$。对扩展公共语言的任意句子，只会用到有限多个这样的名字。把名字换回参数位置后，它在该侧的真值等于原公式在 $\mathcal A$ 的相应参数处的真值，因为 $f_i$ 初等。因此两侧的扩展公共约化初等等价。用定理 16.4 得到联合结构与两侧初等嵌入 $h_i$，并保持每个 $d_a$ 的解释，故 $h_1(f_1(a))=d_a^{\mathcal C}=h_2(f_2(a))$。最后忘掉新名字，两侧对原语言的初等性仍成立，且等式仍保持。这里名字不是要求先从集合上把两个像硬视为同一部分，而是将接合后要成立的相等写进语言。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 左侧引入常量 $a,b$，要求 $a\ne b$ 和 $\forall x\,(x=a\lor x=b)$；两式合起来恰好规定论域为两点。右侧另引入常量 $u,v,w$，要求 $u\ne v\land u\ne w\land v\ne w$，因而至少要三点。分别取两点、三点模型即可验证各自与「至少两点」相容；合在一起则三枚右侧名字在两点中两两不同，不可能。共同理论没有决定「至少三点」这个共同语言句子的真值，不完备；也不可能补成与两侧均相容的完备理论。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 每个阶段上的次序和偶数谓词正是下一阶段解释的限制，所以旧元组的原子真值（包括等式）到并中完全相同。考虑 $\exists x\,(P(x)\land\forall y\,(P(y)\to(y=x\lor y<x)))$。在第 $n$ 阶段取 $x=2\lfloor n/2\rfloor$，它是最大偶数，因而满足。并的论域为 $\mathbb N$；每个偶数 $x$ 都还有更大的偶数 $x+2$，所以原句为假。并的解释确实相容，缺失的是引理 16.3 中将量词范围变化产生的新信息传回前面阶段的初等性。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** 左式要求 $a$ 的值属于 $P$ 而 $b$ 的值不属于 $P$，故两值不同。取 $\theta=\exists x\exists y\,(x\ne y)$，左式蕴含它。若 $\theta$ 成立，那么无论 $U$ 的解释如何，右边蕴含式的后件都成立。所用非逻辑词汇为空。若改成非空，在一个单元素结构里令 $U$ 含唯一元素，前件真、后件假，故非空不能推出右式。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 有理数次序满足 $\forall x\forall y\,(x<y\to\exists z\,(x<z\land z<y))$，整数因 $0<1$ 且无中间整数而不满足它；相应否定属于整数的完备理论，故二者合起来不一致。任一全称句在一边失败时，取一组反例元组。元组的不同分量按严格次序排成有限链，在另一边任选相同长度的递增链（两边都含任意长的有限链），再按原来的重复位置赋值。原子比较与等号都相同，整个无量词矩阵仍假，给另一边的反例；换边同理。因此两者有相同的全称真句。它们各自的共同语言全称后果也就是这些句子。只取左方全称后果时，右方原模型已经满足全部这些后果，不可能像定理的证明那样找到有限矛盾。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 右式自己是插值句：$c$ 的值可直接作为存在见证，且右式只有两边共有的 $R$。公共语言没有常量或函数，故它的项只能是变量。无量词闭句不能包含自由变量，因而既无 $R$ 原子也无等式原子可用；若允许原始 $\top,\bot$，仅由它们造出的无量词句也只可能恒真或恒假。恒假不能由可满足的左句推出，比如取单点且 $R$ 为全体；恒真不能推出右式，比如取单点且 $R$ 为空。故不存在无量词插值句。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 在通常的自然数上，$P(0)$ 固定起点，递推式迫使 $P(n)$ 当且仅当 $n$ 为偶数，归纳确定全部值。另取两个带标签的分量，论域为 $(\{0\}\times\mathbb N)\cup(\{1\}\times\mathbb Z)$，常量 $0$ 解释为 $(0,0)$，$S$ 在各分量中只把第二分量加 $1$。两个扩张在自然数分量上都取偶数；在整数分量上，第一个取偶数，第二个取奇数。每个分量下一点正好切换真假，两扩张都满足公理且在 $(1,0)$ 不同。原理论没有要求每个元素都在从 $0$ 出发的有限后继链上，因而仅在一个约化上观察到唯一性，不等于隐式定义。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 引入新的二元谓词 $G$，加图公理 $\forall x\exists y\,G(x,y)$ 和 $\forall x\forall y\forall z\,((G(x,y)\land G(x,z))\to y=z)$。在满足这两条的结构中，$G$ 是某个全定义一元函数的图。递归将每个原语言的项 $t$ 翻成「$t$ 的值为 $z$」的公式 $V_t(z)$。变量和常量直接写 $z=t$；若 $t=f(s)$，则写 $\exists w\,(V_s(w)\land G(w,z))$；若 $t=g(s_1,\ldots,s_m)$ 且 $g$ 在 $L$ 中，则先用互异新变元 $w_1,\ldots,w_m$ 分别表达各子项的值，再合取 $z=g(w_1,\ldots,w_m)$ 并对这些见证量化。变量都避开原参数。对项归纳，图公理使每个 $V_t$ 在任一赋值下恰挑出原项的值。

每个原子公式先存在量化出相应的项值，然后在这些值上用原关系或等号；联结词与量词保持，只进行必要的改名。对公式归纳，译后真值与原公式在图所对应函数下的真值一致。因此将 $T$ 全部翻译并加入图公理，得到的 $T^G$ 的 $G$-扩张恰对应原来的 $f$-扩张。由假设，每个 $L$-约化至多有一个这样的图。Beth 定理给出 $L$-公式 $\gamma(x,y)$ 显式定义 $G$；给任一原 $T$-模型配上其函数图便有 $y=f(x)\leftrightarrow\gamma(x,y)$。这个论证只产出定义值的公式，不产出代表 $f$ 的旧语言项。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解答 18.1。** 原式的外层是应用，但其函数位置 $(\lambda x.x)(\lambda y.y)$ 自己是应用而非抽象。因此外层用 (18.2) 最后一行，函数位置在发展时化成 $\lambda y.y$，得到
$$
M^\star=(\lambda y.y)a,\qquad (M^\star)^\star=a .
$$
第一步发展前，最外层不是红式；当函数位置刚化成抽象时，才在最外层新生成了红式 $(\lambda y.y)a$，所以它要留到下一次发展才处理。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 因 $y$ 在 $N,N'$ 内自由出现，须先把 $M$ 与 $M'$ 的外层 $\lambda y$ 一并改名为新标记 $b$。于是
$$
M[N/x]=\lambda b.(\lambda z.z)((\lambda u.u)y),\qquad
M'[N'/x]=\lambda b.y .
$$
在体中使用平行 β 规则：$(\lambda u.u)y\Rightarrow y$，同时缩掉应用 $(\lambda z.z)((\lambda u.u)y)$ 的根，得 $y$；在外层接回抽象规则得 $\lambda b.y$。若不起新名，把这个实参直接放进 $\lambda y$ 的体中，就会捕获原来自由的 $y$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** 先用应用的平行规则保留外层，但在体中把 $(\lambda z.z)x$ 缩成 $x$，在实参中把 $(\lambda w.w)a$ 缩成 $a$，给 $B=(\lambda x.x)a$。另一条路径用平行 β 的根部规则，却让体、实参自反，得到 $C=(\lambda z.z)((\lambda w.w)a)$。由于完全发展的体为 $x$、实参为 $a$，所以 $M^\star=a$。$B\Rightarrow a$ 仅缩根，$C\Rightarrow a$ 则在缩根时也把实参红式缩成 $a$。最初通向 $B$ 的边也同时做了两个内部红式；这里的平行一步不等于普通一步。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解答 18.4。** 第一式先缩最外层的恒等函数应用得 $f((\lambda y.y)b)$，再缩实参得 $fb$。第二式缩实参中的 $(\lambda y.b)c$ 也得 $fb$，因而二者确实 β 等价。若第二式中的自由 $b$ 换成 $a$，相同计算给正规式 $fa$。$f,b,a$ 都是自由标记，且 $b\ne a$，故 $fb$ 与 $fa$ 不能靠绑定改名变成同一式。由 Church–Rosser 的正规式唯一性，改字后的两式不 β 等价。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解答 18.5。** 直接缩根，$(\lambda z.a)\Omega\to_\beta a$，实参被丢去。另一条路只缩实参内部 $(\lambda x.xx)(\lambda x.xx)$ 的根；缩约后的实参又是 $\Omega$，所以可以重复同一个合法的子式缩约无穷多次。Church–Rosser 比较的是有限路径的终点，不保证某个无限过程自行停下。第二条路径上任一有限前缀的终点仍是 $(\lambda z.a)\Omega$（至多差绑定改名），从那里缩外层一步就得到原来的正规式 $a$。

</div>

[返回第十八章习题](18_parallel_beta_confluence_and_complete_developments.md#习题)

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** 先做整式的 β，得到 $(\lambda y.y)z$，再做一次 β 得 $z$。先缩函数位置中的 $\lambda x.(\lambda y.y)x$，其中 $x$ 不在 $\lambda y.y$ 中自由出现，所以可做 η，也立即得到 $(\lambda y.y)z$，再一次 β 得 $z$。若 $z$ 的类型为 $A$，取 $x,y:A$，两个函数位置都有类型 $A\to A$，两条规约边都保类型，因而仍是同一个峰。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** 先缩根部 β 时，实参被放入两处：
$$
(g(\lambda y.h\,y))(\lambda y.h\,y).
$$
两个 η 红式分别缩掉，得到 $(g h)h$。先缩实参的 η 时，得到 $(\lambda x.(g x)x)h$，再做一次 β 也得到 $(g h)h$。所以在 (19.2) 中从 β 结果一边要走两次 η，从 η 结果一边只走一次 β；不是把原来的一步 η 不加区别地恰好搬到某一个位置。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 体内的 β 红式给 $\lambda x:P.f\,x$。它的头变量 $f$ 不是抽象，故这里已经没有 β 红式。外层符合 η 条件（$x$ 不在 $f$ 中自由出现），缩后得 $f$；$f$ 已无两种红式，所以是短正规式。$\lambda x:P.f\,x$ 与 $f$ 的 β 正规式分别是抽象和变量，不相同，故不 β 等价；但它们之间恰有一次 η，故 βη 等价。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** $f\,g$ 的剩余类型是 $P\to Q$，故补一个新参数 $x:P$；已有实参 $g:P\to Q$ 自己也展开为 $\lambda y:P.g\,y$。因此长式是
$$
\lambda x:P.\,f(\lambda y:P.g\,y)\,x .
$$
先收缩实参中的 η 红式得 $\lambda x:P.(f\,g)x$，再缩外层便得 $f\,g$；也可以反过来。头变量是 $f$，实参 $g$ 是变量，结果本来就没有 β 或 η 红式，是所求短式。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** $U$ 没有 β 红式；内层 $\lambda x.g(gx)$ 的体的最后一个实参是 $gx$，不是 $x$ 本身，所以也不是 η 红式。外层体是抽象，同样不是 η 红式，故 $U$ 就是其短正规式。$V$ 缩其体中的 β 红式得到 $U$，无须再缩。$W$ 的体只是变量，没有任何红式，因此它的短正规式就是 $W$。三者中只有 $U,V$ 可转换；它们的短正规式与 $W$ 在绑定改名下仍不同。

</div>

[返回第十九章习题](19_eta_commutation_and_canonical_typed_forms.md#习题)

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 令 $x$ 的类型为 $\alpha$、$g x$ 的类型为 $\beta$、$f(g x)$ 的类型为 $\gamma$。两个应用依次要求 $g:\alpha\to\beta$、$f:\beta\to\gamma$。除这两条形状约束，没有任何等式要求 $\alpha,\beta,\gamma$ 相同或固定到某个刚性原子。因此按抽象顺序，主类型是
$$
(\beta\to\gamma)\to(\alpha\to\beta)\to\alpha\to\gamma.
$$
任意独立选取这三个简单类型，均可按两个应用再三个抽象构造推导。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 设 $x:\alpha$，内层应用 $f x$ 的类型为 $\beta$，外层为 $\gamma$。同一个自由名字 $f$ 必须同时满足 $f:\alpha\to\beta$ 与 $f:\beta\to\gamma$，由箭头分解得到 $\alpha=\beta=\gamma$。主对的上下文为 $x:\alpha,f:\alpha\to\alpha$，结果为 $\alpha$。若固定上下文 $x:p,f:p\to q$，内层给 $q$，外层却需要实参为 $p$，从而必须合一 $q=p$。两者是互异刚性原子，该等式无法满足。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 两个 $x$ 的出现位置尽管各有节点变量，却都从同一绑定位置取类型 $\alpha$。设最终应用结果为 $\beta$，则第一处应用 $f x$ 必须还接收一个 $\alpha$，所以其类型是 $\alpha\to\beta$。因此 $f:\alpha\to(\alpha\to\beta)$，两个抽象后得到
$$
(\alpha\to(\alpha\to\beta))\to\alpha\to\beta .
$$
节点位置的编号不要求相等；相等来自变量规则 $\tau_s=\beta_x$ 作用在两个位置上共享同一个 $\beta_x$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 第一式的应用要求 $\beta_x=\beta_x\to\gamma$，无论如何填 $\gamma$，右侧都真包含左侧元变量，出现检查拒绝这个有限类型等式。第二式中，左边 $\lambda f.\lambda x.f x$ 有类型 $(\alpha\to\beta)\to(\alpha\to\beta)$，右边恒等式有类型 $\delta\to\delta$。最外层应用只要求 $\alpha\to\beta=\delta\to\delta$，拆开后是 $\alpha=\delta,\beta=\delta$，没有变量被强制与含它的真复合类型相等。最终类型为 $\delta\to\delta$，$\delta$ 可任填。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 把式写为 $(\lambda u.y)x$，使 $u$ 与根应用右边的自由 $x$ 不同。初取 $x:\alpha,y:\beta,u:\gamma$，抽象类型为 $\gamma\to\beta$，根应用要求 $\gamma=\alpha$，所以主对为 $x:\alpha,y:\beta\vdash (\lambda u.y)x:\beta$。若只保留 $\lambda u.y$，不再有应用约束，主对是 $y:\beta\vdash\lambda u.y:\gamma\to\beta$，$\gamma$ 自由。额外给上下文 $x:p$ 只作弱化；$x$ 已不在式中自由，不会重新制造 $\gamma=p$ 的等式。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 展开是 $(\lambda x.x)(\lambda y.y)$，两个绑定位置互异。左恒等式可以取类型 $\alpha\to\alpha$，右恒等式取 $\beta\to\beta$，应用要求 $\alpha=\beta\to\beta$，结果即 $\beta\to\beta$，这就是主模板。相反在 $(\lambda i.i\,i)(\lambda x.x)$ 中，内部 $i\,i$ 的两个位置共享同一绑定类型 $T$，要求 $T=T\to U$，出现检查立即失败。后一未规约的纯式无类型，并不妨碍它规约后得到第一式；给定类型下的归约保型不能倒过来推。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 第一处 $i$ 用实例 $p\to p$，使 $i x:p$；第二处 $i$ 用 $q\to q$，使 $i y:q$。因此 $k(i x):q\to r$，全式结果为 $r$。如果给这两处一个同一固定类型，两处各自必须接受 $p$ 与 $q$ 的实参，因此这个类型的输入部分必须既是 $p$ 又是 $q$；这与它们是互异刚性原子矛盾。区别不在于变量对位置的重命名，而在于用共享单型表还是在每处实例化主模板。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** $j$ 没有在主体出现，故展开仍是 $\lambda y.y$，有主类型 $\alpha\to\alpha$，单查这一项会错误放行整个定义块。该语言规定先检查所有定义；$j$ 的右端中 $x$ 同时是函数和实参且共享绑定类型，要求 $T=T\to U$，没有有限类型解。因此块被拒绝。定理 21.2 中“每个右端先有类型”的前提正排除了这个例子。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** $M$ 的函数体就是自由的 $x:p$，因此虽然 $y$ 的类型可以任意选，结果恒为 $p$。应用到 $z:q$ 时必须令输入为 $q$，所以 $M z:p$，不能把结果改成 $q$。定理 21.2 逆向使用的加强步骤依赖副本闭合：它能从每份注解删去普通外部上下文。这里 $x$ 在副本里确实自由，删去 $x:p$ 会让变量规则无法查表，故把结果类型拿出来任填的做法没有根据。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 从左到右第一个 $x$ 是 $i x$ 的自由实参，给定为 $p$；$\lambda x.x$ 的 $x$ 则由它自己的抽象绑定，可先改名为 $w$。第一处恒等式用 $p\to p$，第二处用 $(q\to q)\to(q\to q)$（$q$ 任取），$k$ 用 $p\to(q\to q)\to p$，结果为 $p$。$N$ 有四个应用节点、五个变量叶子和一个抽象节点，共十个。$i$ 的定义有两个节点，被复制两次；$k$ 的定义有三个节点，被复制一次，因此多 $2(2-1)+(3-1)=4$ 个节点。展开可写为
$$
((\lambda u.\lambda v.u)((\lambda a.a)x))((\lambda b.b)(\lambda w.w)).
$$
左边第一个参数组合大小为四，右边组合大小为五，$k$ 的副本大小为三，再加最外两层应用是十四，与节点公式相符。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**习题 22.1 解。** 用初始式 $r\vdash r$ 与 $q\vdash q$ 作第一次 $\otimes R$，得 $r,q\vdash r\otimes q$，该步分割为 $\{r\},\{q\}$。再与 $p\vdash p$ 作第二次 $\otimes R$，分割为 $\{p\},\{r,q\}$，得到 $p,r,q\vdash p\otimes(r\otimes q)$。上下文是多重集，先将左侧的 $p,q$ 用 $\otimes L$ 合成 $p\otimes q$，留下 $r$ 再用一次 $\otimes L$，便得到所求，没有出现任何切。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**习题 22.2 解。** 第一条的前件权为 $e_p$，后件权为 $2e_p$，不等；若从 $p$ 得两份 $p$ 交给两个张量子证明，所做的正是把一次出现复制成两次。第二条前件权为 $e_p+e_q$，后件权为 $e_p$，同样不等；若只用 $p\vdash p$ 却宣称还有可随意丢掉的 $q$，用的是前件一般弱化。这两种操作都不是本章规则。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**习题 22.3 解。** $w(p\multimap p)=0=w(1)$，并且 $w(p\otimes(p\multimap1))=e_p+(0-e_p)=0$，所以两条都权值相等。若第一条可证，由切消去有无切证明。目标为单位与前件类型不同，不能是初始式，非空前件不能做 $1R$；唯一可能末规则是 $\multimap L$。此规则第一个前提须为 $\vdash p$（去掉主公式后剩空前件），但空前件的原子后件无任何末规则。第二条也是无切时只能以 $\otimes R$ 结束，两边都分到空前件，其中第一边又须是 $\vdash p$，同样不可能。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**习题 22.4 解。** 第一份证明的结尾由 $p\vdash p$、$q\vdash q$ 合张量，第二份结尾在前件拆张量，立于 $p,q\vdash q\otimes p$；它是由 $q\vdash q$ 和 $p\vdash p$ 合张量得到的。对两个主规则做降阶，先把第一份证明中的 $q\vdash q$ 按 $q$ 切进第二份的前提，再按 $p$ 切入 $p\vdash p$。被切入的两份都是初始式，对应的资源出现原样留下，两切都可删除，直接保留 $\otimes R$ 得到的 $p,q\vdash q\otimes p$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**习题 22.5 解。** $\vdash p\multimap p$ 来自对 $p\vdash p$ 的 $\multimap R$。另一树用 $\multimap L$，其第一个前提是来自额外的 $p$ 的 $p\vdash p$，第二个前提是接收函数输出的 $p\vdash p$。主切先把第二份证明的第一个前提按原子 $p$ 切入第一份证明的 $p\vdash p$，得到 $p\vdash p$；再按输出原子 $p$ 切进第二份的第二个前提。两切均比原蕴涵简单，且初始式切立即消失，最后只有一份 $p\vdash p$。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**习题 23.1 解。** 由 $y:B\vdash y:B$ 和 $x:A\vdash x:A$，组对得 $x:A,y:B\vdash\langle y,x\rangle:B\otimes A$。拆 $z:A\otimes B$ 后抽象，得到类型 $(A\otimes B)\multimap(B\otimes A)$。应用于 $\langle u,v\rangle$ 后，先做 β 步成 $\mathsf{let}\ (x,y)=\langle u,v\rangle\ \mathsf{in}\langle y,x\rangle$，再拆成 $\langle v,u\rangle$。初始抽象有六个节点，加应用与三节点的输入，共十；β 后七，张量拆包后剩三，减少数各为三与四。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**习题 23.2 解。** 抽象前的体必须具有一个 $x:A$ 的自由声明，并且按引理 23.1 恰使用一次。第一份体出现 $x$ 两次，第二份体一次也没用，故无论选什么类型都不能合法抽象。第三份体用 $x:1$ 作被拆者，拆包体的 $*$ 从空上下文获得，所以整项类型是 $1\multimap1$，并且在单位项上的计算是 $(\lambda x.\mathsf{let}\ *=x\ \mathsf{in}\ *)\,*\longrightarrow\mathsf{let}\ *=*\ \mathsf{in}\ *\longrightarrow *$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**习题 23.3 解。** 给 $f:B\multimap C$、$g:A\multimap B$、$x:A$，先将后两份不交上下文组合成 $g\,x:B$，再与 $f$ 的上下文组合成 $f\,(g\,x):C$。依次解除 $x,g,f$ 得 $(B\multimap C)\multimap((A\multimap B)\multimap(A\multimap C))$。给定三份输入，依次规约最外层可用的 β，体分别变为带参数 $g,x$ 的 $F\,(g\,x)$、带参数 $x$ 的 $F\,(G\,x)$、以及 $F\,(G\,u)$。每次只替换该名字的一个出现，因而从这三个输入各复制的是零份额外副本，只插入一份。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**习题 23.4 解。** 可取
$$
t=\lambda z.\mathsf{let}\ (x,w)=z\ \mathsf{in}\bigl(\mathsf{let}\ *=w\ \mathsf{in}\ x\bigr).
$$
拆出 $x:A,w:1$ 后，单位拆包用 $w$ 作生产者，体只用 $x$，所以外抽象确有指定类型。应用于 $\langle u,*\rangle$，β 后为 $\mathsf{let}\ (x,w)=\langle u,*\rangle\ \mathsf{in}(\mathsf{let}\ *=w\ \mathsf{in}\ x)$；张量步给 $\mathsf{let}\ *=*\ \mathsf{in}\ u$；单位步给 $u$。中间没有任意抛掉 $w$，只有按其单位类型作合法消去。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**习题 23.5 解。** 可令 $x:A,z:A$，则 $\langle x,z\rangle:A\otimes A$。若用一个新的 $w:A$ 代入 $x$，两个分支分别使用 $w$、$z$，上下文 $w:A,z:A$ 合法。若改用 $z$ 自己代入，得到 $\langle z,z\rangle$；自由名字 $z$ 变成两次，不能由同一个只含一次声明的上下文来类型化。这里不是代入的捕获问题（没有绑定），而是两份上下文有共同名字，违背线性应用或组对分割的必要条件。

</div>



## 第二十四章

[返回章末习题](24_additive_linear_rules_and_cut_elimination.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解 24.1。** 将两份 $p\vdash p$ 作为 $\&R$ 的输入，得到 $p\vdash p\mathbin{\&}p$；用 $p\vdash p$ 作 $\&L_1$ 的输入，得到 $p\mathbin{\&}p\vdash p$。若 $p\vdash p\otimes p$ 在新系统可证，则由推论 24.2 的保守性，老的乘法系统也可证明它。然而原乘法系统的资源平衡条件在这里要求 $e_p=2e_p$，不成立。这是对仅含旧公式的结论先作保守性回退之后的反证，不是把旧的资源计数增加给所有含加法的证明。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解 24.2。** 第一棵树以 $p\vdash p$ 开始，用 $\oplus R_1$ 得 $p\vdash p\oplus q$。第二棵树的左分支由 $p\vdash p$ 用 $\oplus R_2$ 得 $p\vdash q\oplus p$，右分支由 $q\vdash q$ 用 $\oplus R_1$ 得 $q\vdash q\oplus p$；再以 $\oplus L$ 合并。原切的两边均以 $p\oplus q$ 为主公式。第一棵树已明示选择 $p$，所以只保持第二棵树的左分支，将初始式 $p\vdash p$ 与它沿 $p$ 切合。这个切直接返回左分支，得到无切 $p\vdash q\oplus p$。丢弃的是用于另一种输入选择的备用论证，不是当前前件里的一份 $q$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解 24.3。** 记 $P$ 为将两份初始式 $p\vdash p$、$q\vdash q$ 用张量右组合的证明。第二棵树的共享两支是 $p\otimes q\vdash q\otimes p$ 及 $p\otimes q\vdash p\otimes q$。切越过 $\&R$ 后，对前一支用 $P$ 得 $p,q\vdash q\otimes p$；可先拆主切，再以 $q\vdash q,p\vdash p$ 作张量右。后一支以初始式为输入，切去时直接回到 $P$，得到 $p,q\vdash p\otimes q$。因此重新用 $\&R$ 得
$$
p,q\vdash(q\otimes p)\mathbin{\&}(p\otimes q).
$$
$\&R$ 的两份证据共享的是同一个上下文，不把这两份上下文相加。虽然 $P$ 的树可在两个分支里各写一遍，结论中仍是 $p,q$ 各一次。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解 24.4。** $0\vdash p$ 由 $0L$，$p\vdash p$ 由初始式，二者用 $\oplus L$ 得 $0\oplus p\vdash p$。由 $p\vdash p$ 用 $\oplus R_2$ 即 $p\vdash0\oplus p$。对 $\top\vdash p$，后件原子没有右引入；前件 $\top$ 又没有左引入，而它不是初始式或 $0L$ 的结论，故不可证。$p\vdash0$ 也不是初始式，其原子前件没有左引入，且没有 $0R$，故不可证。$\top R$ 只让目标 $\top$ 无需证明，$0L$ 只让已经含不可能资源 $0$ 的分支无需证明；两条都不能替普通原子做同样操作。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解 24.5。** 无切树的末规则只能是 $\&R$ 或 $\oplus L$。若是 $\&R$，则必须有 $p\oplus q\vdash p$；该式的唯一末规则为 $\oplus L$，其中一支要证 $q\vdash p$，对于不同原子不可能。若最后是 $\oplus L$，则其中一支要证 $p\vdash p\mathbin{\&}q$；该式只能以 $\&R$ 收尾，又要证 $p\vdash q$，同样不可能。由切消去，不存在别的含切证明挽救任何一支。

</div>

## 第二十五章

[返回章末习题](25_positive_linear_formulas_and_resource_supports.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解 25.1。** 两因子各选 $p$ 或 $q$，四种组合的束为 $2e_p,e_p+e_q,e_q+e_p,2e_q$。中间两束相同，故正规形可写为
$$
(p\otimes p)\oplus\bigl((p\otimes q)\oplus(q\otimes q)\bigr).
$$
$p\oplus q$ 的束只有 $e_p,e_q$，次数总和为一；原公式的每束次数总和为二。$p\otimes q$ 则只有中间的束，缺少两份同类原子的两个束。故三者皆非相互可证。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解 25.2。** 源支撑为 $\{e_p+e_r,e_q+e_r\}$，目标支撑还含 $e_r$。即使某些原子重名，$e_r$ 也只是一个总次数为一的束，不属于只含总次数二的源支撑。所以恰有源到目标的方向可证。倒推时先用 $\otimes L$，得到 $p\oplus q,r$；再用 $\oplus L$ 得 $p,r$ 和 $q,r$ 两分支。前者由两个初始式作 $\otimes R$ 得 $p\otimes r$，选最外析取的第一支。后者同样得 $q\otimes r$，先选内侧析取 $q\otimes r\oplus r$ 的第一支，再选最外析取的第二支。逆向的缺项正是 $e_r$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解 25.3。** $p\oplus0$ 的支撑为 $\{e_p\}$，$q\oplus1$ 的支撑为 $\{e_q,\mathbf 0\}$，所以正规形是 $(p\otimes q)\oplus p$。空前件仅有 $\mathbf 0$，不在该集合，故第一式不可证。对于 $p$ 的前件，用初始式选择第一因子的 $p$，另一边取空上下文并用 $1R$ 后选择第二因子的 $1$ 支，再以 $\otimes R$ 合并。对 $p,q$ 的前件，各分到一边，分别以初始式选择 $p$ 支和 $q$ 支，最后作 $\otimes R$。后两个方向都具有无切证明。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解 25.4。** 若 $n$ 个二选一位置中选择 $p$ 的有 $k$ 个，得到 $k e_p+(n-k)e_q$。从 $k=0$ 到 $n$ 的每个值都能实现，并且由于 $p,q$ 不同，所得束两两不同，故只有 $n+1$ 个束。虽然表达式的选支路径仍有 $2^n$ 条，它们中许多只改变了哪几个位置选 $p$，没有改变 $p$ 的个数。例 25.4 的每个位置用不同的两种原子，所以没有这种合并。定理 25.1 只看确实出现的束，不看一个束出现过多少次。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解 25.5。** 两份 $p\vdash p$ 作为 $\&R$ 的前提就得到 $p\vdash p\mathbin{\&}p$，但它们是同一个前件面对两种要求的准备，并非同时输出两份 $p$。若 $p\mathbin{\&}q\vdash p\otimes q$ 可无切证明，末步若为 $\&L_i$，则需要用单个原子证明 $p\otimes q$，由正片段资源判据不可能；若为 $\otimes R$，这一个带 $\&$ 的前提只能交给一边，另一边要从空前件证明原子，同样不可能。

若末式为 $p\otimes q\vdash p\mathbin{\&}q$，以 $\&R$ 结束须从 $p\otimes q$ 分别得 $p$ 和 $q$，这两式都因多出一份资源而不满足正片段判据；以 $\otimes L$ 结束则先得到 $p,q\vdash p\mathbin{\&}q$，该式只能用 $\&R$，同样有两份不成立的正片段前提。故这些相继式无切不可证，切消去表明一般也不可证。这里正片段判据只用在真正没有 $\&$ 的子问题上，不能替含 $\&$ 的整个相继式决定可证性。

</div>


## 第二十六章

[返回章末习题](26_exponentials_and_two_zone_linear_sequents.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 令可重用区为 $\{p\}$。对每份初始式 $p;p\vdash p$ 用一次 $\mathrm{Copy}$，得两份 $p;\varnothing\vdash p$。张量右规则把空线性区与空线性区相加，并共享同一个可重用区，得到 $p;\varnothing\vdash p\otimes p$。单区中从两份 $p\vdash p$ 得 $p,p\vdash p\otimes p$，用两次 $D_!$ 得 $!p,!p\vdash p\otimes p$，再以 $C_!$ 合为一份 $!p$。前者显式共享许可区，后者在两个子证明都用完之后用受限收缩归并许可。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 从带可重用上下文的初始式 $p;q\vdash q$ 开始。用一次 $!L$，在结论中保留 $p$ 仍属于可重用区，得到 $p;!p,q\vdash q$；这个位置的 $!L$ 前提仍然只需要 $\{p\}\cup\{p\}=\{p\}$。第二次 $!L$ 把最后一份许可移出该区，得 $\varnothing;!p,!p,q\vdash q$。单区平写后先从 $q\vdash q$ 用一次 $W_!$ 得 $!p,q\vdash q$（这是初始式中可重用背景的平写），保留许可的那步 $!L$ 再给一次 $W_!$，移走最后一份许可的那步不改变平写式。若把 $!p$ 换成 $p$，既不能用 $!L$ 把普通资源移回许可区，也不能在单区对 $p$ 用 $W_!$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 取初始式 $!A\vdash !A$。它的前件是完整的叹号前提，可用 $!R$ 得 $!A\vdash !!A$。仍从这个初始式出发，取 $D_!$ 的公式为 $!A$，把前件的 $!A$ 改成 $!!A$ 且后件不变，得 $!!A\vdash !A$。虽然两个独立相继式都成立，但第一次提升时真实前件是 $!A$ 而不是 $A$。由没有叹号的原子初始式不能按这个规则直接得到它的提升。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 将第一份证明用 $!R$ 得 $\Gamma;\varnothing\vdash !B$；将第二份用 $!L$ 得 $\Gamma;\Delta,!B\vdash C$。沿 $!B$ 做切，得到 $\Gamma;\Delta\vdash C$。取 $\Gamma=\{p,p\multimap q\}$。对带此背景的 $p,q$ 各自的初始式做 $\multimap L$，得 $\Gamma;p,p\multimap q\vdash q$；将两次线性出现各用一次 $\mathrm{Copy}$ 消去，得 $\Gamma;\varnothing\vdash q$。另在 $\Gamma\cup\{q\}$ 中用两次 $\mathrm{Copy}$ 取到两份空线性区的 $q$，张量右规则给 $\Gamma\cup\{q\};\varnothing\vdash q\otimes q$。应用刚证明的替换规则即得目标。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 在可重用区 $\{p,q\}$ 里，分别从初始式用 $\mathrm{Copy}$ 取到空线性区的 $p$ 和 $q$，用 $\otimes R$ 得 $\{p,q\};\varnothing\vdash p\otimes q$。这时才用 $!R$，因为整个线性区为空。然后先将 $q$ 用 $!L$ 移到线性区，得 $p;!q\vdash !(p\otimes q)$；再将 $p$ 移出，得 $\varnothing;!p,!q\vdash !(p\otimes q)$。最后用 $\otimes L$ 把这两次线性出现合成一份 $!p\otimes !q$，再平写即题给相继式。提升没有直接作用在仍含一份线性张量资源的步骤上。

</div>

## 第二十七章

[返回章末习题](27_intuitionistic_embedding_and_linear_resource_countermodels.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 翻译是 $!p\multimap(!q\multimap p)$。由初始式 $\{p,q\};p\vdash p$ 和 $\mathrm{Copy}$ 得 $\{p,q\};\varnothing\vdash p$。对 $q$ 用 $!L$、再作 $\multimap R$，得到 $\{p\};\varnothing\vdash !q\multimap p$。对 $p$ 做同样两步，得到 $\varnothing;\varnothing\vdash !p\multimap(!q\multimap p)$。最里层 $q$ 处在可重用区，本来只是可选许可，不需要产生一次线性取用。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 写 $D=!p\oplus !q$、$E=!q\oplus !p$，翻译是 $!D\multimap E$。可重用背景取 $\{D\}$。两支由初始式 $D;!p\vdash !p$、$D;!q\vdash !q$ 分别用 $\oplus R_2$、$\oplus R_1$ 得 $D;!p\vdash E$、$D;!q\vdash E$。线性前件的不同部分恰好是所选分支对应的 $!p$、$!q$，共同部分为空。用 $\oplus L$ 得 $D;D\vdash E$，再由 $\mathrm{Copy}$ 得 $D;\varnothing\vdash E$。最后 $!L$ 移出许可给 $\varnothing;!D\vdash E$，$\multimap R$ 给空前件的翻译。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 第一条读作 $\{1\}+\{1\}=\{2\}\subseteq\{1\}$，第二条读成 $\{1\}\subseteq\{1\}+\{1\}=\{2\}$，均不成立。因此既不能总丢弃一份普通前提，也不能总把一份普通前提同时交给张量两边。若提升不检查前件，便能对初始式 $p\vdash p$ 直接做提升，得到 $p\vdash !p$，而该赋值下读成 $\{1\}\subseteq\varnothing$。所以这个改动确实破坏模型可靠性。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 记 $P=\{1,3\}$、$Q=\{2,4,6\}$。要使 $k+P\subseteq Q$，必须同时有 $k\in Q-1=\{1,3,5\}$、$k\in Q-3=\{-1,1,3\}$，即 $k\in\{1,3\}$。所以 $P\Rightarrow Q=\{1,3\}$，且 $P+(P\Rightarrow Q)=\{2,4,6\}=Q$，所需包含成立。在系统内，用 $p\vdash p$、$q\vdash q$ 作一次 $\multimap L$ 得 $p,p\multimap q\vdash q$，再作一次 $\otimes L$ 把前件两项合成 $p\otimes(p\multimap q)$。这份证明不依赖本题的特定集合值。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 取 $P=\{1\}$、$Q=\{-1\}$。$P+Q=\{0\}$，所以 $!(P+Q)=\{0\}$；然而 $!P=!Q=\varnothing$，故 $!P+!Q=\varnothing$。于是反方向要求的包含 $\{0\}\subseteq\varnothing$ 不成立。两标签相互抵消，可以使合成资源通过提升的集合测试；它们各自不能参与这一许可。第二十六章给出的正方向仍成立，因为来自两份已有许可的推导可以在空线性区构造后提升。

</div>

## 第二十八章

### 乘法证明结构与切换

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 取 $\vdash p^\perp,p$ 与 $\vdash q^\perp,q$，以 $p,q$ 为主公式用张量规则。图的顶点是 $p^\perp,p,T,q,q^\perp$，其中 $T$ 是张量顶点；边为公理边 $p^\perp-p,q-q^\perp$ 及子边 $p-T,T-q$。它正是按上述次序的五顶点路径，连通无圈。此结构没有 par，所以没有要删的子边。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 令张量内部的正负叶为 $p_1,p_1^\perp$，外部为 $p_2,p_2^\perp$。同号编号内的匹配是两条公理边 $(p_1,p_1^\perp),(p_2,p_2^\perp)$，前一条和两条张量子边组成三角，后一条独立。交叉匹配 $(p_1,p_2^\perp),(p_2,p_1^\perp)$ 则把两个外部顶点各挂到一条张量子边的末端，得到树。两者均为五顶点、四边，且两条公理边都连同名对偶原子；如果去掉出现编号，就丢失了区别这两个图的信息。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 代入 $k=4,c=3$，式 (28.2) 给 $t=3,u=2$。顶点数为 $8+3+2=13$，切换边数为 $4+6+2=12$。这些数不充分。例如取三个结论
$$
   p\otimes p^\perp,\quad
        (p\otimes q)\wp q^\perp,\quad
        (p^\perp\otimes r)\wp r^\perp .
$$
让第一个结论内部的两个叶互相匹配，余下的 $p$ 与 $p^\perp$ 配对，$q,r$ 各与其对偶配对。这具有正好上述数字，但第一个结论内的张量、公理三角在任意切换中都不被删掉。所以数字吻合并不消除圈。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 未切换图是三个顶点 $P,p,p^\perp$ 的三角形，$P$ 是 par 根。两种切换分别只保留 $P-p$ 或 $P-p^\perp$ 的子边，公理边 $p-p^\perp$ 始终保留，得到两条三顶点路径。从公理 $\vdash p,p^\perp$ 用一次 par 规则，正是增加根顶点 $P$ 的步骤；进入同一前提的两个公式不需要被分成两份证明。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 自然匹配只有两条互不相交的公理边，无圈而不连通。若有式 (28.1) 的推导，其自然图必须是树；任何允许的匹配在这个结论上都只能把同名对偶原子相接，故不存在推导。因此只要求无圈会把这个没有推导的结构误判为正确。以后若改变逻辑规则，例如允许 Mix，可能改变图判据，但不能在同一个系统里无理由省去连通性。

</div>

## 第二十九章

### 切换树的有限序列化

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 以 $P$ 为 par 顶点、$T$ 为张量根。唯一圈为 $P-p-p^\perp-P$。边 $T-P$ 连接这个圈和其余顶点，因而是桥；边 $T-q$ 及公理边 $q-q^\perp$ 也是桥。删去 $T$ 后，一边是 $\vdash p\wp p^\perp$，由 $p$ 的公理经 par 得到；另一边是 $\vdash q,q^\perp$ 的公理。最后合并主公式 $p\wp p^\perp$ 与 $q$，把 $q^\perp$ 留在上下文，即恢复指定结构。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 唯一圈为 $T-P-p-p^\perp-T$，其中 $T$ 是结论张量根，$P$ 是 par 顶点。删 $P-p$ 边后这个圈被打开，$P-q-q^\perp$ 仍连在主体上，结果是树。反之删 $P-q$ 边，独立的 $q-q^\perp$ 被切走，而主体中的四边圈仍在，所以结果既不连通也不无圈。只看第一张图会放过第二种切换中的障碍。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 一种最后规则引入 $p\otimes q$，前提为 $\vdash p,p^\perp\otimes r,r^\perp$ 与 $\vdash q,q^\perp$；第一份由 $p,r$ 的公理经张量引入 $p^\perp\otimes r$。另一种最后规则引入 $p^\perp\otimes r$，前提为 $\vdash p^\perp,p\otimes q,q^\perp$ 与 $\vdash r,r^\perp$；第一份由 $p,q$ 的公理经张量引入 $p\otimes q$。两份推导都恰用了同名原子的同一匹配，只调换了两个可独立选择的分割顺序。这显示序列化未必唯一。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 结论 par 根删去，留下 $\vdash p\otimes q,p^\perp,q^\perp$，两条公理经张量即得这一结论。重新做 par 时，合并 $p\otimes q$ 与 $p^\perp$，把 $q^\perp$ 留在上下文。对每个原切换，par 根只是挂在 $p\otimes q$ 或 $p^\perp$ 的新叶；原输入图本来是一棵树，添一叶仍是树。这与恢复的推导一致。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 对末规则归纳即可。公理无圈；par 添一叶不造圈；张量的新顶点用两条边连接两份互不相交的前提图中的两个顶点，不可能闭合成圈；Mix 则完全不添边，只取图的无交并。故任一切换无圈。把 $p,q$ 的两份公理用一次 Mix 合起来，得到 $\vdash p,p^\perp,q,q^\perp$，它的图是两条孤立公理边，不连通。这个论证给了新规则下的必要性及一个例子，不证明反向序列化。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** $ac$ 的树路径由 $ab,bc$ 组成，$bd$ 的树路径由 $bc,cd$ 组成。按基顺序 $(ab,bc,cd)$，两列分别是 $(1,1,0)^{\mathsf T}$ 与 $(0,1,1)^{\mathsf T}$；限制到被换边的坐标 $(ab,cd)$，得到二阶单位阵。换后保留边 $bc$，另有 $ac,bd$，组成路径 $a-c-b-d$。各交换路径只含自己的被换边而不含另一项，所以此例中同时交换也不会互相破坏。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** $a$ 到 $y$ 的树路径为 $a-b-c-d-y$，$d$ 到 $x$ 的树路径为 $d-c-b-a-x$；两条路都经过 $ab,cd$，所以 $M$ 的四个条目全为 $1$。对角线条目保证单换成功，非对角线给出 $1\to2\to1$ 的二圈。两项都换时，先删 $ab,cd$，留下 $\{x,a\},\{b,c\},\{d,y\}$ 三个连通分支，再加 $ay,dx$；两条新边都只接首、末分支，中间的 $\{b,c\}$ 仍断开，另四点沿 $x-a-y-d-x$ 成圈。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 非对角线对应的箭头恰是 $1\to2\to3\to1$，没有二圈。任何单项主子矩阵是 $[1]$；任意两个指标中最多留一条箭头，对应的二阶矩阵可把指标重排成对角为 $1$ 的三角阵，均可逆。全选时，每一行恰有两个 $1$，故在 $\mathbb F_2$ 上，$M(1,1,1)^{\mathsf T}=0$，矩阵奇异。因而最小失败集合是 $\{1,2,3\}$。这个例子体现了三项成圈时，单项和成对的交换检查都可能漏掉失败。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 首先只看每个 par 及其两片叶：保留左子边，加上同组两片叶的公理边，得到三顶点路径。外层张量根用两条边接起这两条路径，于是基准图为树。每条备选边连接所属 par 到同组的右叶，在基准树中由本组左子边及本组公理边到达；不经过另一组 par 的边。所以 $M$ 是二阶单位阵，依赖图无箭头，四个主子矩阵（包括空矩阵）通过检验。也可以直接看到每组无论保留哪一边，都仍是一条三顶点路径。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 按定理 30.3 的同一矩阵论证，所求就是三顶点标号有向无环图数。对每对不同顶点去掉双向箭头的情形，则该对可无边、向其中一个方向连边或向另一个方向连边，一共三种。三对独立选择给 $3^3=27$ 个无二圈图。这样的三顶点图若还有圈，只能是经过全部三点的有向三圈。三对全部选边且形成有向三圈恰有两个方向，所以所求为 $27-2=25$。矩阵的非对角条目逐一对应箭头，因而计数没有再除以重排指标的倍数。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 记两份出现为 $p_1,p_1^\perp$ 和 $p_2,p_2^\perp$。切 $p_1,p_2^\perp$ 后，图是路径 $p_1^\perp-p_1-p_2^\perp-p_2$，两个端点仍为外部结论。删去两内点后，用公理边连接 $p_1^\perp$ 与 $p_2$。若反在同一份公理的正负两端之间加切，那两个顶点间的公理边和切边都是常保留边；它们是两条不同的边，合成长度二的圈，不论图的其余部分如何都不会得到树。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 给第一份张量的叶加下标 $L$，第二份张量的叶加下标 $R$。第一份的公理边把 $p_L$ 接到外部叶 $p_L^\perp$，把 $q_L$ 接到 $q_L^\perp$；第二份同样配对，但 $p_R^\perp,q_R^\perp$ 现在在 par 底下。拆去第一份张量根及第二份 par 根，留下原子切 $p_L-p_R^\perp$、$q_L-q_R^\perp$。前者的公理伙伴是 $p_L^\perp$ 与第二份张量的 $p_R$ 叶，后者是 $q_L^\perp$ 与其 $q_R$ 叶。因此最终的结论是左份两个负原子和右份的 $p_R\otimes q_R$，公理边为 $p_L^\perp-p_R$、$q_L^\perp-q_R$。两个原子切的四个内端彼此不同，先消哪一个都得到同样的两条边。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 设张量根是 $t$。原图每次切换都保留 $ta,tb$ 与公理边 $ab$，所以总含三角形 $t-a-b-t$。此外若 par 向 $c$ 保留子边，$d,d'$ 的公理边成为独立分支；另一选择时同样会留下 $c,c'$。改写后，删两旧根，新切为 $ac,bd$，其余三条公理边不变。此时没有 par，唯一切换就是路径
$$
 c'-c-a-b-d-d'.
$$
它是一棵树。因此这个局部改写能把一个不正确的结构变为正确结构；原结构正确推出改写后正确，不能反推原结构正确。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 对 $A$ 的二元联结词个数归纳。原子时就是一条公理边。若 $A=A_1\otimes A_2$，按归纳，两对 $A_i,A_i^\perp$ 按叶位置相配，各自的任一切换都是树。加新的张量根，用两条边接起这两棵树，然后加对偶 par 根；无论 par 保留哪一边，都只添一片叶，仍是树。若 $A$ 顶层是 par，交换 $A$ 和其对偶的角色即可，因为对偶是对合，左右叶位置不变。

切接后，原来结构的 $A$ 中每片叶 $x$，经叶切边到恒等结构的 $A^\perp$ 中同位置的叶，再经恒等结构中的公理边到新的 $A$ 中同位置的叶 $x_{\rm new}$。因此原本的任何公理边都只会在落入旧 $A$ 的端点上接长一段；若两个端点都在旧 $A$，两端都如此延长。辅助图的路径端点判据正好把这些端点换成新的 $A$ 叶，不改变其余配对。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 没有 par，图只有一张，是路径
$$
 p_1^\perp-p_1-p_2^\perp-p_2-p_3^\perp-p_3-p_4^\perp-p_4 .
$$
相邻边交替为公理边和切边，路径两端是仅有的外部叶。先从左消切，依次合成公理边 $p_1^\perp-p_2$、$p_1^\perp-p_3$、$p_1^\perp-p_4$；先从右消切，依次合成 $p_3^\perp-p_4$、$p_2^\perp-p_4$、$p_1^\perp-p_4$。中间的匹配不同，最后均将 $p_1^\perp$ 与 $p_4$ 配对，和直接读取原路径两端一致。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 输入为 $p^\perp\wp p^\perp$，输出为 $p\otimes p$。将输入左叶配输出右叶、输入右叶配输出左叶。在任一切换中，两个输入叶分别由公理边接到输出张量的两片叶；输入 par 根又只接其一，所以图连通且无圈。这个配对与左接左、右接右的恒等网不同。两份交换网复合时，从外部输入左叶出发，先到第一份输出右叶，经叶切边到第二份输入右叶，最后到第二份输出左叶；右叶同理回到右叶。因此平方恰为恒等网。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** $A^\perp$ 是恰有 $n$ 片负叶的全 par 树，$A$ 是恰有 $n$ 片正叶的全张量树。任何公理匹配就是两组叶位置之间的双射，故至多有 $n!$ 种。对任一种双射，切换后的输入树是若干路径的无交并，每条路径恰以一片原子叶为下端：每个内部 par 顶点保留一条子边，且每个顶点至多有一条父边。每条路径于是恰由一条对应的公理边接到输出张量树上，结果是一棵树。所以所有 $n!$ 种均正确。复合时沿叶切边把第一份输出的第 $i$ 个位置接到第二份输入的第 $i$ 个位置。若先用置换 $\sigma$、再用 $\tau$，图的路径从 $i$ 依次经过 $\sigma(i)$、$\tau(\sigma(i))$，故配对为 $\tau\circ\sigma$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 把输入对偶树中的 $p^\perp,q^\perp,r^\perp$ 分别接到输出树中的 $p,q,r$，反向也用同名字的对偶叶相配。两方向的输入对偶树都是全 par，输出树都是全张量；切换后的输入每一分支恰有一片负叶，按上一题的同一理由由一条公理边接上输出树，因此两个网都正确。两方向复合后，每个外部原子沿接口按同名字回到原位置，外部公理配对就是恒等。这表明两个对象同构；公式树一棵先把 $p,q$ 结合，另一棵先把 $q,r$ 结合，仍然不是同一个对象。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** $p\to p$ 的结论为 $p^\perp,p$，恰有一对对偶叶，唯一的匹配是一条公理边，当然是树。$p\to p^\perp$ 的结论为 $p^\perp,p^\perp$，两片叶都为负；$p^\perp\to p$ 的结论为 $p,p$，两片叶都为正。后两者连要求的同名异号配对都不存在，所以映射数都是零，无需做任何切换树检验。第一种虽然得到一个匹配，这里仍检查了它的单边图确实是树。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 若有此网，其输入为 $r^\perp\wp I^\perp$、输出为 $r$。由于 $I^\perp$ 中不含名字 $r$，输入中的 $r^\perp$ 只能和输出中的 $r$ 配对。去掉输入 par 根后，留下这条独立公理边与非空的 $I^\perp$ 部分；后者与前者没有公理边相通。加回输入 par 根时，任一切换只保留一条子边，所以它接不上两个分支，不可能得到连通树。若 $I$ 是一个张量单位，至少必须有从 $r\otimes I$ 到 $r$ 的单位同构，因此不存在这样的单位对象。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 原恒等网的两个结论是 $p^\perp\wp q^\perp$ 与 $p\otimes q$。去掉第一棵树的 par 根，将 $q^\perp$ 与第二棵树包成新的 par 结论，得到外部结论
$$
 p^\perp,\qquad q^\perp\wp(p\otimes q).
$$
公理边仍分别将外部 $p^\perp$ 接到输出张量的 $p$ 叶，将 par 左叶 $q^\perp$ 接到输出张量的 $q$ 叶。逆操作移去输出 par 根，再把 $p^\perp,q^\perp$ 用 par 包回原输入树；叶位置与配对均完全恢复，所以又是原恒等网。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 求值的源是 $(p^\perp\wp q)\otimes p$，靶是 $q$。故它的结论为
$$
 (p\otimes q^\perp)\wp p^\perp,\qquad q .
$$
第一棵树中的 $p$ 接同一棵树的 $p^\perp$，第一棵树中的 $q^\perp$ 接第二棵树的外部 $q$。这是由 $1_{p^\perp\wp q}$ 的网去掉输出 par 根、再把输出中的 $p^\perp$ 与旧输入对偶树 $p\otimes q^\perp$ 包为一个输入 par 所得；恒等网正确，删去切换叶及添一片切换叶都保树，故求值网正确。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 第一次把 $(A\otimes B)\otimes D$ 视为 $(A\otimes B)$ 与 $D$ 的张量，故先移出 $D$，得到 $(A\otimes B)\to D^\perp\wp C$。第二次移出 $B$，得到
$$
 A\to B^\perp\wp(D^\perp\wp C).
$$
对最初输入对偶树，第一步只删去包着 $(A^\perp\wp B^\perp),D^\perp$ 的外层 par 根；第二步再删去包着 $A^\perp,B^\perp$ 的 par 根。每一步只是给输出新添一个 par，最后外围次序为 $B^\perp$、$D^\perp$、$C$。四棵原树 $A^\perp,B^\perp,D^\perp,C$ 内部的叶位置没有移动到别的原树，原公理匹配完全保留。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 去掉原输入 par 后，还有三棵边界树 $p^\perp,q^\perp,C$，其中 $C=p\otimes q$。这时 $q^\perp$ 已经经公理边接到 $C$ 的 $q$ 叶，后者通过子边接到 $C$ 根。若添加新的张量根 $t$，同时用两条边连到 $q^\perp$ 和 $C$ 根，就得到圈
$$
 t-q^\perp-q-C-t .
$$
张量的两条子边在每次切换中都保留，因而该圈不能被切换删去。正确的 par 包装只留两边中的一边，才能在原树上添一叶而不造圈。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 按定义，$\Lambda(\operatorname{ev}_{B,C})=1_{B\multimap C}$。以 $u=f$，对 $\operatorname{ev}_{B,C}$ 用 (33.3) 关于输入的等式，得到
$$
 \Lambda(\operatorname{ev}_{B,C}\circ(f\otimes1_B))
    =1_{B\multimap C}\circ f=f .
$$
这证明给出的网有指定的柯里化。如果另一个网也有同一个柯里化，按 (33.2) 的双射，二者必须是同一个元素；也可对等式两边同时作逆包装，直接恢复同一原子匹配与原边界。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 语言都是单点，故 (34.6) 中各全称条件只检查一个字。$aw=ab$ 的唯一解是 $w=b$，得 $A\backslash C=\{b\}$；$wb=ab$ 的唯一解为 $w=a$，得 $C/B=\{a\}$。$bw=ab$ 的首字母不符，故 $B\backslash C=\varnothing$；$wa=ab$ 的尾字母不符，故 $C/A=\varnothing$。取空字时，拼接结果分别只剩 $a$ 或 $b$，不会等于 $ab$，所以空字不进入任何一个答案。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 两个无切推导为
$$
 \frac{A\Rightarrow A\quad B\Rightarrow B}{A,A\backslash B\Rightarrow B}\ \backslash L,
 \qquad
 \frac{A\Rightarrow A\quad B\Rightarrow B}{B/A,A\Rightarrow B}\ /L .
$$
现在取语言解释 $A=\{a\}$、$B=\{ab\}$，其中 $a\ne b$。左除是 $A\backslash B=\{b\}$，故 $A,A\backslash B$ 的上下文解释为 $\{ab\}$，而 $A\backslash B,A$ 的解释为 $\{ba\}$，不包含于 $B$。由可靠性，交换后那条相继式不能导出。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 对任意候选 $x$，第一式由
$$
 x\le(a\cdot b)\backslash c
 \ \Longleftrightarrow\ a\cdot(b\cdot x)\le c
 \ \Longleftrightarrow\ b\cdot x\le a\backslash c
 \ \Longleftrightarrow\ x\le b\backslash(a\backslash c)
$$
得到。第二式则走
$$
 x\le c/(a\cdot b)
 \ \Longleftrightarrow\ (x\cdot a)\cdot b\le c
 \ \Longleftrightarrow\ x\cdot a\le c/b
 \ \Longleftrightarrow\ x\le(c/b)/a .
$$
相同下界集给同一元素。这些恒等式在每个模型中成立，因此两边朝任一方向写成相继式都有效，由代数完备性得可导。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 先用 $B\Rightarrow B$、$C\Rightarrow C$ 证明 $B,C\Rightarrow B\cdot C$，再与 $A\Rightarrow A$ 用乘积右，得 $A,B,C\Rightarrow A\cdot(B\cdot C)$。分两次在左边依次打包 $A,B$ 与 $A\cdot B,C$，得到所求的相继式。反向先从 $A,B,C$ 在右边依次构造 $A\cdot B$、$(A\cdot B)\cdot C$；在左边先打包 $B,C$，再打包 $A,B\cdot C$。这两份推导均无切，且从头到尾的三个原始输入依次为 $A,B,C$。如果按别的次序排列，字母语言模型能以拼接字区分，故结合律不能替换为交换律。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 削弱可用前提 $A\Rightarrow A$ 反驳：在其后添入 $B$ 得 $A,B\Rightarrow A$，解释 $A=\{a\}$、$B=\{b\}$ 时成了 $\{ab\}\subseteq\{a\}$，不成立。收缩可用两个恒等经 $\cdot R$ 得到的 $A,A\Rightarrow A\cdot A$ 反驳。若收缩掉一个 $A$，就会得到 $A\Rightarrow A\cdot A$，在 $A=\{a\}$ 的解释下要求 $\{a\}\subseteq\{aa\}$，也不成立。两个前提都有实际推导，可靠性因此排除了这两种规则对所有推导的普遍适用性。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 从 $\Gamma,A\Rightarrow B$ 用 $/R$ 得 $\Gamma\Rightarrow B/A$。另用 $/L$ 合成两份右前提，得 $\Delta,B/A,\Lambda,\Theta\Rightarrow C$。对 $B/A$ 切割，结果是 $\Delta,\Gamma,\Lambda,\Theta\Rightarrow C$。消切时先用 $\Lambda\Rightarrow A$ 切入 $\Gamma,A\Rightarrow B$ 最右的 $A$，得 $\Gamma,\Lambda\Rightarrow B$；再把这份证明切入 $\Delta,B,\Theta\Rightarrow C$，得同一结论。新切公式依次是 $A$、$B$，都比 $B/A$ 小，且 $\Lambda$ 没有被插到 $\Gamma$ 之前。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 原来的右结论是 $\Delta,\Lambda,F,\Omega,A\backslash B,\Theta\Rightarrow C$，指定出现并非主要公式 $A\backslash B$。上移后，先将 $\Xi\Rightarrow F$ 切入参数前提 $\Lambda,F,\Omega\Rightarrow A$，得到 $\Lambda,\Xi,\Omega\Rightarrow A$。另一前提 $\Delta,B,\Theta\Rightarrow C$ 保持不变。以新参数前提重做 $\backslash L$，得 $\Delta,\Lambda,\Xi,\Omega,A\backslash B,\Theta\Rightarrow C$。这仍把参数整段留在左除公式前方，且只替换指定的那个 $F$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** $A\Rightarrow A$ 是恒等，由 $/R$ 可得 $\Rightarrow A/A$。对另一式，空前提且后件顶层是右除，反向只可用 $/R$，得到 $A\Rightarrow A\backslash A$。左侧的原子不可拆，右侧只可用 $\backslash R$，得 $A,A\Rightarrow A$。它不是恒等，也没有可用的无切规则，所以搜索失败。作为语义复核，取 $A=\{a\}$，则 $A\backslash A$ 只含空字。没有字 $w$ 使 $wa$ 为空字，故 $(A\backslash A)/A=\varnothing$，而空前提所表示的单位不包含于它。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 必要性用语言模型：把相继式中每个不同的原子解释为一个不同字母的单字语言，$1$ 解释为仅含空字的语言。两边的解释各含恰一个字，按乘积给出的次序拼接。若相继式成立，单点语言包含只能是两个字相同；这是对整个可含除法和切割的演算的可靠性，故额外猜切公式也不能改变必要条件。

充分性从两边的共同原子串出发。按右边公式树的括号把原子串分段：每个原子由相应的恒等给出，单位子树使用空段和 $1R$，每个乘积子树用 $\cdot R$ 拼其两段。于是展开后的前提可导出指定后件。再按原来的左边公式树，在原先单位出现处用 $1L$ 插入单位，按树逐层用 $\cdot L$ 打包相邻两个输入，就恢复原前提。所有步骤无切，没有改变原子出现的先后。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 由 $A\Rightarrow A$ 与 $B\Rightarrow B$ 用 $\backslash L$ 得 $A,A\backslash B\Rightarrow B$，再与一份 $A\Rightarrow A$ 用 $\cdot R$，得到 $A,A\backslash B,A\Rightarrow B\cdot A$。对于另一顺序，取 $A=\{a\}$、$B=\{ab\}$，则 $A\backslash B=\{b\}$。正确次序的前提乘积给字 $aba$；新次序将第二个 $A$ 移到左除之前，给字 $aab$。后件 $B\cdot A$ 的值仅含 $aba$，所以第二个相继式不成立，由可靠性不可导。虽然两边各使用相同数量的输入，位置本身就是资源条件。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 对经典定理 $A\land B\to A$、$A\land B\to B$ 分别必然化，再用方框分配，得 $\Box(A\land B)\to\Box A$、$\Box(A\land B)\to\Box B$，合在一起给正向。反向使用经典定理 $A\to(B\to A\land B)$，在必然化后用两次分配，得到 $\Box A\to(\Box B\to\Box(A\land B))$。所必然化的都是已经证明的蕴涵，并没有从“某处假设 $A$”推出 $\Box A$。多项合取反复用二元式，空合取则是 $\top$；$\Box\top$ 由必然化直接是定理，故与 $\top$ 等价。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 唯一世界没有后继，所有形如 $\Box C$ 的公式都空真。所以 $\Box p$ 真，$\Box(\Box p\to p)$ 亦真。可是 $p$ 假，从而 $\Box p\to p$ 假。Löb 实例的前件和后件分别是 $\Box(\Box p\to p)$ 和 $\Box p$，两者均真，故实例真。这个一世界模型满足有限传递反自反条件，直接展示了 Löb 有效与局部反省式 $\Box p\to p$ 无效可以同时发生。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 令 $p$ 只在 $y$ 真。在 $x$ 的唯一后继 $y$ 上 $p$ 真，故 $x\models\Box p$；但 $y$ 的后继 $z$ 不满足 $p$，故 $y\not\models\Box p$，从而 $x\not\models\Box\Box p$。对 $A=p$，$y$ 满足 $\Box p\to p$（结论本身为真），所以在 $x$ Löb 实例的前件真，而它的后件 $\Box p$ 也真，不是反例。

事实上不必换赋值，只需换实例：令 $B=p\land\Box p$。$B$ 在 $y$ 假，因为其方框项假；$B$ 在 $z$ 也假，因为 $p$ 在 $z$ 假。因此 $y\not\models\Box B$，$y\models\Box B\to B$；根 $x$ 遂满足 $\Box(\Box B\to B)$ 而不满足 $\Box B$。模式 $4$ 的语法推导用到的是适当的 Löb 实例（在命题 36.1 中正是 $B$），并不声称 $A=p$ 的一个实例足够判定整套公理。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 把 $p$ 在所有自然数世界都设为假。每个世界 $n$ 都有后继 $n+1$，所以 $\Box p$ 在处处为假，而 $\Box p\to p$ 在处处为真。于是每个 $n$ 都满足 $\Box(\Box p\to p)$，不满足其结论 $\Box p$，Löb 实例在所有世界都失败。失败的原因是：给定任一个反例后继 $v$，总还有反例后继 $v+1$，定理 36.2 要选的最靠后反例根本不存在。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 取根 $r$，对每个 $m\ge1$ 加入一条含 $m$ 个点的独立臂，点记为 $(m,0),\ldots,(m,m-1)$。根可达每条臂的所有点；同一臂只按下标从小到大可达；不同臂之间不可达。这样的 $R$ 传递且反自反。从 $r$ 开始一旦选了臂 $m$，以后永远在这条有限臂内，因此没有无限路径。但对每个固定 $n$ 可选臂 $m=n$，从根走 $n$ 步，所以 $r\models\Diamond^n\top$。“每个 $n$ 都有一个可用的有限见证”允许见证臂随 $n$ 变化，无法拼成一条共同的无限路径。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 给当前一致族 $\Gamma$ 和准备判断的公式 $A$。若 $\Gamma\cup\{A\}$ 与 $\Gamma\cup\{\neg A\}$ 都不一致，便有定理 $\bigwedge\Gamma\to\neg A$ 与 $\bigwedge\Gamma\to A$，由经典命题推理可推出 $\neg\bigwedge\Gamma$，矛盾。所以每一步都可补一个仍一致的号。给定公式集有限，逐个补完即可。若集合还含 $\neg A$，对它的正号要求 $\neg A$ 成立，负号则要求 $\neg\neg A$ 成立；一致性排除了 $A$ 与 $\neg A$ 同时为真，也排除了 $A$ 与 $\neg A$ 同时为假。故补出的记录符合布尔否定，不会有两个冲突的判断。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 对每个固定 $i$，由 $\Box A_i$ 和模式 $4$ 得 $\Box\Box A_i$，用题 36.1 的方框保合取性得 $\Box(A_i\land\Box A_i)$。再对全部 $i$ 合并这些方框，得到 $\Box\bigwedge_i(A_i\land\Box A_i)$。若 $k=0$，目标为 $\Box\top$，是对定理 $\top$ 必然化。引理 37.1 中，$A_i$ 逐一枚举旧型中已有的方框 $\Box C$ 的内部 $C$；前提是旧型已记录为真的各个 $\Box C$，不是把后继世界的局部事实 $C$ 直接必然化。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 取 $wRv$ 这唯一一条边，令 $p$ 在两世界都假。末端 $v$ 无后继，故其 $p,\Box p,\Box\Box p$ 依次为假、真、真。根 $w$ 上 $p$ 假；因为 $v$ 上 $p$ 假，$w$ 上 $\Box p$ 假；因为 $v$ 上 $\Box p$ 真，$w$ 上 $\Box\Box p$ 真。因此 $\Box\Box p\to\Box p$ 在根反驳。框架传递且反自反，可靠性说明该式不是 $\mathrm{GL}$ 定理。反方向是已证明的模式 $4$，在根恰以前件 $\Box p$ 为假而成立，并不冲突。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 若 $w$ 没有后继，两个方框都真；若有唯一后继 $v$，$p$ 在那里真或假，分别保证第一个或第二个方框真。若某个 $w$ 有两个不同后继，给一个赋 $p$ 真、另一个赋 $p$ 假，则根上两个方框都假。所以给定框架上有效恰对应这个后继数条件。取三点叉形 $wRu,wRv$ 且两叶都无后继，用刚才的混合赋值可得反例，关系传递且反自反。在只含两个世界的反自反关系中，每点最多可达另一个世界，不可能出现两个不同后继，因此三点已最小。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 每个树结点记住原模型中它复制的世界。对每个有待检查的假方框，从其原世界选一个真正反驳内部公式的原后继，复制为一个孩子。沿树边，原型的正方框集严格增大，故最长路径至多 $b$ 条边；每结点最多有 $b$ 个不同的假方框，因而每层最多 $b^\ell$ 点，总数至多 $1+b+\cdots+b^b$，$b=0$ 时只有根。

以严格祖先关系作可达，树框架传递且反自反。对任一树结点和 $S$ 中公式按构造归纳：原子继承原世界的赋值，布尔步骤不变。原世界为真的方框，其内部公式在树中所有严格后代均真，因为原关系传递，每一个复制后代对应一个原后继；原世界为假的方框则具有一个特意保留的孩子反驳它。故所有子公式与原世界一致，根仍反驳 $F$。若只用直接孩子关系，这套逐项真值比较在这里仍可做，但一个有两代后代的结点并不直接可达孙结点，框架便可能不传递，不再保证是 $\mathrm{GL}$ 的有限框架。取严格祖先关系正是为了同时保住框架类别和真值。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 取 $B=q$、$C=\bot$，令 $q$ 在 $w$ 真、在 $v$ 假。于是在 $w$ 的唯一严格后继 $v$ 上，两式都假；在 $w$ 上却一真一假。取 $A(p)=p\lor\Box p$，在 $w$ 两个替换中的方框项均假，因为唯一后继上的内容都假，而未被方框守卫的第一项仍分别取真与假。所以 $A(B)$ 在 $w$ 真，$A(C)$ 在 $w$ 假。只比较严格后继掩盖了这一处直接查询当前世界的出现。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 取 $A(p)=p\to q$，得候选 $\Box(\top\to q)$，在 $\mathrm{GL}$ 中等价于 $B=\Box q$。末端 $u$ 上 $B$ 真，方程的右端 $\Box(B\to q)$ 也因没有后继而真。在 $v$，$u$ 反驳 $q$，所以 $B$ 假；在它的后继 $u$ 上 $B$ 真而 $q$ 假，使 $B\to q$ 假，故方程右端也假。根 $w$ 有同一个严格后继 $u$，因此同样反驳方程两端。这里 $\top\to q$ 的化简发生在方框里，不是把某一点上的假设 $q$ 当作可必然化的定理。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 若 $A(p)=p$，任一不含 $p$ 的公式 $B$ 都满足可证等价式 $B\leftrightarrow B$，所以解存在却不唯一；例如 $\top$、$\bot$ 在无后继的单世界框架上不同值，不能证明相互等价。若 $A(p)=\neg p$，任何候选 $B$ 都要求 $B\leftrightarrow\neg B$ 可证。无后继的单世界是有限传递反自反框架；在唯一一点上，$B$ 必有一个布尔真值，而不管是哪一个，$\neg B$ 都取相反值。因此等价式被反驳，不可能是定理，故无解。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 取 $B=\bot$。没有世界满足 $\bot$，所以任何世界都不满足 $\Diamond\bot$；由完备性 $\mathrm{GL}\vdash\bot\leftrightarrow\Diamond\bot$。写成 $\neg\Box\neg p$ 后，$p$ 有方框守卫，命题 38.3 给唯一性。也可直接看计算：在末端，$\Diamond p$ 因无后继而假，所以任何解在那里必须取假；若一个世界的所有后继都已取假，该世界也没有满足 $p$ 的后继，故也只能取假。按余下高度反推，全部世界的唯一答案就是假。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 令 $q$ 在 $v$ 真、在 $u$ 假，根上赋值随意。由 (38.1) 得 $B=\Box(\top\land q)$，即 $\Box q$。根 $w$ 的唯一后继是 $v$，因此 $w\models B$；但 $v$ 的后继 $u$ 反驳 $q$，所以 $v\not\models B$。于是 $v$ 不满足 $B\land q$，根反驳 $\Box(B\land q)$，不动点等价式失败。证明 38.2 的正向曾从“$A(\top)$ 在 $w$ 的所有后继上成立”进一步推到“$B$ 在每个后继的生成锥内成立”；这里 $u$ 是 $v$ 的后继，却不是 $w$ 的后继，恰好阻断这一步。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 固定 $a$ 时，$b\leftrightarrow\Box\neg a$ 已经不含右侧的 $b$，所以直接得到 $D_b(a)=\Box\neg a$。填回首式，成为 $a\leftrightarrow\Box\neg\Box\neg a$。用定理 38.2，把最外方框的内部的 $a$ 暂换成 $\top$，得到 $B_a=\Box\neg\Box\bot$。又对 $p\leftrightarrow\Box\neg p$，定理 38.2 的解正是 $\Box\bot$，并证明 $\Box\bot\leftrightarrow\Box\neg\Box\bot$。故 $B_a$ 可化为 $\Box\bot$；再将其代入 $D_b$，$B_b=\Box\neg B_a$ 也可化为 $\Box\neg\Box\bot$，从而同为 $\Box\bot$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 以 $z$ 代替 $\Box(p\lor q)$，得 $E(z,q)=\neg z$。槽方程为 $z\leftrightarrow\Box(\neg z\lor q)$；由定理 38.2 得槽解 $\Box(\neg\top\lor q)$，等价于 $\Box q$，故整体解 $B=\neg\Box q$。在两点链的末端，$\Box q$ 真，故 $B$ 假，且 $\neg\Box(B\lor q)$ 也因无后继而假。根的唯一后继使 $q$、$B$ 都假，所以 $\Box q$ 假而 $B$ 真；$\Box(B\lor q)$ 也假，故右端真。两点上的方程都成立。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 以 $x,y$ 分别代替两只最外方框，则 $E(x,y)=x\land\neg y$，槽方程为
$$
 x\leftrightarrow\Box((x\land\neg y)\to q),\qquad
 y\leftrightarrow\Box((x\land\neg y)\land r).
$$
固定 $x$，将 $y$ 暂换成 $\top$，第二式给槽解 $\Box((x\land\neg\top)\land r)$，化为 $\Box\bot$。回填第一条后再把 $x$ 暂换成 $\top$，得 $\Box((\top\land\neg\Box\bot)\to q)$，化为 $\Box(\Box\bot\lor q)$。所以整体解为 $B=\Box(\Box\bot\lor q)\land\neg\Box\bot$。参数 $r$ 并未凭空忽略：它只在第二个槽里与恒假项合取，于是经这个有证明的消元步骤确实从公式上消失。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 若把被替换的方框也写成旧字母 $q$，框架式就成为 $q\lor q$，与 $q$ 同值；再把这个 $q$ 整个当未知槽，原来的外部信息已经混到槽里。误操作把槽方程读成 $q\leftrightarrow\Box(q\land q)$，于是候选为 $\Box\top$，即 $\top$。取只有 $wRv$ 的两点框架，让外部参数 $q$ 在两点均假。根 $w$ 上 $\Box q$ 因其后继 $v$ 使 $q$ 假而为假，故正确候选 $q\lor\Box q$ 在根为假，而 $\top$ 为真。选取新字母不是记号洁癖，而是在句法上保留原本不允许由解算器改变的外部参数。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 在每个 $A_i$ 的公式树上，标记最外面那些包含任意未知变量的方框出现，跨全组用不同的新槽变量统一编号 $z_j$。由守卫条件这些位置覆盖全部未知变量的出现，替换各处整框后得到只含槽变量和外部参数的 $E_i(\bar z,\bar q)$。若第 $j$ 个标记框内部是 $C_j(\bar p,\bar q)$，令其槽满足
$$
 z_j\leftrightarrow\Box C_j(E_1(\bar z,\bar q),\ldots,E_m(\bar z,\bar q),\bar q).
$$
这组方程均以方框开头，由命题 39.1 得槽解 $\bar D$。取 $B_i=E_i(\bar D,\bar q)$，由这些槽等价式换回各标记框，恰好得到 $\mathrm{GL}\vdash B_i\leftrightarrow A_i(\bar B,\bar q)$。

若有两组解，在任一有限传递反自反模型中按剩余高度共同归纳各分量。严格后继上所有分量都已同值时，按引理 38.1 逐个替换未知变量对应的候选，在当前点不改变 $A_i$ 的值；因为每个未知变量都受守卫限制。两组方程于是强迫当前点上的各分量同值。末端没有严格后继，初始步骤也成立。因此两组解在每个框架处处同值，完备性给每对分量的可证等价。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** 底二的遗传表达是 $4=2^{2^1}$，所以换到三是 $3^{3^1}=27$，减一得 $26$。旧序数值是 $\omega^\omega$；底三表示 $26=2\cdot3^2+2\cdot3+2$，新序数值为 $\omega^2\cdot2+\omega\cdot2+2$，其中序数正规形把系数写在各幂的右边；最高指数从 $\omega$ 降到 $2$。若把原来的指数 $2$ 不展开，只写 $3^2-1=8$，算的是另一种换底，不是引理 40.1 所说的保遗传树的变换。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 底三下 $5=3+2$，换到四减一仍是 $5=4+1$；下一步变成底五下的 $5=5^1$；再换到六减一又得 $5$，但它在底六里只是一个数字。于是整数列为 $5,5,5,5,4,3,2,1,0$。四个相等自然数分别被读为 $\omega+2,\omega+1,\omega,5$，最后四个非零正整数已经小于各自底数，就依次读为 $4,3,2,1$。整数相同不表示正规树相同，比较时要记住每项使用的底。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 底三下 $26=2\cdot3^2+2\cdot3+2$ 的指数 $2,1,0$ 已是一位数字，而 $27=3^{3^1}$ 的指数 $3$ 也要展开。换到四分别为 $2\cdot4^2+2\cdot4+2=42$ 和 $4^{4^1}=256$，换到 $\omega$ 分别为 $\omega^2\cdot2+\omega\cdot2+2$ 和 $\omega^\omega$。最高指数比较决定大小：在底四下是 $2<4$，在序数下一样由 $2<\omega$ 决定，低位系数再大也不能补过最高位。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 底数相同就有 $L_{b,b}(m)=m$，非零一步等于 $m\mapsto m-1$；严格下降由 $o_b$ 的严格单调性保证。若跳到大底数 $c>b$，换底可以把整数变得极大，但由 (40.3)，$o_c(L_{b,c}(m))=o_b(m)$。这一步尚未使所用的序数测量发生变化；然后固定 $c$ 再减一，$o_c$ 的严格单调性给下降。证明不需比较两种底下裸整数值的大小，也不要求 $c=b+1$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 当 $0<m_t<b_t$ 时，遗传表达只是这一位数字乘以 $b_t^0$，没有正指数项；任何向上的换底都保持其值。所以一步后为 $m_t-1<b_{t+1}$，不变的个位数条件继续适用，直至零。还需恰好 $m_t$ 次非零步。题 40.1 起点为 $m_0=4$、$b_0=2$，不满足 $m_0<b_0$，并且首步须换一棵非平凡的指数树，实际输出 $26$ 而非 $3$。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** 末项是三个 $\omega^2$，只拿走一个后得 $\gamma=\omega^3\cdot2+\omega^2\cdot2$，取 $\beta=2=1+1$。所以
$$
 \lambda[n]=\omega^3\cdot2+\omega^2\cdot2+\omega n .
$$
其上确界在最后左加部分后再加一个 $\omega^2$，正好是 $\lambda$。若错误地删去整个末项，就会选 $\omega^3\cdot2+\omega n$，上确界为 $\omega^3\cdot2+\omega^2$，严格早于原值 $\omega^3\cdot2+\omega^2\cdot3$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 对 $\omega^{\omega+1}$，末指数是后继 $\omega+1$，前身为 $\omega$，且有限前缀 $\gamma=0$，故第 $n$ 项是 $\omega^\omega n$。对 $\omega^{\omega^2}$，末指数 $\omega^2$ 是极限；先算 $(\omega^2)[n]=\omega n$，再升回外层，得 $\omega^{\omega n}$。第一种换的是最末幂的有限系数；第二种换的是整个指数内部的深度，故不能对两式机械使用一个去幂动作。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 第一个先把三个后继步消掉，得到 $H_\omega(7)=14$；在到达 $\omega$ 时读数已由 $4$ 变到 $7$，再取第 $7$ 项，从序数 $7$ 开始纯走后继步。第二个先消一个后继步，成为 $H_{\omega\cdot2}(5)=20$。最后一个从初始状态就取 $(\omega^2)[4]=\omega\cdot4$，读数仍为 $4$，输出 $H_{\omega\cdot4}(4)=4\cdot2^4=64$。不同的触发位置说明不能把所有极限步一开始都用相同的自然数指标。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** 每走一个后继步，读数恰加一；每走一个极限步，读数不动；最后读出 $H_\alpha(n)$。因此后继次数正等于读数的增量 $H_\alpha(n)-n$。从 $(\omega,2)$ 开始先按 $\omega[2]=2$ 走到 $(2,2)$，然后走到 $(1,3)$、$(0,4)$。前一步是极限步，后两步是后继步；总共三步，而 $H_\omega(2)-2=4-2=2$ 只数后两步。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 固定 $n\ge1$，令 $\alpha=n+1$、$\beta=\omega$。虽 $\alpha<\beta$，却由 (41.4) 得 $H_\alpha(n)=2n+1>2n=H_\beta(n)$。原因是 $\beta$ 的极限换层只取第 $n$ 项 $\omega[n]=n$，它已经落在 $\alpha$ 的下面。即使两种流程后来使用同一递归规则、读数也相同，较大的进入序数仍可能在下一次极限换层时越过另一个进入序数；输出比较不能只看第一步后的序数大小。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 记 $C_k=R_{\mathsf N}(\bar2,D,\bar k)$。每个 $k>0$ 都有根步 $C_k\to D\,\overline{k-1}\,C_{k-1}$：前一指标是第一槽，递归项是第二槽。先化简两个应用的 β 步，第一槽被忽略，第二槽进入 $S$，得 $C_k\to^* S(C_{k-1})$。依次在后继内部这样走，得到 $S(S(S(C_0)))$；最后零规则使 $C_0\to\bar2$，总体为 $\bar5$。可见即使位于后继之下，内部仍允许化简。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 取 $M=\lambda m^{\mathsf N}.\lambda n^{\mathsf N}.R_{\mathsf N}(0,\lambda i^{\mathsf N}.\lambda r^{\mathsf N}.A(r,m),n)$，其中 $A(r,m)$ 表示把闭加法项依次应用到 $r,m$。$m$ 由最外层绑定，内层每轮固定；零步给 $0$，后继步在前一结果 $r$ 上加一个固定 $m$。由第二输入归纳，$M(\bar m,\bar n)$ 化到 $mn$ 的数字（这里逗号写法简记连续应用）。以 $m=3$ 为例，$n=0,1,2$ 的读数依次是 $0,3,6$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 取 $P=\lambda n^{\mathsf N}.R_{\mathsf N}(0,\lambda i^{\mathsf N}.\lambda r^{\mathsf N}.i,n)$。零步回 $0$；后继步得到步项应用到前一指标 $i$ 和递归调用，两个 β 步把调用丢掉，返回 $i$。再取 $\lambda m^{\mathsf N}.\lambda n^{\mathsf N}.R_{\mathsf N}(m,\lambda i^{\mathsf N}.\lambda r^{\mathsf N}.P\,r,n)$。这里第二个递归器每步使用的是旧结果 $r$，不是指标 $i$。从 $2$ 作四次截断前驱，读数依次为 $1,0,0,0$，所以结果为 $\bar0$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** 取 $\lambda f^{A\to A}.\lambda x^A.\lambda n^{\mathsf N}.R_A(x,\lambda i^{\mathsf N}.\lambda r^A.f\,r,n)$；在后一槽拿到的是 $A$ 型的旧状态，若 $A$ 本身是函数型，仍整个交回。具体取 $g_0=\lambda k^{\mathsf N}.0$，$f=\lambda g^B.\lambda k^{\mathsf N}.S(g\,k)$。零步给 $g_0$，第一轮给正规项 $\lambda k^{\mathsf N}.S(0)$，第二轮得到 $\lambda k^{\mathsf N}.S(S(0))$。对任一自然数输入读出 $2$，不是把迭代指标 $2$ 误当作函数的唯一输入。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 先算 $a_1(0)=a_0(1)=2$，而 $a_1(n+1)=a_1(n)+1$，归纳得 $a_1(n)=n+2$。再算 $a_2(0)=a_1(1)=3$，且 $a_2(n+1)=a_2(n)+2$，故 $a_2(n)=2n+3$。这两条公式是在各自固定了第一输入后求出整条数列；外层步要把不断变化的内层旧值作为输入调用上一行，例如 $a_2(n+1)$ 要在 $a_2(n)$ 处求整个 $a_1$。只存 $a_1(0)$ 的数字 $2$ 不能执行这次求值。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** $S(u)$ 没有根化简，任何链都只在 $u$ 的位置化简；反之，$u$ 的任意链也可逐步加同一个外壳 $S$。所以两边的可能链长完全一样。若下标在内部作一步 $t\to t'$，由最长链的定义有 $\ell(t')<\ell(t)$，与另两参数相加便第一分量变小，无需比较项大小。若在后继根规则中递归调用较小下标 $u$，则 $S(u)$ 与 $u$ 的链长相同，第一分量不变；此时靠 $|u|<|S(u)|$ 令第二分量下降。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 简记 $M=\lambda a^{\mathsf N}.\lambda b^{\mathsf N}.a$；可先换名使抽象里的绑定变量不与 $u,u'$ 的自由变量冲突。于是在两个不同参数位置依次走 $M\,u\,u\to M\,u'\,u\to M\,u'\,u'$。这两步都由应用的内部上下文规则允许，没有一步需要先收缩 $M$ 的应用。若先作一次 β，反而改变了要比较的项形状；这里证明的是在原代入后的各复制位置重现同一步，而不是比较两边完整求值。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 以代入记号 $[-/x]$ 表示把 $x$ 替成同类型的某项，设 $z',s',t'$ 分别是三参数代入后的项。代入后的左边仍为 $R_A(z',s',S(t'))$，由后继规则一步到 $s'\,t'\,(R_A(z',s',t'))$，正是先展开再同时在全部原位置代入的右边。若红项在某个抽象里，且代入项的自由名字与该抽象绑定名相同，要先把绑定名及它绑定的出现统一换成新名，再代入；否则原来自由的名字会在右边（也会在左边）被意外捕获。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 取自由变量 $x:\mathsf N$，项 $R_{\mathsf N}(0,\lambda i^{\mathsf N}.\lambda r^{\mathsf N}.S(r),x)$ 是 $\mathsf N$ 型，且所有参数内也没有能走的步。其根下标是变量，不是 $0$，也不是 $S(u)$，所以根步不能走；故为正规项，却不是数字。闭项论证中排除正规递归器的关键是其下标当时也是**闭**的，大小归纳可以用到它；此处自由变量 $x$ 已破坏那个前提，不能引用闭项外形作反证。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 记 $C=\lambda r^{\mathsf N}.0$。三步路线为 $B_2\to(s\,\bar1)B_1\to C B_1\to0$。长路线先作同样两步到 $C B_1$，但不立即作根 β，转而在参数里按 $B_1\to(s\,\bar0)B_0\to C B_0\to0$ 走三步，最后 $C\,0\to0$，共六步。第一条丢了整个 $B_1$，第二条真的算了它（但仍丢掉最里面的 $B_0$）。两条都是合法的完整化简，目标数字相同，步数不必相同。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** $h$ 是外部开公式 $H(u)$ 的编号；$\bar h$ 是内部算术的项，用它替换 $u$ 得到句子 $G=H(\bar h)$。$d(h)$ 是对外部编号 $h$ 执行此代换以后得到的句子编号，因此 $d(h)=\#G$。$\ulcorner G\urcorner$ 则是这个后一个编号的内部数码 $\overline{d(h)}$。公式 $H$ 仍有指定自由位置，而 $G$ 已经封闭，二者的语法不同，不能不经 $d$ 就把原来的开公式编号拿来当作闭句的编号。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** $\mathrm{PA}$ 证明每个数不是零就是某个数的后继。若 $p\le\bar2$ 且非零，写 $p=S(q)$，则 $q\le\bar1$；若 $q$ 非零，又写 $q=S(r)$，得 $r\le\bar0$，所以 $r=0$。于是 $p$ 只能取 $\bar0,\bar1,\bar2$。对三种情况，等号替换可把对应的 $\neg P(\bar i)$ 用到变量 $p$ 上，得有界全称式。这没有处理任何 $p>\bar2$；例如 $P(p)$ 取 $p=\bar3$ 时，三个反证都成立而无界结论为假。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** 对角等价加经典否定给 $T\vdash\neg G\to\operatorname{Prov}_T(\ulcorner G\urcorner)$，所以假设会使 $T$ 证明右边的 $\Sigma_1$ 句。由一致性，$G$ 没有实际证明，否则可在理论内核验标准证明码以推出可证性，与 $G$ 自己断言的否定冲突。故这条 $\Sigma_1$ 句在标准自然数中为假。从“不可能证明 $G$”到“不可能证明 $\neg G$”，靠的正是排除所有此类假 $\Sigma_1$ 定理，而不能只诉诸前一个一致性论证。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 可成立，但要移动边界。若有 $R$ 的证明编号 $n$，就核验 $q<n$ 的全部候选都不是 $\neg R$ 的证明，代入 $p=\bar n$ 后矛盾；$n=0$ 时需核验的区间为空。若有 $\neg R$ 的证明编号 $m$，它只能为 $p>\bar m$ 提供证据 $q=\bar m$，不能用于 $p=\bar m$。因此把有限检查增到全部 $p\le\bar m$，一致性确保这些都不是 $R$ 的证明。二部分（不超过 $m$ 与大于 $m$）再一起覆盖所有候选。严格不等号不改变结论，但不能原样照用上一章的边界拆分。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** 以 $F(x)=\neg\operatorname{Tr}(x)$ 造句子 $G$，使 $T\vdash G\leftrightarrow\neg\operatorname{Tr}(\ulcorner G\urcorner)$。$G$ 是同一算术语言的句子，故假设还给出 $T\vdash G\leftrightarrow\operatorname{Tr}(\ulcorner G\urcorner)$。合并便有一个命题等价于自己的否定：从正向可得其不成立，反向又推出其成立，导致矛盾。若把真值谓词仅放在扩充的另一语言中，却只允许它作用于原来不含该谓词的句子，那么这个 $G$ 不必落在假设范围内，不是这里反证的情形。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 第一桥从 $T\vdash L\to(\Box L\to A)$，用导出条件 1 装入方框，再用条件 2 得 $T\vdash\Box L\to\Box(\Box L\to A)$。第二桥是条件 2 对句子 $\Box L$ 与 $A$ 的实例：$T\vdash\Box(\Box L\to A)\to(\Box\Box L\to\Box A)$。第三桥是条件 3：$T\vdash\Box L\to\Box\Box L$。由同一个 $\Box L$ 可以触发前两项需要的前提，故不用假设 $\Box A\to A$ 就得到 $\Box L\to\Box A$。假设是在下一步才用来消去 $A$ 上的方框。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** 若 $T\vdash A$，则命题逻辑从已证明的结论可推出它在任何前提下都成立，特别是 $T\vdash\Box A\to A$，这里不必先有一份 $\Box A$ 的证明。Löb 的反向说明，$T\vdash\Box A\to A$ 当且仅当 $T\vdash A$。前者是一个固定算术句子在 $T$ 内可证明的断言；“若有一份标准证明则 $A$ 真”是理论外关于 $\mathbb N$ 的条件，可能仅仅因没有实际证明而空真。两者使用的对象和量词不同。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 因 $T\vdash\bot\to G$，条件 1、2 给 $T\vdash\Box\bot\to\Box G$，得 $T\vdash\neg\Box G\to\operatorname{Con}(T)$。另一向，从固定点取 $T\vdash G\to\neg\Box G$，条件 1、2 给 $T\vdash\Box G\to\Box(\neg\Box G)$。条件 3 又给 $T\vdash\Box G\to\Box\Box G$。把否定写成通往 $\bot$ 的蕴涵，对这两份盒内断言用条件 2，就得 $T\vdash\Box G\to\Box\bot$，对换否定即 $\operatorname{Con}(T)\to\neg\Box G$。最后用 $G\leftrightarrow\neg\Box G$ 代回得到双向。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** 若加入 $\neg\operatorname{Con}(T)$ 后矛盾，演绎定理使 $T$ 证明 $\neg\operatorname{Con}(T)\to\bot$，经典命题推理使 $T$ 证明 $\operatorname{Con}(T)$，违背第二不完备。由此得到扩张的一致性，再用一阶完备性取得模型。模型因扩张公理满足 $\exists p\,\operatorname{Prf}_T(p,\ulcorner\bot\urcorner)$。但每个标准 $n$ 都经外部有限检查不合格，且 $\mathrm{PA}$ 证明这一负实例；模型满足这些逐项定理，故没有某个 $\bar n$ 能指到见证。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 经典一阶逻辑给出 $T$ 中排中律实例 $R\lor\neg R$ 的有限证明，见证 $\Box(R\lor\neg R)$ 在标准 $\mathbb N$ 真。Rosser 定理在一致性下排除两个单独句子的实际证明，所以 $\Box R\lor\Box\neg R$ 在标准 $\mathbb N$ 假。这使所述蕴涵在标准模型里失效。如果 $\mathbb N$ 是 $T$ 的模型，则由可靠性它不可在 $T$ 中证明；任意一致的 $T$ 不必以 $\mathbb N$ 为模型，因此不能用同一次标准真值计算直接得到所有这类理论的不可证性。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** 在 $x:X,y:Y$ 下，函数体 $x$ 具有类型 $X$。依次抽象 $y,x$，得到 $Y\to X$ 和 $X\to(Y\to X)$；此时已无项自由变量，先抽象 $Y$ 后抽象 $X$，故 $K:\forall X.\forall Y.(X\to(Y\to X))$。应用到 $A,B$ 两次，结果为 $A\to(B\to A)$。化简先把 $A$ 代进 $\Lambda Y.\lambda x:X.\lambda y:Y.x$（若必要先重命名 $Y$），再把 $B$ 代入，得到 $\lambda x:A.\lambda y:B.x$。两个类型实参都已进入正确的标注位置。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 不能用引入规则去抽象环境中已经自由使用的 $X$；$x:X$ 不是一份对任意新类型都给出的声明。若把同名的新束缚理解为在语法上可用的影蔽，先将它改成新鲜的 $Y$。在 $X,Y;x:X$ 下，体仍是 $x:X$，其声明不含自由的 $Y$；因此在外部上下文 $X;x:X$ 下得 $\Lambda Y.x:\forall Y.X$。这个量词没有绑定结果中的 $X$。它是常返回原有 $x$ 的多态项，不是从每种类型无条件得到该型元素的项。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** 先把 $D$ 中束缚的 $Y$ 改名为不等于 $X,Y$ 的新变量 $Z$，得到 $\forall Z.(X\to Z)$。现在代换自由的 $X$，得到 $\forall Z.(Y\to Z)$，其自由类型变量恰为 $\{Y\}$。如果不改名就写 $\forall Y.(Y\to Y)$，两个 $Y$ 都被量词束缚，原来想代入的自由变量也被错误捕获，所得类型没有任何自由变量。束缚改名必保自由变量集合，故这两个结果甚至不是仅差束缚名字的同一个类型。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** 项 $(I[A])a$ 由 $I[A]:A\to A$ 和 $a:A$ 得整体类型 $A$。先在函数位置作类型规约得到 $(\lambda x:A.x)a$，其中函数和整个项仍分别有型 $A\to A$ 和 $A$；擦除前后都是 $(\lambda x.x)a$。接着用项规约得到 $a:A$，将同一个 $\beta$ 步看在擦除上也从 $(\lambda x.x)a$ 到 $a$。这说明擦除会略去类型实例化一步；它不会把实际的项替换也略掉。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 因 $S:P\to P$ 与 $I:P$，应用 $S\,I$ 良构，结果为 $P$。先收缩外侧项红式得到 $I[P]\,I$；再在函数位置实例化得到 $(\lambda x:P.x)I$；最后收缩应用得到 $I$。这是正规式，因为两个抽象内仅有变量。若尝试 $S\,S$，右边的 $S$ 有型 $P\to P$ 而非要求的 $P$；其定型规则末端是项抽象，类型也不可能变为以全称量词开头的 $P$。两个实参在类型上的资格不同，无矛盾。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 对 $\Omega$ 作根规约，结果又是 $\Omega$（可许束缚改名），可无限重复。因此 $\Omega\notin\mathsf{SN}$。全集 $\mathcal U$ 包含它，而在 $\mathcal U$ 内全体零份集合的交是 $\mathcal U$，故这一空交不是候选集。另取 $s=\lambda x.x\,x$。它没有任何红式，所以强正规，但 $s\,s=\Omega$。这说明即使函数和某个实参分别强正规，它们的拼接也未必如此；箭头候选要看对指定候选域中的每个实参的实际应用，不能只检查函数本身。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 任取 $u\in R$，根红式 $(\lambda x.x)u$ 的根收缩正是 $u$，已属于 $R$。函数体 $x$ 无可规约位置，而 $u\in R$ 保证 $u\in\mathsf{SN}$，所以引理 47.2 可用：若先在实参中规约，后继仍属 $R$，并可用该实参的较小高度继续。于是整个应用也在 $R$，由定义得 $\lambda x.x\in R\Rightarrow R$。光说根红式可以收缩，只说明存在一条步，不能核对收缩结果的候选归属和实参内部的规约。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 若 $x$ 在 $s$ 没有自由出现，则 $s[u/x]=s[u'/x]=s$，其候选归属无需再证，下降来自实参步。若 $x$ 自由出现两次，先把第一份代入的 $u$ 改为 $u'$，再把第二份改掉；这两处原本来自不同变量叶，故互不遮蔽。逐步使用候选集对规约封闭，得到 $s[u'/x]\in R$。反例取 $s=y$ 且 $x\ne y$，$u=\Omega$。根收缩为变量 $y$，但 $(\lambda x.y)\Omega$ 可在实参内部一直走，故原项不强正规。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 固定 $\rho$ 与 $Q$，置 $S=\llbracket Q\rrbracket_\rho$。右式的解释遍历 $Y$ 槽，固定 $X$ 槽为 $S$，因此是 $\bigcap_{R\in\mathfrak C}(S\Rightarrow R)$。把自由的 $X$ 先代为 $Q$，得到 $\forall Y.(Q\to Y)$。在每个 $\rho[Y\mapsto R]$ 下，$Q$ 的解释仍是 $S$，因为没有自由的 $Y$；第二个槽的被解释变量 $Y$ 取值 $R$。所以它也给出同一交集。若 $Q$ 含自由的 $Y$，直接代入不合法，必须先给该量词另取新名字。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** $I[P]\,I$ 先作类型规约成为 $(\lambda x:P.x)I$，再作项规约成为 $I$。前两项的擦除都是 $(\lambda x.x)(\lambda x.x)$，第一步在擦除中不动；第三项擦除为 $\lambda x.x$，第二步擦除为相应的无类型 $\beta$ 步。若只作类型规约，每步删除两个被计数的节点，且类型代入不新增这种节点。因此至多能作 $\lfloor(2m+1)/2\rfloor=m$ 步；节点中没有能形成红式的一对时还可以提前停。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 假设有这个型的闭合项。强正规化给一个正规结果，保型性使它仍有型 $\forall X.X$。最外层只能是 $\Lambda X$，因为没有自由项变量可作头部，而项抽象得到的是箭头。体型为原子 $X$，不能是任一种抽象，也依然没有项变量可作头，矛盾。若没有先把项规约成正规形，原项的外部还可能是一个暂时可规约的应用，单凭一开始没有自由变量不能逐外形排除它。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** 按类型先写 $\Lambda X.\lambda x:X.\lambda y:X$。在已经引入 $x,y$ 处，所需体型仍是 $X\to X$；两个可用头变量都只有原子型 $X$，既不能应用，又不能直接充当箭头型结果，因此必须再加 $\lambda z:X$。此后体型为 $X$，只能用变量头，$x,y,z$ 各自可选且不能再应用。所以三个正规式就是 $\Lambda X.\lambda x:X.\lambda y:X.\lambda z:X$ 后接 $x$、$y$、$z$ 三者之一，忽略束缚改名，无其他外形。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 短式在 $f$ 后不再作项抽象，长写 $\overline{1}$ 的体则是 $\lambda x:X.f\,x$。二者都没有项红式和类型红式，但作为有限语法树显然不同；对一个新鲜的 $x$ 作 $\eta$ 展开，正将短式的 $f$ 改成长式。给定 $A$ 后，短式应用到 $h$ 先规约为 $h$，再应用到 $a$ 得 $h\,a$；长式应用到 $h$ 得 $\lambda x:A.h\,x$，再给 $a$ 后也规约到 $h\,a$。外形不同不影响实际的单次迭代。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 在共同前缀 $\Lambda X.\lambda F:(X\to X)\to X$ 后，可分别接 $F(\lambda x:X.x)$ 与 $F(\lambda x:X.F(\lambda y:X.y))$。两份实参都是 $X\to X$：第一份的体是 $x:X$，第二份的体是以恒等函数为实参而产出 $X$ 的 $F$ 应用。每次发生的应用都以变量 $F$ 作头，未将一个抽象放在函数位置，故都已正规。第二份多了一次 $F$ 应用，有不同语法。正是 $F$ 的箭头域为 $X\to X$，才许可拿一个抽象当实参。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** 两个参数都取型 $\mathsf N$。给定内部的 $X,f:X\to X,x:X$，有 $n[X]f:X\to X$，所以 $n[X]f\,x:X$，再作为 $m[X]f$ 的输入仍得 $X$。抽象回来，结果为 $\mathsf N$。代入 $\overline{2},\overline{1}$ 后，在体内先算 $\overline{1}[X]f\,x\to^{*} f\,x$，再用 $\overline{2}[X]f$ 应用到它，得到 $f(f(f\,x))$。因此闭合结果的长写正规式为 $\Lambda X.\lambda f:X\to X.\lambda x:X.f(f(f\,x))=\overline{3}$。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 箭头关系要求“每一对相关输入有一对相关输出”。若输入关系为空，没有输入对要检查，因此任意已存在的两个合型函数类都满足条件，即便输出关系也空。这里并不保证两边都有函数类，只说对已有的类没有进一步的限制。若输入关系非空，可取其中一对 $(a,b)$；相关的函数 $(f,g)$ 就必须有 $(f\,a,g\,b)$ 落进输出关系。如果输出关系为空，这件事不可能，因而没有任何函数对相关。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 假设有闭合项 $p:\forall X.X$。基本引理使 $(p,p)$ 相关。取任一闭合类型 $U$，例如 $\forall Y.(Y\to Y)$，在全称测试的两侧都用 $U$，关系则选 $R=\varnothing\subseteq\mathsf T(U)\times\mathsf T(U)$。按照全称关系定义就必须有 $([p[U]],[p[U]])\in R$，矛盾。左右类型相同并不把允许的关系收窄到恒等关系；正好可以用空关系来检验这种根本没有输入就试图制造一个 $X$ 的项。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 取 $R_h=\{([a],[h\,a]):[a]\in\mathsf T(U)\}$，以它在两侧分别实例化 $b$ 到 $U,V$。基本引理使所得的 $b[U],b[V]$ 在 $R_h$ 解释的双箭头型下相关。先用 $(x,h\,x)$ 检查外层箭头，再用 $(y,h\,y)$ 检查内层箭头，得到 $(b[U]\,x\,y,\ b[V]\,(h\,x)\,(h\,y))\in R_h$。图关系规定右项类必须等于把 $h$ 应用到左项的结果类，恰给所求等式。整个证明没有判断 $b$ 实际选择哪个输入。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 长写项实例化并应用后分别为 $f^k a$、$g^k(h\,a)$。初始 $k=0$ 时，两边都是 $[h\,a]$。若 $[h(f^k a)]=[g^k(h\,a)]$，把交换假设用在闭合中间值 $f^k a$，得 $[h(f^{k+1}a)]=[g(h(f^k a))]$。应用对项类等价的相容性允许在 $g$ 的参数处使用归纳式，故后者等于 $[g^{k+1}(h\,a)]$。每一步都应使用当前迭代的中间值；只核对一次原始实参 $a$ 不足以支持归纳。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 若有闭合项 $a:U$，用其与 $v$ 的图关系那一对测试。恒返回的定义给 $[h(f\,a)]=[v]$，所以必要条件为 $[g\,v]=[v]$。反向若这一条件成立，对任意 $a$ 同样有 $[h(f\,a)]=[v]=[g(h\,a)]$，故箭头对相关。这个核验对 $f$ 的行为没增加额外要求。若 $\mathsf T(U)$ 为空，根本没有哪对输入可测试，因此任何已有的合型函数对都相关，不对 $g$ 在 $v$ 处的值作限制。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1** 在源上下文长度为 $2$ 时，绑定后的新变量占层号 $2$。在目标上下文长度为 $3$，提升 $\rho^+$ 使原层号 $0,1$ 分别去 $1,2$，并专门把源新层号 $2$ 送到目标新层号 $3$。原项正文的 $x_1$ 是旧函数，因而变为 $x_2$；正文的 $x_2$ 却是源绑定变量，按照新槽规则变为 $x_3$。所以重命名结果为 $\lambda_o(x_2\,x_3)$。这里源层号 $2$ 与目标层号 $2$ 意义不同，不能把同一个数值当成同一变量。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2** 箭头向右结合，先读回域为 $o$ 的首个箭头，创建层号 $1$，把 $r_o(x_1)$ 送入原语义函数。由于它是反射的未知头，应用只留下中立项 $x_0x_1$ 的反射，类型仍为 $o\to o$。第二次读回在新上下文再创建层号 $2$，传入 $r_o(x_2)$；旧头与它已有的参数沿嵌入保持原层号，故得到基型中立项 $(x_0x_1)x_2$。加回两层绑定符，答案是 $\lambda_o\lambda_o((x_0x_1)x_2)$。每次新槽都由该次开始时的上下文长度决定。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 在标准环境，$x_0$ 是未知函数的反射，$x_1$ 是基型中立变量。应用左边的绑定闭包，以恒等嵌入进入同一世界，并把 $r_o(x_1)$ 放在环境末尾当作正文的 $x_2$。第一次（内层）调用 $x_0$ 只能把头和已读参数记录成 $x_0x_1$；第二次仍然是未知头，产生 $x_0(x_0x_1)$。因此正文算完即可丢弃输入绑定的额外环境槽，输出基型语法仍只使用原来的 $x_0,x_1$。两次调用的头都不是闭包正文已知的绑定项，不能发生 β 计算。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** 固定 $\psi:\Gamma\hookrightarrow\Gamma'$、$\theta:\Gamma'\hookrightarrow\Gamma''$，再测试任意 $\rho:\Gamma''\hookrightarrow\Delta$ 与 $a\in V_A(\Delta)$。先后转运的值是 $v((\rho\theta)\psi,a)$，一次沿复合转运的值是 $v(\rho(\theta\psi),a)$，结合律让它们相同。恒等转运同样把 $\rho$ 换成 $\rho\,\mathrm{id}$，不改变结果。对 $W^\psi v$ 的自然性，固定 $\rho':\Gamma'\hookrightarrow\Delta$ 以及 $\chi:\Delta\hookrightarrow E$，从 $v$ 的要求得
$$
W_B^\chi v(\rho'\psi,a)=v(\chi\rho'\psi,W_A^\chi a),
$$
正好是包装后的自然性。所有输出的比较都在余域的当前测试世界中进行。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 老变量 $x_1$ 的值可以属于原环境，但它不是追加的第 $2$ 槽。用它试函数会得到 $x_0x_1$；随后添加绑定只产生 $\lambda_o(x_0x_1)$，正文仍不读绑定参数。正确做法在新环境用 $x_2$ 测试，读回 $\lambda_o(x_0x_2)$。取 $o=\{0,1\}$ 的函数解释，令 $x_0$ 为恒等函数，原变量 $x_1$ 为 $0$。把新参数取 $1$，错误的项返回 $0$，正确项返回 $1$，说明把旧槽拿来试不能近似替代 η 的鲜变量条件。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 外层应用把 $g$ 设为 $\lambda z.z$ 的语义闭包。于是求出的箭头值无论运输到哪个扩展世界，在给出参数 $a$ 后都把这个恒等闭包应用两次；每次只按变量规则返回所给参数，因此最终返回 $a$。读回这一箭头时，闭上下文中的首个新增层号是 $0$，测试参数取 $r_o(x_0)$，读回正文就是 $x_0$。正规形为 $\lambda_o x_0$。这里不需要预先将整个函数语法复制到两处，只需要用相同闭包处理两次语义值。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 对 $f=x_0$，标准值为 $r_{o\to o}(x_0)$，读回用第 $1$ 槽鲜变量，得 $\lambda_o(x_0x_1)$。原来已带绑定的表达式在任意未来嵌入 $\rho$ 及参数 $a$ 下，从弱化环境取得 $W^\rho v$（其中 $v$ 是 $f$ 的值），然后于该未来世界用恒等嵌入应用。恰由 $(W^\rho v)(\mathrm{id},a)=v(\rho,a)$，整族的值与没有外层绑定时一致，故读回同一个 $\lambda_o(x_0x_1)$。此处同值指所有未来世界的同值，并非只对现在环境做了一次试算。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** 从空上下文先放第 $0$ 槽，再放第 $1$ 槽，因此两个项分别是 $\lambda_o\lambda_o x_0$ 与 $\lambda_o\lambda_o x_1$。两者已经是箭头型长正规形，正文在基型上各为中立变量。定理 51.4 的回读保持它们原样，于是判等只须比较两个不同的整数层号，结论是不等价。给绑定变量改名字可以改变打印的字母，却不能把“返回第一个参数”改成“返回第二个参数”；在层号语法里，前一种改动根本不改变语法树。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 在进入源项的外层绑定时，源新变量由第 $1$ 槽送到目标新增的第 $2$ 槽。代入源函数的 $\lambda_o x_1$ 原本在长度 $2$ 的目标上下文里，所以它自己的绑定槽原是 $2$；沿外层绑定弱化以后，内层绑定槽变为 $3$，但原自由第 $1$ 槽不动。得到 $\lambda_o((\lambda_o x_1)x_2)$，其中括号里的绑定并未使用其第 $3$ 槽。内层 β 计算把它应用于外层参数 $x_2$，仍返回自由的 $x_1$，故正规结果为 $\lambda_o x_1$，而非把它改成返回第 $2$ 槽。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 若存在 $\varnothing\vdash t:o$，正确性给同上下文同类型的正规式。在基型这一定是中立项。对中立项语法归纳：变量的头是自己，应用 $e\,n$ 的头仍是 $e$ 的头，故任何有限中立项都有一个处于最左端的合法变量。空上下文没有这样的变量，矛盾。这里即使参数中的 λ 可以引入局部变量，它也不会给最外层的中立头增加槽位。若外部上下文已有一个 $o$ 型变量 $x_0$，它本身就是合法的基型中立项兼正规项，说明空上下文假设实际在最后一步用到了。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 根用 $\omega$ 规则，对每个编号 $n\in\mathbb N$ 产生以 $\exists m\,(m=\bar n+1)$ 为标签的子证明。在其存在节点指定数值见证 $m=n+1$，得到文字叶 $\overline{n+1}=\bar n+1$，它在标准自然数结构里必为真。于是每条分支恰有两条边，树高度为二，虽然第一层无穷分叉。输入根或某个数字编号即可有限计算对应公式与见证，且存在节点之后只允许指定的唯一叶地址。因此完整地址以及标签、规则的返回程序都全停机，这是一棵递归树。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 若存在这样的树，首个存在节点就必须指定某个自然数 $m=k$。其全称子节点需要所有实例 $n\le\bar k$，但编号 $n=k+1$ 的分支是闭文字 $\overline{k+1}\le\bar k$，在标准自然数模型中为假，按规则不能成为证明叶。这个失败对于每一个有限自然数见证 $k$ 都成立，因此没有任何首步选择允许完成树。注意这不是“见证还没搜索到”，而是对任意可能见证都能构造一个明确的失败全称分支。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** 从零编号时，对 $0,1,\ldots,K-1$ 各文字 $n<K$ 均为真，编号 $K$ 是首次失败，文字为 $K<K$。根若使用 $\omega$ 规则，就必须同时给出所有自然数编号的子证明，第 $K$ 项缺失已经让整棵树不合法。对于任意预定的有限检查数 $N$，取 $K\ge N$，就能让前 $N$ 个分支全部通过但全称公式仍为假。因此在不附加统一数学证明的前提下，样本数量增加并没有替代对全部分支的要求。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 在根全称节点按索引 $n$ 进入存在子树；从 $m=0$ 开始，逐个精确计算整数平方并与 $n$ 比较，首个满足条件的 $m$ 作为见证。因为当 $n\ge1$ 时 $m=n$ 必有 $n^2\ge n$，而 $n=0$ 时 $m=0$ 已通过，所以最多尝试 $n+1$ 个整数（含零）就会成功并返回文字证明。这份保守界足以作为程序全停机的证据，不必先计算实数平方根或其最小整数上界。由此所有索引的子树都能递归产生。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** 对任意全称索引 $e$，先问停机 oracle 该程序在自己编号作为输入时是否停止。若答案为是，选择析取左侧，并普通地按步数 $t=0,1,\ldots$ 模拟直到 $H(e,t)$ 成立，再记录这一有限见证；oracle 的肯定答案保证搜索停止。若答案为否，选择右侧，给任意全称索引 $t$ 都可普通有限模拟验证 $\neg H(e,t)$，因此每个子树也能读出。其他地址解析只需有限语法计算。结果是相对于该 oracle 的递归证明树，并不是没有 oracle 的普通递归树，所以与命题 52.2 完全不矛盾。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** 若 $\Gamma$ 真，则由于两前提都保留全部 $\Gamma$，它们也都真。反过来若 $\Gamma$ 假，由两个前提同时真分别推出 $B$ 真和 $C$ 真，从而 $B\land C$ 真；但这个合取本就在 $\Gamma$ 中，会使 $\Gamma$ 真而矛盾。因此前提同时为真恰等价于结论真。证明用到的是后件列表的析取语义以及旧合取仍在列表中，而非假定 $\Gamma$ 的每个公式均真。保留旧公式不仅不破坏规则的正确性，还允许搜索后续需要的其他兼容任务。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** 队列起初只有这一存在公式的任务，计数器为零。依次处理得到见证 $n=0,1,2,3$，追加的文字分别是 $0=3,1=3,2=3,3=3$。前三个文字是假，不能成为公理；不过存在任务每次仍重排回队尾，所以搜索不会因为前三次失败而错误结束。第四次添加 $3=3$ 后，下一节点的真文字检查发现该公理，停止。旧存在公式和先前的假文字都仍在列表中，但相继式只需其中一个公式为真，故那些假文字不影响成为正确的公理叶。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 析取规则一次加入两个公式 $\exists n\,(n=2)$ 与 $\forall n\,(n\ne2)$，无需选择真侧。存在任务先用 $n=0$，加入假文字 $0=2$ 并把计数器一重新排队。全称任务选择编号二的孩子，加入假文字 $2\ne2$。随后存在任务分别尝试 $n=1$ 与 $n=2$，前一文字 $1=2$ 假，后一文字 $2=2$ 真，于是公理检查成功。所有原公式仍保留，因此即使选择了全称公式的反例实例，也不会消除正在寻找存在见证的另一个任务。这正是此搜索不必在析取节点决定真侧的原因。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** 根在全称规则下有每个自然数 $n$ 的子树。该子树开始时唯一待展开的新存在任务为 $\exists m\,(m=\bar n)$，依序尝试 $m=0,1,\ldots,n$，在第 $n+1$ 次尝试得到真文字并成为公理。连同首个全称展开，这条分支恰需要 $n+2$ 条边；每个固定 $n$ 给有限长度，但其集合无任何统一的有限上界。所有分支最终停止，因此整树仍良基。单公式系统若事先选出见证 $m=n$ 可将高度压到二，这里无上界的是规定的规范逐次搜索，而不是所有可能的证明。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 首次全称展开选择 $n=0$，留下存在公式 $\exists m\,((m=0)\land(m<0))$，它为假。存在任务每次用当前计数器 $m=0,1,\ldots$ 添加一个假合取；每当该合取任务得到处理，选向 $m<0$ 的孩子。这一文字无论见证自然数为何都为假。原全称、存在及所有保留下来的合取亦为假，所以从不出现真文字。存在任务一直重新排队且公平运行，故队列无法结束，并得到一条无穷路径。这条路径上每个局部规则均可有限核验，但它见证树不良基，因而整树不能成为合法证明。递归性仅保证能计算各有限地址的信息，不提供全树终止的证书。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** $P(A)=\{p,r\},N(A)=\{r\}$；$P(B)=\{p\},N(B)=\{q\}$。故 $P_*=\{p\},N_*=\varnothing$，允许文字只有 $p$。左式因 $r\lor\neg r$ 恒真等价于 $p$，每份满足 $A$ 的赋值都令 $p=1$。因此所有合取支 $T_v$ 均为 $p$，析取得 $I_{\rm D}=p$。左式蕴含它，它又蕴含 $p\lor\neg q$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 在 $A$ 真时 $p=q=1$，所以右式由其左析取 $p$ 保证为真。两边正极性集合为 $P(A)=\{p,q\},P(B)=\{p\}$，负极性集合为 $N(A)=\varnothing,N(B)=\{q\}$。故允许文字为 $p$，虽 $q$ 是共同变量，却仅在左正出现、右负出现，其正负方向均不能作为共有方向使用。插值式可直接取 $I=p$，而任何允许出现的文字都无法涉及 $q$。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 若 $A$ 可满足且 $B$ 非恒真，可分别取 $v(A)=1,w(B)=0$。引理 54.2 会给一个允许的区分文字，但允许集为空，这直接矛盾。故必有 $A$ 无满足赋值或 $B$ 无反赋值。第一种情形取 $I=\bot$，有 $A\models\bot\models B$；第二种取 $I=\top$，有 $A\models\top\models B$。若两种同时成立，任一常元都可作插值。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 允许文字为 $p,q$。左式只有赋值 $(1,1)$ 满足，产生唯一合取支 $p\land q$，故 $I_{\rm D}=p\land q$。右式只有 $(0,0)$ 反驳，产生唯一析取支 $p\lor q$，故 $I_{\rm C}=p\lor q$。例如赋值 $(1,0)$ 使前者假后者真，因此不等价。取 $I=p$，得到 $p\land q\models p\models p\lor q$；在 $(1,0)$ 和 $(0,1)$ 分别见证两次蕴含的反向都不成立。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 左式等价于 $\neg p$，其正极性为 $\{r\}$，负极性为 $\{p,r\}$；右式正极性为 $\{q\}$，负极性为 $\{p\}$。允许文字仅 $\neg p$。左边的每个满足赋值令 $p=0$，相应合取支均为 $\neg p$，故 $I_{\rm D}=\neg p$；右边每份反赋值令 $p=1,q=0$，相应析取支亦仅 $\neg p$，故 $I_{\rm C}=\neg p$。此式只负出现 $p$，将 $p$ 从 $1$ 降至 $0$ 不降低公式真值，即恰是对变量 $p$ 的反单调性。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 两个左输入子句标注均 $\bot$，右输入 $\neg p$ 标注 $\top$。首先在 $y$ 上对 $y,\neg y\lor p$ 归结得到 $p$，因 $y\in Y$ 标注
$$
I_p=\bot\lor\bot=\bot .
$$
然后在共同枢轴 $p$ 上将 $p,\neg p$ 归结为空，得 $I_\square=(\neg p\land\bot)\lor(p\land\top)=p$。左式令 $y$ 真并要求 $\neg y\lor p$ 真，故必须 $p$ 真；右式直接令 $p$ 假，故 $p$ 是准确的分离函数。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 左输入 $p\lor q$ 标注 $\bot$，两个右输入 $\neg p,\neg q$ 各标注 $\top$。在共同枢轴 $p$ 对左输入与 $\neg p$ 归结出 $q$，单调标注 $I_q=\bot\lor(p\land\top)=p$。再对 $q,\neg q$ 归结出空子句，得
$$
I_\square=I_q\lor(q\land\top)=p\lor q .
$$
所得式与左式相同，在右式的唯一共同变量赋值 $(p,q)=(0,0)$ 下为假，符合分离要求，并且只使用正共同变量。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** 正枢轴前提 $p$ 是右输入，$I_1=\top$；负枢轴前提 $\neg p$ 是左输入，$I_2=\bot$。一般标注为
$$
(\neg p\land\top)\lor(p\land\bot)=\neg p,
$$
正确。若强行按单调规则计算，则 $I_1\lor(p\land I_2)=\top$。它虽然由左式蕴含，却不满足 $B\models\neg I_\square$，因为 $B$ 在 $p=1$ 时真而 $\neg\top$ 假。事实上单调规则中的叶子不变量已经失败：左输入 $\neg p$ 的正向左投影为空，标注又是假，所以 $A$ 不蕴含其析取。题例违背了定理 55.3 的两侧极性假设。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 一般抽取的二元门至多 $8+5+3\cdot4=25$ 道，共同变量的输入否定最多三道。满足单调极性时，二元门至多 $8+5+2\cdot4=21$ 道，没有否定门。父节点在有向无环证明图中可以同时有多个子节点，这些子节点引用父标注已经建立的同一个电路输出，不需要复制父子电路内部的门。因此这些界按归结节点出现次数计算，而非按展开后的公式树计数。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 两个左子句在 $y$ 上归结得 $p$，标注 $\bot\lor\bot=\bot$；两个右子句在 $z$ 上归结得 $\neg p$，标注 $\top\land\top=\top$。第三次归结在 $p$ 上得到空子句。一般标注
$$
(\neg p\land\bot)\lor(p\land\top)
$$
化简为 $p$；单调标注 $\bot\lor(p\land\top)$ 同样化简为 $p$。左式因 $y,\neg y$ 不可能同时真而蕴含 $p$，右式因 $z,\neg z$ 不可能同时真而蕴含 $\neg p$。故两种分离函数语义相同且正确，单调表达式还省去了输入否定与一个合取。

</div>

## 第五十六章

[返回第五十六章习题](56_gentzen_cut_elimination_for_single_succedent_sequents.md#习题)

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** 由 $\Gamma,p,r\Rightarrow p$ 作 $\land L$ 得 $\Gamma\Rightarrow p$。$\Gamma\Rightarrow q$ 是恒等初始式，合起来由 $\land R$ 得 $\Gamma\Rightarrow F$。第二棵树由 $\Gamma,F,p,q\Rightarrow q$ 和 $\Gamma,F,p,q\Rightarrow p$ 作 $\land R$，再以 $F$ 为主公式作 $\land L$，得到 $\Gamma,F\Rightarrow q\land p$。

先把切移到第二棵树的 $\land L$ 上方，以扩大背景的第一棵树去掉前提中保留的 $F$。新结论为 $\Gamma,p,q\Rightarrow q\land p$，可以直接由各自的恒等初始式接 $\land R$。接下来以 $\Gamma,q\Rightarrow p$ 为第一前提，在 $p$ 上切，得到 $\Gamma,q\Rightarrow q\land p$。最后原本要用 $\Gamma\Rightarrow q$ 在 $q$ 上切，但是 $q\in\Gamma$，所以这一步的第二前提本来就是 $\Gamma\Rightarrow q\land p$。无切树可直接用 $\Gamma\Rightarrow q$ 的恒等式与 $\Gamma\Rightarrow p$ 的左合取树作一次 $\land R$。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 先由 $\land L$ 从 $p\land r$ 得 $\Gamma\Rightarrow p$，再由 $\lor R_1$ 得 $\Gamma\Rightarrow p\lor q$。右树第一支在背景 $\Gamma,F,p$ 中，$p$ 的恒等初始式与 $\Gamma,F,p,s\Rightarrow s$ 的恒等初始式，以 $p\to s$ 作 $\to L$ 得 $\Gamma,F,p\Rightarrow s$。第二支同样用 $q\to s$，从 $\Gamma,F,q\Rightarrow q$ 和 $\Gamma,F,q,s\Rightarrow s$ 得 $\Gamma,F,q\Rightarrow s$，两支用 $\lor L$ 合起。

左树选择的是 $p$，故主切只需要第一支。清去其中的 $F$ 后，$\Gamma,p\Rightarrow s$ 仍用 $p\to s$ 和两条恒等初始式。再切入提供 $p$ 的树。所得无切树可以直接写成以 $p\to s$ 作末步 $\to L$，第一前提 $\Gamma\Rightarrow p$ 由 $\land L$ 取得，第二前提 $\Gamma,s\Rightarrow s$ 是恒等初始式。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** 记 $J=p\to q$、$H=p\to J$，$\Gamma=\{p,H\}$。在集合演算中，由 $\Gamma,J\Rightarrow p$ 与 $\Gamma,J,q\Rightarrow q$ 的恒等式，以 $J$ 作 $\to L$ 得 $\Gamma,J\Rightarrow q$。再与恒等式 $\Gamma\Rightarrow p$ 一起，以 $H$ 作 $\to L$ 得 $\Gamma\Rightarrow q$。两次供应 $p$ 都可以查询同一份背景。

在多重集演算中，先用 $p\Rightarrow p$ 和 $q\Rightarrow q$ 作 $\to L$，得到 $p,J\Rightarrow q$。以另一片 $p\Rightarrow p$ 为第一前提，以刚得的 $p,J\Rightarrow q$ 为第二前提，处理主公式 $H$。结论的前件为 $p,p,H$，两份 $p$ 分别来自两次前提供给。最后作一次收缩，得到 $p,H\Rightarrow q$。若采用前提列，可先用相邻交换把两份 $p$ 放在一起。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** 第一棵树从恒等式 $\Gamma\Rightarrow P(a)$ 经 $\exists R$ 得到 $F$。第二棵树令 $C=\exists xQ(x)$。在 $\Gamma,F,P(b)$ 中，从全称假设取实例 $P(b)\to Q(b)$，以它作 $\to L$，由 $P(b)$ 和以 $Q(b)$ 为后件的恒等支得到 $Q(b)$，再用 $\exists R$ 得到 $C$。把实例规则和 $\exists L$ 接回，第二树的结论为 $\Gamma,F\Rightarrow C$。

先把同级切推入第二树的 $\exists L$ 前提，得到 $\Gamma,P(b)\Rightarrow C$。由于 $b$ 是鲜参数，代换 $b\mapsto a$ 后得 $\Gamma,P(a)\Rightarrow C$。此时切公式降为原子 $P(a)$，其提供者是第一树的原始前提 $\Gamma\Rightarrow P(a)$。因为 $P(a)$ 已属于 $\Gamma$，右前提就是所求的 $\Gamma\Rightarrow C$。参数 $b$ 只是在读存在前提时引入的名字，代换步骤在后件 $C$ 没有需要修改的出现。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** 第二棵树取不在 $\Gamma,F,C$ 中出现的参数 $c$，从恒等式 $\Gamma,F,P(c)\lor Q(c)\Rightarrow F$ 用 $\lor R_2$ 得到后件 $C$，再在 $F$ 上作 $\exists L$ 得 $\Gamma,F\Rightarrow C$。第一树末步的本征参数 $a$ 对 $\Gamma,F$ 是鲜的。若在该末步上方换入第二棵树，新的后件是 $C=P(a)\lor F$，其中出现 $a$，所以无法用同一参数重接 $\exists L$。先在第一树的前提改用一个还避开第二树的参数 $b$，得到 $\Gamma,P(b)\Rightarrow F$。把第二树的背景增为 $\Gamma,P(b),F$ 后在 $F$ 上切，因第一树换成了较矮的子树，可得无切前提 $\Gamma,P(b)\Rightarrow C$。此时 $b$ 不在 $\Gamma,C$ 中，接 $\exists L$ 合法，结论为 $\Gamma\Rightarrow C$。

例如，取 $\Gamma'=\{\forall xP(x)\}$。$\Gamma',P(f(a))\Rightarrow\top$ 是右初始式，从它用 $\forall L$ 得 $\Gamma'\Rightarrow\top$。树中 $P(f(a))$ 在末相继式里没有字面出现，它是子公式 $P(x)$ 的代换实例。

</div>

## 第五十七章

[返回第五十七章习题](57_classical_single_sided_first_order_cut_elimination.md#习题)

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**练习 57.1 题解。** 对偶为 $\bar F=\exists x(\neg P(x)\land\neg Q(x))$。从根向上读，先在 $F$ 上使用全称规则，以未在 $\{F,\bar F\}$ 出现的 $a$ 加入 $P(a)\lor Q(a)$。接着在 $\bar F$ 上用同一个 $a$ 作存在见证，加入 $\neg P(a)\land\neg Q(a)$。拆析取给两个正文字，拆合取给两条分支。一支加入 $\neg P(a)$，与 $P(a)$ 闭合；另一支加入 $\neg Q(a)$，与 $Q(a)$ 闭合。在全称步检查鲜性，在存在步使用已有参数没有鲜性要求。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**练习 57.2 题解。** $\Gamma,F$ 的末步读 $p\land q$，给出 $\Gamma,F,p$ 与 $\Gamma,F,q$ 两支。第一支因 $\bar p,p$ 闭合。第二支可拆 $\bar q\lor p$，加入 $\bar q,p$ 后闭合。另一棵树的末步读 $\bar F=\bar p\lor\bar q$，其前提为 $\Gamma,\bar F,\bar p,\bar q$。拆 $q\lor p$，加入 $q,p$ 即可闭合该支。

清除两边保留的公式后得到 $\Gamma,p$、$\Gamma,q$ 和 $\Gamma,\bar p,\bar q$。先以 $\Gamma,\bar q$ 为背景切 $p$，相继式为
$$
\frac{\Gamma,\bar q,p\qquad\Gamma,\bar q,\bar p}{\Gamma,\bar q}.
$$
因为 $\bar p$ 已在背景中，第二棵树本身就是这一步的结论。这一步遇到的 $\bar p$ 正是用于闭合提供 $p$ 那支的文字。再以 $\Gamma,q$ 与 $\Gamma,\bar q$ 切 $q$。得到的端相继式 $\Gamma$ 也可直接拆 $q\lor p$，用其中的 $p$ 与原有 $\bar p$ 闭合。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**练习 57.3 题解。** 记 $G=\exists x(\neg P(x)\lor\neg Q(x))$、$K=P(t)\land Q(t)$。在 $D$ 中，$\Gamma,F,P(a)$ 可从 $G$ 以 $a$ 作见证，拆实例后得到 $\neg P(a)$ 并闭合。接全称规则得到 $\Gamma,F$。在 $E$ 中，从 $\Gamma,\bar F$ 以项 $t$ 展开 $\bar F$，加入 $\neg P(t)$。拆 $K$ 后，$P(t)$ 支立即闭合。$Q(t)$ 支在 $G$ 上取 $t$，再拆实例获得 $\neg Q(t)$，同样闭合。

把保留式清去，分别得到 $\Gamma,P(a)$ 与 $\Gamma,\neg P(t)$。对前者作 $a\mapsto t$，可在一对文字 $P(t),\neg P(t)$ 上作级数为零的切。直接证明 $\Gamma$ 时可以先用项 $t$ 展开 $G$，拆析取使同一支含 $\neg P(t),\neg Q(t)$，再拆 $K$，两个分支分别被 $P(t)$ 和 $Q(t)$ 闭合。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**练习 57.4 题解。** 两次存在展开得到
$$
\neg P(c)\lor P(f(c)),\qquad
\neg P(f(c))\lor P(f(f(c))).
$$
它们进入同一个相继式，因为首次展开保留了存在句。依次拆开两项析取后，相继式同时含 $P(f(c))$ 与 $\neg P(f(c))$，所以是初始式。反向接回两个析取步和两个存在步便得到无切证明。

第一条可被 $P(c)$ 真而 $P(f(c))$ 假的命题赋值证伪。第二条可被 $P(f(c))$ 真而 $P(f(f(c)))$ 假的赋值证伪。两条析取的析取则含一对相反文字，故是命题重言式。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**练习 57.5 题解。** 违规步骤把 $\Gamma=\{\neg P(a),\forall x P(x)\}$ 当作全称规则的结论，再用 $a$ 作本征参数。声称的前提 $\Gamma,P(a)$ 的确是初始式，但结论在 $\neg P(a)$ 中已经出现该参数。取两元素域 $\{0,1\}$，令 $a$ 指 $0$，且 $P$ 的解释为 $\{0\}$。由于 $P(0)$ 真，$\neg P(a)$ 假；由于 $P(1)$ 假，$\forall x P(x)$ 也假。因此结论无效。

</div>

## 第五十八章

[返回第五十八章习题](58_godel_gentzen_negative_translation.md#习题)

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**练习 58.1 题解。** 由对析取的翻译及负文字的翻译，
$$
F^N=\forall x\neg\bigl(\neg\neg\neg P(f(x),z)\land\neg\neg Q(x,z)\bigr).
$$
若先翻译，接下来把 $\forall x$ 改成 $\forall y$ 并把原 $x$ 的绑定出现改成 $y$。把自由的 $z$ 换为 $f(x)$，所得为
$$
\forall y\neg\bigl(\neg\neg\neg P(f(y),f(x))\land\neg\neg Q(y,f(x))\bigr).
$$
若先代换，则先将源公式改名，得到 $\forall y(P(f(y),f(x))\lor\neg Q(y,f(x)))$，按同一翻译表读出完全相同的目标公式。两次结果的 $x$ 都只在代入项中自由出现；若把 $f(x)$ 直接写入原 $\forall x$ 的范围，反而改变了这一点。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**练习 58.2 题解。** $F^N=\forall x(\neg\neg P(x)\land\neg Q(x))$。对偶为 $\exists x(\neg P(x)\lor Q(x))$，故
$$
(\bar F)^N
=\neg\forall x\neg\neg\bigl(\neg\neg P(x)\land\neg\neg\neg Q(x)\bigr).
$$
令 $D(x)=\neg\neg P(x)\land\neg\neg\neg Q(x)$。$D(x)$ 是两个否定的合取，故稳定；因此 $\neg\neg D(x)\leftrightarrow D(x)$，正向由稳定性，反向由双否定引入。否定的稳定性给出 $\neg\neg\neg Q(x)\to\neg Q(x)$，而反向仍是双否定引入，这就是三重否定缩成一重的位置。逐点组合两次等价即有 $\neg\neg D(x)\leftrightarrow (\neg\neg P(x)\land\neg Q(x))$。用任意鲜参数实例化后重作全称概括，得到两个全称式的双向蕴涵。取否定时将各方向的蕴涵与相应反驳复合，即得 $(\bar F)^N\leftrightarrow\neg F^N$。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**练习 58.3 题解。** 从 $\{E\}$ 向上读，以 $c$ 展开存在式后，拆析取而加入 $\neg P(c)$ 与 $\forall yP(y)$。以未出现在当前相继式中的 $a$ 展开全称式，得到 $P(a)$。再用 $a$ 展开保留的 $E$、拆所得析取，加入 $\neg P(a)$（全称项仍保留），与 $P(a)$ 组成初始式。反向接回就是无切树。$a$ 的鲜性只在全称规则处检查，它在第二次存在展开时已经是可用项。

记 $U=\forall y\neg\neg P(y)$，$D(x)=\neg\neg P(x)\land\neg U$。存在式的翻译为 $\neg\forall x\neg\neg D(x)$。假设 $h:\forall x\neg\neg D(x)$。对每个鲜参数 $a$，由 $h$ 得 $\neg\neg D(a)$；$D(a)$ 是稳定的合取，因此由它取第一分量得 $\neg\neg P(a)$，于是概括得 $U$。把 $h$ 在 $c$ 处实例化并再次使用稳定性，取第二分量得 $\neg U$，故有矛盾，解除 $h$ 即得译式。

取两元素结构 $\{0,1\}$，令 $c$ 指 $0$，$P$ 的外延为 $\{0\}$。$\neg P(c)$ 和 $\forall yP(y)$ 都是假，因此 $c$ 不是见证；元素 $1$ 却因 $\neg P(1)$ 为真而见证该存在式。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**练习 58.4 题解。** 给定 $d:\neg\neg\forall xP(x)$，任选鲜参数 $a$。若有 $h:\neg P(a)$，则从任意 $g:\forall xP(x)$ 通过在 $a$ 处实例化并应用 $h$ 得到矛盾，所以 $h$ 给出 $\neg\forall xP(x)$，与 $d$ 矛盾。因此 $\neg\neg P(a)$ 成立，解除 $h$ 后可全称概括。

对于所给模型，原子强制随 $n$ 单调增加，且处处不强制 $\bot$。否定 $\neg V$ 在世界 $n$ 被强制，当且仅当没有扩展世界 $m\ge n$ 强制 $V$。所以没有世界强制 $\neg P(k)$，因为总有更大的 $m>k$；从而每个世界都强制 $\neg\neg P(k)$。这对所有未来世界及其中每个域元素都成立，故每个世界都强制 $\forall x\neg\neg P(x)$。另一方面，每个世界 $m$ 都不强制 $P(m)$，没有世界强制 $\forall xP(x)$，于是每个世界都强制 $\neg\forall xP(x)$，没有世界强制 $\neg\neg\forall xP(x)$。因此逆式在根处即失败。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**练习 58.5 题解。** 两个译式依次为 $\forall x(\neg\neg P(x)\land\neg\neg Q(x))$ 与 $\neg\forall x\neg\neg P(x)$。由第一式在鲜参数 $a$ 处实例化并取左投影得 $\neg\neg P(a)$，再概括为 $\forall x\neg\neg P(x)$，恰与第二式相冲突。原来的第二译式没有自由的 $a$，所以概括合法。

经典端相继式含 $\exists x(\neg P(x)\lor\neg Q(x))$ 与 $\forall xP(x)$。先在后者用鲜参数 $a$ 添入 $P(a)$，再在前者用同一 $a$ 添入 $\neg P(a)\lor\neg Q(a)$ 并拆开它。初始式由 $P(a),\neg P(a)$ 闭合。这里正负两次读取必须对齐在同一个 $a$ 上；译式证明里，同一个 $a$ 的左投影则被用于产生第二译式所否定的普遍结论。

</div>

## 第五十九章

[返回第五十九章习题](59_harrop_disjunction_and_existence_extraction.md#习题)

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**练习 59.1 题解。** $\neg\exists xP(x)$ 是 Harrop 式，因为它是以 $\bot$ 为后件的蕴涵。$\forall x(P(x)\lor q)$ 不是，量词体不符合语法。第三式是，其蕴涵前件可以任意，后件由原子、$\top$、合取与全称组成。$\exists x\bot$ 不是，最外层是存在量词。前者到 $\bot$ 的方向可从带 $\bot$ 的矛盾左叶出发，用以鲜参数为见证的 $\exists L$ 得到 $\exists x\bot\Rightarrow\bot$。反方向 $\bot\Rightarrow\exists x\bot$ 直接是矛盾左叶。故有 Harrop 等价式并不意味着公式本身是 Harrop 式；语法是在应用引理 59.2 的具体推导上检查的。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**练习 59.2 题解。** 写 $\Delta=\Gamma,q\land r$、$\Lambda=\Delta,q,r$。在 $\Lambda,s$ 中由恒等叶取得 $s$，作 $\lor R_1$ 得 $\Lambda,s\Rightarrow s\lor u$。把它与恒等叶 $\Lambda\Rightarrow r$ 接为 $r\to s$ 的 $\to L$，得到 $\Lambda\Rightarrow s\lor u$。以 $q\land r$ 接 $\land L$ 得 $\Delta\Rightarrow s\lor u$，再与恒等叶 $\Gamma\Rightarrow p$ 接成 $p\to(q\land r)$ 的 $\to L$，得到所求。根向叶的目标路径正如题面所列。

抽取时，两片提供 $p$、$r$ 的恒等叶均原样保留；目标路径沿两次 $\to L$ 的第二前提上行。在 $\lor R_1$ 直接取 $\Lambda,s\Rightarrow s$，再以新后件 $s$ 依次接回两次蕴涵和一次合取的左规则（从叶向根顺序为 $\to L,\land L,\to L$），得到 $\Gamma\Rightarrow s$ 的无切树。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**练习 59.3 题解。** 依次从两个全称式在 $c$ 处添入 $\neg R(c)\to\exists xP(x)$ 和 $\neg R(c)$。在扩大背景中，以 $\neg R(c)$ 的恒等式为第一前提、以增入 $\exists xP(x)$ 后的恒等式为第二前提作 $\to L$，再接回两步 $\forall L$。这给出目标的无切树。在 $\to L$ 处，继承后件的前提新增了存在式，所以无法用引理 59.2 保持 Harrop 前件；实际上第一个全称前提已经因蕴涵的后件而不是 Harrop 式。

取域 $\{0,1\}$，令 $c$ 指 $0$，$R$ 的外延为空，$P$ 的外延为 $\{1\}$。每个保留参数若有出现，都令其指 $0$，每个自由变量也赋 $0$。两条全称前提均真，因为 $R$ 从不成立而确有一个 $P$ 对象。任何项在这个签名中只能是 $c$、参数或变量，因而都被解释为 $0$，$P(t)$ 假。这个经典反模型排除了任何相应的直觉主义推导。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**练习 59.4 题解。** 从 $\Rightarrow H\to(A\lor B)$ 弱化得到 $H\Rightarrow H\to(A\lor B)$。另以 $H\Rightarrow H$ 和 $H,H\to(A\lor B),A\lor B\Rightarrow A\lor B$ 的恒等式为基础，用 $\to L$ 给出 $H,H\to(A\lor B)\Rightarrow A\lor B$；给第一前提补上左主公式使之符合定义 56.1。切去蕴涵后得到 $H\Rightarrow A\lor B$，再消切。定理 59.3 给予 $H\Rightarrow A$ 或 $H\Rightarrow B$ 的无切树，接一次 $\to R$ 即得对应的无前提蕴涵。

反模型取根 $w$ 和两个互不可比的最大世界 $u,v$，$p$ 在 $u,v$ 都被强制而在 $w$ 不被强制，$q$ 只在 $u$ 被强制，$r$ 只在 $v$ 被强制。每个 $w$ 的扩展中，若有 $p$ 就有 $q\lor r$，所以 $w$ 强制 $p\to(q\lor r)$。$v$ 表明 $w$ 不强制 $p\to q$，$u$ 表明 $w$ 不强制 $p\to r$，故在根处不强制后件析取。以根自身作为扩展就能证伪题中的内部蕴涵。外部推断要求原蕴涵已经有一棵无前提证明；模型里的一次局部强制并不提供这样的证明。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**练习 59.5 题解。** 用推论 59.5 抽取外层存在见证 $s$，得到 $\Gamma\Rightarrow\exists y(A(s,y)\lor B(s,y))$ 的无切树。$s$ 是闭项，剩余后件仍是原签名的句子，可以再次用推论 59.5，取得闭项 $t$ 和 $\Gamma\Rightarrow A(s,t)\lor B(s,t)$ 的无切树。在此树应用定理 59.3 的析取结论，得到同一前件下的一支。两项先从外层存在规则抽取，后一条析取抽取并不更换其任何项，故结果只用一次抽取所得的同一对 $s,t$。没有声称这对项同时证明另一支，也没有声称见证唯一。

</div>

## 第六十章

[返回第六十章习题](60_horn_forward_closures_and_cut_free_certificates.md#习题)

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**练习 60.1 题解。** 第零轮只有 $P(c)$。从这一个事实出发，各轮首次新添的原子依次是
$$
Q(f(c)),\qquad R(f(c)),\qquad P(f(f(c))),\qquad Q(f(f(f(c)))).
$$
这是因为每个原子至多触发一条规则，产生的原子又只在这条链向前走一步。形式地，对轮次归纳，旧原子能产生的后件要么早已出现，要么是上一轮新原子的唯一后继。所问轮次因此分别是第三轮和第四轮。有限支持取 $P(c)$，并取所列链上四条规则实例：第一种规则分别在 $c,f(f(c))$ 处，第二种、第三种规则都在 $f(c)$ 处代入。按所列顺序正向应用即同时证出两个目标。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**练习 60.2 题解。** 所需规则为 $(P(c)\land R(d))\to S(f(c,d))$。令 $\Delta$ 为 $T$ 加上 $\forall y((P(c)\land R(y))\to S(f(c,y)))$ 和这条闭规则。两个恒等叶 $\Delta\Rightarrow P(c)$、$\Delta\Rightarrow R(d)$ 经 $\land R$ 给出规则体。另有 $\Delta,S(f(c,d))\Rightarrow S(f(c,d))$ 的恒等叶，两边以闭规则为主公式作 $\to L$。从根向叶的方向，两次 $\forall L$ 先代入 $x=c$、再代入 $y=d$，接回证明的方向与此相反。所有 $P$ 与 $R$ 原子只来自最初的两条事实；$P(d)$、$R(c)$ 均不在闭包中，而得到 $S(f(d,c))$ 的规则恰需它们，故不能添这个头原子。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**练习 60.3 题解。** 只含 $P(c)$ 时，没有事实的项最外是 $f$，所以没有一条全称规则的实例可以第一次触发。闭项结构里 $P$ 的外延就是 $\{c\}$，而 $f(c)$ 是与 $c$ 不同的项，所问原子为假。把事实换成 $P(f(f(c)))$ 后，先后在 $f(c)$ 和 $c$ 处实例化规则，可以从 $P(f(f(c)))$ 得 $P(f(c))$ 再得 $P(c)$。取新事实和这两条规则就是有限支持。对轮次归纳，所有取得的项只能由当前某项去掉最外层的一个 $f$ 得到，所以外延恰为这三个项；$P(f(f(f(c))))$ 在反模型中为假，不可证。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**练习 60.4 题解。** 闭项恰好是 $d$ 个常量，每个元数为 $a(P)$ 的关系有 $d^{a(P)}$ 个闭原子；元数为零时相应计数是 $1$。故总数 $M=\sum_P d^{a(P)}$。严格增大的轮次至少加入一个此前没有的原子，至多有 $M-|C_0(I)|$ 个可加入；一旦某轮不再增加，递推右边的输入没有变化，此后均固定。例子取常量 $c$ 和 $P_0,\ldots,P_m$，事实 $P_0(c)$，规则 $P_{j-1}(c)\to P_j(c)$（$1\le j\le m$）。在第 $k\le m$ 轮恰有 $P_0(c),\ldots,P_k(c)$，可直接从递推式归纳。因而 $C_0$ 有一个原子，接下来严格增加 $m=M-1$ 次。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**练习 60.5 题解。** 从目标向上，在保留的 $\forall xP(x)$ 上先用 $f(c)$ 再用 $c$，前件最终含 $P(f(c)),P(c)$，以 $P(c)$ 的恒等叶闭合。没有根上的无量词前件，因此 $I(D)=\{P(f(c)),P(c)\}$。对任意无切树，代换后的 $I(D')$ 仅有事实，故 $C_\infty(I(D'))=I(D')$。定理 60.4 要求 $P(c)$ 属于其中，不能漏掉；反之可直接用 $c$ 作一次 $\forall L$ 而不读取 $f(c)$。所以读取次数是树的性质，必要性则要考察是否连任何可用的有限支持都不能省略该实例；本例只对 $P(c)$ 有这种必要性。

</div>

## 第六十一章

[返回第六十一章习题](61_quantified_cuts_and_exponential_horn_proof_size.md#习题)

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**练习 61.1 题解。** 深度零是 $H_2$ 在 $c$ 处的实例，其头为 $P_2(c)$。深度一是 $H_1$ 在 $f_0(c)$ 与 $f_1(c)$ 处的实例，其头为 $P_1(f_0(c))$ 和 $P_1(f_1(c))$。深度二是 $U_0$ 在下列四个项处的实例：
$$
f_0(f_0(c)),\quad f_1(f_0(c)),\quad f_0(f_1(c)),\quad f_1(f_1(c)).
$$
第二项最后追加的位是 $1$，第三项是 $0$，两者最外面的函数符号不同。四条事实在第零轮作为原子加入，两个深度一的规则首次可触发是在由第零轮到第一轮的更新；深度零的一条规则在由第一轮到第二轮的更新中首次可触发。这些顺序在那七条实例构成的子集内成立，在全体实例闭包中也不能更早，因为每个相关头只有唯一的生成规则。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**练习 61.2 题解。** 在第 $i$ 层从 $P_i(t)$ 唯一能回读到规则 $H_i$ 的 $t$ 实例，其两条前件都变成 $P_{i-1}(f(t))$。因此从 $P_n(c)$ 回溯，必须记录 $H_n$ 的 $c$ 实例、$H_{n-1}$ 的 $f(c)$ 实例，依此向下直到 $H_1$ 的 $f^{n-1}(c)$ 实例，最后还需事实 $P_0(f^n(c))$。这些共 $n+1$ 条，因关系符号不同而互不重复。反过来，仅用这 $n+1$ 条便可从底至顶正向得到结果：同一原子在闭包中出现一次就使合取的两个位置都真。但一棵用 $\land R$ 展开的树可能含两个相同的子树，支持集不计重复。因此这里求出的是实例集大小，不是所有树的最小节点数。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**练习 61.3 题解。** 令 $A=P_{i-1}(f_0(a))\land P_{i-1}(f_1(a))$，$B=P_i(a)$，$\Delta=T_n,U_{i-1},A\to B$。第一前提 $\Delta\Rightarrow A$ 用两片恒等叶各接一次 $\forall L$，再接 $\land R$；第二前提是恒等叶 $\Delta,B\Rightarrow B$。经 $\to L$ 得 $\Delta\Rightarrow B$，再接读取 $H_i$ 的 $\forall L$ 与最后的 $\forall R$。若用 $P_{i-1}(f_0(a))$ 和 $P_{i-1}(f_1(a))$ 代替 $U_{i-1}$ 且最后仍保留这两个假设，那么 $a$ 出现在全称引入规则的结论前件中，违反鲜性，故不能原样概括。计算得每棵局部树九个节点，连接它还需要一切；$n=2$ 时加首叶及最后的实例化和切共 $1+2(9+1)+3=24$ 个节点的上界。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**练习 61.4 题解。** 以 $b$ 个符号组成的字记录逐步读出的项。每个长度为 $k$ 的字给出不同的项，检查最外函数符号再递归检查它的输入即可把字读回。每一个头原子仍要求唯一的生成规则，其 $b$ 个前件都在闭包中，所以从目标必须读出第 $k$ 层的 $b^k$ 条实例，一直到深度 $n$ 的事实层。下界是
$$
\sum_{k=0}^n b^k=\frac{b^{n+1}-1}{b-1}.
$$
量词切构造里，局部树的 $b$ 个左前件各用一片恒等叶和一个实例步，共 $2b$ 个节点；合成二元括号树要 $b-1$ 个 $\land R$。再添一片证明头原子的恒等叶、一个 $\to L$、一个读取规则的 $\forall L$ 和一个概括的 $\forall R$，局部共 $3b+3$ 个节点。并入既有树需再添一个切，首叶和最后读目标的连接仍共四个节点，所以总数至多 $n(3b+4)+4$。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**练习 61.5 题解。** 记 $w|k$ 为 $w$ 的长度 $k$ 前缀，令恰好
$$
P_{n-k}(t_{w|k})\qquad(0\le k\le n)
$$
这些闭原子为假，其余为真。假事实仅是最后的 $P_0(t_w)$，已被删去，剩余事实都真。若一条规则的头是假而层数大于零，写成 $P_{n-k}(t_{w|k})$，则 $k<n$，生成该头的唯一实例以 $t_{w|k}$ 代入。它有一个前件为 $P_{n-k-1}(t_{w|(k+1)})$，由赋值约定为假，所以该规则仍真。头为真的规则也都真。这涵盖全部剩余实例，而空前缀对应的 $P_n(c)$ 假。$n=0$ 时没有规则，需要删去的事实正是目标，赋值仍成立。

</div>

## 第六十二章

[返回第六十二章习题](62_finite_congruence_closure_and_ground_equality.md#习题)

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**练习 62.1 题解。** 表内八个项最后分成
$$
\{a,b\},\qquad \{c,f(a),f(b)\},\qquad
\{d,g(c,c),g(f(a),c)\}.
$$
先由 $a=b$ 用 $f$ 的函数同余得 $f(a)=f(b)$，再与输入 $f(b)=c$ 用传递性得到 $f(a)=c$。现在用 $g$ 的函数同余，第一分量采用 $f(a)=c$，第二分量采用 $c=c$，得到 $g(f(a),c)=g(c,c)$；与输入 $g(c,c)=d$ 作传递即得所求。列出的三个类已经对表中仅有的两个 $f$ 项和两个 $g$ 项封闭，类间没有更多同函数对可触发，故确是最终分区。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**练习 62.2 题解。** 两个结构都取域 $\{0,1\}$、$a=0,b=1$。令第一个结构的 $f$ 为常值 $1$ 的函数，则 $f(a)=f(b)=b$；令第二个的 $f$ 为常值 $0$ 的函数，则 $f(a)=f(b)=a\ne b$。因此共同函数值并未被固定为某一给定的常量值。若允许第三个元素 $2$，令 $f$ 恒取 $2$，它还可以与两个常量都异值。函数同余只让相同输入必须同值输出，题面并未给它施加相反方向或指定输出的约束。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**练习 62.3 题解。** 写 $\sim_S,\sim_{S'}$ 表示两次闭包。$\sim_{S'}$ 限制到 $S$ 仍为含 $E$ 的项表同余，因为 $S$ 内要检验的同函数项在 $S'$ 内也检验。由最小性有 $\sim_S\subseteq(\sim_{S'})|_S$。反过来，定理 62.4 为 $S$ 给出一个真正的完整签名模型，它满足 $E$ 且分开 $\sim_S$ 中的所有不同类。它也能解释新增的项，不需要这些项出现在原表才能求值。由于 $\sim_{S'}$ 合并的项对在任何满足 $E$ 的模型中都同值，该模型中原来分开的各对不能被 $\sim_{S'}$ 合并，故反方向也成立。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**练习 62.4 题解。** 单个不等式已经要求两个不同元素，故最少两个；取 $a=0,b=1,c=0$ 达到下界。没有输入等式时，这三项在同余闭包中分属三个类，要求三个类都分开就需要至少三个元素；取 $a=0,b=1,c=2$ 达到下界。第一种要求允许本来未被等式强迫同值的项在个别模型里偶然同值；第二种恰好禁止所有这种偶然同值。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**练习 62.5 题解。** 在 $S_0$ 上，外层 $h$ 的两个输入 $f(a),f(b)$ 都未记录，所以虽然 $a,b$ 已合并，也没有一步能令两条 $h$ 项同类。它们却在每个满足 $a=b$ 的结构中都同值，因为先可把相等输入交给 $f$，再把相等输出交给 $h$。最小修复是添加正好缺失的两个子项 $f(a),f(b)$；它们自己的子项 $a,b$ 已经在表里。先由 $a=b$ 合并 $f(a),f(b)$，再合并 $h(f(a)),h(f(b))$。漏结论的原因是表未对子项封闭，不是函数同余规则不可靠。

</div>

## 第六十三章

[返回第六十三章习题](63_ground_horn_equality_and_joint_closure.md#习题)

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**练习 63.1 题解。** 先记录三个事实。由 $a=b$ 和 $P(a)$ 替换得 $P(b)$，触发第一条规则给 $f(a)=b$。由 $a=b$ 用函数同余得 $f(a)=f(b)$，结合 $f(a)=b$、$b=a$ 得 $f(b)=a$。因此 $Q(f(b))$ 可替换成 $Q(a)$，触发第二条规则得到 $R(f(a))$。用第一条规则所得的 $f(a)=b$ 替换成 $R(b)$，最后触发禁止规则。函数同余的那次合并可以提前，但关系规则必须等到相应的体已由记录证成才可使用。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**练习 63.2 题解。** 从 $P(b)$ 和 $f(a)=b$ 得 $P(f(a))$，触发规则后得 $Q(a)$。取域 $\{0,1\}$，解释 $a=0,b=1$、$f$ 恒取 $1$，$P=\{1\}$，$Q=\{0\}$。两个事实都真，已给的蕴涵体与头也都真，但 $Q(b)$ 假。这既反驳后者的蕴含，也给出新增禁止规则 $Q(b)\to\bot$ 后的模型。若改为单独增加 $Q(a)\to\bot$，则它所禁止的原子已经由原理论推出，所以不可满足。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**练习 63.3 题解。** 初始化的 $V$ 中只有 $P(a)$。按定义，虽然 $a,b$ 已合并，若还没有做原子替换，$P(b)$ 的查询值仍是假；$Q(a)$ 也不在集合中。因此扫描任一条规则都不改变 $V$，先后顺序无关。之后只做替换至多加入 $P(b)$，无法加入新谓词 $R$。合法的后续是：用 $P(b)$ 触发第一条规则，加入 $Q(b)$；以 $a=b$ 加入 $Q(a)$；触发第二条规则得 $R(a)$，再加 $R(b)$。此时唯一等价类为 $\{a,b\}$，$P,Q,R$ 各在两个项都真，没有进一步变化。这说明用未规范化的原子集记状态时，查询须和更新约定一致，不能一次扫描后就声称闭包。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**练习 63.4 题解。** 取域 $\{0,1\}$，$a=0$，$f$ 恒取 $1$，$Q=\{0\}$，$P=\{1\}$。事实 $Q(a),P(f(a))$ 都真，但 $P(a)$ 假，原规则体因而为假，模型满足该规则且 $Q(f(a))$ 假。增加 $Q(a)\to P(a)$ 后，由事实 $Q(a)$ 加入 $P(a)$，原规则体现在全真，合并 $a,f(a)$；这个合并允许把真原子 $Q(a)$ 替换成 $Q(f(a))$。两次规则使用和最后的替换，都是在每个模型中保持真的推断。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**练习 63.5 题解。** 空体等式规则无需前提，都在饱和前把 $E$ 的两端合并；除此之外，只剩函数同余可改变等式分区，禁止规则只会改变标记。故饱和等式关系包含 $E$、对项表封闭；逐步归纳，任何含 $E$ 的项表同余也都包含这个过程中每次增加的等式对。两方向一起表明结果恰为最小项表同余。具体的禁止规则恰在其体中的 $s=t$ 已被合并时触发，因此当且仅当 $N$ 有同类项对时报冲突，与推论 62.5 一致。查询禁止规则体只要比较两端所在类，不使用任何非等号原子；所以 $V$ 从头至尾为空，仍不能省略对禁止规则条件的比较。

</div>

## 第六十四章

[返回第六十四章习题](64_universal_horn_finite_stages_and_term_quotients.md#习题)

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**练习 64.1 题解。** 第零层只有项 $c$。两条规则在 $x=c$ 的实例均含 $f(c)$，故这一层只纳入事实 $P(c)$，查不到 $Q(c)$。第一层纳入 $P(c)\to P(f(c))$ 和 $P(f(c))\to Q(c)$；正向应用两条规则即可得到目标，不需第二层的项。查询 $Q(c)$ 本身确实只含零层项，但中间证据 $P(f(c))$ 不是零层原子。这就是只看端点项深会少算一层的原因。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**练习 64.2 题解。** 第 $n$ 层的 $P$ 原子恰为 $P(f^j(c))$（$0\le j\le n$）：从 $P(c)$ 开始，可依编号顺序使用 $n$ 个留在表内的后继实例；表中没有其他闭项。每层都没有头为 $Q$ 的规则或事实，所以从无 $Q$ 原子的初值不可能加入 $Q(c)$。每层也都可满足，因而两种成功条件均未出现。对逐层过程而言，某几次没加入一种原子本身不证明以后也不加入；本题的否定答案由另一个论证给出：在自然数域上令 $c=0,f(k)=k+1$，$P$ 为全域，$Q$ 为空。这满足理论并反驳 $Q(c)$。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**练习 64.3 题解。** 当 $n<k$ 时，新事实含深度 $k$ 的项而未进入 $T_n$。仍可使用例题 64.5 的循环模型：域 $\{0,\ldots,n\}$，$c=0$，$f$ 循环前进。第 $k$ 层纳入新等式 $f^k(c)=c$，同层也纳入禁止规则在 $x=f^{k-1}(c)$ 的实例，因为其代入项深度为 $k-1$，体内的最大深度为 $k$。事实使该规则体真，故报冲突。由早期模型的存在，第 $k$ 层恰为首次冲突。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**练习 64.4 题解。** 所有闭项均为 $f^j(a)$ 或 $f^j(b)$。第零层有 $a=b$。对 $j=1$，$f(a)=b=a$ 由输入与传递性得出，又因 $a=b$ 有 $f(b)=f(a)$。若已在第 $j-1$ 层证明 $f^{j-1}(a)=f^{j-1}(b)=a$，则第 $j$ 层的函数同余得到 $f^j(a)=f^j(b)=f(a)$；当 $j\ge2$ 时，旧等式 $f(a)=a$ 已在该层可用，所以两项都等于 $a$。连同 $j=0$ 的情况，这就在第 $j$ 层证明了所查等式；若 $j>0$，任何更浅的项表连查询项本身也未全部纳入。所有闭项最终同类，商域因而只有一个元素，自然满足令 $a,b$ 同值的两个事实。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**练习 64.5 题解。** 若无正元函数，每个闭项都是某个常量，深度为零；因此每层的项表完全相同。对每条全称规则的每个变量，只需用某个常量代入，所得项仍是常量，所以全部闭实例已经属于 $T_0$，从而每层实例集相同。计算一次联合闭包即可：若报冲突，则不可满足且每个闭原子均被语义蕴含；若不报冲突，按定理 64.3 得到模型，用同余或 $V$ 回答闭原子，未被查询成真的原子就有这个模型作反例。单轮饱和结束后不再存在后来还可能新增的项表，所以可以停机给出这个否定答案。

</div>

## 第六十五章

[返回第六十五章习题](65_initial_term_models_and_positive_existential_witnesses.md#习题)

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**练习 65.1 题解。** 取 $x=c$、$y=f(c)$。选中第一支后需证明 $P(c)\land R(f(c))$。事实提供 $P(c)$；把第一条全称规则在 $c$ 处实例化为 $P(c)\to Q(f(c))$，把第二条在 $f(c)$ 处实例化为 $Q(f(c))\to R(f(c))$，依次使用即可。两条闭实例和事实都容纳于深度一的表。接回合取、第一支的析取引入，再依次用 $y$ 的见证 $f(c)$ 和 $x$ 的见证 $c$ 接回存在式，得到原句。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**练习 65.2 题解。** $\mathcal A_T$ 的域只有 $[c]$，$P$ 的外延为空。目标结构域取 $\{0,1\}$，$c$ 指 $0$，$P$ 的外延为 $\{0\}$。唯一同态送 $[c]$ 到 $0$，源中没有真 $P$ 原子需保持。源里的全称等式为真，因为只有一个对象；到目标时，$1$ 没有原像且不等于 $c$ 的值，所以全称等式假。对否定，源里 $P(c)$ 为假并不会经同态限制目标里的额外真原子，目标恰使 $P(c)$ 真，故否定也假。像上的对象可能覆盖不了目标的整个域，假关系也未被要求保持，分别是两个失败点。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**练习 65.3 题解。** 项表只有 $c,d$，没有哪条规则会合并它们，故 $\mathcal A_T$ 有两个类 $[c]$ 和 $[d]$，关系 $P$ 含这两个元素。任取 $c$ 或 $d$ 都是可从事实直接给出的闭见证。另取只有一个元素的模型，令 $c,d$ 均指该元素，$P$ 也包含该元素，仍满足两条事实。两个闭项不同是语法事实，在闭项模型中异值也不意味着任意满足该理论的模型都不得合并它们。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**练习 65.4 题解。** 取两个一元素模型，常量均指各自唯一元素。在第一个使 $P$ 真、$Q$ 假，在第二个使 $P$ 假、$Q$ 真。两者都满足析取，但积的唯一元素没有 $P$，也没有 $Q$，因为真关系必须在所有坐标为真，故积不满足理论。若有源模型同时同态映往两个模型，源模型在 $c$ 上至少真一支。若真 $P(c)$，映到第二个模型违反保 $P$；若真 $Q(c)$，映到第一个模型违反保 $Q$。没有这样的源，自然不会有能同态映往所有模型的初始模型。本例的析取前提不是确定 Horn 头。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**练习 65.5 题解。** 由 $h([t])=t^{\mathcal M}$，每个像元素都由闭项表示，反过来每个可由闭项 $t$ 表示的元素也恰是 $[t]$ 的像，所以像集正好等于所有闭项的解释值集合。满射与所述条件等价。例子取空理论、只有常量 $c$ 和一元关系 $P$，闭项模型一元素且 $P$ 空；再取另一个一元素模型，把 $P$ 解释成全域。同态在底集上是双射，但它的逆映射把目标中满足 $P$ 的元素送到源中不满足 $P$ 的元素，因而不保 $P$，不可能是结构同构。

</div>

## 第六十六章

[返回第六十六章习题](66_ground_tableaux_with_congruence_certificates.md#习题)

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**练习 66.1 题解。** 展开析取。第一支有 $a=b$，在 $g$ 的两个坐标都用这个等式，得 $g(a,a)=g(b,b)$，与第一条不等式冲突。第二支有 $a=c$，用其对称式 $c=a$ 和原式 $a=c$ 分别作为两个坐标的等式，得到 $g(c,a)=g(a,c)$，与第二条不等式冲突。两支都闭合，故没有模型。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**练习 66.2 题解。** 在 $\{a,b,f(a),f(b)\}$ 上得到 $\{a\},\{b\},\{f(a),f(b)\}$ 三类。两个文字 $P(a)$ 与 $\neg P(b)$ 的参数不同类，不冲突。两元素解释可以令 $a=0,b=1$，$f$ 恒取 $0$，$P$ 的外延为 $\{0\}$；它没有把所有不同类都分开，但满足三条输入。若从 $f(a)=f(b)$ 倒推 $a=b$，则将两个参数误合并而把支路误判为冲突。这个倒推需要额外的单射假设，而反例中的 $f$ 不是单射。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**练习 66.3 题解。** 第一组展开为 $p,\neg p,\neg q$ 和 $q,\neg p,\neg q$ 两支，分别由 $p,\neg p$ 与 $q,\neg q$ 闭合。元数为零时，两个空参数元组逐坐标同类是无条件成立的，所以仍是引理 66.1 的第二类冲突。第二组的 $p$ 支闭合，$q,\neg p$ 支开放；取一元素域，让 $q$ 为真、$p$ 为假即可满足原来的析取和 $\neg p$。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**练习 66.4 题解。** 每个分支最终要从 $d$ 个析取各选一个文字；因为这些符号互不相同，不管先处理哪个析取，每步都会在尚未选择的位置上产生两个不同选择。对尚未拆开的析取数作归纳，完全展开在零个剩余析取时留一叶，有 $k>0$ 个时得到两棵分别有 $2^{k-1}$ 叶的子树。叶上只有正零元关系，不可能遇到相反文字，全部开放。所以这是完全枚举的叶数，不是任意方法的下界。直接使所有 $p_i$ 真、所有 $q_i$ 假就是一个模型，找到一个开放支就已足以判定可满足，无需逐一展开别的支。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**练习 66.5 题解。** 扩充输入添 $\neg P(g(c))$。由 $a=c$ 的函数同余得 $g(a)=g(c)$，再与 $g(a)=b$ 作对称与传递，得到 $g(c)=b$。把 $P(b)$ 的参数替换为 $g(c)$ 就与新增文字矛盾，故原蕴含成立。删去 $a=c$ 后取域 $\{0,1\}$，$a=b=0,c=1$，$g$ 为恒等函数，$P=\{0\}$。两条剩余前提真，而 $P(g(c))$ 假。

</div>

## 第六十七章

[返回第六十七章习题](67_constant_diagram_amalgamation_and_interpolation.md#习题)

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**练习 67.1 题解。** 若 $c=d$，两个 $P$ 原子的真值必须相同，有两个选择；零元关系 $r$ 独立有两个选择，该情况共有四张图。若 $c\ne d$，两个 $P$ 原子可独立选真假，乘 $r$ 的两种得八张，共十二张。相等情况可用一元素结构实现，异值情况可用二元素结构实现，然后如实解释关系，故没有再遗漏别的限制。题目指定之图为 $c\ne d\land P(c)\land\neg P(d)\land\neg r$，这里 $c\ne d$ 是第一个合取分量。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**练习 67.2 题解。** 左模型域 $\{0\}$、$a=0$，$p$ 真且 $P=\{0\}$；右模型域 $\{1\}$、$b=1$，$p$ 真且 $P=\varnothing$。公共常量集为空，故没有可为 $P$ 的唯一输入位置命名的公共常量。图上只有零元关系条目 $p$ 真，其输入是空元组。拼合时没有需要认同的元素，得到域 $\{0,1\}$，保持 $a=0,b=1$、$p$ 真，并令 $P=\{0\}$，两边都保持原来的真假。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**练习 67.3 题解。** 公共图没有任何条目；任取两边各自的模型，自动实现同一张空图。定理 67.2 便给出联合模型，不需要认同任何命名对象。若并集不可满足，至少一边不可满足。若 $A$ 不可满足，可令 $I=\bot$，则 $A\models I$ 为空泛成立而 $B\models\neg I$ 始终成立。若 $B$ 不可满足，可令 $I=\top$，两条蕴含成立的理由正好对换。两边皆不可满足时两种选择都可以用。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**练习 67.4 题解。** 左取一元素域并令 $P$ 包含其唯一元素，右取一元素域、$b$ 指该唯一元素且 $P$ 为空。共有的关系 $P$ 是一元，没有公共常量，故两图均无条目。两域拼成不交并后，若保留右方 $P(b)$ 为假，左方的 $\forall xP(x)$ 在新域就不再成立，因为全称量词还要访问右边的对象。实际上任何联合模型都必须既让 $P(b)$ 真又使它假。本题只能在放开「无量词」限制后写出输入，所以原定理不涵盖这一对。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**练习 67.5 题解。** 两边分别取域 $\{0,1\}$，都令 $c=0$，$f$ 恒取 $1$。左令 $a=1,P=\{1\}$；右令 $b=1,P=\varnothing$。这些结构各满足对应一侧，并对仅以 $c$ 命名的 $P(c)$ 都给出假，故常量图无从看出冲突。但联合模型中 $a=f(c)=b$，必使同一个对象的 $P$ 既真又假，所以没有联合模型。取 $I=P(f(c))$，左边通过 $f(c)=a$ 和 $P(a)$ 蕴含它，右边通过 $f(c)=b$ 和 $\neg P(b)$ 蕴含它的否定。它只用共同的 $P,f,c$，却涉及由公共函数产生的项而不是公共常量本身，故未被只看常量的表记录。

</div>

## 第六十八章

[返回第六十八章习题](68_common_term_amalgamation_with_functions.md#习题)

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**练习 68.1 题解。** 公共闭项都是 $f^j(c)$。$j$ 偶数时，项在左边取 $0$、右边取 $u$，$P$ 在两个值上都真；奇数时取 $1,v$，$P$ 在两个值上都假。任意两个闭项同值的充要条件在两边均为指数奇偶性相同，因此完整公共图一致。拼合只认同 $0$ 与 $u$、$1$ 与 $v$，$w$ 保留为右侧的另一元素。从 $u$ 出发应用有限次 $f$ 总在 $\{u,v\}$ 中，闭项没有别的常量或函数可用，故没有任何公共项能命名 $w$。$P(w)$ 的真假不受共同图限制。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**练习 68.2 题解。** 取左域 $\{0\}$、$a=0$，令 $f(0,0)=0$、$P=\{0\}$；取右域 $\{1\}$、$b=1$，令 $f(1,1)=1$、$P=\varnothing$。两侧 $p$ 都真，且只记录这个公共零元原子；没有公共常量就无闭项，正元函数本身不能启动一个项。拼合域 $\{0,1\}$，保持两个同侧元组上的给定输出，令 $f(0,1)=f(1,0)=0$ 即可，同时取 $P=\{0\}$ 与 $p$ 真。混合元组从未在任何一侧出现，任选值都不改变两侧原式的真假。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**练习 68.3 题解。** 左模型中的 $a$ 的值等于公共项 $f(c)$ 的值，右模型中的 $b$ 也等于同一个公共项在右边的值。引理 68.2 的配对恰把该公共项在两边的值认同，所以它也认同了 $a,b$ 的值。被认同的是对象的值，不是私有常量的符号本身；符号 $a,b$ 仍可分别存于联合语言。只沿共同常量认同时仅知道如何配对 $c$ 的值；若 $f(c)$ 恰取另一个未由共同常量命名的值，那套做法并没指示怎样认同这个公共输出。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**练习 68.4 题解。** 对公共项 $s$ 的构造归纳，其值恰是 $\min(k,\operatorname{depth}(s))$。常量取零。对 $g(u,v)$，若某个子项深度已到 $k$，那个输入值为 $k$，输出仍为 $k$；若两个子项深度都小于 $k$，输入值便是两个深度，输出正是深度公式外再截到 $k$。因此 $t_k$ 的值为 $k$，而每个更浅的项都不取 $k$。在题给解释中令左模型 $a=k,P=\{k\}$，右模型 $b=k,P=\varnothing$，即得各侧模型。所有浅公共项值两边一样且避开 $k$，相关原子真假相同，故任何只用浅项的布尔式无法分开两模型。联合输入却因 $a=t_k=b$ 矛盾；$P(t_k)$ 是深度 $k$ 的插值式。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**练习 68.5 题解。** 没有公共闭项，两边没有需认同的元素，两个单元素域的不交并有两个元素。共同图含 $p$ 真，故按拼合规则 $p$ 仍真，不取决于哪侧的元素。全称句在任一单元素域中都真，却在联合域中因可取两个不同对象而假。拼合保持闭项的值及相应原子的真假，但量词的赋值范围扩大，不能把定理的闭无量词保持结论推广为全称保持。

</div>

## 第六十九章

[返回第六十九章习题](69_finite_depth_ground_interpolation.md#习题)

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**练习 69.1 题解。** 任取一个非空有限子集，记其中出现的最大指数为 $m$。取域 $\{0,\ldots,m\}$、$c=0$、$f$ 循环前进，则 $f^i(c)=i$ 对 $0\le i\le m$ 成立，所要求的不同指数都取不同值。空子集可用任意一元素结构。满足全部文字的模型可取自然数域，$f$ 为后继、$c=0$；这时所有取值两两不同。任何有限域只容许有限多个不同元素，无法容纳无穷多个必须不同的 $f^i(c)$。紧致性给出模型存在，不保证该模型的域仍有限。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**练习 69.2 题解。** 虽然 $f,P,p$ 都共同出现，但没有共同常量，故没有任何共同闭项。一元 $f$ 只有在得到一个项之后才构造复合项，一元关系也需要一个实参项，所以各层只有 $W_n=\{p\}$。左侧只实现 $p$ 真，右侧只实现 $p$ 假，深度零已经分离。取 $I=p$ 即可。双方可分别满足，例如左令相应的 $P$ 原子真，右令相应的 $P$ 原子假，只要各自设置所需的 $p$ 真值。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**练习 69.3 题解。** 令两侧域均为 $\{0,1\}$、$c=0,d=1$。左侧取 $f$ 恒为 $0$、$a=0$；右侧取 $f$ 为恒等函数、$b=0,e=1$。各侧满足自身公式，但两个深度零的图都只是常量 $c,d$ 异值（自反等式都真），所以有共同图。深度一的图已包括 $f(c)=f(d)$；左侧由二者都等于 $a$ 蕴含它，右侧由 $b\ne e$ 蕴含其否定，于是再无共同图。取 $I=f(c)=f(d)$，所需符号全部共同，且前述共享零层例已排除任何仅用深度零项的插值式。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**练习 69.4 题解。** 可以在奇数层取 $0^n$，偶数层取 $1^n$。每层确实都有一节点，但例如第二层所取 $11$ 的父节点为 $1$，不是第一层所取的 $0$，所以这些节点不组成一条分支。公共图的父节点要求把深层图限制到浅层观察项后与浅图一致；如果相邻两图不符合这一点，浅层的某个原子就可能在两张图里被赋予相反真值。将这种任取的图直接求并，会同时加入一个原子及其否定，无法实现。引理通过选择仍有任意深后代的孩子得到的是相互限制一致的图，求并才合法。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**练习 69.5 题解。** 可取 $A=P(f(c))$、$B=P(f(f(c)))$。共同符号有 $c,f,P$，语法上有无穷多个 $f^j(c)$。取一元素域，$c$ 指唯一元素，$f$ 固定它，$P$ 包含它，就得到同一个联合模型。每一层都可从这个模型读取公共图，两个输入都与之相容。故若略过联合检查，一层层寻找「没有共同图」的深度就会永远继续，因为那样的一层根本不存在。

</div>

## 第七十章

[返回第七十章习题](70_cut_free_lyndon_interpolants_for_classical_proofs.md#习题)

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**练习 70.1 题解。** 两片叶是 $L,R,p$ 与 $L,R,q$，各以 $p,\neg p$ 或 $q,\neg q$ 闭合。新添的正文字在左侧，因此两标注为 $\neg p,\neg q$；合取规则在左处理，组合成 $I=\neg p\lor\neg q$。$L,I$ 中先拆 $I$，添两个负文字，再拆 $p\land q$，两支各有一对互反文字。$R,\bar I$ 中 $\bar I=p\land q$，拆合取后两支也分别由互反文字闭合。这两种验证都给出无切树。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**练习 70.2 题解。** 现在 $p,q$ 分别添在右侧的两支，左侧原有 $\neg p,\neg q$，故叶标注分别为 $p,q$。右侧处理合取，根标注为 $p\land q$。前一题的标注 $\neg p\lor\neg q$ 若原样留在新左侧，只得到 $\{\neg p,\neg q,\neg p\lor\neg q\}$，在 $p=q=1$ 时全假，不可能有证明。此时允许的非空文字方向也是正而不是负；对偶才把两题的构造联系起来。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**练习 70.3 题解。** 先拆右侧合取，第一子树右侧增 $\neg p$，第二子树增 $\neg q$。分别在左侧拆 $p\lor q$，每片叶都增入 $p,q$，因此第一片用 $p,\neg p$ 取 $\neg p$，第二片用 $q,\neg q$ 取 $\neg q$。两个一元析取步不改标注，根的右合取把标注合成 $\neg p\land\neg q$。它有两个文字和一个联结词，共三个节点；原无切树有一条合取规则、两条析取规则和两片初始叶，共五个节点。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**练习 70.4 题解。** 若靠右侧自身闭合，取 $I=\top$；则 $L,\top$ 由真值得到，$R,\bot$ 仍含一对互反文字。若取左侧的 $p$ 和右侧的 $\neg p$ 作为证据，则 $I=\neg p$；$L,\neg p$ 有互反文字，$R,p$ 保持原有闭合。前者没有极性要求；后者只使用负 $p$，而 $p\in P^+(L)\cap P^-(R)$，符合要求。同一个 $p$ 同时在右侧存在不妨碍选择左侧那一份作为跨侧证据。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**练习 70.5 题解。** $\bar F=\neg p\lor(\neg q\land q)$。拆左式的析取，添 $\neg p$ 和 $\neg q\land q$；拆右式的析取，添 $p,r$。在 $\neg p,p$ 上闭合，无需拆含 $q$ 的合取。叶的标注取 $p$，两个析取步不改标注。$q$ 不在右边，$r$ 不在左边，两者甚至不在普通的字母交集中，所以也不允许进极性交集。所得 $p$ 由 $F$ 取左分量而来，再用左支可得 $G$，直接验证两个蕴含。

</div>

## 第七十一章

[返回第七十一章习题](71_maehara_interpolation_for_intuitionistic_proofs.md#习题)

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**练习 71.1 题解。** 在 $p$ 分支把 $p$ 加给左组，右组读取 $p\to r$。供应 $p$ 的第一前提是恒等式，因 $p$ 在左组取标注 $p$；第二前提把 $r$ 加给右组，以 $r$ 的恒等式闭合，取标注 $\top$。右蕴涵规则因此合并为 $p\land\top$。$q$ 分支同理为 $q\land\top$。根处理左组析取，标注为 $(p\land\top)\lor(q\land\top)$，与 $p\lor q$ 直觉主义等价：正向分别投影，反向在对应支与 $\top$ 合取再引入析取。右组用相应蕴涵把保留下来的那支送到 $r$。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**练习 71.2 题解。** 第一前提 $p\to q,p\Rightarrow p$ 交换后以 $R=\{p\}$ 为新的左组，因此恒等标注 $J=p$。第二前提把 $q$ 加入原左组，$q$ 的恒等叶取 $K=q$。根标注为 $p\to q$，其中 $p$ 只负出现、$q$ 只正出现。右边只有 $p$ 作前提、$q$ 作后件，正好使 $p$ 进入 $Q^-$、$q$ 进入 $Q^+$。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**练习 71.3 题解。** 交换第一前提后，$p,q$ 都在它的左组，所以合取右的两个恒等叶分别标 $p,q$，合为 $J=p\land q$。第二前提中 $r$ 加入原左组，恒等叶标 $K=r$，根得 $I=(p\land q)\to r$。$p,q$ 在 $L$ 的出现是蕴涵前件中的负出现；在 $R$ 虽作正原子，但 $R$ 在许可方向的定义中按反向计入，而 $C=r$ 不含它们。因此 $p,q$ 都不在 $P^+(L)\cap Q^+(R,C)$，只可能负出现，所得标注正满足这一约束。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**练习 71.4 题解。** $\to R$ 的前提将临时假设 $r$ 加入右组，得到 $p\land q; r\Rightarrow p$。左合取把 $p,q$ 加入左组，后件 $p$ 在左，恒等叶标 $p$。回到左合取和蕴涵右都保留这个标注，所以 $I=p$。$q$ 不在原来右组或后件之中，右侧许可方向排除它；$r$ 不在原来左组之中，左侧许可方向排除它。得到的两条证明分别是从左合取取 $p$，以及从 $p$ 在假设 $r$ 下仍得到 $p$，再引入蕴涵。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**练习 71.5 题解。** 恒等叶的后件在左组，对应的标注选 $F_n$，其 $n$ 个原子和 $n-1$ 个合取共 $2n-1$ 个节点。若另一个标注 $I$ 满足 $F_n\Rightarrow I$ 与 $I\Rightarrow F_n$，由经典二值结构中的可靠性，$I$ 与 $F_n$ 在一切二值赋值下同值。若某个原子 $p_i$ 未出现在 $I$ 中，把其余原子都置真，先令 $p_i$ 真，则 $I$ 真；只改 $p_i$ 为假，$I$ 真值不变而 $F_n$ 假，矛盾。因此任一标注至少提及全部 $n$ 个字母，不能用始终为一的证明节点数单独限制。定理中的 $s$ 正好区分了恒等叶项的不同大小。

</div>

## 第七十二章

[返回第七十二章习题](72_relational_classical_interpolation_and_names.md#习题)

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**练习 72.1 题解。** 右侧增入 $P(c)$，左侧的 $\neg P(c)$ 与之闭合，故叶标注为 $P(c)$。接回原存在步后，$c$ 不在原右侧，只在左侧；按引理 72.1 的第二种操作，根标注为 $\exists zP(z)$。左侧 $\neg P(c),\exists zP(z)$ 可以取见证 $c$ 闭合，右侧的两个对偶公式也有恒等树。若改用 $\forall zP(z)$，在两元素域上令 $c=0,P=\{0\}$，则左侧 $\neg P(c)$ 假而全称式也假，所以不可能是合法的左侧标注。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**练习 72.2 题解。** 展开左组的存在式，增入 $\neg P(c)$，以右组 $P(c)$ 闭合，叶标注为 $P(c)$。接回原存在步后，$c$ 已在左组的 $Q(c)$ 中出现，右组也有它，故名字交集已经允许保留 $c$，取 $I=P(c)$ 即可。不需要从理论上消掉任何一个允许的公共名字。$Q$ 没有在右侧出现，标注不使用这个左私有关系。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**练习 72.3 题解。** 从根用 $c$ 展开最外层存在式，左侧增入 $\exists y\neg P(c,y)$；再用 $d$ 展开它，增入 $\neg P(c,d)$。叶标注为 $P(c,d)$。回接内层存在步后，$c$ 仍在 $\exists y\neg P(c,y)$ 中，但 $d$ 不在当时的左组中，所以标注成为 $\forall yP(c,y)$。回接外层存在步后，$c$ 也不在原左组中，再作全称抽象得到 $\forall x\forall yP(x,y)$。两个新束缚变量可鲜取后再改为所示名字，不能让其中一个捕获另一个原有出现。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**练习 72.4 题解。** 左侧增入 $P(a)$，右侧再增入 $\neg P(a)$，所以叶标注是 $\neg P(a)$。回接右组存在规则时，$a$ 是由左边送入的名字，在原右组 $\exists x\neg P(x)$ 中没有出现。作右侧的存在抽象得到 $\exists z\neg P(z)$。现在在左侧回接全称规则时，标注中不再出现 $a$，满足对整个结论检查的鲜性条件。根标注因而是 $\exists z\neg P(z)$，而不是叶上带鲜参数的文字。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**练习 72.5 题解。** 将 $c$ 的两个出现都改成变量 $z$ 后，量词矩阵是 $P(f(z),z)$。无论外面用全称还是存在量词，函数符号 $f$ 仍在项里，不能靠绑定 $z$ 被消掉。原定理的签名前提明确排除了正元函数，因而实例只可能新增一个名字，并且只有名字需要抽象。放开这一限制后，实例可以引入整个含私有函数的复合结构；仅限制名字和关系符号不再保证插值使用的是共同非逻辑符号。本题只否定这项局部操作的充分性，不反驳一般的 Craig 插值定理。

</div>

## 第七十三章

[返回第七十三章习题](73_relational_intuitionistic_interpolation_and_quantifiers.md#习题)

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**练习 73.1 题解。** 左组在全称式上取 $c$ 后增入 $P(c)$，初始叶标注为 $P(c)$。回接全称左时，左证明已有 $L\Rightarrow P(c)$；原左组不含 $c$，而右侧的后件仍含它，因此作全称抽象得到 $I=\forall zP(z)$。名字交集 $K(L)\cap K(P(c))$ 为空。左抽取树退化为全称公式的恒等叶，右抽取树用全称左在 $I$ 上取实例 $c$，再用 $P(c)$ 的恒等叶。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**练习 73.2 题解。** 原证明在 $P(c)\Rightarrow P(c)$ 上作存在右。初始标注为 $P(c)$，回接存在右后原右组及后件都不再含 $c$，所以按引理 73.1 第二项取 $I=\exists zP(z)$。左证明由 $P(c)\Rightarrow P(c)$ 以 $c$ 作存在右，右证明为 $I\Rightarrow\exists xP(x)$ 的恒等叶（两个句子仅差束缚变元名）。若强作全称抽象，就会要求 $P(c)\Rightarrow\forall zP(z)$；它在两元素经典结构上已经无效，因而不能有这种直觉主义证明。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**练习 73.3 题解。** 先在 $c$ 处读取右组的全称句，然后用 $P(c)\to Q(c)$ 作蕴涵左。第一前提后件是 $P(c)$，在左组已经出现，标 $P(c)$；第二前提的 $Q(c)$ 在右组，标 $\top$。组合为 $P(c)\land\top$，与 $P(c)$ 双向可推。回接全称左后，原后件仍是 $Q(c)$，所以名字 $c$ 同时属于左组与右组加后件的名字集，不必抽象。原例多了回接存在右的一步，它使 $c$ 不再出现在原后件中，才需要存在抽象。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**练习 73.4 题解。** 存在左的前提在左组增入 $P(a)$，同时保留 $\exists xP(x)$。例题的子证明以 $a$ 作存在右，再在右组取全称实例、处理 $P(a)\to Q(a)$。蕴涵左阶段给标注 $P(a)\land\top$；全称左回接仍保留 $a$，因为当时目标是 $Q(a)$。在子证明的存在右回到目标 $\exists xQ(x)$ 时，$a$ 已从原右组及后件消失，作存在抽象得到 $\exists z(P(z)\land\top)$。回到最外层存在左，其本征参数已不在标注中出现，鲜性保持，根仍取这个存在标注。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**练习 73.5 题解。** 两树的共同恒等叶为 $\forall xP(x),P(a)\Rightarrow P(a)$，因为左组含 $P(a)$，叶标注取 $P(a)$。若先从叶作存在右，再作全称左，前一个回接使后件变为闭存在句，右组及后件没有 $a$，故立即抽象为 $\exists zP(z)$。再回接全称左时无需变更标注。若先从叶作全称左，再作存在右，前一个回接使左组只含 $\forall xP(x)$，$a$ 在左组消失，因而抽象为 $\forall zP(z)$；再回接存在右时也不用修改。两者都是合法插值句：原全称式能分别推出它们，而各自都能推出原存在式（非空论域，证明中可任选保留参数）。不同证明结构不必产生相同的插值。

</div>

## 第七十四章

[返回第七十四章习题](74_monadic_types_without_equality.md#习题)

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**练习 74.1 题解。** 三条存在句分别要求类型 $(1,1),(1,0),(0,1)$。任何一个对象只具有一种完整类型，故至少需要三个对象。以这三个类型本身作域，让 $P$ 在前两个为真、$Q$ 在第一个和第三个为真，便得到大小三的模型，满足全部要求。句子没有要求类型 $(0,0)$ 存在，省略这第四个对象不影响任何一条存在要求。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**练习 74.2 题解。** 两侧的实际一元类型都只有 $(1)$，且常量 $a,b$ 的类型都为 $(1)$。两模型由定理 74.2 压缩后完全相同，故满足完全相同的无等号句子。若允许等号，则 $a=b$ 在第二模型为真、第一模型为假。这恰是原归纳证明没有处理的原子：名字取值同类型，不表示原值相同。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**练习 74.3 题解。** 实现的类型集只能是 $\{0\},\{1\},\{0,1\}$。给常量 $c$ 选类型分别有一、一、两个选择，共四个；零元关系 $p$ 独立有真假两种，故总数八。所问句子为真当且仅当 $p$ 真且类型 $1$ 实现。若类型集为 $\{1\}$，则常量只有一个选择；若为 $\{0,1\}$，则有两个选择，都使该句为真。所以有三张真表，其余五张为假。常量自身的类型并不决定存在量词的真假，真正条件是全域有没有满足 $P$ 的对象。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**练习 74.4 题解。** 当 $k=0$ 时，任何非空域的实际类型集都只有空向量，所有常量压缩为唯一的类型对象，故类型模型只由零元关系的真值确定。定理 74.2 于是给出所有句子的同真同假。对自由变元只有 $x$ 的公式 $A(x)$，该定理还表明任意对象的赋值都压到同一个类型对象，因此 $A$ 在所有 $x$ 的赋值下取相同真值。域非空，若其中一个赋值使其为真，则全部为真；若有一个使其为假，则全部为假。故全称闭包和存在闭包总是同值。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**练习 74.5 题解。** 取两个一元素模型，将所有原有的一元、零元关系设置为相同真值，常量若有也各指唯一元素。令第一个模型的 $R$ 全真、第二个的 $R$ 为空，则原表相同，但前者满足 $\exists xR(x,x)$，后者不满足。归纳的原子层此时缺少信息：原类型位只记录一元关系，并不决定二元原子的真假。即便额外记录自环值，也只能得到 $R(x,x)$ 的真假。例如取两域都为 $\{0,1\}$、所有原一元型相同，令一模型 $R=\{(0,1)\}$、另一模型 $R=\varnothing$。两者自环位均假，却被 $\exists x\exists yR(x,y)$ 区分，因为不同位置上的二元关系还需要单独的信息。

</div>

## 第七十五章

[返回第七十五章习题](75_monadic_equality_and_quantifier_rank.md#习题)

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**练习 75.1 题解。** 没有常量或自由变量的指定值，故两类型的剩余数量分别为 $(2,1)$ 与 $(3,1)$（这里先列 $P$ 真、后列 $P$ 假）。阈值二的截断结果在两边都为 $(2,1)$，因此由定理 75.3，所有级数至多二的句子同值。句子
$$
\exists x\exists y\exists z(P(x)\land P(y)\land P(z)\land x\ne y\land x\ne z\land y\ne z)
$$
要求三个不同的 $P$ 对象，在第二模型中真、第一模型中假；其量词级数正好三。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**练习 75.2 题解。** 两模型的全部对象都属同一类型，数量同为二。但作为指定位置的 $c,d$ 在第一模型同值、在第二模型异值，不满足定义 75.1 最先要求的位置同值关系。级数为零的等式 $c=d$ 便在第一模型真而第二模型假。若只查全部对象计数，就丢掉等式原子的真值所需信息。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**练习 75.3 题解。** 两模型都只有满足 $P$ 的对象，$c$ 指定了其中一个。剩余数量先列 $P$ 真再列 $P$ 假，原来分别为 $(1,0)$、$(2,0)$。阈值零时都是 $(0,0)$；阈值一时都是 $(1,0)$；阈值二时分别为 $(1,0)$ 与 $(2,0)$。所有指定位置的类型与同值关系均符合，故零级和一级两个方向都匹配。匹配关系由定义是对称的，二级及更高阈值在任一方向都失败。另用不同于 $c$ 的两个 $P$ 见证可具体观察这个差别。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**练习 75.4 题解。** 界为 $2+3\cdot2^2=14$。要求两个常量 $a,b$ 异值；对四种类型 $(0,0),(0,1),(1,0),(1,1)$ 各写一条存在句，要求三个对象 $x,y,z$ 全属该类型，彼此不等，且每个都异于 $a,b$。所有这些句子作合取，量词级数为三。四组的见证不能跨类型共享，且与两个常量值都不同，所以至少需要十四个对象。取四组各三个新对象、另加两个常量对象便可达到。若不要求见证异于常量，两个常量值可以从相应类型已有的三对象中挑选，十四的下界就不再由这些条件推出。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**练习 75.5 题解。** 两模型的域都取 $\{0,1\}$，第一模型的 $f$ 为恒等函数，第二模型的 $f$ 交换两元素。没有常量、关系及自由变量位置，唯一类型的剩余数量在两侧均为二，所有截断结果相同。但第一模型满足 $\forall x(f(x)=x)$，第二模型不满足。原子层依赖等式的两个项只能是已指定位置对应的变量或常量；引入函数后，$f(x)$ 的值可能不是当前指定对象，而且表没有记录函数的作用，所以原子的等值关系不能再由指定位置表判断。

</div>

## 第七十六章

[返回第七十六章习题](76_monadic_counting_profiles_and_rank_normal_forms.md#习题)

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**练习 76.1 题解。** 一个常量的位置划分只有一种，常量可以具有两种类型；两种类型的剩余计数各可为零或一，所以有 $2\cdot 2^2=8$ 张表。第二问无常量，两种类型的截断计数各有零、一、二三个选择，但二者同为零会迫使域为空，须删去这一种。零元关系的真假选择独立，故总数是 $2(3^2-1)=16$。其余表均可以用实际对象实现，计数取二者中的饱和值时选恰好两个对象即可。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**练习 76.2 题解。** 所需公式为
$$
a=b\land P(a)\land P(b)
\land B_{(1),1}(a,b)\land\neg B_{(1),2}(a,b)
\land B_{(0),2}(a,b).
$$
前面的三个条件为无量词；两个 $P$ 计数块的级数分别为一、二，第三个计数块为二，取最大故全式级数二。最小模型可取 $\{0,1,2,3\}$，令两个常量均指 $0$，$P=\{0,1\}$。必须有一个命名对象、恰有一个未命名的 $P$ 对象和至少两个未命名的非 $P$ 对象，故四个元素确是下界。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**练习 76.3 题解。** 当 $x,y$ 同值时，其指定位置划分只有一个类、类型为 $1$；还剩一个满足 $P$ 的对象，所以阈值一的截断剩余计数为 $(m_1(1),m_1(0))=(1,0)$。当两者异值时，指定位置为两个不同类，仍都属类型 $1$，但已用尽两个对象，故截断剩余计数为 $(0,0)$。这两张表不仅计数不同，连指定位置的同值关系都不同，原子 $x=y$ 本身已经分别在两次赋值下真假不一。比较开放式时，必须把相应赋值纳入表，而不能只看底层模型。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**练习 76.4 题解。** 所得式为
$$
P(a)\lor P(b)\lor B_{(1),1}(a,b).
$$
若原存在句为真，取任一见证。它若与 $a$ 或 $b$ 的值相同，相应的名字条件真；若不同于两者，则它是一个未命名的类型 $1$ 对象，最后的计数块真。反过来，前两种条件可直接用对应的常量值见证原存在句，最后一块由其自身的存在见证提供所需 $P$ 对象。三个条件覆盖全部可能的见证位置。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**练习 76.5 题解。** 所得式为
$$
P(a)\land P(b)\land\neg B_{(0),1}(a,b).
$$
若所有对象都满足 $P$，两个命名对象当然满足，而且不可能存在不满足 $P$ 的未命名对象。反过来，任意对象若等于某个常量值，前两项保证它满足 $P$；否则它是未命名对象，最后一项排除了其属于类型 $0$，所以也满足 $P$。无常量时只需 $\neg B_{(0),1}$，这就是禁止存在非 $P$ 对象。该式的级数仍为一。

</div>

## 第七十七章

[返回第七十七章习题](77_finite_round_games_and_rank_equivalence.md#习题)

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**练习 77.1 题解。** 没有指定位置、常量和零元关系时初始原子检查没有任何条目，所以零回合回应者获胜。一回合挑战者任选第一模型的唯一对象，第二模型只能用自己的唯一对象回应；比较原子 $R(x,x)$，第一边真而第二边假，挑战者获胜。句子 $\exists xR(x,x)$ 的级数为一，恰好区分两模型。零级数无区分式由引理 77.2 或初始原子匹配推出，所以级数一最小。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**练习 77.2 题解。** 首轮若挑战者选最小元，回应者也选最小元；选最大元则回应最大元；若选内部点，则回应任意内部点，两链都有内部点。这样首轮位置的左侧是否为空及右侧是否为空完全匹配。第二轮挑战者若重选已选对象，回应者也重选；若选一个在旧对象左边或右边的新对象，另一侧相应的区域必非空，所以任选其中一点回应。新旧两位置的同值关系及有向次序关系全部匹配，故回应者赢两回合。

级数三的区分句可取
$$
\exists x\left((\exists y\,y<x)\land(\exists z\exists w(x<z\land z<w))\right).
$$
它要求先有一个在 $x$ 左边的点，并有两个依次在其右边的点。在四点链选第二个点作 $x$ 即满足；三点链无此可能。最外一量词加右分量的两个嵌套量词正好为三。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**练习 77.3 题解。** 前 $q$ 回合中，若挑战者再次选择一个已选对象，回应者选其原配对；若选一个新对象，则选另一侧还没被任何位置使用的对象。在第 $i\le q$ 回合开始前，至多已经使用 $i-1<q$ 个不同对象，所以即使另一侧是有限的 $q$ 元域也还有新对象可用。唯一需检查的是位置同值关系，因此该策略保证前 $q$ 回合匹配。第 $q+1$ 回合，挑战者可始终在无限域选择新对象，共得到 $q+1$ 个互异对象；有限域至此必出现重复，挑战者获胜。句子 $\exists x_1\cdots\exists x_{q+1}\bigwedge_{i<j}x_i\ne x_j$ 恰给出级数 $q+1$ 的区分。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**练习 77.4 题解。** 项共三个，等式即使把两个参数的次序也区分，最多 $3^2=9$ 种；二元关系原子也有九种；零元 $p$ 有一种，总原子数至多十九。十九个二值输入共有 $2^{19}$ 张赋值表，布尔真值函数数为 $2^{2^{19}}$，故这是级数零等价类数的上界。这个计数有明显松弛：$x=x$ 必真，$x=y$ 与 $y=x$ 同值，且两项相等时替换进关系原子不会改变真值；例如 $x=y$ 真而 $R(x,c)$ 与 $R(y,c)$ 异值的表根本不可由结构实现。限制成可实现的表后，很多布尔真值函数在实际结构上变得不能区分。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**练习 77.5 题解。** 若同一类型的两个截断数为 $i<j\leq q$，则较小一侧恰有 $i$ 个这一类型的剩余对象，较大一侧至少还有 $i+1$ 个。挑战者连续在较大侧选择 $i+1$ 个这种类型的互异剩余对象，轮数 $i+1\le q$。为保持原子匹配，回应者每次所得对象必须同类型，而且与所有旧指定位置以及此前已经回应的新位置都异值。较小侧只剩 $i$ 个符合条件的对象，最后一步一定失败。若回应者改用已指定对象，它将与某个旧位置同值，而挑战者新选的对象与旧位置不同值，等式原子立即暴露差异；改用其他类型则由一元关系原子立即暴露差异。

</div>

## 第七十八章

[返回第七十八章习题](78_finite_linear_order_games_and_gap_thresholds.md#习题)

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

**练习 78.1 题解。** 阈值 $T_2=2^2-1=3$，因此长度一、二分别自成一类，长度三、四、五归同一类。阈值 $T_3=7$，五种长度均小于七，只有长度相同才能匹配，所以长度一至五各自成类。游戏到相应回合数是否匹配，由推论 78.2 精确给出句子的级数等价。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

**练习 78.2 题解。** 两侧指定位置都有 $a<b$。左侧三个间距为 $(2,6-2-1,8-6)=(2,3,2)$，右侧为 $(2,8-2-1,10-8)=(2,5,2)$。两回合阈值为三，截断后两个向量都为 $(2,3,2)$，回应者获胜。三回合阈值为七，两向量的中间分量仍是三与五，不匹配，挑战者获胜。不需要检查外间距；有一个不匹配间距已足以决定失败。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

**练习 78.3 题解。** 总回合数三，故 $t=T_2=3$。较大长度为七，按定理在七点链左边恰有 $p=\min(3,6)=3$ 个点的位置选择，即第四点；右边也有三个点。六点链回应点的左右分别有 $p',r'$ 个点，且 $p'+r'=5$。若二者都能与三点间距在阈值三下匹配，就要求 $p',r'\ge3$，使和至少为六，矛盾。因此至少一侧长度小于三且与七点链的那侧不同，挑战者只需在这对间距里赢剩余两回合。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

**练习 78.4 题解。** $T_3=7$，两个长度十、十一均不小于它，因此全部级数至多三的句子在两链中同值，最小区分级数至少四。$T_4=15$，两长度互异且都小于阈值，挑战者能赢四回合；由定理 77.4，存在一个级数至多四的区分句。合起来最小区分级数恰为四，而不是直接按链的总对象数给出线性深度。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

**练习 78.5 题解。** 回应者应选已指定位置列里的对应对象，不需要创造一个新的对象。若挑战者所选对象对应多个原位置，则原子匹配已保证另一侧对应的多个位置也全同值，选取哪一个名字作为对应都得到同一对象。新加入的位置与所有旧位置的同值和严格次序关系都保持。并没有新增不同的指定点，所有间距长度不变。原来相等的长度仍相等，原来两侧都至少为 $T_q$ 的长度当然也至少为 $T_{q-1}$，故剩余游戏继续满足间距条件。

</div>

## 第七十九章

[返回第七十九章习题](79_balanced_interval_counting_and_rank_optimality.md#习题)

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

**练习 79.1 题解。** 三点分割的两个子计数都是一。略去真值常量的合取，并为子式分别使用鲜变量，得到
$$
\exists x\left(x<v\land(\exists y\,y<x)\land(\exists z(x<z\land z<v))\right).
$$
它要求 $x$ 本身在 $v$ 左边，再分别有一个比 $x$ 小的对象和一个介于 $x,v$ 的对象，故恰表达在 $v$ 左边至少三点。内层两量词在不同合取分支上，最长路径仅两个量词，级数二。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

**练习 79.2 题解。** 最外分割为 $p=2,r=3$，所以式子为 $\exists x(C_2(-\infty,x)\land C_3(x,+\infty))$（省掉恒真的区间限制）。两子式级数均为二，加最外存在量词得三。若有级数二的句子表达六点下界，应在五点链为假、六点链为真，但两模型的长度都达到阈值 $T_2=3$，按推论 78.2 全部二级句子同值。这排除了更浅的表达方式。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

**练习 79.3 题解。** 所得式是 $C_{10}(-\infty,+\infty)\land\neg C_{11}(-\infty,+\infty)$。第一项要求至少十点，第二项排除至少十一点，两者合并恰是十点。因为 $8<11,12\le16$，两计数的级数均为四，整个式子级数亦为四。九点链和十点链都达到阈值 $T_3=7$，因而所有级数至多三的句子都同值。但恰十点的性质在九点链假、十点链真，所以至少需要级数四。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

**练习 79.4 题解。** 阈值为 $T_2=3$，所需表公式可写成
$$
\begin{aligned}
a<b\ &\land C_2(-\infty,a)
\land\neg C_3(-\infty,a)\\
&\land C_3(a,b)\land\neg C_1(b,+\infty).
\end{aligned}
$$
前两个计数条件使左间距恰二，中间只要求至少三，右间距排除至少一。出现的最大计数下标是三，级数为二。两个不同的端点加上至少 $2+3+0$ 个间距对象，最小域大小为七；取七点线序、让 $a$ 为第三个点、$b$ 为第七个点就恰好满足条件。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

**练习 79.5 题解。** 可写为 $\exists x\forall y\neg(y<x)$，级数二。在任一有限非空严格线序中，按顺序排列所有对象，取第一个作为 $x$，没有任何对象在它之前，故真。但在整数通常次序中，任取 $x$ 都有 $x-1<x$，所以不存在这样的 $x$。因此即使某个无限线序的域和一个有限链都至少含三个对象，级数二的句子仍可能区分两者。第七十八章在足够长的有限间距中按从边界数出的序号选回应点；一般无限间距未必有最靠近某一边界的对象，这一构造不能只凭总大小继续使用。

</div>

## 第八十章

[返回第八十章习题](80_finite_multiset_ordinal_descent.md#习题)

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

**练习 80.1 题解。** 旧多重集的序数为 $\omega^3+\omega\cdot2+1$。新多重集含三个标签二、二十二个标签一、一个标签零，序数为 $\omega^2\cdot3+\omega\cdot22+1$。最高的重数差位置是指数三：旧式的系数为一，新式为零。Cantor 正规形降序比较已经在这里确定了严格下降，新增的三个次高标签和二十个更低标签都不能改变比较结果。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

**练习 80.2 题解。** 旧任务的一项序数标签是 $\alpha=\omega\cdot2$，因而预算为 $\omega^\alpha$。两类新标签分别是 $\beta=\omega+1000$、$\gamma=10^6$，二者严格小于 $\alpha$。若它们分别有 $m,n$ 次出现，新预算可以写为 $\omega^\beta m+\omega^\gamma n$，并省略重数为零的项。它在指数 $\alpha$ 处的重数为零，预算一定比旧任务小。这个比较不要求 $m,n$ 有固定上界，唯一要求是有限。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

**练习 80.3 题解。** 旧预算是 $\omega^5+\omega^3\cdot2+\omega$，新预算为 $\omega^5+\omega^3+\omega^2\cdot3+\omega$，最高差在指数三，故新式小。抵消两边共同的次数组合 $\{5,3,1\}$，旧边剩 $X=\{3\}$，新边剩 $Y=\{2,2,2\}$。每个二都严格小于被删去的三，因此定理中的多重集替换条件成立。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

**练习 80.4 题解。** $V_2(3)=1+2+4+8=15$。取每个正级数任务恰生成两个低一个级数的任务，从级数三到零的任务数依次为一、二、四、八，最后全部删除，恰执行十五步。再添一个独立的级数一任务，它的预算是 $V_2(1)=1+2=3$，故初始总预算为十八。分别按各自完全二叉展开处理即可达到十八。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

**练习 80.5 题解。** 任选整数 $N\ge0$，第一步把 $(1,0)$ 换成 $(0,N)$；这总是合法，因为第一项降低。随后每一步把 $(0,j)$ 换成 $(0,j-1)$（$j\ge1$），最后删除 $(0,0)$。每次至多生成一项，且每次字典序严格下降，总过程却长达 $N+2$ 步，可以任意长。自然数级数的预算要求第一步把任务级数降到严格更小的自然数；双指标里的第一分量下降时，第二分量没有自然数上界。故需要保留序数比较，或者额外给出第二分量的增长限制，不能仅凭每步生成数量有界就取得那个自然数预算。

</div>

## 第八十一章

[返回第八十一章习题](81_gentzen_cut_height_majorants.md#习题)

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

**练习 81.1 题解。** $D$ 用 $u\to p$ 作蕴涵左，两前提分别为恒等式 $\Gamma\Rightarrow u$、$\Gamma,p\Rightarrow p$，结论 $\Gamma\Rightarrow p$，高度一。$E$ 用 $p\to q$ 作蕴涵左：$\Gamma,p\Rightarrow p$ 与 $\Gamma,p,q\Rightarrow q$ 都是恒等叶，故 $\Gamma,p\Rightarrow q$ 高度一。消切后可用 $u\to p$ 作最末蕴涵左，第一前提为旧的恒等式 $\Gamma\Rightarrow u$，第二前提直接使用 $E$ 的无切树 $\Gamma,p\Rightarrow q$。结论是 $\Gamma\Rightarrow q$，高度 $1+\max(0,1)=2$，与零级上界一致。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

**练习 81.2 题解。** $H_1(0)=0$，且 $H_0(w)=w$，所以
$$
H_1(s)=1+w+(w+w)=1+3s+3H_1(s-1)\quad(s\ge1).
$$
逐次得到 $H_1(1)=4$，$H_1(2)=19$，$H_1(3)=67$。这些是把各可能的主切输入高度都统一放大到最坏预算得到的上界；实际某个主切可能只需一个小切，也可能从初始式立即结束。甚至输入的切公式已在共同前件中时直接返回原右树，远小于这样计算的数值。因此不能把 $H_1(s)$ 当成每次消切必须达到的高度。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

**练习 81.3 题解。** 由上一题的递推，$H_1(4)=1+3(4+67)=214$。故先清除保留主公式所得两个右前提的统一高度上界为二百一十四。取 $s=5$，$w=s+H_1(s-1)=219$。第一次小切是零级，输出上界 $H_0(w)=219$；第二次小切的统一高度和上界 $w+H_0(w)=438$，其输出也至多四百三十八。这个统一预算故意使用了 $w$ 而不是只用第二个清除树的实际高度。按定义 $H_1(5)=1+219+438=658$。它仍提供一个覆盖所有级数一、输入高度和最多五的公共上界。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

**练习 81.4 题解。** 零级时 $B_0(h)=2^h-1$，所以原高度三给出无切输出高度至多七。高度以根叶之间边数定义，至多两个孩子的树在深度 $i$ 最多有 $2^i$ 个节点，故七层边的树节点总数至多 $\sum_{i=0}^{7}2^i=255$。注意这个节点界是先用整树的高度预算，再用分支数得到的；不是把原证明的节点数直接乘一个固定倍数。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

**练习 81.5 题解。** 对任意 $m\ge0$，令 $F_m=P(f^m(c))$，$\Gamma_m=\{F_m\}$、$C=F_m$。两输入 $\Gamma_m\Rightarrow F_m$ 与 $\Gamma_m,F_m\Rightarrow C$ 都是恒等初始式，高度和零；切公式只是一个原子，级数也为零。消切后可以返回 $\Gamma_m\Rightarrow F_m$ 的恒等叶，输出高度零，但端后件的项仍有 $m$ 次 $f$ 的嵌套。随 $m$ 增大，打印项需要的符号数没有统一有限上界。这说明前述高度预算只计算相继式规则层数，不计算单节点中项与背景的语法体积。

</div>

## 第八十二章

[返回第八十二章习题](82_finite_intuitionistic_prime_contexts.md#习题)

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

**练习 82.1 题解。** 最小表是 $S=\{\bot,p,q,p\to q\}$，共四个公式。任意一个前件是该四元集的子集，后件有四种取法，所以候选数是 $4\cdot2^4=64$。令 $\Gamma_0=\{p\to q,p\}$，树为
$$
\frac{\Gamma_0\Rightarrow p\qquad \Gamma_0,q\Rightarrow q}{\Gamma_0\Rightarrow q}\ (\to L).
$$
两个前提均为恒等初始式，高度零；最后恰接一条蕴涵左规则，高度一。这个相继式不用等候表达到最坏的六十四层上界，第一轮扩张便已经被标记。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

**练习 82.2 题解。** 相容性排除 $\bot$。闭合性迫使包含 $p$ 或 $q$ 的上下文也包含 $p\lor q$，而素性要求含析取的至少有一个分量。故仅有四个候选：
$$
T_0=\varnothing,\qquad T_p=\{p,p\lor q\},\qquad
T_q=\{q,p\lor q\},\qquad T_{pq}=\{p,q,p\lor q\}.
$$
每一个都满足相容性和素性。验证闭合性时，对每一个候选分别取单世界 Kripke 模型，令原子在该世界为真当且仅当它在候选内。这样，该世界在 $S$ 中恰好强制候选内的全部公式，候选外任何公式为假。由演算可靠性，候选内公式无法推出一个候选外的公式，所以候选是闭合的。严格包含关系为 $T_0\subsetneq T_p\subsetneq T_{pq}$ 与 $T_0\subsetneq T_q\subsetneq T_{pq}$，另有传递关系 $T_0\subsetneq T_{pq}$；两中间世界不可比。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

**练习 82.3 题解。** 若 $B\in T$，那么 $T,A\Rightarrow B$ 是恒等初始式。用蕴涵右规则得到 $T\Rightarrow A\to B$。因为后件在 $S$ 中，闭合条件给 $A\to B\in T$，与题设矛盾。所以 $B\notin T$。若另有 $A\in T$，真值引理给 $T\Vdash A$、$T\nVdash B$。强制蕴涵所量化的后继包括世界自身，故此时不需要寻找不同世界，$T$ 本身已经使蕴涵失败。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

**练习 82.4 题解。** 设根 $u$ 有唯一严格后继 $v$，令 $p$ 仅在 $v$ 被强制。持久性成立。由于 $v\Vdash p$ 且 $v\nVdash\bot$，在 $v$ 自身就否定 $p\to\bot$；该世界同时强制 $p$，故强制排中析取。根 $u$ 不强制 $p$，而 $v$ 又见证 $u$ 不强制 $p\to\bot$，所以根两个分量都不强制，整个排中句也不被强制。由 Kripke 可靠性，可证句在每个世界都被强制，这个反模型排除了无前件的直觉主义证明。命题字母在一个世界不被强制不等于其否定在该世界被强制，这是与经典赋值的实质差别。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

**练习 82.5 题解。** 极大性的定义给出 $T,D\vdash C$，否则可以把缺失的 $D$ 加入 $T$ 而仍避免 $C$。用 $\to R$ 得 $T\vdash D\to C$，其后件在 $S$ 中，所以由闭合性 $D\to C\in T$。特别地，若避免目标本来就是 $\bot$，且 $D\to\bot$ 也在表中，就能这样断言该否定属于 $T$；对一般目标则不能。例如取 $S=\{\bot,p,q,p\to q\}$，避免目标取 $q$，上下文 $T=\{p\to q\}$ 对避免 $q$ 已极大：加 $p$ 利用蕴涵得 $q$，加 $q$ 是恒等式，加 $\bot$ 也得 $q$。但 $T$ 不含 $p$ 并不使 $p\to\bot$ 可证：在一个同时强制 $p,q$ 的单世界模型中，$p\to q$ 为真而 $p\to\bot$ 为假。故不能把相对目标极大化误当成全语言的否定完备性。

</div>

## 第八十三章

[返回第八十三章习题](83_intuitionistic_tree_countermodels_and_height.md#习题)

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

**练习 83.1 题解。** 沿每条树边标签至少增加一个公式，故从根标签大小三开始到最多八，严格边数不超过 $8-3=5$。每处至多为两个缺失蕴涵选择孩子，所以总节点数最多 $1+2+4+8+16+32=63$。上一章的界为 $2^8=256$，计量的是全部不同素上下文标签的可能数量；本章的六十三来自指定根及可见证蕴涵数，计量树的节点出现。树上的不同节点可以具有相同标签；如果换一个有更多蕴涵的表，后一个界甚至可以较大，所以这个比较并不证明原偏序总可以压缩到更少节点的树。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

**练习 83.2 题解。** 设当前标签为 $T$。由练习 82.3，不论 $A$ 是否在 $T$，均有 $B\notin T$。若 $A\in T$，当前节点在真值引理的归纳中就有 $A$ 真、$B$ 假，已经足以证明蕴涵失败。若 $A\notin T$，先由反证说明 $T,A\nvdash B$：若可证，$\to R$ 给 $T\vdash A\to B$，闭合性迫使该蕴涵在 $T$ 中。引理 82.3 因而给出素上下文 $U$，它包含 $T,A$ 且缺少 $B$。$A$ 是原标签没有的新公式，所以 $T\subsetneq U$。取 $U$ 作孩子即可；同一蕴涵不要求额外添加更多孩子。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

**练习 83.3 题解。** 根偏序要求所有节点都在根之上。至多两个世界时，它们必可比较（一个是根），命题 83.2 说明该析取总被强制。因此至少要三个世界。取根 $v$ 与不可比叶子 $u,w$，$u$ 强制 $p$ 但不强制 $q$，$w$ 强制 $q$ 但不强制 $p$，根均不强制。在 $u$，$p\to q$ 假、$q\to p$ 真（唯一后继不强制 $q$）；在 $w$，$p\to q$ 真、$q\to p$ 假。两个叶子各自强制析取，但根分别看到两个蕴涵的失败见证，故两个蕴涵都不强制，析取也不强制。这个具体例子同时满足最少节点数和非线性分支的要求。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

**练习 83.4 题解。** $E_2=p_2\lor\bigl(p_2\to(p_1\lor(p_1\to\bot))\bigr)$。取链 $0<1<2$，令 $p_1$ 仅在二为真，$p_2$ 在一、二为真。各世界强制表如下，真和假分别指强制与不强制。

| 世界 | $p_1$ | $p_2$ | $E_0$ | $E_1$ | $E_2$ |
| --- | --- | --- | --- | --- | --- |
| $0$ | 假 | 假 | 假 | 假 | 假 |
| $1$ | 假 | 真 | 假 | 假 | 真 |
| $2$ | 真 | 真 | 假 | 真 | 真 |

其中各世界都不强制 $p_1\to\bot$，因为二强制 $p_1$ 而不强制 $\bot$，故 $E_1$ 恰在二为真。世界一强制 $p_2$ 却不强制 $E_1$，使世界零的 $p_2\to E_1$ 失败；零又不强制 $p_2$，所以 $E_2$ 在零失败。世界一、二则已强制 $p_2$，故强制 $E_2$。定理 83.3 的必要性要求从失败世界开始有两条严格增长边，在含两个世界的偏序里不可能，所以三个世界最少。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

**练习 83.5 题解。** 从 $E_0$ 到 $E_n$ 的每一步恰添一条析取和一条蕴涵，旧式只出现一次。故各有 $n$ 次，共 $2n$ 个二元联结词。对于固定深度 $d$，取 $n=d+1$。在任意深度至多 $d$ 的树的任意世界，都没有从该世界开始的长度 $d+1$ 的严格链。定理 83.3 表明 $E_{d+1}$ 不可能在那里失败，故它被这类树全体强制；然而同一定理又给出深度 $d+1$ 的反模型，说明它在直觉主义逻辑中不可证。这样任何固定深度树类都不能精确刻画全部定理。此结论只是构造出一族必须深的公式，并非按联结词数下达统一的下界。例如公式 $((p\lor(p\to\bot))\land\top)\land\top$ 恰有四个二元联结词，并且上一章的两世界反模型仍使它失败；它含 $2n=4$ 个联结词却不需要深度二。这也提示下界来自变量的逐级累积，而不是单纯数符号。

</div>

## 第八十四章

[返回第八十四章习题](84_godel_dummett_linear_kripke_completeness.md#习题)

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

**练习 84.1 题解。** 仍令 $p$ 的强制世界为 $u$ 的全部后继，$q$ 的强制世界为 $w$ 的全部后继。因为 $u,w$ 不可比，而 $v$ 在两者之下，所以 $v$ 两个字母均不强制，$u$ 强制 $p$ 而不强制 $q$，$w$ 强制 $q$ 而不强制 $p$。若 $z$ 是二者的共同后继，它同时强制 $p,q$，与原子强制持久性相符。但是蕴涵在 $v$ 需要检查每个后继，而 $u$ 已经使 $p\to q$ 失败、$w$ 已经使 $q\to p$ 失败。后来的会合世界不能消除两个较早的失败见证，故线性公理的析取在 $v$ 仍失败。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

**练习 84.2 题解。** 假设 $T\vdash_{\mathrm{GD}}C$，取其一棵有限推导，列出其中来自 $T$ 的全部未解除假设 $F_1,\ldots,F_k$。每个 $F_j$ 由于属于并集，都在某个阶段 $\Gamma_{i_j}$ 中。取 $i=\max(i_1,\ldots,i_k)$；若假设表为空则取 $i=0$。阶段上下文按包含增长，故全部假设均落在 $\Gamma_i$ 中，原推导即证明 $\Gamma_i\vdash_{\mathrm{GD}}C$。这和扩张定义保证的 $\Gamma_i\nvdash_{\mathrm{GD}}C$ 矛盾。这里每个阶段是否有限完全无关；真正需要有限的是任一条具体推导所用未解除假设的数目。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

**练习 84.3 题解。** 令不同的迹排为 $V_0\subsetneq V_1\subsetneq\cdots\subsetneq V_t$。最小迹 $|V_0|=4$，每次严格包含保证 $|V_{i+1}|\ge |V_i|+1$。因所有迹包含于大小十二的表，有 $4+t\le12$，所以 $t\le8$，世界总数 $t+1\le9$。不必恰达九个：严格增长时可能一次增加多个相关公式，或者某些公式在全部扩展理论中始终缺失。这个界只用有限迹全序与最小迹基数，没有假定每个中间基数都出现。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

**练习 84.4 题解。** 线性公理给 $(A\to\neg A)\lor(\neg A\to A)$。在第一分支，假设 $f:A\to\neg A$，再暂假设 $a:A$。蕴涵消去给 $f(a):A\to\bot$，再与 $a$ 消去得到 $\bot$。解除 $a$ 得 $\neg A$，用析取左引入得 $\neg A\lor\neg\neg A$。在第二分支，假设 $g:\neg A\to A$，再暂假设 $b:\neg A$。蕴涵消去给 $g(b):A$，再与 $b:A\to\bot$ 消去得到 $\bot$。解除 $b$ 得 $\neg\neg A$，用析取右引入得同一个目标析取。最后对线性公理使用析取消去，解除 $f,g$ 两个分支假设，因此无需任何前提即可推出 $\neg A\lor\neg\neg A$。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

**练习 84.5 题解。** 取全序 $v<w$，令 $p$ 只在 $w$ 被强制。根不强制 $p$；同时 $w$ 强制 $p$ 却不强制 $\bot$，故根也不强制 $p\to\bot$。于是根不强制排中句 $p\lor\neg p$。GD 对全序框架可靠，因此这个式子在 GD 中也不可证。练习 84.4 所证明的弱排中律则确实是 GD 定理（它只断言否定和双重否定的析取）；普通排中律在经典命题逻辑中总可证。一个已经加入线性公理却仍有普通排中律反模型的演算不等于经典逻辑。

</div>

## 第八十五章

[返回第八十五章习题](85_finite_godel_chains_and_sharp_degrees.md#习题)

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

**练习 85.1 题解。** $p,q$ 的归一化值分别为 $2/3,1/3$。合取取最小值得 $1/3$，仅 $w_3$ 强制；析取取最大值得 $2/3$，$w_2,w_3$ 强制。$p\to q$ 的前件真值大于后件，故值为 $1/3$，仍仅 $w_3$ 强制；$q\to p$ 则因前件值不超过后件，取顶值一，全部三个世界强制。直接看 $p\to q$ 时，$w_2$ 已给出前件真而后件假的见证，任何不高于 $w_2$ 的世界都看到它；而在 $w_3$ 中后件保持为真，正好得到末尾一个世界的强制段。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

**练习 85.2 题解。** 在原链中 $p\to q=1$，因为 $1/4\le3/4$；$q\to p=1/4$，因为 $3/4>1/4$，蕴涵返回后件。合取为 $1/4$。实际值集为 $\{0,1/4,3/4,1\}$，其严格保序且保底顶的映射到 $G_4$ 依次为 $0,1/3,2/3,1$。新赋值下 $p\to q=1$、$q\to p=1/3$，合取为 $1/3$。它恰是原结果 $1/4$ 的像。虽然数值间距变了，但运算只需比较次序并在允许的值中选择结果，所以整个公式价值按同一映射搬运。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

**练习 85.3 题解。** $\neg x=x\Rightarrow_{\!G}0$，故 $x=0$ 时 $\neg x=1$，否则 $\neg x=0$。将此再代入否定运算，$x=0$ 时 $\neg\neg x=0$，$x>0$ 时 $\neg\neg x=1$。因此两者最大值一直为一。取三级链的中间值 $x=1/2$，此时 $\neg x=0$，故 $p\lor\neg p$ 的值为 $\max(1/2,0)=1/2$，不足一。这个计算以有限链语义再次区分了 GD 的弱排中律和一般排中律。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

**练习 85.4 题解。** $L_2=(p_1\to\bot)\lor(p_2\to p_1)\lor p_2$。它不足一需要三个析取分量都不足一，从定理 85.5 的逐项比较得 $0<x_1<x_2<1$。三级链只有一个严格内点，故不可能满足，整个公式总取一。在四级链，取 $x_1=1/3,x_2=2/3$，三分量分别为 $0,1/3,2/3$，所以值为 $2/3$。命题 85.1 的对应中 $L$ 个世界产生 $L+1$ 个真值，因此四级反赋值对应三个世界，令 $p_1$ 在最后一世界真、$p_2$ 在最后两世界真即可；两个或更少世界只产生不超过三级的链，无法使公式失败。这给出最小世界数三。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

**练习 85.5 题解。** 三个不同字母至多需要五级 Gödel 链，每个字母独立选五个值之一，枚举总数为 $5^3=125$ 次。若只检查四级链，$L_3=(p_1\to\bot)\lor(p_2\to p_1)\lor(p_3\to p_2)\lor p_3$ 的所有赋值都取一，因为失败需要 $0<x_1<x_2<x_3<1$，至少五个不同值。在五级链取 $x_i=i/4$ 得 $L_3$ 的值 $3/4$，表明它不可证。此例只说明检查全部三字母公式的最坏情况不能省略五级链，并非每条公式都要检查这么多。例如 $(p\land q)\to r$ 在两值链取 $p=q=1,r=0$ 时已返回零，直接排除可证性。$\Gamma,C$ 的具体联结词结构可能使得检测远快于通用枚举界。

</div>

## 第八十六章

[返回第八十六章习题](86_glivenko_and_stable_conclusions.md#习题)

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

**练习 86.1 题解。** 四个赋值都使 $D$ 为真，构造可以逐一写出：
- $(p,q)=(1,1)$，前提含 $q$；临时假设 $p$，仍用已有 $q$ 的证明，解除该临时假设得 $p\to q$，再用析取左引入；
- $(1,0)$，虽然 $p\to q$ 经典为假，前提直接含 $p$，用析取右引入得到 $D$；
- $(0,1)$，同第一种路径，已有 $q$ 即能证明 $p\to q$，然后左引入；
- $(0,0)$，前提含 $\neg p$，临时假设 $p$ 产生 $\bot$，由假推出 $q$，解除 $p$ 得 $p\to q$，再左引入。

这些证明分别具有不同的明确文字假设，没有直接从四种情况自动生成不带假设的 $D$ 证明；Glivenko 定理是在添加外层双重否定并利用稳定性消除各文字假设。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

**练习 86.2 题解。** 记 $E=p\lor\neg p$。暂假设 $h:\neg E$。再临时假设 $p$，由左析取引入得 $E$，与 $h$ 导出 $\bot$，解除 $p$ 得 $\neg p$。由右析取引入又得到 $E$，重新与 $h$ 导出 $\bot$。现在解除 $h:\neg E$，得到 $\neg E\to\bot$，即 $\neg\neg E$。全程没有未解除假设留下，也没有使用普通排中律或一般双重否定消去。两次引入的析取分支分别在不同假设环境内成立，关键是第一阶段推导出了第二分支需要的 $\neg p$。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

**练习 86.3 题解。** 推论 86.5 说明 $\Gamma\vdash_{\mathrm I}\neg\neg S$。题设稳定性提供无前提式 $\neg\neg S\to S$，用蕴涵消去直接得 $\Gamma\vdash_{\mathrm I}S$，没有改变前件或后件。具体的 $p\to\neg\neg p$ 后件是双重否定，作为一个否定式当然稳定；命题 86.6 继而保证整个蕴涵稳定，虽前件 $p$ 自身不一定稳定。该蕴涵经典可证，故也直觉主义可证。直接证明时暂假设 $p$，再假设 $\neg p$ 得矛盾，解除 $\neg p$ 得 $\neg\neg p$，再解除 $p$ 即得所求。稳定性的论证提供的是对一整类结论统一的转移，而不依赖于这个简单公式的专门证明。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

**练习 86.4 题解。** 从 $\neg\neg(A\land B)$ 出发，若暂假设 $\neg A$，则另一临时假设 $A\land B$ 会经合取消去给 $A$，导出矛盾，解除该合取假设得 $\neg(A\land B)$。它与原假设矛盾，解除 $\neg A$ 得 $\neg\neg A$；用相同过程针对 $B$ 得 $\neg\neg B$，再合取引入。

反向，假设 $\neg\neg A$、$\neg\neg B$，另暂假设 $u:\neg(A\land B)$。在 $u$ 下临时假设 $A$，再假设 $B$，从两者合取引入得到 $A\land B$，与 $u$ 产生矛盾。解除 $B$ 得 $\neg B$，与原 $\neg\neg B$ 冲突；解除 $A$ 得 $\neg A$，再与原 $\neg\neg A$ 冲突；最后解除 $u$ 得 $\neg\neg(A\land B)$。这里没有把两分量的双重否定直接消去，所以不需要 $A,B$ 稳定。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

**练习 86.5 题解。** 取根 $r$ 与不可比叶 $u,w$，字母 $p$ 仅在 $u$ 被强制。否定式都由引理 86.3 后的自然演绎证明可知稳定，所以 $\neg p$ 和 $\neg\neg p$ 各自稳定。此模型中各强制情况为：

| 世界 | $\neg p$ | $\neg\neg p$ | $\neg p\lor\neg\neg p$ |
| --- | --- | --- | --- |
| $r$ | 假 | 假 | 假 |
| $u$ | 假 | 真 | 真 |
| $w$ | 真 | 假 | 真 |

第一叶 $u$ 见证根的 $\neg p$ 失败，第二叶 $w$ 强制 $\neg p$ 从而见证根的 $\neg\neg p$ 失败。但若记析取为 $S$，两个叶子都强制 $S$；因此根和每个叶子均不强制 $\neg S$，因为各自至少有一个后继强制 $S$。根的所有后继都不强制 $\neg S$，由蕴涵强制定义，根强制 $\neg S\to\bot$，即 $\neg\neg S$。根自己却不强制 $S$，故在根 $\neg\neg S\to S$ 失败。可靠性排除该稳定式可证，严格给出了析取不保稳定性的反例。

</div>

## 第八十七章

[返回第八十七章习题](87_double_negation_nucleus_and_booleanization.md#习题)

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

**练习 87.1 题解。** Gödel 链中，$\neg0=1$，而 $\neg a=0,\neg1=0$。故 $j(0)=0,j(a)=1,j(1)=1$，正则元素恰为 $H_j=\{0,1\}$，这是二值布尔代数。原格中 $a\lor\neg a=a\lor0=a<1$，所以排中式还没有得到顶值；但正则化后 $j(a\lor\neg a)=j(a)=1$。区别就在于 $a$ 本身并非正则元素，不能把它、它的否定以及原运算的结果直接看作已经在布尔化的格中。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

**练习 87.2 题解。** 写全集为 $W=\{r,u,w\}$。全部上闭集为 $\varnothing,\{u\},\{w\},\{u,w\},W$；若集合含根则必须含两个叶，除此之外叶子可任意选。否定 $\neg U=U\to\varnothing$ 由所有其后继均不在 $U$ 的世界组成。故
$$
\begin{array}{c|c|c}
U&\neg U&j(U)\\
\varnothing&W&\varnothing\\
\{u\}&\{w\}&\{u\}\\
\{w\}&\{u\}&\{w\}\\
\{u,w\}&\varnothing&W\\
W&\varnothing&W
\end{array}
$$
正则元素共有四个，按原包含为四元素布尔格。两个单叶集合是正则元素且互为布尔补。但它们的普通并 $\{u,w\}$ 不是正则的，在全体上闭集格里还小于 $W$；在正则元素格里，应该取 $\{u\}\lor_j\{w\}=j(\{u,w\})=W$。因此普通并确实不能原封不动地沿用。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

**练习 87.3 题解。** 由于 $a\le j(a)$，凡满足 $z\land j(a)\le c$ 的 $z$ 也满足 $z\land a\le c$，故 $j(a)\to c\le a\to c$。反向取 $h=a\to c$，则 $h\land a\le c$，命题 87.1 给
$$
j(h)\land j(a)=j(h\land a)\le j(c)=c.
$$
再由 $h\le j(h)$ 得 $h\land j(a)\le c$。剩余关系给 $a\to c=h\le j(a)\to c$。两方向合并得所求等式。这里不要求前件正则，而是在后件为固定点时，使用保交闭包把前件替换为其正则化。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

**练习 87.4 题解。** 由扩张性 $a\le j(a)$ 及否定反序性，$\neg j(a)\le\neg a$；另一方面将扩张性用于 $\neg a$ 得 $\neg a\le j(\neg a)=\neg j(a)$，故三重否定等于单重否定。对 $z=\neg(a\lor\neg a)$，有 $z\land a=0$ 以及 $z\land\neg a=0$，分别给 $z\le\neg a$ 和 $z\le j(a)$。而 $\neg a\land j(a)=0$，所以 $z=0$，取否定得 $j(a\lor\neg a)=1$。若原格是布尔代数，任何元素 $a$ 的格补 $a^c$ 满足 $z\land a=0$ 当且仅当 $z\le a^c$（反向用分配及补的性质分解 $z$）；故 Heyting 否定就是布尔补。布尔补二次回到原元素，于是 $j(a)=a$ 对所有元素成立，$H_j=H$，所有改写运算也与原来的重合。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

**练习 87.5 题解。** 由 $\neg a\le a\to b$、$b\le a\to b$，取反序的否定得 $\neg(a\to b)\le j(a)\land\neg b$。反向令 $h=j(a)\land\neg b$，$k=h\land(a\to b)$。因为 $(a\to b)\land a\le b$，有 $k\land a\le\neg b\land b=0$，故 $k\le\neg a$。但 $k\le h\le j(a)$，所以 $k=0$，剩余关系给 $h\le\neg(a\to b)$，得到等式。另由对任意 $z$ 的连续伴随
$$
z\le\neg(x\land y)\quad\Longleftrightarrow\quad
z\land x\land y=0\quad\Longleftrightarrow\quad
z\le x\to\neg y,
$$
有 $\neg(x\land y)=x\to\neg y$。现在对刚证等式取否定，算得 $j(a\to b)=\neg(j(a)\land\neg b)=j(a)\to j(b)$。这是从蕴涵的否定式直接导出的同一同步正则化公式。

</div>

## 第八十八章

[返回第八十八章习题](88_godel_modal_translation_and_persistence.md#习题)

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

**练习 88.1 题解。** 原集合 $V(p)=\{0,2\}$。零的后继包含一，而一不在原集合中，故零不在 $V^+(p)$。一自身也不在原集合，自反性排除一。二的唯一后继是自身，且它在原集合中，故 $V^+(p)=\{2\}$。它上闭；任何包含于原集合的上闭集都不能含零，因为零之上的一必须一并被包含，却不在原集合。它也不能含一，故只能包含二或为空。因此最大者确为 $\{2\}$。原经典赋值中一度成立而又失去的部分，被方框持久化过滤掉了。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

**练习 88.2 题解。** 令 $P=\Box p$、$N=\Box(P\to\bot)$，则 $P=p^\Box$、$N=(\neg p)^\Box$。由递推定义，
$$
(p\lor\neg p)^\Box=P\lor N,\qquad
(\neg\neg p\to p)^\Box=\Box\bigl(\Box(N\to\bot)\to P\bigr).
$$
在两个世界中，$P=\Box p$ 仅在 $v$ 为真，因为 $u$ 自反而 $p$ 在 $u$ 假。$N=\Box(P\to\bot)$ 在两个世界都假：$v$ 自身使括号中蕴涵假，而它也是 $u$ 的后继。因此排中式的翻译在 $u$ 两分量都假、在 $v$ 第一分量真；整个翻译分别为假和真。这和直觉主义排中句的原两世界反模型一致。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

**练习 88.3 题解。** 取两世界 $u<v$，普通经典字母 $p$ 只在 $v$ 真。原赋值已经持久，故直觉主义模型中 $p$ 只在 $v$ 被强制。于是 $\neg p=p\to\bot$ 在 $u$ 不被强制，因为未来世界 $v$ 强制 $p$ 却不强制 $\bot$。然而若只把原子置为 $\Box p$，又把蕴涵无框地翻为 $\Box p\to\bot$，由于 $\Box p$ 在 $u$ 为假，经典局部蕴涵在那里为真。这个错误来自省略未来世界的检查。正确翻译 $\Box(\Box p\to\bot)$ 在 $u$ 检查 $v$，因此仍假，精确保留原直觉主义真值。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

**练习 88.4 题解。** 关系为所有自环、$aRb,bRa,aRc,bRc$，没有 $cRa,cRb$，它自反传递。只在 $c$ 强制 $p$ 的集合上闭。商类为 $[a]=[b]=\{a,b\}$ 与 $[c]=\{c\}$，构成二世界链 $[a]<[c]$，商原子仅在第二类成立。三个原世界都不强制 $\neg p$，因为各自都可达 $c$，后者强制 $p$ 而不强制 $\bot$。因此每个世界的任一后继都不强制 $\neg p$，按蕴涵定义，三个世界都强制 $\neg\neg p$。在商链上作同样检查，$\neg p$ 两类均假、$\neg\neg p$ 两类均真，准确对应。这说明互相可达的两个信息点对持久语言并不提供新的区分能力。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

**练习 88.5 题解。** 公式是
$$
\bigl(\Box p\land\Box(\Box p\to\Box q)\bigr)\to\Box q.
$$
任取自反传递模型及世界 $w$，前件真时 $w\models\Box p$，且 $w\models\Box(\Box p\to\Box q)$。自反性给 $wRw$，所以从第二个方框断言取当前世界便可得 $w\models\Box p\to\Box q$。在该世界作布尔蕴涵消去，得到 $w\models\Box q$。故前件真必使后件真，整个式有效。这里直接使用自反性从已方框化的蕴涵得到当前世界上的局部蕴涵，不是把任意方框断言未经检查就移去。

</div>

## 第八十九章

[返回第八十九章习题](89_s4_canonical_models_and_transitive_filtration.md#习题)

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**练习 89.1 题解。** 取自反传递的二世界链 $u<v$，令 $p$ 只在 $u$ 真（普通经典模态原子的赋值无需持久）。$p$ 在 $u$ 真，但它的后继 $v$ 不满足 $p$，所以 $\Box p$ 在 $u$ 假。由此局部真值的蕴涵 $p\to\Box p$ 甚至不是 $\mathrm{S4}$ 的有效式。必然化若允许由尚未解除的局部假设 $p$ 推出 $\Box p$，这种后承就会错误地成立。相反，无前提的定理在全部世界均有效，故当前世界的每个后继当然都满足它，这才使对定理的必然化可靠。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**练习 89.2 题解。** 分配公理直给 $\Box(p\to q)\to(\Box p\to\Box q)$，它是无前提定理。在题设两个盒公式作为局部前提时，两次蕴涵消去先得 $\Box p\to\Box q$，再得 $\Box q$。与第三个前提 $\neg\Box q$ 产生矛盾。这一小段只用 $\mathrm K$ 的分配定理和经典命题推理，没有对局部前提必然化，也不需要额外的 $\mathrm T$ 或 $4$ 公理。因此所列集合在任何正规模态演算中都不相容。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**练习 89.3 题解。** $u$ 不满足 $p$，因自身是假后继，亦不满足 $\Box p$；因 $u$ 自身不满足 $\Box p$，也不满足 $\Box\Box p$。$v$ 的唯一后继为自身，且 $p$ 真，所以三个公式都在 $v$ 真。两个迹为 $X=\varnothing$ 和 $Y=\{p,\Box p,\Box\Box p\}$。依定义，$X$ 无方框约束，可以到 $X$ 及 $Y$；$Y$ 含 $\Box p$ 与 $\Box\Box p$，要求后继有 $p,\Box p$ 以及 $\Box\Box p$，故只能到 $Y$。新关系是原二世界链的同型。新赋值只让 $Y$ 真，$\Box\Box p$ 在 $X$ 假、在 $Y$ 真，和原世界的结果一致。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**练习 89.4 题解。** 在弱关系的两个连续步骤中，若 $\Box A\in X$，第一步只能得 $A\in Y$，不提供第二步使用规则所需要的 $\Box A\in Y$。这不是纯形式上的担忧。取自反传递原框架的三个世界 $x,y,z$，除自环之外只有 $yRz$ 一个非平凡关系。令 $p$ 在 $x,y$ 真、在 $z$ 假。取公式表 $\{p,\Box p\}$，有迹 $X=\{p,\Box p\}$、$Y=\{p\}$、$Z=\varnothing$。在弱关系中 $X$ 唯一方框约束要求后继含 $p$，所以 $X$ 弱可达 $Y$；$Y$ 无方框约束，因而弱可达 $Z$。但 $Z$ 缺少 $p$，$X$ 不能弱可达 $Z$。新关系不传递，尽管原关系传递。定理 89.4 加上的 $\Box A\in Y$ 条件在这个例子中排除了 $X$ 到 $Y$ 的新边，正为防止此类失效。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**练习 89.5 题解。** 经典命题重言式 $p\lor\neg p$ 本来就是 $\mathrm K$ 的定理，当然也是 $\mathrm{S4}$ 定理。但直觉主义的 $p\lor\neg p$ 不可证（第八十二章的二世界 Kripke 反模型），由推论 89.5，它的 Gödel 模态翻译不可在 $\mathrm{S4}$ 中证明。直接计算翻译为 $\Box p\lor\Box(\Box p\to\bot)$；取 $u<v$，令 $p$ 仅在 $v$ 真。$\Box p$ 在根 $u$ 假而在 $v$ 真，故 $v$ 使局部式 $\Box p\to\bot$ 假；它作为 $u$ 的后继也使 $\Box(\Box p\to\bot)$ 在 $u$ 假。两分量均假，从而构成有限自反传递反模型。这个反例并不反驳经典排中式本身，只反驳其改为持久信息后的翻译。

</div>

## 第九十章

[返回第九十章习题](90_definitional_cnf_and_unique_extensions.md#习题)

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**练习 90.1 题解。** 令 $a$ 对应 $p\to q$，$b$ 对应 $\neg q$，$z$ 对应根合取。定义式子句为
$$
\begin{gathered}
a\lor p,\quad a\lor\neg q,\quad \neg a\lor\neg p\lor q,\\
\neg b\lor\neg q,\quad b\lor q,\\
\neg z\lor a,\quad \neg z\lor b,\quad z\lor\neg a\lor\neg b.
\end{gathered}
$$
附加根单位子句 $z$，共九条。原式满足需要 $\neg q$ 真，即 $q=0$；此时 $p\to q$ 真要求 $p=0$。故仅有原赋值 $(p,q)=(0,0)$ 可扩充为所有子句的满足赋值。局部定义迫使 $a=b=z=1$，直接代入可检查九条子句皆真。其他原赋值仍各自有唯一满足定义式（不含最后根子句）的延拓，但它们的根值为零，因此不能满足全部九条。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**练习 90.2 题解。** 剩下的 $\neg z\lor a$ 与 $\neg z\lor b$ 只要求 $z$ 真时两输入都真。若令 $a=b=1$，则不论 $z=0$ 还是 $z=1$，这两条子句都成立。正确合取却应无条件取 $z=1$。被删掉的 $z\lor\neg a\lor\neg b$ 恰在 $a=b=1,z=0$ 时为假，原来的定义式借它排除错误的输出。保留全部方向的逻辑蕴涵使每个辅助真值被唯一决定；单向约束有时还能保持某个根条件的可满足性，但不能再直接主张定理 90.3 的任意赋值唯一延拓。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**练习 90.3 题解。** 依次从两对字母各选一个正文字，得到
$$
(x_1\lor x_2)\land(x_1\lor y_2)\land
(y_1\lor x_2)\land(y_1\lor y_2).
$$
若原式真，有一对的两字母都真，四子句分别都有一个来自此对的真文字；若原式假，每一对至少有一个假文字，选择它们所得的相应子句假，所以等价。四个特殊赋值可按取零字母列为 $(x_1,x_2),(x_1,y_2),(y_1,x_2),(y_1,y_2)$，每对中另外一个字母取一。等价 CNF 中任何非恒真子句必须在每一对至少含一个正文字，否则可以令缺失的那对两字母真，同时取其他变量使该子句假，违背原式对该子句的蕴涵。因此一个子句至多覆盖四个特殊赋值中的一种，四者都须被反驳，故至少需要四条，所写表示正好达到最小数。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**练习 90.4 题解。** 完全展开写作 $\big((p\lor q)\land(p\lor q)\big)\lor\big((p\lor q)\to p\big)$。这里 $G$ 出现三次，贡献三个析取内部节点；除此还有合取、蕴涵及根析取各一个内部节点，共六个二元节点，没有常量或否定节点。因此需要六个非原子新字母，定义式子句至多十八条，再添一个根子句则至多十九条。共享图中三处 $G$ 共用同一个析取节点，另三个节点仍分别存在，共四个二元节点，所以四个非原子新字母、至多十二条定义式子句，加上根子句至多十三条。若实际执行删除重复文字及重复恒真子句，数量还可能降低；这里计算的是定理不需任何化简的通用上界。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**练习 90.5 题解。** 后承 $F\models G$ 的定义是不存在原字母赋值使 $F$ 真而 $G$ 假，即不存在满足 $F\land\neg G$ 的原赋值。定理 90.3 将满足这一合取的原赋值与其定义式 CNF 的满足赋值通过唯一扩充一一对应，所以任何一侧存在满足赋值当且仅当另一侧存在。取否定即得所述不可满足等价。原式在扩充语言中不含新字母，因此其真假不依赖新字母取值；编码式却明确要求这些字母记录对应子式的值。比如原式 $p\land q$ 在 $p=q=1$ 时已真，但若把新增根字母取零，原式依然真而编码式假。因此不能断言在扩充语言的全部赋值上两个式子逻辑等价；正确使用的是原语言模型在编码式上的可扩充性及唯一投影。

</div>

## 第九十一章

[返回第九十一章习题](91_tree_resolution_and_falsifying_decision_trees.md#习题)

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**练习 91.1 题解。** 对前两子句在 $q$ 上归结得 $\{p\}$，对后两子句在 $q$ 上归结得 $\{\neg p\}$，再在 $p$ 上归结得空子句：
$$
\frac{
 \dfrac{p\lor q\qquad p\lor\neg q}{p}
 \qquad
 \dfrac{\neg p\lor q\qquad\neg p\lor\neg q}{\neg p}
}{\varnothing}.
$$
树高二、原子句叶四。反向决策从根询问 $p$，两个分支都再问 $q$。赋值 $(p,q)=(0,0)$、$(0,1)$、$(1,0)$、$(1,1)$ 分别反驳四条按题目次序列出的子句，并且每个赋值只反驳其中那一条。任何合法决策反证都必须为这四个赋值提供正确的原冲突，因此至少四个不同的叶标签出现。定理 91.5 把决策最少叶数四的下界也传给归结反证。所给两种树恰达该下界。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**练习 91.2 题解。** 当前节点的路径赋值为 $\alpha$，左孩子的路径为 $\alpha\cup\{x=0\}$。由归纳假设，它所得结论子句 $C_0$ 的全部文字都已被这个扩展赋值取为假。不可能出现 $\neg x$（此文字会因 $x=0$ 为真），而题设又不含正文字 $x$，故 $C_0$ 实际不依赖新增赋值，已经被 $\alpha$ 反驳。保持左归结推导作为当前节点的推导即可满足向上归纳所要求的结论不变量，且省去另一棵子树只会减少资源消耗。顶层目标不是非得在每个内节点作一次归结，而是由空路径赋值反驳所得根子句；空赋值只能反驳空子句，因此即使中间若干次丢掉一支，最终也会满足同一个空子句反证目标。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**练习 91.3 题解。** 五条原子句依次为 $x_1,\neg x_1\lor x_2,\neg x_2\lor x_3,\neg x_3\lor x_4,\neg x_4$。虚拟区间最初为 $[0,5]$，第一次问 $x_2$。
- 若 $x_2=0$，问 $x_1$。其值零时以 $x_1$ 为冲突叶，值一时以 $\neg x_1\lor x_2$ 为冲突叶。
- 若 $x_2=1$，问 $x_3$。其值零时以 $\neg x_2\lor x_3$ 为冲突叶；其值一时再问 $x_4$，值零时用 $\neg x_3\lor x_4$，值一时用 $\neg x_4$。

这棵树每条路径内查询字母都不重复，各叶的标注子句文字在路径赋值下全假。总叶数 $2+1+2=5$，最长路径含三次查询，高度三，分别等于 $4+1$ 与 $\lceil\log_2 5\rceil$。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**练习 91.4 题解。** 从原单位子句 $x_1$ 开始，与 $\neg x_1\lor x_2$ 归结得到 $x_2$；将所得单位子句与下一条蕴涵子句归结，依次得到 $x_3,\ldots,x_n$。最终把已得的 $x_n$ 与原单位子句 $\neg x_n$ 归结为空子句。这棵树使用第一、最后的两个单位子句及全部 $n-1$ 条中间子句，恰有 $n+1$ 个原子句叶。由于每一步只把前一棵树和一个新叶相接，共 $n$ 次归结，最大高度为 $n$（$n=1$ 时直接对两个单位子句作一次归结也匹配）。当 $n=7$，这种直接证明有八个叶，高度七；命题 91.6 给最少叶数八、最小高度 $\lceil\log_2 8\rceil=3$。所以直接传播已经达到最少叶数，却没有达到最小高度；中点构造给出同样八个叶而高度三的证明。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**练习 91.5 题解。** 若有空子句，归结反证可直接取标空子句的一个原子句叶，决策反证也可取无查询的一个叶，因为空赋值已经反驳空子句。这两种对象至少要一个叶且高度非负，所以最优叶数一、高度零。

若无空子句且每个完整赋值恰反驳一条原子句，另每条原子句都由某个赋值反驳，则对任意原子句选这样的赋值。在任一合法决策树中该赋值沿路径到叶，叶标注的原子句也必在此赋值下为假。唯一性使叶只能标记所选原子句，故每条都至少出现一次。若原子句共 $m$ 条，因而有叶数至少 $m$、高度至少 $\lceil\log_2 m\rceil$。但这不保证该下界可取到。例如四条子句
$$
p,\quad \neg p\lor q,\quad \neg p\lor\neg q\lor r,\quad
\neg p\lor\neg q\lor\neg r
$$
恰按 $p=0$、$p=1,q=0$、$p=q=1,r=0$ 及 $p=q=r=1$ 四种情况分别产生唯一冲突。每条均有反驳赋值。然而后两种情况的原子句各含三个不同字母；要在叶处反驳其中任一条，路径必已经查询全部三个字母，故高度至少三。先查询 $p$，在值一后查 $q$，两者均一后再查 $r$，即构成高度三的合法决策反证。最小高度三严格大于 $\lceil\log_2 4\rceil=2$。叶数下界本身没有给出平衡决策路径所需的条件。

</div>

## 第九十二章

[返回第九十二章习题](92_davis_putnam_projection_and_resolution_elimination.md#习题)

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**练习 92.1 题解。** 无主字母子句为 $p\lor r$，正组余项只有 $\{p\}$，负组余项为 $\{q\}$、$\{r\}$。归结结果为 $p\lor q$、$p\lor r$，去重后新系统为 $\{p\lor q,p\lor r\}$。若其余赋值满足新系统且 $p=0$，两条子句迫使 $q=r=1$；原子句 $x\lor p$ 于是要求 $x=1$，另外两个含 $\neg x$ 的子句已各由余项满足。若 $q=0$ 或 $r=0$，新系统保证 $p=1$，至少一个含 $\neg x$ 的原子句余项为假，所以 $x=0$。若 $p=q=r=1$，所有含主字母的子句余项均真，$x$ 可以任选。其余不满足新系统的赋值并没有可行的扩充。三个可行类型正好符合定理 92.2。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**练习 92.2 题解。** 正组余项为 $\{p\}$，负组余项为 $\{\neg p\}$。唯一归结结果 $p\lor\neg p$ 恒真，所以不必保留；无主字母的原子句也没有，新系统为空合取，在每个 $p$ 取值下都真。若 $p=0$，原来的 $x\lor p$ 要求 $x=1$，另一条子句因 $\neg p$ 为真而满足；若 $p=1$，原来的 $\neg x\lor\neg p$ 要求 $x=0$，第一条子句已由 $p$ 满足。两种情况都能重建原满足赋值，而且本例的 $x$ 恰被唯一确定为 $\neg p$。丢去恒真归结结果不会遗漏任何约束。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**练习 92.3 题解。** 先消 $p$ 时正组、负组分别来自 $p$ 与 $\neg p\lor q$，归结给 $q$，并保留无 $p$ 的 $\neg q$。故第一个新系统为 $\{q,\neg q\}$，再消 $q$ 得 $\{\varnothing\}$。对应归结反证先从 $p$ 与 $\neg p\lor q$ 得 $q$，再与 $\neg q$ 归结为空子句。反过来先消 $q$，正组来自 $\neg p\lor q$，负组来自 $\neg q$，归结给 $\neg p$，并保留 $p$。第一个新系统为 $\{p,\neg p\}$，再消 $p$ 同样得 $\{\varnothing\}$。证据先从 $\neg p\lor q$ 与 $\neg q$ 得 $\neg p$，再与 $p$ 归结为空子句。两个次序都准确反映不存在满足赋值的事实，但生成的中间单位子句不同。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**练习 92.4 题解。** 消元后系统只有一条 $a\lor b$。逐个检查原子句：
| $a$ | $b$ | 可行的 $x$ |
| --- | --- | --- |
| $0$ | $0$ | 无 |
| $0$ | $1$ | $1$ |
| $1$ | $0$ | $0$ |
| $1$ | $1$ | $0,1$ |

第一行，$x\lor a$ 与 $\neg x\lor b$ 分别强迫相反的取值，无法共同满足；第二行第一子句必须依靠 $x$，另一条已由 $b$ 满足；第三行恰相反；最后一行两条子句余项本来就真，无须限制 $x$。前三个非零对中每一份满足新系统的赋值确实可扩充，而最后一行有两个不同满足扩充，所以投影准确不意味着延拓唯一。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**练习 92.5 题解。** 消去 $x$ 分别把四条正组子句和五条负组子句两两配对，得到 $\{a_i\lor b_j:1\le i\le4,\ 1\le j\le5\}$，共二十条互异非恒真子句。对其中任意一条 $a_i\lor b_j$，令 $a_i=b_j=0$，其他全部字母取一。该子句为假，其他每条子句至少含一个取一的文字而为真。故该子句不是其余子句的逻辑后果，二十条都不能仅因其余条的逻辑蕴涵而删去。

另一种从原系统开始的完整消元次序为 $a_1,a_2,a_3,a_4,x,b_1,\ldots,b_5$。每个 $a_i$ 只作正文字且只含在一条子句中，负组为空，消元直接删除这一条子句。四步后 $x$ 仅作负文字出现，正组为空，消去它直接删除余下五条子句。随后各 $b_j$ 均已没有出现，消元为空操作。整个过程中没有新归结子句生成，最终系统为空合取。这再次说明消元顺序可使中间记录规模明显不同。

</div>

## 第九十三章

[返回第九十三章习题](93_elimination_width_and_resolution_size.md#习题)

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**练习 93.1 题解。** 对 $a,b,c,d$，先删 $a$，其邻居只有 $b$；然后图为 $b-c-d$，删 $b$ 时只有邻居 $c$；删 $c$ 时只有邻居 $d$，最后 $d$ 无邻居。四步邻居数为一、一、一、零，宽度一，没有任何填边。对 $b,c,a,d$，先删 $b$，邻居为 $a,c$，填入边 $a-c$，剩图为 $a-c-d$。再删 $c$，邻居为 $a,d$，填入边 $a-d$，剩下单边。随后删 $a$ 时邻居为 $d$，最后删孤立 $d$。四步邻居数为二、二、一、零，故宽度二，新增的边依次为 $a-c$、$a-d$。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**练习 93.2 题解。** 由团不变量，新子句只能使用所列两邻居，主字母已消去。每个字母可不出现、以正文字出现或以负文字出现，不能同时用两种符号，否则子句恒真而被删。因此候选恰包括
$$
\varnothing,\ \{p\},\ \{\neg p\},\ \{q\},\ \{\neg q\},
\ \{p,q\},\ \{p,\neg q\},\ \{\neg p,q\},\ \{\neg p,\neg q\}.
$$
共 $3^2=9$ 种。并不是九种在每次消元中都实际出现；它是可能的类型总数。无论正、负组进行多少配对归结，把同一文字集合的多次出现去重后，新结论只能是这里九种之一，而且已在证据记录中出现过的类型还可直接复用原结点。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**练习 93.3 题解。** $\mathcal C_n$ 中只有两文字子句 $\neg x_i\lor x_{i+1}$ 产生边，两个单位子句不产生边，所以原始图恰为路径 $x_1-x_2-\cdots-x_n$，$n=1$ 时为孤立单点。取次序 $x_1,\ldots,x_n$ 每次消去叶，无须填边，宽度至多一。原子句 $m=n+1$，定理 93.3 给共享归结证明节点界
$$
m+n3^1=(n+1)+3n=4n+1.
$$
第九十一章则已给出树形反证的精确最少叶数 $n+1$，和精确最小高度 $\lceil\log_2(n+1)\rceil$。本章的界计共享证明的全部节点（包括内节点），并且只是宽度推导出的粗上界；叶数只计原子句使用，树高计最长推导路径长度。因此这三个数的定义和最小化问题不同，不构成三次计算同一指标。对这个传递链，树形证明甚至已能做到全部节点 $2(n+1)-1=2n+1$，也说明粗上界未必锐利。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**练习 93.4 题解。** 令中心为 $x$，四叶为 $a_1,a_2,b_1,b_2$，取
$$
\mathcal C=\{x\lor a_1,x\lor a_2,\neg x\lor b_1,\neg x\lor b_2\}.
$$
原图只有中心连接四叶。先消中心恰生成四条 $a_i\lor b_j$（$i,j=1,2$），无重复恒真结果，全部叶仍存活；它们的实际原始图有四条跨两组的边，是完全二分图。图消元却在中心被删前把全部四邻居两两连边，得到六边完全图，其中还含 $a_1-a_2$、$b_1-b_2$ 两条未实际生成子句联系的边。故填边图只是安全上界。先消中心的宽度为四，其余步骤最多三邻居。若次序取 $a_1,a_2,b_1,b_2,x$，每个叶只有中心一个邻居，且字母只作单一正文字出现，消去时没有另一符号的组可配对，直接删除各自原子句；中心最后成为孤立点，宽度一，全程没有新归结结果。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**练习 93.5 题解。** 原图为完全图 $K_n$，无论首先选哪个顶点，都有恰 $n-1$ 个邻居，故消元宽度不小于 $n-1$。删顶点后仍为较小的完全图，不需要额外填边，后续邻居数依次递减，故整个宽度恰为 $n-1$。但这是定理 93.3 用来给出上界的参数，不是任何系统的证明下界。例如对 $n\ge3$，取原子句系统 $\{p_1,\neg p_1,p_1\lor p_2\lor\cdots\lor p_n\}$。大子句使原始图确为 $K_n$，前两个单位子句却可以直接归结为空子句，只用两个原子句叶和一个归结节点，共三个节点，严格小于 $3^{n-1}$。若允许原空子句，还可以对所有 $n\ge2$ 取大子句加一个空子句，图仍完全而反证仅一个节点。结构参数大时只是这种特定方法给出的通用上界较大，不能代替真正的最小证明规模下界。

</div>

## 第九十四章

[返回第九十四章习题](94_tree_decompositions_and_exact_elimination_width.md#习题)

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**练习 94.1 题解。** 该顺序依次删除路径端点，邻居集分别为 $\{b\},\{c\},\{d\},\varnothing$。于是
$$
B_a=\{a,b\},\quad B_b=\{b,c\},\quad B_c=\{c,d\},\quad B_d=\{d\}.
$$
它们的父指针依次为 $a\mapsto b$、$b\mapsto c$、$c\mapsto d$，最后 $d$ 无父节点；可在 $B_d$ 外接一个空袋作总根。原始三边分别在前三个袋内。含 $a$ 的袋只有 $B_a$，含 $b$ 的袋为相邻的 $B_a,B_b$，含 $c$ 的袋为相邻的 $B_b,B_c$，含 $d$ 的袋为相邻的 $B_c,B_d$。各顶点袋集合非空且连通，所以运行交集成立。最大袋大小二，对应宽度一；额外空袋不会增加宽度。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**练习 94.2 题解。** 三角形完全图的任意首个消元顶点都有两个邻居，第二个只余一个邻居，第三个没有邻居，故最小消元宽度为二；定理 94.4 给树宽二，单个三元袋也直接给这一上界。对四环，任意首选顶点的原邻居数均为二，所以任何次序的宽度至少二，树宽一不可能。取 $a,b,c,d$ 次序，先消 $a$，邻居为 $b,d$，填入边 $b-d$；剩下三角形 $b-c-d$。再消 $b$ 时邻居为 $c,d$，二者原已相邻；后续邻居数一、零。因此此顺序宽度二，树宽也为二。相应的森林无环性质并不是这里排除树宽一所必需的，首步邻居数下界已经足够。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**练习 94.3 题解。** $a$ 属于叶袋但不属于相邻的 $B_s$。若它还出现在另一袋，路径从这个叶到另一袋必须经过 $B_s$，运行交集会迫使 $a\in B_s$，矛盾。所以 $a$ 仅在 $B_t$ 中出现。任何图边 $\{a,v\}$ 都要由包含两端的袋覆盖，唯一能够含 $a$ 的袋是 $B_t$，故其邻居 $v$ 必在 $B_t$ 中。若恰有 $b,c$ 两邻居，消元在二者间填边（已有则无需新增），删去 $a$。把叶袋改成 $\{b,c\}$，就能覆盖这条新边；其他边覆盖和其他顶点的袋出现集合均不改变，因此分解合法且宽度不增。此时缩小的叶袋还是 $B_s$ 的子集，若需要，还可将这个叶节点整个移去，仍满足运行交集及所有边的覆盖。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**练习 94.4 题解。** 对森林，反复删除叶和孤立点得到宽度至多一的消元顺序，因为每次最多有一个邻居，没有可填的两邻居边，删除后仍为森林。定理 94.4 给树宽至多一。若它至少含一条边，任何分解都必须有一个同时含两个边端点的袋，故最大袋大小至少二，树宽至少一，结合上界得恰一。对非空无边图，可把每个顶点各放在一个单点袋，再把这些袋任意连成一棵树；每个顶点只出现一次，运行交集成立，边覆盖没有待覆盖的边。最大袋大小一，宽度零。按本章宽度始终非负的约定，下界零自动成立，因此树宽恰零。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**练习 94.5 题解。** 所给袋大小至多三，即分解宽度不超过 $k'=2$。定理 94.4 的构造可以从这份分解直接得到宽度至多二的消元次序，无需证明它达到最小值。应用定理 93.3，所有新生成子句的宽度至多二，原子句宽度至多三，共享归结反证节点数最多
$$
m+n3^{k'}=45+20\cdot 9=225.
$$
所以这组上界一直是有效见证界，无论分解是否最优。若真实树宽还更小，可能得到更好的上界，但这份分解已经足够支撑上述两个具体数值。

</div>

## 第九十五章

[返回第九十五章习题](95_tree_decomposition_satisfiability_tables.md#习题)

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**练习 95.1 题解。** 不能。虽然 $\{a,b\}$、$\{b,c\}$、$\{a,c\}$ 三条图边都各由一个袋覆盖，且每个顶点出现两次，但是 $a$ 的两个袋位于分解树路径的首尾，中间袋 $\{b,c\}$ 不含 $a$。含 $a$ 的树节点集合不连通，违反运行交集性质。所以此例不能应用引理 95.1 的团同袋推论，也不能据此称三角形有宽度一的分解。取单个袋 $\{a,b,c\}$ 则所有顶点和边均被覆盖，每个顶点只在这一节点出现，运行交集成立，得到宽度二的合法分解。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**练习 95.2 题解。** 孩子的局部约束是 $\neg b\lor c$ 与 $\neg c$。它是叶袋，故逐项检查即可：
| $b$ | $c$ | 孩子表 $F_s$ |
| --- | --- | --- |
| $0$ | $0$ | $1$ |
| $0$ | $1$ | $0$ |
| $1$ | $0$ | $0$ |
| $1$ | $1$ | $0$ |

对交集 $\{b\}$ 作存在投影：$M_s(b=0)=1$，$M_s(b=1)=0$。根要求本袋赋值满足 $a\lor b$，同时匹配孩子边界表。只有 $b=0$ 可以匹配，根局部子句随即迫使 $a=1$。故根 $(a,b)=(1,0)$ 为唯一真项；从孩子的匹配真项 $(b,c)=(0,0)$ 恢复 $c=0$，完整赋值 $(1,0,0)$ 满足三条原子句。根表其余三项要么反驳本袋子句，要么在孩子边界表中没有可扩充的赋值。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**练习 95.3 题解。** 第一个孩子由 $\neg q$ 强制 $q=0$，于是 $p\lor q$ 强制 $p=1$。其表在交集 $\{p\}$ 上的投影恰为 $M_1(0)=0,M_1(1)=1$。第二个孩子由 $\neg r$ 强制 $r=0$，于是 $\neg p\lor r$ 强制 $p=0$，故 $M_2(0)=1,M_2(1)=0$。各个孩子都有一个真项，但根的两个候选赋值 $p=0$ 与 $p=1$ 都不能同时匹配两张边界表，根表两项均为假。由定理 95.4，全系统不可满足。不可满足的原因是两个子问题共享的边界条件不一致，而不是其中任一子问题自身不可满足。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**练习 95.4 题解。** 从一个孩子的含 $x$ 后代袋到另一个孩子的含 $x$ 后代袋的唯一路径必先经过第一个孩子的袋、根袋、第二个孩子的袋。含 $x$ 的节点诱导连通子树，意味着唯一路径上的这些袋都含 $x$。因此 $x$ 在两条父子边的交集中都被记录。父袋赋值 $\alpha$ 一旦固定 $x$ 的取值，每个孩子只有在其真表项的投影与 $\alpha$ 在交集上完全一致时才可选；两个孩子若提出不同的 $x$ 值，不可能都匹配同一个 $\alpha$。递推在检查 $M_s(\alpha|_{I_s})$ 时就会排除至少一份不匹配的选择。这正是只通过交集即可防止全局赋值冲突的结构原因。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**练习 95.5 题解。** 宽度三意味着每袋最多四个字母，每袋至多 $2^4=16$ 个赋值。十个袋最多有 $10\cdot16=160$ 个袋表项。分解树有九条边，交集中也至多四个字母（两个袋甚至可以相同），故九张边界表总共至多 $9\cdot16=144$ 个表项。命题 95.5 中按给定公式而不计隐藏常数的规模为
$$
(k+1)2^{k+1}(s+m)
=4\cdot16\cdot(10+30)=2560.
$$
它估计的是已知宿主和分隔位置之后的逐项文字检查、边界索引与读写等基本操作规模，不代表某种机器上必定恰有二千五百六十条指令；例如局部子句实际上较短，短路判断或较小交集都可降低实际工作。袋表的空间界则直接来自可能的索引数，不能与全部操作量混为一谈。

</div>

## 第九十六章

[返回第九十六章习题](96_binary_clause_implication_graphs_and_refutations.md#习题)

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**练习 96.1 题解。** $p\lor\neg q$ 贡献 $\neg p\to\neg q$ 和 $q\to p$；$\neg p\lor r$ 贡献 $p\to r$ 与 $\neg r\to\neg p$；单位子句 $q$ 贡献 $\neg q\to q$。于是有路径
$$
\neg r\longrightarrow\neg p\longrightarrow\neg q
\longrightarrow q\longrightarrow p\longrightarrow r.
$$
前三步利用两条二元子句的对偶方向及单位子句，随后沿正向传播得到 $r$。这说明 $\neg r$ 若为真就会又迫使 $r$ 真，因此任一原系统的满足赋值都必须使 $r$ 为真。但只有单向路径从 $\neg r$ 到 $r$，还不能据此断言整个系统不可满足；例如三个字母全取一确实满足原子句。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**练习 96.2 题解。** 原三子句产生边 $\neg p\to p$、$p\to q$、$\neg q\to\neg p$ 以及 $q\to\neg q$。所以从 $p$ 到 $\neg p$ 有路径 $p\to q\to\neg q\to\neg p$，反向路径为单边 $\neg p\to p$。沿前一条路径，第一边对应 $\neg p\lor q$，下一边 $q\to\neg q$ 对应单位子句 $\neg q$；此时已经可在 $q$ 上归结得 $\neg p$，不再需要该路径剩余的第三边。反向路径证据恰为单位子句 $p$。因此完整反证为
$$
\frac{\dfrac{\neg p\lor q\qquad\neg q}{\neg p}\qquad p}{\varnothing},
$$
三个原子句叶、两个内节点，共五个节点。路径构造容许提前得到目标单位而省去后续路径边，所以叶数实际小于两条完整路径长度之和四。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**练习 96.3 题解。** $\neg p\lor q$ 产生 $p\to q,\neg q\to\neg p$；$q\lor r$ 产生 $\neg q\to r,\neg r\to q$。没有有向环，六个文字各为独立强连通分量。可选拓扑次序为
$$
\neg q,\ \neg r,\ p,\ \neg p,\ r,\ q.
$$
四条边都从左边较早位置指向右边较晚位置。按相反文字编号比较，$p$ 早于 $\neg p$，故 $p=0$；$q$ 晚于 $\neg q$，故 $q=1$；$r$ 晚于 $\neg r$，故 $r=1$。代入原系统，第一条子句由 $\neg p,q$ 均真而满足，第二条由 $q,r$ 均真而满足。其他拓扑次序可能给不同的满足赋值，但正确性证明保证每种由合法次序计算的赋值都满足全部子句。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**练习 96.4 题解。** 不足以判定。取系统 $\{\varnothing,\{p\}\}$，原空子句在所有赋值下为假，所以整个系统不可满足。如果仅用非空子句建蕴涵图，只得到边 $\neg p\to p$，两个文字不在同一个强连通分量，图判据并未发现双向冲突。空子句不是任何一个普通局部文字蕴涵的同义式，因而不能用定义中的边完全表示，必须在构建蕴涵图之前单独检查并处理。它本身就是只需一个叶、宽度零的归结反证。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**练习 96.5 题解。** $n=10$ 时，两个相反文字的互达路径都可缩为长度至多 $2n-1=19$ 的简单路径。两棵路径导出的单位归结子树在根处归结，叶数至多 $19+19=38$，全部节点最多 $2\cdot38-1=75$，所有子句宽度至多二。如果原系统已有空子句，直接用一个节点即可。这里的证明上界来自蕴涵图只有二十个文字顶点以及二元边传播的局部归结规则，不需要原始无向图的任何树宽限制；即使原始图为十元完全图，结论仍适用。

</div>

## 第九十七章

[返回第九十七章习题](97_majority_closed_relations_and_binary_clause_definability.md#习题)

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**练习 97.1 题解。** $\neg p\lor q$ 排除唯一赋值 $(p,q)=(1,0)$，其他三个二元赋值均满足。若三份满足赋值的逐位多数等于被排除赋值，其中至少两份的 $p$ 为一，也至少两份的 $q$ 为零。这两个至少二元的下标集合都包含于三份赋值的下标集合，必有公共下标。对应原赋值就同时具有 $p=1,q=0$，矛盾于它原本满足 $\neg p\lor q$。故多数赋值不会落在唯一禁止模式上，满足集合多数闭合。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**练习 97.2 题解。** 将三个坐标命名为 $p,q,r$。关系正是 $p=q$ 且 $r$ 任意，所以三个一元投影都是 $\{0,1\}$，均无缺失模式。对 $(p,q)$，仅允许 $(0,0),(1,1)$，缺少 $(0,1),(1,0)$；对 $(p,r)$、$(q,r)$，各允许全部四种二元模式，无缺失。由定理 97.3，只写两条相应禁止式
$$
(p\lor\neg q)\land(\neg p\lor q).
$$
它正要求 $p=q$，不限制 $r$，满足集合恰为所给的四元素关系。直接从多数运算看，若三份赋值各自满足第一、二坐标相等，那么它们第一坐标的三个输入与第二坐标的三个输入完全相同，两个多数结果必相同；第三坐标本来任意，因此所得赋值仍在关系内。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**练习 97.3 题解。** 三元偶校验关系由 $(0,0,0),(0,1,1),(1,0,1),(1,1,0)$ 组成。任意指定其中两个坐标为 $(b,c)$ 后，剩余坐标可以唯一取 $b+c$ 模二，使三者之和为偶。因此每一个二坐标投影都为全体四种二值模式。所有八个三元赋值都通过这些二坐标投影检查，但原来关系只有四个成员。这与引理 97.2 不冲突，因为该引理还有多数闭合性前提。前三个列出的成员的多数是 $(0,0,1)$，具有奇数个一，故不在偶校验关系中。缺少这种代数闭包时，局部投影并不能保证恢复整体约束。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**练习 97.4 题解。** 正组、负组分别来自 $p\lor x$ 与 $\neg x\lor q$，余项为 $\{p\}$ 和 $\{q\}$。归结并集为 $\{p,q\}$，无其他原子句，消元后恰为 $p\lor q$。从原赋值直接看，若 $p=q=0$，两子句分别迫使 $x=1,0$，不可能满足；若 $p=0,q=1$，取 $x=1$ 可行；若 $p=1,q=0$，取 $x=0$ 可行；若 $p=q=1$，$x$ 任意。故投影仅排除 $(0,0)$，和归结结果完全一致。即使进一步采用很多辅助变量，每一步消元仍将至多一个文字的余项两两归结合并，生成至多两个文字的子句。因此二元编码式的任意存在投影仍二元可定义；由推论 97.4 和上一题的偶校验反例，不可能这样得到三元偶校验关系的精确模型投影。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**练习 97.5 题解。** 取完整赋值 $a=(1,1,0)$（按 $p,q,r$ 顺序）。它使三个文字 $\neg p,\neg q,r$ 均假，因此作为完整赋值无法再扩充成满足赋值。但只限制 $(p,q)=(1,1)$ 时，可令 $r=1$；只限制 $(p,r)=(1,0)$ 时，可令 $q=0$；只限制 $(q,r)=(1,0)$ 时，可令 $p=0$。这些都是满足赋值，也自动给出对应的一元限制的满足扩充。取这三份完整满足赋值 $(1,1,1),(1,0,0),(0,1,0)$，其第一、二坐标多数为一，第三坐标多数为零，所得 $(1,1,0)$ 恰是反例。故满足关系不多数闭合，由定理 97.3 不能用二元子句精确表示。这个例子具体显示一条宽度为三的子句就足以让推论 97.5 的局部延拓结论失败。

</div>

## 第九十八章

[返回第九十八章习题](98_horn_definability_and_least_models.md#习题)

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**练习 98.1 题解。** 这三个真下标集合按包含排列为 $\varnothing\subseteq\{p\}\subseteq\{p,q\}$。任取两个，其交即其较小者，仍是关系成员，因此交闭合。全部候选集合中唯一缺失的是 $A=\{q\}$；$R_A$ 只包含 $\{p,q\}$，交为 $\{p,q\}$，其中比 $A$ 新增加了 $p$。由定理 98.3 所构造的分离规则就是 $q\to p$，即 Horn 子句 $\neg q\lor p$。它只排除 $q=1,p=0$，恰得到所给关系。初始正规则闭包没有事实，空集即可稳定而满足规则，故最小模型为 $\varnothing$，亦即 $p=q=0$。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**练习 98.2 题解。** 空前件事实 $p$ 在第一轮推出 $p$，第二轮利用 $p\to q$ 推出 $q$，第三轮利用 $(p\land q)\to r$ 推出 $r$。所以
$$
M_0=\varnothing,\quad M_1=\{p\},\quad M_2=\{p,q\},
\quad M_3=M_*=\{p,q,r\}.
$$
在每轮中均只使用上一轮已经得到的字母，下一次扩张后不再增加。因为禁止规则 $r\to\bot$ 的前件 $r$ 在 $M_*$ 中，故系统不可满足。相应的前向证据依次使用事实 $p$，由 $p,p\to q$ 得 $q$，用合取引入得 $p\land q$，再用蕴涵消去得 $r$，最后由 $r,r\to\bot$ 得 $\bot$。每个新结论的来源都可以独立逐步检查。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**练习 98.3 题解。** 去掉禁止规则后，正规则的闭包过程没有改变，所以它仍推出 $p,q,r$，但不会推出无任何出现的 $s$。因此最小模型真下标集合为 $\{p,q,r\}$，对应 $p=q=r=1,s=0$。所有模型都必须包含这三个字母（事实和两条蕴涵迫使），而 $s$ 没有约束，故仅有 $\{p,q,r\}$ 和 $\{p,q,r,s\}$ 两个模型。若要求 $s=1,r=0$，添加事实 $s$ 和禁止规则 $r\to\bot$。新的正闭包包含 $p,q,r,s$，于是违反新增禁止规则。定理 98.4 给附加部分赋值不可延拓，尽管单独指定 $s=1$ 本来完全可行。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**练习 98.4 题解。** 原规则对应子句 $\neg p\lor x$、$\neg x\lor q$。消去 $x$ 时正、负组余项分别为 $\{\neg p\}$ 与 $\{q\}$，只产生一个非恒真归结子句 $\neg p\lor q$，即 Horn 规则 $p\to q$。若 $p=1,q=0$，原第一规则迫使 $x=1$、第二规则迫使 $x=0$，无延拓，恰为投影所排除。若 $p=q=0$，第二规则迫使 $x=0$；若 $p=q=1$，第一规则迫使 $x=1$；若 $p=0,q=1$，第一规则前件为假、第二后件为真，$x$ 的两个取值都可行。因此投影是满足 $p\to q$ 的三个模式，在其中一个模式上有两种扩充，在另两个模式上扩充唯一。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**练习 98.5 题解。** 禁止规则 $(p\land q)\to\bot$ 就是 $\neg p\lor\neg q$。满足真下标关系为 $\{\varnothing,\{p\},\{q\}\}$，任意两个成员取交，若单点相同则还是该单点，否则为空集，均在关系内，所以交闭合，最小模型为空集。原子句有两个文字且零个正文字，同时满足二元子句的宽度至多二和 Horn 正文字至多一两个条件。它因此既属于二元 CNF 表示类也属于 Horn 表示类。这与本章末尾的反例相容：两种类不互相包含，却有非平凡的公共部分。

</div>

## 第九十九章

[返回第九十九章习题](99_affine_boolean_relations_and_linear_certificates.md#习题)

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**练习 99.1 题解。** 关系 $R$ 不含零向量，所以不可能是线性子空间。取 $a=(0,0,1)$，则 $R+a=\{(0,0,0),(1,1,0)\}$ 是一维线性子空间，由向量 $(1,1,0)$ 张成，故 $R=a+L$。令三坐标为 $x,y,z$，它的精确线性方程定义是
$$
x+y=0,\qquad z=1.
$$
这要求 $x=y$、$z=1$，恰有两个所列成员。任取三个成员，由第一式相加仍得零，由第二式相加得到 $1+1+1=1$（模二），所以三元异或仍属于 $R$。而两个不同成员的二元异或为 $(1,1,0)$，不在关系中，具体显示了三元与二元闭包的区别。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**练习 99.2 题解。** 按变量次序 $(x,y,z)$，矩阵及右端为
$$
H=\begin{pmatrix}
1&1&0\\
0&1&1\\
1&0&1
\end{pmatrix},\qquad
b=\begin{pmatrix}0\\0\\1\end{pmatrix}.
$$
取来源列向量 $c=(1,1,1)^{\mathsf T}$。三行左端在模二加法下每个字母都恰出现两次，所以 $c^{\mathsf T}H=(0,0,0)$；右端和为 $0+0+1=1$，即 $c^{\mathsf T}b=1$。这直接给出矛盾行 $0=1$，无需知道某个消元程序具体用了哪些主元。原三个方程若同时成立，其相加必成立，所以该向量是可以从原方程独立验证的不可满足证据。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**练习 99.3 题解。** 两行系数分别为 $(1,1,0,0)$ 和 $(0,1,1,0)$，它们非零且不相同。在 $\mathbb F_2$ 上两个非零不同行线性独立，故秩为二。方程给 $x=1+y,\ z=y$，而 $y,w$ 各可独立任选一个二值，故每一种 $(y,w)$ 给唯一模型 $(x,y,z,w)=(1+y,y,y,w)$。当 $y=0$ 时得到 $(1,0,0,0)$、$(1,0,0,1)$；当 $y=1$ 时得到 $(0,1,1,0)$、$(0,1,1,1)$。总数为四，正与推论 99.4 的 $2^{4-2}=4$ 一致。这也明确展示了该非空解集是一份二维线性空间的仿射平移。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**练习 99.4 题解。** 把两个方程相加，得到 $p+q=1$，因 $x+x=0$ 而消去 $x$。故这是任何原解的必要条件。反之，若剩余值满足 $p+q=1$，取 $x=q$，第二式 $x+q=0$ 成立，第一式 $p+x=1$ 也由投影条件成立。所以所得投影方程准确。可扩充的两个模式分别为 $(p,q)=(0,1)$，对应 $x=1$，以及 $(1,0)$，对应 $x=0$；其余 $(0,0),(1,1)$ 均不满足投影方程而不可扩充。本例投影为一个奇校验约束，且每个可行剩余赋值都有唯一的 $x$ 扩充。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**练习 99.5 题解。** 偶校验关系为 $R=\{(x,y,z):x+y+z=0\}$。三份满足赋值相加仍满足，因对应的三个右端零相加为零，所以对三元异或闭合。但两个成员 $(0,1,1)$、$(1,0,1)$ 的逐位交为 $(0,0,1)$，具有奇校验，不属于 $R$。又三个成员 $(0,0,0),(0,1,1),(1,0,1)$ 的逐位多数也为 $(0,0,1)$，故不多数闭合。第九十八章的 Horn 交闭包定理与第九十七章的二元多数闭包定理分别排除这两类直接定义；两章的投影保持推论还保证任意以它们各自为唯一允许类型的辅助字母编码，在存在消元后依然保各自的闭包。因此既不能用 Horn 系统、也不能用二元子句系统借助原语言外的字母精确投影出这个偶校验关系。线性方程可直接表示它，不受上述限制。

</div>

## 第一百章

[返回第一百章习题](100_boolean_quotient_and_polynomial_infeasibility_certificates.md#习题)

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**练习 100.1 题解。** 在变量 $x,y$ 下，$\delta_{(1,0)}=x(1-y)$、$\delta_{(0,1)}=(1-x)y$。因为在布尔商环中 $x^2=x$、$(1-y)^2=1-2y+y^2=1-y$，所以 $\delta_{(1,0)}^2=x(1-y)=\delta_{(1,0)}$。交换两个变量的角色同理得另一幂等式。两个指示多项式的乘积含因子 $x(1-x)=x-x^2=0$，因此乘积为零。每个式在自己的零一赋值点取一，另一个点取零，和指示函数的幂等、正交性质一致。其余两个零一点上它们也都取零。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**练习 100.2 题解。** 商环内 $x^3=x$、$y^2=y$，故 $x^3y^2-xy$ 的多线性代表为 $xy-xy=0$。在普通环中可以先单独归约 $x$，再归约 $y$：
$$
\begin{aligned}
x^3y^2-xy
&=(x^3-x)y^2+x(y^2-y)\\
&=(x+1)y^2(x^2-x)+x(y^2-y).
\end{aligned}
$$
第二行是普通多项式恒等式，因为 $(x+1)(x^2-x)=x^3-x$。它给出了所需的两个布尔生成元的倍数，表明原差确实属于布尔理想，而不是未经证明地将一般域变量视为取位值。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**练习 100.3 题解。** 三文字的假指示因子依次是 $1-x,y,1-z$，因此反驳多项式为 $(1-x)y(1-z)$。唯一使三个因子都取一的赋值是 $x=0,y=1,z=0$；恰在此赋值三个文字都假，原子句被反驳。任一其他三字母赋值至少使其中一个因子为零，从而反驳多项式为零。三个因子分别依赖三个不同字母，各为一次多项式，因此乘积是多线性的，总次数不超过三。实际上展开中含单项式 $xyz$，其系数为一，所以这里次数恰三。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**练习 100.4 题解。** 三条子句的反驳式依次是
$$
f_{\{x\}}=1-x,\qquad
f_{\{\neg x,y\}}=x(1-y),\qquad
f_{\{\neg y\}}=y.
$$
将它们代入所给右端，计算
$$
(1-x)+x(1-y)+xy=1-x+x-xy+xy=1.
$$
这个计算只用普通多项式加减与分配律，没有使用 $x^2=x$ 或 $y^2=y$，所以在普通多项式环中已经恒等成立。这意味着可取相应乘数 $1,1,x$，不需额外的布尔方程倍数。若三原子句都满足，则上述三个反驳式都为零，代入恒等式产生 $1=0$，正是一个可独立重算的代数反证。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**练习 100.5 题解。** 在 $\mathbb F_2[x]$ 中，两单位子句的反驳式为 $1-x$ 与 $x$，其中 $1-x=1+x$。有普通多项式恒等式
$$
(1+x)+x=1
$$
（因特征二使 $x+x=0$）。乘数均取常数一，这就是反证证书。在零一赋值内，$f_{\{x\}}=0$ 要求 $x=1$，$f_{\{\neg x\}}=0$ 要求 $x=0$，任何域的零、一都互异，换用 $\mathbb F_2$ 并不会改变这两个约束的共同可满足性。两个乘积的多线性代表都只有一次，最高次数一，证书也不需要额外布尔方程。特征选择只改变系数运算的写法，并不在本例中创造新的允许赋值。

</div>

## 第一百零一章

[返回第一百零一章习题](101_resolution_simulation_by_boolean_polynomial_calculus.md#习题)

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**练习 101.1 题解。** 已有 $f=0$ 后，第一条新证明行是用变量乘法规则得 $xf=0$。第二条用线性组合规则（系数分别为 $1,-1$）从 $f=0,xf=0$ 得 $f-xf=0$，其左端等于 $(1-x)f$。若系数域为特征二，$-1=1$，第二条仍表示 $f+xf=(1+x)f$，而 $1+x=1-x$，完全是同一目标式。两个步骤均在指定演算内合法；取商环多线性代表不会提高这些计算的次数。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**练习 101.2 题解。** 两个原前提为 $A=(1-x)(1-p)=0$、$B=x(1-q)=0$。新行可依次写为
$$
\begin{aligned}
qA&=0,\\
A-qA&=(1-q)(1-x)(1-p)=0,\\
pB&=0,\\
B-pB&=(1-p)x(1-q)=0,\\
(A-qA)+(B-pB)&=(1-p)(1-q)=0.
\end{aligned}
$$
第一、三行为变量乘法，第二、四、五行为线性组合，最后一行的左端恰是归结结果 $p\lor q$ 的反驳式。前提次数二，乘法中间式和减法中间式只使用 $p,q,x$ 三个字母，最高次数三；最后相加消掉主字母因子，次数二。该步骤正好用新增五行，等于定理 101.2 在两个单文字余项下给出的 $2+2+1=5$ 上界。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**练习 101.3 题解。** 前提为 $(1-x)(1-p)=0$ 与 $x(1-p)=0$，本例可以直接将二者相加得到 $((1-x)+x)(1-p)=1-p=0$，它就是单位子句 $p$ 的反驳约束。若严格使用定理 101.2 的通用模拟，乘上另一余项因子后再相加会得到 $(1-p)^2$；但在布尔商环中
$$
(1-p)^2=1-2p+p^2=1-2p+p=1-p.
$$
所以重复余项的乘因子不会留下额外的代数限制，商环的幂等关系与子句文字集合的去重恰相对应。此实际推导只需新增一行，总次数最多二；通用模拟的五行上界在这里并不精确。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**练习 101.4 题解。** 三条初始行是 $1-x=0,\ x(1-y)=0,\ y=0$。先从第三行用变量乘法规则得到 $xy=0$；第二条初始行与这个新行相加得 $x(1-y)+xy=x=0$；再与第一条初始行相加得 $(1-x)+x=1=0$。这些恰是三条新证明行，第一条的乘法次数二，第二、三条线性组合之后次数分别一、零；初始行最大次数二，所以整个推导的多线性代表最高次数二。这里不必对所有四份两变量赋值逐点写出指示函数证书，直接传播原子句的代数等式便可产生很短的反证。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**练习 101.5 题解。** 取 $W=3,L=20,M=50$，推论 101.3 给最高次数 $W+1=4$。证明行数至多
$$
L+(4W+1)M=20+13\cdot50=670.
$$
这里只计每条多项式等式作为一行，计算某条多项式在一行内有多少单项式不计入这个数。一份次数四的多线性式可以有常数及许多四次以下的单项式；即便它只占一个证明行，其展开书写也可能很长。因此不能直接断言单项式总数不超过六百七十。若要控制该指标，还应另外跟踪每行的变量支撑和非零系数项数或选定某种稀疏表示格式。次数界与行数界依然成立，只是不能把它们误当成对整个多项式证明打印长度的同一界。

</div>

## 第一百零二章

[返回第一百零二章习题](102_boolean_function_degree_and_finite_differences.md#习题)

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**练习 102.1 题解。** 用字母 $x,y$ 表示两个坐标。空集单项式的系数是 $f(0,0)=2$；一次系数依次为 $f(1,0)-f(0,0)=1$ 和 $f(0,1)-f(0,0)=3$；二次系数由反演公式给
$$
f(1,1)-f(1,0)-f(0,1)+f(0,0)=11-3-5+2=5.
$$
故唯一多线性代表为 $2+x+3y+5xy$。直接代入四个零一点，依次得到 $2,3,5,11$。二次系数非零，布尔次数恰二；任何普通多项式若有更低次数，在归约为多线性式后仍没有二次项，与唯一性矛盾。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**练习 102.2 题解。** 四个值依次为 $0,0,1,3$。第一阶差分列为 $0,1,2$，第二阶差分列为 $1,1$，第三阶差分列为 $0$。因此从零下标读取的四个系数是 $F(0)=0,\Delta F(0)=0,\Delta^2F(0)=1,\Delta^3F(0)=0$。由推论 102.2，唯一多线性代表为 $e_2=xy+xz+yz$，次数恰二。它在恰有 $t$ 个一的赋值点取值等于该批 $t$ 个坐标中二元子集的个数 $\binom t2$，也与原函数定义直接吻合。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**练习 102.3 题解。** 在 $\mathbb Q$ 中，由定理 102.3 展开 $(1-(1-2x)(1-2y)(1-2z))/2$，得
$$
x+y+z-2(xy+xz+yz)+4xyz.
$$
最高次系数四非零，故次数三。这个已经展开的整系数多项式可逐项把系数映到 $\mathbb F_3$，得 $x+y+z+xy+xz+yz+xyz$；由于原式在零一点的整数值就是零或一，映入域后仍表示同一奇偶函数，且三次系数一非零，所以次数三。相反，映入 $\mathbb F_2$ 时二次系数 $-2$ 与三次系数 $4$ 均变零，剩下 $x+y+z$，它不是常数，故次数一。在特征二域中不可重新采用含 $1/2$ 的原生表达式，但对已经得到的整系数展开式取系数的像是良定义的。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**练习 102.4 题解。** 对 $S\subsetneq P$，其任一子集 $T\subseteq S$ 都不是全集，所以 $f(\mathbf 1_T)=0$。由反演公式，对应的系数 $a_S=0$。而对 $S=P$，唯一有非零函数值的项为 $T=P$，它的符号系数为一，故 $a_P=1$。所以唯一多线性代表为 $\prod_{i=1}^n x_i$，最高单项式系数一，在任意域都非零，故最小次数恰 $n$。特征变化只影响整数系数的解释，而这里唯一非零系数为域的单位元一，不会在任何域中消失。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**练习 102.5 题解。** 在有限差分公式中，$F(j)$ 只有 $j=0$ 的项为一，故 $\Delta^kF(0)=(-1)^k$。各同阶单项式的系数因此为 $(-1)^k$，唯一多线性代表为
$$
\sum_{S\subseteq P}(-1)^{|S|}x_S=\prod_{i=1}^n(1-x_i).
$$
它的最高次系数 $(-1)^n$ 在任何域中都非零，故次数恰 $n$。特征二时 $-1=1$，所以各个系数恰变成一，而不是全部二阶以上的系数消失；最高阶系数仍为一。因此当 $n\ge2$，函数在特征二时依旧不可能由一次多项式表示。这与奇偶函数在特征二变为一次式是不同的现象。

</div>

## 第一百零三章

[返回第一百零三章习题](103_degree_bounded_certificates_and_nonintegral_cardinality.md#习题)

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

**练习 103.1 题解。** 在零一两点上逆函数值分别为 $1/(0-1/2)=-2$ 和 $1/(1-1/2)=2$。唯一一次多线性插值式是 $h=4x-2$。直接相乘，
$$
(4x-2)(x-1/2)=4x^2-4x+1.
$$
在布尔商环中 $x^2=x$，故乘积等于一。该代表的一次系数四非零，所以其次数恰一。又由定理 103.2 乘法逆唯一，任何次数零的常数乘子若能作逆将与这个一次代表相等，违背多线性唯一性。因此最小乘子次数是一。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

**练习 103.2 题解。** 逆函数在坐标和 $t=0,1,2$ 时依次取 $-2,2,2/3$。故零阶差分 $F(0)=-2$，一阶 $\Delta F(0)=2-(-2)=4$，二阶
$$
\Delta^2F(0)=2/3-2\cdot2+(-2)=-16/3.
$$
由推论 102.2，各一次项系数为四，而唯一二次项系数为 $-16/3$。多线性代表遂为
$$
h=-2+4(x_1+x_2)-\frac{16}{3}x_1x_2.
$$
代入零点得 $-2$，任一单真坐标点得二，全真点得 $-2+8-16/3=2/3$，与逆函数值完全一致。二次系数非零，所以其精确乘子次数为二。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

**练习 103.3 题解。** 由下降阶乘定义，
$$
\Lambda(1)=1,\qquad
\Lambda(x_1)=\frac{1/2}{3}=\frac16,\qquad
\Lambda(x_1x_2)=\frac{(1/2)(-1/2)}{3\cdot2}=-\frac1{24},
$$
以及 $\Lambda(x_1x_2x_3)=(1/2)(-1/2)(-3/2)/(3\cdot2\cdot1)=1/16$。对其他同样次数的单项式值相同。利用布尔关系，$x_1g=\frac12x_1+x_1x_2+x_1x_3$，故 $\Lambda(x_1g)=\frac12\cdot\frac16+2(-\frac1{24})=0$。另有 $x_1x_2g=\frac32 x_1x_2+x_1x_2x_3$，故 $\Lambda(x_1x_2g)=\frac32(-\frac1{24})+\frac1{16}=0$。然而真实零一随机变量的乘积 $x_1x_2$ 总是非负，期望不可能是 $-1/24$，故这里的线性泛函并非真实概率分布的期望。它仍是合法的次数证书阻碍，因为引理 103.1 只要求线性和消零条件。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

**练习 103.4 题解。** 若 $\rho$ 是 $0$ 至 $n$ 间的整数，任选恰好 $\rho$ 个坐标置一、其余置零，所得赋值的坐标和即 $\rho$，所以 $g=0$ 有解。倘若在布尔商环中 $hg=1$，代入这个赋值会得到 $h(a)\cdot0=1$，矛盾，因此不存在乘法逆。按定理 103.2 尝试写函数 $h(a)=1/(|a|-\rho)$，恰在 $|a|=\rho$ 的点分母为零，无法定义域中的函数值，因而不能对整个零一立方体进行插值。有限差分公式中也出现同一零分母。这是方程相容性和逆函数方法失效的直接对应。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

**练习 103.5 题解。** 练习 103.1 已得到唯一布尔逆的代表 $h=4x-2$。普通环中的乘积为 $(4x-2)(x-1/2)=4x^2-4x+1$，因此
$$
1=(4x-2)(x-1/2)-4(x^2-x).
$$
这是普通多项式恒等式，布尔生成元 $x^2-x$ 的乘数明确是 $-4$。第一个右端乘积次数二，第二个也为二，故证书最高乘积次数二，虽它们的二次项在求和后正好抵消。若存在最高乘积次数一的证书，第一乘子 $h$ 必为常数（非零恒等式右边不能完全依赖布尔生成元），取商环像会得到次数零的逆，与练习 103.1 的下界矛盾。所以这个例子的最佳次数确为二，恰为 $n+1$。

</div>

## 第一百零四章

[返回第一百零四章习题](104_boolean_polynomial_support_and_sharp_degree.md#习题)

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

**练习 104.1 题解。** 在二元域上展开 $f=x_1x_3+x_2x_3$，两个单项式各含两个变量且不同，系数均非零，因此唯一多线性代表的次数为二。取值非零恰要求 $x_1+x_2=1$ 且 $x_3=1$；前者允许 $(x_1,x_2)=(0,1),(1,0)$ 两种模式，$x_3$ 被固定为一，而 $x_4$ 可任选，所以支撑共 $2\cdot1\cdot2=4$ 个赋值。定理 104.1 给下界 $2^{4-2}=4$，正好达到。此例支撑不是固定两个原坐标的子立方体，却同样达到了非零支撑下界。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

**练习 104.2 题解。** 指示多项式为 $q=x_1(1-x_3)x_5=x_1x_5-x_1x_3x_5$。其三次单项式系数 $-1$ 在任意域均非零，故次数恰三。三个规定坐标必须同时符合指定值，余下 $x_2,x_4,x_6$ 各有两个自由取值，因此支撑大小为 $2^3=8$。整个六维立方体有 $2^6=64$ 个点，在均匀随机赋值下，$q$ 非零的概率为 $8/64=1/8=2^{-3}$。支撑下界与随机检出概率下界在这个例子中同时达到。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

**练习 104.3 题解。** 推论 104.3 给
$$
\deg f\ge\lceil10-\log_2 9\rceil.
$$
由于 $8<9<16$，便有 $3<\log_2 9<4$，故 $6<10-\log_2 9<7$，上取整为七。也可以直接反证：次数若至多六，则非零点至少 $2^{10-6}=16$ 个，不可能只有九个。因此次数至少七。但该下界只排除了低于七的所有次数，并没有证明一定存在恰有九个非零点的七次函数，也不保证任意指定的九点集合都能被这种次数的多项式作为支撑。命题 104.2 明确构造的是达到二的整数幂下界的子立方体指示函数，而非每种任意支撑形状的实现性。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

**练习 104.4 题解。** 差多项式非零且次数至多三，由定理 104.1，它在均匀随机点上非零的概率至少 $2^{-3}=1/8$。单次未检出的概率至多 $7/8$，二十次独立抽样均未检出的概率至多 $(7/8)^{20}$，约为 $0.0692$，即约百分之六点九。这是最坏情况上界，若差的支撑更大，未检出概率会更小。若两个商环元素本来相等，它们在每个零一赋值上取值相同，精确域运算的比较必不会报告差值。因此这种检查在精确运算下只可能暂时漏检真正差异，不会把相等元素误报为不同。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

**练习 104.5 题解。** 立方体共有 $2^5=32$ 个点。次数至多二的非零函数至少有 $2^{5-2}=8$ 个非零点。若已知二十五点全为零，则最多只剩七点可能非零，与下界八矛盾，因此该多项式必在布尔商环中为零。若只检查二十四个不同点，仍可能剩八点非零。例如取 $f=x_1x_2$，其次数二，在 $x_1=x_2=1$ 的八个赋值上取一，在所有 $x_1,x_2$ 不同时为一的其余二十四点上取零。这二十四点恰是一组允许全部检查零、却不能保证整体为零的集合。因此推论 104.5 的严格补集大小要求不可随意放宽。

</div>

## 第一百零五章

[返回第一百零五章习题](105_sums_of_squares_and_affine_moment_obstructions.md#习题)

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

**练习 105.1 题解。** 取各点非负平方根，值依次为 $0,2,3,1$。由指示函数的表示，令
$$
q=2(1-x)y+3x(1-y)+xy
=2y+3x-4xy.
$$
逐点代入，按题目次序确取 $0,2,3,1$。因此 $q^2$ 在四点取值分别为 $0,4,9,1$，恰与 $f$ 相同。由第一百章的商环函数等式判据，$q^2=f$ 在 $\mathcal B_2(\mathbb R)$ 内成立。这里因子次数是二；这份构造保证存在一个平方根代表，不主张此处没有其他由更低次数多项式构成的多项平方和表示。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

**练习 105.2 题解。** 指示函数为 $f=(1-x_1)x_2$。因两个坐标被固定、其他两坐标任意，支撑有 $2^{4-2}=4$ 个点。非负函数的任意平方和表示中，各平方因子在 $f$ 的零值点上都必须为零。因此任何非零因子 $q$ 的支撑至多四点；推论 104.3 给 $\deg q\ge\lceil4-\log_2 4\rceil=2$。因为 $f$ 非零，至少有一个这样的非零因子。另一方面，$f$ 在各零一赋值上只取零或一，故 $f^2=f$ 在商环中成立；取 $q=(1-x_1)x_2=f$ 便给单个平方因子、因子次数恰为二的表示，达到下界。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

**练习 105.3 题解。** 此时
$$
a=\frac14,\qquad b=\frac{(1/2)(-1/2)}{2\cdot1}=-\frac18,\qquad
a-b=\frac38.
$$
因 $\sum_i u_i^2-(u_1+u_2)^2/2=(u_1-u_2)^2/2$，定理公式变成
$$
\Lambda((c+u_1x_1+u_2x_2)^2)
=\left(c+\frac{u_1+u_2}{4}\right)^2
+\frac3{16}(u_1-u_2)^2,
$$
显然对所有实数系数非负。约束 $g=x_1+x_2-1/2$ 满足 $\Lambda(g)=2a-1/2=0$。又由 $x_1^2=x_1$，$x_1g=\tfrac12 x_1+x_1x_2$，故 $\Lambda(x_1g)=\tfrac12 a+b=1/8-1/8=0$，正符合所需的一次乘子消零条件。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

**练习 105.4 题解。** 令 $S=x_1+x_2+x_3$。若 $\rho=-1$，则 $g=S+1$。在布尔商环中 $\sum_i x_i^2=S$，故
$$
-1=x_1^2+x_2^2+x_3^2-g.
$$
若 $\rho=4$，则 $g=S-4$。因为 $(1-x_i)^2=1-x_i$，有
$$
-1=(1-x_1)^2+(1-x_2)^2+(1-x_3)^2+g.
$$
两份证书都用三个一次多项式作为平方因子，约束乘子分别为常数 $-1$ 与 $1$，完全不需二次平方因子。它们显式证明坐标和不能落在合法实数区间 $[0,3]$ 之外。这里的平方乘积在普通环可有二次项，但其因子本身都是一次，且布尔归约后可化为一次式。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

**练习 105.5 题解。** 由练习 105.3 的两个平方公式，任意一次或常数多项式的平方在 $\Lambda$ 下取非负值。与此同时 $\Lambda(x_1x_2)=b=-1/8$。若它来自某个真实零一向量的概率分布，则 $x_1x_2$ 总是非负实随机变量，它的期望必非负，与这一数值矛盾。因此这个泛函确是低阶条件允许但不是实际分布的伪期望。取二次式 $q=x_1x_2$，在布尔商环内 $q^2=x_1^2x_2^2=x_1x_2$，故 $\Lambda(q^2)=-1/8<0$。所以给定泛函只能通过已证的一阶平方非负性要求，不能通过全部二阶平方条件。由一次松弛的反证阻碍，不能无额外证明地推到更高阶。

</div>

## 第一百零六章

[返回第一百零六章习题](106_local_marginals_and_boolean_moment_relaxations.md#习题)

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

**练习 106.1 题解。** 对 $p$ 的边缘分别求行和，得到 $\mu_{\{p\}}(0)=1/4+1/4=1/2$，$\mu_{\{p\}}(1)=0+1/2=1/2$。对 $q$ 的边缘求列和，得到 $\mu_{\{q\}}(0)=1/4+0=1/4$，$\mu_{\{q\}}(1)=1/4+1/2=3/4$。空集合的唯一概率是总和一。由于多线性单项式矩定义为相应坐标全一的概率，所以 $\Lambda(p)=1/2,\Lambda(q)=3/4,\Lambda(pq)=1/2$，且 $\Lambda(1)=1$。这些值同时可由给定完整两字母分布的实际数学期望直接计算。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

**练习 106.2 题解。** 四个局部指示式依次为 $(1-p)(1-q),(1-p)q,p(1-q),pq$。线性取值给
$$
\begin{aligned}
\mu(0,0)&=1-\tfrac23-\tfrac13+\tfrac14=\tfrac14,\\
\mu(0,1)&=\tfrac13-\tfrac14=\tfrac1{12},\\
\mu(1,0)&=\tfrac23-\tfrac14=\tfrac5{12},\\
\mu(1,1)&=\tfrac14.
\end{aligned}
$$
四者均非负，和为 $(3+1+5+3)/12=1$，故是合法的联合概率表。其 $p$ 为一的边缘概率为 $5/12+1/4=2/3$，其 $q$ 为一的边缘概率为 $1/12+1/4=1/3$，共同为一的概率为 $1/4$，恰恢复输入矩。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

**练习 106.3 题解。** 子句 $\neg p\lor q$ 唯一反驳模式为 $(p,q)=(1,0)$。其假指示多项式为 $p(1-q)$，所以概率表支持要求为 $\mu_{\{p,q\}}(1,0)=0$。按定理 106.3，这恰是 $\Lambda(p(1-q))=\Lambda(p)-\Lambda(pq)=0$。另一方面，合法局部概率表要求另一模式 $(0,1)$ 的概率 $\Lambda((1-p)q)=\Lambda(q)-\Lambda(pq)\ge0$。合并两式得到 $\Lambda(p)=\Lambda(pq)\le\Lambda(q)$。这个不等式也有直接概率意义：支持要求使事件 $p=1$ 完全包含在事件 $q=1$ 中。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

**练习 106.4 题解。** 一级二的显式表变量数是
$$
\binom50 2^0+\binom51 2^1+\binom52 2^2=1+10+40=51.
$$
矩坐标数为 $\binom50+\binom51+\binom52=1+5+10=16$。提高到三阶时新增的是所有三元素坐标集：显式增加 $\binom53 2^3=10\cdot8=80$ 个概率表项，矩坐标增加 $\binom53=10$ 个。因此三级总量为一百三十一与二十六。这些是在还未消除归一、边缘一致性等线性约束之前的原始坐标计数，不代表可行多面体的实际维数。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

**练习 106.5 题解。** 取 $p=q=r=1$，第一条由两个正文字真而满足，第二条由 $r$ 真满足，第三条由 $p$ 真满足。令全局分布在此赋值上为点质量。三个一元表各自仅在赋值一处概率为一，三个二元表（$(p,q),(p,r),(q,r)$）各仅在模式 $(1,1)$ 概率为一，其余位置概率为零；空集表概率一。原三条子句的禁止模式依次为 $(p,q)=(0,0)$、$(q,r)=(1,0)$、$(r,p)=(1,0)$，均不是对应表的非零模式，故各禁止事件概率零。每张二元表的两个单坐标边缘都是指定的点质量一，全部包含关系一致。

</div>

## 第一百零七章

[返回第一百零七章习题](107_tree_gluing_and_signed_cycle_relaxation_gap.md#习题)

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

**练习 107.1 题解。** 在 $(p,q)$ 上非零模式为 $(0,0),(1,1)$，各概率 $1/2$；在 $(q,r)$ 上非零模式为 $(0,1),(1,0)$，也各概率 $1/2$。共同交集是 $\{q\}$，其两个取值的边缘均为 $1/2$，因此可以应用拼接。若 $q=0$，唯一能使两边概率都非零的合并模式为 $(p,q,r)=(0,0,1)$，其概率为 $(1/2)(1/2)/(1/2)=1/2$。若 $q=1$，合并模式为 $(1,1,0)$，同样概率 $1/2$；其余模式至少一侧的概率为零，所以均为零。该联合分布的两个指定边缘恰回到各自的两模式均匀分布。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

**练习 107.2 题解。** 共同边缘 $\eta$ 为 $b=0$ 的点质量，故 $\eta(0)=1,\eta(1)=0$。对于 $(a,b,c)=(0,0,0)$，两边概率都是一，拼接概率为 $1\cdot1/1=1$。其他 $b=0$ 的模式至少有某一侧不具备其唯一非零模式，故乘积为零；对于任意 $b=1$ 的模式，定义直接赋零概率，不做分母零的除法。这样全局概率表只在全零赋值有质量一，边缘准确保持。零边缘处两侧的全部条件赋值概率本就为零，所以这种处理既避免除零又不破坏边缘。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

**练习 107.3 题解。** 取三袋 $B_1=\{x_1,x_2\}$、$B_2=\{x_2,x_3\}$、$B_3=\{x_3,x_4\}$，按该顺序排成路径。每条原图边在一个袋中出现，各字母所属袋连续，故合法且宽度一。给 $x_1=x_2$、$x_3=x_4$ 两个袋的允许模式 $(0,0),(1,1)$ 各概率 $1/2$，给中间不等值袋的 $(0,1),(1,0)$ 各概率 $1/2$。公共字母 $x_2,x_3$ 都有均匀边缘，故可依次在树上拼接。若 $x_1=0$，约束迫使后面三个字母依次为 $0,1,1$；若 $x_1=1$，则迫使 $1,0,0$。真实拼接恰为 $(0,0,1,1)$ 与 $(1,1,0,0)$ 各概率 $1/2$，它们的相邻对边缘正是三张指定表。宽度 $k=1$，所以一级二已经是完整可满足性的精确判据，不必提升到全四字母联合表。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

**练习 107.4 题解。** 在对 $(x_1,x_2)$ 和 $(x_2,x_3)$ 上，非零模式均为 $(0,0),(1,1)$，各取概率 $1/2$；在对 $(x_3,x_1)$ 上，非零模式为 $(0,1),(1,0)$，也各取概率 $1/2$。三个单点均匀，空集表概率为一，故所有二元表的更小边缘匹配。然而若另有一份一致的三字母表，其任一正概率模式的前两对限制都必须具有正边缘概率，因而必须满足 $x_1=x_2=x_3$；最后一对正边缘又迫使 $x_3\ne x_1$。没有这样的完整模式，所以全体三字母赋值概率皆须为零，违反归一化。二阶局部表虽然可行，却无法升到三阶。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

**练习 107.5 题解。** 在二元域中，$c_2=b_1=1$，$c_3=c_2+b_2=1+0=1$，$c_4=c_3+b_3=1+1=0$。从第一边得到 $(x_1,x_2)$ 表只支持异值模式；考察三元表 $(x_1,x_2,x_3)$，任一正概率模式另满足 $x_2+x_3=0$，相加给 $x_1+x_3=1$，故相应对表只支持异值。再考察 $(x_1,x_3,x_4)$，其正概率模式另满足 $x_3+x_4=1$，相加得 $x_1+x_4=0$，故最后这一对只支持相同值。但最后边本来要求 $x_4+x_1=b_4=1$，它只允许异值，两允许集合不交，故这一对表全零，矛盾于归一化。一个宽度二的分解由两个相邻袋 $\{x_1,x_2,x_3\}$、$\{x_1,x_3,x_4\}$ 给出，全部四条边均覆盖，$x_1,x_3$ 在两个相邻袋内出现，余下两字母各只出现一次，满足运行交集性质。

</div>

## 第一百零八章

[返回第一百零八章习题](108_resolution_width_and_partial_assignment_games.md#习题)

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

**练习 108.1 题解。** 令 $\mathcal F=\{a|_Q:Q\subseteq P,\ |Q|\le t\}$。其中有空赋值，故非空。若某个限制反驳了原子句，那么它已经为该原子句全部字母指定使文字皆假的值；这些值又和 $a$ 一致，所以完整赋值 $a$ 也反驳该子句，与满足性矛盾。因而每个族内赋值均合法，并且定义域大小受 $t$ 限制。任何进一步限制仍然是 $a$ 的相应限制，所以按定义在 $\mathcal F$ 内。若 $\alpha=a|_Q$ 且 $|Q|<t$，对任一未赋值 $x$，取 $e=a(x)$，则 $\alpha\cup\{x=e\}=a|_{Q\cup\{x\}}$ 仍属于该族。这证明扩张条件。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

**练习 108.2 题解。** 任何非空策略族都含空赋值。若容量至少一，在空赋值处查询 $p$，应可选择一个合法二值加入族中。但取零反驳原子句 $p$，取一反驳原子句 $\neg p$，二者均不合法，扩张条件无法满足。因此容量一和二的策略族都不存在；同一论证也排除任何更大容量。另一方面，对两个单位子句在 $p$ 上归结，直接得空子句，全部子句宽度至多一，故为宽度一反证。由推论 108.3 的逆否命题，若已经存在宽度一归结反证，则不可能存在容量二策略族。这是定理 108.4 中「策略族存在推出不存在窄反证」方向的逆否，本例甚至不必另外计算全部候选族即可排除容量二。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

**练习 108.3 题解。** 容量一时取空赋值及每个字母单独取零或一的所有部分赋值。这些赋值至多指定一个字母，而四条原子句均含 $p,q$ 两个字母，故不能已反驳任何一条；进一步限制仍在集合内，从空赋值查询任一字母也有可选的合法单字母赋值，满足扩张要求。于是容量一族存在。

若容量至少二，从空赋值先查询 $p$，策略应答其中一种值后得到定义域大小一的合法成员。现在查询 $q$，两个可能回答都已确定完整二字母赋值，而每个完整赋值恰反驳这四原子句之一。扩张条件因此不能成立，排除容量二、三（以及更高）策略族。定理 108.4 取 $k=1$ 时，假定原子句宽度都不超过一，但本例均为宽度二，因此不满足此前提；宽度一反证确因无法使用任何原子句而不存在，但容量二策略族也不存在，故缺少原子句宽度假设时，定理的反向确实可能失败。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

**练习 108.4 题解。** 归结结果 $\{a,b,\neg c\}$ 的全部文字为假恰要求 $a=0,b=0,c=1$。将原策略赋值限制到这三个字母，得到 $\beta=\{a=0,b=0,c=1\}$（不再保留原来可能有的 $x$ 或其他字母）。由限制闭包 $\beta$ 仍在策略族中，定义域大小为三。容量四保证查询一个未赋值字母 $x$ 时仍有位置；若扩张选择 $x=0$，第一前提 $x\lor a\lor b$ 被全部反驳；若选择 $x=1$，第二前提 $\neg x\lor\neg c$ 被反驳。容量若只有三，则 $\beta$ 已满，扩张条件只对未满的成员提出要求，不能保证存在保留全部三字母而又新增 $x$ 的族内赋值。因此证明宽度对应要在结果宽度之外留一个主字母的位置，而不能直接把容量等同于结果宽度。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

**练习 108.5 题解。** 五字母中选择零、一个或两个构成当前定义域，再对选中者指定二值，故候选数最多
$$
\binom50 2^0+\binom51 2^1+\binom52 2^2=1+10+40=51.
$$
其中已反驳原子句的部分赋值在初始化时就排除，实际数量可能更少。若程序平稳且仍留任意一个赋值 $\alpha$，它的所有限制都必须留下，否则它自身仍符合待删除条件；特别地空限制必留下。平稳集合的全部成员也都不反驳原子句，容量不超过二，并且每个未满成员对每个新查询至少有一个仍在集合内的扩张，否则也应删除。故正好满足策略族的非空、合法性、限制闭合和扩张条件。若一直删到空集合，则由命题 108.5 的合法族幸存论证可知原来没有任何容量二策略族。

</div>

## 第一百零九章

[返回第一百零九章习题](109_tseitin_parity_and_balanced_cut_width_bounds.md#习题)

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

**练习 109.1 题解。** 设三个方程为
$$
x_{12}+x_{31}=b_1,\qquad
x_{12}+x_{23}=b_2,\qquad
x_{23}+x_{31}=b_3.
$$
所有加法均在 $\mathbb F_2$ 中。当需求为 $(1,1,0)$ 时，取 $x_{12}=1,x_{23}=x_{31}=0$，左端依次为一、一、零，满足全部。若需求为 $(1,0,0)$，将三式相加得左端每个变量出现两次而为零，右端为一，矛盾，所以无完整解。令全部边取零，顶点二、三所需零都满足，但顶点一的左端为零而所需为一，因此恰只在顶点一失败。命题 109.1 的全局和及生成树论证对三角形也适用；本章的 $N\ge4$ 约定主要服务于后续的平衡割论证。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

**练习 109.2 题解。** 全部边取零时，四顶点的关联边和均为零，因此只有需求为一的 $a$ 失败。现在翻转边 $ab$ 与 $bc$ 为一，保留 $cd,da$ 为零。顶点 $a$ 的两边和变为 $1+0=1$，恰满足需求；顶点 $b$ 的和为 $1+1=0$（模二），仍满足零需求；顶点 $c$ 的和为 $1+0=1$，违反其零需求；顶点 $d$ 的和保持 $0+0=0$。所以唯一缺陷从 $a$ 移到 $c$，内部顶点 $b$ 因两条路径边一同翻转而不发生奇偶改变。其他顶点的关联边未翻转，故其满足状态不变。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

**练习 109.3 题解。** 完全图 $K_{10}$ 每个顶点都连向另九个顶点，故 $\Delta=9$。对任一有 $s$ 个顶点的集合，割边数量正好 $s(10-s)$。平衡范围为 $10/4=2.5\le s\le7.5$，整数量级取 $s=3,4,5,6,7$。割值依次为 $21,24,25,24,21$，所以 $\beta=21$。取 $k=19$，有 $k\ge9$ 且 $k+1=20<21$；在奇总需求下，定理 109.4 排除宽度至多十九的归结反证。因此任一归结反证宽度至少二十。每条原始禁止子句的宽度是九，故这个下界也严格强于所有原子句宽度，并非仅因为窄证明根本无法引用原式。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

**练习 109.4 题解。** 八顶点路径连通，任何非空真顶点子集都有至少一条割边，故对平衡集合也有 $|\partial S|\ge1$。取路径前四个顶点作 $S$，它大小为四符合平衡范围，且只有一条连接到余下四点的边，所以 $\beta(G)=1$。删除正好这一条边后，剩下两个各四顶点的连通分量，均不严格超过 $N/2=4$。此时删边数已达到而不是小于 $\beta(G)$，故不违背引理 109.2。路径最大度二，而定理 109.4 需要 $k\ge2$ 且 $k+1<1$，不可能同时满足，所以该定理在此例中不产生比原子句宽度更强的下界。形状细长的图可以用极少几条边割开大块信息区域，缺陷移动策略在较大容量下不再由这一条件保证。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

**练习 109.5 题解。** 任取平衡集合 $S$，其大小和补集大小都至少 $N/4$。令 $T$ 为二者中的较小者，则 $N/4\le |T|\le N/2$，并且 $\partial T=\partial S$，因为一条割边恰有一端在该集合内，这个条件对取补对称。题设于是给
$$
|\partial S|=|\partial T|\ge c|T|\ge cN/4.
$$
对所有平衡集合取最小值得 $\beta(G)\ge cN/4$。若整数 $k$ 满足 $k\ge\Delta$ 及 $k+1<cN/4$，就有 $k+1<\beta(G)$，定理 109.4 排除宽度至多 $k$ 的归结反证。要求 $k\ge\Delta$ 的意义是此宽度本来已足够容纳全部原子句，如果在这种条件下依旧不可能反证，才真正说明归结推理必须产生更宽的中间子句。若该区间中存在这样的整数，便获得超过输入子句宽度的证明复杂度下界；若不存，则这个具体图参数估计不足以给出那种强化。

</div>

## 第一百一十章

[返回第一百一十章习题](110_tree_proof_memory_and_strahler_number.md#习题)

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

**练习 110.1 题解。** 由于两个子树的值不相等，定理 110.2 给整个树的最小峰值为 $\max(3,1)=3$。先计算值三的孩子，内部峰值三，完成后只保留其一个根结果；再算值一的孩子时只需它自己的一个位置，加上已保留的大孩子根，共两个位置，最后合成的原子替换不会增加峰值。反过来，若先完整计算值一的孩子并保留它的根，在后续值三子树需要三个位置的状态，还须同时占用这一根位置，共需四个。故先完整算较小孩子的简单顺序在这里会得到更差峰值四，而先算较大孩子恰能达到最优三。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

**练习 110.2 题解。** 不可能。两棵子树的首次计算操作必有先后，不妨左树先开始。右树从首次操作到完成其根的这段期间，父节点还不能计算，因此已开始的左树尚未被父推理消耗。引理 110.1 保证此时左树始终至少保留一个结果。把该段调度只看右树操作，仍然是合法的右树一次性计算，故按该右树的 Strahler 值三，某个状态的右树内部至少同时保留三个结果。该状态还要计入左树结果至少一份，总数至少四。这一论证对交错调度同样成立。先完整算任一子树、再算另一棵，峰值恰 $3+1=4$，故四是精确最小值。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

**练习 110.3 题解。** 由 $2^{s(T)-1}\le10$ 得
$$
s(T)\le1+\lfloor\log_2 10\rfloor=4.
$$
为达到此值，先取高度三、八个叶的满层二叉树，其 Strahler 值为四，再取一个两个叶的二叉树，其值为二。把这两棵树作为新根的两个孩子，得到总叶数 $8+2=10$。两个孩子的值不同，所以新根的值为 $\max(4,2)=4$，达到上界。这个构造说明叶数界不仅排除了峰值五，也能在给定十叶的约束下确实取到四；并不需要把十个叶全都安排在同一深度。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

**练习 110.4 题解。** 满层二叉树高度四，叶数 $2^4=16$，总节点数为 $\sum_{j=0}^4 2^j=31$，Strahler 值 $4+1=5$。具有十六个叶的逐层延长树（例 110.4）从单叶开始，每增加一叶就增加一个内部节点，故总节点数同为 $2\cdot16-1=31$，高度却为 $16-1=15$。其 Strahler 值从第二个叶开始就是二，此后不变。于是同样三十一个节点，较平衡的树高度四、最小峰值五，长链形树高度十五、最小峰值二。高度反映最长依赖链，最小存储峰值反映许多分支需要共同等待的程度；在这里较大的高度反而对应较小的存储要求。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

**练习 110.5 题解。** 至少两个叶的完整二元树必有一个内部节点。要计算它，两个不同的孩子结果必须在计算前同时保留，所以峰值不可能小于二。现假定每个内部节点至少有一个叶孩子，按树的节点数归纳。若一个内部节点的两个孩子均为叶，它们的值均为一，由递推父树值为二。否则一个孩子是叶且值一，另一个孩子是较小的非叶树，仍满足题设性质，归纳给其值为二。递推对不相等的两个值取最大者，仍得二。因此任何至少有两个叶且满足该分支形状条件的树，都恰需两个结果位置。这覆盖逐层延长的树，而无需限制每一步的延长是在左侧还是右侧。

</div>

## 第一百一十一章

[返回第一百一十一章习题](111_shared_proof_dag_recomputation_tradeoff.md#习题)

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

**练习 111.1 题解。** 源节点为 $a_1,a_2,a_3,b_0$，非源第一阶段节点为 $b_1,b_2,b_3$，第二阶段新节点为 $c_1,c_2,c_3$，总数十；$c_0$ 只是 $b_3$ 的另一个名字。各非源的两个前提为：
$$
\begin{array}{c|c}
\text{节点}&\text{先决节点}\\
b_1&b_0,a_1\\
b_2&b_1,a_2\\
b_3&b_2,a_3\\
c_1&b_3,a_3\\
c_2&c_1,a_2\\
c_3&c_2,a_1
\end{array}
$$
按命题 111.2，最小一次性存储峰值为 $n+1=4$，全部所需节点都恰计算一次，次数为 $3n+1=10$。计算出 $b_3$ 后必须同时留存 $b_3,a_1,a_2,a_3$ 四个结果，正好达到这个下界。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

**练习 111.2 题解。** 取 $k=\min(4,3-1)=2$，第一阶段仅保留最后两个源 $a_3,a_4$。先计算 $b_0,a_1$，合成 $b_1$ 后释放它的两个旧输入；随后计算 $a_2$ 并合成 $b_2$，再次只留累积结果。然后计算 $a_3,b_3$ 时保留 $a_3$，计算 $a_4,b_4$ 时又保留 $a_4$，最后状态正为 $b_4,a_3,a_4$，峰值三。第二阶段先用缓存的 $a_4$ 合成 $c_1$ 并释放 $a_4$ 及旧累积，再用 $a_3$ 合成 $c_2$ 并释放；存储只剩 $c_2$ 后重新计算 $a_2$、合成 $c_3$，再重新计算 $a_1$、合成 $c_4$。需要重算的源恰为 $a_1,a_2$。图本身有 $3\cdot4+1=13$ 个节点，额外重复两次，故总计算次数十五，与 $4n+2-s=16+2-3=15$ 相符。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

**练习 111.3 题解。** $n=8$ 时不同节点数为 $3n+1=25$，一次性调度峰值最少九。由定理 111.3 的公式，容量二时 $T(2)=25+(9-2)=32$，比一次性多计算七次；容量四时 $T(4)=25+(9-4)=30$，多计算五次；容量九时 $T(9)=25$，不用任何重算。作为具体策略，容量二只保留第一条链最后的一个源，容量四保留最后三个源，容量九可以把全部八个源保存到第二阶段，以反序依次使用。这些额外次数不是随意调度的上界，而是固定图在每个给定容量下的最优值。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

**练习 111.4 题解。** 不论采用多少次中间节点重算，首次计算 $b_n$ 之前都必须曾经计算 $b_{n-1}$；反复追踪其先决关系，得到第一条链每个节点和所有源 $a_i$ 都已计算过。而任何 $c_j$（$j\ge1$）又沿依赖链需要 $b_n$，所以在其首次取得后、下一操作开始之前，没有任何第二阶段节点被计算。此刻 $b_n$ 结果已在存储中，占用一个位置，因而容量 $s$ 之下最多还能保存 $s-1$ 个源结果。在全部 $n$ 个源中至少 $\max(0,n+1-s)$ 个当前没有存储结果。第二条链中的每个 $c_j$ 都要求一个特定源在计算时已存，所以未来逐个计算这些依赖节点时，该状态中缺失的源一定还需要重新计算。即便恢复某个早期 $b$ 节点的结果也不能代替缺失的源节点，因为模型固定依赖关系，不允许用另一节点替换指定输入。故其他中间节点的重算不会减少这一必要重算数量。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

**练习 111.5 题解。** 将最终输出 $c_n$ 的依赖全部展开为树时，第一条链内出现 $n$ 个源叶 $a_i$ 与基叶 $b_0$；第二条链每次又添加一个独立的 $a_i$ 叶，共再添 $n$ 个，故总叶数为 $2n+1$。两条链各作 $n$ 次二元合成，总内节点为 $2n$，展开树共有 $4n+1$ 个节点。它是一棵初始单叶再逐层添加单个叶的延长树，因此按第一百一十章递推，最小存储峰值为二（$n\ge1$）。在该树一次性计算时共计算 $4n+1$ 个树节点。共享图取容量二，由定理 111.3 得 $T(2)=4n$，比完全展开的树少一次计算：共享图在完成第一条链时还能保留最后使用的一个源 $a_n$ 结果，反向第二条链的第一步恰立刻复用它，不需再次计算；其他 $n-1$ 个源需重算。树的无共享表示则把该源的两次使用也写成不同叶，不能进行这一次复用。

</div>

## 第一百一十二章

[返回第一百一十二章习题](112_induction_schemas_least_number_and_descent.md#习题)

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

**练习 112.1 题解。** $P(0,\bar z)$ 是 $\forall y<0\,\neg\psi(y,\bar z)$，因底理论规定零为最小元素，没有任何 $y<0$，全称条件空真。假设 $P(t,\bar z)$ 成立，则 $t$ 以下均非 $\psi$ 见证。若 $\psi(t,\bar z)$ 成立，$t$ 就已满足「是见证且下方无见证」这两个条件，成为最小见证，与反设的没有最小见证矛盾。因此 $\neg\psi(t,\bar z)$。任一 $y<St$ 满足 $y\le t$；若 $y<t$，由 $P(t,\bar z)$ 排除 $\psi(y,\bar z)$，若 $y=t$，刚得到的结果排除它。故 $P(St,\bar z)$。使用普通归纳得到所有 $t$ 的 $P$，才可以对已有见证 $a$ 用 $P(Sa,\bar z)$ 导出矛盾。「非空就有最小」正是待建立的性质，不能把它预先当作离散线性序底理论自动成立的断言。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

**练习 112.2 题解。** 给定普通归纳的两个前提 $\varphi(0,\bar z)$ 和 $\forall x(\varphi(x,\bar z)\to\varphi(Sx,\bar z))$。固定任一 $x$，假定 $\forall y<x\,\varphi(y,\bar z)$。若 $x=0$，第一个前提直接给 $\varphi(x,\bar z)$。若 $x\ne0$，底理论给 $b$ 满足 $x=Sb$。因 $b<Sb=x$，完全归纳的局部前提给 $\varphi(b,\bar z)$，再用步进假设便得 $\varphi(x,\bar z)$。两情况说明每个 $x$ 都具有「所有更小值成立则自身成立」的性质，满足完全归纳公理的前件。应用完全归纳得到 $\forall x\,\varphi(x,\bar z)$。因此普通归纳的任一实例直接由相应的完全归纳实例和离散前驱性质推出。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

**练习 112.3 题解。** 反设 $\psi$ 有见证。全最小数模式取出最小见证 $a$，其含义是 $\psi(a,\bar z)$ 且每个 $y<a$ 均不满足 $\psi(y,\bar z)$。题设的关系后继存在性给某个 $b$，使 $R(a,b,\bar z)$ 和 $\psi(b,\bar z)$ 同时成立。由关系的序下降条件得到 $b<a$，与最小性矛盾。因此 $\psi$ 没有见证，即 $\forall x\neg\psi(x,\bar z)$。这里每个 $a$ 只需能找到至少一个更小且仍满足同一公式的后继；无需后继唯一、无需指定一个全局选择函数，也不必实际构造一条外部无限序列。最小见证在第一次下降时就被反驳。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

**练习 112.4 题解。** 假设 $\varphi(a,\bar z)$，且 $\forall x(a\le x\to(\varphi(x,\bar z)\to\varphi(Sx,\bar z)))$。若有 $x\ge a$ 是反例，对公式 $\psi(x)=(a\le x\land\neg\varphi(x,\bar z))$ 取最小见证 $b$。因为 $a$ 自身已经满足 $\varphi$，故 $a<b$。这尤其给 $b\ne0$，取前驱 $c$ 使 $b=Sc$。底理论的 $a<Sc$ 当且仅当 $a\le c$，所以 $a\le c$，且 $c<Sc=b$。由最小性知 $c$ 不是大于等于 $a$ 的反例，于是经典逻辑给 $\varphi(c,\bar z)$。在 $c$ 使用题设步进性，得 $\varphi(Sc,\bar z)=\varphi(b,\bar z)$，矛盾。因此不存在大于等于 $a$ 的反例，得到相应的从 $a$ 开始的归纳结论。这个做法不需要用减法把 $a$ 平移成零。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

**练习 112.5 题解。** 普通归纳推导 $\operatorname{Min}(\psi)$ 时明确使用新公式 $P(t,\bar z)=\forall y<t\,\neg\psi(y,\bar z)$ 的普通归纳实例。如果 $\psi$ 本身含量词，或者即使 $\psi$ 无量词但加入此有界全称量词以后，$P$ 就不一定属于无量词类别。于是该受限理论中没有理由直接使用 $P$ 的归纳公理。这指出的是某一证明路径缺少允许的公理实例，并不证明同一个具体最小数实例独立于受限理论；某个特殊 $\psi$ 也许能用其他已知公理或等价的无量词条件来单独证明。要断言不可证，仍须构造该受限理论的相应反模型或提供其它严谨的不可能性论证，而不能从原证明失效直接推出不可证。

</div>

## 第一百一十三章

[返回第一百一十三章习题](113_nonstandard_arithmetic_and_overspill.md#习题)

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

**练习 113.1 题解。** 有限额外要求中最大下标为十。标准自然数结构中给新增常量 $c$ 指定值十一即可，它严格大于二、七、十，同时所有被选取的标准算术真句仍成立；取任何更大的标准数也可以。若希望在标准结构内一次满足全部 $\bar m<c$（$m\in\mathbb N$），任意给定解释 $c=k\in\mathbb N$ 后，要求中包含 $m=k$ 的实例 $\bar k<c$，在该解释下就是 $k<k$，为假。故全体要求不可能在标准结构内同时满足。紧致性不是给出了一个「比全部整数大」的标准数，而是保证存在另一份一阶结构，里面有一个元素满足所有这些逐项要求。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

**练习 113.2 题解。** 对任意外部固定自然数 $m$，引理 113.2 说明 $\bar m$ 下的元素恰是 $\bar0,\ldots,\overline{m-1}$，加上 $\bar m$ 自己得到全部不超过它的元素，都是标准元素。如果非标准的 $c\le\bar m$，便被这个有限列举包含，产生矛盾。因为模型的 $<$ 是严格线性序，必有 $\bar m<c$。同理，$d<\bar5$ 的所有可能值恰为 $\bar0,\bar1,\bar2,\bar3,\bar4$ 的解释，这五个解释两两不同，绝不存在一个藏在它们之间的额外非标准元素。非标准性出现在全部外部标准数之外，而不是插进某一个固定有限标准初始段里。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

**练习 113.3 题解。** 定义 $\psi(t,\bar a)=\forall x\le t\,\varphi(x,\bar a)$。对每个标准元素 $\bar m$，小于等于它的元素全部标准；原题设保证 $\varphi$ 在这些点都成立，所以 $\psi(\bar m,\bar a)$ 成立。由于 $\psi$ 仍是一阶公式且模型满足带参数的全归纳模式，可以应用定理 113.4 的第一项，取非标准 $b$ 使 $\psi(b,\bar a)$ 成立。展开 $\psi$ 就得到对于模型内所有 $x\le b$，$\varphi(x,\bar a)$ 均成立。如果只对原 $\varphi$ 作一次溢出，得到的只是某个非标准 $b'$ 自身满足 $\varphi$，可能在比 $b'$ 小的某个非标准点上失败；它并不直接控制整个初始段。派生公式正是用于保留这种连续区间信息。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

**练习 113.4 题解。** 「只可能在标准元素失败」等价于它在每个非标准元素成立。因此命题 113.5 欠溢出给某个标准 $\bar m$，使 $M$ 内每个 $x\ge\bar m$ 都满足 $\varphi(x,\bar a)$。所以任何失败元素 $x$ 必小于 $\bar m$，而引理 113.2 给该初始段恰由 $\bar0,\ldots,\overline{m-1}$ 这有限个元素组成（若 $m=0$ 则没有失败元素）。这里的结论只是存在这样的标准 $m$，并没有给出一个可由 $\varphi$ 与参数有效计算的具体上界。原证明通过反证及溢出原理排除「所有标准界都不够」的可能性，并不包含寻找足够界的具体算法。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

**练习 113.5 题解。** 令 $b_0=b$。每个非标准 $b_i$ 非零，故按前驱公理存在唯一 $b_{i+1}$ 使 $S b_{i+1}=b_i$；若前驱为标准，其后继也标准，使 $b_i$ 标准，矛盾，所以前驱仍非标准，且 $b_{i+1}<b_i$。对每个外部有限次数 $m$，第 $m$ 项可由模型内公式 $S^m x=b$ 表达，$S^m$ 只是有限次重复符号，前驱唯一性保证任取给定 $m$ 它都准确描述这一个项。然而由全部外部自然数 $m$ 取出的值域 $\{b_i:i\in\mathbb N\}$ 非空，且每项后都有一个更小成员，故没有最小元素。若它整体由某个一阶公式及参数定义，模型满足的最小数原理将迫使它有最小见证，矛盾。因此不存在这样的整体一阶定义。每一次外部有限操作可以逐项描述，却不等于能在模型语言内量化所有外部标准步数，所以这条外部无限下降链不反驳最小数原理。

</div>

## 第一百一十四章

[返回第一百一十四章习题](114_bounded_arithmetic_formulas_and_initial_substructures.md#习题)

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

**练习 114.1 题解。** 若 $a<10$ 且自然数 $b<a$，则由传递性 $b<10$，故 $b$ 仍在 $I$ 中，满足初始段条件。不过 $9\in I$，它的后继 $S9=10\notin I$，所以 $I$ 对后继不封闭；加法也不封闭，例如 $6+6=12\notin I$。若仍按算术语言要求在 $I$ 中解释 $S$ 和 $+$ 为原函数的限制，这些限制甚至不是从 $I$（或 $I\times I$）到 $I$ 的全函数，因此不能形成原算术结构的子结构。定理 114.2 首先要求项求值在子结构内进行，缺失该条件便不能应用：如以 $9$ 为参数的界项 $S9$ 已无合法的内部求值。单纯序初始性不能补足函数解释这一问题。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

**练习 114.2 题解。** 对 $a,b\in A$，引理 114.1 表明满足 $u\le a$ 的元素组在两个结构中完全相同，其中每个 $u$ 也都属于 $A$。固定这样的 $u$，两个结构中满足 $v<u$ 的元素集合再次完全相同，因为界 $u$ 属于 $A$。任取该集合内的 $v$，$v+a$ 属于 $A$，且两结构对它的求值相同，参数 $b$ 的解释也相同，所以原子不等式 $v+a\ne b$ 两边真值一致。对整个相同的 $v$ 范围取全称，得到内层 $\forall v<u\,(v+a\ne b)$ 在两个结构中一致；特别若 $u=0$，范围空，两边均真。再对相同的 $u\le a$ 集合取存在，得到整份公式两边一致。两个界虽然嵌套，但内层的界变量已经由外层绑定在 $A$ 内，这是范围不增大的关键。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

**练习 114.3 题解。** 在 $B$ 取见证 $q$ 使 $aq=n$。因为 $q\ge0$、$a\ge1$，乘法对非负量保持弱序，故 $q=1q\le aq=n$。当 $q=n$ 时它就是原参数，已属于 $A$；当 $q<n$ 时由初始性也属于 $A$。子结构中计算 $aq$ 和 $n$ 与 $B$ 一致，因此同一 $q$ 在 $A$ 见证该存在句。也可把它改写为有界公式 $\exists q\le n\,(aq=n)$ 并应用定理 114.2。命题 114.3 原来只保证从 $A$ 的存在真值向 $B$ 传播，不能直接反转；这里的逆向成立依赖于独立证明所有合法商都有来自 $A$ 的上界 $n$，从而获得实际在 $A$ 内的见证。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

**练习 114.4 题解。** 对任一外部正整数 $k$，因为 $c>2$ 且 $c^k>0$，有 $c^k<c^{k+1}$，所以凭外部幂界 $k+1$ 得 $c^k\in A$。反过来任意 $x\in A$ 都有某外部正整数 $n$ 使 $x<c^n<d$，由序传递性知 $x<d$。于是 $d$ 是处于 $B$ 但不在 $A$ 中的统一上界。有限子集所列要求可取 $c=21$，此时 $c^2=441$、$c^5=4\,084\,101$，选择 $d=4\,084\,102$ 即严格大于两份幂，同时 $c>20$。这是在标准自然数内对这一小份约束的解释；全体关于 $c$ 超过每个标准数的无限要求无法在标准结构内同时成立，完整构造仍需紧致性。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

**练习 114.5 题解。** 取有界全称公式 $\forall x\le a\,\neg P(x)$。因为 $a\in A$，命题 114.5 给 $a<d$，而 $P^B$ 仅在 $d$ 成立，所以 $B$ 内每个 $x\le a$ 都不属于 $P^B$，该式为真。由初始性其量化范围完全在 $A$，并且 $P^A$ 本来是空集，所以 $A$ 中该式也真，与有界绝对性一致。无界公式 $\forall x\,\neg P(x)$ 在 $A$ 仍真，因为空集关系不在任何 $A$ 元素上成立；在 $B$ 假，因为 $d$ 是反例。无界量化的范围多出至少 $d$，且有界公式中每个来自 $A$ 的参数作为界都不足以包含它。故无界全称的新增反例不会破坏前述有界公式的真值一致。

</div>

## 第一百一十五章

[返回第一百一十五章习题](115_formula_class_induction_and_dual_minimization.md#习题)

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

**练习 115.1 题解。** 经典否定与无界存在量词交换为无界全称，故原式的否定等价于 $\forall u\,\neg\forall v<t\,(\exists w\le z\,\theta(u,v,w))$。将否定再通过有界全称，得到 $\forall u\,\exists v<t\,\neg\exists w\le z\,\theta(u,v,w)$。通过有界存在得到最终
$$
\forall u\,\exists v<t\,\forall w\le z\,\neg\theta(u,v,w).
$$
有界矩阵 $\theta$ 的否定仍有界。负类按定义允许有界全称，于是先形成 $\forall w\le z\,\neg\theta$；再使用有界存在形成 $\exists v<t\,(\forall w\le z\,\neg\theta)$；最后使用负类允许的无界全称 $\forall u$。故该形式有负类代表。即使 $t=0$，变换同样有效：原来的内层有界全称是空真，其否定后的有界存在为空假，符合量词对偶。整个过程只用类闭包和逻辑等价，不需援引固定前束量词交替层级。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

**练习 115.2 题解。** 取 $P(t)=\forall y<t\,\neg\psi(y)$。由 $\psi\in\Gamma^*$，其否定有 $\Gamma$ 代表，且 $\Gamma$ 对有界全称封闭，所以 $P$ 有归纳允许的 $\Gamma$ 代表。$P(0)$ 空真。若 $P(t)$ 成立，而 $\psi(t)$ 真，则 $t$ 是见证且 $t$ 以下均非见证，从而 $t$ 就是最小见证，违反反设。因此 $\neg\psi(t)$；再根据 $y<St$ 当且仅当 $y<t$ 或 $y=t$，得 $P(St)$。对这个 $P$ 使用一次 $I\Gamma$ 归纳实例即得 $\forall t\,P(t)$。但题设见证 $a$ 满足 $a<Sa$，所以 $P(Sa)$ 要求 $\neg\psi(a)$，产生矛盾。最小数模式的取得只需这一次特定归纳，不需要对 $\psi$ 本身合法归纳，也不需要提前引入其它模式。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

**练习 115.3 题解。** 当 $b=5$，在非负整数内，条件 $x\le5,\ x+t=5$ 对 $t=0$ 恰有 $x=5$，对 $t=3$ 恰有 $x=2$，对 $t=5$ 恰有 $x=0$。当 $t=6$ 时，任意 $x\ge0$ 有 $x+6\ge6>5$，因而没有合法 $x$。此时 $Q(6)$ 的每个有界全称分支中，蕴涵前件 $x+6=5$ 都是假，所以 $Q(6)$ 空真；这不需要把 $5-6$ 引入自然数结构，也不要求定义一个负数作为反向点。由于真正的矛盾来自在 $Q(5)$ 内取合法的 $x=0$，反向传播归纳虽覆盖全部自然数，却不需要在超过区间后再寻找反向点。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

**练习 115.4 题解。** 假设 $I\Gamma^*$，取 $\varphi\in\Gamma$，假定 $\varphi(0,\bar a)$ 及所有 $x$ 上的步进蕴涵成立，却有反例 $b$。定义
$$
Q^*(t)=\forall x\le b\,(x+t=b\to\neg\varphi(x,\bar a)).
$$
因为 $\neg\varphi$ 有 $\Gamma^*$ 代表，与有界公式 $x+t\ne b$ 析取后再作有界全称仍有 $\Gamma^*$ 代表，故该式可用于 $I\Gamma^*$。在 $t=0$，任何满足 $x+0=b$ 的 $x$ 都是 $b$，反例给真值，故基步成立。若 $Q^*(t)$ 真，取 $x\le b$ 满足 $x+St=b$；则 $Sx+t=b$ 且 $Sx\le Sx+t=b$，由归纳前件有 $\neg\varphi(Sx,\bar a)$。对已知的 $\varphi(x,\bar a)\to\varphi(Sx,\bar a)$ 作逆否得 $\neg\varphi(x,\bar a)$，即 $Q^*(St)$。应用合法归纳得 $Q^*(b)$，而 $0\le b$ 及 $0+b=b$ 迫使 $\neg\varphi(0,\bar a)$，矛盾。故每份 $\Gamma$ 归纳实例成立。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

**练习 115.5 题解。** 由定理 115.1 交换 $\Gamma,\Gamma^*$ 的位置，$L\Gamma$ 首先推出 $I\Gamma^*$；这是利用最小数排除对偶公式的最小反例，而不是直接在 $\varphi$ 上使用普通归纳。再用定理 115.2 的反向传播把 $I\Gamma^*$ 转化为 $I\Gamma$（这里需要四条算术加法条件及两类闭包）。若任意给定的 $\varphi\in\Gamma$ 满足完全归纳的局部条件，即 $\forall t\,((\forall y<t\,\varphi(y))\to\varphi(t))$，令 $R(t)=\forall y<t\,\varphi(y)$。由有界全称闭包，$R$ 有 $\Gamma$ 代表。$R(0)$ 空真；假设 $R(t)$，由局部条件得 $\varphi(t)$，离散序把 $St$ 以下分成 $t$ 以下及 $t$ 自身，故 $R(St)$。使用 $I\Gamma$ 得全部 $R(t)$，对每个 $t$ 由 $R(St)$ 和 $t<St$ 得 $\varphi(t)$。这就得到 $\Gamma$ 类的完全归纳，过程中明确经过对偶模式交换而非忽略类别。

</div>

## 第一百一十六章

[返回第一百一十六章习题](116_bounded_collection_from_one_block_induction.md#习题)

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

**练习 116.1 题解。** 欲使用受限的 $I\Sigma^{\mathrm{p}}_1$，必须提交一个明确的归纳公式，并证明它的基步及普遍步进（对模型内任意 $k$，不只对外部标准数）。定义
$$
P(k)=\exists b\,\bigl(k\le a\to\forall x<k\,\exists y_1<b\cdots\exists y_r<b\,\theta(x,\bar y,\bar z)\bigr).
$$
其中最外层 $\exists b$ 无界；其内部 $k\le a$ 是有界公式，联结词是有界公式允许的蕴涵，$\forall x<k$ 和各个 $\exists y_i<b$ 都是有界量词，最后矩阵 $\theta$ 有界。因此在外层一个无界存在之后，余下的矩阵有界，$P$ 是合法的 $\Sigma^{\mathrm{p}}_1$ 归纳公式。若 $k>a$，矩阵中蕴涵前件 $k\le a$ 为假，无论后件真假蕴涵恒真；取 $b=0$ 就得到 $P(k)$。所以普遍归纳步不必在 $k>a$ 的地方要求本来没有假设的见证存在性，这正是引入蕴涵保护条件的目的。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

**练习 116.2 题解。** 取 $m=\max(7,3,11,5)=11$，按定理令 $c=Sm=12$。新增元组的三项分别为 $3,11,5$，都严格小于 $12$。先前见证元组每个坐标 $y_i$ 满足 $y_i<7$，而 $7<12$，由传递性得 $y_i<12$，所以不需更换或重算任何已有见证。之所以取最大值的后继，而不仅是最大值 $11$，是因为定义中的共同界要求严格不等式，若取 $11$ 则新增元组的第二坐标正好等于界，不能成为合法见证。在这个特例中 $12$ 是该新增元组与旧上界同时允许的最小新严格界，不过一般证明不需要选最小的合法界。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

**练习 116.3 题解。** 前件 $\forall x<a\,\exists y\,\exists u\,\exists v\,\eta(x,y,u,v)$ 恰是定理 116.2 的三个坐标见证元组版本，矩阵 $\eta$ 按题设有界。由 $I\Sigma^{\mathrm{p}}_1$ 提供的有界汇集，先得到更强中间式
$$
\exists b\,\forall x<a\,
   \exists y<b\,\exists u<b\,\exists v<b\,\eta(x,y,u,v).
$$
取这样的 $b$，任给 $x<a$，从中间式取出满足矩阵的一组 $(y,u,v)$。保留 $y<b$ 这个条件，遗忘 $u<b,v<b$ 两个条件；它们仍作为无界存在量词的合法见证，所以得到 $\exists y<b\,\exists u\,\exists v\,\eta(x,y,u,v)$。任取性给对全部 $x<a$ 的全称，再把同一个 $b$ 放在外层。这样得到目标结论，并未对 $\exists u\,\exists v\,\eta$ 这个含无界存在的子式直接预设汇集公理，而是将所有隐藏见证展开为有界矩阵的见证元组。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

**练习 116.4 题解。** 当 $a=4$，输入恰是 $0,1,2,3$，各唯一见证 $x^2+1$ 分别为 $1,2,5,10$。最大值是 $10$，所以 $b=11$ 是公共严格界。若 $b\le10$，在 $x=3$ 时唯一见证 $10$ 不严格小于 $b$，因而任何这种界均不可行。故最小界确为 $11$。当 $a=0$ 时没有输入，$\forall x<0\,\exists y<b\,(y=x^2+1)$ 恒真，包括 $b=0$ 的情形；因为自然数 $0$ 最小，最小界为 $0$。这个例子可在标准数中直接枚举，不能把有限列表枚举法未经论证地用于非标准输入上界。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

**练习 116.5 题解。** 若输入范围是 $x<a$，可以取 $b=a$，并在每个输入上取见证 $y=x$。它满足 $x\le y$ 及 $y<a=b$；对于 $a=0$ 全称条件空真，也成立。若去掉输入界，则假设存在共同 $b$ 满足 $\forall x\,\exists y<b\,(x\le y)$，在 $x=b$ 取值便要求 $b\le y<b$，由严格序不相容性不可能。因此共同界不存在，尽管每个 $x$ 单独仍可取 $y=x$。对于固定 $x$，实际上所有 $y=x,x+1,x+2,\ldots$ 都是见证，所以见证集合无限。汇集要求的是每个输入有至少一个足够小的见证，不是说所有见证都被统一截断。

</div>

## 第一百一十七章

[返回第一百一十七章习题](117_bounded_quantifiers_and_existential_block_normalization.md#习题)

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

**练习 117.1 题解。** 将绑定变量改名以确保分别不在另一矩阵出现，取规范式 $\exists u\,\exists v\,(\alpha(u,a)\lor\beta(v,a))$。若原析取左支为真，取左见证 $u_0$，对右变量 $v$ 任选 $0$；无论 $\beta(0,a)$ 真或假，$\alpha(u_0,a)$ 已真，故整个析取矩阵成立。若原右支为真，则取右见证 $v_0$ 并任选 $u=0$，同样成立。反向，若新式有见证 $(u_0,v_0)$，则有界析取矩阵的真值为真，至少一支成立，相应坐标就是原式某一存在支的见证。于是两式等价。$\alpha,\beta$ 有界，析取不引入任何无界量词，故新式只有最前两个无界存在量词，确属单块存在类。不存在某个分支的见证不会妨碍给它的量词赋一个任意值，因为该分支不需要真。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

**练习 117.2 题解。** 对固定长度为二的见证元组 $(u,v)$ 应用定理 116.2 的有界矩阵汇集，原式左向右蕴涵
$$
\exists c\,\forall x<a\,\exists u<c\,\exists v<c\,\eta(x,u,v).
$$
其逆向只需取共同界 $c$，对每个有界输入 $x$ 使用原有的小见证 $(u,v)$，忘掉 $u<c,v<c$ 后仍可以作为无界存在量词的见证。因此等价成立。新式最外的 $c$ 是无界存在量词，余下 $\forall x<a$、$\exists u<c$、$\exists v<c$ 全是有界量词，且 $\eta$ 自身有界，故整体为单块存在公式。若 $a=0$，两个全称前件均空真，新式可以选择 $c=0$；不需给空输入范围内的任何见证取值。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

**练习 117.3 题解。** 取否定，经典对偶律给
$$
\neg(\exists x<a\,\forall y\,\theta(x,y,z))
\equiv \forall x<a\,\exists y\,\neg\theta(x,y,z).
$$
因为 $\theta$ 有界，其否定也有界，故可用有界汇集及其直接逆方向把右式等价改写为
$$
\exists c\,\forall x<a\,\exists y<c\,\neg\theta(x,y,z).
$$
再次否定，使用经典双重否定消去、无界存在与全称的对偶、有界全称与存在的对偶及其逆变换，得到原式等价于
$$
\forall c\,\exists x<a\,\forall y<c\,\theta(x,y,z).
$$
这是外层一个无界全称、剩余量词全部有界的规范形。其意义是对任何有限或模型内部的候选见证界 $c$，能找到某个小于 $a$ 的输入，在 $c$ 以下没有 $\theta$ 的反例；由汇集，这恰等价于存在某个输入没有任何反例。不同的 $c$ 所配的输入原本可能不同，不能仅凭普通逻辑把它们预先认成同一个。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

**练习 117.4 题解。** 先把 $\neg\varphi(x,a)$ 改写为 $\forall u\,\neg\alpha(x,u,a)$，因此原式成为 $\forall x\,(x\le b\to(x+t=b\to\forall u\,\neg\alpha(x,u,a)))$。由于 $u$ 是新鲜绑定变量，不在两个前件 $x\le b$、$x+t=b$ 中自由出现，可以把 $\forall u$ 通过这两个蕴涵移到前面，再和 $\forall x$ 交换次序。这给出
$$
\forall u\,\forall x\le b\,
     (x+t=b\to\neg\alpha(x,u,a)).
$$
最外的 $\forall u$ 为单块无界量词，剩余 $\forall x\le b$ 有界、其矩阵的等式和有界公式否定及蕴涵也都保持有界。因此这一改写完全不需汇集实例。定理 117.3 最后从 $I\Pi^{\mathrm{p}}_1$ 推出 $I\Sigma^{\mathrm{p}}_1$ 时，尚不知道前者能推出有界汇集；直接构造该合法单块全称归纳代表，就能执行反向传播，不会循环地调用尚未建立的正类及负类规范化所需前提。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

**练习 117.5 题解。** 首先固定外部参数 $x,u$，只看内部 $\forall y<b\,\exists v\,\gamma(x,u,y,v)$。对其中有界矩阵第一次应用汇集，得到等价式
$$
\exists d\,\forall y<b\,\exists v<d\,\gamma(x,u,y,v).
$$
共同界 $d$ 此时依赖 $x,u$（还有 $b$ 及隐藏参数），没有要求在不同 $x,u$ 上取同一个值。再把它与紧邻的 $\exists u$ 合并，整个题式等价于
$$
\forall x<a\,\exists u\,\exists d\,\forall y<b\,\exists v<d\,\gamma(x,u,y,v).
$$
此时相对于外部 $x$，见证元组为 $(u,d)$，而 $\forall y<b\,\exists v<d\,\gamma$ 已是有界矩阵。第二次对该元组应用有界汇集，得到规范式
$$
\exists c\,\forall x<a\,\exists u<c\,\exists d<c\,
           \forall y<b\,\exists v<d\,\gamma(x,u,y,v).
$$
只有最外的 $c$ 无界，其余量词都有明确不含被绑定变量的界。两次汇集各自都有逆向（遗忘新增界约束），故等价完成。外层 $c$ 同时约束每个输入选择的 $u,d$，但内层 $d$ 仍处于 $x,u$ 的量词范围内，允许随它们变化；并没有错误地强迫所有子过程共享一个确切相同的内层界。

</div>

## 第一百一十八章

[返回第一百一十八章习题](118_initial_cuts_inherit_bounded_induction_and_collection.md#习题)

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

**练习 118.1 题解。** 由于 $a\ne0$，大结构中的前驱公理给出 $B$ 内的 $b$ 满足 $Sb=a$。严格后继性给 $b<Sb=a$；而 $a\in A$，故初始性给 $b\in A$。原函数解释的限制保证 $A$ 中计算的 $Sb$ 仍等于 $a$。若 $b_1,b_2$ 都是前驱，则 $b_1<Sb_1=Sb_2$，由离散序性质得 $b_1\le b_2$；同理 $b_2\le b_1$。线性序反对称性给 $b_1=b_2$。两结构都只有一个这样的前驱，且大结构的前驱是小结构的元素，故解释一致。注意这里并非说前驱是原语言函数符号，而是证明由关系 $Sb=a$ 唯一确定的元素属于子结构。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

**练习 118.2 题解。** 利用有界绝对性，$A$ 内见证 $t$ 在 $B$ 中仍满足同一公式。由 $B$ 满足 $I\Delta_0$，第一百一十五章定理 115.1 得有界最小数模式，所以 $B$ 内的见证集合有最小值 $b$。因 $t$ 是见证，必有 $b\le t$：否则 $t<b$ 违反 $b$ 的最小性。若 $b=t$ 则 $b\in A$，若 $b<t$ 则初始性给 $b\in A$。有界绝对性得 $A\models\theta(b,\bar a)$。对于 $A$ 内任何 $s<b$，若它满足 $\theta$，再用绝对性就成为 $B$ 的更小见证，矛盾。故 $b$ 亦为 $A$ 内的最小见证，且因线性序最小值唯一，两模型求得的是同一元素。这不是说外部所有可定义或不可定义集合都继承最小数，而是特定有界公式及来自小模型的参数享受这一结论。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

**练习 118.3 题解。** 反设 $b\notin A$，因 $0\in A$ 可知 $b\ne0$；在 $B$ 取前驱 $c$ 使 $Sc=b$，且 $c<b$。若 $c\in A$，由后继封闭得 $Sc\in A$，即 $b\in A$，矛盾。故 $c\notin A$。对于任意 $w\in A$，若 $c=w$ 则它属于 $A$；若 $c<w$，初始性又推出 $c\in A$。所以两种情况均不可能，线性序给 $w<c$。对任一 $B$ 内输入 $x<a$，由初始性它属于 $A$，故原前件给出的见证元组各坐标都来自 $A$，进而都严格小于 $c$；有界矩阵在 $B$ 的真值保持。这证明 $c$ 同样是 $B$ 内公共界，却严格小于 $b$，违反最小性。因此 $b\in A$。如果用汇集公理给出的任意界替换最小界，得到更小界只是一种改进，不会造成矛盾；必须具有最小性才能从反设推出不可能。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

**练习 118.4 题解。** 当 $a=0$ 时，所有 $x<0$ 的集合为空，所以任意 $b$ 均为公共界；由于零最小，最小公共界为 $b=0$。当 $a=1=S0$ 时，离散序性质给 $x<1$ 当且仅当 $x\le0$；零最小，故唯一输入 $x=0$。矩阵 $y=0$ 的唯一见证为 $y=0$，若 $b=0$ 则 $0<b$ 不成立，而 $b=1$ 时 $0<1$，故最小公共界为 $1$。两个模型都含零和同一后继 $1$，均满足所用离散序公理，所以这两个最小值在两模型中一致；也可直接应用推论 118.4。严格见证界的端点不能混淆：唯一见证为零需要的最小严格上界是一，不是零。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

**练习 118.5 题解。** 构造的 $B$ 满足全部标准算术真句，特别包含每份带参数全归纳实例的全称闭包，因此满足 $I\Delta_0$ 及 $I\Sigma^{\mathrm{p}}_1$。由定理 116.2，后一模式给 $B$ 的有界矩阵见证汇集（包括元组见证版本）。命题 114.5 已证明有限幂构成的 $A$ 是 $B$ 的初始算术子结构，故有界绝对性和引理 118.1 可用；定理 118.2 把有界归纳带到 $A$，定理 118.3 再把有界矩阵汇集带到 $A$。若试图把结论直接改成全归纳，则定理 118.2 的证明中，要把 $A$ 内某无界公式的反例送到 $B$、再把 $B$ 的最小反例真值带回 $A$，都不再由有界绝对性保证。虽然 $B$ 的相应最小数模式可能成立，但可能连最开始的反例真值能否传播都未建立；所以该推导不能仅靠同一逻辑获得全归纳。

</div>

## 第一百一十九章

[返回第一百一十九章习题](119_cofinal_bounded_elementary_embeddings_and_two_blocks.md#习题)

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

**练习 119.1 题解。** 若初始子结构 $A$ 是真子集，取 $b\in B\setminus A$。任何 $a\in A$ 都不能满足 $b=a$，也不能满足 $b<a$，因为后一条件与初始性会推出 $b\in A$。由严格线性序得所有 $a\in A$ 均满足 $a<b$，故没有 $a\in A$ 为 $b$ 的弱上界，违反共尾定义。另一方面，在标准自然数内任意 $n$ 都有所谓偶数弱上界，如 $2n\ge n$，所以偶数集合序共尾。但它包含 $0$ 却不包含 $S0=1$，对后继不封闭，无法用原后继函数的限制形成算术子结构。共尾是关于序的要求，不会自动保证算术函数封闭，更不会自动保证有界初等性。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

**练习 119.2 题解。** 先在 $B$ 取见证 $(u_0,v_0)$，由共尾性找 $a_1,a_2\in A$，满足 $u_0\le a_1,v_0\le a_2$。取 $c=\max(a_1,a_2)$，是 $A$ 的一个元素，且同时为两坐标上界。因此 $B\models \exists u\le c\,\exists v\le c\,\eta(u,v,\bar p)$。这是一份有界公式，且新参数 $c$ 和旧参数 $\bar p$ 全在 $A$，由有界初等性它在 $A$ 中同样成立。从 $A$ 的有界存在式取见证 $(u_1,v_1)$，遗忘两个弱界即可得到 $A\models\exists u\exists v\,\eta(u,v,\bar p)$。这里原先的 $u_0,v_0$ 未必属于 $A$；共尾性只保证可选择小模型内的上界，而有界初等性保障存在另一些在 $A$ 内满足矩阵的见证。这是与初始段传递原有见证的区别。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

**练习 119.3 题解。** 假设 $\forall x<a\,\forall z<a\,\exists y\,\theta(x,z,y)$，其中 $\theta$ 有界。固定 $x<a$，对 $\forall z<a\,\exists y\,\theta(x,z,y)$ 应用第一次汇集，得到 $\exists t\,\forall z<a\,\exists y<t\,\theta(x,z,y)$。令 $R(x,t)=\forall z<a\,\exists y<t\,\theta(x,z,y)$，它的两个新量词都有明确的界，内部矩阵本来有界，所以 $R$ 有界。任取性给 $\forall x<a\,\exists t\,R(x,t)$，对这一式作第二次有界汇集，得到 $\exists b\,\forall x<a\,\exists t<b\,R(x,t)$。固定这个 $b$，任取两个输入 $x,z<a$，先取对应 $x$ 的 $t<b$，再取由 $R(x,t)$ 提供的 $y<t$。传递性给 $y<b$，同时 $\theta$ 成立。故最终 $\exists b\,\forall x<a\,\forall z<a\,\exists y<b\,\theta(x,z,y)$。此证明只做两次合法的单输入有界矩阵汇集，不需要对二元输入先行建立编码函数。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

**练习 119.4 题解。** 对每个候选 $u=0,1,2,3$，其唯一反例 $v=u+1$ 分别为 $1,2,3,4$，故没有一个候选使 $\forall v\,\theta(u,v)$ 成立，左式为假。若要同一个严格界 $b$ 捕捉每个候选的反例，应使 $1,2,3,4$ 全都小于 $b$，因此最小界是 $5$。取 $b=5$，对任意 $u\le3$，$v=u+1<5$，所以不存在让 $\forall v<5\,\theta(u,v)$ 成立的候选；右式中在这个 $b$ 的全称要求失败。若 $b\le4$，可选 $u=3$，其唯一反例是 $v=4$，不小于 $b$，所以在这个界下该候选通过检测。故不存在更小严格界使所有候选同时失败，$5$ 确为最小。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

**练习 119.5 题解。** 在 $B$ 取见证 $u_0$ 使 $\forall v\,\theta(u_0,v,\bar p)$。由共尾性找 $c\in A$ 满足 $u_0\le c$，于是 $B$ 满足 $\exists u\le c\,\forall v\,\theta(u,v,\bar p)$。命题 119.3 的直接方向得 $B\models\forall b\,\exists u\le c\,\forall v<b\,\theta(u,v,\bar p)$。这是带参数 $(c,\bar p)$ 的单块全称公式；定理 119.1 给 $A$ 与 $B$ 对该公式真值一致，所以 $A$ 中也成立。再在 $A$ 中应用命题 119.3 的反向：若没有任一个候选 $u\le c$ 能使全部 $v$ 上的矩阵成立，则每个候选有反例；$A$ 的有界汇集给一个能够同时探测所有候选反例的界 $b$，违反刚获得的全称式。故 $A$ 有 $u\le c$ 使 $\forall v\,\theta$，忘掉 $u$ 的界即得到目标。共尾性提供可用于带回 $A$ 的参数界；小模型的汇集实质用于最后从每个检测界存在候选推出存在一个全局合法候选，不能省略这一步。

</div>

## 第一百二十章

[返回第一百二十章习题](120_full_collection_and_bounded_closure_of_quantifier_levels.md#习题)

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

**练习 120.1 题解。** 假设 $\forall x<a\,\exists y\,\theta(x,y,p)$，取
$$
P(k)=\exists b\,(k\le a\to\forall x<k\,\exists y<b\,\theta(x,y,p)).
$$
当 $k=0$ 时范围空，取 $b=0$；步进时若 $Sk>a$，仍取零使蕴涵前件为假，否则使用已有 $b$ 与新增输入 $k$ 的见证 $v$，用 $S\max(b,v)$ 作新界，证明 $P(Sk)$。现在 $\theta$ 内有无界全称，因此显示的 $P$ 虽然一阶，却未必是「最前一个存在块加有界矩阵」的公式。故一块存在归纳公理是否适用须另外给出同类代表，不能直接沿用 116.2 的复杂度核查。全归纳则对任意一阶公式和参数均允许实例，故可以应用到这个 $P$ 得 $P(a)$，进而取得公共界。这里只是明确某条证明路径依赖的公式类别，不声称更弱模式对该特定公式一定不能证明公共界。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

**练习 120.2 题解。** 绑定变量 $u,v,r,s$ 两两不同，假定不在对方矩阵中自由出现（可先改名）。所求规范式为
$$
\exists u\,\exists r\,\forall v\,\forall s\,
                 (\alpha(u,v,p)\land\beta(r,s,p)).
$$
若原合取为真，取各自的存在见证 $u,r$，则对任意 $v,s$ 两个矩阵都成立，所以新式真。反向，取新式的见证 $u,r$。任意固定 $v$，选 $s=0$，由新式的全称条件得到 $\alpha(u,v,p)$；任意固定 $s$，选 $v=0$，得到 $\beta(r,s,p)$。因此 $\forall v\,\alpha$ 与 $\forall s\,\beta$ 分别成立，给出原合取的两个分支。使用零取值只需非空论域。新式只有一块存在两个变量和一块全称两个变量，最后矩阵的合取有界，故仍在两块存在—全称层，而非四个独立交替块。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

**练习 120.3 题解。** 令原式为 $\varphi=\exists x<a\,\forall u\,\exists v\,\theta(x,u,v,p)$。经典对偶给
$$
\neg\varphi\equiv\forall x<a\,\exists u\,\forall v\,\neg\theta(x,u,v,p).
$$
对 $\forall v\,\neg\theta$ 调用全汇集，得到等价式 $\exists b\,\forall x<a\,\exists u<b\,\forall v\,\neg\theta$。再对内部的 $\exists u<b\,\forall v\,\neg\theta$ 使用命题 119.3（其矩阵 $\neg\theta$ 有界），将其化为 $\forall d\,\exists u<b\,\forall v<d\,\neg\theta$。由于 $d$ 为新鲜变量且不出现在界 $a$ 中，可以交换外层有界全称 $\forall x<a$ 和无界全称 $\forall d$，故
$$
\neg\varphi\equiv
  \exists b\,\forall d\,\forall x<a\,\exists u<b\,\forall v<d\,\neg\theta.
$$
再次否定并使用双重否定消去，得到
$$
\varphi\equiv
  \forall b\,\exists d\,\exists x<a\,\forall u<b\,\exists v<d\,\theta.
$$
这份公式只有一块无界全称 $b$ 和一块无界存在 $d$，其余量词有界，属于所求两块全称—存在层。两次汇集都用的是等价而非仅单向替换，因此可以合法取否定回到原式。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

**练习 120.4 题解。** 设 $\alpha,\beta\in\Pi^{\mathrm{p}}_n$。由否定对偶 $\neg\alpha,\neg\beta$ 都在 $\Sigma^{\mathrm{p}}_n$，且
$\neg(\alpha\lor\beta)\equiv\neg\alpha\land\neg\beta$。由同层正类合取闭包，右式有 $\Sigma^{\mathrm{p}}_n$ 代表 $R$；于是 $\alpha\lor\beta\equiv\neg R$，又由否定对偶，$\neg R$ 有 $\Pi^{\mathrm{p}}_n$ 代表。对于有界全称 $\forall x<a\,\alpha(x)$，其否定等价于 $\exists x<a\,\neg\alpha(x)$，正类中 $\neg\alpha$ 通过有界存在保持同层，所以原式再次取否定即可得到同层负类代表。注意两个闭包结论并非使用一般「负类对全部逻辑联结词封闭」的假定，而是通过正类已经证明的对应闭包分别导出。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

**练习 120.5 题解。** 输入 $x<a$ 有 $0,1,2$。在任一固定输入上，若要对全部 $v$ 满足 $\theta$，取 $v=1$，第二析取支 $v=0\land u=0$ 为假，因此必须 $u=x+1$。反之若取 $u=x+1$，第一析取支为真，对任意 $v$ 都成立。所以逐个输入的唯一全称见证分别为 $1,2,3$，原公式为真。共同严格界可取 $b=4$，它能容纳三份真实见证；若 $b\le3$，则 $x=2$ 的唯一真实见证 $3$ 不小于 $b$，故 $b=4$ 为最小严格公共界。在正文最后两块规范式中，对任意 $d$，同样可以选择 $u=x+1<4$，矩阵对所有 $v<d$ 成立；若置 $b\le3$，选检测界 $d=2$，使 $v=1$ 在范围内，$x=2$ 时就必须取 $u=3$，仍无法满足 $u<b$。因此最小共同界在规范式中也确实是 $4$。

</div>

## 第一百二十一章

[返回第一百二十一章习题](121_cofinal_elementarity_via_all_finite_quantifier_levels.md#习题)

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

**练习 121.1 题解。** 在 $B$ 取见证 $u_0$ 使 $\psi(u_0,p)$ 成立。共尾性用于找 $c\in A$ 满足 $u_0\le c$；由此 $B\models\exists u\le c\,\psi(u,p)$。这个新公式的外层存在量词已变为有界，但仍需要知道它属于第 $n$ 层而不是第 $n+1$ 层。由于 $\psi\in\Pi^{\mathrm{p}}_n$，定理 120.3 给有界存在操作后的 $\Pi^{\mathrm{p}}_n$ 代表，并且代表的等价在两边满足 $\mathcal T$ 的模型里同时成立，这就是双方底理论与同层闭包的作用。然后用第 $n$ 层归纳假设反映该代表（参数 $p,c$ 均在 $A$），从而 $A$ 内也有 $\exists u\le c\,\psi(u,p)$。从 $A$ 取小见证、忘掉界即得原来的无界存在结论。原见证 $u_0$ 无需属于 $A$，只需它有一个来自 $A$ 的上界。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

**练习 121.2 题解。** 任取 $\varphi\in\Pi^{\mathrm{p}}_{n+1}$，有代表 $\forall\bar u\,\chi$，其中 $\chi\in\Sigma^{\mathrm{p}}_n$。其经典否定等价于 $\exists\bar u\,\neg\chi$；由引理 120.2，$\neg\chi$ 有 $\Pi^{\mathrm{p}}_n$ 代表，所以这个式子属于 $\Sigma^{\mathrm{p}}_{n+1}$。题设已知该层正类在两结构间对来自 $A$ 的任意参数真值一致，因此 $A\models\neg\varphi$ 当且仅当 $B\models\neg\varphi$。经典结构中每个公式和其否定恰有一者真，再取反即可得到 $A\models\varphi$ 当且仅当 $B\models\varphi$。空元组情况仍满足等价，因为此时只需应用下层对偶。没有在上述过程中使用还未得到的同层负类初等性。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

**练习 121.3 题解。** 首先对第二支使用量词对偶，原式等价于 $(\forall x\,P(x,p))\land(\exists y\,\neg Q(y,p))$。检查 $x$ 不在 $Q(y,p)$ 中自由出现、$y$ 不在 $P(x,p)$ 中自由出现，且两者不同于自由参数 $p$；若原写法冲突，可先改名为新鲜变量。先将 $\exists y$ 提至最前，再将 $\forall x$ 向外移，得到
$$
\exists y\,\forall x\,(P(x,p)\land\neg Q(y,p)).
$$
若原式成立，取使 $\neg Q(y,p)$ 成立的那个 $y$，且 $P(x,p)$ 本来对所有 $x$ 成立，所以新式成立。反过来若新式有见证 $y$，因为论域包含零，在 $x=0$ 取实例可得 $\neg Q(y,p)$；对任意 $x$ 从矩阵取第一项得 $P(x,p)$。于是前两支都成立，等价完成。新式有一块存在一块全称，矩阵无量词，因此属于 $\Sigma^{\mathrm{p}}_2$。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

**练习 121.4 题解。** 因 $A\subsetneq B$，可以取 $b\in B\setminus A$。共尾性给 $a\in A$ 满足 $b\le a$，由于 $b$ 不属于 $A$，不可能 $b=a$，所以 $b<a$。这便给出 $a$ 以下在原大模型出现却不在小模型出现的元素，说明小模型不是初始段。但这时若 $A\preccurlyeq B$，初等性要求任何带 $A$ 参数的公式在两模型内真值一致，不要求 $a$ 以下所有元素两边逐一相同。例如大模型内存在某个满足某条件的元素时，小模型只需要存在某个同样满足该公式条件的元素，未必等于原来的见证。单独陈述「存在一个不在 $A$ 的元素」通常还涉及外部谓词 $A$，不自动是原算术语言中可定义的性质。因此这一非初始性并不能反驳已建立的初等关系。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

**练习 121.5 题解。** 若单块存在式 $\exists\bar u\,\theta(\bar u,p)$ 在 $A$ 真，取见证并利用有界初等性将矩阵真值带到 $B$，即推出 $B$ 真。若在 $B$ 真，用共尾性对有限见证组取小模型内的共同弱上界 $c$，则 $B$ 内 $\exists\bar u\le c\,\theta(\bar u,p)$ 真。这个矩阵含新增有界存在量词后仍有界，即第零层闭包完全来自定义，无需全汇集；用有界初等性把整个有界公式带回 $A$，再忘掉界即可。单块全称由否定对偶得到。对于更高层的反映，定理 121.1 需要将 $\Pi^{\mathrm{p}}_n$ 矩阵附加有界存在后仍保有相同层代表，并且此代表在双方模型都等价。定理 120.3 的一般闭包证明在将有界全称穿过无界存在块时用全汇集；去掉该假设后，不能直接将整套闭包论证搬过去。这只是说明该证明策略的前提不足。例如双方仍可能恰为某些满足更强原理的模型；缺少假设不等于已有一个使初等性失败的反模型，因此还不能由此主张全部初等性必然失败。

</div>

## 第一百二十二章

[返回第一百二十二章习题](122_least_witness_skolem_hulls_in_arithmetic.md#习题)

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

**练习 122.1 题解。** 在纯次序语言（仅有关系符号 $<$）中，子集 $A$ 非空，且其严格序正是 $\mathbb Z$ 序的限制，故 $A\subseteq M$ 是子结构包含。取参数 $a=0\in A$，令 $\varphi(x,a)$ 为 $x<a$。在 $M$ 中，$-1<0$，故 $M\models\exists x\,\varphi(x,0)$。然而任取 $b\in A$，都满足 $b\ge0$，所以没有 $b\in A$ 使 $M\models b<0$。见证判据定理 122.1 的第二项失败，因此该包含不是初等子结构包含。也可直接看到存在公式 $\exists x\,(x<0)$ 在带参数的两结构中真值不同。量词范围的改变可以破坏初等性，即使原子序关系完全一致。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

**练习 122.2 题解。** 对任意 $a$，由后继严格增大得 $a<Sa$，所以有见证且 $Sa$ 是一个见证。若 $b<Sa$，离散序性质给 $b\le a$，这与 $a<b$ 不相容。因此 $Sa$ 下没有满足 $\varphi(x,a)$ 的见证，故 $f_\varphi(a)=Sa$。若改用公式 $\psi(x,a)=(x<a\land a=0)$，当 $a\ne0$ 时第二项假，当 $a=0$ 时零最小使 $x<0$ 不可能，所以无论参数是什么，整个公式都没有见证。按定义的无见证分支，$f_\psi(a)=0$。注意在这后一情形函数返回的零不需要满足 $\psi$；它只是为使选择函数总定义而指定的默认值。而定义图 $D_\psi$ 能区分默认返回与实际最小见证两种情况。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

**练习 122.3 题解。** 阶段定义含 $H_k\subseteq H_{k+1}$，所以 $a_1\in H_2\subseteq H_5$、$a_2\in H_5$、$a_3\in H_3\subseteq H_5$。因此整个元组 $\bar a$ 属于 $H_5^3$。按 $H_6$ 的定义，向 $H_5$ 加入所有见证函数的所有合法输入元组所产生的值，故 $f_\varphi(\bar a)\in H_6$。一般每个有限元组的各阶段编号集合是外部有限非空自然数集合，可以取最大值；但无穷多元素的阶段编号可能没有有限上界。例如若阶段不断严格增长，每个阶段选一个新增元素，便不能将这整个无穷组放在某一先前阶段。见证函数的有限元数才保证可以找到共同阶段；构造没有要求无穷元组也满足同一性质。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

**练习 122.4 题解。** 由定理 122.3，$H(Y)$ 是包含 $Y$ 的初等子模型，故它也包含 $X$。而 $H(X)$ 是所有包含 $X$ 的初等子模型中最小者，所以 $H(X)\subseteq H(Y)$。令新参数集为 $H(X)$ 本身，则原来的 $H(X)$ 是包含这个新参数集的初等子模型。由最小性，$H(H(X))\subseteq H(X)$；另一方面生成壳按定义总包含输入参数集，所以 $H(X)\subseteq H(H(X))$。两边相等。两个性质与 $X\subseteq H(X)$ 一起分别给壳算子的单调性、幂等性和扩张性。这里完全使用最小初等子模型定理，不需重新讨论每个有限步骤产生的全部函数值。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

**练习 122.5 题解。** 推论 122.4 给 $H(\varnothing)=\mathbb N_M$，与标准自然数同构且初等于 $M$，所以是可数模型。题设 $M$ 有非标准元素，它们不属于 $\mathbb N_M$，故是子模型的真包含。由引理 113.2，若 $x<\bar n$，则 $x$ 等于某个较小的标准记号解释，因此 $\mathbb N_M$ 是初始段。取任一非标准 $c\in M$，所有标准元素都严格小于 $c$，所以标准部分没有元素能作 $c$ 的弱上界，它不共尾。生成 $H(\{b\})$ 必须包含新参数 $b$，而 $b$ 非标准，不在 $H(\varnothing)$ 内。因此虽然该壳仍可数且初等，且由单调性包含 $H(\varnothing)$，但它真地扩大了原标准部分，不能再等于原壳。

</div>

## 第一百二十三章

[返回第一百二十三章习题](123_countable_recursively_saturated_arithmetic_extensions.md#习题)

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

**练习 123.1 题解。** 程序可先输出 $x\ne0$，再依序构造 $\bar0,\bar1,\bar2,\ldots$ 的有限记号并输出 $\bar n<x$，故该类型递归可列举。任给有限子集，它只包含有限个下标 $n$，取 $x$ 为大于所有出现下标且大于零的自然数，就可同时满足这些公式；若没有出现 $\bar n<x$ 也可取 $x=1$。例如 $x>2,x>5,x\ne0$ 可以同取 $x=6$，所以有限可满足。若在标准自然数中存在共同见证 $b$，则该类型包括 $\bar b<x$，代入 $x=b$ 后得到 $b<b$，矛盾。因此尚未在标准模型实现。增加公式 $x\ne0$ 不改变无法实现的事实，也不破坏有限可满足性。一个公式集能由程序生成以及其每个有限子集可满足，都不意味着原模型含全体共同见证。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

**练习 123.2 题解。** 初等图中的每个常量 $c_m$ 代表固定原元素，其等式、函数值及全部带该参数的真值均由图中的句子决定。如果用这个旧名代替一个类型变量，有限要求若须由不同见证满足，就可能与名所固定的值冲突；例如在自然数模型内指定 $x$ 为原来命名的 $5$，类型要求 $x>6$ 已无法满足。正确做法是增加与所有旧名互异的新常量 $\bar d$，取 $T=\operatorname{EDiag}(M)\cup p(\bar d,\bar a)$。任选 $T$ 的有限子集：其中有限初等图部分在原模型解释固定名称时本来为真；有限类型部分按假设存在同一份见证元组 $\bar b\in M$；旧名保持原值，令新名 $\bar d$ 分别指 $\bar b$。两类名称互不冲突，于是同一扩展解释同时满足有限子集的两部分。由紧致性得到整套句子集的模型，再由初等图取得原模型的初等嵌入。新类型见证是独立变量所对应的新常量解释，不必等于任何指定旧元素。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

**练习 123.3 题解。** 已重标号使 $M\preccurlyeq N_0$，设类型见证元组在 $N_0$ 中为 $\bar b$。因 $M$ 满足带参数全归纳，每个归纳实例的全称闭包是 $M$ 的真句，初等性使它在 $N_0$ 中也真，所以可以使用第一百二十二章的算术 Skolem 壳构造。选
$$
N=H_{N_0}\bigl(M\cup\{b_i:i=1,\ldots,r\}\bigr).
$$
这里参数集是可数模型 $M$ 与有限元素集的并，仍可数，语言可数，故定理 122.3 给 $N$ 可数且 $N\preccurlyeq N_0$。由于 $M\subseteq N$，对来自 $M$ 的任意参数公式，$M$ 的真值与 $N_0$ 相同，$N$ 的真值亦与 $N_0$ 相同，故 $M\preccurlyeq N$。类型共同见证 $\bar b$ 已包含在生成参数集内，必在 $N$；而类型的每一条矩阵在 $N_0$ 真，由 $N\preccurlyeq N_0$ 在 $N$ 也真。因此所得可数模型不仅包含原模型，而且真正保留整份类型的共同见证。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

**练习 123.4 题解。** 模型链单调初等包含，所以在阶段 $M_5$，三个参数都已出现：来自 $M_2,M_4$ 的较早参数属于后续 $M_5$，第三个也属于该阶段。任取类型有限子集，将其合取并对有限见证元组取存在闭包，按题设在最终并模型内真；该公式仅含这三个来自 $M_5$ 的参数，所以由 $M_5\preccurlyeq M_\infty$ 可反映回 $M_5$。任取有限子集说明类型在 $M_5$ 有限可满足。按定理 123.3 构造的阶段扩张，所有这种参数来自 $M_5$ 的可列举有限可满足类型保证在下一阶段 $M_6$ 被实现。它可能早已实现，但本构造的保证最迟在 $M_6$ 给出；不能仅因为参数已经在 $M_5$ 就断言其所有可列举类型已经全部实现。由后续初等包含直到最终并模型，该见证不会丢失。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

**练习 123.5 题解。** 固定参数 $a$ 的专属语法名称，程序可以依次构造每个标准记号 $\bar n$ 并写出 $a+\bar n<x$，故类型可递归列举。对于任意有限子集，选外部最大下标 $N$（若为空则任取 $N=0$）。PA 保证加法对自然序单调以及后继严格增加，所以取见证 $x=S(a+\bar N)$。对每个出现的 $n\le N$，有 $a+\bar n\le a+\bar N<S(a+\bar N)$，于是整份有限要求成立。递归饱和定义遂给模型内 $b$ 满足 $a+\bar n<b$ 对全部外部自然数 $n$ 成立。如果 $a$ 已非标准，则 $b>a$，也必非标准，因为标准部分为初始段。但 $b$ 仅超过列出的那串 $a+\bar n$，没有超过模型所有元素：它至少没有严格超过自己，也没有超过 $Sb$。这份类型量化的是外部标准下标集合，不是模型内部每个元素作下标的全部和，二者绝不能混同。

</div>

## 第一百二十四章

[返回第一百二十四章习题](124_definable_closure_and_saturation_bounds.md#习题)

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

**练习 124.1 题解。** 先将 $\alpha,\beta$ 中与新绑定变量冲突的名字改名。令
$$
\chi(x,p)=\exists y\,\exists z\,
   (\alpha(y,p)\land\beta(z,p)\land x=y+z).
$$
因为在 $M$ 里 $\alpha(y,p)$ 的唯一见证为 $a$，而 $\beta(z,p)$ 的唯一见证为 $b$，所以任何满足合取的 $y,z$ 必分别等于 $a,b$。若整个存在式对某个 $x$ 成立，便有 $x=a+b$。反向取 $y=a,z=b,x=a+b$ 显然使合取成立，因此该公式准确且唯一界定 $a+b$，参数仅为原来的 $p$。这就是定理 124.1 中「唯一界定的中间元素可通过存在量词合成」的具体例子：两个中间对象无需作为新参数加入。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

**练习 124.2 题解。** 在大模型固定参数 $\bar a$ 后，三份图公式 $D_{\varphi_i}(y,\bar a)$ 分别具有唯一值 $b_i$。有限线性序下三元素可取最大值 $m=\max(b_1,b_2,b_3)$，由严格后继性 $t=Sm>m\ge b_i$。对于每个 $i$，任取满足图公式 $D_{\varphi_i}(y,\bar a)$ 的 $y$，其必为唯一的 $b_i$，从而 $y<t$，故要求 $\eta_{\varphi_i}(t,\bar a)$ 成立。于是这个 $t$ 同时见证三条公式。这里证明的是在模型里存在这样一个元素，而类型的有效生成只需要机械地把 $\varphi_i$ 变换为 $D_{\varphi_i}$ 和 $\eta_{\varphi_i}$，不需要程序从算术模型中求出具体 $b_i$ 或判断存在真值。两者分别是有限可满足性的数学证明与类型语法的递归可列举性。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

**练习 124.3 题解。** 先一致改名原 $\varphi$ 内的所有绑定变量，确保它们与新自由参数变量 $u,v$ 和输出变量 $x$ 不冲突。再对其自由变量做替换 $y\mapsto u,z\mapsto v,w\mapsto u$，得到
$$
\psi(x,u,v)=\varphi(x,u,v,u).
$$
在模型的赋值 $(u,v)=(a,b)$ 下，$\psi(x,a,b)$ 与 $\varphi(x,a,b,a)$ 对每个 $x$ 真值相同，故同样唯一界定 $d$。这份公式只有固定的两个自由参数变量，可在定理 124.3 的枚举中出现，且其最小见证函数返回 $d$。改名是为了避免替换后的自由变量被原式某个量词捕获，否则例如本来表示外部参数的 $u$ 可能意外变成一个内部绑定变量，导致新式不再与固定赋值的原式等价。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

**练习 124.4 题解。** 若 $d\in H(X)$，由壳是算术子结构可知 $Sd\in H(X)$，而离散序给 $d<Sd$，所以 $Sd$ 是反例，证明 $d$ 不是弱上界。若存在 $c$ 严格大于全部壳内元素，同时它能由 $X$ 的有限参数组唯一界定，则按定义 $c\in\operatorname{dcl}_M(X)=H(X)$。对壳内元素 $b=c$ 应用所谓共同严格界条件，得到 $c<c$，矛盾。故递归饱和提供的共同界在原有限参数壳之外，不能由同一组参数唯一界定。这不是说 $c$ 在模型里毫无定义性质：给它新增参数名当然可以用等式 $x=c$ 唯一界定；结论只限制原参数集合 $X$。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

**练习 124.5 题解。** 因外部枚举的 $m_k$ 逐个覆盖整个 $M$，把它加入 $X_{k+1}$ 保证 $m_k\in H(X_{k+1})$，所以各壳的并最终包含 $M$ 的每个元素。另一个 $c_k$ 则由定理 124.3 选为旧壳的严格共同界，故 $c_k\notin H(X_k)$，加入新参数集使 $c_k\in H(X_{k+1})$，确保旧壳与新壳是真包含。如果只加入 $m_k$，可能这一元素早已由旧参数唯一界定，那么新参数并不改变壳，因为旧壳已是包含全部新参数的初等子模型，最小性给新壳包含于旧壳，反向又由单调性成立；所以严格增长不保证。若只加入 $c_k$，每次严格增长仍可证明，但未安排将每个待枚举元素加入某阶段，其并是否等于 $M$ 不能由当前证明推出。这两个新增参数分别承担覆盖和严格增长的独立证明任务。

</div>

## 第一百二十五章

[返回第一百二十五章习题](125_standard_binary_traces_and_tree_paths_in_saturated_models.md#习题)

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

**练习 125.1 题解。** 取 $k=2^0+2^2+2^4=1+4+16=21$。逐个读位：对模 $2$ 余数为 $1$，第零位为一；对模 $4$ 余数为 $1<2$，第一位为零；对模 $8$，$21=8\cdot2+5$ 且 $4\le5<8$，所以第二位为一；对模 $16$，$21=16\cdot1+5$ 且 $5<8$，所以第三位为零；对模 $32$ 的余数为 $21$，满足 $16\le21<32$，所以第四位为一。这些商均不超过 $21$，符合正文 $\operatorname{Bit}_n$ 公式中的有界商条件。各等式和不等式是标准记号的 PA 可证算术事实，故同一个标准记号 $\overline{21}$ 在任意 PA 模型中也满足所指定的五个位要求。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

**练习 125.2 题解。** 令新输出变量为 $x$，取带参数 $(a,b)$ 的类型
$$
p(x,a,b)=\{\operatorname{Bit}_n(x)\leftrightarrow
       (\operatorname{Bit}_n(a)\land\neg\operatorname{Bit}_n(b)):
       n\in\mathbb N\}.
$$
每个标准 $n$ 都能用机械语法步骤生成所需模数项和公式，因此公式集递归可列举；它的生成过程并不需要查出 $A$ 与 $B$ 的实际外部成员关系。任取有限子集，相应的 $n$ 组成有限集合 $F$。对每个 $n\in F$，看大模型右侧合取的真假，将 $\epsilon_n$ 指定为真则一、假则零；由引理 125.1 可找到标准元素 $\bar k$ 的各个指定位正好符合这些真假，于是 $\bar k$ 同时满足该有限类型中的所有要求。故有限可满足。应用递归饱和得共同见证 $c$，然后对全部标准 $n$，其第 $n$ 位为一当且仅当 $n\in A$ 且 $n\notin B$，所以 $\operatorname{Tr}_M(c)=A\setminus B$。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

**练习 125.3 题解。** 当 $s=(1,0,1)$，$n=3$，编号为
$$
\iota(s)=2^3-1+1\cdot2^0+0\cdot2^1+1\cdot2^2=7+1+4=12.
$$
因此 $\psi_3(x,a)$ 中该字符串对应的析取支为
$$
\operatorname{Bit}_{12}(a)\land
\operatorname{Bit}_0(x)\land
\neg\operatorname{Bit}_1(x)\land
\operatorname{Bit}_2(x).
$$
第一项说这份长度三字符串的编号属于树的编码集合；其后三项逐个规定 $x$ 的前三位恰为该字符串。对所有八个长度三的字符串加入类似分支并析取，得到 $\psi_3$。虽然读取 $a$ 的第十二位的模数较大，$2^{13}$ 和 $2^{12}$ 仍是固定标准整数，可由原算术语言的有限标准记号写出，不需模型内指数函数。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

**练习 125.4 题解。** 若集合只具有任意长节点而不前缀封闭，较长节点的某个较短前缀可能不是该集合成员，因而无法满足较短长度要求的「前缀编号属于树」条件。例如取包含空串和 $(0)$ 的集合，再对每个 $n\ge2$ 只加入长度 $n$ 的全一串。这份集合在每个标准长度都有节点，但长度二的唯一候选为 $(1,1)$，其长度一前缀 $(1)$ 不在集合内。于是 $\psi_1$ 要第零位为零，而 $\psi_2$ 要第零位为一，两条条件不能同时满足。定理 125.4 要求前缀封闭，正是为了从最大要求长度选取节点之后，它的所有较短要求前缀仍在指定集合里，从而同时满足有限类型。仅有任意长节点的条件缺失了这个相容性保证。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

**练习 125.5 题解。** 设
$$
C=\{n\in\mathbb N:n\notin\operatorname{Tr}_M(a_n)\}.
$$
对每个 $n$，$C$ 在位置 $n$ 的成员真假与 $\operatorname{Tr}_M(a_n)$ 恰相反，所以两集合不相等。由于 $a_n$ 枚举了 $M$ 全部元素，$C$ 不可能属于 $\mathcal S(M)$。然而它的类型 $p_C(x)$ 的任意有限子集仅规定有限多个标准位，且无同位矛盾，由引理 125.1 在 $M$ 中存在一个标准元素同时满足这些要求，故有限可满足。如果模型内有一个元素 $a$ 实现整个类型，它必等于某个 $a_n$，其迹又必须等于 $C$，与上述对角线差异矛盾。故没有共同见证。外部枚举 $a_n$ 一般没有可计算的真值读取程序，因此对角构造不保证 $C$ 可计算；若 $M$ 递归饱和，则 $p_C$ 必不是递归可列举类型，否则它按递归饱和定义必得到实现。

</div>

## 第一百二十六章

[返回第一百二十六章习题](126_standard_systems_relative_computability_and_type_coding.md#习题)

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

**练习 126.1 题解。** 有限记录的相容条件为
$$
G_\tau(a)=\operatorname{Bit}_3(a)\land\neg\operatorname{Bit}_7(a)
                 \land\operatorname{Bit}_3(a),
$$
其中重复查询第 $3$ 位的真假要求一致，重复出现不影响合取真值。因记录停止时输出一，生成类型公式
$$
G_\tau(a)\to\operatorname{Bit}_n(x).
$$
若真实编码参数的第 $7$ 位为一，则 $\neg\operatorname{Bit}_7(a)$ 为假，故整个 $G_\tau(a)$ 为假。蕴涵此时真而不依赖 $\operatorname{Bit}_n(x)$ 的真值，所以该不相容记录不会约束输出。它不能代表真实查询运行，因此无论它的假设输出是什么，都不会迫使实际编码在这一位置采用错误的位。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

**练习 126.2 题解。** 相对于 $A$ 的算法在输入 $n$ 计算标准整数 $2n$，查询「$2n\in A$ 吗」，按查询回答输出一或零后停止，故决定 $C$。若 $a$ 是 $A$ 的编码元素，可直接生成类型
$$
\{\operatorname{Bit}_n(x)\leftrightarrow\operatorname{Bit}_{2n}(a):
              n\in\mathbb N\}.
$$
对给定标准 $n$，$2n$ 可有效计算，两份位测试公式均机械可写，所以类型递归可列举。任一有限子集只涉及有限多个位置 $n$，对每个取右侧 $\operatorname{Bit}_{2n}(a)$ 的实际真值，并由引理 125.1 选择标准整数解释使输出各位符合要求，即同时满足这个有限子集。因此递归饱和给共同见证 $b$。每个标准位置上 $\operatorname{Bit}_n(b)$ 与 $\operatorname{Bit}_{2n}(a)$ 真值一致，故 $\operatorname{Tr}_M(b)=C$。该特例只需一条查询和直接读位，不必构造一般停止记录。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

**练习 126.3 题解。** 设编码元素分别为 $a,b$。取类型
$$
\{\operatorname{Bit}_{2n}(z)\leftrightarrow\operatorname{Bit}_n(a):n\in\mathbb N\}
\cup
\{\operatorname{Bit}_{2n+1}(z)\leftrightarrow\operatorname{Bit}_n(b):n\in\mathbb N\}.
$$
各有限子集的位要求无冲突，因为偶、奇输出位置互异，并且同一位置的真假由同一原参数位决定。因此引理 125.1 给有限可满足性，递归饱和取得共同见证 $d$，使其迹正是 $A\oplus B$。若某算法同时可以查询 $A,B$，就构造一个只查询 $A\oplus B$ 的算法：模拟原算法每一普通步，对查询 $k\in A$ 改为问 $2k\in A\oplus B$，对查询 $k\in B$ 改问 $2k+1\in A\oplus B$。两种答复与原算法一致，故确定性保证对每个输入有同样停止输出。所以 $C\le_T A\oplus B$，由定理 126.2 与已证明的连接编码，$C$ 也在迹类中。无需先判定任一原集合的外部成员关系。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

**练习 126.4 题解。** 直接取类型
$$
\{\operatorname{Bit}_n(x)\leftrightarrow(\bar n<a):n\in\mathbb N\}.
$$
由给定 $n$ 写出 $\bar n$ 及该标准位公式的操作可计算，故类型递归可列举；按模型中对应不等式的真假分配有限位模式，利用引理 125.1 获得有限可满足性。定理 126.5 遂给编码元素。若 $a=\bar k$ 为标准数，引理 113.2 及标准记号次序告诉我们 $\bar n<\bar k$ 当且仅当标准 $n<k$，故这个外部集合是 $\{0,1,\ldots,k-1\}$，$k=0$ 时为空。若 $a$ 是非标准数，所有标准元素均严格小于它（同引理 113.2），所以对全部 $n\in\mathbb N$ 不等式都真，外部真值集合即整个 $\mathbb N$。此处编码的是标准位置的外部真值列，不能用模型内一个普通量词直接遍历全部外部标准下标。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

**练习 126.5 题解。** 若真实查询运行在输入 $n$ 上永远不停止，就不存在与实际查询源 $A$ 一致的有限停止记录。否则根据引理 126.1，任何相容停止记录都将与真实运行逐步一致，并真正导致有限时间内停止，矛盾。因此每一份被枚举出的该输入的停止记录 $\tau$ 都不相容，$M\models\neg G_\tau(a)$。由此各份蕴涵 $G_\tau(a)\to L_{\epsilon_\tau,n}(x)$ 的前件都是假，对输出位 $n$ 没有约束。在一般类型构造中，其他输入 $m\ne n$ 的公式只约束相应位置 $m$，不能直接提供这一输入的停止输出。因此不能从这些记录条件推出真实输入 $n$ 上唯一的成员位。定理 126.2 需要算法相对于给定查询源对每个输入都停止，以保证真正的停止记录至少出现一次。

</div>

## 第一百二十七章

[返回第一百二十七章习题](127_back_and_forth_classification_of_countable_saturated_arithmetic.md#习题)

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

**练习 127.1 题解。** 用初等匹配定义分别考察原子等式 $y_1=y_3$ 与其否定式 $y_2\ne y_1$。在左元组中前一公式真，后一也真，因此右元组必须满足 $b_1=b_3$ 且 $b_2\ne b_1$。同样对任意一对坐标 $i,j$，有 $a_i=a_j$ 当且仅当 $b_i=b_j$。所以若用规则 $f(a_i)=b_i$ 定义部分映射，当一个左元素在元组中重复出现时，右侧指定值相同，规则是良定义的；若两个不同左元素对应同一右元素，又会违反等式模式反向一致性，因此它单射。值域取为所出现的右元素集合，便自动满射到该有限集合，成为有限部分双射。这不要求原始元组完全没有重复项。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

**练习 127.2 题解。** 已知左侧在 $(u,\bar a)$ 的对应真值分别为真、假、真，取
$$
\Theta(x,\bar y)=
  \varphi_{n_1}(x,\bar y)\land\neg\varphi_{n_2}(x,\bar y)
       \land\varphi_{n_3}(x,\bar y).
$$
显然 $M\models\Theta(u,\bar a)$，推出 $M\models\exists x\,\Theta(x,\bar a)$。后一公式只有旧参数变量组 $\bar y$ 自由，因 $\bar a,\bar b$ 是完整初等匹配，$N\models\exists x\,\Theta(x,\bar b)$。取右模型见证 $v_0$。右模型的编码元素 $c$ 的三个相应标准位也是一、零、一，因此在 $v_0$ 上三个双条件
$\varphi_{n_j}(x,\bar b)\leftrightarrow\operatorname{Bit}_{n_j}(c)$ 均成立。这份有限要求得到同一右侧见证，而不是为三条公式各自独立找不同的见证。任取有限子集都能如此处理，才能使用递归饱和得到满足全部双条件的共同元素。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

**练习 127.3 题解。** 延伸后的元组 $(u,\bar a)$ 与 $(v,\bar b)$ 具有相同完整公式类型，特别对于每个旧坐标 $i$，公式 $x\ne y_i$ 的真值一致。若 $u\ne a_i$，左模型在该公式下真，故右模型也真，即 $v\ne b_i$。如果对所有 $i$ 都有此不等式，新元素便未在对应值域中出现。若相反 $u=a_j$，取公式 $x=y_j$，左模型真，故右模型也真，得到 $v=b_j$。如果 $u$ 恰与多个旧坐标相等，它们的右像按练习 127.1 也相等，所以仍唯一确定。这个事实保证来回构造时每个新元素真正增加部分双射，而已出现的元素不会被重新赋予不一致的新像。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

**练习 127.4 题解。** 任取 $u,v\in M$，记 $w=u+^M v$ 为模型 $M$ 中的实际和。因为最终映射的定义域为全部 $M$，每个 $u,v,w$ 都在某个有限匹配阶段被加入。取三个阶段编号的最大值 $k$，由匹配的增长性，$u,v,w$ 同时位于 $f_k$ 的定义域内，并有其右像 $f(u),f(v),f(w)$。在 $M$ 中原子公式 $y_1+y_2=y_3$ 对 $(u,v,w)$ 真；第 $k$ 阶段是初等匹配，因此该公式在 $N$ 的对应元组也真。这给出
$$
f(u)+^N f(v)=f(w)=f(u+^M v).
$$
如果阶段中只有 $u,v$，却还没有指定 $w$ 的像，就不能使用三个坐标的原子等式去约束右侧已经规定的 $f(w)$。因此共同阶段必须同时含输入和实际运算结果。任何有限元数函数都可用相同论证证明保持。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

**练习 127.5 题解。** 单元素元组 $(a),(b)$ 的完整无参数一元类型相同，意味着对任何自由变量仅在 $x$ 内的一阶公式 $\varphi(x)$，都有 $M\models\varphi(a)$ 当且仅当 $M\models\varphi(b)$。所以它们是同一可数递归饱和模型内的有限初等匹配。推论 127.3 以此作为起始匹配，进行来回构造，即得自同构 $f:M\to M$，且 $f(a)=b$。若 $a$ 由无参数公式 $\psi(x)$ 唯一界定，则 $M\models\exists!x\,\psi(x)$，且 $M\models\psi(a)$。由于 $b$ 的完整类型相同，亦有 $M\models\psi(b)$，唯一性推出 $a=b$。也可从自同构保持 $\psi$ 的真值及唯一性得同一结论。对有限参数版本，推论 127.4 还表明不在相应定义闭包中的元素能被某个固定参数的自同构移动，但此方向需要完整类型的递归饱和实现，不能仅凭一个公式不具有唯一见证。

</div>

## 第一百二十八章

[返回第一百二十八章习题](128_beta_sequence_codes_and_sigma_one_computation.md#习题)

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

**练习 128.1 题解。** 对 $m=3,c=6$，三个模数为 $d_0=7,d_1=13,d_2=19$。这三个不同的质数两两互素（也可对各对用 Euclid 算法）。所需同余为 $b\equiv2\pmod7$、$b\equiv1\pmod{13}$、$b\equiv4\pmod{19}$。前两条从 $b=2+7k$ 出发，得到 $7k\equiv12\pmod{13}$。因为 $7\cdot2\equiv1\pmod{13}$，故 $k\equiv11\pmod{13}$，写 $k=11+13t$，得到 $b=79+91t$。第三条给 $3+15t\equiv4\pmod{19}$，即 $15t\equiv1\pmod{19}$；$15\cdot14=210\equiv1\pmod{19}$，取 $t=14$，得 $b=1353$。检查 $1353=7\cdot193+2=13\cdot104+1=19\cdot71+4$，三个余数分别满足各自的界，所以 $\beta(1353,6,i,a_i)$ 对 $i=0,1,2$ 成立。再加任意非负倍数 $7\cdot13\cdot19$ 仍满足这些余数条件，因此编码不唯一。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

**练习 128.2 题解。** 因 $i,c$ 非负，模数 $d=1+(i+1)c$ 至少为一。真实商余满足 $b=q d+r$，其中 $q,r$ 都非负且 $r<d$。由 $qd\ge q$ 与 $r\ge0$，得 $b=qd+r\ge q$；由 $qd\ge0$，也得 $b\ge r$。所以真实商满足 $q\le b$，使用有界量词 $\exists q\le b$ 不会删掉合法商。真实余数则同时满足 $r<d$ 与 $r\le b$。相反任何满足公式内等式和 $r<d$ 的商余都与标准带余除法的唯一商余相同。特别若 $c=0$，则 $d=1$，余数唯一为零，商 $q=b$，仍在所给弱界内。这就是能在有限计算检查公式中使用编码数 $b_j$ 来约束解码坐标的理由。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

**练习 128.3 题解。** 初始配置是状态 $0$、寄存器值 $2$；执行唯一加一指令后配置为状态 $1$、寄存器值 $3$，停止并输出 $3$。转移步数 $t=1$，两份配置的状态列为 $(0,1)$、寄存器列为 $(2,3)$。给状态列取 $c_0=2,b_0=6$，位置零的模数 $1+c_0=3$，余数 $6\bmod3=0$；位置一的模数 $1+2c_0=5$，余数 $6\bmod5=1$。给寄存器列取 $c_1=4,b_1=12$，位置零模数为 $5$，余数 $12\bmod5=2$；位置一模数为 $9$，余数 $12\bmod9=3$。于是两列的 $\beta$ 解码确实分别为这些值，初始检查在位置零得到输入 $2$，相邻检查只需对 $i=0<1$ 验证加一和目标状态，最终位置一致地得到停止与输出 $3$。这两对编码数连同 $t=1$ 是运行公式的一组具体见证。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

**练习 128.4 题解。** 各份相邻检查使用的是已经在运行公式外层固定的同一组 $(b_j,c_j)$。对任一列 $j$ 及固定位置 $i$，$\beta(b_j,c_j,i,r)$ 表示一个正模数下的唯一余数，所以在第 $(i-1)$ 步检查中用作下一配置的第 $j$ 个坐标，和第 $i$ 步检查中用作当前配置的第 $j$ 个坐标，尽管绑定变量名或存在见证选择形式不同，数值却必然相同。对所有坐标应用该唯一性，给整个配置相同。若解码关系可能在同一位置产生不同坐标值，则前一个局部检查可以选择其中一个值作为输出，后一个局部检查却选择另一个值作为输入；每个局部转移都合法，拼接后却不一定是一份从共同初始状态连续演化的合法运行。故单值解码保证了由局部检查还原全局运行的关键相容性。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

**练习 128.5 题解。** 定理 128.2 对任意固定程序给出的 $\operatorname{Run}_P(\bar x,y)$ 恰表示有一份真实有限停止记录且输出 $y$，这一点不要求程序对每个输入停止。故 $\operatorname{Run}_P(\bar x,1)$ 仍表示它停止的输入集合，并且是一块存在公式。按题设程序从不停止并输出零，所以 $\operatorname{Run}_P(\bar x,0)$ 在全部标准输入为假，其否定反而在全部标准输入为真。对一个永远运行的输入，$\operatorname{Run}_P(\bar x,1)$ 为假，但 $\neg\operatorname{Run}_P(\bar x,0)$ 为真，二者不等价。只有当已知程序总停止且输出恰为零或一，排除停止输出零才等价于实际停止输出一，故推论 128.3 中通过否定另一输出关系取得全称表示的论证依赖这一总性。

</div>

## 第一百二十九章

[返回第一百二十九章习题](129_universal_arithmetic_hierarchy_predicates_and_strictness.md#习题)

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

**练习 129.1 题解。** 给第一块 $(u,v)$ 使用编码对 $(b_1,c_1)$，给第二块 $w$ 使用编码对 $(b_2,c_2)$。用正文中由唯一余数关系定义的函数记法，标准语义表达为
$$
\exists b_1\,\exists c_1\,\forall b_2\,\forall c_2\,
  \theta\!\left(x,\beta(b_1,c_1,0),\beta(b_1,c_1,1),
                           \beta(b_2,c_2,0)\right).
$$
此处 $\beta$ 是关系的唯一值缩写而不是原语言的新函数，下一步可用统一可判定矩阵关系真实表示。任给一组原存在见证 $(u,v)$，定理 128.1 给其某个编码对；任意第二块编码对都解出一个标准 $w$，故原全称条件保证统一式成立。反向，从第一块编码对解出 $u,v$，对任意标准 $w$ 都有至少一个编码对解出它，统一式的全称条件便保证 $\theta(x,u,v,w)$。一个 $w$ 被许多编码对表示只是重复测试相同矩阵，不会改变真假。因此两种量化方式等价。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

**练习 129.2 题解。** 当 $n=3$，交替次序为 $\exists,\forall,\exists$，最内块为存在。因此应选 $R_3\equiv\exists\bar w\,\rho$ 的表示（有界矩阵 $\rho$）。把新鲜的 $\bar w$ 放入已有的第三个存在块，得到仍然是 $\exists,\forall,\exists$ 三个交替块。当 $n=4$，次序为 $\exists,\forall,\exists,\forall$，应选择 $R_4\equiv\forall\bar w\,\rho$ 的表示，把这组全称变量并到第四块，仍为四个交替块。若在后者中改用存在表示，就会出现 $\exists,\forall,\exists,\forall,\exists$ 的五个块，不再保证谓词处于所需四块层级。在两个情形中，新增变量需改名以免与先前的公式代码、输入或编码数变量发生捕获。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

**练习 129.3 题解。** 因固定 $n$ 的合法公式编码集合 $E_n$ 可由有限语法树检查判定，所以对不合法代码，$R_n$ 的定义就是假，判定程序能够直接停止输出假，不需要尝试计算一个根本不存在的矩阵。对合法代码，先解码固定有限的量词块变量值；求值有界全称 $\forall z<t\,\eta(z,\bar a)$ 时，根据当前标准输入赋值计算界项 $t$ 的标准自然数值，然后只枚举 $0,\ldots,t-1$ 上的子公式。每个子公式的求值递归进入严格较小语法树，归纳保证每次子调用都终止。有限多个结束的调用之后取全称真值，所以程序总能停止。这个过程可能枚举一个数值极大但符号表示不长的界，以及重复计算复杂子式；有限的终止性没有给运行时间相对于输入长度的任何多项式上界。因此不能由引理 129.1 断言多项式时间判定。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

**练习 129.4 题解。** 假定合法 $\Sigma^{\mathrm{p}}_n$ 公式 $\varphi(x)$ 的代码为 $e$，且它定义 $D_n$。根据 $D_n$ 定义，对每个标准 $k$，有
$$
\mathbb N\models\varphi(\bar k)
\quad\Longleftrightarrow\quad
\mathbb N\models\neg U_n(\bar k,\bar k).
$$
根据统一谓词的含义，又有
$$
\mathbb N\models\varphi(\bar k)
\quad\Longleftrightarrow\quad
\mathbb N\models U_n(\bar e,\bar k).
$$
令 $k=e$，合并两条等价，得到在标准结构中 $U_n(\bar e,\bar e)$ 当且仅当它自身的否定，即一个经典真值必须同时满足 $p\leftrightarrow\neg p$，不可能。故反设错误，$D_n$ 不由任何同层存在型公式定义。这里 $e$ 是外部自然数公式编号，$\bar e$ 才是放进算术式的标准数码项；对角化只在标准语义中论证，并未声称 PA 自身能证明任意真句的相应反射原则。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

**练习 129.5 题解。** 已知 $D_n$ 可由 $\Pi^{\mathrm{p}}_n$ 公式 $\psi(x)=\forall\bar u_1\,\exists\bar u_2\cdots Q_n\bar u_n\,\theta$ 定义。取一个新鲜变量 $z$，它不在 $\psi$ 中自由出现，改写为 $\exists z\,\psi(x)$。标准自然数非空，若 $\psi(x)$ 真，则取 $z=0$ 可使新式真；反向从存在式为真立即有 $\psi(x)$ 真。因此定义集合不变。前面新添存在块后，原全称首块成为第二块，整个公式有 $n+1$ 个交替块，故 $D_n$ 属于 $\Sigma^{\mathrm{p}}_{n+1}$。按定理 129.3，$D_n$ 不属于 $\Sigma^{\mathrm{p}}_n$ 可定义集合类，所以前后类不等价。任何 $\Sigma^{\mathrm{p}}_n$ 公式又可在末尾添一个极性相反的无关量词得到 $\Sigma^{\mathrm{p}}_{n+1}$ 代表，故前类本来包含于后类，结合反例便为真包含。对偶补集给 $\Pi$ 方向的真包含。

</div>

## 第一百三十章

[返回第一百三十章习题](130_computable_preimages_and_arithmetic_level_completeness.md#习题)

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

**练习 130.1 题解。** 若 $\varphi(f(x))$ 在标准结构真，则任取 $y,\bar w$，只要 $\rho(x,y,\bar w)$ 真，由运行记录表示的正确性知程序输出为 $y$，确定性与总性使其必等于 $f(x)$；因此 $\varphi(y)$ 真，蕴涵成立。若 $\rho$ 假蕴涵自动真，故普遍全称公式成立。反向由程序总性，存在真实停止输出 $y=f(x)$ 与运行记录编码 $\bar w$，使矩阵 $\rho(x,f(x),\bar w)$ 真；取该组变量代入全称公式，得 $\varphi(f(x))$ 真。若程序在某个输入上不停止，那么没有任何 $y,\bar w$ 满足运行矩阵，所有蕴涵前件均假，整个全称式空真；但该输入不存在真正的函数值，不能将空真解释为它的输出满足目标性质。这里必须区分总函数的真实唯一输出与部分程序的没有输出情况。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

**练习 130.2 题解。** 由定义 $\langle2,3\rangle=(2+3)^2+2=25+2=27$，而 $\langle1,4\rangle=25+1=26$。二者虽然总和都为 $5$，在固定区间 $[25,30]$ 中的偏移量分别为 $2,1$，因此编码不同；在总和相同的情况下，该偏移量直接区分第一坐标。自然数 $z=2$ 确为函数值，因为 $\langle1,0\rangle=(1+0)^2+1=2$。它的总和 $s=1$，对应区间 $[1,2]$，从偏移 $2-1=1$ 得 $e=1$、$x=s-e=0$。其他总和区间与这个区间不交，故没有另一数对给出同值。配对函数虽然没有覆盖每个自然数（如 $3$ 不在上述任何区间内），但单射所需的唯一编码性质已经满足。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

**练习 130.3 题解。** 取见证 $A\le_m B$ 的总可计算函数 $f$ 和见证 $B\le_m C$ 的总可计算函数 $g$。对任意自然数 $x$，
$$
x\in A\ \Longleftrightarrow\ f(x)\in B\
\Longleftrightarrow\ g(f(x))\in C.
$$
函数复合 $g\circ f$ 仍总可计算（先计算 $f(x)$ 的有限结果，再将其作为 $g$ 的输入），故见证 $A\le_m C$。存在这种单向归约一般只给复杂度上界而非精确等价：例如若 $B$ 非空且不等于整个 $\mathbb N$，固定一个 $b\in B$ 以及一个 $b'\notin B$，任意可判定集合 $A$ 可以用总可计算函数在成员时输出 $b$、非成员时输出 $b'$ 来归约到 $B$。即使 $B$ 位于较高层，这样的 $A$ 仍可判定而在最低非平凡层。要认定精确复杂度，需要反向归约、完备性或其他严格下界，不能仅凭 $A\le_m B$、$B\le_m C$ 推出三者最小层相同。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

**练习 130.4 题解。** 设 $A=\{x:\mathbb N\models\varphi(\bar x)\}$，其中 $\varphi$ 是代码为 $e$ 的合法第 $n$ 层存在型公式。固定 $e$，令 $f(x)=\langle e,x\rangle=(e+x)^2+e$。它由单纯加乘整数运算组成，故总可计算。对任意 $x$，
$$
\begin{aligned}
x\in A&\Longleftrightarrow\mathbb N\models\varphi(\bar x)\\
&\Longleftrightarrow \mathbb N\models U_n(\bar e,\bar x)\\
&\Longleftrightarrow \langle e,x\rangle\in K_n\\
&\Longleftrightarrow f(x)\in K_n.
\end{aligned}
$$
第二步用统一谓词的标准真值性质，第三步用 $K_n$ 定义及配对单射。归约函数计算的只是「将固定公式代码和输入打包」的整数编码，未尝试判断 $\varphi(\bar x)$ 真值。当前模型中复杂的量词求值责任由目标集合 $K_n$ 的成员问题承担。这就是归约完备性强于直接存在一个编码算法的关键所在。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

**练习 130.5 题解。** 反设 $K_n$ 在 $\Pi^{\mathrm{p}}_n$ 中可定义。给任意 $\Sigma^{\mathrm{p}}_n$ 定义集合 $A$，定理 130.2 给一个总可计算归约 $f$ 使 $A=f^{-1}(K_n)$。定理 130.1 的全称层可计算预像闭包说明 $A$ 也可由 $\Pi^{\mathrm{p}}_n$ 公式定义。因此每个该层存在型集合都在对偶全称层。可取第129章证明严格区别时的 $\mathbb N\setminus D_n$：它由 $U_n(x,x)$ 之类存在型公式定义，却不可由同层全称型公式定义。上一步给它全称型定义，矛盾。所以 $K_n$ 不在对偶层。此论证不需要猜测 $K_n$ 的具体某个难实例，而是把同层所有集合的完备归约性质与一个已证严格性反例结合起来。

</div>

## 第一百三十一章

[返回第一百三十一章习题](131_sigma_one_completeness_and_nonarithmetical_truth.md#习题)

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

**练习 131.1 题解。** 先使用 PA 中的零最小和离散序公理。$x<\bar1=S0$ 当且仅当 $x\le0$，而后者因零最小等价于 $x=0$。再用 $x<\bar2$ 当且仅当 $x\le\bar1$ 即 $x<\bar1\lor x=\bar1$，得到 $x<\bar2\leftrightarrow(x=\bar0\lor x=\bar1)$。同样展开 $x<\bar3\leftrightarrow(x<\bar2\lor x=\bar2)$，得
$$
x<\bar3\leftrightarrow(x=\bar0\lor x=\bar1\lor x=\bar2).
$$
任取一个变量 $x$ 并假设 $x<\bar3$，由该式有三支。在第一支用等号 $x=\bar0$ 将已证的 $\psi(\bar0)$ 代换为 $\psi(x)$；其余两支分别用对应 $\psi(\bar1),\psi(\bar2)$。通过有限析取的分类消去得 $\psi(x)$，撤销假设并作全称推广，即取得 $\forall x<\bar3\,\psi(x)$。这只是三点范围的有限证明，不等于无界全称公式已经成立。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

**练习 131.2 题解。** 例如取标准自然数见证 $u=2,v=3$，满足 $2+3=5$ 及 $2<3$。PA 的加法递推公理通过外部有限次展开给出 $\bar2+\bar3=\bar5$ 的证明；固定标准数码的序不等式 $\bar2<\bar3$ 同样有证明。用合取引入得
$$
\mathrm{PA}\vdash\bar2+\bar3=\bar5\land\bar2<\bar3.
$$
对其中的 $\bar3$ 作存在引入得到 $\exists v\,(\bar2+v=\bar5\land\bar2<v)$，再对 $\bar2$ 作存在引入即得原句。整个过程只验证一对真实见证，无需搜索或穷举其它 $u,v$；定理 131.3 的实质正是给定实际标准存在见证后，将真实有界矩阵变成有限算术证明。若这一公式的存在见证尚未知，构造证明的外部算法当然还需要先获得它；定理本身没有宣称任意假存在句也能通过有限见证搜索判断为假。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

**练习 131.3 题解。** 若 $A=\{y:\exists\bar x\,\theta(\bar x,y)\}$ 其中 $\theta$ 有界，可按自然数总和或某种有效编组枚举全部标准元组 $(y,\bar x)$。对每个元组，有界矩阵的真值由固定标准输入的递归语法求值程序有限地判定。当发现 $\theta(\bar x,y)$ 真时输出 $y$（允许重复输出，或用有限列表避免重复）。若 $y\in A$，必有一组实际标准见证，其对应元组会在有限阶段被枚举并检验，所以 $y$ 最终输出；若 $y\notin A$，任何元组都不会使其被错误输出。这就得到递归枚举。若先固定一个输入，寻找见证的程序可能永不停止，因此不能简单地按输入顺序先等待每个输入的搜索结束再处理下一个；交织枚举所有候选元组避免被一个无见证输入永久阻塞。该枚举只需要对具体有界矩阵判定真假，不需要判定无界存在量词本身的真假。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

**练习 131.4 题解。** 假设标准真理集由某 $\Pi^{\mathrm{p}}_3$ 公式定义。由第129章同层严格性，取一个 $\Sigma^{\mathrm{p}}_3$ 可定义但不 $\Pi^{\mathrm{p}}_3$ 可定义的集合 $A$（例如 $D_3$ 的补集）。选其算术定义公式 $\varphi(x)$，对输入 $k$ 构造闭句 $\varphi(\bar k)$ 的代码 $f(k)$，该代换操作总可计算。于是 $k\in A$ 当且仅当 $f(k)\in\operatorname{Truth}$。由定理 130.1 的全称层预像闭包，在真实的 $\Pi^{\mathrm{p}}_3$ 定义假设下，$A=f^{-1}(\operatorname{Truth})$ 也可由 $\Pi^{\mathrm{p}}_3$ 定义，与 $A$ 的选择矛盾。故真理集不能在该全称层定义。此证明保持原假设的极性，不需先添加无关存在量词提升到第4层；严格性提供了适合第3层对偶方向的反例。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

**练习 131.5 题解。** 理论 $T$ 真实意味着公理在标准自然数中真，通常经典推理规则可靠，于是其全部算术定理都是真算术句子。若每个标准真句又都是 $T$ 的定理，两者就恰好一致。但 $T$ 的公理递归可枚举，故可通过有限证明以及公理出现的有限枚举记录枚举其全部定理代码；那么 $\operatorname{Truth}$ 将递归可枚举，违背推论 131.5。因此存在至少一个标准真句不是 $T$ 的定理。即使再加入更多标准真公理，只要扩展理论的全部公理仍递归可枚举且真实，推理可靠性及定理可枚举性仍然成立，完全相同的反证给出某个未可证的标准真句。旧见证可能在新理论内变得可证，不代表最终没有新见证；每次结论保证至少存在一个适合该理论的未可证真句，而不声称某一固定句子对所有真实递归可枚举理论均不可证。

</div>

## 第一百三十二章

[返回第一百三十二章习题](132_finite_consistency_progressions_and_effective_limits.md#习题)

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

**练习 132.1 题解。** 逐次依照定义，$T_1=T_0+\operatorname{Con}(T_0)$；$T_2=T_0+\operatorname{Con}(T_0)+\operatorname{Con}(T_1)$；$T_3=T_0+\operatorname{Con}(T_0)+\operatorname{Con}(T_1)+\operatorname{Con}(T_2)$。每个一致性句子都使用相应阶段的证明谓词，特别是 $\operatorname{Con}(T_2)$ 不等同于原始理论的一致性断言。$T_3$ 以 $\operatorname{Con}(T_2)$ 为新增公理，所以它在 $T_3$ 可证。由第132章定理 132.1，$T_2$ 一致、可枚举且包含 PA，故第45章第二不完备定理给 $T_2\nvdash\operatorname{Con}(T_2)$。因此这是所求具体见证，证明两阶段定理集合真包含。旧的 $\operatorname{Con}(T_0)$ 和 $\operatorname{Con}(T_1)$ 在 $T_2$ 已是公理，不能拿它们见证 $T_2$ 到 $T_3$ 的严格增长。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

**练习 132.2 题解。** 一致性句子 $\operatorname{Con}(T_2)$ 在 $T_3$ 加入，$\operatorname{Con}(T_5)$ 在 $T_6$ 加入。由于各阶段公理单调增长，$T_6$ 包含 $T_0$ 的全部公理、$T_3$ 的全部公理，尤其包含这两条一致性公理。因此给定的有限证明全部前提在 $T_6$ 中合法，把同一证明看成 $T_6$ 的证明即可。至此只得到一个可证阶段的上界，不能断言所证句子在 $T_5$ 必不可证：这份已有证明虽然用了在 $T_6$ 加入的新公理，但可能存在另一份不使用这些额外公理、只用 $T_5$ 或甚至 $T_0$ 的证明。例如原句可能本来是一个逻辑重言式，而给定证明冗余地引用了一致性断言。要建立最早可证阶段的下界，需要另行证明目标在较弱理论不可证。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

**练习 132.3 题解。** 一族集合可以分别可枚举，但若没有可计算地从族编号 $k$ 得到其枚举程序的办法，无法据编号交织运行这些枚举；这种无统一来源的无穷并不一定可枚举。例如对任意外部不可递归枚举集合 $A$，对每个标准 $n$ 令集合 $E_n$ 为 $\{n\}$（若 $n\in A$）或空集（若 $n\notin A$）。每个 $E_n$ 单独是有限可枚举集合，但它们之并是 $A$，不递归可枚举。正文采用统一证明编码：每个 $T_k$ 由 $T_0$ 的固定枚举程序及有限新增公理列表描述，从该有限列表可有效地产生标准证明检查器与一致性句子代码。因此从空列表反复执行这一操作，可有效生成新增公理序列。把它与 $T_0$ 原枚举交织，得到 $T_\omega$ 的统一有效公理枚举。这一步恰补足了不能从逐个枚举性直接推出无穷并可枚举性的漏洞。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

**练习 132.4 题解。** 第132章定理 132.3 保证 $T_\omega$ 一致、可枚举且包含 PA；对其标准证明谓词应用第45章第二不完备定理，直接得到 $T_\omega\nvdash\operatorname{Con}(T_\omega)$，所以反设矛盾。若另外按反设取一份实际有限证明，有限证明定位性质给某个 $k$ 使 $T_k\vdash\operatorname{Con}(T_\omega)$。这种假想情形既会给 $T_\omega$ 内的证明，故仍与第二不完备定理冲突；它还说明不可能靠一份真正有限证明只在并理论中存在、却没有任何阶段容纳它来逃避限制。注意同一句 $\operatorname{Con}(T_\omega)$ 放在有限阶段的推导中，仍是关于 $T_\omega$ 的证明谓词的公式，并没有自动换成 $\operatorname{Con}(T_k)$。有限阶段可以证明某些关于更大系统的公式，公理归属不会改变公式中的谓词编码。两种一致性断言的具体关系需要另外证明，不能由这项定位机制把它们当作同一个句子。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

**练习 132.5 题解。** $S$ 一致意味着从其公理不能实际有限推导矛盾。虽然标准模型中 $\operatorname{Con}(S)$ 因此为真，但普通一致性不要求每份 $S$ 定理在标准模型中真；故 $S$ 可以包含或证明一条标准假句 $\neg\operatorname{Con}(S)$，而不立即产生形式矛盾。在所用的兼容证明编码下，PA 证明 $\operatorname{Prov}_{\mathrm{PA}}(\ulcorner\bot\urcorner)\to\operatorname{Prov}_S(\ulcorner\bot\urcorner)$，$S$ 的公理 $\neg\operatorname{Con}(\mathrm{PA})$ 给前件，故 $S\vdash\neg\operatorname{Con}(S)$。然而由命题 132.5，$S$ 本来不一致的反设已会违反 PA 第二不完备定理，所以这份反面断言并非形式矛盾。若再加入新公理 $\operatorname{Con}(S)$，扩张中就同时证明此句及其否定，由经典逻辑推出 $\bot$，于是 $S+\operatorname{Con}(S)$ 不一致。这正区分添加标准真公理与在任意仅一致的理论中保持一致性。

</div>

## 第一百三十三章

[返回第一百三十三章习题](133_local_uniform_reflection_and_omega_inconsistency.md#习题)

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

**练习 133.1 题解。** 对固定句子 $A$，若 $T$ 不证明 $A$，按标准证明谓词的意义 $\operatorname{Prov}_T(\ulcorner A\urcorner)$ 在标准模型为假。所以即使 $A$ 的标准真值为假，局部反射蕴涵 $\operatorname{Prov}_T(\ulcorner A\urcorner)\to A$ 仍因假前件而为真。若 $A$ 标准为假且 $T$ 证明它，那么存在实际有限证明，前件在标准模型为真，而后件为假，因此局部反射公式为假。这两种情况精确展示定理 133.1：标准模型满足单个局部反射公式，等价于该句不是理论的错误定理。标准真值不能与理论是否能够证明这份反射实例相混淆；后一问题还受第45章 Löb 定理约束。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

**练习 133.2 题解。** 取 $\bot$ 为 $0=1$，其局部反射实例是 $\operatorname{Prov}_T(\ulcorner\bot\urcorner)\to\bot$。PA 证明 $\neg\bot$，所以经典命题逻辑给该蕴涵等价于 $\neg\operatorname{Prov}_T(\ulcorner\bot\urcorner)$，即 $\operatorname{Con}(T)$。从前者与 $\neg\bot$ 取逆否可推出否定的可证性断言；反向如果 $\neg\operatorname{Prov}_T(\ulcorner\bot\urcorner)$，诠释蕴涵前件为假即可推出反射式。故包含 PA 的新理论在加入全部局部反射后能够证明 $\operatorname{Con}(T)$。原理论若标准可靠，则一致且所有反射实例标准真，所以扩张保持标准可靠；由第二不完备定理，原 $T$ 不能证明自己的这条一致性句。因为原定理全部保留，且有这条明确的新增可证句，扩张是真增强的，而不是仅作了句法变换。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

**练习 133.3 题解。** 设统一实例 $\forall x\,(B_\varphi(x)\to\varphi(x))$ 已在外层理论（包含 PA）中证明。对 $x=\bar4$ 作全称实例化得到 $B_\varphi(\bar4)\to\varphi(\bar4)$。固定代码 $s_\varphi(4)=\#\varphi(\bar4)$，第44章的函数图标准实例验证给 PA 证明
$$
D_\varphi^{\mathrm{sub}}(\bar4,z)\leftrightarrow
z=\overline{s_\varphi(4)}.
$$
将其代入 $B_\varphi(\bar4)$ 的存在式，然后以等号代换消去存在变量，得到它等价于 $\operatorname{Prov}_T(\ulcorner\varphi(\bar4)\urcorner)$。因此取代统一式实例的前件，得对应局部反射公式。这里不仅知道外部代换算法有值，还要在理论内部有该固定标准输入的表示验证，才可作公式等价替换。反向从每个外部标准数码的局部证明到一个统一无界全称句，不是通常有限一阶演算中的有限推理步骤；它可能需要额外的归纳、统一反射原理或 $\omega$ 式规则，不能仅逆转全称实例化就得到。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

**练习 133.4 题解。** 取有界公式
$$
\psi(t)=\exists u\le t\,\exists v\le t\,\theta(u,v).
$$
由 $T\vdash\exists u\exists v\,\theta(u,v)$，可以在存在消去的临时分支取见证 $u,v$。令 $t=u+v$，PA 的自然数加法与序相容性给 $u\le t,v\le t$；因此原见证也使 $\psi(t)$ 真，存在引入与消去得到 $T\vdash\exists t\,\psi(t)$。另一方面原句在标准模型为假，所以没有任何标准 $u,v$ 满足矩阵。对每个外部自然数 $n$，有界句 $\psi(\bar n)$ 标准假。第131章定理 131.2 给 PA 的有限反证 $\neg\psi(\bar n)$，因此 $T$ 也证明这些逐个反例。两项结合恰是定义 133.4：同一个单自由变量公式的存在句可证，而每个标准数码实例的否定可证。所以 $T$ 不是 $\omega$ 一致的。两元见证通过共同数值界编码成单个参数，不需证明任意多层公式的编码闭包。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

**练习 133.5 题解。** 第一，$S$ 一致：若 $S$ 推出矛盾，演绎定理和经典逻辑会使 PA 证明 $\operatorname{Con}(\mathrm{PA})$，违反假设一致的 PA 的第二不完备定理。第二，$S$ 不是 $\omega$ 一致：$\neg\operatorname{Con}(\mathrm{PA})$ 作为公理给存在某矛盾证明码的句子；但 PA 一致意味着每个标准自然数 $n$ 都不是实际矛盾证明码，由标准实例验证，PA 和 $S$ 证明每份 $\neg\operatorname{Prf}_{\mathrm{PA}}(\bar n,\ulcorner\bot\urcorner)$。第三，$S$ 不是标准 $\Sigma_1$ 可靠的：上述公理是已判断标准为假的 $\Sigma_1$ 可证性断言（用选定标准证明谓词），而 $S$ 它自己能证明。第四，在兼容证明编码下，PA 可验证从 PA 证明到 $S$ 证明的包含转换，故 $S$ 由 $\neg\operatorname{Con}(\mathrm{PA})$ 推出 $\neg\operatorname{Con}(S)$。其局部反射模式中关于 $\bot$ 的实例在 PA 内等价于 $\operatorname{Con}(S)$，加入以后可同时证明一致性及其否定，故 $S+\operatorname{Rfn}(S)$ 不一致。这个例子清晰表明普通一致性不是标准可靠性。

</div>

## 第一百三十四章

[返回第一百三十四章习题](134_definitional_extensions_and_elimination_of_new_symbols.md#习题)

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

**练习 134.1 题解。** 对任意原算术模型 $M$，令 $E^M=\{a\in M:M\models \exists k\,(a=k+k)\}$。按此解释，新增的全称定义 $\forall x(E(x)\leftrightarrow\exists k\,(x=k+k))$ 在每个输入上成立。任何满足该定义的扩充，对于任意元素 $a$，$E(a)$ 的真值都被原语言的存在式完全决定，故其谓词解释只能为这个集合，唯一性成立。因为所有原理论的模型都可如此扩充，引理 134.1 适用：若定义扩张证明了只含原算术符号的句子 $A$，它在每个扩充模型中真，因而在每个原模型中也真，利用一阶完备性得原理论已经能证明 $A$。新谓词提供一个简洁称谓，并不扩大旧语言的定理集合。这里不需要证明每个输入的偶性见证唯一；谓词定义只指定存在式的真值。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

**练习 134.2 题解。** PA 证明 $0+x=x$，故任意 $x$ 均有见证 $y=0$。若 $y+x=x$，利用 PA 的加法交换律可写成 $x+y=x$，再与 $x+0=x$ 比较。PA 证明加法消去律，故 $y=0$；也可由若 $y>0$ 则 $x+y>x$（由后继与加法的序相容性）推出不可能。因此 PA 证明 $\forall x\,\exists!y(y+x=x)$，满足定理 134.3 的存在唯一条件。任一 PA 模型内新增函数必须对每个参数 $x$ 返回零，即为常值零函数；反向这个解释显然满足双向图定义。函数解释唯一且原模型都可扩充，因此是合法函数定义扩张并保持 PA 的旧语言定理集合。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

**练习 134.3 题解。** 假设 $a,b,c,z$ 为相应原项或自由变量，取新鲜中间变量 $u,v_a,v_b,v_c$。完整的递归值图之一是
$$
\exists u\,\exists v_c\left(
   \exists v_a\,\exists v_b\,(v_a=a\land v_b=b\land
       u=v_a+v_b+1)
   \land v_c=c\land z=u+v_c+1\right).
$$
其中第一层内存在式表示 $f(a,b)$ 的值恰为 $u$，随后原来的 $c$ 值为 $v_c$，外层新增函数的图定义给 $z=u+v_c+1$。消去那些仅用等式确定的新变量后，也可写成简洁公式
$$
\exists u\,(u=a+b+1\land z=u+c+1).
$$
所有中间值唯一确定，故在任意满足算术规律的模型中，输出恰为 $z=(a+b+1)+c+1=a+b+c+2$（等号的最后一步使用加法结合律等规律）。该消去是把新函数图合成到公式里，而不是将关系式 $\delta$ 直接当作项替换。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

**练习 134.4 题解。** $z$ 是外部自由变量，$x,y$ 是原公式的绑定变量。给 $f(x,y)$ 的输出使用新鲜变量 $u$（不同于 $x,y,z$），其值图可简化为 $u=x+y+1$。因此把原子式 $f(x,y)=z$ 替换为 $\exists u\,(u=x+y+1\land u=z)$，整个翻译式为
$$
\forall x\,\exists y\,\exists u\,
         (u=x+y+1\land u=z).
$$
等价地可直接写成 $\forall x\,\exists y\,(x+y+1=z)$。在定义扩充 $M'$ 中，固定任一 $x,y,z$ 的赋值，$f(x,y)$ 的解释由其唯一图定义必等于 $x+y+1$；于是原等式成立当且仅当原模型 $M$ 内存在唯一对应的 $u$ 同时满足两项等式。对各个 $x,y$ 的赋值此等价成立，且两模型论域相同，所以对 $y$ 取存在再对 $x$ 取全称仍保持真值。$z$ 保持自由，新增的 $u$ 不捕获任何原变量。这里不声称该全称式对每个 $z$ 均真，只证明消去前后等价。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

**练习 134.5 题解。** PA 证明对每个元素 $x$ 有 $x<x+1$。若加入常量 $c$ 并要求 $c+1<c$，就在该常量处同时得到 $c<c+1$ 与 $c+1<c$，由严格序的不相容性推出矛盾；例如标准自然数这个 PA 模型便没有任何满足新约束的扩充。在 PA 一致的情况下该扩张能证明矛盾句而 PA 不能，故不保守，也不是满足存在唯一条件的合法显式定义。另一个新增常量约束为 $c<\bar2$。任一 PA 模型都可选择 $c=0$ 或 $c=1$，两种标准记号解释彼此不同且都满足新约束。故扩充一般不唯一，却对每个旧模型至少有一个扩充。由引理 134.1，这个添加仍对旧语言保守。唯一性是显式定义的更强性质，不是模型扩充保守性的必要条件。

</div>

## 第一百三十五章

[返回第一百三十五章习题](135_skolemization_equisatisfiability_and_conservative_witness_extensions.md#习题)

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

**练习 135.1 题解。** Skolem 见证公理为
$$
\forall y\,((\exists x\,y<x)\to y<f(y)).
$$
在标准自然数中每个 $y$ 后面都有严格更大的 $y+1$，所以可以把 $f$ 解释为后继函数 $f(y)=y+1$，它满足全部参数下的见证公理。也可以用 $f(y)=y+2$ 等其他选择，公理并不要求最小见证。若试图加强为 $\forall y\forall x(f(y)=x\leftrightarrow y<x)$，则在参数 $y=0$ 时，$x=1$ 和 $x=2$ 都满足 $y<x$，双向定义会迫使 $f(0)=1$ 及 $f(0)=2$，矛盾。Skolem 函数只从非空见证集合选一个值，而不应要求其函数图与一个多值关系完全一致。存在全函数的选择能力和关系多值性可以共存，完整关系作为函数图却必须单值。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

**练习 135.2 题解。** 句首的存在量词 $\exists u$ 前没有全称变量，故引入新常量 $c$，用它替换 $u$。存在变量 $v$ 前的全称变量只有 $x$，因此用一元函数 $f(x)$。最后的存在变量 $w$ 前有全称变量 $x,y$，用二元函数 $g(x,y)$。尽管选择 $v$ 时可知道先前常量 $c$，选择 $w$ 时可知道 $c$ 与 $f(x)$，这两个值已经由此前选择和全称输入确定，无需把它们增添为尚待量化的变量参数。移除三个存在量词并保留全称顺序，得到
$$
\forall x\,\forall y\,R(c,x,f(x),y,g(x,y)).
$$
这里 $c,f,g$ 必为新符号且相互不同。特别 $f$ 不能依赖尚未出现的 $y$，否则会让原前束中先于 $y$ 的存在选择利用未来的全称输入，可能改变可满足性。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

**练习 135.3 题解。** 若结构至少有两个不同元素 $a,b$，假设 $\exists y\,\forall x\,(y=x)$ 成立，取其见证 $d$。对全称量词分别取 $x=a$ 与 $x=b$，得到 $d=a$ 且 $d=b$，由传递性 $a=b$，矛盾。因此该原句在任何至少两元素的结构中为假。然而 $\forall x\,(f(x)=x)$ 可通过将 $f$ 解释为恒等函数在同一至少两元素的结构中满足，所以该错误变换不保持相对于「至少两元素」理论的可满足性，也不满足定理 135.2 要求的对每个旧结构的扩充性质。若孤立考虑是否存在某个模型，原句和错误公式都可在单元素结构实现，但这仅是偶然，不是保证旧模型意义的合法 Skolem 化。原存在变量 $y$ 前没有全称变量，故正确的替换应为新常量 $c$，得到 $\forall x\,(c=x)$。它仅在单元素结构可满足，与原句的旧模型语义一致。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

**练习 135.4 题解。** 固定原模型 $M$ 满足所给句子。对任意 $a\in M$，全称实例化给 $\exists y\,\forall z\,\exists w\,R(a,y,z,w)$ 在 $M$ 真。选取一个 $b$ 使 $\forall z\,\exists w\,R(a,b,z,w)$ 成立，定义 $f(a)=b$；对每个 $a$ 同时作出这些选择（可用集合论选择公理），故此时不变式为对任意 $a,z$，$\exists w\,R(a,f(a),z,w)$ 成立。再任取 $a,d\in M$，从上述存在式选择一个 $e$ 使 $R(a,f(a),d,e)$ 为真，定义 $g(a,d)=e$。对全部输入对同时选取后，得到对每个 $a,d$ 都有 $R(a,f(a),d,g(a,d))$ 真，故全称实例化的反向（任取性）给 $\forall x\forall z\,R(x,f(x),z,g(x,z))$ 成立。这里 $f(a)$ 必须先于对 $z$ 的输入选择确定，且之后保持不变；若根据每个 $d$ 分别改选 $f(a)$，就不是遵循原句的存在依赖次序。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

**练习 135.5 题解。** 在含有不同常量解释 $0\ne1$ 的原模型中，两句 $\exists x\,(x=0)$ 和 $\exists y\,(y=1)$ 当然同时成立，分别以零和一为见证。它们各自的存在量词之前都没有全称量词，因此正确 Skolem 化应分别引入新常量 $c_0,c_1$，得到 $c_0=0$ 与 $c_1=1$。取相应解释即可同一扩充模型同时满足两句。如果两个独立见证误用同一个新常量 $c$，就会得到 $c=0$ 及 $c=1$，用等号传递性推出 $0=1$，与原背景的不同常量条件矛盾。于是两个原本共同可满足的句子失去共同模型。推论 135.3 特意要求不同原式的 Skolem 函数彼此互异，原因就是避免这种未经原理论授权的见证共享约束。

</div>

## 第一百三十六章

[返回第一百三十六章习题](136_definable_quotient_interpretations_and_relative_consistency.md#习题)

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

**练习 136.1 题解。** 奇偶等价的两个等价类分别是 $[0]=[2]=\{0,2\}$ 与 $[1]=[3]=\{1,3\}$，因此商恰有两个对象。如果直接用原序 $u<v$ 定义商关系，就必须对每个代表的奇偶等价替换保持真假。但 $0<1$ 为真，且 $2\sim0$，而 $2<1$ 为假。因此同一对等价类的比较因代表选择而改变，关系不相容，不能以这一方式定义商上的严格序。这是为何解释数据需要显式提出等价替换相容条件；宿主结构原有关系是否良定义地下降到商结构，必须单独证明。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

**练习 136.2 题解。** 设模四和由 $f(a,b)=(a+b)\bmod4$ 计算，并以其奇偶等价类作为输出；即合法输出图取 $G(a,b,c)\Leftrightarrow c\sim f(a,b)$。若 $a\sim a'$、$b\sim b'$，按奇偶一致知差 $a-a'$、$b-b'$ 在通常整数意义下均为偶数，故 $(a+b)-(a'+b')$ 为偶数。模四取余只减去四的倍数，奇偶不改变，因此 $f(a,b)\sim f(a',b')$。于是候选运算类全定义且类单值，输出代表更换也保持图的真假。商中两个奇数类相加可用 $1,1$ 作代表，$f(1,1)=2$，故输出是偶数类 $[0]$；选择 $3,1$ 时模四和为零，得到的仍是同一偶数类。这里严格等式图 $c=f(a,b)$ 本身未必对等价输出代表保持真值，需要采用饱和后的图 $c\sim f(a,b)$ 来满足正文的完整相容条件。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

**练习 136.3 题解。** 用二元宿主变量组 $\bar x=(x_1,x_2)$、$\bar y=(y_1,y_2)$ 替代解释语言中的 $x,y$。给函数项 $f(x)$ 的输出引入新鲜二元组 $\bar u=(u_1,u_2)$，其值图可写为
$$
V_{f(x)}(\bar u)=D(\bar u)\land
\exists\bar r\,
   (D(\bar r)\land E(\bar x,\bar r)\land G_f(\bar r,\bar u)).
$$
$y$ 的值图则为 $V_y(\bar v)=D(\bar v)\land E(\bar y,\bar v)$。所以原等式翻译为
$$
\exists\bar u\,\exists\bar v\,
    (V_{f(x)}(\bar u)\land V_y(\bar v)\land E(\bar u,\bar v)).
$$
其中 $\bar u,\bar v,\bar r$ 每组都包含两个宿主变量，这三组相互新鲜。由函数图的类值唯一性与相容性，$V_{f(x)}$ 恰要求 $\bar u$ 代表 $f^{I(M)}([\bar x])$，$V_y$ 恰要求 $\bar v$ 代表 $[\bar y]$；最后的 $E$ 比较两类是否相等。故译式的真假对应解释语言等式，而非要求这些具体宿主二元组逐坐标相同。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

**练习 136.4 题解。** 对合法代表 $\bar u,\bar v$，原子关系 $R(x,y)$ 可在无需额外值图时直接用 $R^*(\bar u,\bar v)$ 表示，因为变量的解释类就是当前代表所给出的类。译式可写为
$$
\forall\bar u\,
  \bigl(D(\bar u)\to
        \exists\bar v\,(D(\bar v)\land R^*(\bar u,\bar v))\bigr).
$$
全称量词遍历宿主所有元组，其中有可能存在非法代表；若 $D(\bar u)$ 为假，应使这一实例自动满足而不向原解释对象域提出要求，所以使用蕴涵作保护。如果将前件改成合取，任一非法代表都会使全称式失败。存在量词则必须找到确实属于 $D$ 的见证代表并满足关系，故用合取；若改为 $D(\bar v)\to R^*(\bar u,\bar v)$，任何非法代表就会空真地见证存在，即使原解释域没有合法满足 $R$ 的对象。两种限制方式分别反映全称和存在的量化意义，不能互换。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

**练习 136.5 题解。** 反设 $T$ 一致。一阶完备性给 $T$ 的某个模型 $M$。由于是合法商解释，宿主满足数据的总值、等价及相容条件，故由引理 136.1 构造 $I(M)$。每个 $S$ 公理的译式在 $T$ 可证，可靠性给该译式在 $M$ 真；按真值引理，原公理在 $I(M)$ 真。于是 $I(M)\models S$，说明 $S$ 一致，与反设 $S$ 不一致矛盾。所以 $S$ 不一致蕴涵 $T$ 不一致，等价于外部「若 $T$ 一致则 $S$ 一致」。这一证明使用模型存在与一阶可靠性、完备性，是外部相对一致性论证。若要取得特定算术理论内部的 $\operatorname{Con}(T)\to\operatorname{Con}(S)$ 之类公式，还必须给两个理论的标准证明谓词并形式化所需的证明变换或相应一致性论证；目前的外部元证明本身不能直接被替换成一条特定内部公式的可证性陈述。

</div>

## 第一百三十七章

[返回第一百三十七章习题](137_integer_group_completion_as_an_arithmetic_interpretation.md#习题)

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

**练习 137.1 题解。** 计算 $5+1=6=4+2$，故 $(5,2)\sim(4,1)$。商加法公式给
$$
[5,2]+[1,4]=[5+1,2+4]=[6,6]=[0,0].
$$
最后等价因 $6+0=0+6$。乘法公式给
$$
[5,2]\cdot[1,4]=[5\cdot1+2\cdot4,\ 5\cdot4+2\cdot1]=[13,22].
$$
因为 $13+9=0+22$，所以 $[13,22]=[0,9]$。在标准自然数构造的商与整数对应时，$[5,2]$ 代表 $3$，$[1,4]$ 代表 $-3$，故上述和为零、积为 $-9$，与通常整数计算一致。此处的配对计算本身未要求在非负数宿主内先进行负数运算，所有等价检查只使用加减中的原加法关系和非负乘法。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

**练习 137.2 题解。** 假定 $a+d=c+b$ 和 $c+f=e+d$。将等式左右两边分别相加，
$$
(a+d)+(c+f)=(c+b)+(e+d).
$$
用加法交换律、结合律重排为
$$
(a+f)+(c+d)=(e+b)+(c+d).
$$
现在两侧有完全相同的加数 $c+d$。应用原半环的加法消去律，得到 $a+f=e+b$，这正是 $(a,b)\sim(e,f)$ 的定义。实质的消去出现在最后从等量的和还原前项同值的步骤；仅有交换结合律并不能保证可消去，例如含吸收元素的交换幺半群中可能有 $u+h=v+h$ 而 $u\ne v$。因此定理要求宿主的加法可消去不是多余假设。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

**练习 137.3 题解。** 比较 $[7,3]$ 与 $[2,5]$，按商序测试第一类小于第二类的条件为 $7+5<2+3$，即 $12<5$，为假。反向测试 $2+3<7+5$，即 $5<12$，为真。所以 $[2,5]<[7,3]$。若改用 $(4,7)$，先核查 $2+7=4+5=9$，故新旧第二代表等价。现在 $[4,7]<[7,3]$ 的条件为 $4+3<7+7$，即 $7<14$，仍为真。普通整数差为 $7-3=4$ 与 $2-5=4-7=-3$，一致。这里只检查一个数值例子；任意代表更换下序均不变的证明应使用引理 137.4 的一般代换与消去，而不只是这些具体计算。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

**练习 137.4 题解。** 由乘法定义分别计算
$$
\begin{aligned}
[p,0]\cdot[q,0]&=[pq,0],\\
[p,0]\cdot[0,q]&=[0,pq],\\
[0,p]\cdot[q,0]&=[0,pq],\\
[0,p]\cdot[0,q]&=[pq,0].
\end{aligned}
$$
这些公式只用了宿主乘法交换律及零的吸收性质。由 $p,q>0$ 和原半环正元素乘积为正的假设，得 $pq>0$。若 $[pq,0]=[0,0]$，则等价定义要求 $pq+0=0+0$，即 $pq=0$，矛盾。同理 $[0,pq]=[0,0]$ 也要求 $pq=0$，矛盾。因此所有符号组合的乘积均非零。由定理 137.5 的标准正负代表归约，每个非零商元素都有这两种形式之一，故这个四情形计算足以实质排除全部非零因子产生零乘积。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

**练习 137.5 题解。** 设加法输入 $(a,b),(c,d)$，实际计算代表为 $(a+c,b+d)$。合法输出 $(p,q)$ 的图条件就是
$$
p+(b+d)=(a+c)+q.
$$
因为它恰表示 $(p,q)\sim(a+c,b+d)$。对于取负输入 $(a,b)$，实际计算代表是 $(b,a)$，图公式为
$$
p+a=b+q,
$$
即输出与 $(b,a)$ 等价。两种图对每组输入都有实际计算代表作为合法输出。若 $(p,q)$ 和 $(p',q')$ 都满足同一输入的图，则它们均与该唯一计算代表等价，由等价关系对称、传递性推出 $(p,q)\sim(p',q')$。此外命题 137.2 已证明改变输入代表不改变实际计算类，故输出在等价意义下也保持相容。这就是第136章解释数据要求的「类单值」而非「宿主元组严格唯一」；例如一个类通常还可通过给其两坐标同时加上同一非负元素得到其他等价代表。

</div>

## 第一百三十八章

[返回第一百三十八章习题](138_composition_of_quotient_interpretations_and_biinterpretability.md#习题)

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

**练习 138.1 题解。** $I$ 的一个中间代表需要三个 $J$ 对象，而 $J$ 的每个对象以两个宿主坐标表示。因此复合代表可写为
$$
\mathbf u=((u_{11},u_{12}),(u_{21},u_{22}),(u_{31},u_{32})).
$$
令 $\bar u_i=(u_{i1},u_{i2})$，复合论域公式为
$$
D_J(\bar u_1)\land D_J(\bar u_2)\land D_J(\bar u_3)
   \land D_I^J(\bar u_1,\bar u_2,\bar u_3).
$$
前三项要求每个二元组确实代表中间结构的对象，而最后一项经 $J$ 的真值引理要求三个对象形成 $I$ 的一个合法代表。三个坐标组每组需要两个宿主变量，故总维数为 $3\cdot2=6$。这只是每份解释对象的宿主代表长度，不是商论域的基数；由于等价关系可能识别许多代表，实际对象数未必与六元组的数目一致。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

**练习 138.2 题解。** 由引理 138.1 的等价式，$E_{JI}(\mathbf u,\mathbf v)$ 和 $E_{JI}(\mathbf v,\mathbf w)$ 分别推出 $J(M)\models E_I(\pi(\mathbf u),\pi(\mathbf v))$ 与 $J(M)\models E_I(\pi(\mathbf v),\pi(\mathbf w))$。三份复合代表合法，由同一引理知其 $\pi$ 像均在中间代表论域 $D_I(J(M))$ 内。$E_I$ 在该论域中为等价关系，所以传递性给 $J(M)\models E_I(\pi(\mathbf u),\pi(\mathbf w))$。再次应用引理 138.1 的逆方向，得到 $M\models E_{JI}(\mathbf u,\mathbf w)$。因此复合等价关系传递。这里不需要分别检查宿主坐标是否逐一相等或 $E_J$ 等价；传递证明利用的是对第二层等价关系的正确翻译，后者可以识别不同的中间元组。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

**练习 138.3 题解。** 定义 $F([\mathbf u]_{JI})=[\pi(\mathbf u)]_I$。若两份复合代表 $\mathbf u,\mathbf v$ 代表同一复合类，则 $M\models E_{JI}(\mathbf u,\mathbf v)$；由引理的正向等价，$\pi(\mathbf u),\pi(\mathbf v)$ 在 $E_I$ 下等价，故 $F$ 两次赋值相同，这证明良定义。若反过来两个复合类的像相同，则对应中间代表满足 $E_I$，利用引理的反向等价知原代表满足 $E_{JI}$，即两个输入类相同，证明单射。任取 $I(J(M))$ 中的对象，它具有某个合法中间代表元组 $\mathbf a\in D_I(J(M))$。引理的满射性质给一份合法复合代表 $\mathbf u$ 满足 $\pi(\mathbf u)=\mathbf a$，故 $F([\mathbf u]_{JI})=[\mathbf a]_I$，证明满射。因此该映射是双射；还需用图与关系经 $J$ 翻译的真值引理核查运算及关系保持（正文定理 138.2 的剩余步骤），才能说明它是完整语言上的同构。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

**练习 138.4 题解。** 由 $U$ 一致与一阶完备性，取一个 $M\models U$。由于 $T$ 可解释于 $U$，对该模型应用解释 $J$ 得 $J(M)\models T$（公理译式的真值通过第136章的真值引理反映为原公理）。再因 $S$ 可解释于 $T$，应用 $I$ 得 $I(J(M))\models S$。这是分两步构造 $S$ 模型。或者先用第138章定理 138.2 构造复合解释 $JI$，其在 $U$ 模型上满足合法性，并与两次解释所得结构同构，所以直接得到 $(JI)(M)\models S$。两个方案由复合同构连接；在相对一致性层面均说明 $U$ 一致蕴涵 $S$ 一致。它们使用的是真实模型和外部完备性，不自动产生具体算术化证明谓词之间的内部一致性公式。

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

**练习 138.5 题解。** 合法代表为 $(u,v)$ 且 $u=v$，等价关系为对应第一坐标相等。定义宿主图
$$
F(x,u,v)\equiv u=x\land v=x.
$$
它表示原元素 $x$ 对应对角代表 $(x,x)$ 的类。对于任意 $x$，$(x,x)$ 合法，图提供一个输出类；若另一合法 $(u,v)$ 满足图，必有 $u=v=x$，故输出类相同。若 $F$ 的输出类相等，则由等价定义其第一坐标相等，原元素也相等，证明单射；任取合法类 $[(u,v)]$，有 $u=v$，取原元素 $x=u$ 便使 $F$ 成立，所以满射。若更换等价代表，其第一坐标不变且仍合法，第二坐标必须等于第一坐标，图保持真值。因此它是无参数可定义的恢复图；纯等号结构只要求同构保持等号，而这个双射显然满足。这里明确给了可定义图，不止证明两个结构的论域基数恰好相同。

</div>

## 第一百三十九章

[返回第一百三十九章习题](139_positive_cone_and_integer_ring_biinterpretation.md#习题)

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

**练习 139.1 题解。** 在原有序环中 $a\le b$，对不等式两边同时加上 $-a$，由序的加法相容性得 $0=a-a\le b-a$。令 $c=b-a$，它满足 $c\ge0$，故属于非负锥 $N(R)$。由环的加法交换结合与逆元性质，$a+c=a+(b-a)=b$。因此对任意非负 $a,b$ 满足 $a\le b$，已经在非负锥内构造出相应的非负差。这是一个对任意固定输入的直接运算公式，仅用有序环的逆元、结合律和序平移相容性，完全不需要对所有非负元素进行归纳。半环一侧没有原始减法函数时，相同的差存在性可能需通过算术归纳证明，但环一侧已包含负元和减法运算。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

**练习 139.2 题解。** 根据商序定义，$[c,d]\ge[0,0]$ 等价于 $d\le c$。第137章原半环的非负差存在性质给一个 $a\in M$ 满足 $d+a=c$，因此 $c+0=a+d$，恰为 $(c,d)\sim(a,0)$，于是 $[c,d]=[a,0]$。若另一个 $a'$ 也给同一类，则 $[a,0]=[a',0]$，按等价定义 $a+0=a'+0$，所以 $a=a'$。故该单元素恢复值存在唯一。原语言图可写为 $F_M(a,c,d)\equiv(c=a+d)$。若换成等价代表 $(c',d')$，由 $c+d'=c'+d$ 和 $c=a+d$ 得 $a+d+d'=c'+d$，消去同一 $d$ 得 $a+d'=c'$，故图不受代表更换影响。这样证明图在原语言中准确地定义了复合结构的恢复关系。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

**练习 139.3 题解。** 对域中任意两个商元素 $[a,b],[c,d]$，第137章的乘法给 $[ac+bd,ad+bc]$。于是
$$
\kappa_R([a,b]\cdot[c,d])
=ac+bd-(ad+bc)
=(a-b)(c-d)
=\kappa_R([a,b])\cdot\kappa_R([c,d]),
$$
中间等式在原环使用分配律和加法逆元符号规律。它与代表选择无关，因为同构定义中等价类相等已保证其实际差相同。若 $r<0$，由序的加法相容性知 $-r>0$，故 $-r\in N(R)$，且 $0$ 也在该锥中。取形式差代表 $(0,-r)$，则 $\kappa_R([0,-r])=0-(-r)=r$。若 $r\ge0$，则用 $(r,0)$。因此正负两种情况均有合法代表，从而 $\kappa_R$ 满射。这一计算以原环的减法恢复所有形式差对象，无需选取某个任意标准代表。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

**练习 139.4 题解。** 任取代表 $(p_1,p_2)\in M^2$ 使 $p=[p_1,p_2]$；即使 $p$ 为负，也仍可由两个非负宿主元素表示。先按第136、137章构造环公式的算术翻译 $\Phi^I$，然后把归纳变量所对应的两个宿主坐标替换为 $(t,0)$，参数坐标替换为 $(p_1,p_2)$，得到原算术语言公式 $\widehat\Phi(t,p_1,p_2)$。真值引理保证它在 $M$ 中成立当且仅当环中 $\Phi([t,0],p)$ 成立。若环归纳基 $\Phi(0_G,p)$ 真，因 $0_G=[0,0]$ 得 $M\models\widehat\Phi(0,p_1,p_2)$。对任取 $t\in M$，$\iota_M(t)=[t,0]$ 为非负；若 $\widehat\Phi(t,p_1,p_2)$ 真，环步进假设给 $\Phi([t,0]+1_G,p)$ 真，而这个类等于 $[t+1,0]=[St,0]$，所以 $\widehat\Phi(St,p_1,p_2)$ 真。由任取性得到 $M$ 的普遍普通归纳步，且翻译式为合法原语言公式，PA 全归纳给其全称结论。负环参数的存在没有妨碍，因为其两代表坐标均是允许的非负算术参数。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

**练习 139.5 题解。** 取非负锥算术公式 $\theta(x,\bar a)$，参数来自 $N(R)$。用非负锥解释 $J$ 将它译成环语言公式 $\theta^J(x,\bar a)$，其中量词按 $0\le x$ 保护，后继用加一表示。若非负锥的归纳基 $\theta(0,\bar a)$ 成立，真值引理给 $R\models\theta^J(0,\bar a)$；若非负锥满足普遍归纳步，真值引理把它改写为 $R$ 内的
$$
\forall x\,(0\le x\to(\theta^J(x,\bar a)\to\theta^J(x+1,\bar a))).
$$
因为 $R$ 满足关于全部环语言公式的非负归纳公理，取公式 $\theta^J$ 的实例，即得 $\forall x(0\le x\to\theta^J(x,\bar a))$。再次通过真值引理，回到非负锥为 $\forall x\,\theta(x,\bar a)$，完成该任意归纳实例。若删掉环的非负归纳公理，前面的翻译和基步、归纳步的真假相应依然可以证明，但从这两前提到非负全称结论的那次公理应用没有依据。所以单纯的离散有序整环条件不由当前证明自动提供完整算术归纳。

</div>

## 第一百四十章

[返回第一百四十章习题](140_quantifier_elimination_for_dense_linear_orders.md#习题)

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

**练习 140.1 题解。** 下界组为 $a,b$，上界组为 $c,d$。由引理 140.1，存在式等价于
$$
a<c\land a<d\land b<c\land b<d.
$$
必要性是若 $x$ 为见证，则对任意下界 $a$ 或 $b$、上界 $c$ 或 $d$，两次严格不等通过传递性得相应交叉不等式。充分性：定下参数后，令 $L$ 为 $a,b$ 的较大值，$U$ 为 $c,d$ 的较小值（相等时任选相同元素）。四条交叉条件尤其给 $L<U$。由稠密性存在 $x$ 满足 $L<x<U$，于是比两份下界严格大且比两份上界严格小，满足原式。这一消去结果只含原参数，不添加最大值、最小值函数；它们仅出现在证明充分性的见证构造中。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

**练习 140.2 题解。** 分支包含 $x=a$，故任何存在见证都必须是 $a$ 的解释。将其余文字代入得到
$$
a<b\land c<a\land a\ne d.
$$
若原存在式真，从 $x=a$ 用等号代换可推出这些条件；若后三项真，直接取 $x=a$ 即满足 $x=a$ 以及其余三个条件。所以是等价式。若要完全使用正文字合取/析取形式，可再由严格线性序三歧性将 $a\ne d$ 写成 $a<d\lor d<a$，得到两个正分支的析取。两种写法都无量词。这里因有等式约束而见证值已经确定，不需要借稠密性在上下界之间另找对象，仍须对给定值核查所有不等式和额外不等号。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

**练习 140.3 题解。** 给定参数 $a,b$，对第一个式子令 $m$ 为两者的较小值。由于无左端点，存在 $x<m$，因此同时 $x<a$ 与 $x<b$。对第二个式子令 $M$ 为两者的较大值，由无右端点取 $M<x$，因此同时 $a<x$ 与 $b<x$。也可用引理 140.1：这两例的交叉比较组都为空，所以存在式在 DLO 中总真。若底层序含左端点，则取 $a$ 为该最小元素（例如 $[0,1]$ 中 $a=0$），没有 $x<a$，第一个存在式假。若含右端点，则取 $a$ 为最大元素（例如 $[0,1]$ 中 $a=1$），没有 $a<x$，第二个式假。故无端点条件恰承担了单侧约束情形的充分性证明。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

**练习 140.4 题解。** 原式等价于
$$
\neg\exists x\,(a<x\land\neg(b<x)).
$$
由严格线性序，$\neg(b<x)$ 等价于 $x<b$ 或 $x=b$。于是被否定的存在式分为两支：$\exists x(a<x\land x<b)$ 由稠密性和序传递性等价于 $a<b$；$\exists x(a<x\land x=b)$ 代入等式也等价于 $a<b$。两支的析取仍是 $a<b$。最后取否定，得无量词条件 $\neg(a<b)$，即 $b<a\lor b=a$，简写 $b\le a$。也可直接核查：若 $b\le a$，任一 $a<x$ 都给 $b<x$；若 $a<b$，取 $x=b$ 使前件真而后件 $b<b$ 假。这两种论证均得同一结果。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

**练习 140.5 题解。** 定理 140.4 给每条纯序闭句一个在所有 DLO 模型中等价的无量词闭式。无常量语言内没有闭项，因而无量词闭式只有逻辑真、假常项的布尔组合，真假与模型无关。所以任两个 DLO 模型满足完全相同的闭句。若另加一个未指定位置的常量 $c$，仍可用同一量词消去证明。此时唯一闭项是 $c$（无函数），所以所有原子闭式仅 $c=c$ 或 $c<c$，它们的真假分别固定为真、假；故加一个常量的 DLO 理论仍完备。若加入两个未约束的常量 $c,d$，则闭原子式 $c<d$ 在某些有理数序扩充中为真（例如 $c=0,d=1$），另一些扩充中为假（例如 $c=1,d=0$），双方均满足 DLO，因此理论不完备。量词消去仍可成立，只是不再保证所有无量词闭式在所有模型中真值固定。

</div>

## 第一百四十一章

[返回第一百四十一章习题](141_quantifier_elimination_in_divisible_ordered_abelian_groups.md#习题)

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

**练习 141.1 题解。** 假设 $-3x<b$。在有序交换群内加法严格保序，取负会反序：若 $u<v$，两边加 $-u-v$ 得 $-v<-u$。因此从原不等式取负得到 $-b<3x$，再用乘三映射为严格保序的双射，其逆乘 $1/3$ 同样保序，得 $-b/3<x$。反向若 $-b/3<x$，乘正整数三给 $-b<3x$，取负反序得到 $-3x<b$。所以两式等价。这里乘负有理数 $-1/3$ 包括一次严格序反转；若误当成乘正数，就会得到方向错误的上下界。这也是正文进行线性不等式规范化时要区分正负系数的原因。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

**练习 141.2 题解。** 第一不等式等价于 $x<a/2$，第二不等式等价于 $-b/4<x$（因负系数 $-4$，整理时反转方向）。所以原存在式成为 $\exists x(-b/4<x\land x<a/2)$。可除非平凡有序群的底层是 DLO，由严格区间引理，恰等价于参数比较 $-b/4<a/2$。在两边乘共同正分母四，得原语言条件
$$
-b<2a.
$$
反向若此条件真，除以四得下界 $-b/4$ 严格小于上界 $a/2$，用中点或一般稠密性可取一个严格位于二者之间的群元素，分别恢复两个原线性不等式。整个式没有新增无界量词或有理倍符号，$2a=a+a$ 在原群语言内是合法项。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

**练习 141.3 题解。** 可除有序交换群中等式 $3x=a$ 有且只有一个解 $x=a/3$。所以原存在式等价于 $a/3<b\land a/3+c>d$。分别乘三（正整数倍严格保序），得到
$$
a<3b\quad\land\quad a+3c>3d.
$$
这是不含有理倍的无量词式，$3b$、$3c$、$3d$ 都表示有限加法。必要性由任一存在见证满足 $3x=a$ 便可直接推导；充分性则由可除性取得 $x=a/3$，两条参数不等式除以三后给剩余限制，故这个唯一候选满足原矩阵。与仅上下界的情形不同，此处等式已经确定候选值，不能只检查上下界彼此是否相容却漏掉该候选自身的位置。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

**练习 141.4 题解。** 分母为 $2,3,4$，可取最小共同正分母 $12$。在两边乘十二（正整数严格保序且反映序），利用有理数倍的线性性，得
$$
6x-4y<3z.
$$
此时所有系数为整数，所以可分别以 $x$ 的六次加法、$y$ 的四次加法及取负、$z$ 的三次加法表达，完全使用原群语言符号。若改用负共同分母 $-12$，乘负数翻转严格序，因此得到 $-6x+4y>-3z$，同样等价。若忘记翻转，所得公式通常不再等价。选择正共同分母的好处是无须为每个被清分母的原子式再调整不等号方向；对等式则正负非零倍都保留真值。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

**练习 141.5 题解。** 标准整数的原群语言中，一元无量词项均可写成 $kx$，其中 $k$ 是固定整数（由变量、零、有限次加负构造）。因此对于所有正整数 $x$，任何原子等式 $kx=\ell x$ 只取决于 $k=\ell$，严格序 $kx<\ell x$ 只取决于 $k<\ell$，其真值不随正的 $x$ 改变。全部无量词布尔组合在整个正整数集合上的真值亦固定。这一步与偶数例子的证明完全相同。但三倍数公式 $\exists y\,(x=y+y+y)$ 在正整数 $x=3$ 真（取 $y=1$），在 $x=1$ 假（没有整数 $y$ 满足 $3y=1$）。两点均正，因而任一一元无量词式在两者真值相同，不可能定义三倍数集合。不同的仅是区分集合成员与非成员的具体正整数见证 $3,1$，以及待解方程是 $3y=x$ 而非 $2y=x$；两者的结构障碍均为标准整数不可除。

</div>

## 第一百四十二章

[返回第一百四十二章习题](142_presburger_congruences_and_effective_quantifier_elimination.md#习题)

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

**练习 142.1 题解。** 按引理 142.1，差 $a-b$ 恰落在模四的一个标准余数类 $0,1,2,3$ 内。所以
$$
\neg(a\equiv_4 b)
\quad\Longleftrightarrow\quad
(a\equiv_4 b+1)\lor(a\equiv_4 b+2)\lor(a\equiv_4 b+3).
$$
若左边真，则差余数不是零，在其余三类中必属一种，故右侧析取真。反过来若右侧某一支真，差余数为对应非零标准数，以余数唯一性排除余数零，故左边真。这里的三个常量表示 $1\cdot1,2\cdot1,3\cdot1$，其解释在任何模型内都是互异的标准数码。没有使用真实模型中的任意非标准模数，只涉及给定外部固定模数四。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

**练习 142.2 题解。** 非零系数绝对值为 $2,3,2$，最小公倍数 $m=6$。设 $w=6x$。第一不等式乘正数三，变成 $w<3a$；第二不等式乘正数二，变成 $-w<2b$，即 $-2b<w$；第三同余式乘正数三，需要同余模数也乘三，得 $w\equiv_{15}3c$。再额外加入 $w\equiv_6 0$ 保障 $w$ 的确存在六分之一的整数群元素。于是转换后的存在式为
$$
\exists w\,(w<3a\land -2b<w\land w\equiv_{15}3c\land w\equiv_6 0).
$$
任取原见证 $x$ 后以 $w=6x$ 满足这些条件；反向由最后一个同余条件取得 $x$ 使 $6x=w$，代入其余式，利用乘正整数的保序性和单射性，分别恢复 $2x<a$、$-3x<b$ 与 $2x\equiv_5 c$。特别模数从五变为十五，不能直接仍写五而没有证明所用的变换等价。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

**练习 142.3 题解。** 模五的目标余数为二。$L=8$ 的标准余数为三，要到目标余数需正位移 $k\in\{1,2,3,4,5\}$ 满足 $8+k\equiv2\pmod5$。取 $k=4$，则 $8+4=12$ 恰为最近严格较大的合法整数。在范围 $8<w<12$ 内没有合法值：最近值是 $12$，却等于上界而不严格小于它。范围 $8<w<13$ 则有见证 $w=12$。之所以检查一个周期即可，是因为从 $L$ 加 $1,2,\ldots,5$ 恰覆盖全部模五余数一次，在此范围中存在唯一目标余数位移；任一更晚的同类元素与它相差至少一个正模五周期，故不会比这一最近值更有希望满足严格上界。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

**练习 142.4 题解。** 单一下界为 $a$，单一上界为 $b$，模数三的目标余数为一。按引理 142.3，严格大于 $a$ 的最近目标同余值必为 $a+k$ 的形式，其中 $k$ 是一、二、三之一。因此精确消去结果为
$$
\begin{aligned}
 &(a+1<b\land a+1\equiv_3 1)\\
 {}\lor{}&(a+2<b\land a+2\equiv_3 1)\\
 {}\lor{}&(a+3<b\land a+3\equiv_3 1).
\end{aligned}
$$
若原存在式成立，目标余数的最近较大值 $a+k$ 不超过给定见证，因此也小于 $b$，使其中一分支成立。反向若某个分支成立，取 $x=a+k$，它因 $k>0$ 严格大于 $a$，且小于 $b$ 并满足同余，故为真见证。这里 $k$ 通过固定有限的三项析取枚举，无需用取整函数或引入新量化变量。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

**练习 142.5 题解。** 模三时 $2$ 与 $3$ 互素，若 $x\equiv_3 1$ 则 $2x\equiv_3 2$；反向若模三整除 $2(x-1)$，由互素性得模三整除 $x-1$，因此此特定情形两式确实等价。模四时，$x\equiv_4 1$ 蕴涵 $2x\equiv_4 2$，反向却不成立：取 $x=3$，则 $2x=6\equiv_4 2$ 而 $3\not\equiv_4 1$。原因是乘二可能将不同模四余数合并。一般正确的等价是对任意固定 $k>0$，
$$
u\equiv_n v
\quad\Longleftrightarrow\quad
ku\equiv_{kn}kv.
$$
若原式真，$u-v=nz$，相乘给 $k(u-v)=knz$；若后式真，由乘 $k$ 的单射性消去 $k$，恢复原同余。这个一般写法不需要模数和乘数互素，故是系数统一变换中可靠的处理方式。

</div>

## 第一百四十三章

[返回第一百四十三章习题](143_presburger_unary_periodicity_and_nondefinability_of_multiplication.md#习题)

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

**练习 143.1 题解。** 对任意元素 $x$，模二的余数公理保证存在标准余数 $r=0$ 或 $r=1$，使 $x=2y+r$ 对某个群元素 $y$ 成立。这正是 $\exists y\,(x=2y\lor x=2y+1)$ 的真假条件，所以对每个 $x$ 成立，第一全称句在所有模型真。第二句则要求任意输入模二余数均为零。取标准元素 $x=1$，它由 $1=2\cdot0+1$ 已有余数一；依引理 142.1 的余数唯一性，它不能同时有余数零，因此不存在 $y$ 使 $1=2y$，第二全称句在所有模型假。这说明量词消去中的整除约束有真实意义：不能像可除群中一样直接假设任意整数系数的等式始终有解。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

**练习 143.2 题解。** 比较原子 $2x<7$，由定理 143.2 可直接取阈值 $N=|7|+1=8$，使它在右尾恒假、左尾恒真。两个同余模数为三和四，共同周期可取 $p=\operatorname{lcm}(3,4)=12$。在右尾 $x\ge8$，第一析取支假，故需要同时 $x\equiv_3 1$ 和 $x\equiv_4 2$。模十二中余数二、六、十分别满足模四余数二，其中 $2\bmod3=2$、$6\bmod3=0$、$10\bmod3=1$。因此右尾只选择余数十。在左尾 $x\le-8$，$2x<7$ 恒真，整个公式总真。取阈值八只是按通用证明给出的安全阈值，可能并非最小；取周期十二也是由所有模数公倍数得到的保证值。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

**练习 143.3 题解。** 可取无量词同余语言公式
$$
(x\ge5\land x\equiv_3 1)
\lor(x\le-5\land x\equiv_2 0)
\lor(x=-1)\lor(x=0)\lor(x=3).
$$
右尾 $x\ge5$ 时，第二项及三个中间等式均假，只保留模三余数一的条件。左尾 $x\le-5$ 时，仅第二项可能为真，要求模二余数零（偶数）。对于 $-5<x<5$，两个尾部条件均假，只在所列的三个中间值成立。取共同周期 $\operatorname{lcm}(3,2)=6$：在右尾向右移动六不改模三余数，在左尾向左移动六不改模二余数，且各自仍留在同一尾部。故符合双尾最终周期定义。若要写回原加法语言，将同余以存在整数商的分解式定义即可。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

**练习 143.4 题解。** 反设 $A=\{2^k:k\in\mathbb N\}$ 可定义。由定理 143.2，存在标准 $N,p$（$p\ge1$）使 $A$ 在 $x\ge N$ 的右尾以 $p$ 为周期。选足够大的 $k$，使 $2^k\ge N$ 且 $2^k>p$。因 $2^k\in A$，周期性迫使 $2^k+p\in A$。可是
$$
2^k<2^k+p<2^k+2^k=2^{k+1}.
$$
任一 $j\le k$ 有 $2^j\le2^k$，任一 $j\ge k+1$ 有 $2^j\ge2^{k+1}$，不存在严格位于相邻幂之间的二的幂，故 $2^k+p\notin A$，矛盾。因此集合不是最终周期的，不能用标准整数纯加法算术定义。这个证明与平方数例子共同利用了无限多成员之间的相邻间隔可以任意大；它不要求先证明指数函数本身能在加法语言表达。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

**练习 143.5 题解。** 公式中的固定同余模数只有五和七，因此对任意参数赋值，取共同周期 $p=35$ 即可。取阈值 $N=1+\max(|a|,|b+6|)$：当 $x\ge N$ 时，$x<a$ 为假，$x>b+6$ 为真；当 $x\le -N$ 时，$x<a$ 为真，$x>b+6$ 为假。参数条件 $a\ne0$ 不随 $x$ 改变。所以右尾只由条件 $a\ne0\land x\equiv_7 2$ 决定，左尾只由 $x\equiv_5 b$ 决定，$35$ 满足两端周期条件。若 $a=0$，右尾恒假，左尾的单一模五余数类以五为周期，且任何正的共同周期都必须为五的倍数，故最小为五。若 $a\ne0$，右尾为单一模七余数类，它要求共同周期为七的倍数；左尾仍要求为五的倍数，于是共同周期最小为三十五。可见不依赖参数的统一周期是一个足够的公倍数，而最小周期会受参数条件使某些分支变为恒真或恒假等影响，不必在所有参数赋值下同值。

</div>

## 第一百四十四章

[返回第一百四十四章习题](144_dickson_lemma_and_nonnegative_linear_diophantine_systems.md#习题)

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

**练习 144.1 题解。** 任意 $x+y>3$ 的解至少有一正坐标，减去该坐标的单位向量仍满足和不少于三，故不是极小元。任意 $x+y=3$ 的解，若某非负整数向量严格逐坐标小于它，其坐标和必小于三，不能再属于 $S$。因此极小元素恰为 $(0,3),(1,2),(2,1),(3,0)$。集合 $S$ 向上封闭，由定理 144.3 任一元素支配某个极小元，故
$$
S=\bigcup_{i=0}^3 ((i,3-i)+\mathbb N^2).
$$
反向包含也可直接由每个平移集合中任一元素的坐标和均至少为三得到。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

**练习 144.2 题解。** 由 $2x=3y$ 得 $3\mid2x$。因为 $\gcd(2,3)=1$，有 $3\mid x$，写 $x=3n$，$n\in\mathbb N$，再代回得 $y=2n$。反之 $(3n,2n)$ 均满足方程。因此解集为 $\langle(3,2)\rangle_{\mathbb N}$，而当 $n\ge1$ 时 $(3n,2n)$ 支配 $(3,2)$。所以唯一的非零极小生成元是 $(3,2)$。若 $n(3,2)=m(3,2)$，比较第一坐标得 $3n=3m$，由整数乘法可消去正系数得 $n=m$。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

**练习 144.3 题解。** 非齐次方程等价于 $x=2y+1$，故所有解为 $(2y+1,y)$，$y\in\mathbb N$；唯一极小元为 $(1,0)$，因为这个向量逐坐标不大于所有解。相同系数矩阵的齐次方程为 $x=2y$，全部解为 $(2y,y)$，其非零极小元唯一，是 $(2,1)$。定理 144.6 因而给出
$$
S_1=(1,0)+\langle(2,1)\rangle_{\mathbb N}.
$$
这个平移不能省略：齐次解包含零，而零不是原非齐次方程的解。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

**练习 144.4 题解。** 设 $K\subseteq H\setminus\{0\}$ 是任意生成集（可以无限，约定每次只作有限加和）。对 $g\in G$，按生成性可以把 $g$ 写成有限个 $K$ 中元素之和，重复元素按其出现次数计。因为 $g\ne0$，至少有一个加项；若有两个或更多，取第一项和其余项之和，就把 $g$ 分解成两个非零齐次解。其余项之和非零是因为所有向量坐标都非负且有至少一个非零加项。这与定理 144.5 的不可分解性矛盾。因此恰有一个加项，它就是 $g$，故 $G\subseteq K$。由于 $G$ 本身生成 $H$，任何严格包含 $G$ 的非零生成集合均不可能按包含关系极小。若 $H=\{0\}$，则 $G$ 为空，唯一允许的非零元素生成集也为空，结论仍成立。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

**练习 144.5 题解。** 第一条方程迫使 $x=i,\ y=2-i$，其中 $i\in\{0,1,2\}$。第二条因而给出 $z=i+w$。固定 $i$ 时所有解为
$$
(i,2-i,i,0)+w(0,0,1,1),\quad w\in\mathbb N.
$$
跨不同 $i$ 的两个向量在前两个坐标不能逐坐标比较，因为 $i$ 增大时另一坐标减少。因此所有极小解恰为三个基点 $(i,2-i,i,0)$：固定 $i$ 时若 $w>0$ 就严格大于基点，而基点不可能被其他基点或同支的正步进解严格支配。齐次方程为 $x+y=0,\ z-w=x$，非负性强制 $x=y=0,\ z=w$，所以唯一非零极小生成元为 $(0,0,1,1)$。三个平移即上式，且第一坐标各不相同，故两两不交。

</div>

## 第一百四十五章

[返回第一百四十五章习题](145_presburger_semilinear_sets_and_effective_finite_descriptions.md#习题)

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

**练习 145.1 题解。** 对给定 $(x,y)$，自然数 $z=2y+1$ 唯一确定，故存在条件等价于 $3x+y<2y+1$，即 $3x<y+1$。在整数中，这等价于 $3x\le y$。因此存在唯一非负差 $k=y-3x$，使
$$
(x,y)=x(1,3)+k(0,1).
$$
反过来，任意以两个非负整数系数生成的向量 $(u,3u+k)$ 均可取 $z=2(3u+k)+1$，且严格不等式成立。因此所求集合是 $L((0,0);(1,3),(0,1))$。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

**练习 145.2 题解。** 第一个线性集的元素为 $(2u,u+v)$，$u,v\ge0$，等价于 $x$ 为偶数、$y\ge x/2$。第二个线性集的元素为 $(1+3s,t)$，$s,t\ge0$，等价于 $x\equiv_3 1$ 且 $x\ge1$，$y$ 任意非负。模六中同时满足偶数且模三余数一的唯一余数是四，所以共同的 $x$ 恰为 $4+6k$，$k\ge0$。此时第一集合的高度要求是 $y\ge2+3k$，于是交集的任一元素均可写成
$$
(4,2)+k(6,3)+\ell(0,1),\quad k,\ell\in\mathbb N.
$$
反向见其第一坐标偶且模三余数一，并且第二坐标为第一坐标的一半加非负整数，两个原集合条件均成立。所求为该式定义的线性集。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

**练习 145.3 题解。** $L((0,0);(1,1))$ 恰是对角线 $x=y$。自然数对位于补中恰在 $x>y$ 或 $y>x$ 时。在前一种情况下，写 $x-y=1+k$，其中 $k\ge0$，得到 $(x,y)=(1,0)+y(1,1)+k(1,0)$；后一种情况下交换坐标，得到 $(x,y)=(0,1)+x(1,1)+k(0,1)$。反过来，这两个式子的坐标差分别严格为正和负。因此补集等于
$$
L((1,0);(1,1),(1,0))\ \cup\
L((0,1);(1,1),(0,1)).
$$
其加法算术定义可以直接取 $(x<y)\lor(y<x)$，这也证明两个线性支互不相交。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

**练习 145.4 题解。** 对单个线性集，矩阵乘法的线性性给出
$$
B L(a;g_1,\ldots,g_r)=L(Ba;Bg_1,\ldots,Bg_r).
$$
等式反向可用相同生成系数在原集合中构造一个预像，非负整数矩阵保证各个像向量属于 $\mathbb N^e$。矩阵像与有限并相容，所以半线性集的像半线性。对第二问，由定理 145.3 取 $C$ 的加法算术定义 $\varphi(v_1,\ldots,v_e)$。将自由变量 $v_j$ 替换为 $\sum_{i=1}^d B_{ji}u_i$（必要时先改名避开绑定变量），得到原像的定义。固定非负整数系数可用迭代加法表达，因此仍属加法算术，由定理 145.3 可知原像半线性。第一问的公式不能直接反向用，因为 $B$ 可能不单射也不满射，基点和生成元未必各有自然数预像；即使有，独立选择它们的预像也未必覆盖全部原像。例如零矩阵把整个 $\mathbb N^d$ 映到 $\{0\}$，但从零向量的某个单独预像无法恢复整个域。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

**练习 145.5 题解。** 设 $S=\{(n,n^2):n\in\mathbb N\}$ 是半线性集。则有限并表示中的每一个线性集都包含于 $S$。取其中任一线性集的基点 $(a,a^2)$，考察任一生成元 $(p,q)\in\mathbb N^2$。令该生成元系数为 $0,1,2$，其余为零，由三个所得点都属于 $S$ 得
$$
a^2+q=(a+p)^2,\qquad a^2+2q=(a+2p)^2.
$$
第一式给出 $q=2ap+p^2$，而第二式给出 $2q=4ap+4p^2$。消去 $q$ 得 $2p^2=0$，从而 $p=0$ 且 $q=0$。所以每个生成元均为零，每个线性集只有其基点。有限并因而有限，与每个非负整数 $n$ 都给出互异第一坐标的无限集合 $S$ 矛盾。故平方图像不是半线性的，由定理 145.3 也不可在自然数加法算术中定义。

</div>

## 第一百四十六章

[返回第一百四十六章习题](146_presburger_functions_and_eventual_affinity_on_residue_classes.md#习题)

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

**练习 146.1 题解。** 任一生成元素为 $4a+7b$，$a,b\in\mathbb N$。模四时 $7b\equiv3b$，故若余数分别为 $0,1,2,3$，$b$ 的最小非负选择依次为 $0,3,2,1$。在对应余数中，所有允许的其他 $b$ 都比该最小值增加四的倍数，再加入 $4a\ge0$，故该余数类的最小生成元素依次为 $0,21,14,7$。同类中每个不小于这个最小元素的数都可由它加上若干个四生成。每个余数类中最后一个小于最小生成元素的非负整数分别是不存在、$17$、$10$、$3$。因此所有 $n\ge18$ 均属于该幺半群，$17$ 不属于，最小阈值为 $18$。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

**练习 146.2 题解。** 写 $x=3k+r$，$r=0,1,2$。由定义，$f(3k)=k$，而 $f(3k+1)=f(3k+2)=k+1$。所以三个仿射式分别为 $x/3,(x+2)/3,(x+1)/3$。对应图像为
$$
L((0,0);(3,1))\cup L((1,1);(3,1))\cup L((2,1);(3,1)).
$$
每个线性集的生成系数恰是 $k$，第一坐标遍历指定余数类，第二坐标正是上取整值。三者第一坐标互不同余，故互不冲突；其并遍历所有自然数输入，由定理 145.3 可定义。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

**练习 146.3 题解。** 第一个线性集包含 $(2,2)$，该点由基点加一次 $(2,2)$ 得到；第二个线性集包含基点 $(2,3)$。两个点的第一坐标均为二，第二坐标不同，故原始并集不能作为部分函数图像。若将第二个基点改为 $(2,2)$，第二个线性集的任一元素为 $(2+4k,2+4k)$，而第一个线性集已经包含所有 $(2n,2n)$，取 $n=1+2k$ 就覆盖它。因此第二个集合成为第一个的子集，并集恰为定义在偶数上的恒等函数之图像。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

**练习 146.4 题解。** 任一图像点为
$$
(5+4a+6b,\ 2+2a+3b),\qquad a,b\in\mathbb N.
$$
可见第二坐标等于 $(x-1)/2$，所以相同第一坐标必有相同第二坐标，确为部分函数图像。第一坐标属于 $5+2\langle2,3\rangle_{\mathbb N}$。由两个正步长生成的集合 $\langle2,3\rangle_{\mathbb N}$ 恰为 $\{0\}\cup\{n\in\mathbb N:n\ge2\}$：零可取空和；一无法生成；所有至少二的偶数用二生成，所有至少三的奇数先减三再用二生成。因此精确定义域为 $\{5\}\cup\{x\ge9:x\equiv1\pmod2\}$，其中七就是该余数类在五以上的一个遗漏点。仿射式 $(x-1)/2$ 对整个定义域成立，最终周期可取二、阈值八。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

**练习 146.5 题解。** 图像由公式
$$
(x\equiv_2 0\land y=2x)\lor(x\equiv_2 1\land y=x)
$$
定义，两支只含固定系数线性关系与同余，因而可定义。若存在阈值 $N$ 后统一适用的仿射式 $y=\lambda x+\mu$，在两个不同的大偶数上对比 $2x$ 得 $\lambda=2,\mu=0$，在任一大奇数上便要求 $2x=x$，但这些奇数均为正，矛盾。对 $g(x)=x^2+x=x(1+x)$，若其可定义，则推论 146.5 给出自然数常数 $C$，使得对所有 $x$ 有 $x(1+x)\le C(1+x)$。由于 $1+x>0$，这蕴含 $x\le C$ 对所有自然数成立，取 $x=C+1$ 矛盾。故 $g$ 不可定义。

</div>

## 第一百四十七章

[返回第一百四十七章习题](147_presburger_definable_choice_and_multivariable_linear_growth.md#习题)

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

**练习 147.1 题解。** 对任意 $x$，第一坐标允许取零，因为 $(0,x)\in R_x$；自然数第一坐标不可能更小。固定第一坐标为零时，第二坐标必须不小于 $x$，最小值为 $x$，所以字典序最小向量恰为 $(0,x)$。而权重的最小可取值是 $x$，所有向量 $(k,x-k)$，$0\le k\le x$，都是最小权重见证。因此当 $x>0$ 时，单独最小化权重不能唯一指定一个向量；字典序则进一步按坐标的优先顺序得到唯一答案。对于 $x=0$ 两种选择均只有 $(0,0)$。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

**练习 147.2 题解。** 最小自然数见证是 $f(x)=\lceil(2x+1)/3\rceil$，因为整数 $y$ 满足原关系当且仅当它不小于实数 $(2x+1)/3$。写 $x=3k+r$，则 $r=0,1,2$ 时 $(2x+1)/3$ 分别为 $2k+1/3,2k+1,2k+5/3$，故函数值分别为 $2k+1,2k+1,2k+2$。换回 $x$，得到仿射式
$$
(2x+3)/3,\quad (2x+1)/3,\quad (2x+2)/3
$$
分别用于三个余数。对任意 $x$，候选 $y=x+1$ 满足 $3y=3x+3\ge2x+1$，所以最小值 $f(x)\le x+1$，可取统一常数一。可定义性也可直接由最小见证公式 $3y\ge2x+1\land\forall z<y\ (3z<2x+1)$ 得到。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

**练习 147.3 题解。** 线性表示的任一元素为 $(1+a,2+3b,3+2a+b)$，$a,b\in\mathbb N$。给定输入 $(x,y)$，若有表示，则必有 $a=x-1$、$b=(y-2)/3$，它们唯一，故输出唯一。定义域恰为 $x\ge1,\ y\ge2,\ y\equiv_3 2$，反向由上述公式得到自然数 $a,b$ 并生成图像点。输出函数为
$$
f(x,y)=3+2(x-1)+(y-2)/3.
$$
取 $C=3$ 符合定理 147.3 中对基点输出权重三、生成元输出权重二与一的最大值要求，故 $f(x,y)\le3(1+x+y)$。也可直接得更紧的 $f(x,y)\le 2(x+y)$：由于 $y\ge2$，有 $1+(y-2)/3\le 2y$，加上 $2x$ 即得。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

**练习 147.4 题解。** 任一见证对的权重最多为 $x$，而 $(x,0)$ 达到这个权重，所以最大权重函数为 $h(x)=x$。固定 $v_1=i$，$0\le i\le x$，第二坐标可取 $0,1,\ldots,x-i$，共有 $x-i+1$ 种。于是精确计数为
$$
c(x)=\sum_{i=0}^x(x-i+1)=\frac{(x+1)(x+2)}2.
$$
若计数函数可定义，则推论 146.5 迫使某个常数 $C$ 满足 $c(x)\le C(1+x)$ 对所有 $x$ 成立。除以正数 $1+x$ 后，得到 $(x+2)/2\le C$ 对所有自然数成立，这是不可能的（取 $x=2C+1$）。所以虽然关系和最大值函数可定义，计数函数却不可定义。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

**练习 147.5 题解。** 自然数有限维元组集合无限当且仅当其权重无界，因为任何有界权重集合都包含在有限盒中，而有限集合的所有权重有一个最大值（空集也有上界零）。因此无限纤维的输入由公式
$$
\forall M\,\exists v\,(\rho(u,v)\land |v|_1>M)
$$
定义。若 $x=0$，给定关系的第一析取支为真，所以 $R_0=\mathbb N$，无限。若 $x>0$，关系退化为 $y\le x$，见证集是 $\{0,\ldots,x\}$，有限非空，最大值恰为 $x$。故无限纤维输入集合为 $\{0\}$，有限非空纤维输入域为 $\{1,2,\ldots\}$，最大权重函数的图像由 $x>0\land t=x$ 定义；它在 $x=0$ 不定义。

</div>

## 第一百四十八章

[返回第一百四十八章习题](148_digit_automata_and_bounded_carry_for_linear_equations.md#习题)

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

**练习 148.1 题解。** 数 $5,2,7$ 的长度三低位优先位串分别为 $101,010,111$，故逐列同步得到
$$
(1,0,1)(0,1,1)(1,0,1).
$$
数 $0,3,1$ 的对应位串为 $000,110,100$，得到 $(0,1,1)(0,1,0)(0,0,0)$。两词末尾追加 $(0,0,0)$ 只增加权重八的位置上的零值，各坐标均不变。因此新词仍表示相同元组，这也显示元组编码不是唯一的；同一自然数元组可以继续补任意多个全零高位。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

**练习 148.2 题解。** 系数为 $2,-1$，常数为一，因此 $A=3$、$M=3$，初始状态 $c_0=-1$。对 $(2,3)$，低位列为 $(0,1)$、$(1,1)$。第一列分子 $-1+2\cdot0-1=-2$，故 $c_1=-1$；第二列分子 $-1+2-1=0$，得 $c_2=0$，成功接受。对 $(2,2)$，低位列为 $(0,0)$、$(1,1)$。读第一列时分子为 $-1$，是奇数，所以进入失败状态，之后保持失败。确实 $2\cdot2-3=1$，而 $2\cdot2-2=2\ne1$。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

**练习 148.3 题解。** 初始状态为 $-3$，读比特 $\sigma$ 时计算 $c+\sigma$ 并在偶数时除二。词 $11$ 的状态为 $-3,-1,0$，所以接受；在其后添加两个零，状态仍是零，故 $1100$ 也接受。词 $1$ 只读到 $-1$，非接受状态，拒绝。词 $101$ 的第一位结束在 $-1$，第二位读零产生奇数 $-1$，进入失败状态，所以之后即使再读一也保持失败。对应自然数分别为 $3,3,1,5$，与等式的真值一致。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

**练习 148.4 题解。** 状态更新为 $(c+i+j-k)/2$，必须分子为偶数。由状态零出发，字母 $000,011,101$ 的分子为零，转移到零；字母 $110$ 的分子为二，转移到一；其他字母 $001,010,100,111$ 的分子为奇数，失败。由状态一出发，字母 $001$ 的分子为零，转到零；字母 $010,100,111$ 的分子为二，转到一；剩余字母 $000,011,101,110$ 失败。于是状态零、一以及失败状态构成封闭状态集。零是初始状态，而从它读一列 $110$ 可达到一，故两个整数状态确实可达；失败状态也可从零读取 $001$ 达到。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

**练习 148.5 题解。** 所有比特列贡献均为零，初始状态为 $-b$。若 $b=0$，每次更新都是零除二，状态始终为零，故接受所有非空词。若 $b\ne0$，存在最大自然数 $k$ 使 $2^k\mid b$：因为 $b$ 非零，$2^k>|b|$ 时不可能整除。前 $k$ 次更新是整除二，读完恰 $k$ 位后状态为非零奇整数 $-b/2^k$；若再读任意一列，则其分子仍为该奇整数，必进入失败状态。任何提前终止的词也不能被接受，因为整数状态一直非零。这里没有舍入，只有确切整除；舍入会破坏线性等式的不变式，导致错误接受。

</div>

## 第一百四十九章

[返回第一百四十九章习题](149_synchronous_automata_projection_and_presburger_decision.md#习题)

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

**练习 149.1 题解。** 对非空低位优先词，奇偶由第一位决定。令初态为 $q$，另有 $E,O$ 两状态；从 $q$ 读零到 $E$，读一到 $O$，而 $E,O$ 读任意位均自环。选择接受集合 $\{E\}$，便识别偶数所有非空表示。补状态集合是 $\{q,O\}$，它在非空词上接受奇数，但也因初态接受而接受空词。将该机器与“已读至少一位”的二状态过滤器作积，且要求两个接受条件均满足，或者直接把 $q$ 排除在接受集合之外，都能得到恰好接受所有奇数表示的机器。空词本来不表示自然数，所以不能在自然数集合的补中被误纳入。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

**练习 149.2 题解。** 等式 $-x+y=2$ 取系数 $(-1,1)$、常数二，初始进位 $c_0=-2$。可见列为零、隐藏列先零，组合列 $(0,0)$ 使分子为 $-2$，更新到 $c_1=-1$。只读一位时它尚未接受。若额外补可见列零、隐藏列一，即组合列 $(0,1)$，分子 $-1+1=0$，更新到接受状态零。于是 $-1\in F^\uparrow$，投影机可在原始一位零读完时接受。这相当于把可见输入从 $0$ 补成 $00$，隐藏见证表示为 $01$，对应自然数二。若定义普通同长投影、不允许补高位，就会错拒绝这一个原始输入词，因为隐藏轨道只有一位，值不超过一，不能提供见证二。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

**练习 149.3 题解。** 逆向可达性的第零轮为 $U_0=\{d\}$，允许长度零的路径。第一轮加入所有可经一条边到达 $U_0$ 的状态，此处 $c$ 可到达 $d$，故 $U_1=\{c,d\}$。第二轮因 $b\to c$ 加入 $b$，得 $U_2=\{b,c,d\}$。第三轮因 $a\to b$ 加入 $a$，得 $U_3=\{a,b,c,d\}$。下一轮没有新状态，过程稳定。所以 $F^\uparrow=Q$。尽管 $a,b$ 之间存在循环，接受条件只是存在一条走到接受状态的有限路径，路径 $a\to b\to c\to d$ 已给出具体见证。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

**练习 149.4 题解。** 若存在自然数 $y$ 使 $x=3y+1$，则 $x\bmod3=1$。反之若 $x\bmod3=1$，自然数除法给 $x=3\lfloor x/3\rfloor+1$，故存在相应非负整数见证。构造状态 $(r,p)$，其中 $r\in\{0,1,2\}$ 为已读低位值模三，$p\in\{1,2\}$ 为下一位权重模三。初态 $(0,1)$，读比特 $a$ 时更新
$$
(r,p)\longmapsto ((r+ap)\bmod3,\ (2p)\bmod3).
$$
对词长归纳，已读 $t$ 位时 $p=2^t\bmod3$，而 $r=\sum_{i<t}2^ia_i\bmod3$，更新恰维护不变式。读完后接受余数一的状态，即 $(1,1),(1,2)$；初态不接受空词。末尾补零只改变下一位权重、不改变余数，故机器对所有非空表示正确。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

**练习 149.5 题解。** $2^n-1=\sum_{i=0}^{n-1}2^i$，由二进制表示唯一性，它的低位优先词恰是若干个一后接若干个零；当 $n=0$，须接受长度至少一的全零词。令初态 $q$ 表示尚未读取；状态 $I$ 表示已读至少一位且目前全是一；状态 $Z$ 表示已经开始读零且此前没有在零后读一。由 $q$ 或 $I$ 读一进入或留在 $I$，读零则进入 $Z$；$Z$ 读零自环，读一进入永久失败状态。接受 $I,Z$，不接受 $q$ 或失败态。因此识别所有合法非空表示。反设其集合可定义，则有足够大的阈值和右尾周期 $p\ge1$。取 $n$ 大到 $2^n-1$ 超过阈值且 $2^n>p$；周期性迫使 $(2^n-1)+p$ 属于集合。可是它严格介于相邻的 $2^n-1$ 与 $2^{n+1}-1$ 之间，矛盾。故不可定义。

</div>

## 第一百五十章

[返回第一百五十章习题](150_algebraically_closed_fields_and_parametric_polynomial_elimination.md#习题)

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

**练习 150.1 题解。** $g^D=(X-a)^{2D}$。虽然当 $D\ge4$ 时线性因子 $X-a$ 的重数已经不小于三，但是因为 $a\ne b$，将 $X=b$ 代入得 $g(b)^D=(b-a)^{2D}\ne0$，所以 $X-b$ 不整除 $g^D$。于是 $h\nmid g^D$。取 $x=b$，有 $h(b)=0$，同时 $g(b)=(b-a)^2\ne0$，这正是引理 150.2 所需的避让根。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

**练习 150.2 题解。** 若存在 $x$ 满足 $x^2=a$ 且 $x\ne0$，因为域中非零元的乘积非零，必有 $a=x^2\ne0$。反过来若 $a\ne0$，$X^2-a$ 是首一正次数多项式，在代数闭域中有根 $x$；若 $x=0$，代回就会迫使 $a=0$，矛盾。所以存在非零根。消元判据恰是 $a\ne0$，证明没有使用 $2$ 可逆或根互异的事实，因此也适用于特征二。

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

**练习 150.3 题解。** 若 $u\ne0$，线性方程迫使 $x=v/u$，它满足平方方程等价于 $v^2=u^2w$，因为乘以非零 $u^2$ 不改变等式真值。若 $u=0$、$v\ne0$，线性方程无解。若 $u=0$、$v=0$，线性方程恒真，只剩 $x^2=w$，由代数闭性总有解。合并得到无量词条件
$$
(u\ne0\land v^2=u^2w)\lor(u=0\land v=0).
$$
每个分支均给出必要与充分判据，且无需对 $w=0$ 与否再分类。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

**练习 150.4 题解。** 直接作多项式除法，
$$
X^2-t=(X-t)(X+t)+(t^2-t).
$$
若 $t^2-t=0$，余式为零，首一最大公因子为 $X-t$。若 $t^2-t\ne0$，余式为非零常数，是域中的单位，故首一最大公因子为一。由于 $t^2-t=t(t-1)$ 且域无零因子，前一分支等价于 $t=0$ 或 $t=1$。在此前提下，共同根是 $x=t$；其他参数无共同根，因为任何根必须先满足 $X-t=0$，再代回得 $t^2-t=0$。这在任意特征下都成立。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

**练习 150.5 题解。** 取有限域 $\mathbb F_2$，多项式 $g=X^2-X$ 的最高项系数为一，所以不是零多项式。但其仅有的两个域元素零和一均使 $g$ 取零，故不存在 $x$ 满足 $g(x)\ne0$。因此没有方程约束时，“非零多项式必存在非根”不在任意域内成立。代数闭域的无限性与非零多项式根数有限性结合，才保证能选择根集之外的元素。这个反例甚至不需要考虑参数专化，仅通过有限域的取值范围即可显示假设的重要性。

</div>

## 第一百五十一章

[返回第一百五十一章习题](151_quantifier_elimination_and_definable_closure_in_algebraically_closed_fields.md#习题)

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

**练习 151.1 题解。** 在特征零中，$X^2+1$ 依代数闭性有根，而代入一得二非零，所以每个根均异于一，闭句为真。在特征二中，$X^2+1=(X-1)^2$；若等于零，由域中无非零幂为零的性质，必须 $x=1$，与非等式矛盾，闭句为假。特征零和特征二都存在代数闭域模型，因此同一闭句分别在两个 $\mathrm{ACF}$ 模型中为真与假。由逻辑可靠性，理论既不能证明该闭句也不能证明其否定，故未固定特征的理论不完备。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

**练习 151.2 题解。** 在任意域中，乘积 $(x-a)(x-b)$ 非零当且仅当两个因子都非零。因此所定义集合恰为 $K\setminus\{a,b\}$，其补集就是参数组成的有限集合。当 $a=b$ 时，补集只有一个点；当 $a\ne b$ 时，补集有两个点。由于代数闭域无限，这个余有限集合本身总是无限。重因子不会改变零集合的基数，这也是上一章整除测试需要显式考虑重数却在此处计算不同根集时可忽略重数的原因。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

**练习 151.3 题解。** 方程 $X^3-2=0$ 使用语言中的常数一和加法表达整数二，该多项式非零且次数三，所以其根集合是无需任何参数定义的有限集合，任一根均属 $\operatorname{acl}_K(\varnothing)$。但 $\mathbb Q$ 中无根：若既约有理数 $m/n$ 满足 $(m/n)^3=2$，其中 $n>0$，则 $m^3=2n^3$ 迫使 $m$ 为偶数。写 $m=2k$，代回得到 $n^3=4k^3$，迫使 $n$ 为偶数，与互素矛盾。因此无根处于素域 $\mathbb Q$。由特征零情形的定理 151.6，可定义闭包正是素域 $\mathbb Q$，故这些根均不属于它。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

**练习 151.4 题解。** 由代数闭性存在 $\alpha$ 满足 $\alpha^p=t$，且在特征 $p$ 下 $X^p-t=(X-\alpha)^p$，所以 $\alpha$ 是唯一不同根。它由使用参数 $t$ 的公式 $x^p=t$ 唯一指定，因此属于可定义闭包。反设 $\alpha\in F=\mathbb F_p(t)$，写为 $\alpha=P(t)/Q(t)$，其中 $P,Q\in\mathbb F_p[T]$ 均非零，$Q(t)\ne0$。由超越性得到形式多项式等式 $P(T)^p=TQ(T)^p$。比较两侧次数，
$$
p\deg P=1+p\deg Q.
$$
左边可被 $p$ 整除而右边模 $p$ 为一，矛盾。因此这个唯一的根不在 $F$ 中，显示正特征可定义闭包可以严格大于参数生成的子域。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

**练习 151.5 题解。** 若公式的所有自由变量都已由 $K$ 中元素赋值（包括给定参数 $a$），定理 151.1 将它消为无量词公式，其所有环项的值在包含 $K\subseteq L$ 下不变，等式与非等式的真值也不变，因此布尔组合的真值相同，这使 $K$ 初等嵌入 $L$。初等性只要求已在较小域中的参数满足相同一阶性质，并不要求较大域的每个元素都来自较小域。例如取 $t$ 超越于 $K$，令 $L$ 为 $K(t)$ 的代数闭包，则 $L$ 包含 $K$、同样代数闭，且 $t\notin K$。尽管有新元素，任何固定有限参数的原公式真值仍保持。量词若要求某个有限多项式约束的见证，在较大域可见证也必由初等性在较小域获得某个见证，而未必是同一个元素。

</div>

## 第一百五十二章

[返回第一百五十二章习题](152_algebraically_closed_field_types_and_prime_ideals.md#习题)

<div data-mb-solution="ch152-ex01-answer" data-mb-for="ch152-ex01">

**练习 152.1 题解。** 多项式 $f(X)$ 以 $a$ 为根当且仅当余式定理给出的除以 $X-a$ 的余式 $f(a)$ 为零，即 $X-a$ 整除 $f$。因此所有在 $a$ 处为零的多项式恰为 $(X-a)$，而 $X-a$ 非零。若 $t$ 在 $F$ 上超越，按超越元的定义，没有任何非零 $F[X]$ 多项式在 $t$ 处取零，故 $I_t=(0)$。两个理想不同，由引理 152.2，两个完全型不同；多项式关系 $X-a=0$（将 $a$ 用有限原参数清分母表示）就是一个区分公式。

</div>

<div data-mb-solution="ch152-ex02-answer" data-mb-for="ch152-ex02">

**练习 152.2 题解。** $X,Y$ 都不属于 $(XY)$。例如如果 $X=XYh$，在整环 $F[X,Y]$ 消去非零 $X$ 得 $1=Yh$，代入 $Y=0$ 矛盾；对 $Y$ 作同样论证。可是乘积 $XY$ 明显属于该理想。因此它不满足素理想定义。若某个域中元组 $(u,v)$ 的零关系理想恰为 $(XY)$，则 $uv=0$ 迫使 $u=0$ 或 $v=0$，从而 $X$ 或 $Y$ 进入理想，与前述计算矛盾。它可以描述满足乘积为零的多个元组的公共约束，却不能是某一元组的全部零关系。

</div>

<div data-mb-solution="ch152-ex03-answer" data-mb-for="ch152-ex03">

**练习 152.3 题解。** 对 $b$，首一最小多项式 $m_b$ 整除任何在 $b$ 处为零的多项式，因而整除 $f$。由于 $f$ 首一不可约且 $m_b$ 是非恒定首一多项式，必有 $m_b=f$。同理 $m_c=f$。所以 $I_b=I_c=(f)$。若两根位于原模型的代数闭扩张中，由推论 151.2 包含是初等的，故引理 152.2 直接给出它们在 $A$ 上的完全型相同。即使根起初在一个没有包含原模型的代数闭扩张里，仍可用引理 152.3 与原模型在 $F$ 上拼合后应用该结论；拼合时多项式零关系由域嵌入保持。

</div>

<div data-mb-solution="ch152-ex04-answer" data-mb-for="ch152-ex04">

**练习 152.4 题解。** 令 $s=\sqrt2$，取
$$
u=s\otimes1-1\otimes s,\qquad v=s\otimes1+1\otimes s.
$$
交换性给
$$
uv=s^2\otimes1-1\otimes s^2
=2\otimes1-1\otimes2=0.
$$
为了证明二者均非零，第一种 $\mathbb Q$ 双线性映射 $(a,b)\mapsto ab$ 诱导线性映射 $R\to K$，它将 $v$ 发送到 $2s\ne0$，所以 $v\ne0$。第二种映射 $(a,b)\mapsto a\overline b$（这里 $\overline{s}=-s$ 是二次扩张的非平凡 $\mathbb Q$ 自同构）将 $u$ 发送到 $s-\overline s=2s\ne0$，故 $u\ne0$。因此 $R$ 有零因子，这正说明拼合引理不能假设张量积必是整环。

</div>

<div data-mb-solution="ch152-ex05-answer" data-mb-for="ch152-ex05">

**练习 152.5 题解。** 考察代入同态 $\mathrm{ev}_{a,b}:F[X,Y]\to F$，它保单位且常数映到自身，所以满射。显然 $X-a,Y-b$ 均在核中。反过来对任意 $f$，先按 $X$ 作带余除法，得 $f(X,Y)=(X-a)q(X,Y)+f(a,Y)$；再按 $Y$ 对后项作除法，得 $f(a,Y)=(Y-b)r(Y)+f(a,b)$。若 $f(a,b)=0$，则 $f$ 属于 $(X-a,Y-b)$。所以核恰是该理想，而商环同构于域 $F$，故理想极大。它就是元组 $(a,b)$ 的零关系理想，该元组已经属于 $F^2\subseteq K^2$，因此对应型在原模型中实现。

</div>

## 第一百五十三章

[返回第一百五十三章习题](153_hilbert_basis_via_dickson_and_omega_stability_of_acf.md#习题)

<div data-mb-solution="ch153-ex01-answer" data-mb-for="ch153-ex01">

**练习 153.1 题解。** 四个向量的总次数依次为三、三、四、二。先按总次数排列，同为三的两个向量中，$(0,3)$ 第一坐标零，小于 $(2,1)$ 第一坐标二；故从小到大为
$$
(1,1)<_{\mathrm{grlex}}(0,3)<_{\mathrm{grlex}}(2,1)<_{\mathrm{grlex}}(4,0).
$$
全部加 $(3,2)$ 后依次变为 $(4,3),(3,5),(5,3),(7,2)$，总次数依次为七、八、八、九；同为八的两个向量第一坐标分别为三与五，顺序仍保持。这验证了引理 153.2 的平移相容性在此例中的具体表现。

</div>

<div data-mb-solution="ch153-ex02-answer" data-mb-for="ch153-ex02">

**练习 153.2 题解。** $g_1,g_2$ 的首项分别是 $X^2,XY$，因为各自的另外一项次数更小。原 $f$ 的首项为 $X^3$，减去 $Xg_1$ 得
$$
f_1=(X^3+XY)-X(X^2-Y)=2XY.
$$
若特征二，$f_1=0$，过程已经结束。若特征不是二，$f_1$ 的首项系数为二、指数为 $(1,1)$，减去 $2g_2$ 得 $f_2=2XY-2(XY-1)=2$。非零常数首项指数 $(0,0)$ 不支配这两个给定生成元的首项指数，所以这两个多项式不能再用当前规则消去它。每一步都减去了 $(g_1,g_2)$ 中的元素，故商环中的剩余类保持不变。不应在一般理想和任意生成列表下假定这种消去算法总会得到零；定理 153.3 的零终止结论要求原元素确属理想且选定的生成系具有相应首项覆盖性质。

</div>

<div data-mb-solution="ch153-ex03-answer" data-mb-for="ch153-ex03">

**练习 153.3 题解。** 理想中的任一元素由 $X^2,XY,Y^3$ 分别乘若干多项式后相加，所以结果中每个实际非零项的指数必逐坐标支配三者指数之一；因为展开时所有项都有该性质，相加消项只会删除项，不会产生新指数。反之，任一逐坐标支配其中某指数的向量都对应该生成元乘一个单项式，故其单项式属于理想，并且首项指数恰为它自己。因此 $L(I)$ 恰是三个向上锥的并。三个基向量 $(2,0),(1,1),(0,3)$ 两两不可逐坐标比较，所以每个在此并中都是极小元素；其他向量都严格支配至少一个基向量，不是极小元素。结论成立。

</div>

<div data-mb-solution="ch153-ex04-answer" data-mb-for="ch153-ex04">

**练习 153.4 题解。** 两变量单项式由 $\mathbb N^2$ 编号，是可数的；系数域 $F$ 至多可数，有限列表形式的多项式集合因而可数。根据定理 153.3，任一理想均由有限个多项式生成，所以理想整体是可数的有限列表集合的一个像，至多可数。另一方面，对每个自然数 $n\ge1$，理想 $I_n=(Y-X^n)$ 是素理想，因为首一一次除法给出商环与整环 $F[X]$ 的同构 $Y\mapsto X^n$。若 $m\ne n$，则 $Y-X^m$ 在该代入下变为 $X^n-X^m$，这是非零形式多项式，即使 $F$ 有限也一样：两个不同指数的非零项不能合并。故 $Y-X^m\notin I_n$，而 $Y-X^m\in I_m$，这些理想两两不同。因此理想全体可数无限，素理想全体也可数无限。

</div>

<div data-mb-solution="ch153-ex05-answer" data-mb-for="ch153-ex05">

**练习 153.5 题解。** 参数集合为整个 $K$ 时，生成的子域 $F=K$。由上一段的一元素理想分类，非零素理想是首一不可约多项式生成的理想。因为 $K$ 代数闭，任何非恒定多项式有根，故不可约多项式只能是 $X-a$，$a\in K$。这些理想各自对应一个由参数 $a$ 定义的完全型，它在 $K$ 本身由 $a$ 实现。其余只有零理想对应的超越型；它要求元组不满足任何非零 $K[X]$ 多项式等式，因此任何 $b\in K$ 都不能实现（$X-b$ 已是其满足的非零多项式关系）。取 $t$ 在 $K$ 上超越，再令 $L$ 为 $K(t)$ 的代数闭包，包含为初等嵌入，而 $t\in L$ 恰实现超越型。所以所有类型由每个 $a\in K$ 的单点型与一个额外的超越型组成，只有后者不在 $K$ 本身实现。

</div>

## 第一百五十四章

[返回第一百五十四章习题](154_transcendence_bases_and_categoricity_of_algebraically_closed_fields.md#习题)

<div data-mb-solution="ch154-ex01-answer" data-mb-for="ch154-ex01">

**练习 154.1 题解。** 若某个非零多项式 $f\in F[X]$ 满足 $f(t^2)=0$，则 $g(X)=f(X^2)$ 也是非零多项式（将不同指数同时乘二仍互异，非零系数不会消失），且 $g(t)=0$，与 $t$ 超越矛盾。因此 $t^2$ 超越于 $F$。另一方面 $t$ 满足 $X^2-t^2=0$，这个多项式属于 $F(t^2)[X]$ 且首项系数为一，所以 $t$ 代数于 $F(t^2)$。$F(t)$ 由单个独立超越元 $t$ 生成，因此 $\{t\}$ 是其超越基，超越次数为一；$\{t^2\}$ 也可作为基，因为全域在 $F(t^2)$ 上代数。

</div>

<div data-mb-solution="ch154-ex02-answer" data-mb-for="ch154-ex02">

**练习 154.2 题解。** 代数独立性意味着 $s$ 超越于 $F(t)$：若存在非零多项式关系，清除系数在 $F(t)$ 中的分母，就得到一个非零 $F$ 系数二元多项式在 $(s,t)$ 处为零。若 $s+t$ 代数于 $F(t)$，由代数元素生成的扩张是代数扩张，且 $s=(s+t)-t$ 属于 $F(t)(s+t)$，从而 $s$ 代数于 $F(t)$，矛盾。又 $t$ 在 $F$ 上超越，所以 $\{s+t,t\}$ 代数独立：任何非零二元关系可看作对 $s+t$ 的一元多项式，系数由于 $t$ 的超越性不全消失，会给出矛盾。最后 $F(s+t,t)=F(s,t)$，一个方向显然，反向由 $s=(s+t)-t$。故二者是 $F(s,t)/F$ 的超越基。

</div>

<div data-mb-solution="ch154-ex03-answer" data-mb-for="ch154-ex03">

**练习 154.3 题解。** 任取 $a\in K$，存在以 $E$ 中元素为系数的非零多项式 $f$ 使 $f(a)=0$。设有限个系数为 $e_1,\ldots,e_r$。这些元素各自代数于 $F$，故逐一加入它们得到有限次塔扩张 $F'=F(e_1,\ldots,e_r)$，由扩张次数乘法性知 $[F':F]<\infty$。多项式 $f$ 现在可视为 $F'[X]$ 的非零多项式，故 $a$ 代数于 $F'$，$[F'(a):F']<\infty$。再次乘法性给 $[F'(a):F]<\infty$，因此其子扩张 $F(a)/F$ 也有限，$a$ 代数于 $F$。对任意 $a$ 成立，得到所需传递性。

</div>

<div data-mb-solution="ch154-ex04-answer" data-mb-for="ch154-ex04">

**练习 154.4 题解。** 两个域均为特征零代数闭域，从推论 151.2 知闭句真值完全由特征确定，因此它们初等等价。另一方面，$\Omega$ 在素域 $\mathbb Q$ 上代数，超越次数为零；$\Omega'$ 在 $\mathbb Q(T)$ 上代数，而 $T$ 是独立超越元，所以超越次数为一。根据定理 154.4，由于超越次数不同，两个域不可能同构。这并不反驳固定特征理论完备：完备性要求所有模型满足相同一阶闭句，而不要求它们同构。

</div>

<div data-mb-solution="ch154-ex05-answer" data-mb-for="ch154-ex05">

**练习 154.5 题解。** 集合 $\{T_1,T_2,\ldots\}$ 在 $\mathbb F_p$ 上代数独立，且 $K$ 在由该集合生成的有理函数域上代数，因此它是一组超越基，超越次数为 $\aleph_0$。由推论 154.5 的基数公式，
$$
|K|=\max(\aleph_0,\aleph_0)=\aleph_0.
$$
所有有限超越次数的代数闭域，无论其基数是否也是可数，都不可能具有相同的超越基基数；若特征不同也显然不可能同构。因此由同构分类定理，该域不同构于任一有限超越次数的代数闭域。

</div>

## 第一百五十五章

[返回第一百五十五章习题](155_saturation_and_transcendence_degree_in_algebraically_closed_fields.md#习题)

<div data-mb-solution="ch155-ex01-answer" data-mb-for="ch155-ex01">

**练习 155.1 题解。** 取一组具有 $m$ 个元素的超越基 $B$，令参数集合 $A=B$，参数子域 $F=F_0(B)$。整个 $K$ 在 $F$ 上代数，所以没有任何元素在 $F$ 上超越。取一个在 $K$ 上超越的新变量 $u$，并令 $L$ 为 $K(u)$ 的代数闭包。$K\preccurlyeq L$，而 $u$ 的完全型在 $A$ 上恰对应零理想 $(0)\subseteq F[X]$。此型可在 $L$ 实现但不能在 $K$ 实现。由于 $|A|=m<\aleph_0$，遗漏它违反 $\aleph_0$ 饱和性，所以该模型不是 $\aleph_0$ 饱和的。也可由定理 155.3 直接得到相同结论。

</div>

<div data-mb-solution="ch155-ex02-answer" data-mb-for="ch155-ex02">

**练习 155.2 题解。** 记 $F=\mathbb Q(t_1,t_2)$。在 $F$ 上代数独立的二元组对应素理想 $(0)\subseteq F[U,V]$。给定原模型中的 $(t_3,t_4)$，若存在非零 $F$ 系数多项式关系，清除系数的有限非零分母，就得到在 $(t_1,t_2,t_3,t_4)$ 上为零的非零 $\mathbb Q$ 系数多项式，这与原超越变量组的代数独立性矛盾。因此 $(t_3,t_4)$ 已具有零关系理想，正实现指定二元完全型。由定理 155.3 也可解释为原模型具备可数超越次数，而当前参数仅有两个，具备足够的剩余独立资源。

</div>

<div data-mb-solution="ch155-ex03-answer" data-mb-for="ch155-ex03">

**练习 155.3 题解。** 对任何 $b\in K$，因为整个 $K$ 在 $F$ 上代数，单变量的零关系理想 $I_b$ 非零。所以素理想 $(0)$ 对应的超越型不能在原模型实现。反过来，任何非零素理想在一元 $F[X]$ 中由首一不可约 $f$ 生成，$K$ 代数闭且含有 $F$，因此 $f$ 在 $K$ 中有根 $b$；不可约性保证 $I_b=(f)$，故其对应型已在 $K$ 中实现。未实现的一元型恰为零理想对应的那一个。取 $K(t)$ 的代数闭包，$t$ 超越于 $K$ 因而也超越于 $F$，此型在该初等扩张中实现。

</div>

<div data-mb-solution="ch155-ex04-answer" data-mb-for="ch155-ex04">

**练习 155.4 题解。** 基数 $\aleph_1$ 不可数，由推论 154.5，$K$ 的超越次数恰为 $\aleph_1$。任意至多可数的 $A$ 满足 $|A|<\aleph_1$，由引理 155.2 可以在 $F_0(A)$ 上逐次选择任意固定有限数量的独立超越元：如果某一步不存在下一超越元，那么原模型在 $F_0(A)$ 与已选有限个元素生成的域上代数，将迫使超越次数至多可数，矛盾。由定理 155.3，$K$ 是 $\aleph_1$ 饱和的，却不是 $\aleph_2$ 饱和的，因为超越次数 $\aleph_1<\aleph_2$。

</div>

<div data-mb-solution="ch155-ex05-answer" data-mb-for="ch155-ex05">

**练习 155.5 题解。** 取在 $K$ 上代数独立的可数多个形式变量 $T_1,T_2,\ldots$，令 $L$ 为 $K(T_1,T_2,\ldots)$ 的代数闭包。它与 $K$ 特征相同，且 $K,L$ 均代数闭，故包含为初等嵌入。变量集合在 $K$ 上独立，也必在素域上独立，所以 $L$ 的超越次数至少为 $\aleph_0$；由定理 155.3，$L$ 是 $\aleph_0$ 饱和的。若 $K$ 可数，则从可数系数域和可数变量生成的有理函数域仍可数（每个表达式只用有限多个符号），而代数闭包中每个元素都是某个非零一元多项式的根，可数多个这样的多项式各有有限个根，所以代数闭包也可数。因为代数闭域无限，此扩张恰为可数无限。

</div>
