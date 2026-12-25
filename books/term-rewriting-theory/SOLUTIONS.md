# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 取 $\mu(s)=3,\ \mu(q)=2,\ \mu(p)=\mu(r)=1,\ \mu(n)=0$。五条箭头按题目顺序分别使度量从 $3$ 降到 $1$、从 $3$ 降到 $2$、从 $1$ 降到 $0$、从 $2$ 降到 $1$、从 $1$ 降到 $0$。自然数不能无限严格下降，所以系统终止。

只有 $s$ 有两个不同的一步后继，故唯一的非平凡局部峰以 $p,q$ 为两端。由 $p\to n$ 和 $q\to r\to n$，两端在 $n$ 接合。其余局部峰若存在，两端都相同，可用零步接合。因此系统局部汇合，再由定理 1.7 得到汇合。

但从 $p$ 走至多一步只能到达 $\{p,n\}$ 中的项，从 $q$ 走至多一步只能到达 $\{q,r\}$ 中的项。这两个集合不相交，故不能各走至多一步就接合。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 对常量取 $N(0)=0,\ N(1)=1$。对合取项 $u\land v$，先递归求 $p=N(u)$ 和 $q=N(v)$，再取
$$
N(u\land v)=
\begin{cases}
0,&p=0,\\
p\land q,&p\ne 0.
\end{cases}
$$
两次递归都进入严格更小的子项，所以这个定义在有限项上能完成。

对项的构造归纳，证明结果可达且是正规形。常量不用走任何一步，两条规则也都不能用于常量。对合取项，由归纳假设，先在左支重写到 $p$，再在右支重写到 $q$，得到 $p\land q$。若 $p=0$，用 $R_1$ 得到正规形 $0$。若 $p\ne 0$，根处不能用 $R_1$；根处也不能用 $R_2$，因为那要求左支 $p$ 形如 $0\land x$，而这样的 $p$ 可以用 $R_1$，与归纳假设中 $p$ 已是正规形矛盾。两个子项 $p,q$ 都不能再走，故整个 $p\land q$ 是正规形。由例题 1.9 的唯一性，这个方法求出的就是唯一可达正规形。

题中 $0\land 1$ 的正规形是 $0$，所以 $(0\land 1)\land 0$ 的正规形也是 $0$。最外层合取的左支因此化为 $1\land 0$，右支化为 $0$。左支的结果不是常量 $0$，故最终结果为 $(1\land 0)\land 0$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 两种改动都保留了 $a\to b\to a$，所以两个系统都不终止。

1. 加入 $c\to d$ 后，只有 $d$ 无后继。从 $a$ 可经 $a\to b\to d$ 到达 $d$，从 $b,c$ 各一步到达 $d$，从 $d$ 走零步即可。因此每个起点的可达正规形集合都是 $\{d\}$。任意多步峰的两个端点也都能到达 $d$，所以系统汇合，并由命题 1.3 知它局部汇合。
2. 在第二种改动中，$a,b$ 处的两个非平凡局部峰仍分别利用 $b\to a\to c$ 和 $a\to b\to d$ 接合。$c$ 无后继，$d,e$ 各只有一个后继，均无新的非平凡局部峰，故系统仍局部汇合。此时只有 $c$ 是正规形；$a,b,c$ 的可达正规形集合都是 $\{c\}$，而 $d,e$ 只能在 $\{d,e\}$ 中往返，可达正规形集合为空。虽然每个起点的可达正规形至多一个，系统仍不汇合：$a$ 能分别到达 $c,d$，从 $c$ 只能停在 $c$，从 $d$ 却到不了 $c$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 从任意自然数 $n$ 出发，每步减一，最多走 $n$ 步。从 $s$ 出发，第一步就进入某个自然数，之后不可能再回到 $s$，也只能走有限步。所以系统终止。

自然数项至多有一个一步后继。以 $s$ 为起点的局部峰，两端是自然数 $m,n$，都能逐一递减到 $\min(m,n)$，到达较小一端时允许走零步。这覆盖了所有局部峰，故系统局部汇合。只有 $0$ 没有后继，而 $s\to 0$，所以 $s$ 的唯一可达正规形是 $0$。

对任意 $n$，可以先做 $s\to n$，再用 $n$ 步降到 $0$，总长是 $n+1$。这些长度没有统一上界。若有度量 $\mu:\{s\}\cup\mathbb{N}\to\mathbb{N}$ 在每步严格下降，那么从 $n$ 降到 $0$ 的链要求 $\mu(n)\ge \mu(0)+n\ge n$。而每条 $s\to n$ 又要求 $\mu(s)>\mu(n)$。取 $n=\mu(s)$，两条不等式矛盾。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 由命题 1.8，在终止且局部汇合的假设下，$N$ 对每个项都存在且唯一。若 $u\to v$，把这一步接在 $v\to^*N(v)$ 前面，得到 $u\to^*N(v)$，从而 $N(u)=N(v)$。若箭头反向，同样得到两端的正规形相等。因此在条件 1 的有限串中，相邻项的正规形都相同，便有 $N(s)=N(t)$；零长度的串也满足这个结论。这证明了 1 推出 3。

若条件 3 成立，$s$ 和 $t$ 都能到达这个共同正规形，故 3 推出 2。最后，若条件 2 成立，取共同后继 $w$。沿 $s\to^*w$ 正向读到 $w$，再把 $t\to^*w$ 倒着读到 $t$，就得到条件 1 的有限串。其中任一段长为零时，省去该段即可。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 第一条规则把一个 $F$ 换成两个 $G$，实参不变，重量差为 $w(F)-2w(G)$。第二条将 $G$ 换成一个 $B$ 和一个 $a$，实参也不变，重量差为 $w(G)-2$。要使这两条规则的每一步严格降重，必须有
$$
w(G)>2,\qquad w(F)>2w(G).
$$
由于权重是正整数，必有 $w(G)\ge 3$、$w(F)\ge 7$，而 $w(G)=3,\ w(F)=7$ 同时满足这两个严格不等式。

对第三条规则，任意实例 $B(u,u)\to u$ 的重量差是 $1+W(u)>0$，所以不增加限制。第一、二条规则的变量出现次数不变，第三条的 $x$ 从两次减到一次。这组权重满足命题 2.5 的两个条件，因而使所有实际改写步骤严格降重，并证明终止。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 充分性来自命题 2.5 证明中的差值公式：原来的重量差为正，代换给该差值增加的每一项都非负。

反过来，若所有代换实例都严格降重，取恒等代换就得到 $W(\ell)>W(r)$。假设有某个变量 $x$ 满足 $n_x(\ell)<n_x(r)$。令 $\sigma_m$ 只把 $x$ 换成 $s^m(a)$，即在 $a$ 外套 $m$ 层 $s$。其余变量仍为原来的变量，对应的重量增量为零。由同一差值公式，
$$
\begin{aligned}
W(\ell\sigma_m)-W(r\sigma_m)
={}&W(\ell)-W(r)\\
&+\bigl(n_x(\ell)-n_x(r)\bigr)\bigl(w(a)+m w(s)-1\bigr).
\end{aligned}
$$
括号中的 $w(a)+m w(s)-1$ 随 $m$ 无界增长，其系数却为负。取足够大的 $m$，整个差值就为负，与所有实例都严格降重矛盾。因此每个变量都满足所要求的出现次数不等式。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 例题 2.10 已经证明：在任意上下文中使用 $D(x)\to B(x,x)$，都会使 $M$ 严格下降。加规则并不改变这类步骤的计算。

对于新的一步 $C[B(u,v)]\to C[u]$，不经过改写位置的路径不变。原先经过 $B$ 再进入 $u$ 的路径，在改写后各有一条对应路径，计数也不变，因为少掉的 $B$ 不贡献 $D$ 的个数。原先进入 $v$ 的路径则全部消失。$v$ 是有限项，至少有一片叶子，所以至少删去一份计数，即使删去的计数全是 $0$ 也一样。按定义 2.8，这是删除非空多重集而不添入任何数，故严格下降。两类步骤都下降，由命题 2.9 和命题 2.3，新系统终止。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 先看根上的实例 $D(u)\to B(u,u)$，其度量差为
$$
H(D(u))-H(B(u,u))=(k-2)H(u)-1.
$$
取 $u=a$，差值是 $k-3$。要严格下降，必须有 $k\ge 4$。

取 $k=4$ 时，由 $H$ 的递归定义，每个项都有 $H(u)\ge 1$，所以根上每个实例的差值 $2H(u)-1$ 都为正。若一步发生在树内部，从改写位置逐层走向根：经过一个 $D$ 父节点，子项的度量差乘以 $4$；经过一个 $B$ 父节点，另一子项的度量和常数 $1$ 在两边相同，差值不变。因此正差值一直保留到根，任意上下文中的改写也严格下降。最小的 $k$ 就是 $4$，此时也可由命题 2.3 推出终止。这不与例题 2.7 矛盾：$H$ 不是给节点赋固定权重再求和，$D$ 对度量的贡献取决于它的实参。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 任取同一项出发的两步改写，比较两步所用的位置。

- 若位置相同，两步都把同一个 $D(u)$ 改成 $B(u,u)$，结果相同。
- 若位置互不包含，两步改动的是不相交的子树。先做一步不会改变另一步的匹配，两种先后顺序得到同一个项。
- 若一个位置严格包含另一个，在外层位置看到的是 $D(u)$，内层一步则是 $u$ 中的某处改写，记作 $u\to_R u'$。先做内层一步，再做外层一步，得到 $B(u',u')$。先做外层一步，则得到 $B(u,u)$；在两个副本里分别做那一步内层改写，也得到 $B(u',u')$。这些步骤都可在外层位置原有的上下文中进行。

三种情形都能接上，所以系统局部汇合。例题 2.10 又证明了这个系统在所有有限项上终止。由第 1 章 §1.2 的汇合引理，同一关系终止且局部汇合，因而汇合。只要项里还有 $D$ 节点，就可以按固定的树遍历顺序选一个来改写；终止保证这个过程停在没有 $D$ 的项上。这给出了正规形的存在性。汇合保证两个从同一项得到的正规形能接上，而它们都不能再走一步，所以必相等。

所求正规形可先改写内层：
$$
\begin{aligned}
D(B(a,D(x)))&\to D(B(a,B(x,x)))\\
&\to B\bigl(B(a,B(x,x)),\,B(a,B(x,x))\bigr).
\end{aligned}
$$
最后一项不含 $D$，因此就是唯一的正规形。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 在 $aaabbbc$ 中，$aabb$ 只在第二个 $a$ 处起始，$bbc$ 只在结尾出现。改写后者直接得到 $aaab$。改写前者得到 $aabbbc$，此时只有开头的 $aabb$ 和结尾的 $bbc$ 可改。两种走法分别是
$$
aabbbc\to_R abbbc\to_R ab,
\qquad
aabbbc\to_R aab.
$$
在 $abbbc$ 中，唯一的匹配是结尾的 $bbc$，所以这里没有漏掉另一条路。所得的 $aaab$、$ab$、$aab$ 都不含任何旧规则的左端。因此这三个串恰好是 $aaabbbc$ 的全部 $R$-正规形。

在 $S$ 中，可以走
$$
aaabbbc\to_S aaab\to_S aab\to_S ab.
$$
$ab$ 不含 $S$ 的任何左端，故是正规形。由命题 3.10，它是唯一的 $S$-正规形。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 添加 $pp\to\varepsilon$ 保持等价关系。旧规则给出
$$
pp\leftarrow_P ppqr\to_P qr\to_P\varepsilon.
$$
所以新规则的两端原本就等价；又因为 $|pp|>|\varepsilon|$，可用命题 3.6。它不保持原来的有向可达关系：$pp$ 原来没有任何可用步骤，不能归约到 $\varepsilon$，现在却可以。

添加 $p\to\varepsilon$ 不保持等价关系。任意一步旧改写都保持串中 $p$ 的个数的奇偶性：第一条规则删掉两个 $p$，第二条规则不改动 $p$ 的个数；两侧上下文不变。倒读一步也保持奇偶性，所以旧等价链不可能把含一个 $p$ 的 $p$ 与含零个 $p$ 的 $\varepsilon$ 连起来。新规则却直接把它们连起来了。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 两个等价关系相同，因为
$$
aaa\leftarrow_U aaabc\to_U dc.
$$
新规则严格缩短，且两端有这条旧链，满足命题 3.6 的条件。

只用旧规则形成的一步分叉，在 $T$ 下都可合。不相交的匹配按命题 3.8 的证明交换两步即可。同一区间上只能使用同一条旧规则。不同区间之间没有包含重叠，因为 $aaab$ 不含 $bc$。互不包含时，$aaab$ 的非空真后缀是 $b,ab,aab$，非空真前缀是 $a,aa,aaa$；$bc$ 的非空真后缀和真前缀分别是 $c$ 和 $b$。唯一的匹配是 $aaab$ 与 $bc$ 共享 $b$，给出片段 $aaabc$。两支分别得到 $dc$ 和 $aaa$，后者用新规则一步到 $dc$。若片段两侧还有字母，把这一步放回原来的上下文即可。

但 $T$ 不局部汇合。在 $aaab$ 中，改整个串得到 $d$，只改开头的 $aaa$ 则得到 $dcb$。$d$ 太短，不能匹配任何左端；$dcb$ 不含 $aaab$、$bc$ 或 $aaa$。这是两个不同的正规形，因而这次一步分叉不可合。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 唯一可能的补法是 $uv\to v$。先证明它是必需的。旧规则的两端都非空，所以 $\varepsilon$ 没有可走的正向或反向步骤，在旧等价关系中只与自己等价。任何保持旧等价关系的严格缩短规则，都不能以单个字母为左端，因为它只能把那个字母改成 $\varepsilon$。

旧规则已经给出一步分叉 $v\leftarrow_V uvx\to_V uv$。在符合要求的扩充中，$v$ 仍是正规形，所以局部汇合要求 $uv$ 能归约到 $v$。旧规则都不能用于 $uv$，而新增规则又不能以单个字母为左端，故这次归约的第一步必须改写整个 $uv$。所得串至多有一个字母，已经不能再改，所以第一步就必须得到 $v$。

现在令 $V'=V\cup\{uv\to v\}$。因为 $uv\leftarrow_V uvx\to_V v$，且 $|uv|>|v|$，命题 3.6 保证等价关系不变。核对重叠时，包含只有 $uv$ 和 $vx$ 各在 $uvx$ 中出现一次。三个左端 $uvx,vx,uv$ 的非空真后缀分别是 $x,vx$，$x$，$v$；它们的非空真前缀分别是 $u,uv$，$v$，$u$。因此唯一互不包含的重叠是 $uv$ 和 $vx$ 共享 $v$。相同区间上只能选同一条规则。

这三对不同的匹配都出现在同一个片段 $uvx$ 内：改整个片段得到 $v$，改末尾的 $vx$ 得到 $uv$，改开头的 $uv$ 得到 $vx$。后两者都能再走一步到 $v$，所以每一对都可合。由命题 3.8，$V'$ 局部汇合。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 同时替换原来两个变量叶子，得到 $t\sigma=f(f(y,a),a)$，这里新放进去的 $y$ 不在同一步换成 $a$。再做 $\tau$，得 $t(\sigma;\tau)=f(f(b,a),a)$。若先做 $\tau$，原项变成 $f(x,b)$，然后做 $\sigma$ 得 $t(\tau;\sigma)=f(f(y,a),b)$。此外，
$$
x(\sigma;\sigma)=(f(y,a))\sigma=f(a,a)\ne f(y,a)=x\sigma,
$$
所以 $\sigma$ 不幂等。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 先拆外层 $f$，再拆 $h(y)=h(w)$，得到方程
$$
x=g(z),\qquad y=w,\qquad z=a,\qquad w=y.
$$
消 $x$ 与 $y$ 时，$w=y$ 化成 $w=w$，可删去。再消 $z$，并把 $z\mapsto a$ 复合到前面的 $x\mapsto g(z)$ 上，得到
$$
\theta=\{x\mapsto g(a),\ y\mapsto w,\ z\mapsto a\}.
$$
代入可核对这是解。若 $\sigma$ 是任意解，拆分方程要求 $z\sigma=a$、$x\sigma=g(a)$、$y\sigma=w\sigma$。因此 $\theta;\sigma=\sigma$：在列出的三个变量上由这些等式给出，在其他变量上由 $\theta$ 恒等给出。故 $\theta$ 最一般，$w$ 可继续代入任意项。也可选择反向消去 $w$，这时留下的是等价的另一个自由参数 $y$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 若 $\sigma$ 解第一表，则由 $x\sigma=g(y\sigma)$ 和 $y\sigma=f(x\sigma,a)$ 得
$$
y\sigma=f(g(y\sigma),a).
$$
右边以 $y\sigma$ 为真子项，其节点数比左边大，在有限项中不可能。按定理 4.5 消去 $x$ 后得到 $y=f(g(y),a)$，同样会因为出现检查失败。第二表的两端顶端分别是不同的符号 $f,g$，代换只改变量叶子而不能使它们的顶端相同。所以第二表也无解，但没有出现循环，它是符号冲突。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 若 $\theta,\eta$ 都是 MGU，则 $\eta$ 是合一子，由 $\theta$ 的最一般性写成 $\eta=\theta;\alpha$；反过来，由 $\eta$ 的最一般性也有 $\theta=\eta;\beta$。对题中的 $\theta=\{x\mapsto y\},\eta=\{y\mapsto x\}$，逐变量算得 $\theta;\eta=\eta$、$\eta;\theta=\theta$：前一个复合把 $x,y$ 都放到 $x$，后一个把两者都放到 $y$，其余变量保持不变。两者各自是 MGU，因为对任一合一子 $\sigma$，$x\sigma=y\sigma$ 保证 $\theta;\sigma=\sigma=\eta;\sigma$。

令 $\gamma=\{x\mapsto a,y\mapsto a\}$。它确实使方程两边都成为 $a$，但对任意 $\rho$，有 $x(\gamma;\rho)=a$，而 $x\theta=y$。因此合一子 $\theta$ 不能从 $\gamma$ 继续代入得到，$\gamma$ 不是 MGU。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 若每个输入变量 $x$ 的像 $x\theta$ 都是闭项（不含变量），则任意合一子 $\sigma=\theta;\rho$ 都满足 $x\sigma=(x\theta)\rho=x\theta$，因为代换不改变闭项。反过来，若某个 $x\theta$ 含变量 $v$，取一个未出现在该项里的新变量 $u$，令 $\rho=\{v\mapsto u\}$。$\theta;\rho$ 仍是解：经 $\theta$ 已相同的两棵树，再应用同一代换后仍相同。但 $x(\theta;\rho)$ 在原先某个 $v$ 的位置变成了 $u$，不同于 $x\theta$，所以输入变量的值并不由方程唯一确定。这也覆盖空输入变量集：两边的逐变量条件都真。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 把第二条规则改名写为 $f(y,b)\to y$。两个根的合一方程为 $f(a,x)=f(y,b)$，拆分后得 $y=a,x=b$，这是一个 MGU。临界峰为
$$
b\ \longleftarrow\ f(a,b)\ \longrightarrow\ a.
$$
若对调规则顺序，只会反转这一对。每条规则自己的根放置都给相同的两端；真非变量子项是常量 $a$ 或 $b$，不能与任何规则的 $f$ 顶端合一。因此除次序外，上面是唯一非平凡临界对。$a,b$ 都是正规形且不相等，故不局部汇合。

若强行共用一个变量，错误地求 $f(a,x)=f(x,b)$，会同时要求 $x=a$、$x=b$，从而以为没有重叠。但真实的两次匹配分别在第一条规则代入 $b$、在第二条代入 $a$；两次选择本来独立，改名正是为了保留这一点。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 改根得到 $k(g(b),g(b),g(b))$，依次在三个子项内部做 $b\to a$：
$$
k(g(b),g(b),g(b))\to_R k(g(a),g(b),g(b))
\to_R k(g(a),g(a),g(b))\to_R k(g(a),g(a),g(a)).
$$
先改左支得到 $h(g(a),g(b))$。此时根不匹配，因为两个输入不同。先在右支做 $b\to a$，得到 $h(g(a),g(a))$，再改根即得 $k(g(a),g(a),g(a))$。若外规则改成 $h(x,x)\to c$，先改根的路径已经到 $c$，后面零步；先改左支的路径仍须先同步右支，再改根，才能到 $c$。这是右边丢弃输入时的接合方式。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 每次把两层 $f$ 换成一层 $g$，在任意代换实例和上下文中都减少一个节点，故终止。取副本 $f(f(x))\to g(x)$ 和 $f(f(y))\to g(y)$。非根的唯一非变量位置是第一层子项 $f(x)$，与第二份左边合一给 $x=f(y)$。于是临界峰为
$$
g(f(y))\ \longleftarrow\ f(f(f(y)))\ \longrightarrow\ f(g(y)).
$$
两端不同，且没有一处以两层连续的 $f$ 为头，均已是正规形。所以此对不可合，系统不局部汇合，当然也不汇合。即使规则表只有一条，也不能省去同一规则在不同位置的重叠。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 从 $t\to_R^*N(t)$ 与命题 5.2 得 $t\sigma\to_R^*N(t)\sigma$。再归约到 $N(N(t)\sigma)$；该项是从 $t\sigma$ 可达的正规形，唯一性给出题中的等式。

对只有 $g(a)\to b$ 的系统，每步严格减少节点数，临界对只有同一规则根位置的平凡对（真子项是常量 $a$），所以由临界对引理和 Newman 引理，该系统终止且汇合。取 $t=g(x)$、$\sigma=\{x\mapsto a\}$。模式 $g(a)$ 不能匹配 $g(x)$，因而 $N(t)=g(x)$。此时 $N(t)\sigma=g(a)$，但 $N(t\sigma)=b$，说明代入可能新造出可改写的子项。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 给 $f$ 计重 $2$，给 $g,h$、常量与变量各计重 $1$，树重为各节点的和。前两条各把一个重为 $2$ 的节点换成重为 $1$ 的节点，其他部分相同；后两条各删除一个重为 $1$ 的一元节点。因此每步都严格减重，系统终止。

在这个符号表上，任一不含变量且不是 $a$ 的有限项都是有限个一元符号裹着 $a$。最里层若是 $g(a)$ 或 $h(a)$ 就能直接改；若是 $f(a)$ 也能改。故 $a$ 是唯一的闭项正规形。所有闭项的后继仍闭，终止性保证从每个闭项和其每个后继都能归约到 $a$。

但在含变量项 $f(x)$ 处，有两条根步去往 $g(x)$、$h(x)$。在重写目标上看，$x$ 是已经写在树上的变量，不是待求的子项；$g(a)$ 和 $h(a)$ 不能分别匹配这两棵开项。两端都是不同的正规形，不能接合。因此全体项上的系统不局部汇合。只检查闭项会漏掉这个含自由变量的临界对；它的闭实例能接合，并不推出这个对本身能接合。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 两个系统的左边均左线性。对 $R_1$，在根位置比较不同规则时必须合一 $a,b$，但这两个常量不同。各条左边的非根非变量位置只给常量 $a$ 或 $b$，也不可能与以 $f$ 为根的另一左边合一。因此只有同一规则的根处自重叠，$R_1$ 正交。

对 $R_2$，第一条左边的真子项 $g(x)$ 与第二条左边 $g(a)$ 可用 $x\mapsto a$ 合一。具体峰为
$$
h(a)\ \leftarrow_R\ f(g(a))\ \to_R\ f(b).
$$
左端的根是 $h$，下面只有常量 $a$，没有可改位置；右端的根虽然是 $f$，参数是 $b$ 而非形如 $g(u)$，下面也没有可改位置。两端是不同正规形，不能接合。所以 $R_2$ 不正交，实际也不汇合。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 改根 $\varepsilon$ 得 $p(c,c)$；同时改位置 $1$、$2$ 得 $f(d,d)$。第一侧接着在 $p(c,c)$ 的位置 $1$、$2$ 同时用 $c\to d$，第二侧在 $f(d,d)$ 的根 $\varepsilon$ 用 $f(x,y)\to p(x,x)$，均得 $p(d,d)$：
$$
p(c,c)\ \Rightarrow_R\ p(d,d)\ \Leftarrow_R\ f(d,d).
$$
在原项中，位置 $1$ 是 $x$ 的代入项，改根后它的两个副本在 $p$ 的两个参数位置；位置 $2$ 则是 $y$ 的代入项，右边没有 $y$，所以没有要补做的副本。虽说原项两个参数都等于 $c$，复制关系由规则使用的变量和位置决定，而不是由子项外观决定。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 两个左边的根分别是 $k$ 和 $b$，不能合一。$k(x,x)$ 的两个真子项都是变量；$b$ 没有真子项，所以没有非根的非变量重叠。除了同条规则在根和自己的比较，没有定义 6.1 排除的重叠。但 $x$ 在 $k(x,x)$ 中重复，系统不是左线性的。

考虑 $a\Leftarrow_R k(b,b)\Rightarrow_R k(c,b)$：第一步改根，第二步只改位置 $1$。从 $a$ 出发只能做空步。$k(c,b)$ 的根不匹配 $k(x,x)$，唯一可改位置是 $2$；在一次平行步以内，只能得到 $k(c,b)$ 或 $k(c,c)$，不能得到 $a$。这证实菱形失败。普通多步则可从 $k(c,b)$ 先到 $k(c,c)$、再改根得 $a$。缺少左线性时，改变重复参数的一份会暂时破坏根的匹配，不能直接接上一个根步。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 左边 $e(x),c,d$ 均左线性，根两两不同；$e(x)$ 的唯一真子项为变量，另外两条没有真子项。因此系统正交。$e(c)$ 可一步改根到 $a$，或把参数改成 $d$ 得到 $e(d)$；同理 $e(d)$ 可改根到 $a$，或回到 $e(c)$。$a$ 没有后继。这个三点集合对所有这些后继都封闭，且每个点确实从源项可达，因此是全部可达项。

唯一可达正规形是 $a$。一直在参数位置改写，则有 $e(c)\to_R e(d)\to_R e(c)\to_R\cdots$，从未选择根。尽管这条路径不停止，每个端点仍然可以随时用根规则到达 $a$，而端点若已经是 $a$ 就走零步。这与正交汇合一致。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 把混合路径写成 $u=t_0,t_1,\ldots,t_n=v$。对每个 $i$ 归纳构造 $w_i$，使 $u\to^*w_i$ 和 $t_i\to^*w_i$；初始取 $w_0=u$。若下一步正向，即 $t_i\to t_{i+1}$，对从 $t_i$ 到 $w_i$ 与到 $t_{i+1}$ 的两条路径用汇合，得它们的共同后继 $w_{i+1}$。由路径拼接，它也是 $u$ 的后继。若下一步反向，即 $t_{i+1}\to t_i$，则直接沿此步接上 $t_i\to^*w_i$，取 $w_{i+1}=w_i$。故末项 $w_n$ 为所求共同后继。

反之，若 $u\to^*w$、$v\to^*w$，沿第一段正走、沿第二段反走，得到混合路径。对正交系统由推论 6.5 可用这一结论。正规形只能通过空步走到自己，因此两个正规形的共同后继必须分别等于它们，二者相同。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 定义符号是 $f,g$。两条规则 $f(0)\to0$、$g(y)\to y$ 的右侧分别是构造常量和变量，没有根为定义符号的子项。$g(f(x))$ 中，根处 $g(f(x))$ 和位置 $1$ 处 $f(x)$ 都符合条件，所以两对为
$$
f^\sharp(s(x))\to g^\sharp(f(x)),\qquad
f^\sharp(s(x))\to f^\sharp(x).
$$
只抽根会漏掉第二对，即固定写在外层 $g$ 参数中的递归调用。

把 $0$ 解释为 $0$，$s(t)$ 解释为 $t+1$，$f(t)$ 与 $g(t)$ 均解释为 $t$；原规则的两端依次比较 $0=0$、$x+1\ge x$、$y=y$。再取 $f^\sharp(t)$ 的值为 $t+1$，$g^\sharp(t)$ 的值为 $t$，两对分别比较 $x+2>x$、$x+2>x+1$。这些函数都非减，故命题 7.4 保证终止。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 第一条右边只有内层 $g(x)$ 以定义符号为根，第二条右边只有整个 $f(x)$ 符合条件，得到
$$
f^\sharp(x)\to g^\sharp(x),\qquad g^\sharp(x)\to f^\sharp(x).
$$
固定每一对都代入 $x=a$，交替使用两对，上一对的右边与下一对的左边相同，所以每处串接为零步。普通路径对应于
$$
f(a)\to c(g(a))\to c(f(a))\to c(c(g(a)))\to c(c(f(a)))\to\cdots.
$$
每两步增加一个外层 $c$，没有回到同一个整项。无限链只重复了负责继续改写的子项形状，并不要求整棵树重复。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 设图有 $N$ 个顶点。一条含 $k$ 个对的链，每个对提供一条有向边；上一对的右根在串接中不能改变，故必是下一对的左根。因此这些边首尾相接成为一条长 $k$ 的有向走法。若有重复顶点，截出两次出现之间的非空闭走法；在闭走法中再取最短的非空闭片段，就得到有向环。若无环，每条这样的走法就有 $k+1$ 个不同顶点，所以 $k\le N-1$。当 $N=0$ 时根本没有非空链。由长度上界和定理 7.3，系统终止。

反例是正文例题 7.5 的加法系统：唯一一对 $\operatorname{add}^\sharp(s(x),y)\to\operatorname{add}^\sharp(x,y)$ 给出图上的自环。但命题 7.4 的自然数解释证明它没有无限依赖链。根标签相同只表明有可能串接，并未记录串接需要匹配的参数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 定义符号为 $f,g$。第一条规则给出 $f^\sharp(a)\to f^\sharp(g(a))$ 与 $f^\sharp(a)\to g^\sharp(a)$；第二条右边是常量 $a$，没有依赖对。重复第一对，每次在它的右端的参数位置用原规则 $g(a)\to a$，有
$$
f^\sharp(g(a))\to_R f^\sharp(a).
$$
这正是下一次使用第一对之前的串接。它构成无限链，原系统有 $f(a)\to_R f(g(a))\to_R f(a)$ 的循环。

如果只看端点完全相等，两个可能的右端是 $f^\sharp(g(a))$ 和 $g^\sharp(a)$，都不等于唯一的左端 $f^\sharp(a)$。于是会误以为连两个对都无法串接，进而错判终止。实际可改的是保留了根标记的项的参数，不需要在根处应用原规则。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 定义符号为 $a,m$。两条首参数为 $0$ 的规则，其右侧没有根为定义符号的子项；在两条后继规则中抽取可得
$$
\begin{aligned}
a^\sharp(s(x),y)&\to a^\sharp(x,y),\\
m^\sharp(s(x),y)&\to a^\sharp(y,m(x,y)),\\
m^\sharp(s(x),y)&\to m^\sharp(x,y).
\end{aligned}
$$
解释原符号 $0,s,a,m$ 分别为 $0$、$t\mapsto t+1$、$(t,u)\mapsto t+u$ 和 $(t,u)\mapsto tu$。原规则两边均相等：分别核对 $0+y=y$、$(x+1)+y=1+(x+y)$、$0y=0$、$(x+1)y=y+xy$。各函数在自然数上逐坐标非减。

再取 $a^\sharp(t,u)$ 的值为 $t$，$m^\sharp(t,u)$ 的值为 $t+u$。三条依赖对分别给出 $x+1>x$、$x+1+y>y$、$x+1+y>x+y$，对所有自然数赋值都成立。这两个函数也逐坐标非减，因而是命题 7.4 所需证书。若把 $m^\sharp$ 也解释成只看第一参数，第二个对就会要求任意 $x,y$ 都满足 $x+1>y$，不能用来统一证明。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 依原规则顺序，前三条给
$$
P_1:f^\sharp(s(x),y)\to f^\sharp(x,s(s(y))),\quad
P_2:f^\sharp(0,y)\to g^\sharp(y,y),\quad
P_3:g^\sharp(x,s(y))\to g^\sharp(s(s(x)),y).
$$
最后一条没有依赖对。抽模板后，$P_1$ 的右端既与 $P_1$ 左端合一，也与 $P_2$ 左端合一；$P_2$、$P_3$ 的右端只可能接 $P_3$，且均可合一。因而 $\{P_1\}$ 与 $\{P_3\}$ 各含一个自环，$\{P_2\}$ 只在桥上。给 $0$ 赋值零、$s$ 取后继、原 $f,g$ 恒取零，四条原规则都不增。第一个含环分量用 $f^\sharp(x,y)=x$，给 $x+1>x$；第三个用 $g^\sharp(x,y)=y$，给 $y+1>y$。两分量内均不能有无限链，桥上的对不需严格下降。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 前两条规则分别给 $P:f^\sharp(x)\to F^\sharp(x,x)$ 和 $Q:F^\sharp(b,c)\to g^\sharp$（根 $g$ 定义在第三条规则左边）。取 $x=a$，右端可依次把左一份 $a$ 改为 $b$、右一份 $a$ 改为 $c$，得到真实串接
$$
F^\sharp(a,a)\to F^\sharp(b,a)\to F^\sharp(b,c).
$$
因此 $P\to Q$ 是必须保留的边。若将模板保成 $F^\sharp(x,x)$，与 $F^\sharp(b,c)$ 合一就要求 $x=b$ 与 $x=c$，因不同常量而失败。正确的模板是 $F^\sharp(x_1,x_2)$；独立填空准确保留了两份原始参数可以分别归约这一事实。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 依赖对为 $P:f^\sharp(a)\to f^\sharp(g(a))$ 与 $Q:f^\sharp(a)\to g^\sharp(a)$，从 $g(b)\to c$ 没有抽得依赖对。$P$ 右端模板是 $f^\sharp(z)$，与 $P$ 左端可合一，所以近似图有 $P$ 自环（也有 $P\to Q$）。但 $g(a)$ 已正规：根的规则只匹配 $g(b)$，且常量 $a$ 没有规则。故 $f^\sharp(g(a))$ 不能串接到任何左端 $f^\sharp(a)$，两条从 $P$ 出发的近似边都是假边。$Q$ 的标记根为 $g^\sharp$，而没有以此为左根的对，也无真实后续。真实图无边，所以由依赖对判据终止。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 两对是
$$
f^\sharp(s(x),y)\to f^\sharp(x,s(s(y))),\qquad
f^\sharp(x,s(y))\to f^\sharp(x,y).
$$
两轮都取原 $f$ 为恒零，$s$ 为后继；因此原规则均不增。第一轮设标记 $f^\sharp(x,y)=x$，第一对 $x+1>x$ 严降，第二对 $x=x$ 不增，可以删第一对。若第一轮就看第二坐标，第一对相当于 $y\to y+2$，违反不增。删第一对后，第二轮令 $f^\sharp(x,y)=y$，第二对给 $y+1>y$，故也可删去。最终没有能留下无限尾链的对，系统终止。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 第二条规则产生 $f^\sharp(k(a))\to f^\sharp(h(a))$ 和 $f^\sharp(k(a))\to h^\sharp(a)$。令 $a=0$，$k(x)=x+1$，$h(x)=x$，原 $f$ 恒为零，并取 $f^\sharp(x)=x,h^\sharp(x)=0$。第二条原规则两端解释都为零，两条依赖对都给 $1>0$。只核对它们就会误称系统终止。然而第一条原规则的解释是 $x\to x+1$，并非不增；实际串接 $f^\sharp(h(a))\to_R f^\sharp(k(a))$ 正由它完成，能把第一对无限接回自己。对应的普通归约在 $f(k(a))$ 与 $f(h(a))$ 之间循环。是否出现在同一个依赖图分量，不能决定一条原规则是否需要核对。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 从 $f(b)$ 出发，反复在最内层那份 $f(b)$ 上使用第二条普通规则，给
$$
f(b)\to s(f(b))\to s(s(f(b)))\to\cdots .
$$
但 $f(b)$ 的真子项 $b$ 可由第一条规则改写，因此任何位置上的这种 $f(b)$ 都不是最内可改位置，第二条规则永不能在最内归约中使用。唯一可能的最内步 $b\to c$ 使整项的 $b$ 出现次数减少一，所以任意有限初项的最内归约都终止。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 普通归约允许直接在根用 $f(x)\to b$，所以 $f(a)\to b$；$b$ 没有任何可改项，故这是一条正规化路径。若取最内步，根 $f$ 处的唯一参数含有更深的 $a$，根步不允许。改写这一份 $a$ 只会把它裹进一层 $c$，仍留下一个最内位置，于是
$$
f(a)\to_{\mathrm i}f(c(a))\to_{\mathrm i}f(c(c(a)))\to_{\mathrm i}\cdots .
$$
普通正规化只要求存在一条到正规项的路径，并未保证限制策略后还允许那条路径。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 唯一依赖对为 $f^\sharp(s(x))\to f^\sharp(x)$，因为 $h$ 的右端根为构造符号 $s$，内部只有变量；$f(0)$ 的右端也不含定义符号。实际最内路径为
$$
f(h(h(0)))\to_{\mathrm i}f(h(s(0)))\to_{\mathrm i}f(s(s(0)))
\to_{\mathrm i}f(s(0))\to_{\mathrm i}f(0)\to_{\mathrm i}0 .
$$
第一次用 $h$ 时参数 $0$ 正规；第二次用 $h$ 时参数 $s(0)$ 正规。之后每次 $f$ 归约的参数都是仅由 $s,0$ 构成的项，它们都正规，故根步全是最内的。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 第二条规则有对 $f^\sharp(g(x))\to f^\sharp(g(x))$ 与 $f^\sharp(g(x))\to g^\sharp(x)$。不论代换如何，左端实例都有可用 $g(x)\to a$ 改写的真子项，因此不符合最内依赖对的左端条件。直接看普通项也一样：能采用的最内步只有 $g(x)\to a$，它至少删除根的这个 $g$，并不引入新的 $g$，所以整项中 $g$ 的个数严格降低。有限项不能有无限这样的路径。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 只要当前项不是正规项，由引理 9.1 就可选一个最内位置实行一步，例如用固定的深度与位置顺序选，继续如此。假设排除了无限最内路径，故这条路径必有限步停下；停处不能有可改位置，否则还能取最内步。因此终点正规，而每一步最内步也是普通步，所求普通正规化路径存在。

这并不说明普通的每条路径都有限。例如 $a\to b,f(a)\to g(a),g(a)\to f(a)$ 的最内路径只能减少 $a$ 的次数，故对任一项都停；普通路径则可以从 $f(a)$ 开始在两个根的规则间反复循环。存在正规化路径与禁止任何无限路径，是两个量词不同的判断。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 先在两个内层分别使用右、左单位规则：
$$
((a\cdot e)\cdot(e\cdot b))\cdot c
\to(a\cdot(e\cdot b))\cdot c
\to(a\cdot b)\cdot c
\to a\cdot(b\cdot c).
$$
末步是向右结合。结果没有单位叶，且每个二元节点的左项都是字母，没有可匹配的左嵌套，所以正规。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 前式三个二元节点的左子树叶数为 $1,2,3$，故 $W=6$。后式三个左子树都是单叶，$W=3$。可在根处先用 $x=a\cdot b,y=c,z=d$，得到 $(a\cdot b)\cdot(c\cdot d)$，$W=1+2+1=4$，下降 $2$。再在根处用 $x=a,y=b,z=c\cdot d$，得到 $a\cdot(b\cdot(c\cdot d))$，下降 $1$。两次下降量各等于被移到右结合结构前方的 $x$ 的叶数。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 第一项一步归约成 $a\cdot(b\cdot a)$，第二项 $a\cdot(a\cdot b)$ 已正规。两棵树的第二个字母分别是 $b$ 和 $a$，语法上不同；定理 10.1 和 10.3 保证它们不能在给定等式下等价。也可直接用有序叶词 $aba$ 与 $aab$ 不同作为不变量证书。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 一条路线是 $((e\cdot e)\cdot a)\cdot e\to(e\cdot e)\cdot(a\cdot e)\to e\cdot(e\cdot(a\cdot e))$。仅剩结合规则时，这个右梳形已正规，且结合规则保存每个叶（包括 $e$）的有序串。没有 $e$ 的单位等式，不能因为符号恰叫 $e$ 就删去它。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 新规则把两个叶删成一个，故同一字典序度量仍严格下降，系统终止。从 $(a\cdot b)\cdot c$ 可以先改写内层，得 $a\cdot c$；也可先向右结合，得 $a\cdot(b\cdot c)$。两项都无单位、无左嵌套，也没有语法子项恰为 $a\cdot b$，所以均正规却不同。它们不可能汇合；添加一条仍能终止的规则没有保持正规形唯一性。

</div>

<div data-mb-solution="ch10-ex06-answer" data-mb-for="ch10-ex06">

**解 10.6。** 用一元符号串简写项，例如 $fgh$ 表示 $f(g(h(x)))$。三条输入等式先定向为 $fg\to g$、$gh\to k$、$kl\to m$。第一处分叉从 $fgh$ 开始，一边是 $gh\to k$，另一边是 $fk$，因此补 $fk\to k$。这条规则又在 $fkl$ 上与 $kl\to m$ 重叠，一边是 $kl\to m$，另一边是 $fm$，于是补 $fm\to m$。

用 $\leftrightarrow_E$ 表示由输入等式及上下文实例产生的单步正向或反向替换。两条补写规则各有原等式链
$$
fk\leftrightarrow_E fgh\leftrightarrow_E gh\leftrightarrow_E k,\qquad
fm\leftrightarrow_E fkl\leftrightarrow_E fghl
  \leftrightarrow_E ghl\leftrightarrow_E kl\leftrightarrow_E m.
$$
第二条链的 $fkl\leftrightarrow_E fghl$ 使用 $gh=k$，在其中以 $l(x)$ 代入 $x$。

五条左端为 $fg,gh,kl,fk,fm$，彼此不同；在根上只有同一规则的平凡重叠。比较第二字母与第一字母，真非变量重叠恰为 $fgh$ 和 $fkl$。前一个分叉在 $k$ 接合，后一个分叉在 $m$ 接合。每次改写都删去一个一元节点，故终止。原来三条等式的两端由对应的定向规则接合，因而定理 10.5 的条件全部成立。计算
$$
fghl\longrightarrow ghl\longrightarrow kl\longrightarrow m.
$$
$m$ 对应的树 $m(x)$ 正规，两项的正规形相同，所以它们在输入等式下等价。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 两个 $a$、一个 $c$，$e$ 不贡献次数。排序后词为 $aac$，右梳形为 $a\cdot(a\cdot c)$。$(a\cdot c)\cdot a$ 的字母次数与之逐字相同，故按定理 11.1 等价；有序词不同在这里不再是反证。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 第一目标按次数扣掉固定的一个 $a$ 之后，余下一个 $a$ 和一个 $b$，故 $X=a\cdot b$ 是唯一等价类。第二目标里没有 $a$，扣去模式固定的 $a$ 后次数为 $-1$，不存在地面项实现它；允许 $X=e$ 也不能删去一个固定字母。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 固定字母 $a$ 扣去后，第一目标的 $a,b$ 次数分别为 $2,2$，都可被重复数 $2$ 整除，所以 $X=a\cdot b$。第二目标扣固定项后为 $a$ 一次、$b$ 两次，$a$ 的次数不能平分给两个相同的 $X$，故没有匹配。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 增添幂等前，$a^2b^3$ 的计数不是 $ab$ 的计数，不等价；增添幂等后，二者支持集合都是 $\{a,b\}$，等价。令 $S_X$ 为所填项的支持。$a\cdot X=a$ 等价于 $\{a\}\cup S_X=\{a\}$，所以 $S_X=\varnothing$ 或 $\{a\}$，对应 $X=e$ 或 $X=a$ 两类，且两类因支持不同而不同。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 扣去固定 $c$ 后，多重集余下两个 $a$、一个 $b$。给 $X$ 的 $a$ 数有三种、$b$ 数有两种，乘起来有六种，剩下给 $Y$。全部为 $(e,a^2b),(b,a^2),(a,ab),(ab,a),(a^2,b),(a^2b,e)$。其中每组的两个词相乘并添 $c$ 都符合目标；两组只要 $X$ 计数不同，就不是同一带名字的赋值。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $yx>xy$（同长首字母 $y>x$），$yx>x$、$xx>x$（长度下降），故命题 12.1 适用。先改 $yx$ 得 $xyx+xx$，对 $xyx$ 再改内层 $yx$ 得 $xxy+xx$，故合计 $xxy+2xx$，最后为 $xy+2x$。先改 $xx$ 则直接得到 $yx$，再变为 $xy+x$。两式都不含可改写的词，差 $x$ 在任意域上都非零；即使特征二第一式简化成 $xy$，它和第二式仍不同。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 在原商里 $abc=(ab)c=bc=c$，也有 $abc=a(bc)=ac$，所以 $ac-c$ 已在原理想内，新规则不改变商。三个左边均为二字词，不存在真包含。末字母是 $b$ 的只有 $ab$，而以 $b$ 起头的只有 $bc$；没有以 $c$ 起头的左边，故仅有 $abc$ 的重叠。两条路是 $abc\to bc\to c$ 与 $abc\to ac\to c$，相合。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 都是长二的左边，重叠词只有 $xxx,yyy,yxx,yyx$。前两者改任一重叠平方就变为零。$yxx$ 可以先去掉 $xx$；也可先变 $-xyx$，再变 $xxy$ 并去掉 $xx$，两路都是零。$yyx$ 可先去 $yy$，或先变 $-yxy$、再变 $xyy$ 后去 $yy$。不可归约词必须先放所有 $x$ 再放所有 $y$，且两个指数各小于二。因此基是 $1,x,y,xy$，在特征二也不变。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 左处先改为 $(1-ab)ba$，右处先改为 $ba(1-ab)$，在各自剩下的原位置再代入，均得 $(1-ab)^2=1-2ab+abab$。此时 $abab=a(ba)b\mapsto ab-a^2b^2$，所以最终是 $1-ab-a^2b^2$，没有剩余 $ba$。两份早先的展开都保留了常数贡献，不能只追踪最长词 $abab$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $xxx$ 包含 $xx$，若用平方规则得到 $x$，若改整个词得到 $-x$。二者都无法继续，特征不为二时不同，故判据不满足。商中同时有 $x^3=x$ 和 $x^3=-x$，所以 $2x=0$、$x=0$；再用 $x^2=1$ 得 $1=0$。双边理想包含单位，因而是整个自由代数，而不是具有基 $1,x$ 的非零商。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 指标 $j=0,1,2,3$ 的系数依次为 $1$、$3\cdot4=12$、$3\cdot4\cdot3=36$、$4\cdot3\cdot2=24$。故
$$
D^3X^4=X^4D^3+12X^3D^2+36X^2D+24X.
$$
特征三时后三个系数都是零，留下 $X^4D^3$，这是一个非零正规基元；不应因多项式表示的 $D^3$ 恰好作用为零就把它从抽象代数中删掉。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 取 $m=n=2$ 的正规排序，$D^2X^2=X^2D^2+4XD+2$，所以交换子是 $4XD+2$。作用在 $1$ 上，左式对应 $(z^2)''-z^2(1'')=2$，右式也为二。作用在 $z^3$ 上，左式是 $(z^5)''-z^2(z^3)''=(20-6)z^3=14z^3$，右式给 $(4\cdot3+2)z^3$，相同。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** $DX^2=X^2D+2X$，故 $T=X^2D^2+2XD+X$。在 $z^N$ 上得到
$$
\bigl(N(N-1)+2N\bigr)z^N+z^{N+1}.
$$
正规基元 $X^2D^2$ 和 $XD$ 分别增加两阶再减少两阶、增加一阶再减少一阶，净变化相同，所以对同一个单项式测试时都乘在 $z^N$ 上；但其依赖 $N$ 的多项式分别是二次和一次，不是同一个算子。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** $X^3$、$D^3$ 的两个指数都被三整除，故在中心。$XD$ 的两个指数均不满足，$X^2D^3$ 的 $X$ 指数也不满足，故后两者不在中心。多项式上 $D^3$ 恒作用为零，所以 $D^3$、$X^2D^3$ 都不可见。$X^3$ 作用在 $1$ 得 $z^3$，$XD$ 作用在 $z$ 得 $z$，故另两个都不是零算子。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 先从 $m$ 个标签中挑 $j$ 个微分因子，再从 $n$ 个标签中挑 $j$ 个乘法因子，有 $\binom mj\binom nj$ 种。两个选中的集合之间要选一个双射，乘 $j!$，总数也就是 $\binom mj n^{\underline j}$。$m=2,n=3$ 时从 $j=0$ 起分别为 $1,6,6$；对应 $D^2X^3=X^3D^2+6X^2D+6X$。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** $a=b$ 允许合并 $f(a),f(b)$，又有 $f(b)=c$，故第一问成立。登记 $f(c)$ 后三类分别为 $\{a,b\}$、$\{f(a),f(b),c\}$、$\{f(c)\}$。取三元素 $A,C,D$，令 $a=b=A,c=C,f(A)=C,f(C)=D,f(D)=D$，便满足前提且 $f(c)=D\ne C=c$。这是把有限项类直接补成总函数的例子。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 取模型 $\{0,1\}$，令 $a=0,b=1$，且 $f(0)=f(1)=0$。所以函数值相同，但参数不同。算法只能将参数同类作为同余合并的前提，不能拿函数值相同反向使用；否则这个反模型会被错误排除。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 先记录前提的 $a=b$ 与 $g(b,c)=d$。以 $a=b$ 和 $c=c$ 作两个参数的等式，合并 $g(a,c)$ 与 $g(b,c)$，所以 $g(a,c)$ 与 $d$ 同类。再比较同一外层函数 $f$ 的两个参数，得 $f(g(a,c))=f(d)$。所有中间项都在前提或查询的子项集合内。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 只记顶层时，$f(f(a))$ 与 $f(f(b))$ 的参数 $f(a),f(b)$ 无法在分割中查到，故无法据参数等式合并，即使已有 $a=b$。补上全部子项后，先从 $a=b$ 得 $f(a)=f(b)$，再推出外层等式，查询便被识别。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 合并前提后深度零的两项相等；同步一轮只能从开始时深度 $j-1$ 的相等推出深度 $j$ 的相等。没有跨深度的前提，而同余给两项各增加一层，故不会混出不同深度的合并。于是恰需 $r$ 轮把深度 $r$ 处合并。最终类是 $\{f^j(a),f^j(b)\}$，$0\le j\le r$。原位更新的一次扫描不必等同于这里定义的一轮。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 由前提 $a=b$ 应用 $f$ 的同余，得 $f(a)=f(b)$；与输入 $f(b)=c$ 作传递得 $f(a)=c$；再应用 $g$ 的同余得 $g(f(a))=g(c)$，直接违反不等式。证书的叶子就是两条输入等式，中间两个同余节点之间有一个传递节点。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 符合前提的类可以取 $\{a,b\}$、$\{c\}$、$\{f(c),d\}$、$\{f(a)\}$，后两个类不同。取四元素 $A,C,D,F_0$，常量解释为 $a=b=A,c=C,d=D$，函数取 $f(A)=F_0,\ f(C)=D$；在另外两个输入上任取值，例如都为 $D$。此时 $F_0\ne D$，三条约束同时成立。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 假如析取的第一支 $a=b$ 为真，同余给 $f(a)=f(b)$，与第一条不等式冲突。第二支 $c=d$ 若真，则同余给 $g(c)=g(d)$，与第二条不等式冲突。析取为真至少需要一支为真，但两支各自都不可满足，因此全式不可满足。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** $\{a=b,b=z,a\ne z\}$ 与 $\{a=c,c=d,d=z,a\ne z\}$ 各由一条等式链推出 $a=z$，故均不可满足。删掉不等式后可以让所有常量相等；从任一链删掉一条边后，等式图中 $a,z$ 分居不同的连通分量，可给不同分量不同值，从而其余文字有模型。两份都是按包含极小的冲突，但有三条和四条之差。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 深度零是 $a=b$。每一步，从 $s_j=t_j$ 在 $F$ 的两个位置各用一次，得到 $s_{j+1}=t_{j+1}$。共享时两个位置引用同一前层证明，整个证明图由一个前提节点与 $r$ 个同余节点组成，共 $r+1$ 个。若每次展开时都复制两个子证明，长度递推为 $N_{j+1}=1+2N_j$、$N_0=1$，这棵逐层复制的证明树共有 $2^{r+1}-1$ 个节点。比较的是这两种表示，而非声称任何其他证明树都有这个下界。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** 状态取 $0,1$，常量 $a,b$ 分别给 $1,0$，令 $\delta_f(u,v)=u+v\bmod 2$，接受态为 $0$。根状态按结构归纳就是 $a$ 叶数模二。两态都可达，且 $a,b$ 被空洞本身区分，所以任一确定性自动机至少需两态。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 状态是两个叶数的奇偶对，常量 $a,b$ 给 $(1,0),(0,1)$，$f$ 逐分量相加模二，接受 $(0,0)$。$a,b,f(a,b),f(a,a)$ 已实现四种状态。若选择两个不同状态 $u,v$，取任一状态为 $u$ 的树 $t_u$。上下文 $f([\;],t_u)$ 把 $u$ 送到 $u+u=0$，却把 $v$ 送到 $v+u\ne0$，故四态两两不可合并，确为最小。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 给每个子树存三个布尔位：是否恰为 $a$，是否以 $g$ 为根，是否已有目标实例。第一位仅在节点为常量 $a$ 时为真；第二位只看根符号；第三位是在任一孩子第三位为真、或当前为 $f$ 且左孩子第二位和右孩子第一位都真时为真。接受第三位为真。$f(g(b),a)$ 根上直接有实例，接受；$g(f(g(a),b))$ 的唯一 $f$ 节点右孩子是 $b$，没有实例，不接受。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 对 $m\ne n$，取上下文 $C_n[\;]=f([\;],g^{2n}(a))$。填 $g^n(a)$ 得语言中的树，填 $g^m(a)$ 不在语言中，因为右孩子的指数若与左孩子指数相配，须等于 $2m$，而 $2m\ne2n$。因此 $\{g^n(a):n\ge0\}$ 内所有项都属于不同同余类，定理 16.2 排除有限自动机。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** $a$ 的状态为 $\{p\}$，$g(a)$ 的为 $\{p,r\}$，$f(a,a)$ 没有任何可用转移而得空集，$f(a,g(a))$ 可用 $(p,r)$ 而仅得 $\{r\}$。原机接受含 $r$ 的子集；补集应接受所有不含 $r$ 的子集，包括 $f(a,a)$ 的空集，若省略便会遗漏这个原本未被接受的项。把缺失转移当作一个显式沉没态，效果就是补回空集。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 初始机取旧终态 $q_{\rm fin}$，转移 $a\to q_{\rm fin}$。新符号转移为 $a\to[a]$ 与 $f([a])\to[f(a)]$。因 $a$ 初轮可到达 $q_{\rm fin}$ 与 $[a]$，加入 $[f(a)]\rightsquigarrow q_{\rm fin}$ 和 $[f(a)]\rightsquigarrow[a]$。空边不以 $[a]$ 为起点，不能让常量 $a$ 到达 $[f(a)]$，故没有别的新边。第一个空边使一次扩张到达终态，第二个允许子树重复扩张；结果接受恰好 $\{f^n(a):n\ge0\}$。也可直接看重写唯一可能的位置始终是最底的 $a$，每步恰多一层 $f$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 写旧转移 $a\to q_a,c\to q_c,f(q_a,q_c)\to q_{\rm fin}$。第一轮因 $a$ 已到达 $q_a$，加 $[b]\rightsquigarrow q_a$；该轮开始时 $b$ 还不能供旧转移作左孩子，所以不能用第二条规则给 $q_{\rm fin}$ 加边。第一轮也已可加 $[d]\rightsquigarrow[f(b,c)]$，因为新状态 $[f(b,c)]$ 原本就识别该项，但这不是通往旧终态的边。第二轮开始时 $b$ 能到达 $q_a$，于是 $f(b,c)$ 到达 $q_{\rm fin}$，第二轮才加所问的边。三项 $f(a,c),f(b,c),d$ 依次可达，且最后的 $d$ 无法再重写，这就是全部后代。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 翻转后是 $c\to b,b\to a,c\to f(c)$。从 $c$ 可先在最底的 $c$ 上增加任意层 $f$，再将底叶保留为 $c$ 或改为 $b,a$。一旦改为 $b$，不能再新增 $f$；随后至多把 $b$ 改成 $a$。不存在引入 $d$ 的反向规则，各项也只有一个叶片。故全部祖先为 $\{f^n(a),f^n(b),f^n(c):n\ge0\}$，其他项没有反向路径。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 取状态 $q$ 表示 $f^n(a)$，状态 $q'$ 为终态，转移 $a\to q,f(q)\to q,g(q)\to q'$ 即识别初始语言。每棵起始树只在根含 $g$，重写得到 $h(f^n(a),f^n(a))$ 后不再含 $g$。若全部后代可识别，与「根为 $h$」这一可识别语言相交，就会得到可识别的 $\{h(f^n(a),f^n(a)):n\ge0\}$。但不同的 $f^m(a),f^n(a)$ 可通过 $h([\;],f^n(a))$ 区分，故同余指数无穷，矛盾。规则左端虽没有重复变量，右端复制同一个任意子树已足以破坏后代的可识别性。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 从 $a$ 可保持原项、到达 $b$，或者走 $a\to c\to e$，后代集合为 $\{a,b,c,e\}$；从 $d$ 只能沿 $d\to c\to e$，后代集合为 $\{d,c,e\}$，所以共同后代为 $\{c,e\}$。其中 $c$ 仍匹配左端 $c$，$e$ 不匹配任何左端，因此共同正规形只有 $e$。定理 17.1 不要求终止，并允许有限状态图中的自环；$b\to b$ 虽不改变项，仍是合法一步且使 $b$ 匹配左端，所以 $b$ 可约。

</div>

## 第十八章

[返回第十八章习题](18_polynomial_interpretations_and_exact_orientation_checks.md#习题)

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 写 $P_D(x)=c+ax$，则规则的差为 $(c-1)+(a-2)x$。要在全体自然数赋值上严格正，必须 $c-1\ge1$、$a-2\ge0$，所以最小常项与最小斜率都为二。二者同时取到时，差恒为一，且 $P_D$ 对参数严格递增。第二章的固定符号权重在这个例子里失败，不妨碍用依赖孩子值的解释找到另一份证书。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 固定 $y$，$P_m$ 对 $x$ 的斜率为 $2y+2\ge2$；固定 $x$，对 $y$ 的斜率为 $2x+1\ge1$，均严格递增。代入递归规则得
$$
P_m(x+1,y)=2xy+2x+3y+3,\qquad
P_a(y,P_m(x,y))=2xy+2x+3y+2.
$$
解释差恰为一，对任何自然数实参都成立。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 对相邻自然数，$(x+1)^2+1-(x^2+1)=2x+1\ge1$，所以 $P_F$ 严格递增；$P_G$ 也显然严格递增。方向差 $x^2-x+1=x(x-1)+1$ 在 $x=0$ 时为一、在 $x\ge1$ 时不小于一，故能通过全赋值判据。差的一次系数为负一；仅接受各个系数非负的检测，会在这项上拒绝，但那种检测本来就只是多项式情形的充分条件。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 写 $P_a(u,v)=a_1u+a_2v+c$、$P_m(u,v)=m_1u+m_2v+b$，各斜率为正整数。递归规则的左端解释 $P_m(x+1,y)$ 中 $y$ 的系数为 $m_2$；右端 $P_a(y,P_m(x,y))$ 中系数为 $a_1+a_2m_2\ge1+m_2$。差的该系数因此严格负，固定 $x=0$ 并让 $y$ 足够大，就使方向失败。这证明的是这一固定后继与仿射形式下的不可定向，不是系统本身不终止。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 数码 $\bar n$ 的解释是 $n$，所以起点解释为 $2pq+2p+q+1$，这是任一归约前缀的长度上界。对最内归约，每去掉 $p$ 的一层后继，先用一次乘法递归规则，再必须处理更内层的乘法；乘法基例用一步。回来后累计 $p$ 次 $a(\bar q,\text{数码})$，每次要 $q$ 步加法递归和一步加法基例，把数码增加 $q$。故最终是 $\overline{pq}$，总步数恰为 $(p+1)+p(q+1)=pq+2p+1$。从起点解释再减去终点解释 $pq$ 可得到更紧的 $pq+2p+q+1$ 上界，仍可比真实步数大。

</div>

## 第十九章

[返回第十九章习题](19_triangular_matrix_interpretations_and_polynomial_derivation_bounds.md#习题)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** 取 $u=(1,0)^\top$、$v=(0,0)^\top$，有 $u\succ v$，但 $Mu=Mv=0$。矩阵元素非负只能保证分量次序不反转，不能保证首坐标的减量还出现在输出首坐标中。命题 19.1 用 $(M_{f,i})_{11}\ge1$ 保证这个量不被抹去，而这里 $(M)_{11}=0$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 解释的第二坐标每次加一，第 $n$ 次时为 $n$；第一坐标第 $j$ 次增加 $j$，故为 $n(n+1)/2$。$P_f(z)-z=(z_2+1,1)^\top$，满足分量非负且首分量严格正，能定向该规则。因此解释给 $n(n+1)/2$ 的长度上界，实际每步只删一个 $f$，恰为 $n$ 步。这个区别说明定理的多项式次数是解释的统一保证，并不总等于某条规则的真实增长阶。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** $M=I+U_0$，其中 $U_0e_3=e_2$、$U_0^2 e_3=e_1$、$U_0^3=0$。于是 $M^j e_3=(\binom j2,j,1)^\top$。迭代从零开始累加这些向量，给 $f^n(a)$ 的解释
$$
\left(\binom n3,\binom n2,n\right)^\top .
$$
但对任意 $z$，$P_f(z)-z=(z_2,z_3,1)^\top$，首分量有可能为零（例如 $z=0$）。所以该解释不能认证 $f(x)\to x$ 的严格方向；只有增长公式并不足以证明规则符合判据。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 从外向内的三个 $f$ 分别位于三个、两个、一个 $g$ 的左侧，逆序对共 $3+2+1=6$。每一步消掉一个逆序对，正规形是 $gggfff(a)$，所以恰六步。按解释从内到外，向量依次变为 $(0,1),(1,1),(1,2),(3,2),(3,3),(6,3)$，初始项首坐标为六；正规形先解释里面三个 $f$（第二坐标始终零），再用三个 $g$ 得 $(0,3)$。解释差为六，与实际步数相同。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 解释差为 $(1+z_2,1+z_1)^\top$，各分量非负且首分量严格正，故确能定向。迭代从零向量开始，两坐标始终相同；记公共值为 $u_n$，则 $u_0=0,u_{n+1}=1+2u_n$，所以 $u_n=2^n-1$。参数矩阵的下三角位置 $(2,1)$ 为一，不是定理要求的上三角矩阵，因此这个指数值不与定理矛盾。实际规则仍每步删去一个 $f$，所以指数增长的是所给证书的解释，不是实际步数。

</div>

## 第二十章　字典路径序与项树的良基性

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

$D(x)\succ x$ 由子项规则成立。目标 $B(x,x)$ 有两个直接子项，但两者都是 $x$，因此“源项大于目标每个直接子项”只需同一个已成立的比较重复使用，并不要求为目标位置各找不同的源位置。由 $D>_{\mathrm{sym}}B$，根规则得到 $D(x)\succ B(x,x)$。推论 20.7 于是保证在任一位置、对任一实参的复制步都终止。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

取两个一元符号 $f>_{\mathrm{sym}}g$ 和变量 $x$。在删弱后的关系 $\succ'$ 中，$f(x)\succ' g(f(x))$ 可以直接由根优先序得到；反方向 $g(f(x))\succ' f(x)$ 由立即子项规则得到。两项不同，所以这是一条可以无限重复的严格循环。真正的根规则排除了第一步：它将要求 $f(x)\succ f(x)$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

令源项为 $s=F(S(x),y)$，目标为 $t=F(x,S(y))$。源项的直接子项 $y$ 是变量，既不等于 $t$ 也不能严格大于它。另一直接子项 $S(x)$ 也非 $t$；它的唯一直接子项 $x$ 不能大于或等于复合项 $t$，而其根符号 $S$ 比 $F$ 小，故 $S(x)$ 不能严格大于 $t$。所以源项的子项规则没有见证。

要用根规则只能比较同根 $F$ 的子项，且新约定下先比较第二个。左边 $y$ 与右边 $S(y)$ 不等，变量 $y$ 也不能严格大于 $S(y)$，因而失败。两条规则都失败，所要求的比较不成立。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

记 $\operatorname{Var}(t)$ 为项 $t$ 中的变量集合。对 $|s|+|t|$ 归纳。若 $s\succ t$ 由子项规则见证，取 $s_i\succeq t$。若相等，则 $\operatorname{Var}(t)=\operatorname{Var}(s_i)$；否则由归纳有 $\operatorname{Var}(t)\subseteq\operatorname{Var}(s_i)$。两者都推出 $\operatorname{Var}(t)\subseteq\operatorname{Var}(s)$。

若根规则见证，则 $t$ 有根符号，变量只能出现在它的子项中。源项 $s$ 严格大于每个直接子项 $t_j$，归纳给出 $\operatorname{Var}(t_j)\subseteq\operatorname{Var}(s)$，对 $j$ 取并即可。常元的并集为空也成立。特别地，$f(x)$ 的变量集合只有 $\{x\}$，不包含 $\{y\}$，不能严格大于 $y\ne x$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

记 $s=f(g(x),y)$。$s\succ x$ 和 $s\succ y$ 分别由真子项性质得到。又有 $g(x)\succ x$，所以 $s$ 与 $f(x,y)$ 的同根字典比较在第一个位置严格下降。和前两个子项的检查合用，根规则给出 $s\succ f(x,y)$。这恰是外层目标 $g(f(x,y))$ 的唯一直接子项；再用 $f>_{\mathrm{sym}}g$，得 $s\succ g(f(x,y))$。

</div>

## 第二十一章　嵌套 Ackermann 改写与步数下界

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

可把 $B$ 插入原有优先序，例如取 $A>_{\mathrm{sym}}B>_{\mathrm{sym}}S>_{\mathrm{sym}}0$。记 $s=A(S(x),S(y))$。$s\succ v$ 的依据仍是：$s$ 严格大于 $v$ 的两个子项 $S(x)$、$y$，并且同根比较中第一参数相等、第二参数满足 $S(y)\succ y$。由于 $B$ 的两个直接子项都是 $v$，根优先序给出 $s\succ B(v,v)$。另有 $s\succ x$，且第一个参数严格下降 $S(x)\succ x$，于是 $s\succ A(x,B(v,v))$。头两条规则的比较不变，推论 20.7 证毕。$B$ 是没有消去规则的新符号，不能把这个结论理解成仍计算同一个整数函数。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

第一行是 $a(0,n)=n+1$，故 $a(1,0)=a(0,1)=2$ 且每右移一步加一，得到 $a(1,n)=n+2$。第三行初值 $a(2,0)=a(1,1)=3$，每右移一步加二，所以该行头四项是 $3,5,7,9$，得到 $a(2,3)=9$。第四行初值 $a(3,0)=a(2,1)=5$，递推为
$$
a(3,1)=a(2,5)=13,\qquad
a(3,2)=a(2,13)=29.
$$
用的是前行闭式 $a(2,k)=2k+3$，没有抄出它的整条一元数码归约。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

仅在本解用普通整数代替写出来的数码。初始项为 $A(1,S(A(0,0)))$。先改写根可得
$$
\begin{aligned}
A(1,S(A(0,0)))&\to A(0,A(1,A(0,0)))\\
&\to S(A(1,A(0,0)))\\
&\to S(A(1,1))\\
&\to S(A(0,A(1,0)))\\
&\to S(S(A(1,0)))\\
&\to S(S(A(0,1)))\\
&\to S(S(2))=\overline4.
\end{aligned}
$$
先改写最内层则得到
$$
\begin{aligned}
A(1,S(A(0,0)))&\to A(1,2)\\
&\to A(0,A(1,1))\\
&\to A(0,A(0,A(1,0)))\\
&\to A(0,A(0,A(0,1)))\\
&\to A(0,A(0,2))\\
&\to A(0,3)\\
&\to \overline4 .
\end{aligned}
$$
每个箭头只替换一个子项；等号则是缩写的展开，不算一步。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

从这个起点出发，所有 $A$ 的第一参数始终是值不超过 $2$ 的数码。原因为：替换不能发生在数码内部；规则一不新增 $A$，规则二降低第一参数，规则三的新调用分别降低和保留原第一参数。于是规则三中 $x=\overline r$ 满足 $r\le1$，计数变化 $r-1\le0$。规则二也不增加 $S$，只有规则一每次增加一个 $S$。

初始项有 $n+2$ 个 $S$，唯一正规形 $\overline{2n+3}$ 有 $2n+3$ 个，净增 $n+1$。其余规则不增加该计数，所以规则一至少应用 $n+1$ 次。这一推论并未假设每步都选最内层。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

记源项 $s=A(S(x),S(y))$、目标 $t=A(x,A(S(x),y))$。对任意 $A$ 根的目标 $u$，$S(x)$ 和 $S(y)$ 都不能大于或等于它：根不同不能相等；子项规则只有变量可选，比较不过复合目标；根规则又因 $S$ 的优先序较低而失败。所以 $s\succ t$ 不能靠子项规则产生。

要靠根规则，两根相同，就需要从右边开始作字典比较。第一个待比位置上是 $S(y)$ 与 $A(S(x),y)$，不相等，且刚才已证明前者不能严格大于这种 $A$ 根的项。根规则也失败。失败的是特定参数优先顺序的判据，而非系统终止性；命题 21.2 已用左优先给出终止证明。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** 在有限集合上的任何无限序列必重复某个元素，所以有 $i<j$ 且 $a_i=a_j$，满足良拟序定义。对一个无限集合，例如 $\mathbb N$，按相等关系考虑序列 $1,2,3,\ldots$，没有这样的下标对，因此不是良拟序。但如果将 $\mathbb N$ 上的关系改成通常的 $\le$，这里恰是递增序列，而且任何坏序列都被迫严格下降，不可能无限延续。这说明良拟序是集合与比较关系共同具有的性质。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 对自然数通常的大小关系已知是良拟序。在给定的无限向量序列中，先根据引理 22.1 保留第一坐标递增的无限子序列；再只在该子序列中保留第二坐标递增的无限子序列。每次提取不破坏此前坐标已经具有的递增性。经过有限的 $d$ 次提取，所得无限序列在全部 $d$ 个坐标上都成对递增，因此任选其中较早与较晚两个向量，就有逐坐标 $\le$ 关系。这正是所需的好对。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** 字 $axb$ 中，第一个和第三个位置分别是 $a,b$，故递增下标 $(1,3)$ 给 $ab\preceq_*axb$。但两个长度为二的连续子串分别是 $ax$ 与 $xb$，其中没有 $ab$。对 $aba$ 与 $aabba$，可选下标 $(1,3,5)$，相应字母依次为 $a,b,a$。严格递增而不要求相邻，正是子序列序的定义。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** $aab$ 包含子序列 $ab$，所以凡包含 $aab$ 的字早已被禁止 $ab$ 的条件排除，它冗余。剩余两项 $ab,ac$ 意味着一旦出现过某个 $a$，后面便不能再有 $b$ 或 $c$。因此可设三个状态：初态表示尚无 $a$，允许读 $b,c$ 保持初态，读 $a$ 进入第二状态；第二状态只能读 $a$ 保持，读 $b$ 或 $c$ 进入拒绝态；拒绝态读任何字母都保持。前两个状态均接受，等价于允许字恰为 $\{b,c\}^*a^*$。这一有限过程不用保存已经读入的整段字。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** 若 $ab^ma$ 是 $ab^na$ 的连续子串，该子串必须包含目标中仅有的两个 $a$，它们恰在整个字的首尾；因此子串必须等于整个字，迫使 $m=n$。所以不同 $n$ 的字在连续子串关系下两两不可比，形成无限坏序列。在子序列序下，$m\le n$ 时保留两个端点及中间任意 $m$ 个 $b$，得到 $ab^ma\preceq_*ab^na$。这表明允许跳过中间字母不是 Higman 引理中可删掉的条件。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 两树的根均为 $a$，根匹配时孩子下标取 $(1,2)$。源的第一个孩子 $b$ 可下潜到目标第一棵子树 $a(b)$ 的唯一孩子 $b$，而源第二个孩子 $c$ 与目标第二棵子树 $c$ 直接匹配。故给出所需嵌入。目标的所有完整后代子树只有整棵 $a(a(b),c)$、$a(b)$ 及叶 $b,c$，其中并无 $a(b,c)$，所以此例并不是直接复制出的子树，必须利用略过节点的嵌入。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 目标的两棵直接子树均为单叶，不能嵌入有三个节点的源树（由引理 23.1 的节点数结论），故下潜不成立。根标签相同，根匹配需要两个孩子进入两个互异且顺序递增的目标分支，唯一选择为下标 $(1,2)$。但标签比较为相等且 $b\ne c$，第一个比较就不能成立。故有序嵌入失败。若不要求顺序，可以将源第一孩子 $b$ 送到目标第二位置，源第二孩子 $c$ 送到目标第一位置；实际上忘掉左右后它们是同一有根标签树。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 按目标节点数归纳。若通过目标一个孩子下潜，源的高度至多该孩子的高度，必小于目标高度。若根匹配，源各孩子的高度按归纳至多对应目标孩子高度，且叶本身的高度为一；非叶的高度是各孩子高度的最大值再加一。因此源高度总不超过目标高度。取同一标签 $a$ 构成单分支链 $t_1=a,\ t_{n+1}=a(t_n)$，其高度为 $n$。任何较短链可以反复下潜嵌到任一较长链内，可是一直添加新根的过程不会终止。这并不否定良拟序，因为良拟序禁止的是无穷序列中没有正向可比的一对，不禁止无穷递增。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 源的根标签为 $a$，所以经过若干次下潜后必须在目标某个标为 $a$ 的节点处作根匹配。两个源孩子都是叶 $b$，它们进入两个不同的直接子树分支；叶 $b$ 能在一个分支中嵌入当且仅当该分支某处有 $b$ 标签。因此禁止模式出现恰当且仅当目标存在一个 $a$ 节点，至少两个不同孩子的子树里分别有 $b$（按原左右顺序选这两个分支）。$a(c(b),b)$ 的根有两条这种分支，故包含模式；$a(c(b(b)))$ 虽然也有两个 $b$ 节点，但它们同在根的一条分支中，且没有另一个 $a$ 节点，故不包含该模式。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 给定任一无限序列的有根无序树，在每棵树内对各节点的孩子任意选一个排列，就得到有根有序树的无限序列。标签有限且按相等比较时为良拟序，定理 23.2 给出一对较早树到较晚树的有序嵌入。忘掉这些临时的左右次序后，原嵌入仍满足根标签比较、下潜和各源孩子分别进入不同目标分支的条件；因此它也是无序嵌入。由任意无序树无限序列都有这样一对，得到无序情形的良拟序。注意此论证只忘掉孩子的排列，并没有允许几个源分支重合为目标同一分支。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** $(2,2)$ 被 $(2,1)$ 和 $(1,2)$ 压住；$(1,3)$ 被 $(1,2)$ 压住。剩余 $(2,1),(0,4),(1,2),(3,0)$ 两两不可比，故为极小反链。尤其 $(0,4)$ 的总和比 $(3,0)$ 大，但其第一坐标少、第二坐标多，不能由较小总和的 $(3,0)$ 生成。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 按 $A$ 的三项顺序与 $B$ 的两项顺序，逐对最大值为 $(2,2),(3,0),(1,2),(3,1),(0,3),(3,3)$。删去被 $(1,2)$ 压住的 $(2,2)$，被 $(3,0)$ 压住的 $(3,1),(3,3)$，得到交集基 $\{(3,0),(1,2),(0,3)\}$。并集基为 $\{(2,0),(1,1),(0,2)\}$，见式 (24.2)。$(2,0)\in\uparrow A$ 却不属于 $\uparrow B$，因为不覆盖 $B$ 的任一元素；$(0,2)\in\uparrow B$ 但不覆盖 $A$ 的任一元素，所以反向包含也不成立。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 向量需满足 $x_1\le2$、$x_2\le3$，且 $x_1\le0$ 或 $x_2\le1$。两个最大盒上界是 $(0,3),(2,1)$，互不可比。两盒分别含四、六个点，交集最大盒上界 $(0,1)$ 含两个点，所以补集共 $4+6-2=8$ 个点。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 两项要求是 $(x_1=0\text{ 或 }x_2=0)$ 且 $(x_2=0\text{ 或 }x_3=0)$，合为 $x_2=0$ 或同时 $x_1=x_3=0$。因此最大盒上界分别是 $(\infty,0,\infty)$、$(0,\infty,0)$，既不互相包含又完整表示原条件。不能将两盒逐坐标取最大得到一个无界盒，那会允许 $(1,1,1)$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 若有无限严格上升链 $U_0\subsetneq U_1\subsetneq\cdots$，取 $x_i\in U_{i+1}\setminus U_i$。如果 $i<j$ 且 $x_i\le x_j$，因为 $x_i\in U_{i+1}\subseteq U_j$ 且 $U_j$ 向上闭，便推出 $x_j\in U_j$，矛盾。这样 $(x_i)$ 是坏序列，与 Dickson 引理矛盾。另一方面在一维，对任意 $m$ 可取 $\uparrow\{m\}\subsetneq\uparrow\{m-1\}\subsetneq\cdots\subsetneq\uparrow\{0\}$，严格上升数为 $m$。故没有仅凭维数的统一有限步数上界。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $(b-v)_+=(1,1,3)$，故极小前驱为 $x=(2,3,3)$。它满足 $x\ge u$，执行后得 $x-u+v=(4,1,5)$，恰为目标。若任一坐标减少一单位，仍可执行时最终对应坐标小于目标；若规则前件已不满足，则连执行本身都不允许。因此新的最小向量确实不能在任一坐标再减少。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 令 $l=\min(m,b)$，则 $A_m=\{(j,b-j):0\le j\le l\}$。证明：零步时只有 $(0,b)$；若 $j<b$，按唯一规则倒推 $(j,b-j)$ 得 $(j+1,b-j-1)$，而 $j=b$ 时倒推 $(b,0)$ 得 $(b+1,0)$，已被 $(b,0)$ 压住。新点与前面各点的总和同为 $b$ 且相异，故互不可比，归纳得式。稳定发生在 $m=b$，所有覆盖起点恰满足 $x_1+x_2\ge b$：必要性是规则保持总数，充分性是若 $x_2<b$ 可搬移 $b-x_2$ 个第一类符号，且总数条件保证足够；若已满足则零步。随着 $b$ 任意增大，饱和步数无固定维数的统一上界。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** $(0,1)$ 在第六步首次覆盖某极小基元，五步反链的三个元素 $(0,2),(1,1),(2,0)$ 均不被它覆盖；故最短六步。路径可取
$$
 (0,1)\to(2,0)\to(1,1)\to(0,2)
       \to(2,1)\to(1,2)\to(0,3).
$$
$(1,0)$ 在第七步反链首次被判可行，第六步反链 $(0,1),(2,0)$ 均不被它覆盖；故最短七步。从 $(1,0)$ 先变成 $(0,1)$，再沿上述路径即得七步。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 从一使用 $0\to4$ 一步到五，覆盖三。两条规则分别减二和加四，都保持奇偶性；从一出发永远为奇数，不能到精确等于二。对 $\uparrow\{3\}$，加四规则的最小前驱是 $0+(3-4)_+=0$，零也能一步到四，因此第一次前驱并入目标就得到全空间，极小反链为 $\{0\}$，以后稳定。这是覆盖集合结论，不能用于精确偶数目标的判定。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 只有输入零才有合法一步，并且其结果一属于目标，所以一步前驱恰是 $\{0\}$。零的任意更大自然数应在此集合中才向上闭，但一并不在其中，因此该性质失效。从 $x=0$ 可以到一，但对更大的 $z=1$ 无合法同规则一步，直接反驳引理 25.1 所需单调性。新增条件是要求某坐标精确等于零，而不是仅要求至少达到某下界；因此按公式 (25.2) 将所有更大输入自动纳入前驱会错误地给出全空间。只有删除该额外条件，原公式才适用。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 两张全标 $f$ 的图从任一个根开始，都只在根和串 $1,11,111,\ldots$ 上有位置，所有标签均为 $f$，所以两展开相同，节点数和回环长度无关。交替环的根仍标 $f$，第一轮只看根，不会将它与全标 $f$ 的根分开；第二轮读取位置 $1$，那里交替根展开得到 $g$，另两个根得到 $f$，所以最早第二轮分开。若改用交替环的 $g$ 作根，第一轮就因根标签不同而分开。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 第一轮两根的签名同是标签 $f$ 加上两个第零轮的公共类 $C_0$，即 $(f,C_0,C_0)$。第一轮中常量 $a,b$ 因标签不同已分到 $C_a,C_b$ 两类。第二轮两根的签名分别是 $(f,C_a,C_b)$ 与 $(f,C_b,C_a)$，因此分开。多重集 $\{\!\{C_a,C_b\}\!\}$ 只计每个类出现几回，看不到它们各占什么位置；这两式在位置 $1$ 的标签已经不同，不能因类别及重数相同而判等。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 取两个顶点 $v,w$，$v$ 标零元常量 $a$，没有槽；$w$ 标一元 $f$，唯一槽指回 $w$，也没有别的箭头。以 $v$ 作根，只读出根的常量 $a$，图虽有环但从它不能到达环。以 $w$ 作根，可不断走第一槽，所有 $1^n$ 的位置都在且标 $f$，故有无限分支。同一张图上的两种结论不冲突，展开是由“图及指定根”共同确定的，不是把所有图顶点都无条件扫一遍。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 从根走槽 $1$ 原先到达一个 $p$ 叶，替换后位置 $1$ 标 $h$、$11$ 标 $p$。先走槽 $2$ 回到原 $g$ 点，再走 $1$ 同样进入那个替换树，故 $21$ 标 $h$、$211$ 标 $p$。插入的 $h(p)$ 图本身不再执行同一次替换，里面的 $p$ 仍是元数零的叶。因此 $111$ 不存在，也不会沿第一槽反复得到新的 $h$。无限性仍来自反复走原来的第二槽。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 任一可达表示图的顶点 $v$ 都能从根沿某个位置到达，映到展开树在该位置的带根子树。这个映射不依赖所选位置，因为从同一顶点继续读总是同一展开；且所有带根子树都由某个位置出现，故映射满射。映射保根、保根标签，并把第 $i$ 个后继送到第 $i$ 个根下子树。用所有不同子树作图已经达到该下界，因此最少顶点表示的这个满射必为双射；其逆也逐槽保持结构，故任何两个最小表示都同构于同一张子树图。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 初始图有一个无标签的 $x$ 点，另有一个标 $f$ 的出现点 $v$，其唯一槽到 $x$。等式要求识别两根 $x,v$，同类只有一种标签，所以成功。商图只有一个 $f$ 点，槽 $1$ 走回它，无参数；唯一解对所有 $1^n$ 都给标签 $f$。若有有限项解，它必须有严格小于自身高度的唯一根下子项，却又要求该子项等于原项，矛盾。这个失败只关乎有限性，不是根标签冲突。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 商类 $[x]$ 带标签 $f$，第一槽是 $[y]$，第二槽是 $[z]$；$[y]$ 带标签 $g$，第一槽是 $[z]$。$z,w$ 同类且没有任何带标签节点，所以留一个自由叶参数 $p$。因此主解为 $x=f(g(p),p),\ y=g(p),\ z=w=p$。把 $p$ 换成任意正则树仍解方程，反过来每个解必须有同一份 $z=w$ 的值并由它确定 $y,x$。此图无环，参数本身先取有限变量叶就给有限项解。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 两根都标 $f$，所以第一次识别本身没有根不一致。取第一槽比较，迫使 $x$ 与常量 $b$ 的点同类；取第二槽比较，迫使常量 $a$ 的点与 $x$ 同类。传递后，这个类同时含标签 $a$ 与 $b$，而不同常量的根标签不能相等，所以拒绝。这一反证不使用有限项的高度；任何无穷树也只有一个根标签，无法让 $x$ 的根同时为两个不同常量。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 图中类 $[x]$ 标 $f$，两个后继槽都到 $[y]$；类 $[y]$ 标 $g$，唯一槽到 $[x]$。从 $x$ 根读：深度零是 $\epsilon:f$；深度一为 $1:g,2:g$；深度二为 $11:f,21:f$，没有 $12,22$。从 $y$ 根读：深度零是 $\epsilon:g$，深度一为 $1:f$，深度二为 $11:g,12:g$。两类都有标签，无自由参数，以上两根的完整展开给唯一正则解。两类相互指向形成环，按高度下降反证，没有有限项解。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 记两个 $h$ 位置为 $u_1,u_2$，它们分别指向两份独立的常量出现 $a_1,a_2$。等式仅把 $z,u_1$ 识别，把 $w,u_2$ 识别；没有哪一个类同时含两个带标签的点，故不再触发向下合并，$[z]\ne[w]$。但两个类的展开都是常量 $a$ 上面加一个 $h$，因为两份常量出现的标签一样，所以所有解（这里是唯一一份）都赋 $z=w=h(a)$。这区分了“算法为传播约束而强制合并”和“最终展开确实相等”。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 取状态 $E,O$ 表示当前深度偶、奇，根从 $E$ 开始。任何内节点都把反转后的奇偶状态交给所有孩子：$g$ 只交一份，$f$ 交两份。只有 $\tau(E,a)$ 有定义，输出空元组。故 $a$ 在深度零被接受，$g(a)$ 的叶在深度一被拒绝，$f(g(a),g(a))$ 的两片叶子都在深度二而被接受。不需要先知道最深的叶子在哪里，规则把状态的意义逐边保持，因此每一个深度的叶子都按同一条件检查。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 路径集是 $\{(f,1)a,(f,1)b,(f,2)a,(f,2)b\}$。不以 $f$ 开头的路径以及超过两字母的路径都不在其中，因此闭包里的每棵树的根都是 $f$，孩子都为叶，并在两个槽各自选 $a$ 或 $b$，共四棵。原来只给了两个槽异色的两棵；同色的 $f(a,a)$ 与 $f(b,b)$ 虽均非原成员，每条路径却都在某棵原树中出现。确定的下行规则只能按路径给出同样判定，故不能识别仅有两棵的原语言。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 零元输出 $0$，一元与二元所有转移结果都属于 $\{0,2\}$，因此 $1$ 不可达；$g(a)$ 则见证 $2$ 真可达。若允许不可达兄弟状态，字机可从根状态 $2$ 读 $(f,1)$ 后取 $0$（见证输入元组写成 $(0,1)$），随后读 $a$ 接受。这个路径不可能来自真实接受树：若根为 $f$ 且要读出 $2$，右孩子必须实现 $1$，却没有这样的子树。只检查沿路那一个孩子，会漏掉这个不可能兑现的旁支。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 对“没有 $b$”，一个状态够用：遇 $f$ 把同一状态发给两个孩子，遇 $a$ 允许结束，遇 $b$ 无转移。其补中有 $f(a,b)$ 和 $f(b,a)$，所以 $f(a,a)$ 的左路径在前一棵出现，右路径在后一棵出现，但 $f(a,a)$ 不在该补中。这一语言不路径闭，故不能确定下行识别。因此确定下行语言不对补封闭。不是因为补语言本身超出有限状态：自底向上用一位记录“某处看见了 $b$”就能识别它。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 取状态积 $Q_1\times Q_2$，根初态是两根初态的有序对。内节点 $f$ 只在双方的转移都有定义时允许；把两元组同为第 $i$ 槽的状态配成一对送给同一个孩子。若一方缺少转移，另一方即使可以继续也不能使交接受，所以积转移无定义。零元 $a$ 的空元组转移也只在双方均允许时定义。对任意子树按树高归纳，积状态可完成一次运行恰当于两分量各自成功，故根初态接受的正是交。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 取 $s=f(a,b)$、$t=f(b,a)$，用 $t$ 的第一棵孩子替换 $s$ 的第一棵，得到 $f(b,b)$。地址的边标签 $(f,1)$ 在两棵原树中相同，但替换后树不属于 $L$。在洞处的起点是 $(q_a,q_b,q_b)$，两原树其余的第二槽分别用 $q_b,q_a$，第三分量仍用第一棵的第二槽 $q_b$。加一层后依次是 $(q_{f(a,b)},q_{f(b,a)},q_{f(b,b)})$，前两项接受而末项拒绝。这样证书并不需要先选一台最小机器。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 正确的路径字为 $(f,1)a,(f,2)b,(g,1)b,(g,2)a$。所以在 $f$ 根下来必须分别是 $a,b$，在 $g$ 根下来必须分别是 $b,a$，没有更长的路径，没有其他候选树。若只留槽号，两个内部符号下的左路径、右路径会被混在一起，等效于看见 $1a,1b,2a,2b$。这会把如 $f(b,a)$ 错当成允许，甚至两叶相同也会过逐槽测试。实际共享地址不能只比槽号，因为根标记已经决定了新枝在哪种父节点下被解释。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 两棵语言树的根都为一元 $g$。在根做孩子配对时只有一个槽：左候选原树的唯一孩子或右候选原树的唯一孩子，装回 $g$ 只会得到原来的两种。深处地址 $\alpha=(g,1)(f,1)$ 却在两树相同；在该地址，用第二棵的叶子 $b$ 替换第一棵的 $a$，得到 $g(f(b,b))$，不在语言中。因而需要检查任意可共同到达的带槽祖先路径，而非只检查第一层可混合性。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 取共同地址 $(f,1)$。洞处第一棵是 $b$ 给 $1$，第二棵是 $a$ 给 $0$，替换后是 $a$ 也给 $0$，故起点为 $(1,0,0)$。其余槽在第一棵给 $0$、第二棵给 $1$、替换结果仍沿用第一棵给 $0$，故三个读数分别是 $\max(1,0)=1$、$\max(0,1)=1$、$\max(0,0)=0$。于是边到 $(1,1,0)$，该坏点表示 $s,t$ 各自都有一个 $b$，但将第一个 $b$ 换掉后没有任何 $b$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 在起点 $(p,q,q)$，当 $p=q=1$ 时第三项本来就是 $1$。假定一次加层以后两个原树的根读数都是 $1$。因为转移取最小，两个原树的所有孩子都必须给 $1$，特别是洞槽上的两个旧分量全为 $1$。由归纳，旧第三分量也为 $1$。新的第三向量在非洞槽仍使用第一棵各处的 $1$，洞槽使用旧第三分量，所以其最小仍为 $1$。归纳给出所需不变量，排除了 $(1,1,0)$，故这台机的语言不会因合法换枝而产生拒绝树。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 固定右侧旁枝为 $r$，用左槽作孔，根读数是 $\delta_f(p,r)=p$；给孔放状态 $0$ 或 $1$，会产生不同的接受位。固定左侧旁枝为 $r$、改用右槽作孔，根读数变为 $\delta_f(r,p)=r$，孔的改变完全不可见。比如同取旁枝 $a$，外壳 $f(\square,a)$ 可以区分用 $a,b$ 填孔，$f(a,\square)$ 却总拒绝。这里只换了孔槽，旁枝所代表的同一状态并未更换。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 第零轮块是 $\{0,1,2,3\},\{4\}$。应用同一个一元动作观察旧块，第一轮得到 $\{0,1,2\},\{3\},\{4\}$；第二轮得到 $\{0,1\},\{2\},\{3\},\{4\}$；第三轮全部单点。对 $0,1$，取 $u(u(u(\square)))$，其输出分别为 $3,4$，只有后者接受。深度不足三的上下文只有零次、一次或两次应用 $u$，两种输入都到不了 $4$，所以三是最短孔深。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 从零元 $a$ 出发只能得 $0$，且 $f$ 的两个实际儿子若都是 $0$，输出仍为 $0$；按项树归纳，状态 $1$ 不可达，语言为空。一个不接受的状态、让所有符号都返回它便足够；有输入项 $a$，总机器不能没有状态。把状态 $1$ 放作旁枝只是在状态表上做假想的运算，没有真实的项填得上去。甚至会虚增辨别：若另取可达的 $0,1$ 为非接受状态，由零元分别送达，只令 $f(1,2)=2$、其他输入输出 $0$，且仅状态 $2$ 接受，固定不可达状态 $2$ 的右槽会错误区分两个实际上都只能拒绝的可达状态。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 对任意测试上下文 $C$，把 $D$ 接入 $C$ 的唯一孔。$C$ 的孔不再空着，而接入的 $D$ 仍有且仅有一个孔，故合成也是合法单孔上下文，记 $C\circ D$。由 $s\equiv_L t$，有 $(C\circ D)[s]\in L$ 当且仅当 $(C\circ D)[t]\in L$。这两项就是 $C[D[s]]$ 与 $C[D[t]]$。由于测试 $C$ 完全任意，结论 $D[s]\equiv_L D[t]$ 成立，而不必借助任何实现语言的状态机。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 四个状态均可达：$0,1$ 由零元，$2,3$ 可依次施加一元运算。初始按接受位分为 $\{0,1,2\},\{3\}$，下一轮根据一步 $u$ 的目标块分为 $\{0,1\},\{2\},\{3\}$。这三块的运算依次送到中块、接受块、接受块，再分不会改变，所以它们就是最小机三个状态。$2$ 和 $0$ 本身都拒绝，空外壳无效；$u(\square)$ 将二者送到 $3$ 和 $2$，因此孔深一已经足够。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 不先筛可产性时，$f$ 给边 $q\to q,q\to r$，$g$ 给边 $r\to r$；两处都看似有自环。但由唯一零元规则只得到 $q$，没有能够从有限项底部长出 $r$ 的规则。于是两个非零元规则都不能进入可产依赖图：$g$ 无种子，$f$ 的右旁枝需要不可产的 $r$。有用图只剩接受根 $q$，无边。因此语言非空但有限，只有零元项 $a$。一棵有 $f$ 的树要被接受，就得先给它的右子树提供这里不存在的运行。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 从 $u$ 沿依赖边先以 $g$ 下降到 $v$，再以 $f$ 回到 $u$。所以从孔向外拼是先 $f$ 后 $g$，得内壳 $C=g(f(\square))$；外壳 $A=h(\square)$ 把根态 $u$ 送到接受态 $s$。底项 $a$ 有根态 $u$。对任意 $m\ge0$，项 $h(C^m[a])$ 接受，每重复一次恰增加两个一元结点，故高度是 $2m+1$，各项两两不同。若写成 $f(g(\square))$，第一步尝试对 $u$ 应用 $g$，其规则却要求 $v$，运行便无法重放。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 所有四态可产，且由接受根 $r,s$ 能走到它们，故有用状态就是 $p,q,r,s$。图中只有 $s\to r$、$r\to p$、$r\to q$。最长路径从 $s$ 经 $r$ 到任一叶态，长度二。取 $s\to r\to p$，第一条边留 $g$ 的唯一孔，第二条边留 $f$ 的第一槽、用见证 $b$ 填第二槽。再以 $a$ 填孔，得到接受项 $g(f(a,b))$，高度正好二。另一接受态 $r$ 同时给较矮的 $f(a,b)$，不改变最大值。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 从唯一零元规则得到 $p$，$u$ 只把 $p$ 送回 $p$，$v$ 要先有 $q$ 才能得到 $q$；所以可产集是 $P=\{p\}$。唯一接受态 $q$ 不可产，$F\cap P=\varnothing$，有用集为空。因此即便可产的 $p$ 有可反复增长的外壳 $u(\square)$，所得各树只可能提供根态 $p$，没有已记录的可产依赖路径能把这些树接到接受位置，就连一棵接受项也不能由此证明。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 设状态为 $q_0,\ldots,q_{n-1}$，用唯一零元规则 $a\to q_0$，及 $0\le i<n-1$ 的一元规则 $u(q_i)\to q_{i+1}$，只接受 $q_{n-1}$。按高度归纳，能以 $q_i$ 作根态的项恰为 $u^i(a)$；归纳是因为进入 $q_i$ 的非零元规则仅来自前一态。故语言是单点集 $\{u^{n-1}(a)\}$，唯一运行沿途使用全部 $n$ 个状态；它们都在有用集中，且最长路径和接受项高度都为 $n-1$。在 $n=1$ 时没有一元规则，唯一项仍是 $a$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** $f^k(a)$ 与 $f^\omega$ 在深度 $0,\ldots,k-1$ 都是 $f$，在深度 $k$ 一棵是常量 $a$、另一棵仍为 $f$，故距离为 $2^{-k}$。在固定孔深 $3$ 的外壳内，这处分歧的相对深度不变，但实际深度加三；其他外壳位置原封不动，所以新距离为 $2^{-(k+3)}$。即便外壳别处有更深的枝，也因两边这些枝完全相同，不能改变首次分歧深度。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 前缀可以在深度 $0,1,2$ 首次出现常量，按结尾是 $a$ 或 $b$ 各给两种，共六种。余下唯一一种是这三层全由 $f$ 占据，截点在深度三；此时后缀可任意，但都给同一个已见前缀。于是网可取 $\{a,b,f(a),f(b),f^2(a),f^2(b),f^3(a)\}$。前六种由完整代表精确覆盖，第七种用常量 $a$ 补全未观察部分，得到与任一相应项距离不超过 $2^{-3}$ 的代表。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 根只能是 $f$，它必须有一个儿子，儿子仍只能是 $f$。归纳每个有限深度，恰有一个结点且标签为 $f$，得到唯一项 $f^\omega$，没有第二种树可填。任一非空有限项树必有一个叶，而签名没有零秩符号，故不存在有限无变量项。空集的度量完备化仍为空（不存在来自空集的柯西列），因此不是这一点空间。这正说明用于截面填补的常量假设对有限项稠密是实质的。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** $t_n$ 沿右脊前 $n$ 处与 $t_{n+1}$ 一样标 $g$，每个 $g$ 的左儿子都是 $b$；到深度 $n$ 的右脊，前者终在 $a$，后者仍是 $g$。故相邻距离是 $2^{-n}$。极限沿全体右脊每层放一个 $g$，均有两个儿子：左侧为秩零的 $b$，右侧继续为 $g$。左端常量没有后继，右脊从不结束，所以每层的标签与子槽均合法。原列在任意固定深度前最终与此树相同，故这就是极限。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 两个不同的常量项在根处就不同，距离为 $1$。若它们都落进同一个半径 $r<1$ 的球，由超度量不等式，彼此距离至多 $r<1$，矛盾。无穷多个常量因此需要无穷多个这样的球，破坏的是全有界性，不是柯西列有极限。完备性的证明只需每个深度的记录最终稳定且兼容；即使可用的根标签无穷多，柯西列一旦要达到小于一的误差，尾部根标签也必须固定。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 从零开始编号，源项为 $f^n(a)$，目标为 $f^{n+1}(a)$，位置在一路走唯一儿子共 $n$ 次的底端，故深度为 $n$。这个源在深度 $n$ 将标签 $a$ 放到极限本应为 $f$ 的位置，距离恰 $2^{-n}$。当 $n$ 越来越大，每个有限前缀最终一致，所以度量连续。并且给定 $h$，取 $n\ge h$ 时所有后续收缩深度都至少为 $h$，因此在终点 $\omega$ 满足位置要求。这条规约在此前没有其他非零极限，故全程强收敛。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 在根的左侧，$u_n$ 含 $f^n(a)$ 而 $u_\infty$ 含 $f^\omega$。其首次分歧在该子树深度 $n$，放回全项即在深度 $n+1$。若先沿右脊走 $j$ 层，那里相应左子树的分歧在整树深度 $j+1+(n+j)=n+1+2j$，不可能更早；各右脊自身标签都相同。故精确距离为 $2^{-(n+1)}$，趋零。实际规则却每次在根去掉当前 $c$，深度一直为零，所以取 $h=1$ 时没有任何尾段满足位置收敛。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 左侧 $g(f(x),y)$ 的非变量只有根的 $g$ 和第一个子槽的 $f$，相对于匹配位置的最大深度为 $1$。若 $p$ 的深度为 $4$，固定深度小于 $6$ 的前缀即可核验两个符号；变量槽的存在由这两个符号的秩保证，可以独立取其整棵子树。改用 $g(f(x),x)$，浅层标签要求不变，却还要保证 $p11$ 和 $p2$ 所在的子树整体相同。固定这几层只能看见用的是同一个变量名，不能保证所有更深标签都一致。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 若极限 $t$ 不正规，在某个有限位置匹配一条左线性规则。定理 33.2 的证明给一个有限前缀邻域：与 $t$ 一致在这些层的所有项都同样有该红式。度量收敛使足够晚的每个近似项都进入此邻域，所以那些项全不正规。但正规项有无穷多，必有一项在这条尾部以后，矛盾。这里只比较有限浅层标签，根本没用相邻近似项间存在改写；也不要求在更早的有限段里各项都正规。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 每个正整数都唯一写成 $2^k(2n+1)$：$k$ 是它含的因子二的次数，剩余奇数唯一给 $n$。所以在固定界 $h$ 以下只可能取有限多个正整数，且每个只出现一次；浅步有限条件成立。但这只给下标到深度的表，没有指定任何项、可匹配红式或合法后继步。即使真有实现这个表的规约，$\omega^2$ 仍是与 $\omega$ 不同的可数序数；改排步骤后匹配能否保留，又需实际检查各规则的相互依赖，不能从深度表推出。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 按旧位置为行、新位置为列，旧 $u$ 到新 $w$ 是严格边，旧 $v$ 到新 $u$、旧 $w$ 到新 $v$ 是弱边。因此
$$
G=\begin{pmatrix}0&0&2\\1&0&0\\0&1&0\end{pmatrix}.
$$
每个位置在三步内沿三条边正好返回自身，且恰经历一条严格边。所有其他起终位置组合在恰好三步内没有边轨迹，所以 $G^3=\operatorname{diag}(2,2,2)$。实际若能无限调用，每隔三次任取同一位置就得到自然数的无限严格下降，矛盾。无需假定单次调用的某个固定旧位置必比同编号的新位置大。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 第一个旧位置经中间第三位置到最终第一位置，其标记为 $2\odot1=2$；到最终第二位置只能经中间第一位置得到 $1\odot1=1$。第二个旧位置只能经中间第二位置，到最终第一位置为 $1\odot2=2$，到最终第二位置为 $1\odot1=1$。故
$$
G;H=\begin{pmatrix}2&1\\2&1\end{pmatrix}.
$$
两个严格标记分别由中间位置 $3$ 和 $2$ 见证。中间位置范围是三个，不能按首图的旧位置数两个截断，否则会漏掉左上角的严格比较。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 两个可靠图分别是 $\operatorname{diag}(2,0)$ 和 $\operatorname{diag}(0,2)$，它们只说明各自那一次调用的第一或第二参数下降。逐元最大为 $\operatorname{diag}(2,2)$，错误地声称每次调用两个参数都下降；实际上另一位置恰增加一，合并图并不可靠。从 $(1,0)$ 开始，第一种分支得到 $(0,1)$，再使用第二种分支回到 $(1,0)$。反复执行，两种分支各自的正数守卫始终满足，产生真正无限序列。正确的方法是保留分支各自的图，复合只能在时间顺序上拼接。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 若无限序列从 $q$ 出发，每步只能使用同一个严格自环，监测唯一位置即可从时刻零得到无限下降轨迹。若从 $p$ 出发，第一步必到 $q$，此后同样反复走严格自环；从时刻一开始便有无限下降轨迹。然而 $P_p=\varnothing$，不能为时刻零选任何位置，所以不可能有从零开始的轨迹。定理允许从任意有限时刻开始，正好覆盖第二种序列；否则会把这一明显不可能无限执行的情况错误排除。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 第一位置沿图先走标记 $1$ 到第二位置，再走标记 $2$ 回到第一位置；经过 $n$ 步恰见到 $\lfloor n/2\rfloor$ 次严格下降，最多五次。第二位置先严格降到第一位置，再弱边返回，故严格次数为 $\lceil n/2\rceil$，最多九次。因此第一轨迹要求 $n\le11$，第二轨迹要求 $n\le18$，合并给 $n\le11$。若实际调用还可能更快减小、存在额外守卫等，真正步数可以更少；这是只从给定轨迹及初始数值导出的上界，而非一般的实际精确运行长度。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** $J$ 的唯一边从第一位置严格降到第二位置，但第二位置没有后继边。所以 $J^2$ 是全零矩阵 $O$，再复合任何正次数仍为 $O$，非空复合闭包为 $\{J,O\}$。$O;O=O$ 且没有严格自环，长度二的原始段 $JJ$ 就是失败证书。反复执行原始图时，任何轨迹最多从第一位置到第二位置就终结，不能跨越任意多步；“某条边本身严格”与“能在一条无限轨迹上不断遇到严格边”是两个不同性质。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 非空路径必须在 $p,q$ 间交替。$p$ 到 $q$ 的一段图为 $(1)$，而长至少三的奇数段至少含一条严格边，得到 $(2)$。$q$ 到 $p$ 的所有奇数段均含严格边，只得到 $(2)$；$p$ 自己及 $q$ 自己的回路长度为正偶数，必至少经过一条 $H$，因此都得到 $(2)$。闭包的五种类型确定图为 $p\to q$ 的 $(1),(2)$，$q\to p$ 的 $(2)$，$p\to p$ 和 $q\to q$ 的 $(2)$。其中只有后两张是幂等回路，各含唯一严格自环，故检验通过。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 记两图为 $G,H$，它们分别是幂等图且各有一个严格自环。不过 $G;H=H;G=O$ 是全零矩阵：第一张图只能沿第一位置继续，第二张却只允许第二位置，或反过来。故闭包为 $\{G,H,O\}$，全零图幂等且无严格自环。长度二的交替段见证失败；由于单个原始图都有严格自环，长度一不可能是失败证书，因此二为最短。这个抽象反例说明每种分支分别终止并不保证它们任意相互交替仍可用相同局部比较证明终止。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 原图 $(2)$ 复合任意正次数仍为 $(2)$，有严格自环，判据通过。若把单位图 $(1)$ 加入原始图族，闭包额外包含幂等图 $(1)$，无严格自环；抽象系统就允许无限重复这种弱自环，判据失败。但是原程序从来没有执行仅由空段生成的“调用”。空路径的图 $(1)$ 并不来自任何正长度原始调用链，因此它缺少正式失败证书所必需的非空路径见证；不能借它否定真实调用的终止性。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 终止系统取自然数状态 $n$，仅在 $n>0$ 时允许 $n\mapsto n-1$，每步严格下降自然也满足弱比较；另一系统允许所有 $n$ 作 $n\mapsto n$，每步同样满足弱比较，而且从任意 $n$ 都可无限重复。两者均与记录 $(1)$ 的抽象图相容，而它本身幂等且只有弱自环，所以判据都给同一失败证书。第一系统终止是因为实际还有未被抽象记录的严格关系。若要证明它终止，可以把图加强为 $(2)$，前提是逐步严格下降确实已证明。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 第一组取消 $[5,1]$ 后为 $U=[3,3],V=[4,2]$。$4$ 没有严格较大的净减元素，所以比较不成立。第二组取消 $[5,3,1]$ 后为 $U=[3],V=[2,2]$，两个新增的 $2$ 均小于该 $3$。取 $C=[5,3,1],X=[3],Y=[2,2]$ 就得到严格替换。一个 $3$ 可以同时负责两个 $2$，无须一对一匹配。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 对第一组取 $C=[c],X=[a],Y=[b,b,c]$，全部新增值都严格小于 $a$，所以 $[a,c]>_{\mathrm{mul}}[b,b,c,c]$。对第二组，净差额为 $U=[c],V=[b]$，因为 $c>b$ 不成立，所以 $[b,c]\not>_{\mathrm{mul}}[b,b]$。反方向净差额分别为 $[b]$ 和 $[c]$，同样不成立。随意把 $b,c$ 排成全序会引入原偏序没有给出的比较，改变了度量的含义。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 对每个固定的 $a\in D$，差值恒等式
$$
(M+K)(a)-(N+K)(a)=M(a)-N(a)
$$
说明正差额和负差额都在加上同一 $K$ 后保持不变。于是两边采用命题 36.3 时，$U\ne0$ 条件与所有净增值的覆盖条件完全相同，得所求等价。这里的消去逐出现次数进行，而不是把共同出现过的整个值连同其剩余次数全部删掉。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 第一阶段保留初始的 $4$，把 $5$ 替换为两个有不同标记的 $3$ 和一个 $2$。第二阶段保留这三个出现，将最初的 $4$ 替换为一个新的 $3$ 与一个 $1$。合成时不再保留任何初始出现，取
$$
C=0,\quad X=[5,4],\quad Y=[3,3,3,2,1].
$$
前两个 $3$ 及 $2$ 的父来源是 $5$，新增的第三个 $3$ 与 $1$ 的父来源是 $4$；各值都严格下降。这便是无需中间状态的净替换证书。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 若 $M=N$，两种严格比较都失败。否则设 $j$ 是满足 $M(j)\ne N(j)$ 的最大指标。若 $M(j)>N(j)$，则 $j$ 属于净减支持，所有净增值均低于 $j$，命题 36.3 给严格多重集比较。若 $M(j)<N(j)$，则 $j$ 是净增值，且没有任何比 $j$ 大的净减值，所以不能比较为下降。因此符号正好由最高差异槽的计数决定，即 $(M(h),\ldots,M(0))$ 的严格字典序。无限字典下降中首坐标只能有限次严格减少，最终固定，继而第二坐标最终固定；有限个坐标逐一固定后与严格比较矛盾。一般良基偏序可能既没有有限的元素列表也没有全序，因而此有限维字典论证无法直接替代森林证明。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 从 $S(y)$ 的直接子项 $y$ 得 $S(y)\succ y$。同根比较的子项差额可取 $C=[x],X=[S(y)],Y=[y]$，所以 $[x,S(y)]>_{\mathrm{mul}}[y,x]$。左项 $F(x,S(y))$ 含直接子项 $x$，故严格大于 $x$；含直接子项 $S(y)\succ y$，故也严格大于 $y$。根相同且满足两项根规则条件，得到所需定向，整个证书只依赖子项和多重集规则。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 子项规则给 $D(x)\succ x$，故右边的两个直接子项 $x$ 都被左边盖住；$D>_\Sigma B$ 满足根条件，因而 $D(x)\succ B(x,x)$。将 $x$ 同时代为 $A$，命题 37.4 保持严格比较，得 $D(A)\succ B(A,A)$。再把孔固定在二元符号 $K$ 的第一槽，第二槽保持 $z$ 不变，则
$$
K(D(A),z)\succ K(B(A,A),z).
$$
代换保证规则的任意实例有效，上下文性质保证实例在实际重写位置的外层项也严格下降。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 在置换类上 $F(x,y)=F(y,x)$，反自反性即给 $F(x,y)\not\succ F(y,x)$；若有严格比较就成了自身严格下降。另一方面 $g(f(x))$ 含直接子项 $f(x)$，以相等见证应用子项规则，立即得 $g(f(x))\succ f(x)$。第一条等式仅在辅助置换商上成立；原有序语法中的左槽分别是 $x,y$，当 $x\ne y$ 时可为不同项。这也说明不能将置换商的相等当作原函数的语义恒等式。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 令 $s=F(S(x),y),t=F(x,S(y))$。同根多重集比较取消共同值后仍留下 $[S(x),y]$ 对 $[x,S(y)]$；因为 $x,y$ 不同，四个项彼此不同。$y$ 是变量，不可能严格大于 $S(y)$；$S(x)$ 也不大于 $S(y)$：子项 $x$ 无法比较整个 $S(y)$，同根处 $[x]$ 不大于 $[y]$。所以 $S(y)$ 没有较大的净减来源，多重集条件失败。左项直接子项 $y$ 与 $S(x)$ 又都不能盖住 $t$，其中后者的根优先级低于 $F$，且唯一子项为变量。故 $s\not\succ t$。字典路径序却有第一槽 $S(x)$ 严格大于 $x$；左项整体严格大于 $x,y$，再以 $F>_\Sigma S$ 得左项严格大于 $S(y)$，所以字典根规则成立。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 第一条规则由习题 37.1 的同根比较（交换变量名称）定向，第二条由其右端为直接子项定向。根重写序列为
$$
F(S(S(0)),S(0))\to F(S(0),S(0))
\to F(S(0),0)\to F(0,0)\to 0 .
$$
前三步都由第一条规则得到，并保持同根多重集的严格下降；最后一步由第二条规则直接删去根，利用子项规则。从末端常元 $0$ 不能应用任何一条规则，所以已经到达正规项。

</div>
