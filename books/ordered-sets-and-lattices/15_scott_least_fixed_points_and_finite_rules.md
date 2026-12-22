# 第十五章　最小不动点怎样随参数和有限规则变化

有些集合不是直接列出，而是先给种子，再不断执行普通规则：条件齐备就添上一项。有限步后的结果容易核查，可把所有中间结果并起来之后，还会不会漏下一次新推导？本章表明，对 Scott 连续的规则，取完这条有向迭代链就已经到达最小不动点。若连种子或规则也可以按信息量增加，同一个构造还给出对参数的连续性。

## 15.1 从底元迭代，不只是证明存在

**定理 15.1（Kleene 迭代）。** 设 $D$ 为有底元 $\bot$ 的 dcpo，$f:D\to D$ Scott 连续。置 $x_0=\bot,\ x_{n+1}=f(x_n)$。则最小不动点为
$$
\operatorname{lfp}(f)=\bigvee_{n\ge0}x_n.
\tag{15.1}
$$
它也不超过任意满足 $f(y)\le y$ 的点 $y$。

**证明。** 由底元及 $f$ 保序，$x_0\le x_1\le\cdots$，故有上确界 $x_*$. 由 Scott 连续性，
$$
f(x_*)=\bigvee_{n\ge0}f(x_n)=\bigvee_{n\ge0}x_{n+1}=x_*.
$$
最后一个等号因为删掉最初的底元不改变上确界。若 $f(y)\le y$，则 $x_0\le y$，且 $x_n\le y$ 蕴含 $x_{n+1}=f(x_n)\le f(y)\le y$。故各项及上确界均不超过 $y$；特别地，它是最小不动点。$\square$

第三章的 Tarski 定理可在完备格上仅要求保序，却不承诺从底元迭代可数次就收束。看完备链 $\mathbb N\cup\{a,b\}$，追加两元素使每个整数 $n<a<b$，令 $f(n)=n+1,f(a)=b,f(b)=b$。这是保序映射，从 $0$ 迭代的上确界为 $a$，并非不动点；最小不动点是 $b$。失败处正是 $f(\bigvee\mathbb N)=b$，而 $\bigvee f[\mathbb N]=a$。

## 15.2 把参数也作为一个信息量

**定理 15.2（参数化最小不动点的连续性）。** 设 $P$ 为 dcpo，$D$ 为有底元的 dcpo。若 $H:P\times D\to D$ Scott 连续，则
$$
p\longmapsto \operatorname{lfp}\bigl(x\mapsto H(p,x)\bigr)
\tag{15.2}
$$
是 Scott 连续映射。

**证明。** 对参数定义 $f_0(p)=\bot$，$f_{n+1}(p)=H(p,f_n(p))$。常底映射连续。若 $f_n$ 连续，则 $p\mapsto(p,f_n(p))$ 在乘积序下保有向上确界，故其与 $H$ 的复合 $f_{n+1}$ 也连续。每个参数的迭代均递增，因而 $(f_n)_n$ 是 $\mathcal C(P,D)$ 中的有向链。由命题 14.1，其逐点上确界仍连续；由定理 15.1，这个上确界正是 (15.2)。$\square$

特别取 $P=\mathcal C(D,D)$、$H(f,x)=f(x)$，定理 14.2 表明 $\operatorname{lfp}:\mathcal C(D,D)\to D$ 本身连续。也就是说，若一簇规则有向增强，先各自求最小不动点再汇合，与先汇合规则再求最小不动点相同。假设的是有向增强，不是随意并置一组彼此不相容的规则。

## 15.3 有限前提使推导不会拖到首个极限之后

设 $U$ 为一集合，$B\subseteq U$ 为种子。每条规则写为 $(S,u)$，其中 $S\subseteq U$ 有限，含义为 $S$ 中所有前提已经出现时可以加入结论 $u$。规则数可以无限，只要求**每条规则的前提有限**。在包含序幂集上定义
$$
T_B(X)= B\cup X\cup
\{u:\exists\,(S,u)\text{ 为规则且 }S\subseteq X\}.
\tag{15.3}
$$
对非空有向集 $\mathcal A$，若某个结论以 $S\subseteq\bigcup\mathcal A$ 在右侧触发，有限性使所有前提都能在 $\mathcal A$ 的同一项中出现：逐个找到命中项，再用有向性找共同上界。空前提任选一项即可。种子与原有元素也能在 $\bigcup_{X\in\mathcal A}T_B(X)$ 中找到。反向包含由保序性给出，故 $T_B$ Scott 连续。

因此最小含种子且对规则封闭的集合，就是 $T_B^n(\varnothing)$ 的并；封闭性加含种子等价于 $T_B(X)=X$。这还给出一个明确的证明高度：把种子或空前提的一步结论看作高一的叶，规则节点的高度为其子证明高度最大值加一。归纳得 $u\in T_B^n(\varnothing)$ 恰表示存在高度至多 $n$ 的有限推导树。已有元素可以沿用原来更矮的证明，不必为“保留一步”另添一个节点。可数迭代足够的原因并不是 $U$ 可数，而是每次从有向并读出一个结论时只检查了有限多项。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 在 dcpo 中不从底元开始，而给一个 $x_0$ 满足 $x_0\le f(x_0)$。在 $f$ Scott 连续的条件下，证明迭代上确界是所有 $\ge x_0$ 的不动点中最小的，不需要底元存在。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 令 $U=\mathbb N\cup\{\star\}$，种子为 $0$，规则为 $\{n\}\Rightarrow n+1$，再加一条无限前提规则 $\mathbb N\Rightarrow\star$。计算各有限步与其上确界，解释哪里失去 Scott 连续性。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 取 $P=D=[0,1]$ 的通常序，$H(p,x)=(p+x)/2$。直接用有向上确界证明它在乘积 dcpo 上 Scott 连续；求各次迭代与参数化最小不动点。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 记有限前提规则下的最小闭包为 $\operatorname{Cl}(B)$。若种子族 $\mathcal B$ 按包含有向，证明 $\operatorname{Cl}(\bigcup\mathcal B)=\bigcup_{B\in\mathcal B}\operatorname{Cl}(B)$。再找一个不有向的两项族使等式失败。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 对两个有底 dcpo $D,E$，设 $f:D\times E\to D$、$g:D\times E\to E$ 都 Scott 连续。令 $\eta(x)=\operatorname{lfp}(y\mapsto g(x,y))$，令 $x_*=\operatorname{lfp}(x\mapsto f(x,\eta(x)))$。证明 $(x_*,\eta(x_*))$ 是 $(x,y)\mapsto(f(x,y),g(x,y))$ 的最小不动点。

</div>

[查看本章题解](SOLUTIONS.md#第十五章)
