# 第五章　一阶公式的替换与变元绑定

把项 $f(x,c)$ 里的 $x$ 换成 $g(y)$，得到 $f(g(y),c)$。还有一种做法：不改项，先求出 $g(y)$ 的值，再把这个值赋给 $x$，最后计算 $f(x,c)$。只要其余变元的值不动，这两种做法就会给出相同的结果。

到了带量词的公式里，照搬这个办法却会出错。比如，$\exists y\,(x\ne y)$ 说的是：有个对象不同于当前赋给 $x$ 的对象。若想让 $x$ 取赋值中原来给 $y$ 的值，直接换字会得到 $\exists y\,(y\ne y)$，这就变成了寻找一个不同于自身的对象。新放进去的 $y$ 本该从原赋值取值，却被量词管住了。要让换符号确实对应于换赋值，不仅要找准该换的位置，还要看这些位置落在哪些量词的辖域里。

## 换一个项，改一次赋值

固定一阶语言 $L$。沿用前章的语义：$L$ 结构 $\mathcal M$ 有非空论域 $D$，其上的赋值 $s$ 把每个变元送到 $D$ 中。记项 $u$ 在该结构和赋值下的值为 $\operatorname{val}_{\mathcal M,s}(u)$。对变元 $x$ 和对象 $a\in D$，记 $s[x\mapsto a]$ 为在 $x$ 处取值 $a$、在其他变元处与 $s$ 相同的赋值。使用等号时，$u\ne v$ 是 $\neg(u=v)$ 的简写，等号按论域中对象的相等解释。

**定义 5.1（项的替换）。** 给定 $L$ 项 $u,t$ 和变元 $x$，用 $u[t/x]$ 表示把 $u$ 中各处的 $x$ 同时换成 $t$ 后得到的项。按 $u$ 的构造递归定义：
$$
x[t/x]=t,\qquad v[t/x]=v\quad(v\ne x),\qquad c[t/x]=c,
$$
其中 $v$ 是变元，$c$ 是常元。对函数项，定义
$$
f(u_1,\ldots,u_n)[t/x]=f(u_1[t/x],\ldots,u_n[t/x]).
$$
这里常元也包括作为零元函数符号处理的情形。“同时”是说只换原项里的位置：即使放进去的 $t$ 自己含有 $x$，也不在 $t$ 里再换一轮。

**引理 5.2（项求值的替换）。** 任取 $L$ 项 $u,t$、变元 $x$、$L$ 结构 $\mathcal M$ 及其上的赋值 $s$。令 $b=\operatorname{val}_{\mathcal M,s}(t)$，则
$$
\operatorname{val}_{\mathcal M,s}(u[t/x])
=\operatorname{val}_{\mathcal M,s[x\mapsto b]}(u).
$$

**证明。** 记 $s'=s[x\mapsto b]$，对 $u$ 的构造归纳。按前章项求值的规则，变元由赋值取值，常元由结构解释。若 $u=x$，左边按定义 5.1 是 $t$ 在 $s$ 下的值，右边是 $s'(x)$，两边都是 $b$。若 $u$ 是另一个变元，它的值没有被更新。若 $u$ 是常元，两边都是结构赋给该常元的对象。

若 $u=f(u_1,\ldots,u_n)$，由定义 5.1 和前章函数项的求值规则，左边是把解释函数 $f^{\mathcal M}$ 作用于各个 $u_i[t/x]$ 在 $s$ 下的值。对每个 $u_i$ 应用归纳假设，这些值就是各个 $u_i$ 在 $s'$ 下的值。再用同一求值规则，所得正是 $u$ 在 $s'$ 下的值。

等式右边的次序很重要：先在旧赋值下求出 $t$ 的值，再更新 $x$。即使 $t$ 里也有 $x$，求它的值时读的仍是旧值。

## 代入的位置与量词的辖域

项里没有量词，记 $\mathrm{FV}(t)$ 为项 $t$ 中出现的全体变元。公式则要区分变元的自由出现与受约束的出现。对于项中的某一次变元 $v$ 的出现，若它落在一个以 $v$ 为变元的量词的辖域内，就不是自由出现。量词后面用于指明所绑定变元的记号，本身不是代入的位置。

记 $\mathrm{FV}(\varphi)$ 为在公式 $\varphi$ 中至少有一次自由出现的变元的集合。按前章的自由变元规则，联结式取各子式自由变元集的并；若 $Q$ 是 $\forall$ 或 $\exists$，则
$$
\mathrm{FV}(Qy\,\psi)=\mathrm{FV}(\psi)\setminus\{y\}.
$$
因此，同一个 $x$ 可以在公式的一处自由出现，在另一处却被量词绑定。

**定义 5.3（可自由代入与公式的替换）。** 设 $t$ 是 $L$ 项，$x$ 是变元，$\varphi$ 是 $L$ 公式。称 $t$ **可自由代入 $\varphi$ 中的 $x$**，是指对 $\varphi$ 中 $x$ 的每一次自由出现，只要该位置在量词 $Qy$ 的辖域内，就有 $y\notin\mathrm{FV}(t)$。若没有自由的 $x$，这个条件自动成立。

在此条件下，$\varphi[t/x]$ 是把这些自由位置上的 $x$ 同时换成 $t$ 所得的公式。原子关系式的各个参数项、等式两边的项，都按定义 5.1 替换；联结词保持不变，对各子式分别替换。对量词式 $Qy\,\psi$，分两种情况：

- 若 $y=x$，或 $x\notin\mathrm{FV}(\psi)$，就保留整个 $Qy\,\psi$，因为其中没有要换的自由位置。
- 否则，$\psi$ 中每个自由的 $x$ 都是要换的位置。代入条件恰好要求 $y\notin\mathrm{FV}(t)$，并且 $t$ 可自由代入 $\psi$ 中的 $x$。结果是 $Qy\,(\psi[t/x])$。

第二条分别检查当前位置外面的这一层量词和 $\psi$ 内部的量词。检查的不是公式里有没有用过某个名字，而是它是否管到了要换的位置。不含变元的项总能自由代入，因为没有变元会在插入后被绑定。

**例题 5.4（量词出现了，却不妨碍代入）。** 在含二元关系符号 $R$ 和一元函数符号 $f$ 的语言中，取不同变元 $x,y$，令
$$
\varphi=(\forall y\,R(y,y))\lor\bigl((\exists x\,R(y,x))\land R(x,y)\bigr),
\qquad t=f(y).
$$
判断 $t$ 是否可自由代入 $x$，并写出结果。

左支的 $\forall y$ 虽然用了 $t$ 中的名字 $y$，但其辖域里没有要换的 $x$。右支的 $\exists x$ 绑定了 $R(y,x)$ 中的 $x$。只有最后一个 $R(x,y)$ 中的 $x$ 是自由的，且这个位置不在任何量词的辖域内。由定义 5.3，代入合法，结果是
$$
\varphi[f(y)/x]=(\forall y\,R(y,y))\lor
\bigl((\exists x\,R(y,x))\land R(f(y),y)\bigr).
$$

## 公式替换与赋值更新

证明公式的替换性质之前，先说明赋值的哪些部分会影响求值和真值。这里要用到前章的量词满足条件：$\mathcal M,s\models\forall y\,\psi$ 要求对每个 $a\in D$ 都有 $\mathcal M,s[y\mapsto a]\models\psi$；$\mathcal M,s\models\exists y\,\psi$ 则只要求有一个这样的 $a$。

**引理 5.5（只依赖自由变元）。** 设 $\mathcal M$ 是 $L$ 结构，$s,r$ 是其上的两个赋值。对任意 $L$ 项 $u$，若 $s,r$ 在 $\mathrm{FV}(u)$ 上一致，则 $u$ 在两赋值下的值相同。对任意 $L$ 公式 $\varphi$，若 $s,r$ 在 $\mathrm{FV}(\varphi)$ 上一致，则
$$
\mathcal M,s\models\varphi\quad\Longleftrightarrow\quad
\mathcal M,r\models\varphi.
$$

**证明。** 先对项的构造归纳。变元靠赋值取值，常元只靠结构解释。对于函数项，各子项的变元都在整个项的变元集中，因而由归纳假设，各子项在两赋值下等值。把同一个解释函数作用于这些值，结果相同。

再对公式的构造归纳。按前章原子式的满足条件，关系式的真值取决于参数项的值组成的有序组是否属于解释关系；等式的真值取决于两边的项是否等值。原子式中的项由刚证明的项结论得到相同的值；没有参数项的原子式也不依赖赋值。对于联结式，两个赋值在各子式的自由变元上都一致，因此由归纳假设，各子式真值相同。用同一联结词合成，真值仍相同。

设公式为 $Qy\,\psi$。对每个 $a\in D$，赋值 $s[y\mapsto a]$ 与 $r[y\mapsto a]$ 在 $\mathrm{FV}(\psi)$ 上一致：若检查的是 $y$，两边都取 $a$；若检查的是其他自由变元，它也是 $Qy\,\psi$ 的自由变元，更新之前两边就一致。由归纳假设，$\psi$ 在这两个更新后的赋值下同真同假。于是按量词满足条件，无论要求每个 $a$ 都满足还是至少一个 $a$ 满足，结果都相同。

**定理 5.6（公式满足的替换引理）。** 设 $\varphi$ 是 $L$ 公式，$t$ 是 $L$ 项，$x$ 是变元，且 $t$ 可自由代入 $\varphi$ 中的 $x$。对任意 $L$ 结构 $\mathcal M$ 及其上的赋值 $s$，有
$$
\mathcal M,s\models\varphi[t/x]
\quad\Longleftrightarrow\quad
\mathcal M,s[x\mapsto\operatorname{val}_{\mathcal M,s}(t)]\models\varphi.
$$

**证明。** 对 $\varphi$ 的构造归纳，归纳断言对每个赋值成立。记 $b=\operatorname{val}_{\mathcal M,s}(t)$，$s'=s[x\mapsto b]$。

若 $\varphi$ 是原子式，由定义 5.3 和引理 5.2，替换后的各项在 $s$ 下的值，等于原来的各项在 $s'$ 下的值。关系式检查的是同一个值组，等式比较的是同一对值，所以真值相同。若 $\varphi$ 由联结词构成，代入条件传给各子式，归纳假设给出对应子式的真值相同，再应用同一联结词即可。

设 $\varphi=Qy\,\psi$。若 $y=x$，定义 5.3 不替换这个量词式。对每个 $a\in D$，有 $s'[x\mapsto a]=s[x\mapsto a]$，因为后一次对 $x$ 的赋值覆盖了前一次。因而量词在两边检查的是同一批赋值下的 $\psi$。

若 $y\ne x$ 但 $x\notin\mathrm{FV}(\psi)$，仍不替换这个量词式。此时 $x$ 也不是 $Qy\,\psi$ 的自由变元，故引理 5.5 保证 $s$ 与 $s'$ 给出相同的真值。这两种情况都不必限制 $t$ 中有没有 $y$。

余下的情形是 $y\ne x$ 且 $x\in\mathrm{FV}(\psi)$。定义 5.3 保证 $t$ 可自由代入 $\psi$ 中的 $x$，并且 $y\notin\mathrm{FV}(t)$。因此对任意 $a\in D$，由引理 5.5 的项结论，$t$ 在 $s[y\mapsto a]$ 下的值仍是 $b$。在这个赋值下应用归纳假设，得到
$$
\mathcal M,s[y\mapsto a]\models\psi[t/x]
\quad\Longleftrightarrow\quad
\mathcal M,(s[y\mapsto a])[x\mapsto b]\models\psi.
$$
右边的赋值就是 $s'[y\mapsto a]$：两次更新改的是不同变元，顺序不影响结果。上面的等价对每个 $a$ 都成立。按量词的满足条件，两边同时要求所有 $a$，或同时要求至少一个 $a$，就得到所需结论。

## 先给量词换一个名字

代入条件不满足时，不能把定理 5.6 用在直接换字所得的公式上。修正办法是先给有冲突的量词换一个新名字。要换的是那个量词原来绑定的各次出现，不是把辖域里所有同名符号一起改掉。

**命题 5.7（约束变元换名）。** 设 $\psi$ 是 $L$ 公式，$Q$ 是 $\forall$ 或 $\exists$，$y,z$ 是不同变元，且 $z$ 不在 $\psi$ 中出现，连量词所用的变元也算在内。则项 $z$ 可自由代入 $\psi$ 中的 $y$。对任意 $L$ 结构 $\mathcal M$ 及其上的赋值 $s$，有
$$
\mathcal M,s\models Qy\,\psi
\quad\Longleftrightarrow\quad
\mathcal M,s\models Qz\,(\psi[z/y]).
$$

**证明。** $\psi$ 中没有以 $z$ 为变元的量词，故代入符合定义 5.3。对任意 $a\in D$，$z$ 在 $s[z\mapsto a]$ 下的值是 $a$。用定理 5.6 得
$$
\mathcal M,s[z\mapsto a]\models\psi[z/y]
\quad\Longleftrightarrow\quad
\mathcal M,(s[z\mapsto a])[y\mapsto a]\models\psi.
$$
右边的赋值与 $s[y\mapsto a]$ 至多在 $z$ 上不同，而 $z\notin\mathrm{FV}(\psi)$。由引理 5.5，右边等价于 $\mathcal M,s[y\mapsto a]\models\psi$。按量词的满足条件，对 $a$ 取全称或存在，就得到结论。

这里 $\psi[z/y]$ 只换在 $\psi$ 中自由的 $y$；这些位置恰好是原来由外层量词绑定的位置。若 $\psi$ 内还有一个以 $y$ 为变元的量词，定义 5.3 会在那一处停止替换。

**例题 5.8（发生捕获时，真值可以出错）。** 回到导入中的 $\varphi=\exists y\,(x\ne y)$，其中 $x,y$ 是不同变元，要代入的项是 $t=y$。取论域 $D=\{0,1\}$，令 $s(y)=0$。在更新后的赋值 $s[x\mapsto 0]$ 下，原公式为真，因为量词可以给 $y$ 取值 $1$。直接换字得到的 $\exists y\,(y\ne y)$ 却是假：没有对象不同于自身。新放进去的 $y$ 落在 $\exists y$ 的辖域内，从自由变元变成了受约束的变元，这就是**捕获**。

取不同于 $x,y$ 的变元 $z$。先按命题 5.7 把原公式改写为 $\exists z\,(x\ne z)$。此时 $x$ 虽然仍在一个量词的辖域内，但该量词绑定的是 $z$，不再与项 $y$ 冲突。按定义 5.3 代入，得到 $\exists z\,(y\ne z)$。在原赋值 $s$ 下，它以 $1$ 为见证，确实为真。

一般地，公式只有有限多个量词，而变元名有无穷多个。若不想逐处判断哪些量词需要改名，可以依次把各量词改用互不相同的新名，避开原公式中的所有名字、$x$ 和 $\mathrm{FV}(t)$。每一步都可以用命题 5.7，因为新名没有在相应辖域中出现。命题给出的是每个赋值下的等价，所以把改写后的子式放回原处也保持真值：联结词只看子式的真值，外围量词也只是在更新后的各个赋值下检查子式。改名完毕后，代入符合定义 5.3。由定理 5.6，所得公式在原赋值下的真值，正是原公式在更新 $x$ 之后的真值。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　设 $x,y$ 是不同变元，$f$ 是二元函数符号。令 $u=f(x,f(y,x))$，$t=f(x,y)$。写出 $u[t/x]$。在论域为 $\mathbb N=\{0,1,2,\ldots\}$、$f^{\mathcal M}(a,b)=a+2b$ 的结构中，取 $s(x)=1$、$s(y)=2$。分别计算 $u[t/x]$ 在 $s$ 下的值，以及先求 $t$ 的值并更新 $x$ 后 $u$ 的值。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　设 $x,y,z$ 两两不同，$R$ 为二元关系符号，$f$ 为一元函数符号。令
$$
\varphi=(\forall y\,R(x,y))\land
\bigl((\exists x\,R(x,y))\lor(\forall z\,R(z,x))\bigr).
$$
求 $\mathrm{FV}(\varphi)$。分别判断 $y,z,f(x)$ 是否可自由代入 $\varphi$ 中的 $x$，可代入的写出结果。再对 $t=y$ 给出先换名后代入的结果。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　设 $t$ 可自由代入公式 $\varphi$ 中的 $x$。证明对任意同语言的结构 $\mathcal M$ 及其上的赋值 $s$，有
$$
\mathcal M,s\models\forall x\,\varphi
\quad\Longrightarrow\quad
\mathcal M,s\models\varphi[t/x]
\quad\Longrightarrow\quad
\mathcal M,s\models\exists x\,\varphi.
$$
分别给出两个箭头不能反向的例子。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　有人想把 $Qy\,\psi$ 的外层量词改用名字 $z$，只检查 $z\notin\mathrm{FV}(\psi)$，然后把量词上的 $y$ 和它原先绑定的各次出现改成 $z$。以 $\forall y\,\exists z\,(z\ne y)$ 为例，在两元素论域上说明这种做法为什么不可靠。再给出一次正确的外层改名。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　设 $t$ 可自由代入 $\varphi$ 中的 $x$。从变元出现的位置出发，证明
$$
\mathrm{FV}(\varphi[t/x])=
\begin{cases}
\mathrm{FV}(\varphi), & x\notin\mathrm{FV}(\varphi),\\
(\mathrm{FV}(\varphi)\setminus\{x\})\cup\mathrm{FV}(t),
& x\in\mathrm{FV}(\varphi).
\end{cases}
$$
由此说明，若 $x$ 原来在 $\varphi$ 中自由出现，何时代入后仍有自由的 $x$？

</div>
