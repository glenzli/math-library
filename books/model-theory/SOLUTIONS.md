# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1。** 按定义 1.2，$\theta$ 中第一个等式里的 $x$ 在量词的范围之外，所以 $\mathrm{FV}(\theta)=\{x\}$。$\psi$ 中的量词管着两个等式，所以 $\mathrm{FV}(\psi)=\varnothing$。

由定义 1.3，$f(c)$ 的值是 $1$。在 $\theta$ 的右合取项中，无论原赋值如何，把 $x$ 改成 $0$ 就会使 $f(x)=f(c)$ 为真。这次更新只用于计算量词里面的等式，不改变左合取项使用的赋值。左合取项要求原赋值下 $x$ 是 $f^{\mathcal A}$ 的不动点，函数表中只有 $2$ 符合。因此 $\theta$ 恰在 $s(x)=2$ 时成立。

在 $\psi$ 中，同一个见证必须同时满足两个等式。第一个等式迫使见证为 $2$，第二个等式迫使它为 $0$，故 $\mathcal A\not\models\psi$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2。** 按定义 1.3，$\eta$ 要求先选定一个 $y$，此后它必须对所有 $x$ 都适用。在 $\mathcal G$ 中可选 $y=1$：$x=1$ 时等号成立，$x=0,2$ 时都有边通向 $1$。在 $\mathcal O$ 中可选 $y=2$：每个 $x$ 或等于 $2$，或严格小于 $2$。在 $\mathcal N$ 中，不论选哪个 $y$，令 $x=y+1$，等式和 $x<y$ 都不成立，故 $\eta$ 为假。

删去 $x=y$ 后，对任何候选 $y$ 都可以令 $x=y$。三种结构中 $R(y,y)$ 都为假：图没有自环，严格小于关系也不包含相等的数对。因此修改后的句子在三者中都为假。

在所有 $L$-结构中，两个原句谁也不能推出谁。例题 1.5 中的 $\mathcal N$ 使 $\sigma$ 真而 $\eta$ 假；$\mathcal O$ 使 $\eta$ 真而 $\sigma$ 假。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3。** 令 $h$ 交换 $0,2$ 并固定 $1$。它是双射，逐分量作用于有序对时，互换 $(0,1)$ 和 $(2,1)$，也互换 $(1,0)$ 和 $(1,2)$。因此边的集合恰好被送到自身，关系条件的两个方向都成立。又有 $h(c^{\mathcal G_0})=h(0)=2=c^{\mathcal G_2}$，故按定义 1.6，$h$ 是所求同构。

区分 $\mathcal G_0$ 和 $\mathcal G_1$ 的句子可以取
$$
\exists x\,\exists y\,\bigl((x\ne y)\wedge R(c,x)\wedge R(c,y)\bigr).
$$
按定义 1.3，它问常元指定的点是否有两个不同的邻点。在 $\mathcal G_1$ 中可选 $0$ 和 $2$；在 $\mathcal G_0$ 中，$0$ 只有邻点 $1$，选不出两个。由定义 1.8，二者在新语言中不初等等价，因而由命题 1.7 也不同构。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4。** 取两两不同的变量 $x_1,\ldots,x_k,z$。当 $k\ge 2$ 时，所求句子为
$$
\exists x_1\cdots\exists x_k
\left(
\bigwedge_{1\le i<j\le k}(x_i\ne x_j)
\ \wedge\
\forall z\,\bigl((z=x_1)\vee\cdots\vee(z=x_k)\bigr)
\right).
$$
这里的合取是把下标范围内的公式逐一合取。当 $k=1$ 时直接写 $\exists x_1\,\forall z\,(z=x_1)$。按定义 1.3，存在量词给出 $k$ 个元素；互异条件使它们没有重复，全称条件使论域中没有漏掉的元素。反过来，若论域恰有 $k$ 个元素，逐一选它们作见证就满足这两个要求。

因此，只要一个论域有穷而另一个的大小不同，取前者的元素个数为 $k$，这个句子就区分两者。若两个论域都是有限集且大小相同，任一双射都是同构，因为定义 1.6 中没有非逻辑符号的条件要检查；命题 1.7 给出初等等价。若两个论域都无限，命题 1.9 给出初等等价。这就得到全部情形：两者同为无限，或者同为大小相同的有限集。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5。** 把 $\mathcal A$ 的论域不重复地列成 $a_1,\ldots,a_k$，其中 $k\ge 1$。取互不相同的变量 $x_1,\ldots,x_k,z$。先像练习 1.4 那样列出所有 $x_i\ne x_j$（$i<j$），并加入覆盖整个论域的公式
$$
\forall z\,\bigl((z=x_1)\vee\cdots\vee(z=x_k)\bigr).
$$
再按 $\mathcal A$ 中各符号的解释补充如下公式：

- 对每个常元 $c$，若 $c^{\mathcal A}=a_i$，加入 $c=x_i$。
- 对每个 $n$ 元函数符号 $f$ 和每个下标元组 $(i_1,\ldots,i_n)\in\{1,\ldots,k\}^n$，找出唯一满足 $f^{\mathcal A}(a_{i_1},\ldots,a_{i_n})=a_j$ 的 $j$，加入 $f(x_{i_1},\ldots,x_{i_n})=x_j$。
- 对每个 $n$ 元关系符号 $R$ 和每个这样的下标元组，若 $(a_{i_1},\ldots,a_{i_n})\in R^{\mathcal A}$，加入 $R(x_{i_1},\ldots,x_{i_n})$；若不属于，加入 $\neg R(x_{i_1},\ldots,x_{i_n})$。下标有重复的元组也要检查。

把列出的公式合取，再在最外面依次加上 $\exists x_1\cdots\exists x_k$，得到 $\chi_{\mathcal A}$。因为符号有限、每个元数有限、$k$ 也有限，这里确实只有有限多个合取项；即使没有非逻辑符号且 $k=1$，仍有覆盖论域的那一项。按定义 1.2，所得是 $L$-句子，其中没有把元素名称 $a_i$ 当成语言中的常元。

若 $\mathcal B\models\chi_{\mathcal A}$，取定义 1.3 给出的见证 $b_1,\ldots,b_k$。互异和覆盖条件说明 $a_i\mapsto b_i$ 是双射。常元和函数的等式分别保证这个双射把指定元素和函数结果送到正确位置。每个关系元组都写了肯定式或否定式，因而属于关系的元组仍属于，不属于的仍不属于。三类条件正是定义 1.6 的同构条件。

反过来，$\mathcal A$ 本身以 $a_1,\ldots,a_k$ 为见证满足 $\chi_{\mathcal A}$；若 $\mathcal A\cong\mathcal B$，命题 1.7 便给出 $\mathcal B\models\chi_{\mathcal A}$。最后，若 $\mathcal B\equiv\mathcal A$，定义 1.8 同样给出 $\mathcal B\models\chi_{\mathcal A}$，再用已经证明的正向结论得到 $\mathcal A\cong\mathcal B$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 在 $L_0$ 中仍有子结构包含，因为定义 2.1 对保留下来的每个符号所要求的条件都没有变。

对任一 $L$-结构 $\mathcal M$，在同一赋值下，$L_0$-公式在 $\mathcal M$ 和 $\mathcal M|_{L_0}$ 中的真值相同。按第一章 1.2 的求值规则，先沿项的构造归纳：变量的取值不变，项所用的常元和函数的解释也不变，所以项值相同。再沿公式的构造归纳：等号比较同样的项值，关系原子式使用的是保留下来的同一关系；布尔联结词用同一真值表；量词在同一论域中取值，且对每个扩充赋值，子公式都由归纳假设给出同样的真值。

现在任取 $L_0$-公式 $\varphi(\bar u)$ 和来自 $A$ 的参数 $\bar a$。它也是 $L$-公式。由上述真值不变性和 $L$ 中的初等性，
$$
\mathcal A|_{L_0}\models\varphi(\bar a)
\ \Longleftrightarrow\
\mathcal A\models\varphi(\bar a)
\ \Longleftrightarrow\
\mathcal B\models\varphi(\bar a)
\ \Longleftrightarrow\
\mathcal B|_{L_0}\models\varphi(\bar a).
$$
按定义 2.1，限制到 $L_0$ 后仍然初等。

反过来不成立。取 $L_0=\{<\}$、$L=\{<,\cdot\}$，以及例题 2.7 的有理数与实数结构。它们在 $L$ 中有子结构包含，例题 2.6 证明忘掉乘法后初等，例题 2.7 则证明带乘法时不初等。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 先设 $(S,<)\preccurlyeq(\mathbb R,<)$。对每个 $p\in S$，实数中有比 $p$ 小的数 $p-1$，也有比 $p$ 大的数 $p+1$。所以分别用 $p$ 作参数的存在式 $\exists x\,(x<u)$ 和 $\exists x\,(u<x)$ 在实数中为真。由定义 2.1，它们在 $(S,<)$ 中也为真，于是 $S$ 没有最小元也没有最大元。若 $p,q\in S$ 且 $p<q$，则以 $p,q$ 为参数的 $\exists x\,(u<x\land x<v)$ 在实数中有中点作见证。初等性给出 $S$ 中的见证。

反过来，假设三个次序条件成立。$S$ 非空，次序是限制关系，因此 $(S,<)$ 是 $(\mathbb R,<)$ 的子结构。任取公式、来自 $S$ 的参数和一个实数见证 $b$。把不同的参数值排成递增序列。若 $b$ 等于某个参数，取 $c=b$；若它夹在相邻两个参数之间，按题设在两者之间选 $c\in S$；若它落在所有参数的左边或右边，分别用无最小元或无最大元的条件选 $c\in S$。没有参数时，任选 $c\in S$。这样 $b,c$ 相对于所有参数的比较结果都相同。引理 2.5 给出固定各参数、把 $b$ 送到 $c$ 的严格递增双射。和例题 2.6 一样，这是实数纯线序到自身的同构，故由第一章 1.3，公式在原赋值和送过去的赋值下真值相同。于是 $c$ 也是实数结构中的见证。定理 2.4 给出初等性。

对 $S=\mathbb Q\cap(0,1)$，任意 $p\in S$ 的两侧分别有 $p/2$ 和 $(p+1)/2$，仍在 $S$ 中；任意 $p<q$ 之间有有理中点 $(p+q)/2$，也在 $S$ 中。所以它是初等子结构。对 $S=\mathbb Q\cap[0,1)$，$0$ 是最小元，所以它不是初等子结构。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 若 $\mathcal B\models\exists x\,\psi(x)$，取实数见证 $b$。平移 $h(t)=t-b$ 是严格递增的双射，因此是 $\mathcal B$ 在纯线序语言中的自同构。它把赋值 $x=b$ 送到 $x=0$；没有其他自由变量的赋值需要固定。由第一章 1.3 的同构保真，$\mathcal B\models\psi(0)$。若 $x$ 本来也没有自由出现，同样的保真结论适用于空赋值。

现在取 $u=0$，考察 $\exists x\,(u<x)$。它在 $\mathcal B$ 中有见证 $1$，但 $\mathcal A$ 唯一的元素 $0$ 不能作见证。$\mathcal A$ 是限制次序给出的非空子结构，所以可用定理 2.4：带参数的见证条件失败，$\mathcal A$ 不是初等子结构。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 取 $b\in B$ 使 $\mathcal B\models\psi(b,\bar a)$。若 $b\in A$，它已经是所求见证。否则 $b=\ast$。参数只有有限多个，选一个自然数 $j$，不等于任何参数的第一坐标，令 $d=(j,0)\in A$。如果没有参数，可以取 $j=0$。

在 $\mathcal B$ 中，把赋值 $x=\ast$ 换成 $x=d$，每个有关的原子式真值都不变：$\ast$ 和 $d$ 都不等于任何参数，与任何参数在两个方向上都不满足 $E$；它们各自等于自身，也各自与自身满足 $E$。只涉及参数的原子式没有改变赋值。语言中没有常元或函数，因此这些检验涵盖了所有原子式。沿布尔联结词归纳，整个无量词公式的真值不变，故 $\mathcal B\models\psi(d,\bar a)$。

但是句子
$$
\exists x\,\forall y\,(E(x,y)\to y=x)
$$
在 $\mathcal B$ 中为真，见证是 $\ast$。它在 $\mathcal A$ 中为假：任给 $x=(i,j)$，取 $y=(i,j+1)$，就有 $E(x,y)$ 成立而 $y\ne x$。由定义 2.1，初等子结构必须保留句子的真值，所以 $\mathcal A$ 不是初等子结构。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 记题中的有限解集为 $F$。设 $F$ 有元素不在 $A$ 中，把 $F\cap A$ 枚举成 $\{d_1,\ldots,d_k\}$。在原条件后加上
$$
x\ne v_1\ \land\ \cdots\ \land\ x\ne v_k,
$$
其中 $v_1,\ldots,v_k$ 是新变量，分别赋值 $d_1,\ldots,d_k$。若 $k=0$，就不加条件。新公式在 $\mathcal B$ 中有见证，因为 $F$ 中不在 $A$ 的解没有被排除；但它没有来自 $A$ 的见证，因为原来在 $A$ 中的解恰好都被排除了。这与定理 2.4 矛盾。因此 $F\subseteq A$；$F$ 为空时结论也成立。

逆命题不成立。在只有逻辑等号、没有非逻辑符号的语言中，取 $B=\mathbb N$、$A=\{0,1\}$。此时 $A$ 给出一个非空子结构。对任意来自 $A$ 的参数，若某个公式在 $\mathcal B$ 中有一个解 $b\notin A$，则任取 $c\notin A$，交换 $b,c$ 并固定其他元素；若 $b=c$，就取恒等映射。这是同一等号结构的自同构，固定所有参数，并把 $x=b$ 的赋值送到 $x=c$。由第一章 1.3 的同构保真，$c$ 也是解。由于 $B\setminus A$ 是无限集，该公式不可能只有有限多个解。因此这个子结构满足题中的有限解条件。

然而，给 $u,v$ 分别赋值 $0,1$，公式 $x\ne u\land x\ne v$ 在 $\mathcal B$ 中有见证 $2$，却没有来自 $A$ 的见证。由定理 2.4，$\mathcal A$ 不是初等子结构。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。**

1. 若没有元素实现 $p(x)$，则对每个 $a\in |M|$，都可以选一条 $a$ 不满足的公式 $\varphi_a(x)\in p(x)$。由于 $|M|$ 有限，$\{\varphi_a(x):a\in |M|\}$ 是 $p(x)$ 的有限子集。它在 $M$ 中没有见证，因为每个候选元素 $a$ 都被自己的 $\varphi_a(x)$ 排除。这与定义 3.4 中的有限可实现性矛盾。
2. 列出 $|M|=\{a_1,\ldots,a_k\}$。带这组参数的断言
   $$
   \forall x\,(x=c_{a_1}\lor\cdots\lor x=c_{a_k})
   $$
   在 $M$ 中为真。按 3.2 节的初等扩张定义，它在任意初等扩张 $N$ 中也真。因为这些名字仍指原来的元素，$N$ 没有任何新元素。又因为 $M$ 是 $N$ 的子结构，同一论域上的符号解释也都相同，故 $N=M$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 对每个 $n\ge 2$，令
$$
\lambda_n=\exists x_1\cdots\exists x_n\,
\bigwedge_{1\le i<j\le n}x_i\ne x_j,
$$
并令 $\lambda_1$ 为 $\exists x\,(x=x)$。$\lambda_n$ 表示论域至少有 $n$ 个元素。因此
$$
T\cup\{\lambda_n:n\ge 1\}
$$
不可满足：它的任何模型都将是 $T$ 的无限模型。

由定理 3.2 的逆否命题，这个句子集有一个不可满足的有限子集 $\Gamma_0$。取 $T_0=\Gamma_0\cap T$，取 $m$ 为 $\Gamma_0$ 中出现的 $\lambda_n$ 的下标与 $1$ 的最大值。若 $T_0$ 有一个至少含 $m$ 个元素的模型，它就满足 $\Gamma_0$ 中出现的每条 $\lambda_n$，也满足其中来自 $T$ 的每条句子。这与 $\Gamma_0$ 不可满足矛盾。所以 $T_0$ 的每个模型都少于 $m$ 个元素。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 在某个初等扩张中可实现的充要条件是
$$
\text{对所有 }a\in A,\ b\in B,\qquad a+1<b.
$$
这里的加一是在通常整数中计算，不是线序语言里的运算符号。

由命题 3.6，只需检验在 $M$ 中的有限可实现性。若 $p_{A,B}(x)$ 有限可实现，则对每对 $a\in A$、$b\in B$，两条条件 $c_a<x$ 和 $x<c_b$ 在整数里有一个共同见证。这个整数至少为 $a+1$，所以 $a+1<b$。反之，考虑任意有限清单。若上下界都出现，就取其中最大的下界 $a_*$，用 $a_*+1$ 作见证；给出的条件保证它小于清单中的每个上界。若只有下界，仍取最大下界加一；若只有上界，取最小上界减一；若清单为空，取 $0$。这就证明了有限可实现性。

在上述充要条件成立时，再分四种情形判断原结构中是否有见证：

- 若 $A,B$ 都非空，固定任意 $b\in B$，则 $b-2$ 是 $A$ 的一个整数上界。非空且有上界的整数集有最大值 $a_*$：从某个整数上界减去集合中的各元素，所得非负整数集有最小值。于是 $a_*+1$ 大于每个下界，又小于每个上界。
- 若只有 $A$ 非空，恰在 $A$ 有整数上界时可实现。见证本身就是上界；反过来，任取一个整数上界再加一就是见证。
- 若只有 $B$ 非空，恰在 $B$ 有整数下界时可实现。见证本身就是下界；反过来，任取一个整数下界再减一就是见证。
- 若两者都为空，任意整数都能实现这组空条件。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 在语言 $\{E\}$ 中，先放入简单无向图的两条公理：
$$
\forall x\,\neg E(x,x),\qquad
\forall x\forall y\,(E(x,y)\to E(y,x)).
$$
再放入恰有两个邻点的句子
$$
\forall x\exists y\exists z\Bigl(
y\ne z\land E(x,y)\land E(x,z)
\land\forall w\,(E(x,w)\to(w=y\lor w=z))
\Bigr).
$$
对每个 $m\ge 3$，放入句子
$$
\neg\exists v_0\cdots\exists v_{m-1}
\left(
\bigwedge_{0\le i<j<m}v_i\ne v_j
\ \land\
\bigwedge_{i=0}^{m-1}E(v_i,v_{i+1})
\right),
$$
其中最后一项的 $v_m$ 是 $v_0$。这条句子禁止长度恰为 $m$ 的简单环。

给定任意有限子集，取 $\ell\ge 3$，并使 $\ell$ 大于该子集禁止的所有环长。把 $\ell$ 个顶点排成一个圈，只在相邻顶点之间连边。这个有限图是简单无向图，每点恰有两个邻点。它的任何简单环一旦经过某个顶点，就必须使用该点的两个邻点，因为经过这一点的前后两条边不同，而该点总共只有两条边。沿圈反复应用这个事实，环必须包含全部 $\ell$ 个顶点，所以它没有更短的简单环。由定理 3.2，整套句子有模型。

若所得图有限，就能取一条顶点互异的最长路径 $v_0,\ldots,v_k$。论域非空且每点有邻点，所以 $k\ge 1$。终点 $v_k$ 有一个不同于 $v_{k-1}$ 的邻点。若它不在路径上，就可以延长路径；若在路径上，由于无自环且它不是 $v_{k-1}$，它只能是某个 $v_j$，其中 $j\le k-2$。此时从 $v_j$ 沿路径走到 $v_k$ 再回到 $v_j$，得到长度至少为 $3$ 的简单环。两种情形都矛盾，所以模型必为无限图。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 对每个 $m\ge 1$，令 $\delta_m(x)$ 表示“$x$ 至少有 $m$ 个邻点”：
$$
\delta_m(x)=
\exists y_1\cdots\exists y_m
\left(
\bigwedge_{1\le i<j\le m}y_i\ne y_j
\ \land\
\bigwedge_{i=1}^{m}E(x,y_i)
\right).
$$
当 $m=1$ 时省去要求两两不同的合取项。对任意非空有限批这样的条件，设最大下标为 $m$，取 $C_{m+1}$ 中任一点便可同时满足它们。空批条件也有见证。由命题 3.6，存在 $G\preccurlyeq H$ 和 $b\in |H|$，使 $b$ 满足所有 $\delta_m(x)$。因此 $b$ 有无限多个邻点。

任取旧顶点 $a$，设它在 $G$ 中的邻点恰为 $a_1,\ldots,a_k$。若 $k>0$，则带旧参数的断言
$$
\forall y\,\bigl(E(c_a,y)\to(y=c_{a_1}\lor\cdots\lor y=c_{a_k})\bigr)
$$
在 $G$ 中为真；若 $k=0$，则用 $\neg\exists y\,E(c_a,y)$。按 3.2 节的同参数条件，这些断言在任意初等扩张中仍真。因此旧点没有新邻点。特别地，$b$ 不是旧点；又因为边关系仍然对称，$b$ 的邻点也都不是旧点。

最后，$G$ 满足句子
$$
\forall x\forall y\forall z\,
\bigl((E(x,y)\land E(x,z)\land y\ne z)\to E(y,z)\bigr),
$$
因为同一顶点的邻点都在同一个 $C_n$ 中。这个句子在 $H$ 中仍真，所以 $b$ 的任意两个不同邻点都相邻。$b$ 和它的全部邻点一起组成所求的无限团。

</div>
