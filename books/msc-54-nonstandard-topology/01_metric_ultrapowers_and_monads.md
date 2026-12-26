# 第一章　怎样把一个序列变成一个点

把 $1/n$ 与零逐项比较，每一项都严格大于零。把它和任意正数 $r$ 逐项比较，除去有限项后又都严格小于 $r$。如果把这整个序列当作一个数，并要求两种比较继续有效，就会得到严格为正的无穷小数。普通实数无法同时满足全部这些不等式。要给这个新数留出位置，先要决定什么时候把两个序列认作同一个对象，以及在变换代表序列后，哪些比较仍能保持原来的真假。

## 1.1 可以同时相信哪些指标

取 $\mathbb N=\{1,2,\ldots\}$。普通收敛只关心余有限集合，即补集为有限集的指标集合。但仅凭余有限性，无法在偶数集和奇数集中选出一个可用来比较序列的集合。超滤把这种选择延伸到每一对互补集合。

**定义 1.1（滤子、超滤和自由超滤）。** 在 $\mathbb N$ 上，一个滤子 $\mathcal F$ 是包含 $\mathbb N$、不包含空集的集合族 $\mathcal F\subseteq\mathcal P(\mathbb N)$。若 $A\in\mathcal F$ 且 $A\subseteq B\subseteq\mathbb N$，则 $B\in\mathcal F$。若 $A,B\in\mathcal F$，则 $A\cap B\in\mathcal F$。若再要求对每个 $A\subseteq\mathbb N$，$A$ 与 $\mathbb N\setminus A$ 恰有一个在 $\mathcal F$ 中，就称 $\mathcal F$ 为超滤。一个不含有限集的超滤称为自由超滤，等价地，它含有每个余有限集。这一等价直接来自补集的二选一性质。

固定超滤 $\mathcal U$ 后，若 $A\in\mathcal U$，就称 $A$ 为 $\mathcal U$-大。有限个大集的交仍大，故非空。若有限个集合的并为 $\mathbb N$，至少有一个集合大，否则各补集都大，它们的交为空。若这些集合两两不交，则恰有一个大。这条有限覆盖规则可以用来比较有限种可能的结果。

**外部输入。** 本书固定使用自然数上的任一自由超滤 $\mathcal U$。其存在性可由 Zorn 引理得到。这里使用的 Zorn 引理断言，若一个非空偏序集中的每条链都有上界，则它有极大元。下面给出从这个集合论输入到自由超滤的构造。该存在性结果亦见 Terence Tao 2013 年讲义第一节引理 1。[Ultraproducts as a Bridge Between Discrete and Continuous Analysis](https://terrytao.wordpress.com/2013/12/07/ultraproducts-as-a-bridge-between-discrete-and-continuous-analysis/)

**引理 1.2（延伸滤子）。** 自然数上的每个滤子 $\mathcal F_0$ 都包含在某个超滤中。若 $\mathcal F_0$ 含有每个余有限集，则这个超滤是自由的。

**证明。** 把包含 $\mathcal F_0$ 的滤子按包含关系排序。非空链的并仍是滤子，因为链中任意两个集合分别所属的两个滤子可比较，故这两个集合落在同一个滤子里，可以取交。向上封闭与排除空集也由各滤子的条件继承。空链可取 $\mathcal F_0$ 为上界。由 Zorn 引理，存在极大滤子 $\mathcal F$。

若 $A\notin\mathcal F$ 而 $A^c=\mathbb N\setminus A$ 也不在 $\mathcal F$，则对每个 $F\in\mathcal F$，$F\cap A$ 都非空，否则 $F\subseteq A^c$ 会给出 $A^c\in\mathcal F$。考虑集合族

$$
\mathcal F'=\{B\subseteq\mathbb N:\text{存在 }F\in\mathcal F\text{ 使 }F\cap A\subseteq B\}.
$$

它含有 $\mathcal F$ 与 $A$，对两个成员分别取见证 $F_1,F_2$，用 $F_1\cap F_2$ 即得两成员之交仍属于 $\mathcal F'$。向上封闭由定义可见，且各 $F\cap A$ 非空，故 $\varnothing\notin\mathcal F'$。这得到一个严格更大的滤子，违背极大性。因而至少有一个互补集合在 $\mathcal F$ 中，二者不能同在，否则交为空。故 $\mathcal F$ 是超滤。若它含所有余有限集，就排除所有有限集。余有限集本身组成滤子，从它出发即得到自由超滤。

自由性保证每个大集有无穷多个指标，因此可以从中选出任意靠后的指标。但可数交未必大。例如每个尾集 $\{n:n\ge k\}$ 都大，而这些尾集的交为空。

## 1.2 同一个序列类中的运算和大小

**定义 1.3（集合的超幂）。** 对集合 $X$，在 $X^{\mathbb N}$ 上规定

$$
(x_n)\sim_{\mathcal U}(y_n)
\quad\Longleftrightarrow\quad
\{n:x_n=y_n\}\in\mathcal U.
$$

自反性来自 $\mathbb N\in\mathcal U$，对称性来自相等的对称性。若两次相等各在一个大集上发生，则在两大集的交上得到第三次相等，故有传递性。定义 ${}^*X=X^{\mathbb N}/\mathord{\sim_{\mathcal U}}$，记序列类为 $[x_n]$，称之为超点。标准点 $x\in X$ 通过常序列嵌入，记作 $\iota_X(x)=[x,x,\ldots]$。两个不同常值从未相等，故 $\iota_X$ 是单射。空集的超幂仍为空，因为没有从 $\mathbb N$ 到空集的序列。

对 $X=\mathbb R$，在 ${}^*\mathbb R$ 中定义

$$
[a_n]+[b_n]=[a_n+b_n],\qquad
[a_n][b_n]=[a_nb_n],\qquad
[a_n]<[b_n]\ \Longleftrightarrow\ \{n:a_n<b_n\}\in\mathcal U.
$$

更换任一代表序列时，两批逐项数据在一个大集上完全一致。因此和、积的代表序列在一个大集上一致，而原比较指标集若为大，和这个一致集取交便仍为大，并包含在新比较指标集内。对称地，新的比较也蕴含原比较。所以三个定义都与代表无关。

加法逆由 $[-a_n]$ 给出，实数的环法则逐项成立。若 $[a_n]\ne 0$，则 $\{n:a_n\ne0\}\in\mathcal U$，令 $b_n=1/a_n$ 于该集合内，其余处取零，就有 $[a_n][b_n]=1$。大小关系的三歧性来自 $\{n:a_n<b_n\}$、$\{n:a_n=b_n\}$ 和 $\{n:a_n>b_n\}$ 对指标的有限划分。传递性以及与加法和正数乘法相容的性质，可在相关大集的交上逐项检查。由此得到有序域 ${}^*\mathbb R$。以下将常值实数视作它的有序子域。对 $\alpha=[a_n]$，若 $\alpha\ge0$，则在大集 $\{n:a_n\ge0\}$ 上有 $|a_n|=a_n$。若 $\alpha<0$，则在大集 $\{n:a_n<0\}$ 上有 $|a_n|=-a_n$。所以有序域的绝对值满足 $|[a_n]|=[\,|a_n|\,]$。

称两个超实数 $\alpha,\beta$ **无穷接近**，记作 $\alpha\approx_{\mathbb R}\beta$，若对每个实数 $\varepsilon>0$ 都有 $|\alpha-\beta|<\varepsilon$。无穷接近零的超实数叫无穷小。对 $\eta=[1/n]$，每项都正，所以 $\eta>0$。对每个实数 $r>0$，$\{n:1/n<r\}$ 余有限，所以 $\eta<r$。因此 $\eta$ 是一个非零无穷小，其倒数 $[n]$ 大于每个实数。

## 1.3 在度量超幂中找回标准点

设 $(X,d)$ 为度量空间，$d:X\times X\to\mathbb R_{\ge0}$。定义超距离

$$
{}^*d:{}^*X\times{}^*X\to({}^*\mathbb R)_{\ge0},
\qquad {}^*d([x_n],[y_n])=[d(x_n,y_n)].
$$

两个代表各自更换后，在它们一致指标集的交上，两组距离相同，故定义良好。对称性、非负性和三角不等式逐项成立。若 ${}^*d([x_n],[y_n])=0$，则 $\{n:d(x_n,y_n)=0\}=\{n:x_n=y_n\}$ 为大集，故两超点相等，反向也成立。标准点之间的超距离就是原来的实距离。

**定义 1.4（无穷接近、单子和近标准点）。** 称 $\xi,\zeta\in{}^*X$ 无穷接近，记 $\xi\approx_X\zeta$，若 ${}^*d(\xi,\zeta)<\varepsilon$ 对每个实数 $\varepsilon>0$ 成立。展开即

$$
[x_n]\approx_X[y_n]
\quad\Longleftrightarrow\quad
\{n:d(x_n,y_n)<\varepsilon\}\in\mathcal U
\quad\text{对每个实数 }\varepsilon>0.
$$

取 $X=\mathbb R$ 与通常距离，这与上节对超实数的定义一致。无穷接近是等价关系。自反与对称由超距离继承。若 $\xi\approx_X\zeta$ 且 $\zeta\approx_X\omega$，对任意 $\varepsilon>0$ 取两段的距离上界 $\varepsilon/2$，三角不等式给出 ${}^*d(\xi,\omega)<\varepsilon$。

点 $x\in X$ 的**单子**是 $\mu_X(x)=\{\xi\in{}^*X:\xi\approx_X\iota_X(x)\}$。若 $\xi$ 落在某个标准点的单子内，则称 $\xi$ 近标准。此时 $x$ 唯一，因为若 $\iota_X(x)\approx_X\iota_X(y)$，就有 $d(x,y)<\varepsilon$ 对每个 $\varepsilon>0$ 成立，而标准距离只能为零。在近标准点上写 $\operatorname{st}_X(\xi)=x$，称为标准部分。它取值于 $X$。当 $X=\varnothing$ 时，其定义域也为空。

**命题 1.5（单子与子列）。** 对度量空间 $X$、点 $x\in X$ 及普通序列 $(x_n)$，若 $x_n\to x$，则 $[x_n]\in\mu_X(x)$。若 $[x_n]\in\mu_X(x)$，则 $(x_n)$ 至少有一个子列收敛于 $x$。

**证明。** 若普通序列收敛，每个正半径对应的指标集合都余有限，因而属于 $\mathcal U$。反过来，对每个 $k\ge1$，令 $A_k=\{n:d(x_n,x)<1/k\}$。由单子条件，$A_k$ 大，故有无穷多个指标。令 $n_0=0$，依次从 $A_k$ 取 $n_k>n_{k-1}$，可具体取大于前一个指标的最小成员。于是 $d(x_{n_k},x)<1/k$，子列收敛到 $x$。

固定同一枚 $\mathcal U$ 时，较弱的单子条件确实允许不收敛的代表序列。偶数和奇数集中的一个在 $\mathcal U$ 中，记为 $A$。令 $x_n=0$ 于 $A$，$x_n=1$ 于它的补集，则 $[x_n]=\iota_{\mathbb R}(0)$，但 $(x_n)$ 有取值分别恒为零和一的两个无限子列。反过来也不能靠一条收敛子列判断整个超点属于哪个单子，因为子列的指标未必为大集。

## 1.4 有界的超实数都有标准部分

**命题 1.6（实数的标准部分）。** 对 $\alpha\in{}^*\mathbb R$，存在 $a\in\mathbb R$ 使 $\alpha\approx_{\mathbb R}a$，当且仅当存在标准实数 $M>0$ 使 $|\alpha|<M$。这样的超实数称为有限超实数。

**证明。** 若有这样的 $a$，由 $|\alpha-a|<1$ 和三角不等式得 $|\alpha|<|a|+1$。反过来，若 $|\alpha|<M$，则 $S=\{r\in\mathbb R:r\le\alpha\}$ 非空，因为 $-M\in S$，且有实上界 $M$。由实数的上确界性质，令 $a=\sup S$。任给 $\varepsilon>0$，存在 $r\in S$ 满足 $a-\varepsilon<r$，故 $a-\varepsilon<\alpha$。若 $\alpha\ge a+\varepsilon$，则 $a+\varepsilon\in S$，违背 $a$ 是上界。因此 $\alpha<a+\varepsilon$。两条不等式合在一起给出 $\alpha\approx_{\mathbb R}a$，其唯一性已由单子的定义检验。

**例题 1.7（同一序列在两个空间中的标准部分）。** 取 $x_n=1/(n+1)$。把 $[x_n]$ 视为 $\mathbb R$ 的超点，则普通极限 $0$ 也是标准部分。若将 $X$ 取为 $(0,1)$ 并用实直线的限制距离，相同的代表序列定义了 ${}^*X$ 的超点。对于任意 $a\in X$，当 $n$ 足够大时 $x_n<a/2$，故 $|x_n-a|>a/2$。因此距离小于 $a/2$ 的指标集合不属于 $\mathcal U$，因为它有限。这个超点在 $X$ 中不近标准。下一章将刻画哪些空间的每个超点都有取值于该空间的标准部分。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（奇偶性怎样改变标准部分）。** 设 $\alpha=[(-1)^n+1/n]\in{}^*\mathbb R$。根据偶数集是否属于 $\mathcal U$，求 $\operatorname{st}_{\mathbb R}(\alpha)$，并说明 $\alpha$ 是否等于这个标准实数。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（由正的有限超实数取逆）。** 令 $\beta=[n/(n+1)]$。判断 $\beta$ 与 $0,1$ 的大小关系，求 $\operatorname{st}_{\mathbb R}(\beta)$、$\beta^{-1}-1$ 和 $\operatorname{st}_{\mathbb R}(\beta^{-1})$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（同一单子里的不同超点）。** 在带欧氏距离的 $\mathbb R^2$ 中，令 $\xi=[(1/n,(-1)^n/n)]$、$\zeta=[(0,0)]$、$\omega=[(0,1+1/n)]$。求三者的标准部分，判断 $\xi$ 与 $\zeta$ 是否相等，并比较 ${}^*d(\xi,\zeta)$ 与 ${}^*d(\zeta,\omega)$ 的标准部分。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（固定读取某个指标）。** 改取指标 $n_0\in\mathbb N$ 上的主超滤 $\mathcal U_0=\{A\subset\mathbb N:n_0\in A\}$。验证它是超滤。证明依它构成的 ${}^*X$ 通过 $[x_n]\mapsto x_{n_0}$ 与任意度量空间 $X$ 等距对应，并说明此时“每个超点近标准”为何不能判定紧致性。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5（对每个自由超滤都接近）。** 对度量空间中的序列 $(x_n)$ 和点 $x$，证明 $x_n\to x$ 当且仅当对自然数上的每个自由超滤，在相应的超幂中都有 $[x_n]\approx_X\iota_X(x)$。提示是若序列不收敛到 $x$，可用无穷多个保持一定距离的指标生成一个含余有限集的滤子。

</div>
