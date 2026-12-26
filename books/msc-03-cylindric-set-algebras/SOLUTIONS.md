# 习题解答

## 第一章

[返回本章习题](01_cylindrification_and_coordinate_replacement.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 改变第零坐标可以进入 $X$ 当且仅当第一坐标已经为 $1$，所以 $c_0X=U\times\{1\}$。改变第一坐标则要求第零坐标为 $0$，所以 $c_1X=\{0\}\times U$。对 $U\times\{1\}$ 再做 $c_1$，任何赋值都能把第一坐标改为 $1$ 从而进入该集合，得到 $c_1c_0X=U^2$。$X$ 的唯一元素 $(0,1)$ 不在对角上，所以 $c_0(X\cap d_{01})=c_0\varnothing=\varnothing$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** $s\in u_iX$ 当且仅当不存在 $a\in U$ 使 $s[i:=a]\notin X$，即对每个 $a\in U$ 都有 $s[i:=a]\in X$。对 $d_{01}$ 做 $c_0$ 时，改第零坐标为 $s_1$ 就找到见证，所以 $c_0d_{01}=U^2$。做 $u_0$ 时，取与 $s_1$ 不同的那个值就会落到对角之外，每个赋值都被排除，故 $u_0d_{01}=\varnothing$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 改变一个坐标最多增加或删去一个值为 $1$ 的坐标，因此不会改变值为 $1$ 的坐标集是否有限。由定义 1.4 的柱化判定，$c_iX=X$ 对所有 $i$ 成立。任取有限 $J\subseteq\mathbb N_0$，令 $s$ 恒为 $0$，令 $t$ 在 $J$ 上为 $0$ 而在其外为 $1$。$s,t$ 在 $J$ 上相同，$s\in X$ 而 $t\notin X$，因为 $I\setminus J$ 无限。故 $J$ 不能支持 $X$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 将坐标 $1$ 的值设为当前的 $s_0$，不改变 $s_0=1$ 的判据，所以 $r_{1\leftarrow0}X=X$。再把第零坐标改为当前 $s_1$，得到 $r_{0\leftarrow1}(r_{1\leftarrow0}X)=\{s:s_1=1\}$。反过来，先从 $r_{0\leftarrow1}X=\{s:s_1=1\}$ 出发，再把第一坐标改为当前 $s_0$，得到 $r_{1\leftarrow0}(r_{0\leftarrow1}X)=\{s:s_0=1\}$。这两个集合在赋值 $(1,0)$ 处不同。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 若 $k=i$，则 $c_k(d_{ik}\cap d_{kj})=c_i(d_{ii}\cap d_{ij})=c_i d_{ij}=U^I$，因为 $d_{ii}=U^I$，而把第 $i$ 坐标改成当前的 $s_j$ 总能进入 $d_{ij}$。由于 $U$ 有两个不同元素，我们可令 $s_i\ne s_j$，得到一个不在 $d_{ij}$ 中的赋值。因此右边与 $d_{ij}$ 不相等。

</div>

## 第二章

[返回本章习题](02_first_order_formulas_as_assignment_sets.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 当且仅当存在 $a$ 使 $(s_0,a)\in R^{\mathfrak M}$ 且 $a=s_2$ 时，$s$ 属于赋值集合。等号唯一确定了见证，所以该条件等价于 $(s_0,s_2)\in R^{\mathfrak M}$。代入给定的图，所得集合为
$$
\{s:s_0=0,\ s_2=1\}\ \cup\ \{s:s_0=1,\ s_2=2\}.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 第一个公式里，存在量词只绑定第一项中的 $v_0$，所以自由变元指标是 $\{0,1\}$。在给定赋值下，第一项可取 $v_0=0$ 作见证而为真，但第二项用外部取值 $s_0=2$，$R(2,1)$ 为假，故整个合取为假。第二个公式中的存在量词绑定了两个原子式中的 $v_0$，其自由变元指标为 $\{1\}$。取 $v_0=0$，两项都由边 $(0,1)$ 为真，故第二式为真。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 单元素结构中，重设 $v_1$ 的唯一候选仍等于 $s_0$，所以没有见证，赋值集合为空。在至少有两个元素的结构中，对每个 $s_0$ 都能选一个不同值作为见证，赋值集合为整个 $M^I$。在后一类结构中，$\varphi$ 与 $\neg\bot$ 都对应 $M^I$。单元素结构中的 $M^I$ 非空且 $\varphi$ 对应空集，因此这两个公式并非全局等价。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** $\{0\}$ 支持 $X$，因成员条件只读第零坐标。设 $\pi$ 交换底集的 $0,1$。对任何公式，比较 $s$ 与 $\pi\circ s$。原子等式的真值不变，因为 $\pi$ 是双射；布尔运算也保留不变性。若有存在量词，$s[i:=a]$ 经交换后成为 $(\pi\circ s)[i:=\pi(a)]$，所以见证经 $\pi$ 双向搬运。归纳可知每个可定义集合都在这项交换下不变。恒为 $0$ 的赋值属于 $X$，换为恒为 $1$ 后不属于 $X$，因此 $X$ 不可定义。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 取
$$
\theta_n=\exists v_0\cdots\exists v_n
    \bigwedge_{0\le i<j\le n}\neg(v_i=v_j),\qquad \psi=\bot .
$$
在任一大小至多为 $n$ 的结构，给 $n+1$ 个变元赋值必有两者相等，所以 $\theta_n$ 与 $\psi$ 同为空赋值集合。取 $\mathcal C$ 中论域为 $\{1,\ldots,n+1\}$ 的等号结构，让 $v_i$ 依次取值 $i+1$，即找到全部见证。该坐标的 $\theta_n$ 对应整个赋值空间，和 $\psi$ 有别。

</div>

## 第三章

[返回本章习题](03_relation_composition_and_three_variables.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** $R$ 的唯一边终点为 $1$，也是 $S$ 的唯一边起点，所以 $R\mathbin{;}S=\{(0,2)\}$。反过来，$S$ 的边到达 $2$，而 $R$ 只有从 $0$ 出发的边，所以 $S\mathbin{;}R=\varnothing$。$S^\smile$ 从 $2$ 到 $1$，$R^\smile$ 从 $1$ 到 $0$，故 $S^\smile\mathbin{;}R^\smile=\{(2,0)\}=(R\mathbin{;}S)^\smile$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 因 $R\cap R'=\varnothing$，$(R\cap R')\mathbin{;}T=\varnothing$。$R$ 从 $0$ 经 $0$ 接到 $T$ 的终点 $0$，而 $R'$ 从 $0$ 经 $1$ 也可接到 $T$ 的终点 $0$，所以两复合都等于 $\{(0,0)\}$。复合后的交集为 $\{(0,0)\}$。它从两个不同的中点得到同一个端点对。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 若 $s\in R_{02}\cap R_{21}$，则 $(s_0,s_2)$ 与 $(s_2,s_1)$ 都是给定的边。唯一可充当中点的是 $s_2=1$，连同 $s_0=0,s_1=2$。所以交集为 $\{(0,2,1)\}$。$c_2$ 把这个第三坐标放开，结果是 $\{(0,2)\}\times U$，即 $(R\mathbin{;}R)_{01}$。从而 $R\mathbin{;}R=\{(0,2)\}$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** $(x,z)\in G_f\mathbin{;}G_g$ 当且仅当有 $y$ 满足 $y=f(x)$ 和 $z=g(y)$，即 $z=g(f(x))$，所以它是 $g\circ f$ 的图。$G_f^\smile$ 中以 $y$ 为第一坐标的有序对是 $(y,x)$，其中 $x$ 遍历满足 $f(x)=y$ 的元素。对于每个 $y\in U$ 都恰有这样的一个 $x$ 当且仅当 $f$ 既满又单，也正是 $G_f^\smile$ 为全函数图的条件。此时该函数为 $f^{-1}$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 取公式 $\neg(x=y\ \lor\ E(x,y)\ \lor\ E(y,x))$。在四环中，给定 $x=a$，它依次排除等于 $a$、$a+1$、$a-1$ 的 $y$，只留下 $a+2$（模 $4$），恰好是唯一两步终点。对五环作同一计算，留下 $a+2$ 与 $a+3$（模 $5$）。$(0,3)$ 满足这个公式，却不在 $E\mathbin{;}E$ 中。

</div>
