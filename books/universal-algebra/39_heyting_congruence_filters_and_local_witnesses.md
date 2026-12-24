# 第三十九章　Heyting 同余与滤子：相等可以由同一份条件见证

在有限下集格中，保蕴涵的商可以靠「保留一块向下闭的坐标」描述。但一个无限代数里未必存在某个最小的保留条件：某次比较所需的条件，可能与另一次比较完全不同。更合适的做法，是把所有已被商视为真的条件放进一个滤子。要比较两个元素时，不必同时检查整个滤子，只须在其中找到一份证据，使两者与这份证据求交以后完全一样。这样的局部办法有一个很实用的好处：合并有限份证据只需要求交，而蕴涵也能限制到同一份证据下比较。

## 39.1 「在 $u$ 之下相同」的两种读法

沿用[蕴涵的伴随关系](37_finite_heyting_implication_and_double_negation.md)，本章的 Heyting 代数 $A$ 不限有限。写

$$
 e(a,b)=(a\Rightarrow b)\wedge(b\Rightarrow a).
$$

则对任意 $u$，

$$
 u\le e(a,b)\quad\Longleftrightarrow\quad u\wedge a=u\wedge b.
$$

确实，左端等价于 $u\wedge a\le b$ 且 $u\wedge b\le a$；各自再与 $u$ 求交，恰好变成两边互相不大于。反向读回伴随关系即可。因此 $e(a,b)$ 是允许局部相等的最大条件。

还需一个关于限制蕴涵的等式：

$$
 u\wedge(a\Rightarrow b)
 =u\wedge\bigl((u\wedge a)\Rightarrow(u\wedge b)\bigr).
$$

两边都不大于 $u$。对任意 $c\le u$，$c$ 不大于左边恰在 $c\wedge a\le b$ 时发生。由于 $c\wedge a\le u$ 且 $c\wedge a=c\wedge(u\wedge a)$，这恰等价于 $c\wedge(u\wedge a)\le u\wedge b$，即 $c$ 不大于右边。故两边相同。这里不是声称 $\Rightarrow$ 可以对任意位置分配，而是先把比较限制在一个共同的 $u$ 以下。

## 39.2 用真值类恢复整条同余

滤子是非空、向上闭且对有限交封闭的子集，因而必含 $1$；允许整个 $A$ 为滤子。给滤子 $F$，令

$$
 a\sim_F b \quad\Longleftrightarrow\quad e(a,b)\in F.
$$

由上节及向上闭性，这也等价于存在 $u\in F$，使 $u\wedge a=u\wedge b$。如果有多对元素要比较，可以把其有限个见证一起求交，得到仍在 $F$ 中的公共见证。

**定理。** $F\mapsto{\sim_F}$ 给出 Heyting 代数的滤子格与同余格的包含序同构。逆映射是取同余的 $1$ 类。

**证明。** 以 $1$ 为见证可得自反性；对称性直接；传递性把两份见证求交即可。要比较对两对输入的运算，先取共同见证 $u$。对交，限制后的结果是限制后两项之交；对并，由分配律同样成立；对蕴涵，由上一节的等式，限制后的结果只取决于两份输入的限制值。所以这个等价关系兼容所有基本运算，是同余。识别 $a$ 与 $1$ 等价于 $e(a,1)=a$ 在 $F$，故 $1$ 类正是 $F$。

反过来，给任意 Heyting 同余 $\theta$，$1$ 类 $F$ 是滤子：它含 $1$，对交闭合；若 $a\,\theta\,1$ 且 $a\le b$，对两边与 $b$ 求并得到 $b\,\theta\,1$。若 $a\,\theta\,b$，则 $a\Rightarrow b$ 和 $b\Rightarrow a$ 都模 $\theta$ 与 $1$ 等同，故 $e(a,b)\in F$。若 $e(a,b)\in F$，以 $u=e(a,b)$ 作相等见证，再把 $u\,\theta\,1$ 代入两边的交，得到 $a\,\theta\,b$。这证明两个构造互逆，且都保持包含关系。

## 39.3 主滤子商就是一个下方区间

若 $F=\uparrow u$，则 $a\sim_F b$ 当且仅当 $u\wedge a=u\wedge b$。在区间 $[0,u]$ 里使用原交、并，最上元改为 $u$，并令 $a\Rightarrow_u b=u\wedge(a\Rightarrow b)$；伴随关系对这个区间里的测试元仍成立。因此 $[0,u]$ 也是 Heyting 代数。映射 $a\mapsto u\wedge a$ 保两个上下端、交、并，并由限制等式保蕴涵，也显然满射。于是主滤子对应的商正是这个区间。

在有限代数中，每个滤子由它的最小元生成；对有限下集格，$u$ 是一个下集，$I\mapsto u\cap I$ 就是[保留下集坐标的商](38_heyting_back_condition_and_boolean_quotients.md)。在无限代数中，滤子未必有最小元，定理仍用每次只需有限见证的方式给出商，并不凭空假定有一个生成条件。

## 习题

<div data-mb-exercise="ch39-ex01">

求三元素 Heyting 链 $0<a<1$ 的全部滤子和相应同余。说明中间的主滤子把哪两个元素识别。

</div>

<div data-mb-exercise="ch39-ex02">

在布尔代数 $2^X$ 中，将主滤子 $\uparrow U$ 化成具体的局部相等关系，并写出相应的商代数和商映射。

</div>

<div data-mb-exercise="ch39-ex03">

求由有限组点对 $(a_i,b_i)$（$1\le i\le r$）生成的 Heyting 同余的 $1$ 类，并给出一个主滤子生成元。

</div>

<div data-mb-exercise="ch39-ex04">

在有限下集格上，用蕴涵的向上闭包公式直接算出 $e(I,J)$。验证对下集 $U$，$U\le e(I,J)$ 等价于 $I,J$ 在 $U$ 中的坐标记录相同。

</div>

<div data-mb-exercise="ch39-ex05">

在 $2^{\mathbb N}$ 中，令 $F$ 为余有限子集的滤子。证明它非主，并准确描述 $I\sim_F J$ 的集合论含义。

</div>
