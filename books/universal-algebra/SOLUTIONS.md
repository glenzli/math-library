# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 按定义 1.3，从内到外分别得到
$$
s^{\mathbf A}(v)=(a-0)-b=a-b,\qquad
t^{\mathbf A}(v)=a-(0-b)=a+b.
$$
取 $a=0,\ b=1$，两项的值分别为 $-1$ 和 $1$。这一赋值就足以否定定义 1.4 中的全称条件，所以 $\mathbf A$ 不满足 $s\approx t$。

对任意 $a\in\mathbb Z$，都有 $a-0=a$，所以 $\mathbf A$ 满足 $m(x,e)\approx x$。但在 $x$ 取 $1$ 时，$m(e,x)$ 的值为 $-1$，不等于 $1$，所以 $\mathbf A$ 不满足 $m(e,x)\approx x$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 记 $P=\{1,2\}$、$Q=\{2,3\}$。无论是否保留两个常元，任何含 $P,Q$ 的子代数都必须按定义 1.6 包含
$$
P\cap Q=\{2\},\qquad P\cup Q=U.
$$
所以它的载体至少包含 $F=\{\{2\},P,Q,U\}$。在 $F$ 中，除了 $P,Q$ 这一对，其余任意两个元素都可按包含关系比较。对可比较的两个集合，交集是较小者，并集是较大者，二者仍在 $F$ 中；对 $P,Q$，上面的计算已经给出了结果。因此 $F$ 对交、并封闭，且非空。在只保留交、并的签名下，$F$ 承载所求的最小子代数。

在原签名下还必须包含 $\varnothing$ 和 $U$；$U$ 已经在 $F$ 中，所以任何候选载体都必须包含 $F\cup\{\varnothing\}$。加入 $\varnothing$ 后，新出现的交、并也不会产生别的集合，因为 $\varnothing\cap S=\varnothing$、$\varnothing\cup S=S$。故 $F\cup\{\varnothing\}$ 包含两个常元且对交、并封闭，由定义 1.6 它承载原签名下的最小子代数。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 设 $h$ 保持二元运算，记 $p=h(0)$、$q=h(1)$。由 $0+1=1$ 和定义 1.8，
$$
q=\max(p,q),
$$
所以 $p\le q$。对 $n\ge 1$，若 $h(n)=q$，则
$$
h(n+1)=\max(h(n),h(1))=\max(q,q)=q.
$$
从 $h(1)=q$ 出发归纳，得到一切正整数都被送到 $q$。

反过来，任取 $p,q\in\{0,1\}$ 且 $p\le q$，令 $h(0)=p$，并令 $h(n)=q$ 对每个 $n\ge 1$ 成立。若两个加数都是 $0$，则和被送到 $p$，而 $\max(p,p)=p$。若至少一个加数为正，则和为正，被送到 $q$；两个加数的像中至少一个为 $q$，另一个不大于 $q$，所以它们的最大值也是 $q$。这就验证了保持二元运算的条件。

因此恰有三种映射：$(p,q)=(0,0)$ 时恒取 $0$，像集为 $\{0\}$；$(p,q)=(0,1)$ 时把正整数都送到 $1$，像集为 $\{0,1\}$；$(p,q)=(1,1)$ 时恒取 $1$，像集为 $\{1\}$。加入指定常元后，定义 1.8 还要求 $h(0)=0$，所以只有前两种仍是同态。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 写成 $C=\{a\in A:h(a)\in D\}$。对任意元数 $n>0$ 的运算符号 $f$ 及任意 $a_1,\ldots,a_n\in C$，所有 $h(a_i)$ 都属于 $D$。由于 $\mathbf D\le\mathbf B$，定义 1.6 给出 $f^{\mathbf B}(h(a_1),\ldots,h(a_n))\in D$。由定义 1.8，
$$
h\bigl(f^{\mathbf A}(a_1,\ldots,a_n)\bigr)
=f^{\mathbf B}\bigl(h(a_1),\ldots,h(a_n)\bigr)\in D,
$$
所以 $f^{\mathbf A}(a_1,\ldots,a_n)\in C$。对每个零元符号 $f$，又有 $h(f^{\mathbf A}())=f^{\mathbf B}()\in D$，所以 $f^{\mathbf A}()\in C$。这验证了闭性，故只要 $C$ 非空，定义 1.6 就给出 $\mathbf A$ 的子代数。若至少有一个零元符号，刚才的论证已经给出了 $C$ 的一个元素。

没有零元符号时，取 $\mathbf A=\mathbf B=(\mathbb N_0,+)$，令 $h$ 恒取 $0$。对任意 $a,b\in\mathbb N_0$，$h(a+b)=0=0+0=h(a)+h(b)$，所以 $h$ 是同态。取 $D=\mathbb N_{>0}$，由例 1.7 它承载 $\mathbf B$ 的子代数。没有任何 $a$ 的像属于 $D$，故 $C=\varnothing$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由命题 1.12，$I=h[A]$ 非空，并以 $\mathbf B$ 限制下来的运算构成子代数 $\mathbf I$。令 $k:A\to I$，$k(a)=h(a)$。由于 $\mathbf I$ 的每个运算都是 $\mathbf B$ 中同名运算的限制，定义 1.8 中对 $h$ 成立的等式对 $k$ 仍成立，包括零元运算的等式。因此 $k:\mathbf A\to\mathbf I$ 是同态，并且按 $I$ 的定义是满射。

设 $V$ 为 $s,t$ 中出现的全部变量组成的集合，任取赋值 $w:V\to I$。对每个 $x\in V$，选取 $v(x)\in A$ 使得 $k(v(x))=w(x)$。这样只需选有限多个元素；若 $V=\varnothing$，就取空赋值。所得 $v$ 满足 $k\circ v=w$。由命题 1.11 以及 $\mathbf A\models s\approx t$，
$$
s^{\mathbf I}(w)
=k\bigl(s^{\mathbf A}(v)\bigr)
=k\bigl(t^{\mathbf A}(v)\bigr)
=t^{\mathbf I}(w).
$$
由定义 1.4，$\mathbf I\models s\approx t$。若 $h$ 满射，则 $I=B$，继承的运算就是 $\mathbf B$ 本身的运算，故 $\mathbf B\models s\approx t$。

反例取签名 $\Sigma_{\mathrm u}$ 下的 $\mathbf A=(\{0\},+,0)$、$\mathbf B=(\mathbb N_0,+,0)$，以及包含映射 $h(0)=0$。它保持 $0+0=0$ 和指定常元，因而是同态，但不是满射。等式 $m(x,x)\approx x$ 在 $\mathbf A$ 中成立，因为唯一可能的输入是 $0$；在 $\mathbf B$ 中取 $x$ 的值为 $1$，左边是 $2$，右边是 $1$，所以 $\mathbf B$ 不满足它。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1**

同块关系比较的是块编号是否相等，满足自反性、对称性和传递性。任取 $x\in C_i$、$y\in C_j$。若 $i<j$，则 $C_i$ 中每个元素都小于 $C_j$ 中每个元素，故最小值在 $C_i$ 中、最大值在 $C_j$ 中。若 $i>j$，则 $y<x$，最小值在 $C_j$ 中、最大值在 $C_i$ 中。若 $i=j$，最小值和最大值都是 $x,y$ 中的元素，都在 $C_i$ 中。

因此，两种运算的结果所在的块只由 $i,j$ 决定，满足定义 2.2 的相容性。两个零元运算的相容性分别由 $0\,\theta\,0$ 和 $4\,\theta\,4$ 保证，所以 $\theta$ 是同余。按式 (2.2)，商代数的底集是 $\{C_0,C_1,C_2\}$，运算为
$$
C_i\wedge C_j=C_{\min(i,j)},\qquad
C_i\vee C_j=C_{\max(i,j)}.
$$
两个零元运算的值分别为 $[0]_\theta=C_0$ 和 $[4]_\theta=C_2$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2**

记 $t=(1,1)$，两类为 $\{t\}$ 和 $L\setminus\{t\}$，记同类关系为 $\theta$。逐坐标取最小值时，结果等于 $t$ 当且仅当两个输入都等于 $t$。换成同类代表不会改变任一输入是否等于 $t$，所以也不会改变结果所在的类。于是 $\theta$ 与 $\wedge$ 相容。零元运算的相容性就是 $t\,\theta\,t$。

但是 $(1,0)\,\theta\,(0,0)$，固定另一个输入为 $(0,1)$ 后，有
$$
(1,0)\vee(0,1)=t,\qquad
(0,0)\vee(0,1)=(0,1).
$$
两个结果分属两类，故 $\theta$ 与 $\vee$ 不相容，不是整个代数的同余。由命题 2.5 的必要性，不可能在这两个类上另行规定同签名的运算，使自然映射成为同态。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3**

设 $f$ 是一个 $n$ 元运算符号，先考虑 $n>0$。给定两组输入，且 $a_i\,\theta\,b_i$ 对每个位置 $i$ 都成立。依次把第 $1$ 个到第 $n$ 个位置从 $a_i$ 换成 $b_i$。令
$$
v_j=f^{\mathbf A}(b_1,\ldots,b_j,a_{j+1},\ldots,a_n)
\qquad(0\le j\le n),
$$
其中 $v_0$ 是尚未替换时的值，$v_n$ 是全部替换后的值。对每个 $1\le j\le n$，计算 $v_{j-1}$ 和 $v_j$ 的两组输入只在第 $j$ 个位置可能不同，故题设给出 $v_{j-1}\,\theta\,v_j$。由于 $n$ 有限，反复用传递性可得 $v_0\,\theta\,v_n$。这正是定义 2.2 要求的相容性。若 $n=0$，两次运算都是同一个常量，自反性已给出相容性。故 $\theta$ 是同余。

反之，若 $\theta$ 是同余，只替换一个位置时，其余位置上的旧输入与新输入相同，因自反性而等价。这样每个位置上的两项都等价，定义 2.2 便保证两个运算结果等价，所以逐位置的条件也是必要的。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4**

两个代数的签名都只有加法。对任意 $(x,y),(u,v)\in\mathbb Z^2$，
$$
h\bigl((x,y)+(u,v)\bigr)
=2(x+u-y-v)
=2(x-y)+2(u-v)
=h(x,y)+h(u,v).
$$
所以 $h$ 是同态。它的值都是偶数，而每个偶数 $2k$ 都由 $(k,0)$ 取到，故像集是 $2\mathbb Z$，像代数使用限制后的普通加法。

令 $\theta=\ker h$。由定义 2.7，$(x,y)\,\theta\,(u,v)$ 当且仅当 $x-y=u-v$，也就是 $u-x=v-y$。因此
$$
[(x,y)]_\theta=\{(x+t,y+t):t\in\mathbb Z\}.
$$
由定理 2.9，从 $(\mathbb Z^2,+)/\theta$ 到 $(2\mathbb Z,+)$ 的同构是
$$
\bar h([(x,y)]_\theta)=2(x-y).
$$
逆映射为 $\bar h^{-1}(2k)=[(k,0)]_\theta$。事实上，$\bar h([(k,0)]_\theta)=2k$；反过来，$(x-y,0)$ 和 $(x,y)$ 的坐标差都是 $x-y$，故它们属于同一个核类。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5**

1. 若公式给出映射，任取 $a\,\theta\,b$，由式 (2.1) 有 $[a]_\theta=[b]_\theta$。同一输入必须给出同一输出，故 $[a]_\psi=[b]_\psi$，再用式 (2.1) 得 $a\,\psi\,b$。因此 $\theta\subseteq\psi$。反过来，若 $\theta\subseteq\psi$，则两个代表元指向同一个 $\theta$ 类时，也指向同一个 $\psi$ 类，故公式良定义。

   在 $\theta\subseteq\psi$ 时，对每个 $n$ 元符号 $f$，按两边的商运算公式 (2.2)，有
   $$
   \begin{aligned}
   p\bigl(f^{\mathbf A/\theta}([a_1]_\theta,\ldots,[a_n]_\theta)\bigr)
   &=[f^{\mathbf A}(a_1,\ldots,a_n)]_\psi\\
   &=f^{\mathbf A/\psi}\bigl(p([a_1]_\theta),\ldots,p([a_n]_\theta)\bigr).
   \end{aligned}
   $$
   当 $n=0$ 时，这正是把 $[f^{\mathbf A}()]_\theta$ 送到 $[f^{\mathbf A}()]_\psi$。故 $p$ 保持每个基本运算。任一 $[a]_\psi$ 都是 $p([a]_\theta)$，所以 $p$ 是满同态。

2. 由定义 2.7 和式 (2.1)，
   $$
   [a]_\theta\,\eta\,[b]_\theta
   \quad\Longleftrightarrow\quad
   p([a]_\theta)=p([b]_\theta)
   \quad\Longleftrightarrow\quad
   a\,\psi\,b.
   $$
   这个描述与 $\theta$ 类代表元的选择无关，因为 $p$ 已经是良定义的映射。由命题 2.8，$\eta$ 是 $\mathbf A/\theta$ 上的同余。两个商代数使用与 $\mathbf A$ 相同的签名，且第 1 问证明了 $p$ 满射，因此定理 2.9 给出所求同构：
   $$
   (\mathbf A/\theta)/\eta\longrightarrow\mathbf A/\psi,\qquad
   \bigl[[a]_\theta\bigr]_\eta\longmapsto [a]_\psi.
   $$

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。**

（1）由定义 3.1，积的常元是 $(0,u)$，且 $s(x,b)=(1-x,s^{\mathbf B}(b))$。因此 $s$ 互换 $(0,u)$ 与 $(1,v)$，也互换 $(0,v)$ 与 $(1,u)$。

（2）若 $\pi_2\circ h=\operatorname{id}_{\mathbf B}$，则 $h(b)=(k(b),b)$，其中 $k=\pi_1\circ h$。投影是同态（命题 3.2），所以当 $h$ 是同态时，$k$ 也保运算。反过来，若 $k$ 是同态，命题 3.3 把 $k$ 和恒等同态合在一起，得到所需的 $h$。

设 $k(u)=a$。保持 $s$ 要求 $k(v)=1-a$，而 $k(s^{\mathbf B}(v))=a=1-k(v)$，所以这个赋值对另一个输入也保持 $s$。若有常元，保持 $c$ 还要求 $k(u)=0$，故唯一答案为
$$
h(u)=(0,u),\qquad h(v)=(1,v).
$$
去掉常元后，$a=0,1$ 都可以。除了原来的同态，还多出一个 $h(u)=(1,u),\ h(v)=(0,v)$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 记
$$
d=(0,0),\qquad s=(0,1),\qquad t=(1,0),\qquad u=(1,1).
$$
若子代数同时包含 $s,t$，就必须包含它们的交 $d$ 和并 $u$，因而是整个积。若不同时包含 $s,t$，则两个投影都满射会迫使它包含 $d$ 和 $u$：没有 $d$ 时，要在第一坐标取到 $0$ 就必须有 $s$，要在第二坐标取到 $0$ 就必须有 $t$；没有 $u$ 时，要分别在两个坐标取到 $1$，也必须同时有 $t,s$。

故所求的底集只有
$$
\{d,u\},\qquad \{d,s,u\},\qquad \{d,t,u\},\qquad \{d,s,t,u\}.
$$
前三个集合在逐坐标的序下都是链，任取两元素，它们的交和并就是其中较小的和较大的那个，因而对两种运算都封闭。最后一个集合是整个积。这四个集合都含 $d,u$，足以让两个坐标各取到 $0,1$。

所求的单射同态可以取 $g(x)=(x,0)$。第一坐标是恒等同态；第二坐标是常值函数，因 $\min(0,0)=\max(0,0)=0$ 而保持两种运算。由命题 3.3，$g$ 是同态。第一坐标能区分 $0,1$，所以 $g$ 单射，但第二坐标不能取到 $1$，因此 $g$ 不是次直嵌入。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 积中的每个元素都可以写成 $([a]_\alpha,[b]_\beta)$。按命题 3.4，$x$ 被送到这个元组，当且仅当 $[x]_\alpha=[a]_\alpha$ 且 $[x]_\beta=[b]_\beta$。等价类相等恰好意味着代表元等价，因此这两个等式正是题中的两个关系条件。于是每个元组都有原像，当且仅当对每对 $a,b$ 都有这样的 $x$。

在满射的条件下，若 $x,y$ 都满足要求，则它们有相同的 $\alpha$ 类，也有相同的 $\beta$ 类，所以 $(x,y)\in\alpha\cap\beta$。若交为 $\Delta_A$，便有 $x=y$，故原像恰有一个。

取练习 3.2 的两元素链 $\mathbf L$，令 $\mathbf A=\mathbf L\times\mathbf L\times\mathbf L$。令 $\alpha$ 为第一投影的核，$\beta$ 为第二投影的核。投影由命题 3.2 是同态，故这两个核是同余。每条关系都只要求一个指定坐标相等，所以既能等同不同的元组，又不会等同所有元组。对任意 $a,b\in A$，取 $x=(a_1,b_2,0)$，就有 $a\mathrel{\alpha}x$ 且 $x\mathrel{\beta}b$，故 $\delta$ 满射。但 $(0,0,0)$ 和 $(0,0,1)$ 在这两个坐标上都相同，故 $\delta$ 不单射。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** $p,q$ 是投影，由命题 3.2 是同态。对 $r$，积中的加法逐坐标进行，而模 $2$ 加法满足交换律和结合律，所以
$$
r\bigl((x,y)+(x',y')\bigr)
=(x+x')+(y+y')
=(x+y)+(x'+y')
=r(x,y)+r(x',y').
$$
又有 $r(0,0)=0$，因此 $r$ 也是同态。三个函数都取到 $0,1$：这是投影的满射性，而 $r(t,0)=t$。

若两个元素同时有相同的 $p$ 值、$q$ 值，它们的两个分量都相同，故 $\ker p\cap\ker q=\Delta_A$。再与 $\ker r$ 相交，结果仍为 $\Delta_A$，因为每条核关系都包含相等关系。由定理 3.6，三个核对应的对角映射是次直嵌入。

在每个商中用相应函数的取值标记核的类。这些标记各自是双射，因为三个函数都满射，且它们的核恰好按取值相等来划分类。这样，对角映射就写成 $(x,y)\mapsto(x,y,x+y)$。给定任意 $a,b\in\{0,1\}$：

- 要让 $(p,q)=(a,b)$，取 $(x,y)=(a,b)$；
- 要让 $(p,r)=(a,b)$，取 $(x,y)=(a,a+b)$；
- 要让 $(q,r)=(a,b)$，取 $(x,y)=(a+b,a)$。

后两种选择用到 $a+a=0$。因此任取两个坐标都满射到相应的两因子积。但三个坐标不能任意搭配：例如 $(0,0,1)$ 不在像中，因为前两项是 $0$ 时，第三项必须是 $0$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 写 $u_i=\pi_i\circ e$。命题 3.2 给出投影的同态性，复合保持每个基本运算和常元，故 $u_i$ 是同态。由定义 3.5，它还是满射。按 3.3 节的核关系结论，$\theta_i=\ker u_i$ 是同余。任取 $a,b\in A$，有
$$
\begin{aligned}
(a,b)\in\bigcap_{i=1}^n\theta_i
&\iff u_i(a)=u_i(b)\quad\text{对每个 }i\\
&\iff e(a)=e(b)\\
&\iff a=b.
\end{aligned}
$$
第二个等价使用元组的逐坐标相等，最后一个等价使用 $e$ 的单射性。因此交为 $\Delta_A$。

由于 $[a]_{\theta_i}=[b]_{\theta_i}$ 当且仅当 $u_i(a)=u_i(b)$，题中的 $\phi_i$ 不依赖代表元，而且是单射。它的满射性来自 $u_i$ 的满射性。对任意正元数运算符号 $f$，由前章的商运算公式和 $u_i$ 的同态性，
$$
\begin{aligned}
\phi_i\bigl(f^{\mathbf A/\theta_i}([a_1]_{\theta_i},\ldots,[a_r]_{\theta_i})\bigr)
&=u_i\bigl(f^{\mathbf A}(a_1,\ldots,a_r)\bigr)\\
&=f^{\mathbf B_i}\bigl(u_i(a_1),\ldots,u_i(a_r)\bigr).
\end{aligned}
$$
对常元符号 $c$，有 $\phi_i([c^{\mathbf A}]_{\theta_i})=u_i(c^{\mathbf A})=c^{\mathbf B_i}$。因此 $\phi_i$ 是双射同态。任取 $\mathbf B_i$ 中的一组运算输入，把它们写成各自唯一的 $\phi_i$ 像，再对上述运算等式施加 $\phi_i^{-1}$，便得到逆函数保持正元数运算的等式；常元等式也表明逆函数保常元。故 $\phi_i$ 是同构。

逐坐标应用 $\phi_i$ 得到从商代数的积到 $\prod_i\mathbf B_i$ 的同构：按定义 3.1，它和逐坐标应用 $\phi_i^{-1}$ 得到的逆函数都保运算。对任意 $a\in A$，命题 3.4 的 $\delta(a)$ 在这个同构下变成
$$
\bigl(\phi_i([a]_{\theta_i})\bigr)_{i=1}^n
=\bigl(\pi_i(e(a))\bigr)_{i=1}^n=e(a).
$$
因此逐坐标识别后的对角映射就是 $e$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1**　按命题 4.3，
$$
\widehat v(s(x\star e)\star y)=s^A((-1)-0)-2=0-2=-2.
$$
由定义 4.1，$e$ 和 $s(x)$ 是不同的项：前者是叶子，后者是复合项。但 $\widehat v(e)=0$，$\widehat v(s(x))=-1+1=0$，所以 $\widehat v$ 不单射。

记 $s^n(e)$ 为在 $e$ 上接连应用 $n$ 次 $s$ 所得的项，$s^0(e)=e$。由 $s^A$ 的定义，对 $n\ge 0$ 归纳得 $\widehat v(s^n(e))=n$。又有 $\widehat v(e\star s^n(e))=0-n=-n$。每个整数都是这两种形式之一，故 $\widehat v$ 满射。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2**　由命题 4.3，$\widehat u$ 和 $\widehat v$ 都是同态。它们的复合仍保持每个基本运算，并且
$$
(\widehat v\circ\widehat u)\circ\eta_X=\widehat v\circ u=w.
$$
所以 $\widehat v\circ\widehat u$ 是 $w$ 的一个同态延拓。由命题 4.3 的唯一性，它等于 $\widehat w$。

同时代入时，原来左边的 $x$ 换成 $y\star e$，原来右边的 $y$ 换成 $x$，故 $\widehat u(x\star y)=(y\star e)\star x$。分两次替换则先得到 $(y\star e)\star y$，再得到 $(x\star e)\star x$。第二次替换也改动了第一次填入的项。依定义 4.1，最终得到的两个项不同。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3**　先取底集为 $\{0,1\}$ 的代数 $B$，令 $e^B=1$，$s^B$ 为常值 $0$ 的函数。将 $x$ 赋值为 $0$，由命题 4.3 得同态 $h:T\to B$。它使 $s(x)$ 和 $x$ 等像。按命题 4.7 的证明，同态的等像关系是同余，故 $\rho\subseteq\ker h$。但 $h(s(e))=0$、$h(e)=1$，所以 $[s(e)]_\rho\ne[e]_\rho$。在 $T/\rho$ 中给 $x$ 赋值为 $[e]_\rho$，两边分别取值 $[s(e)]_\rho$ 和 $[e]_\rho$，恒等式不成立。

对于 $\theta$，任取项 $r$，以 $r$ 代入 $x$ 都给出 $[s(r)]_\theta=[r]_\theta$。根据定义 4.1，所有项都是 $s^n(x)$ 或 $s^n(e)$，其中 $n\ge 0$；每类因而都等于 $[x]_\theta$ 或 $[e]_\theta$。为区分这两个类，取底集为 $\{0,1\}$、零元解释为 $1$、一元运算为恒等函数的代数。它满足 $s(x)\approx x$；将 $x$ 赋值为 $0$，命题 4.7 给出的同态把 $[x]_\theta$ 和 $[e]_\theta$ 分别送到 $0$ 和 $1$。所以商有两个元素，零元为 $[e]_\theta$，一元运算是恒等函数。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4**　没有变量，项的叶子只能是 $e$；由定义 4.1，每个项都是 $s^n(e)$，其中 $n\ge 0$。以 $s^n(e)$ 代入 $y$，得到 $[s^{n+2}(e)]=[s^n(e)]$。逐次将指数减去 $2$，可知每个类是 $[e]$ 或 $[s(e)]$。

这两个类不同：取底集为 $\{0,1\}$ 的代数，令 $e$ 的解释为 $0$，并让 $s$ 交换 $0$ 和 $1$。交换两次回到原值，所以它满足恒等式。由命题 4.7，空赋值延拓出的同态把 $[e]$、$[s(e)]$ 分别送到 $0$、$1$。于是 $Q$ 恰有两个元素，零元为 $[e]$，一元运算交换这两个类。

对任意满足该式的 $A$，命题 4.7 保证空赋值恰有一个同态延拓。这个同态必须把 $[e]$ 送到 $e^A$，把 $[s(e)]$ 送到 $s^A(e^A)$。因此它单射当且仅当这两个值不同，满射当且仅当 $|A|=\{e^A,s^A(e^A)\}$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5**　把 $j$ 看作到 $G$ 的赋值，由 $F$ 的唯一延拓性质得到同态 $f:F\to G$，使 $f\circ i=j$。同理，$i$ 给出同态 $k:G\to F$，使 $k\circ j=i$。于是 $(k\circ f)\circ i=i$。恒等同态也满足这个条件，由 $F$ 的唯一延拓性质，$k\circ f$ 是 $F$ 的恒等同态。另一方面，$(f\circ k)\circ j=j$，同样由 $G$ 的唯一延拓性质得到 $f\circ k$ 是 $G$ 的恒等同态。故 $f$ 是同构；任何满足 $f\circ i=j$ 的同态都已被唯一性确定。

若满足 $E$ 的代数 $A$ 中有两个不同元素 $a,b$，任取不同的 $x,x'\in X$。给 $x$ 赋值为 $a$，给 $x'$ 赋值为 $b$，其余变量都赋值为 $a$。该赋值延拓为从 $F$ 到 $A$ 的同态，因而 $i(x)$ 和 $i(x')$ 的像不同。于是 $i(x)\ne i(x')$，所以 $i$ 单射。

作为反例，取只有零元符号 $e$ 的签名，令 $Y=\{u,v\}$、$E=\{u\approx v\}$，并取 $X=\{p,q\}$。在任何满足 $E$ 的代数中，可以把任意两个元素分别赋给 $u,v$，而恒等式迫使它们相等。因此这样的代数只有一个元素。命题 4.7 的商本身满足 $E$，所以它把 $p,q$ 送到同一个类，生成元映射不单射。

</div>
