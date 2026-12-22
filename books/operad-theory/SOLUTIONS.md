# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答。** $S$ 是线性的，$B$ 的每个坐标是分别来自两个向量的坐标之积，所以 $B$ 是双线性的。由命题 1.2，三种插入的元数都是 $2$。按式 (1.1)，对任意 $u,v\in\mathbb{R}^2$，
$$
\begin{aligned}
(S\circ_1B)(u,v)&=S(B(u,v))=(u_2v_2,u_1v_1),\\
(B\circ_1S)(u,v)&=B(S(u),v)=(u_2v_1,u_1v_2),\\
(B\circ_2S)(u,v)&=B(u,S(v))=(u_1v_2,u_2v_1).
\end{aligned}
$$
取 $u=(1,0)$、$v=(0,1)$，三个值依次是 $(0,0)$、$(0,1)$、$(1,0)$，两两不同。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答。** 先插 $C$ 时，按定义 1.1，
$$
(F\circ_2 C)(x,t)=F(x,2,t)=2xt.
$$
这一步删除一个外部输入，原第三槽现在是第二槽。因此下一步要用 $\circ_2G$；$\circ_3G$ 不合法，因为这时只有两个槽。所得运算为
$$
((F\circ_2 C)\circ_2 G)(x,y,z)=2x(3yz)=6xyz.
$$
先插 $G$ 时，$(F\circ_3 G)(x,t,y,z)=F(x,t,3yz)=3xtyz$，原第二槽没有移动。因此
$$
((F\circ_3 G)\circ_2 C)(x,y,z)=3x\cdot 2\cdot y\cdot z=6xyz.
$$
这两式也正是命题 1.4 的不同槽规则，其中较早的槽插入了零元运算，所以较晚的槽号从 $3$ 变成 $3+0-1=2$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答。** 第一次插入后，$G$ 的两个槽占据整条输入列的第 $2,3$ 位。因此 $\circ_3H$ 把 $H$ 接到了 $G$ 的原第二槽。此时 $F$ 原第三槽之前共增加了两个输入，编号变成 $5$，所以 $\circ_5K$ 把 $K$ 接到了 $F$ 的原第三槽。

用命题 1.4 的嵌套规则，取 $i=j=2$，先得
$$
T=(F\circ_2(G\circ_2H))\circ_5K.
$$
由命题 1.2，$G\circ_2H$ 是三元运算。对 $F$ 的原第二、第三槽用不同槽规则，位移后的槽号为 $3+3-1=5$，故
$$
T=(F\circ_3K)\circ_2(G\circ_2H).
$$
由式 (1.1)，对任意 $x_1,\ldots,x_6\in V$，
$$
T(x_1,\ldots,x_6)
=F\bigl(x_1,G(x_2,H(x_3,x_4)),K(x_5,x_6)\bigr).
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答。** 设 $e,e'\in P(1)$ 都是单位。由定义 1.5 的左单位规则，$e\circ_1e'=e'$；由右单位规则，$e\circ_1e'=e$。因此 $e=e'$。

定义 1.5 给出的 $\circ_1:P(1)\times P(1)\to P(1)$ 是双线性的。对任意 $a,b,c\in P(1)$，把定义 1.5 所要求的式 (1.3) 用在 $n=m=\ell=1$、$i=j=1$ 的情形，得到
$$
(a*b)*c=(a\circ_1 b)\circ_1 c=a\circ_1(b\circ_1 c)=a*(b*c).
$$
再由两条单位等式，$\mathbf 1*a=a=a*\mathbf 1$，所以 $\mathbf 1$ 是这个一元运算空间中乘法的双侧单位。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答。** 每个坐标都是分别来自两个向量的坐标之积的线性组合，因此 $\mu_\lambda$ 双线性。记 $x=(a,b)$、$y=(c,d)$、$z=(r,s)$。用式 (1.1) 分别展开：
$$
\begin{aligned}
(\mu_\lambda\circ_1\mu_\lambda)(x,y,z)
&=(acr,\lambda acs+(\lambda ad+bc)r),\\
(\mu_\lambda\circ_2\mu_\lambda)(x,y,z)
&=(acr,\lambda a(\lambda cs+dr)+bcr).
\end{aligned}
$$
两值之差是 $(0,(\lambda-\lambda^2)acs)$。若乘法结合，由命题 1.7，这个差对所有输入为零。取 $x=y=(1,0)$、$z=(0,1)$，得到 $\lambda-\lambda^2=0$。反过来，这个条件使差在所有输入上为零。故乘法结合恰在 $\lambda=0$ 或 $\lambda=1$ 时成立。

若 $e=(p,q)$ 是双侧单位，特别地，它得是左单位，即对任意 $(a,b)$ 有
$$
\mu_\lambda(e,(a,b))=(pa,\lambda pb+qa)=(a,b).
$$
取 $(a,b)=(1,0)$ 得 $p=1$、$q=0$，再取 $(a,b)=(0,1)$ 得 $\lambda=1$。当 $\lambda=1$ 时，直接代入可得
$$
\mu_1((1,0),(a,b))=(a,b)=\mu_1((a,b),(1,0)).
$$
所以只有 $\lambda=1$ 时有双侧单位向量，且它只能是 $(1,0)$。这个向量可看作零元运算；它与 $\operatorname{End}(V)$ 的一元单位 $\operatorname{id}_V$ 不是同一个运算。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 的解答。** $T$ 的第一个输入在 $u$ 的唯一槽，第二个是内层 $\mu$ 的左槽。$U$ 本身一元，因为右边的 $c()$ 不占输入。用 $x_1,x_2$ 标出最后的两个外部输入，有
$$
T\circ_1 U=\mu\bigl(u(\mu(x_1,c())),\mu(x_2,c())\bigr),\qquad
T\circ_2 U=\mu\bigl(u(x_1),\mu(\mu(x_2,c()),c())\bigr).
$$
两式的输入都按 $x_1,x_2$ 编号。第一式的第二个输入仍在右边子树的左槽，替成 $c()$ 得 $\mu(u(\mu(x_1,c())),\mu(c(),c()))$，只剩 $x_1$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 的解答。** 只有一种生成顶点，且它总有一个孩子。任一树沿唯一的子树一路走到底，必须在外部输入 $\vert$ 结束，因此每棵树都只有一个输入。记 $u^j$ 为 $j$ 个 $u$ 顶点组成的一元链，$u^0=\vert$。这些链彼此不同，给出一元空间的全部基；所有其他元数的空间为零。将 $u^\ell$ 嫁接到 $u^j$ 的唯一输入，就得到 $u^{j+\ell}$，所以线性对应 $u^j\mapsto t^j$ 保持乘法和单位，给出 $k[t]$。若 $u$ 解释为线性算子 $A$，定理 2.5 的递归求值得 $u^j$ 对应 $A^j$，其中 $A^0=\operatorname{id}_V$。任一有限线性组合相应给出算子的多项式。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 的解答。** 每个一元顶点可收缩掉而不改变外部输入次序。收缩后只有二元顶点，三输入的二元骨架有两种：左梳形与右梳形（例题 2.6 的 $b_3=2$）。每种都有两个二元顶点和三个外部输入。

要放回一元顶点，可以在每个二元顶点的输出边上放一段一元链（包括根顶点伸向树外的输出边），也可以在每个外部输入的位置放一段一元链。因此恰有五个位置。收缩前的树唯一确定骨架和五段链的长度；反过来，给定骨架与这些长度就唯一装回整棵树。总共两个 $u$ 顶点时，要么同处一个位置，共有五种，要么各放一处，共有 $\binom52=10$ 种。两个骨架各有十五种，总数是三十。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 的解答。** 由定理 2.5 的线性版本，给定生成空间上的线性替换会唯一延拓为 Operad 态射 $\Phi$。反向在生成空间上取 $a\mapsto a-b,\ b\mapsto b$，再延拓为 $\Psi$。对生成元复合后，$\Phi\Psi$ 与 $\Psi\Phi$ 都将 $a,b$ 送回自身，因此按泛性质两者都是恒等态射。故 $\Phi$ 确为自同构。由双线性，
$$
\Phi(a\circ_2a)
=(a+b)\circ_2(a+b)
=a\circ_2a+a\circ_2b+b\circ_2a+b\circ_2b .
$$
右侧四项的根或内层顶点的标号各不相同，因此是原树基的四个不同元素。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 的解答。** 将 $\mu$ 送到题中的双线性乘法，由定理 2.5 得所求态射。设 $e_x$ 为基中只含单个叶符号 $x$ 的树向量。对任意元数 $n\ge1$ 的基树 $T$，把每个输入都取成 $e_x$，结果是恰按 $T$ 的形状连接叶符号 $x$ 得到的基向量。证明是对 $T$ 的根递归：若只有一个输入边，Operad 单位给出 $e_x$；若根是 $\mu(T_1,T_2)$，两子树按归纳给出对应形状的基向量，再由定义用一个新根连起来。不同的 $T$ 在同一个输入元组上求值得到不同基向量，因此任何非零有限线性组合在这个输入元组上不能取零值。态射在该元数上单射。零元源空间为零，那里也单射。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解答。** 省略 $x$，用 $1,2,3,4$ 标输入的顺序。五棵基树为
$$
A=(((12)3)4),\quad B=((1(23))4),\quad C=((12)(34)),\quad
D=(1((23)4)),\quad E=(1(2(34))).
$$
它们都映到 $\mu_4\ne0$。故组合 $\alpha_A A+\cdots+\alpha_E E$ 在核中恰当且仅当五个系数之和为零。核的基可取 $A-E,B-E,C-E,D-E$：每个差的非 $E$ 项系数单独可读，所以独立；若五系数和为零，原组合就是以前四个系数分别乘这四个差。

逐处用结合关系，在 $A$ 中对左子树使用一次得 $B$，在 $B$ 的根处使用一次得 $D$，在 $D$ 的右子树上使用一次得 $E$。另外 $C$ 的根处以 $X=1,Y=2,Z=(34)$ 使用一次就到 $E$。因此 $A-E=(A-B)+(B-D)+(D-E)$、$B-E=(B-D)+(D-E)$，而 $C-E,D-E$ 各是单次替换所得。这也直接见证这四个差落在关系理想中。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解答。** 记 $x=(a,b)$、$y=(c,d)$、$z=(r,s)$。两种乘法次序分别给
$$
\mu(\mu(x,y),z)=\mu((ac,ad),(r,s))=(acr,acs),\qquad
\mu(x,\mu(y,z))=\mu((a,b),(cr,cs))=(acr,acs).
$$
所以乘法结合。若左单位为 $(p,q)$，则 $\mu((p,q),(c,d))=(pc,pd)$ 必对所有 $c,d$ 等于 $(c,d)$，恰要求 $p=1$，而 $q$ 任意。右单位不存在，因为任何右输入乘到 $(0,1)$ 的右边，都只能给 $\mu((0,1),(r,s))=(0,0)$。

特别地，选择 $e=(1,0)$，就满足给定的结合关系和左单位关系，却不满足右单位关系。定理 2.5 和命题 3.2 使这个例子成为只加前两条关系的商的代数。若第三条关系能从前两条推出，它在此代数上也应成立，矛盾。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解答。** 一张线性映射 $k^2\to k^2$ 保持逐坐标乘法，恰当且仅当它的两个坐标映射 $k^2\to k$ 都保乘法。任一坐标映射可写成 $f(a,b)=\alpha a+\beta b$。输入 $(1,0),(0,1)$ 都幂等，且二者乘积为零，因此 $\alpha^2=\alpha$、$\beta^2=\beta$、$\alpha\beta=0$。域中只能取 $0$ 或 $1$，且不能同时取 $1$。反过来，这三种允许的系数对给出的函数是零映射、第一坐标投影、第二坐标投影，确实都保乘法。

若要保单位，每个坐标还须在 $(1,1)$ 上取值 $1$，所以不能选择零映射。两坐标各选一种投影，得四张映射：
$$
(a,b)\longmapsto(a,a),\quad (a,b),\quad (b,a),\quad (b,b).
$$
若不用保单位，两坐标各有三种独立选择，故有九张映射。根据推论 3.6 的态射判据，这些正是所求的两类 Operad 代数自同态。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解答。** 在 $\mathsf{As}_{\mathrm{nu}}$ 中，新增关系是将非零三元类 $\mu_3$ 置零。若 $n\ge3$，按定理 3.3，
$$
\mu_n=\mu_3\circ_3\mu_{n-2},
$$
所以所有这些类都在新增的理想中。零元空间本来就是零。要证明一、二元空间未被杀掉，取二维向量空间 $V$，基为 $x,y$，规定 $x\cdot x=y$，其余基向量间的乘积为零。任意二元乘积都是 $y$ 的倍数，再从任何一边乘任意向量都得零，因此两个三元插入相等且都为零。该代数的乘法非零，恒等映射也非零，所以在相应的商中 $\mu_2,\mu_1$ 分别非零。综上仅元数一、二的空间一维，其余为零。

若有单位，按定理 3.4，$\mu_3\circ_3\mu_0=\mu_2$、$\mu_2\circ_2\mu_0=\mu_1$。把 $\mu_3$ 置零便依次令 $\mu_2,\mu_1$ 也为零。任何商内运算 $p$ 都满足 $p=\mu_1\circ_1p$，右边因双线性为零。因此在带单位情形，所得 Operad 各元数均为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解答。** 对纯张量，串接把 $(u_1\otimes\cdots\otimes u_n)$ 与 $(w_1\otimes\cdots\otimes w_m)$ 的乘积定义为
$$
u_1\otimes\cdots\otimes u_n\otimes w_1\otimes\cdots\otimes w_m .
$$
利用张量积对各个输入的多线性泛性质，定义从纯张量双线性延拓到各分次空间。直和的元素只涉及有限多个次数，所以全部乘积都有定义。在纯张量上，两种结合次序都给出相同的输入拼接顺序，故任意元素上也结合。零次项 $k$ 通过数乘作用，$1\in k$ 对左右拼接都不改变张量，是单位。

给定线性映射 $f:U\to V$，对 $n\ge1$，将 $u_1\otimes\cdots\otimes u_n$ 送到 $f(u_1)\cdots f(u_n)$。多线性说明它在第 $n$ 次项上定义线性映射，乘法结合保证可以分成任意相邻两块分别相乘，再把两块相乘。令零次映射为 $\lambda\mapsto\lambda 1_V$，拼在一起得一个线性映射 $T(U)\to V$。上述分块性质和零次的定义使它保乘法与单位。反过来，任何这样的延拓在一次项已由 $f$ 给定；所有纯张量都是一次项的乘积，零次元素是单位的标量倍数，而这些元素线性张成 $T(U)$。所以延拓唯一。

若不要求单位，取 $T_+(U)=\bigoplus_{n\ge1}U^{\otimes n}$。正次数相加仍为正，串接使它成为结合代数。对任意不带指定单位的结合代数 $V$，前面的正次数公式仍定义代数态射，纯张量生成性仍给唯一性，不再需要用到零次项或 $1_V$。若 $U=0$，两种自由代数分别为 $k$ 与零代数，也满足相同的泛性质。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 换标逐个改动词的字母。$\sigma_*(123)=231$，再交换 $1,2$ 得 $\tau_*(231)=132$。另一顺序先得 $\tau_*(123)=213$，再用 $\sigma$ 换标得 $\sigma_*(213)=321$。词 $132$ 与 $321$ 不同，且所有顺序的词在 $\mathsf A([3])$ 中是线性无关的基，所以两者不相等。这也核对了左作用的复合按所写的先后换名，并非把置换作逆后才改词。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 第一次插入后的列表为 $(b,v,u,c)$，内部运算为 $p\circ_2 q$。新标签 $u$ 在第三位，故再填 $e$ 得
$$
\bigl((p\circ_2 q)\circ_3 e\bigr)[b,v,c].
$$
若先在 $M$ 的第二位填 $e$，得到 $(q\circ_2 e)[v]$，再插到 $a$，结果为 $\bigl(p\circ_2(q\circ_2e)\bigr)[b,v,c]$。两个内部运算相等，因为嵌套编号是 $2+2-1=3$。

改为在旧标签 $c$ 填 $e$ 时，它在第一次插入之后位于第四位，结果是 $\bigl((p\circ_2 q)\circ_4 e\bigr)[b,v,u]$。先填 $c$ 则得到 $(p\circ_3 e)[b,a]$，再填 $a$ 得 $\bigl((p\circ_3e)\circ_2q\bigr)[b,v,u]$。列表一致，且不同槽公理给出两个内部运算相等，因为 $c$ 的新编号为 $3+2-1=4$。两种填常量的做法都恰好删除一个外部端口。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 记第二章的平面树数为 $b_n$。从例题 2.6 得 $b_0,\ldots,b_5=0,1,1,2,5,14$。对每一棵有 $n$ 个叶子的平面树，$n$ 个不同标签可独立地排在这 $n$ 个位置上，一共有 $n!$ 种。因此对称自由 Operad 的维数为
$$
0,\ 1,\ 2,\ 12,\ 120,\ 1680 .
$$
由第三章的自然商映射逐份对称化，具有任意指定标签列表的树都被送到相同列表的词；每个词可由按此列表标记的右梳形树得到。一元单位也有原像，零元目标为零，故逐分量满射。各正元数目标维数为 $n!$；减去目标维数后，核维数依次为
$$
0,\ 0,\ 0,\ 6,\ 96,\ 1560 .
$$
例如三元时有六种顺序，每种顺序下的两棵树给出一个独立的差，合计六维核。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 将 $a$ 替换成整段 $vu$，得到词 $bvuc$。按指定换标，$b,v,u,c$ 依次变为 $z,t,s,x$，于是先插入后换标给出 $ztsx$。反过来，$bac$ 变成 $zyx$，$vu$ 变成 $ts$；原来的 $a$ 已改名为 $y$，所以把 $ts$ 放在 $y$ 的位置，仍得到 $ztsx$。若把换标后的 $x$ 当成插入点，就会删除原来的 $c$ 而不是 $a$，不再是相同的外部接线。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 对各词分别插入并求和，得到
$$
\mu_{ab}\circ_a\mu_{xy}=xyb+yxb+bxy+byx.
$$
交换结果标签 $y,b$ 后，得到 $xby+bxy+yxb+ybx$。原式的 $xby$ 系数为零，而换标后的系数为 $1$；不同结合词是基，所以这两个元素不同，且这个反例在任意特征都成立。输入的两项分别在自己的全部输入换位下不变，但插入结果不是全部换位不变的元素，因此所取子空间不封闭，不能用原插入构成 Operad。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 每个三元词被送到同一个非零的 $m_{\{a,b,c\}}$，所以和的系数总和为零正好是核的条件。以 $abc$ 为基准，取其余五词各减去 $abc$，得到核的基：每个非基准词恰在其自身那一项中有系数 $1$，故独立；任何系数总和为零的线性组合都可写成这些差的线性组合，故张成。$acb-abc$、$bac-abc$ 已是相邻换位给出的差，其余可写为
$$
\begin{aligned}
bca-abc&=(bca-bac)+(bac-abc),\\
cab-abc&=(cab-acb)+(acb-abc),\\
cba-abc&=(cba-bca)+(bca-bac)+(bac-abc).
\end{aligned}
$$
每对括号内的词都只差一次相邻换位，因而每项确实可由交换关系插入上下文得到。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 每棵三叶二元树有一个单叶子树与另一棵双叶子树接在根上。交换关系允许交换根的两个子树，并允许交换双叶子树的两个标签。所以所有树由三个类张成，其区分是哪个标签单独接在根上，或等价地，哪个无序标签对在根下先相乘。为证没有进一步的关系，用全体无序二元根树（外部叶贴标签）的线性空间作模型。每个这样的树由平面树忘掉各顶点的左右次序得到。嫁接到指定标签与忘掉左右次序相容，因为交换任意节点的两个子树并不会改变各叶的标签和嫁接位置；新树中的左右交换同样会被忘掉。于是对称换标、嫁接和单位从有序树传到这个模型，公理随之成立，交换关系也成立。三种不同标签对的树在模型中是三个不同基元，故在商中独立。

另在基 $u,v$ 上指定交换双线性乘法 $u^2=v,\ v^2=u,\ uv=vu=0$。有 $(uu)v=vv=u$，但 $u(uv)=0$。所以它满足交换关系，却不满足结合律，也不能给出 $\mathsf{Com}$-代数。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 依式 (5.2)，两个展开为
$$
\begin{aligned}
[[a,b],[c,d]]&=B(a,b,c;d)-B(b,a,c;d),\\
[[a,d],[b,c]]&=-[[b,c],[a,d]]
=-B(b,c,a;d)+B(c,b,a;d).
\end{aligned}
$$
为独立验算，在结合词中把第一项直接展开成
$$
(ab-ba)(cd-dc)-(cd-dc)(ab-ba),
$$
以 $d$ 结尾的部分是 $abcd-bacd$。第二个括号直接展开成 $(ad-da)(bc-cb)-(bc-cb)(ad-da)$，以 $d$ 结尾的部分是 $-bcad+cbad$。由定理 5.2，这些末端词的系数分别正好给出上述基系数。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 记两基向量依次为 $u,v$。$s$ 将两者对换；$t_*u=[a,[c,b]]=-u$，$t_*v=[c,[a,b]]=v-u$，末式由 Jacobi 得到。按像的坐标为列，
$$
S=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
T=\begin{pmatrix}-1&-1\\0&1\end{pmatrix}.
$$
相乘得到 $S^2=T^2=I_2$，且
$$
ST=\begin{pmatrix}0&1\\-1&-1\end{pmatrix},\qquad
(ST)^2=\begin{pmatrix}-1&-1\\1&0\end{pmatrix}.
$$
右边再乘一次 $ST$ 得 $I_2$，验证所求三条关系。在特征 $2$ 时把整数系数送入底域，三条等式仍成立。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 取基 $u,z$，令 $[u,u]=z$，其余基向量之间的括号都为零。由双线性，$[\lambda u+\xi z,\mu u+\eta z]=\lambda\mu z$。因此交换输入不改变结果，而在特征 $2$ 中取负也不改变结果，反对称性成立。所有括号值都属于 $kz$，这个子空间与任何向量的括号都为零，所以每个二层嵌套括号单独为零，特别满足 Jacobi。因此第四章的自由性给出求值态射，式 (5.1) 的两条关系都消失，便得到所要求的 Operad 代数。但 $[u,u]=z\ne0$，不是交替括号，因而不是要求交替性的李代数。这说明在特征 $2$ 时，不能从式 (5.1) 中的换位等式推出交替性。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** $(1\,3)$ 把输出次序改成 $(v_3,v_2,v_1)$，三对输入都颠倒，指数为 $1\cdot2+1\cdot3+2\cdot3=11$，故输出为 $-v_3\otimes v_2\otimes v_1$。$(1\,2\,3)$ 将旧位置 $1,2,3$ 送到 $2,3,1$，所以输出次序为 $(v_3,v_1,v_2)$；只有 $v_3$ 分别与 $v_1,v_2$ 颠倒，指数为 $3(1+2)=9$，故也带负号。将 $(1\,3)$ 实现为依次交换位置 $(1,2),(2,3),(1,2)$，三个被交换的向量对依次为 $(v_1,v_2),(v_1,v_3),(v_2,v_3)$，只有中间一对给负号，乘积与直接计算一致。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** $f\otimes g$ 的符号指数为 $(-1)(-2)=2$，其左侧输出 $f(v)$ 的次数为 $-2+1=-1$。随后 $f'\otimes g'$ 的指数为 $3(-1)=-3$，所以总符号为负。直接使用 $f'f\otimes g'g$ 时，右侧映射次数为 $-1+3=2$，指数为 $2(-2)=-4$，符号为正。两边输出同为 $f'f(v)\otimes g'g(w)$ 的相反符号倍；这个差正是式 (6.2) 中 $(-1)^{3\cdot1}$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 在第一槽插入 $a$ 没有前缀，得到一元运算 $w\mapsto f(a,w)$；向其唯一的槽再插入 $b$，得到 $f(a,b)$。若先在第二槽插入 $b$，所得是一元运算 $w\mapsto(-1)^{|w|}f(w,b)$，因为 $b$ 是一次的，而且第一槽的向量在其左边。再插入 $a$ 就得到 $-f(a,b)$。即使最终没有外部输入，在中间阶段跨过了次数为 $1$ 的向量，符号仍在；两式正差 $(-1)^{|a||b|}$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 依次记输入为 $v_1,\ldots,v_5$。左侧先求槽 $3$ 所插 $h$，前缀为 $v_1,v_2$，符号指数 $(-1)(1+2)=-3$；之后求插在第二槽的 $g$，指数为 $2\cdot1=2$，总指数 $-1$。右侧的复合 $g\circ_2h$ 次数为 $1$，插进 $f$ 时指数为 $1\cdot1=1$；在此复合内部求 $h$，它前面只有 $v_2$，指数为 $(-1)\cdot2=-2$，总指数也为 $-1$。因此两式都给
$$
-f(v_1,g(v_2,h(v_3,v_4)),v_5).
$$

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 换标不变即
$$
\mu(v,w)=(-1)^{|v||w|}\mu(w,v).
$$
对奇次 $v=w$，指数为奇数，故 $2\mu(v,v)=0$。若 $2$ 在底域中可逆，得到 $\mu(v,v)=0$。在特征 $2$ 的域上取通常多项式环 $k[x]$，给 $x$ 次数 $1$，取 $\mu$ 为普通乘法。此时 $-1=1$，乘法因交换性满足上述换标关系，但 $x$ 是奇次且 $x^2\ne0$，即为反例。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 令 $\alpha:u\mapsto u$、$\beta:v\mapsto v$、$\gamma:u\mapsto v$、$\delta:v\mapsto u$，每个映射未列出的基向量像为零。次数分别为 $0,0,1,-1$，且 $d=\gamma$。用式 (7.2) 逐项相乘得到
$$
\partial\alpha=\gamma,\qquad
\partial\beta=-\gamma,\qquad
\partial\gamma=0,\qquad
\partial\delta=\alpha+\beta.
$$
例如 $\partial\delta=d\delta+\delta d$ 在 $u,v$ 上分别取恒等。故 $-1$ 次没有非零循环，$0$ 次循环由 $\alpha+\beta$ 张成并恰是 $-1$ 次边界，$1$ 次由 $\gamma$ 张成并恰是 $0$ 次边界。其余次数为零，所以全复形无上同调，且在特征 $2$ 时也成立。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 次数 $0,1,2$ 的基分别为 $u\otimes u$，$u\otimes v,v\otimes u$，以及 $v\otimes v$。式 (7.1) 给出
$$
D(u\otimes u)=v\otimes u+u\otimes v,\quad
D(u\otimes v)=v\otimes v,\quad
D(v\otimes u)=-v\otimes v,\quad D(v\otimes v)=0.
$$
故两种先动一因子再动另一因子的次序分别给正、负 $v\otimes v$。零次微分单射，一次微分的核恰是 $u\otimes v+v\otimes u$ 张成的直线，等于零次的像；二次空间是一次微分的像。于是各次上同调均为零。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 分次乘法来自交换的 $k[x]$ 与关系 $\eta^2=0$，结合且单位为 $1$。两个零次多项式的乘积满足微分 Leibniz 规则，因为 $(fg)'=f'g+fg'$；如果恰有一个一次因子，乘积的一次微分为零，而右侧可能出现的项都含 $\eta^2$，也为零。如果两因子都是一次，乘积和两个微分都为零。又 $d$ 落在次数一后消失，所以 $d^2=0$。

因此 $H^0$ 是通常多项式求导的核，$H^1$ 是求导的陪核乘 $\eta$。特征零时，除常数外的任何非零系数项都产生非零导数，每个 $x^j$ 又是 $x^{j+1}/(j+1)$ 的导数；故 $H^0=k$、$H^1=0$。特征 $p>0$ 时，$x^n$ 的导数恰在 $p\mid n$ 时消失，所以 $H^0=k[x^p]$。次数 $j$ 的单项 $x^j$ 不属于导数的张成，恰当且仅当 $p\mid j+1$。所以 $H^1$ 的 $k$-基是 $x^{p-1+pq}\eta$ 的类，$q\ge0$；等价地，它是 $k[x^p]$ 上由 $[x^{p-1}\eta]$ 自由生成的秩一模。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 改第二项后，新插入减去原插入为 $f\circ_i\partial b$。由于 $f$ 是循环，式 (7.4) 给出
$$
\partial\bigl((-1)^{|f|}f\circ_i b\bigr)=f\circ_i\partial b.
$$
因此括号里的元素正是所需原像。若第一项改成 $f+\partial a$，差为 $(\partial a)\circ_i g$，而 $\partial(a\circ_i g)=(\partial a)\circ_i g$，因为 $\partial g=0$。第一项的微分出现在 Leibniz 规则的第一项，不需要额外符号。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 给任意元数定义次数 $-1$ 的映射 $K(F)=s\circ F$，即先按 $F$ 求值，输出再经 $s$。由 $\partial s=ds+s d=\mathrm{id}_V$ 和式 (7.3) 得
$$
\partial K(F)=(\partial s)F+(-1)^{-1}s\,\partial F
=F-K(\partial F).
$$
所以 $\partial K+K\partial=\mathrm{id}$，这就是收缩同伦。对零元运算，$F:k\to V$ 仍然可以后置 $s$，源微分为零而目标微分照旧，复合公式仍成立。于是所有元数的上同调均为零。

</div>
