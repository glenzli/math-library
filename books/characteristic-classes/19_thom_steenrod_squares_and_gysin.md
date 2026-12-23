# 第十九章　Thom 类的 Steenrod 平方与嵌入的 Gysin 映射

第十一章从实射影丛的一条多项式关系读出了 Stiefel–Whitney 类。但当一个向量丛来自子流形的法向方向时，还可以问：把该子流形的上同调推入环境空间，怎样算它的 Steenrod 平方？桥梁正是模二 Thom 类。平方后的 Thom 类仍能通过 Thom 同构写成底空间类乘原类；本章证明这些新系数与第十一章的系数完全相同，并据此直接算嵌入类的平方。

## 19.1　平方改变了 Thom 类的次数，没改变它的相对空间

本章所有上同调系数均为 $\mathbb F_2$。设 $\pi:E\to B$ 为紧光滑流形上的实秩 $r$ 向量丛，取圆盘与球面丛对 $(D(E),S(E))$。沿用第十一、十二章的模二 Thom 类 $U_E$ 及同构
$$
a\longmapsto \pi^*a\smile U_E:
H^d(B)\xrightarrow{\ \cong\ }H^{d+r}(D(E),S(E)).
$$
为简化式子，写 $aU_E$ 时总是先拉回再作相对杯积。对 Steenrod 平方使用如下经典性质：它在相对上同调上定义（这里也可通过商空间 $D(E)/S(E)$ 的约化上同调理解）；它可加、自然，且满足相对杯积的 Cartan 公式；对次数为 $d$ 的类 $a$，有 $\mathrm{Sq}^0a=a$、$\mathrm{Sq}^d a=a^2$、$\mathrm{Sq}^i a=0$（$i>d$）。总运算 $\mathrm{Sq}=\sum_i\mathrm{Sq}^i$ 保乘法。本文从这些性质开始，不重新构造高阶杯积；可查 [Hatcher，Algebraic Topology，§4.L](https://pi.math.cornell.edu/~hatcher/AT/ATch4.4.pdf#page=69)。

定义 $\widetilde w_i(E)$ 为唯一满足
$$
\mathrm{Sq}^i(U_E)=\widetilde w_i(E)\,U_E
\tag{19.1}
$$
的 $i$ 次类。由 Thom 同构和不稳定性，$\widetilde w_0(E)=1$，超过秩的 $\widetilde w_i$ 都为零。自然性同时用在两件事上：拉回丛时 Thom 类拉回为 Thom 类，平方和拉回交换。因此 $\widetilde w_i$ 也是自然的。

**定理 19.1。** 式 (19.1) 的 $\widetilde w_i(E)$ 等于第十一章用实射影丛定义的 $w_i(E)$。

**证明。** 首先取线丛 $L$。唯一可能的正次平方是 $\mathrm{Sq}^1 U_L=U_L^2$。相对杯平方也可先把其中一份 $U_L$ 忘掉相对条件再与另一份相乘：这是相对杯积的相容性，两个相对部分都取 $S(L)$ 时，它们的并仍是 $S(L)$。忘掉相对条件得到 $D(L)$ 的绝对类；圆盘丛回缩到零截面，故此类正是底空间模二欧拉类的拉回。第 11.1 节已证线丛的这一欧拉类等于 $w_1(L)$，所以 $\mathrm{Sq}(U_L)=(1+w_1(L))\,U_L$。

其次，$U_{E\oplus F}$ 是两份 Thom 类在直和上的相对杯积。可先取外积丛，再沿底空间对角线拉回；每根纤维上，两份生成元的乘积仍是直和纤维的模二生成元。Cartan 公式于是给 $\widetilde w(E\oplus F)=\widetilde w(E)\widetilde w(F)$。最后按第 11.3 节在迭代实射影丛上把 $E$ 拉回并分成线丛，拉回上同调是单射。在线丛分裂后，两个定义都给同一个乘积 $\prod_j(1+w_1(L_j))$，因此在原空间中也相等。$\square$

特别地，对一般秩 $r$ 的 $E$，$U_E^2=w_r(E)U_E$：左侧是 $r$ 次平方，右侧是 Thom 读数；忘掉相对条件又看到 $w_r(E)$ 就是模二欧拉类。下面的公式则同时使用较低平方，不只是再算一次顶类。

## 19.2　嵌入之后再平方，必须乘一个法丛因子

设 $i:X\hookrightarrow Y$ 是无边界闭流形之间的光滑嵌入，余维为 $r$，法丛为 $\nu_i$。由第十二章的管状邻域构造，模二 Gysin 映射 $i_!:H^d(X)\to H^{d+r}(Y)$ 先把 $a$ 送到 $a U_{\nu_i}$，再用管状邻域外的坍缩映射从 Thom 空间拉回。因为平方自然且满足 Cartan 公式，
$$
\mathrm{Sq}\big(i_!a\big)=i_!\big(w(\nu_i)\,\mathrm{Sq}(a)\big).
\tag{19.2}
$$
证明只需在 Thom 空间上计算 $\mathrm{Sq}(aU_{\nu_i})=\mathrm{Sq}(a)\mathrm{Sq}(U_{\nu_i})$，然后代入定理 19.1 再拉回。特别地，$\mathrm{Sq}^j(i_!1)=i_!(w_j(\nu_i))$；若法丛平凡，其因子为一，平方便直接与推出交换；更一般地，法丛总类为一时就足够。这里的额外项来自法丛，不来自对 $a$ 的定义作更改。

记 $\int_X a$ 为对模二基本类求值（其他次数取零）。后面会用 Gysin 的配对式
$$
\int_Y i_!a\smile b=\int_X a\smile i^*b .
\tag{19.3}
$$
这可从定义看出：先在管状邻域中把 $b$ 拉回零截面的限制，再把相对 Thom 类与环境基本类配对。每个法圆盘上的 Thom 类对相对基本类取值一，沿法向维数消失后，留下的是 $X$ 上的配对。这与第十二章的自交公式是两种方向的读法。

## 19.3　低次平方如何作用在类 $w_j$ 上

**命题 19.2。** 对 $j\ge1$，在模二上同调中
$$
\begin{aligned}
\mathrm{Sq}^1 w_j &= w_1 w_j+(j-1)w_{j+1},\\
\mathrm{Sq}^2 w_j &= w_2 w_j+j\,w_1w_{j+1}+\binom{j-1}{2}w_{j+2}.
\end{aligned}
\tag{19.4}
$$
其中 $w_j=w_j(E)$，系数模二化，超过秩的项为零。

**证明。** 通过上同调单射的分裂空间计算即可。在那里，令 $x_s=w_1(L_s)$ 为各线因子的类，$w_j$ 是 $x_s$ 的第 $j$ 个基本对称式。因为 $\mathrm{Sq}(x_s)=x_s+x_s^2$，$\mathrm{Sq}^1 w_j$ 是每个平方自由的 $j$ 元单项式中刚好把一个变量加倍所得之和。乘积 $w_1w_j$ 也产生这些项各一次，此外每个 $j+1$ 个不同变量的项出现 $j+1$ 次；减去这部分（在 $\mathbb F_2$ 即加上），得到第一式。

对 $\mathrm{Sq}^2w_j$，刚好有两个不同变量被加倍，因此只保留含两个平方因子的项。在 $w_2w_j$ 中，此种项各出现一次；含一个平方因子且总共有 $j+1$ 个不同变量的项，各出现 $j$ 次（可从其余 $j$ 个变量选一个与重复变量一起进入 $w_2$）；全为不同变量的项出现 $\binom{j+2}{2}$ 次。$w_1w_{j+1}$ 中后一对类型分别出现一次、$j+2$ 次。因此加上 $j\,w_1w_{j+1}$ 消去一个平方因子的类型，剩下的多余系数为 $\binom{j+2}{2}+j(j+2)$，模二等于 $\binom{j-1}{2}$。加上最后一项即得结论。$\square$

例如 $j=1$ 时第二式右侧的前两项同为 $w_1w_2$，恰好相消，与 $\mathrm{Sq}^2w_1=0$ 一致；不能只从 $w_1w_2$ 的总次数是三就断言它应留下。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 令 $L$ 是 $\mathbb{RP}^4$ 的重言线丛，$x=w_1(L)$。计算相对类 $xU_L$ 的 $\mathrm{Sq}^1$ 与 $\mathrm{Sq}^2$，解释为什么后一个结果仍非零。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 在 $\mathbb{RP}^3\times\mathbb{RP}^3$ 上把两个重言线丛拉回后相加，方向类记为 $a,b$。分别用 Cartan 公式和 (19.4) 计算 $w_2$ 的两个正次平方。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 考虑线性嵌入 $i:\mathbb{RP}^2\hookrightarrow\mathbb{RP}^4$。用直线图坐标说明法丛是两条重言线丛对偶的直和，求 $i_!1$，并分别用实射影空间的平方公式与 (19.2) 求它的 $\mathrm{Sq}^2$。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 对秩三实丛，将 $w_3$ 的一、二、三次平方分别写成各 $w_i$ 的乘积。若丛已定向，哪一项必然为零？

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 在 $X=\mathbb{CP}^2$ 上用二次生成元 $h$，设 $\Delta:X\hookrightarrow X\times X$ 为对角嵌入。用 (19.3) 求 $\Delta_!1$ 的 Künneth 展开，再算其 $\mathrm{Sq}^2$ 与 $\mathrm{Sq}^4$，分别辨认 $\Delta_!h$ 与 $\Delta_!h^2$。

</div>
