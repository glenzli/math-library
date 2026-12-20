# 第一章　有限群的两种 Hopf 代数怎样互为对偶

在只有两个元素的群里，记单位元为 $e$，另一个元素为 $s$，于是 $ss=e$。现在把 $s$ 换成一个函数：它在 $s$ 处取 $1$，在 $e$ 处取 $0$。这个函数与自己逐点相乘，得到的仍是自己，并不会变成只在 $e$ 处取 $1$ 的函数。可见，群元素与这些指示函数虽然一一对应，两边的乘法却对不上。

不过，群乘法可以用来改变函数的输入。给定函数 $f$，把 $f(ab)$ 记在一张以有序对 $(a,b)$ 为索引的表里，就把在乘积处的一次取值改写成了关于两个位置的取值。这张表能不能成为函数代数的一项结构？反过来，函数的逐点乘法又会在群元素那一侧留下什么公式？要回答这两个问题，我们不把群元素换成同名的函数，而是让一个函数和一个群元素配对，读出一个数。

## 1.1 从乘法到余乘法

以下的向量空间和张量积都取在域 $k$ 上。双线性的乘法可以写成从 $H\otimes H$ 到 $H$ 的线性映射。**余乘法**的箭头方向相反：它从 $H$ 到 $H\otimes H$。但它不是乘法的逆映射，也不必为每个输入挑出唯一的一对因子。它的输出可以是许多纯张量的和。

**定义 1.1（Hopf 代数）。** 设 $k$ 是域，$H$ 是 $k$-向量空间，并给定线性映射
$$
m:H\otimes H\to H,\qquad \eta:k\to H,\qquad
\Delta:H\to H\otimes H,\qquad \varepsilon:H\to k,\qquad S:H\to H.
$$
记 $xy=m(x\otimes y)$、$1_H=\eta(1)$。若下列等式成立，就称这些映射使 $H$ 成为 Hopf 代数。$\Delta$、$\varepsilon$、$S$ 分别称为余乘法、余单位和反极。

首先，乘法结合，且 $1_H$ 是双侧单位：对任意 $x,y,z\in H$，
$$
(xy)z=x(yz),\qquad 1_Hx=x=x1_H.
$$
其次，余乘满足余结合律，余单位可以从任意一侧消去一次余乘：
$$
\begin{gathered}
(\Delta\otimes\mathrm{id})\Delta=(\mathrm{id}\otimes\Delta)\Delta,\\
(\varepsilon\otimes\mathrm{id})\Delta=\mathrm{id}
=(\mathrm{id}\otimes\varepsilon)\Delta.
\end{gathered}
$$
这里三重张量积不区分括号，$k\otimes H$ 和 $H\otimes k$ 通过标量乘法识别为 $H$，$\mathrm{id}$ 是 $H$ 上的恒等映射。

两套结构的相容性要求 $\Delta$ 和 $\varepsilon$ 都保持乘法与单位。对任意 $x,y\in H$，
$$
\begin{aligned}
\Delta(xy)&=\Delta(x)\Delta(y), & \Delta(1_H)&=1_H\otimes1_H,\\
\varepsilon(xy)&=\varepsilon(x)\varepsilon(y), & \varepsilon(1_H)&=1.
\end{aligned}
$$
这里张量积上的乘法由 $(x\otimes y)(x'\otimes y')=xx'\otimes yy'$ 双线性延拓。最后，反极满足
$$
m(S\otimes\mathrm{id})\Delta=\eta\varepsilon
=m(\mathrm{id}\otimes S)\Delta.
$$
也就是说，先余乘，在任意一侧施加 $S$，再乘回去，所得都是 $\varepsilon(x)1_H$。这并不要求 $H$ 中的每个元素都有乘法逆元。

## 1.2 群代数：在两个位置保留同一个元素

群乘法已经告诉我们两个基向量怎样相乘。至于余乘，我们先试一个不涉及因子分解的做法：把同一个群元素放到张量的两个位置。这样，先做群乘法再复制，与先复制再在各位置分别相乘，给出的是同一对群元素。

**命题 1.2（群代数）。** 设 $k$ 是任意域，$G$ 是有限群，单位元为 $e$。令 $A=kG$ 是以 $[g]$（$g\in G$）为基的向量空间。对任意 $a,b,g\in G$，由下列公式线性或双线性延拓得到的结构使 $A$ 成为 Hopf 代数：
$$
\begin{gathered}
[a][b]=[ab],\qquad 1_A=[e],\\
\Delta_A[g]=[g]\otimes[g],\qquad
\varepsilon_A([g])=1,\qquad S_A[g]=[g^{-1}].
\end{gathered}
$$

**证明。** 按定义 1.1 检查。等式中出现的各输入都是线性或分别线性的，因此有输入的等式可以在基向量上验证。群乘法的结合律给出
$$
([a][b])[c]=[(ab)c]=[a(bc)]=[a]([b][c]),
\qquad [e][a]=[a]=[a][e].
$$
两次余乘无论先作用在哪一侧，都得到 $[g]\otimes[g]\otimes[g]$。余单位从任意一侧作用，都把那一侧的 $[g]$ 换成标量 $1$，所以
$$
(\varepsilon_A\otimes\mathrm{id})\Delta_A[g]
=[g]=(\mathrm{id}\otimes\varepsilon_A)\Delta_A[g].
$$

对于相容性，
$$
\begin{aligned}
\Delta_A([a][b])&=[ab]\otimes[ab]
=([a]\otimes[a])([b]\otimes[b]),\\
\varepsilon_A([a][b])&=1=\varepsilon_A([a])\varepsilon_A([b]),\\
\Delta_A([e])&=[e]\otimes[e],\qquad \varepsilon_A([e])=1.
\end{aligned}
$$
最后，两条反极等式在 $[g]$ 上的左、右运算分别给出
$$
[g^{-1}][g]=[e]=[g][g^{-1}],
\qquad \eta_A\varepsilon_A([g])=[e].
$$
所以定义 1.1 的全部等式都成立。

这里复制的是**基向量的标签**。对一般的 $x=\sum_g c_g[g]$，线性延拓给出 $\Delta_A x=\sum_g c_g[g]\otimes[g]$，并不是把 $x$ 写成 $x\otimes x$；后者会把不同群元素放在同一个张量的两侧。

## 1.3 函数代数：记录每一种乘积分解

令 $B=k^G$ 是从 $G$ 到 $k$ 的所有函数组成的向量空间。对 $g\in G$，记 $\delta_g$ 为在 $g$ 处取 $1$、在其他地方取 $0$ 的函数。每个 $f\in B$ 都唯一写成 $\sum_g f(g)\delta_g$：在任一点取值，就读出了那个位置的系数。

开头那张以 $(a,b)$ 为索引的表，可以用 $B\otimes B$ 来表示。具体说，对 $r=2,3$，把纯张量 $f_1\otimes\cdots\otimes f_r$ 看作在 $(a_1,\ldots,a_r)$ 处取值 $\prod_{i=1}^r f_i(a_i)$ 的函数。这个规则由多线性给出线性映射 $B^{\otimes r}\to k^{G^r}$。张量积的基由各因子基向量的纯张量组成；在这里，$\delta_{g_1}\otimes\cdots\otimes\delta_{g_r}$ 正好映到元组 $(g_1,\ldots,g_r)$ 的指示函数。这些指示函数也是一组基，所以该映射是同构。下面可以逐点检查张量的等式。

**命题 1.3（函数代数）。** 设 $k$ 是任意域，$G$ 是有限群，单位元为 $e$。在 $B=k^G$ 上，记 $\mathbf1$ 为常值 $1$ 的函数。对任意 $f,h\in B$ 和 $a,b\in G$，下列结构使 $B$ 成为 Hopf 代数：
$$
\begin{gathered}
(fh)(a)=f(a)h(a),\qquad 1_B=\mathbf1,\\
(\Delta_B f)(a,b)=f(ab),\qquad
\varepsilon_B(f)=f(e),\qquad (S_Bf)(a)=f(a^{-1}).
\end{gathered}
$$
特别地，指示函数基上的公式为
$$
\begin{gathered}
\delta_g\delta_h=
\begin{cases}
\delta_g,&g=h,\\
0,&g\ne h,
\end{cases}
\qquad \mathbf1=\sum_{g\in G}\delta_g,\\
\Delta_B\delta_g=\sum_{\substack{a,b\in G\\ab=g}}\delta_a\otimes\delta_b,
\qquad \varepsilon_B(\delta_g)=\delta_g(e),
\qquad S_B\delta_g=\delta_{g^{-1}}.
\end{gathered}
$$

**证明。** 逐点乘法是双线性的，其余各映射是线性的；特别是，本节的张量坐标把 $(a,b)\mapsto f(ab)$ 确定为 $B\otimes B$ 中的一个元素。对任意 $f,h,\ell\in B$ 和 $a\in G$，
$$
((fh)\ell)(a)=(f(a)h(a))\ell(a)=f(a)(h(a)\ell(a))=(f(h\ell))(a),
\qquad
(\mathbf1 f)(a)=f(a)=(f\mathbf1)(a).
$$

为检查余结合律，先取任意 $F\in B\otimes B$。$(\Delta_B\otimes\mathrm{id})F$ 在 $(a,b,c)$ 处的值是 $F(ab,c)$：对纯张量 $F=f\otimes h$，两边都是 $f(ab)h(c)$，再用线性延拓。同理，$(\mathrm{id}\otimes\Delta_B)F$ 的值是 $F(a,bc)$，在纯张量上两边都是 $f(a)h(bc)$。于是对 $F=\Delta_B f$，有
$$
\bigl((\Delta_B\otimes\mathrm{id})\Delta_B f\bigr)(a,b,c)
=f((ab)c)=f(a(bc))
=\bigl((\mathrm{id}\otimes\Delta_B)\Delta_B f\bigr)(a,b,c).
$$
余单位的两式也可先在纯张量上读出：$\varepsilon_B\otimes\mathrm{id}$ 和 $\mathrm{id}\otimes\varepsilon_B$ 分别把第一、第二个位置固定为 $e$。作用在 $\Delta_B f$ 上后，两边在 $a$ 处分别取 $f(ea)$ 和 $f(ae)$，都等于 $f(a)$。

在张量坐标中，$B\otimes B$ 的乘法也是逐点乘法。这在两个纯张量上由定义 1.1 的张量乘法得到，再由双线性推广。因此
$$
\begin{aligned}
(\Delta_B(fh))(a,b)&=f(ab)h(ab)=(\Delta_B f\,\Delta_B h)(a,b),\\
(\Delta_B\mathbf1)(a,b)&=1=(\mathbf1\otimes\mathbf1)(a,b),\\
\varepsilon_B(fh)&=f(e)h(e)=\varepsilon_B(f)\varepsilon_B(h),
\qquad \varepsilon_B(\mathbf1)=1.
\end{aligned}
$$

最后，$m_B(F)$ 在 $a$ 处取值 $F(a,a)$，因为在纯张量上两边都是两个函数在 $a$ 处的值之积。在左侧或右侧先施加 $S_B$，就分别读出 $F(a^{-1},a)$ 和 $F(a,a^{-1})$。对 $F=\Delta_B f$，两者都是 $f(e)$，正是常值函数 $\eta_B\varepsilon_B(f)$ 在 $a$ 处的值。这就核对了定义 1.1 的两条反极等式。

至于基公式，$\Delta_B\delta_g$ 在且仅在 $ab=g$ 的位置取 $1$，所以每一个有序分解都贡献一个基张量。两个指示函数逐点相乘，只在它们指示同一点时保留该函数；所有指示函数的和在每一点都取 $1$。取值于 $e$ 给出余单位公式，而 $\delta_g(a^{-1})$ 只在 $a=g^{-1}$ 时取 $1$，给出反极公式。

## 1.4 对偶把输入与输出互换

函数 $f$ 可以在每个群元素处取值。于是对群元素的线性组合，也可以按同样的系数把这些值加起来。这才是连接两侧的办法：它同时接收一个群代数元素和一个函数，给出一个标量，而不是把一个基向量替换成另一个基向量。

**命题 1.4（有限维对偶）。** 设 $k$ 是任意域，$G$ 是有限群，$A=kG$、$B=k^G$ 分别带有命题 1.2 和命题 1.3 的 Hopf 结构。双线性配对
$$
\left\langle\sum_{g\in G}c_g[g],f\right\rangle
=\sum_{g\in G}c_g f(g)
$$
将 $B$ 识别为 $A$ 的线性对偶 $A^*$，也将 $A$ 识别为 $B^*$。在这些识别下，每一侧的乘法是另一侧余乘的转置，每一侧的单位是另一侧余单位的转置，两侧的反极互为转置。

**证明。** 配对在 $([a],\delta_b)$ 上的值是 $\delta_b(a)$，所以两组基互为对偶基。由于 $G$ 有限，任意线性泛函都由它在相应基上的取值唯一确定，且这些值可任意指定，故两个对偶识别都是同构。二重张量上的配对由
$$
\langle x\otimes y,f\otimes h\rangle=\langle x,f\rangle\langle y,h\rangle
$$
双线性延拓。$[a]\otimes[b]$ 与 $\delta_a\otimes\delta_b$ 两组基也互为对偶基，这就把 $(A\otimes A)^*$ 识别为 $B\otimes B$，反过来也一样。

转置的意思是：把映射作用在配对的一侧，与把它的转置作用在另一侧，得到同一个数。由命题 1.2、1.3，以及本节的张量配对，对任意 $a,b\in G$ 和 $f,h\in B$，
$$
\begin{aligned}
\langle [a][b],f\rangle
&=f(ab)=\langle [a]\otimes[b],\Delta_B f\rangle,\\
\langle\Delta_A[a],f\otimes h\rangle
&=f(a)h(a)=\langle [a],fh\rangle.
\end{aligned}
$$
对基向量线性延拓，就得到两个乘法与余乘的转置等式。单位和余单位的等式是
$$
\langle 1_A,f\rangle=f(e)=\varepsilon_B(f),
\qquad
\langle [a],1_B\rangle=1=\varepsilon_A([a]).
$$
把 $k^*$ 通过在 $1$ 处的取值识别为 $k$，这两式就给出了单位映射的转置。最后，
$$
\langle S_A[a],f\rangle=f(a^{-1})=\langle [a],S_Bf\rangle.
$$
各式中的转置都由配对唯一确定，因为和基向量逐项配对便能读出全部坐标。

## 1.5 二元群的整张表

**例题 1.5（二元群）。** 设 $k$ 是任意域，$G=C_2=\{e,s\}$，其中 $s^2=e$。列出两种 Hopf 代数在各自基上的结构映射，并分别用基向量检验命题 1.4 中的两组乘法与余乘的配对。

**解。** 由命题 1.2 和命题 1.3，单位分别是 $[e]$ 和 $\delta_e+\delta_s$，基向量的乘积为
$$
\begin{aligned}
[e]^2&=[e], & [e][s]=[s][e]&=[s], & [s]^2&=[e],\\
\delta_e^2&=\delta_e, & \delta_e\delta_s=\delta_s\delta_e&=0, & \delta_s^2&=\delta_s.
\end{aligned}
$$
其余结构映射如下。前两行用 $A$ 的映射，后两行用 $B$ 的映射。
$$
\begin{array}{c|l|c|c}
v&\Delta(v)&\varepsilon(v)&S(v)\\ \hline
[e]&[e]\otimes[e]&1&[e]\\
[s]&[s]\otimes[s]&1&[s]\\
\delta_e&\delta_e\otimes\delta_e+\delta_s\otimes\delta_s&1&\delta_e\\
\delta_s&\delta_e\otimes\delta_s+\delta_s\otimes\delta_e&0&\delta_s
\end{array}
$$
在函数侧，$(s,s)$ 能乘成 $e$，所以 $\Delta_B\delta_e$ 含有 $\delta_s\otimes\delta_s$。配对恰好读出这一项：
$$
\langle [s]\otimes[s],\Delta_B\delta_e\rangle
=1=\langle [s][s],\delta_e\rangle.
$$
而在群代数侧，$\Delta_A[s]$ 的两个位置都是 $[s]$，所以
$$
\langle \Delta_A[s],\delta_s\otimes\delta_s\rangle
=1=\langle [s],\delta_s^2\rangle,
\qquad
\langle \Delta_A[s],\delta_e\otimes\delta_s\rangle
=0=\langle [s],\delta_e\delta_s\rangle.
$$
两种余乘不是彼此的转置。按乘积拆分的余乘与群代数的乘法配对；在两个位置保留同一基向量的对角余乘与函数的逐点乘法配对。

**反例 1.6（对偶不保证同构）。** 对任意域 $k$ 和有限群 $G$，按基对应的线性同构 $T:kG\to k^G$，$T([g])=\delta_g$，只在 $G=\{e\}$ 时保持乘法；此时它是 Hopf 代数同构。当 $G=C_2$ 且 $\operatorname{char}k=2$ 时，两侧甚至不存在代数同构。

**证明。** 若 $g\ne e$，由命题 1.2，
$T([g][g^{-1}])=\delta_e$，在 $e$ 处取 $1$。但 $T([g])T([g^{-1}])$ 在 $e$ 处取 $0$，因为 $\delta_g(e)=0$。若 $G=\{e\}$，按命题 1.2 和命题 1.3，两侧唯一的基向量 $u$ 都是单位，且都满足 $u^2=u$、$\Delta u=u\otimes u$、$\varepsilon(u)=1$、$S(u)=u$。所以 $T$ 保持全部结构。

现在取 $G=C_2$ 且 $\operatorname{char}k=2$。由例题 1.5 的乘积公式，$[e]+[s]$ 非零，但它的平方是 $2([e]+[s])=0$。在函数侧，若 $f^2=0$，则每一点都满足 $f(a)^2=0$；域中只有零的平方为零，故 $f=0$。代数同构会把非零的平方为零的元素送到同类元素，因此这里不存在代数同构。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 设 $k$ 是域，$G=\{e,t,t^2\}$ 是三元循环群，$t^3=e$。写出 $\Delta_A[t^2]$、$\Delta_B\delta_t$、$S_A[t^2]$ 和 $S_B\delta_t$。再按基公式直接计算 $m_B(S_B\otimes\mathrm{id})\Delta_B$ 在 $\delta_t$ 和 $\delta_e$ 上的值。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 设 $k$ 是域，$G$ 是有限群。在 $B=k^G$ 上保留逐点乘法及其单位，另定义 $\widetilde\Delta(\delta_g)=\delta_g\otimes\delta_g$、$\widetilde\varepsilon(\delta_g)=1$，再线性延拓。证明它们满足余结合律和两条余单位等式。若 $|G|>1$，分别给出 $\widetilde\Delta$ 和 $\widetilde\varepsilon$ 违反的一条相容性等式。若 $|G|=1$，它们是否就是命题 1.3 的余乘和余单位？

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 设 $k$ 是域，$G$ 是有限群。令 $\tau:B\otimes B\to B\otimes B$ 交换两个张量因子。证明 $A=kG$ 的乘法交换当且仅当 $G$ 交换，也当且仅当 $\tau\Delta_B=\Delta_B$。取 $G=S_3$、$p=(12)$、$q=(23)$，置换从右向左作用，计算 $\Delta_B\delta_{pq}$ 和 $\tau\Delta_B\delta_{pq}$ 在 $(p,q)$ 处的值。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 设 $k$ 是域，$G$ 是有限群。分别求出 $H=kG$ 和 $H=k^G$ 中满足 $\Delta_H u=u\otimes u$ 且 $\varepsilon_H(u)=1$ 的全部元素 $u$。在函数侧用群同态描述答案，再具体求出 $G=C_2$ 时的这些函数，区分 $\operatorname{char}k=2$ 和 $\operatorname{char}k\ne2$。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 设 $k$ 是域，$\phi:G\to K$ 是有限群之间的群同态。令 $L:kG\to kK$ 由 $L([g])=[\phi(g)]$ 线性延拓，令 $P:k^K\to k^G$ 由 $P(f)=f\circ\phi$ 给出。证明 $L$ 和 $P$ 各自保持乘法、单位、余乘、余单位和反极，并证明在命题 1.4 的对偶识别下，$P$ 是 $L$ 的转置。

</div>
