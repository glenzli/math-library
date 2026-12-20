# 第三章　局部化、局部环与几何邻域

平面上的方程 $xy=0$ 画出两条相交的坐标轴。若只看 $x\ne 0$ 的地方，$y$ 被迫等于零，原点也被排除在外。在这块区域里，可以计算 $1/x$，也可以把 $xy=0$ 两边除以 $x$。可是，在记录整个方程的商环里，$y$ 并不是零。让一个元素可以作分母，不只是添上一些新元素，也可能让原来不同的元素变得相同。反过来，若关心的是两轴交点，$x$ 就不能当分母，但 $1+x$ 可以：它在交点处的值是 $1$。这给出了两种选择分母的方式：先选定一块区域，再问怎样在其中做除法；或者先选定一个点，再允许使用所有在该点不为零的分母。

## 1　加进分母，可能失去什么

本章的环都是含幺交换环，环同态保 $1$。允许零环；在零环中，$0=1$ 是单位。

**定义 3.1（乘法集与局部化）。** 设 $A$ 为含幺交换环。子集 $S\subseteq A$ 若含 $1$，并且对乘法封闭，就称为乘法集。不要求 $0\notin S$。局部化 $S^{-1}A$ 的元素是分式 $a/s$，即 $(a,s)\in A\times S$ 的等价类。相等的判据是
$$
\frac as=\frac bt
\quad\Longleftrightarrow\quad
\text{存在 }u\in S\text{ 使 }u(at-bs)=0.
$$
分式仍按通分和分子分母分别相乘的规则运算：
$$
\frac as+\frac bt=\frac{at+bs}{st},
\qquad
\frac as\cdot\frac bt=\frac{ab}{st}.
$$
自然同态 $\lambda:A\to S^{-1}A$ 由 $\lambda(a)=a/1$ 给出。对每个 $s\in S$，$s/1$ 的逆元是 $1/s$，因为 $s/s=1/1$。

相等判据中的 $u$ 不能删掉。在 $\mathbb Z/6\mathbb Z$ 中取 $S=\{\bar 1,\bar 3\}$，它对乘法封闭，因为 $\bar 3^2=\bar 3$。虽然 $\bar 2\ne 0$，但 $\bar 3\bar 2=0$，所以 $\bar 2/1=0/1$。这也说明，即使没有把零选作分母，自然同态也未必单射。一般地，令分式 $a/1$ 与 $0/1$ 比较，便得到
$$
\ker\lambda=\{a\in A:\text{存在 }u\in S\text{ 使 }ua=0\}.
$$
特别地，$1/1=0/1$ 当且仅当 $S$ 中有一个元素 $u$ 满足 $u\cdot 1=0$。因此，$S^{-1}A$ 是零环当且仅当 $0\in S$。

**命题 3.2（局部化的泛性质）。** 设 $A,B$ 为含幺交换环，$S\subseteq A$ 为乘法集。若保 $1$ 同态 $\varphi:A\to B$ 把 $S$ 中每个元素都送到单位，则存在唯一的保 $1$ 同态 $\widetilde\varphi:S^{-1}A\to B$ 满足 $\widetilde\varphi\circ\lambda=\varphi$，且
$$
\widetilde\varphi(a/s)=\varphi(a)\varphi(s)^{-1}.
$$

**证明。** 若 $u(at-bs)=0$，在 $B$ 中应用 $\varphi$，再乘以 $\varphi(u)^{-1}$，便有 $\varphi(a)\varphi(t)=\varphi(b)\varphi(s)$。乘以两个分母的逆元后，得到公式右边取值相同，所以公式不依赖分式的代表。两个像相加时，通分得到 $\varphi(at+bs)\varphi(st)^{-1}$；相乘得到 $\varphi(ab)\varphi(st)^{-1}$。又因 $1/1$ 映到 $1_B$，这确实给出保 $1$ 同态，并且在 $a/1$ 上取值 $\varphi(a)$。反过来，$a/s=(a/1)(s/1)^{-1}$，所以任何满足要求的同态都只能按此公式取值。

## 2　哪些素理想能留下来

既然分母在局部化后是单位，含有某个分母的理想就不可能扩张成真理想。更值得问的是：没有碰到分母的理想，扩张后再拉回，是否还是原来的理想？

**命题 3.3（扩张、收缩与素理想）。** 设 $A$ 为含幺交换环，$S\subseteq A$ 为乘法集，$\lambda:A\to S^{-1}A$ 为自然同态。对 $A$ 的理想 $I$，记 $I^e$ 为 $\lambda(I)$ 在 $S^{-1}A$ 中生成的理想，称为**扩张**。对 $S^{-1}A$ 的理想 $J$，称 $J^c=\lambda^{-1}(J)$ 为**收缩**。则
$$
I^e=\{a/s:a\in I,\ s\in S\},\qquad
(I^e)^c=\{a\in A:\text{存在 }s\in S\text{ 使 }sa\in I\},
$$
并且 $(J^c)^e=J$。特别地，$I^e=S^{-1}A$ 当且仅当 $I\cap S\ne\varnothing$。扩张和收缩在 $A$ 中与 $S$ 不交的素理想和 $S^{-1}A$ 的全部素理想之间给出互逆的双射。

**证明。** 分子在 $I$ 中的分式相加，通分后的分子仍在 $I$ 中；乘以任意分式，分子也仍在 $I$ 中。因此这些分式组成一个包含 $\lambda(I)$ 的理想。又因其中每个 $a/s$ 都等于 $(1/s)(a/1)$，这个理想恰好是 $I^e$。

若 $a/1=b/t$，其中 $b\in I$、$t\in S$，则存在 $u\in S$ 使 $uta=ub\in I$。反过来，若 $sa\in I$，则 $a/1=sa/s\in I^e$。这证明了收缩公式。把 $a=1$ 代入，就得到 $I^e$ 为整个环的判据。公式还说明，$I=(I^e)^c$ 的充要条件是：对任意 $a\in A$、$s\in S$，由 $sa\in I$ 能推出 $a\in I$。仅仅要求 $I\cap S=\varnothing$，只能保证扩张是真理想，不能保证收缩后原样返回。

对于 $J$，其收缩的像已在 $J$ 中，所以 $(J^c)^e\subseteq J$。若 $a/s\in J$，则乘以 $s/1$ 得 $a/1\in J$，于是 $a\in J^c$，从而 $a/s\in(J^c)^e$。这给出反向包含。

现在设 $\mathfrak p$ 是 $A$ 中与 $S$ 不交的素理想。若 $sa\in\mathfrak p$ 且 $s\in S$，由素性得 $a\in\mathfrak p$。所以 $(\mathfrak p^e)^c=\mathfrak p$，而且 $\mathfrak p^e$ 是真理想。由于 $s/1$ 是单位，$a/s\in\mathfrak p^e$ 等价于 $a/1\in\mathfrak p^e$，也就等价于 $a\in\mathfrak p$。若两个分式的积属于 $\mathfrak p^e$，其分子之积就在 $\mathfrak p$ 中，故至少一个原分式属于 $\mathfrak p^e$。因此 $\mathfrak p^e$ 是素理想。

反过来，若 $\mathfrak q$ 是 $S^{-1}A$ 的素理想，单位不属于 $\mathfrak q$，所以 $\mathfrak q^c$ 与 $S$ 不交，特别地不含 $1$。若 $ab\in\mathfrak q^c$，则 $(a/1)(b/1)\in\mathfrak q$，由素性得 $a$ 或 $b$ 属于 $\mathfrak q^c$。结合已经证明的两条扩张、收缩公式，两个方向互为逆。若 $0\in S$，两边都没有符合条件的素理想，结论仍成立。

## 3　主开集本身就是一个素谱

对任一含幺交换环 $R$，$\operatorname{Spec}R$ 的点是 $R$ 的真素理想。取 Zariski 拓扑时，闭集为 $V_R(I)=\{\mathfrak q:I\subseteq\mathfrak q\}$，其中 $I$ 是 $R$ 的理想。主开集
$$
D_R(g)=\{\mathfrak q\in\operatorname{Spec}R:g\notin\mathfrak q\}
$$
构成一组基，因为 $V_R(I)$ 的补集是所有 $D_R(g)$（$g\in I$）的并。由素性还有 $D_R(g)\cap D_R(h)=D_R(gh)$。

**命题 3.4（主开集的局部化）。** 设 $A$ 为含幺交换环，$f\in A$，记 $A_f=\{f^n:n\ge 0\}^{-1}A$，其中 $f^0=1$。素谱取 Zariski 拓扑，$D_A(f)$ 取子空间拓扑。沿自然同态 $\lambda_f:A\to A_f$ 的收缩
$$
\pi_f:\operatorname{Spec}A_f\longrightarrow D_A(f),
\qquad \mathfrak q\longmapsto\lambda_f^{-1}(\mathfrak q)
$$
是连续双射，并且是同胚。

**证明。** 一个真素理想不含 $f$，当且仅当它与 $\{f^n:n\ge 0\}$ 不交：若它不含 $f$，由素性也不含任何正次幂，而真理想不含 $1$。因此命题 3.3 给出双射，其逆映射是扩张。对每个 $g\in A$，按收缩的定义，
$$
\pi_f^{-1}\bigl(D_A(f)\cap D_A(g)\bigr)=D_{A_f}(g/1).
$$
左边所取逆像的集合遍历 $D_A(f)$ 的一组开集基，故 $\pi_f$ 连续。

要证明逆映射也连续，需要检查 $\pi_f$ 把开集送到开集。$A_f$ 的任一元素都可写成 $a/f^n$。由于 $f^n/1$ 是单位，$a/f^n\notin\mathfrak q$ 当且仅当 $a/1\notin\mathfrak q$，也就是 $a\notin\pi_f(\mathfrak q)$。由双射性，
$$
\pi_f\bigl(D_{A_f}(a/f^n)\bigr)=D_A(f)\cap D_A(a).
$$
因此每个基本开集的像都开；任意开集是基本开集的并，所以 $\pi_f$ 是开映射。

非零的 $f$ 也可能给出空开集。例如在 $R=k[t]/(t^2)$ 中，$t$ 的剩余类 $\bar t$ 非零，却有 $\bar t^2=0$。它的幂集含 $0$，于是 $R_{\bar t}$ 是零环，$D_R(\bar t)$ 是空集。这里并没有一个非空区域可以靠反演 $\bar t$ 得到。

**例题 3.5（分开两条坐标轴）。** 设 $k$ 为域，$A=k[x,y]/(xy)$，仍用 $x,y$ 表示剩余类。求 $A_x,A_y$，并比较它们对应的主开集。

**解。** 在 $A_x$ 中，$x/1$ 可逆，所以由 $(x/1)(y/1)=0$ 得 $y/1=0$。具体地，
$$
\frac{x+y}{x}=\frac11\quad\text{于 }A_x,
$$
因为交叉相乘得到的差是 $y$，再乘一个允许的因子 $x$ 就得到零。这不是原环中 $x+y=x$：令 $x=0$ 后，$y$ 在 $k[y]$ 中仍非零。

令 $k[T,T^{-1}]$ 为允许 $T$ 的负整数次幂的 Laurent 多项式环。代入 $x\mapsto T,\ y\mapsto 0$ 给出 $A\to k[T,T^{-1}]$，因为关系 $xy=0$ 被保持；又因 $T$ 可逆，该映射延拓到 $A_x$。反向把 $T$ 送到 $x/1$、$T^{-1}$ 送到 $1/x$。两次复合分别固定 $T,T^{-1}$ 及 $x/1,y/1,1/x$（其中 $y/1=0$）。这些元素分别生成相应的环作为 $k$-代数，故 $A_x\cong k[T,T^{-1}]$。交换 $x,y$ 保持关系 $xy=0$，并交换两组分母，因此 $A_y$ 也同构于这个 Laurent 多项式环。

几何上，$D_A(x)$ 中的素理想必含 $y$，而 $D_A(y)$ 中的素理想必含 $x$。在 $k$-值点上，点对应求值同态的核，所以这两块分别是去掉原点的横轴和纵轴。它们互不相交，因为 $D_A(x)\cap D_A(y)=D_A(xy)=D_A(0)=\varnothing$。两块的环虽然抽象同构，从原谱中切出的却不是同一块：选哪个坐标作分母，决定了哪个坐标会变成零。

## 4　围绕一个素点选择分母

若先固定点 $\mathfrak p\in\operatorname{Spec}A$，就不必预先指定一个主开集。对任意 $s\in A$，只要 $s\notin\mathfrak p$，$D_A(s)$ 就是一个含 $\mathfrak p$ 的开邻域。把这些 $s$ 都允许作分母，所得的环仍能区分哪些元素在 $\mathfrak p$ 处消失，哪些元素在该点附近可以求逆。

**定义 3.6（局部环）。** 恰有一个极大理想的含幺交换环称为局部环。这里的极大理想是极大的真理想，所以零环不是局部环。

**命题 3.7（素点处的局部环）。** 设 $A$ 为含幺交换环，$\mathfrak p$ 为 $A$ 的素理想。则 $A\setminus\mathfrak p$ 是乘法集，记 $A_\mathfrak p=(A\setminus\mathfrak p)^{-1}A$。这是局部环，唯一的极大理想是
$$
\mathfrak p A_\mathfrak p=\{a/s:a\in\mathfrak p,\ s\notin\mathfrak p\}.
$$

**证明。** 真理想 $\mathfrak p$ 不含 $1$，由素性，两个不属于 $\mathfrak p$ 的元素之积也不属于 $\mathfrak p$。因此补集是乘法集，且不含 $0$。由命题 3.3，所写出的扩张是一个真理想。若 $a\notin\mathfrak p$，则 $a/s$ 有逆元 $s/a$；若 $a\in\mathfrak p$，则 $a/s$ 属于这个真理想，不可能是单位。于是任何真理想都只能包含在 $\mathfrak p A_\mathfrak p$ 中，因为真理想不能含单位。这就证明了极大性和唯一性。若 $A$ 是零环，则没有素点 $\mathfrak p$ 可选。

分式相等也可以在邻域上检验。若 $s\notin\mathfrak p$，由泛性质有 $A_s\to A_\mathfrak p$，把 $a/s$ 送到同名分式。若 $a/s$ 与 $b/t$ 在 $A_\mathfrak p$ 中相等，就有某个 $u\notin\mathfrak p$ 满足 $u(at-bs)=0$。在 $A_{stu}$ 中，$s,t,u$ 都可逆，例如 $s/1$ 的逆元是 $tu/(stu)$。因此可以先约去 $u$，再除以 $st$，得到两个分式在 $A_{stu}$ 中已经相等。这里 $D_A(stu)$ 仍含 $\mathfrak p$，且包含于 $D_A(s)\cap D_A(t)$。反过来，若两个分式在某个这样的 $A_{stu}$ 中相等，沿 $A_{stu}\to A_\mathfrak p$ 映过去仍然相等。

例如，两轴交点对应 $\mathfrak m=(x,y)$，因为 $A/\mathfrak m\cong k$。在 $A_\mathfrak m$ 中，$x,y$ 都不是单位，但 $1+y$ 可以作分母，而且 $x/(1+y)=x/1$，因为 $x(1+y)=x$。这并不意味着局部化后的谱只有交点：$(y)$ 也是素理想，因为商环是 $k[x]$，并且 $(y)\subsetneq\mathfrak m$。这两个素理想都与 $A\setminus\mathfrak m$ 不交，扩张后仍是两个不同的素理想。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　令 $R=\mathbb Z/12\mathbb Z$，在 $R_{\bar 2}$ 中判断 $1/\bar 2=\bar 2/1$ 是否成立，并在相等时给出等价关系中的因子。求 $R\to R_{\bar 2}$ 的核，并把 $R_{\bar 2}$ 写成一个熟悉的环。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　设 $k$ 为域，$A=k[u,v]$，$I=(u^2v,v^2)$，沿 $A\to A_u$ 作扩张与收缩。证明 $I$ 与分母集不交，求 $(I^e)^c$，并判断它是否等于 $I$、$I^e$ 是否为素理想。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　设 $A$ 为含幺交换环，$f,g\in A$。用泛性质证明 $(A_f)_{g/1}\cong A_{fg}$，写出分式 $(a/f^m)/(g/1)^n$ 在此同构下的像，并说明两次局部化对应于 $\operatorname{Spec}A$ 中的哪个开集。不预设两个局部化环非零。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　令 $A=k[x,y]/(xy)$，其中 $k$ 为域，$x,y$ 表示剩余类。取 $\mathfrak p=(y)$、$\mathfrak m=(x,y)$。证明 $y/1$ 在 $A_\mathfrak p$ 中为零，在 $A_\mathfrak m$ 中却不为零。证明 $A_\mathfrak p\cong k(x)$，并求 $A_\mathfrak m$ 的极大理想及其商域。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　仍令 $A=k[x,y]/(xy)$，置 $h=x+y$。证明 $D_A(h)$ 是 $D_A(x)$ 与 $D_A(y)$ 的不交并，并证明自然映射 $A_h\to A_x\times A_y$ 是同构。为构造原像，可先计算 $e=x/h$ 在两个因子中的像，并验证 $e^2=e$。

</div>
