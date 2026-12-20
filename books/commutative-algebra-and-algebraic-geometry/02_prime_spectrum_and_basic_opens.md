# 第二章　素谱与主开集

在实数直线上，方程 $t^2+1=0$ 和方程 $1=0$ 的零点集都是空集。可是按这两个方程分别取商，结果并不一样：每个多项式都是 $1$ 的倍数，模掉 $1$ 就得到了零环；$1$ 却不是 $t^2+1$ 的倍数，模掉 $t^2+1$ 以后，$1$ 与 $0$ 仍然不同。可见，在实数中找不到解，不等于这个方程把整个环变成了零环。如果想从环本身读出几何信息，只看实数直线上的点就未必够用。

怎样选取新的点？先看原来的点如何工作。把多项式代入一个实数，就能判断哪些多项式在这个点取零值。由于实数没有零因子，乘积在此处为零，当且仅当至少有一个因子在此处为零。这条规则可以不借助坐标，直接写成关于理想的条件。

## 2.1　把点写成理想

本章的环都是交换含幺环，允许 $1=0$，此时环只有一个元素，称为零环。环同态约定保持单位：若 $\varphi:A\to B$ 是环同态，则 $\varphi(1_A)=1_B$。

**定义 2.1（素理想与素谱）。** 设 $A$ 为交换含幺环。理想 $\mathfrak p$ 称为**素理想**，如果 $\mathfrak p\ne A$，并且对任意 $a,b\in A$，
$$
ab\in\mathfrak p\quad\Longrightarrow\quad a\in\mathfrak p\ \text{或}\ b\in\mathfrak p.
$$
$A$ 的**素谱**是集合
$$
\operatorname{Spec}A=\{\mathfrak p:\mathfrak p\text{ 是 }A\text{ 的素理想}\}.
$$
谱的元素称为点。说 $f\in A$ 在点 $\mathfrak p$ 处消失，就是说 $f\in\mathfrak p$，也就是 $f$ 在商环 $A/\mathfrak p$ 中的像为零。

**命题 2.2。** 设 $A$ 为交换含幺环，$\mathfrak p$ 为 $A$ 的理想。$\mathfrak p$ 是素理想，当且仅当 $A/\mathfrak p$ 是整环，即非零且没有零因子的交换含幺环。此外，$\operatorname{Spec}A=\varnothing$ 当且仅当 $A$ 是零环。

**证明。** 在商环中，$\overline 1\ne\overline 0$ 等价于 $\mathfrak p\ne A$；而 $\bar a\bar b=0$ 等价于 $ab\in\mathfrak p$。因此素理想的乘积条件正好说：商环中的乘积若为零，至少有一个因子为零。

零环没有真理想，因而谱为空。反过来，若 $A$ 非零，则 $(0)$ 是真理想。这里采用选择公理的等价形式佐恩引理（外部输入）：若非空偏序集的每一条链都有上界，则该偏序集有极大元。《抽象代数》第五章用它证明了极大理想的存在。按包含关系排列所有真理想，任一非空链的并仍是理想：并中任意两个元素都落在链中的同一个理想里，可以在其中取差；任一元素乘以环中元素，也仍落在原来的理想里。这个并不含 $1$，所以是一个真理想，给出了链的上界；空链则以 $(0)$ 为上界。由佐恩引理，存在极大真理想 $\mathfrak m$。若 $a\notin\mathfrak m$，则 $\mathfrak m+(a)=A$，所以可以写成 $1=m+ra$，其中 $m\in\mathfrak m$、$r\in A$。若还有 $ab\in\mathfrak m$，则 $b=mb+rab\in\mathfrak m$。因此 $\mathfrak m$ 是素理想，谱非空。

回到普通的仿射点。设 $k$ 为域，$R=k[x_1,\ldots,x_n]$。给定 $a=(a_1,\ldots,a_n)\in k^n$，代入得到环同态 $\operatorname{ev}_a:R\to k$。它的核 $\mathfrak p_a$ 不含 $1$；若 $FG\in\mathfrak p_a$，则 $F(a)G(a)=0$，由域中没有零因子可知 $F$ 或 $G$ 属于 $\mathfrak p_a$。因此每个普通点都给出一个谱点。不同的点也给出不同的核：若 $a_i\ne b_i$，则 $x_i-a_i$ 在 $\mathfrak p_a$ 中，却不在 $\mathfrak p_b$ 中。

若 $X\subseteq k^n$ 是一组多项式的共同零点集，记 $I(X)$ 为在 $X$ 上处处取零值的多项式组成的理想。前章的坐标环是 $k[X]=R/I(X)$。对 $a\in X$，同余的多项式在 $a$ 处取值相同，所以代入也给出 $k[X]\to k$，其核仍是素理想。这里要区分按方程取商和取零点集的坐标环：例如每个实多项式都在空集上处处为零，故空集的坐标环是零环，不是 $\mathbb R[t]/(t^2+1)$。

## 2.2　共同消失给出的闭集

一个点既然记下了哪些元素在该处消失，那么要找满足整组方程的点，只需问哪些素理想包含这组方程。

**定义 2.3。** 设 $A$ 为交换含幺环，$I$ 为 $A$ 的理想。记
$$
V_A(I)=\{\mathfrak p\in\operatorname{Spec}A:I\subseteq\mathfrak p\}.
$$
环由上下文确定时，也写作 $V(I)$。对多项式环 $R=k[x_1,\ldots,x_n]$ 和理想 $J\subseteq R$，有 $\mathfrak p_a\in V_R(J)$ 当且仅当每个 $F\in J$ 都满足 $F(a)=0$。因此，在由代入得到的这些点上，$V_R(J)$ 恰好选出前章的共同零点。

**命题 2.4（Zariski 拓扑）。** 设 $A$ 为交换含幺环，$I,J$ 为 $A$ 的理想，$(I_\lambda)_{\lambda\in\Lambda}$ 为 $A$ 的任意一族理想。则
$$
\begin{aligned}
V_A((0))&=\operatorname{Spec}A, & V_A(A)&=\varnothing,\\
\bigcap_{\lambda\in\Lambda}V_A(I_\lambda)
  &=V_A\!\left(\sum_{\lambda\in\Lambda}I_\lambda\right), &
V_A(I)\cup V_A(J)&=V_A(IJ).
\end{aligned}
$$
所以恰以各 $V_A(I)$ 为闭集，定义了 $\operatorname{Spec}A$ 上的一个拓扑，称为 **Zariski 拓扑**。

**证明。** 每个理想都含有零理想 $(0)$，而素理想都不等于 $A$，这给出第一行。理想和由来自各 $I_\lambda$ 的元素的有限和组成。一个素理想包含每个 $I_\lambda$，当且仅当它包含这个理想和。这也处理了空交：空族的理想和是 $(0)$，相应的交是全谱。

乘积理想 $IJ$ 由所有 $ij$ 的有限和组成，其中 $i\in I$、$j\in J$。如果 $\mathfrak p$ 包含 $I$ 或 $J$，则它包含所有这样的 $ij$，从而包含 $IJ$。反过来，若 $IJ\subseteq\mathfrak p$ 但 $I\nsubseteq\mathfrak p$，取 $i\in I\setminus\mathfrak p$。对每个 $j\in J$，都有 $ij\in\mathfrak p$；素性迫使 $j\in\mathfrak p$。于是 $J\subseteq\mathfrak p$，二元并的公式得证。

因此这族集合含空集与全空间，对任意交封闭；反复使用二元并的公式，就对非空有限并封闭，而空并是空集。取补集并应用德摩根律，得到开集含空集与全空间，对任意并和有限交封闭。这正是拓扑公理。

素性是有限并能成立的关键。若把所有真理想都当作点，仍按包含关系定义 $V$，在 $\mathbb Z$ 中就会遇到问题：$V((2))\cup V((3))$ 含有点 $(2)$ 和 $(3)$。如果这个并等于 $V(K)$，就必须有 $K\subseteq (2)\cap(3)=(6)$，于是 $(6)$ 也属于 $V(K)$。但 $(6)$ 既不包含 $(2)$，也不包含 $(3)$，所以不在原来的并中。

**例题 2.5（直线的素谱）。** 设 $k$ 为域，求 $\operatorname{Spec}k[t]$，并说明如何从多项式 $f$ 读出闭集 $V_{k[t]}((f))$。

**解。** 两个非零多项式的乘积仍非零，所以 $(0)$ 是素理想。对任一非零理想，取其中次数最低的非零多项式 $p$，把它化为首一。用 $p$ 除理想中任一多项式，余式仍在理想中；若余式非零，次数就比 $p$ 低，矛盾。因此这个理想是 $(p)$。它若是真理想，$p$ 就不是常数。

如果 $p$ 可分解成两个非常数多项式的乘积，这两个因子的次数都比 $p$ 低，都不属于 $(p)$，所以 $(p)$ 不素。反过来，设 $p$ 不可约。对 $h\notin(p)$，理想 $(p,h)$ 的生成元整除 $p$ 和 $h$，只能是单位，否则它与 $p$ 相差一个非零常数，就会有 $h\in(p)$。于是存在 $u,v\in k[t]$ 使得 $up+vh=1$，所以 $h$ 在商环中的像可逆。这说明 $k[t]/(p)$ 是域，因而 $(p)$ 是素理想。

综上，谱点是 $(0)$ 和所有首一不可约多项式生成的理想 $(p)$。若 $f=0$，则 $V_{k[t]}((f))$ 是全谱；若 $f\ne0$，其中不含 $(0)$，而点 $(p)$ 属于这个闭集，当且仅当 $p\mid f$。把非常数 $f$ 按次数下降分解为不可约因子的乘积，就能列出这些点：若 $(p)$ 包含乘积，反复使用素性便知它包含某个不可约因子，该因子只能与 $p$ 相差一个非零常数。若 $f$ 是非零常数，则闭集为空。

例如在 $\mathbb R[t]$ 中，$t^2+1$ 是没有实根的二次多项式，因而不可约。它定义的闭集恰有一个谱点 $(t^2+1)$，而这个点不是任何实数给出的代入核。另一个值得留意的点是 $(0)$：若 $V_{k[t]}(I)$ 包含它，就必须有 $I\subseteq(0)$，于是这个闭集只能是全谱。

## 2.3　只要求一个元素不消失

闭集可以要求许多方程同时成立。反过来，一个点只要不在这个闭集里，就至少有一条方程在该点不成立。把这条方程单独挑出来，就能在原来的开集内找到一个容易描述的开邻域。

**定义 2.6（主开集）。** 设 $A$ 为交换含幺环，$f\in A$。由 $f$ 确定的**主开集**为
$$
D_A(f)=\operatorname{Spec}A\setminus V_A((f))
      =\{\mathfrak p\in\operatorname{Spec}A:f\notin\mathfrak p\}.
$$
第二个等号成立，是因为理想包含 $(f)$ 当且仅当它包含 $f$。环明确时写作 $D(f)$。

**命题 2.7。** 设 $A$ 为交换含幺环，$f,g\in A$，$I$ 为 $A$ 的理想。则
$$
D_A(0)=\varnothing,\qquad D_A(1)=\operatorname{Spec}A,\qquad
D_A(fg)=D_A(f)\cap D_A(g),
$$
并且
$$
\operatorname{Spec}A\setminus V_A(I)=\bigcup_{f\in I}D_A(f).
$$
因此，主开集构成 Zariski 拓扑的一组基。

**证明。** 每个素理想含 $0$ 而不含 $1$，这给出前两个等式。对任一点 $\mathfrak p$，若 $fg\in\mathfrak p$，素性说明 $f$ 或 $g$ 在 $\mathfrak p$ 中；反向蕴含由理想对乘法的吸收性得到。对这一等价关系取否定，就得到 $D_A(fg)=D_A(f)\cap D_A(g)$。

一点 $\mathfrak p$ 不在 $V_A(I)$ 中，当且仅当 $I$ 不包含于 $\mathfrak p$，也就是存在 $f\in I$ 使得 $f\notin\mathfrak p$。这正是并集公式。每个主开集本身是开的，而每个开集都按此公式写成主开集的并，这就是基的性质。若约定基元素必须非空，删掉空的主开集即可；空谱的基便是空族。

主开集检测的是元素在哪些点不消失，不是元素本身是否为零。比如 $D_A(f^2)=D_A(f)$。在 $A=\mathbb Z/4\mathbb Z$ 中，$\bar 2$ 是非零元素，但 $\bar 2^2=0$，所以 $D_A(\bar 2)=\varnothing$。

## 2.4　为什么同态把谱往回带

环同态 $\varphi:A\to B$ 把 $A$ 的元素送到 $B$。给定 $B$ 的一个点，我们可以问：哪些 $a\in A$ 的像在这个点消失？答复是一组 $A$ 中的元素，恰好构成 $A$ 的一个点。元素向前走，点却向后走。

**命题 2.8（同态诱导的谱映射）。** 设 $A,B$ 为交换含幺环，允许零环；设 $\varphi:A\to B$ 为保幺环同态。则
$$
\varphi^*:\operatorname{Spec}B\longrightarrow\operatorname{Spec}A,
\qquad
\mathfrak q\longmapsto\varphi^{-1}(\mathfrak q)
$$
是定义良好的连续映射。对 $A$ 的理想 $I$，记 $IB$ 为 $\varphi(I)$ 在 $B$ 中生成的理想。对任意这样的 $I$ 和任意 $f\in A$，
$$
(\varphi^*)^{-1}\bigl(V_A(I)\bigr)=V_B(IB),\qquad
(\varphi^*)^{-1}\bigl(D_A(f)\bigr)=D_B(\varphi(f)).
$$

**证明。** 取 $\mathfrak q\in\operatorname{Spec}B$。$\varphi^{-1}(\mathfrak q)$ 含有 $0$；由于 $\varphi$ 保持差和乘积，原像中两元素的差还在原像中，其中任一元素乘以 $A$ 中任意元素也还在原像中。因此它是理想。又因为 $\varphi(1_A)=1_B\notin\mathfrak q$，它是真理想。若 $ab$ 属于这个原像，则 $\varphi(a)\varphi(b)\in\mathfrak q$，故 $\varphi(a)$ 或 $\varphi(b)$ 属于 $\mathfrak q$。这证明原像为素理想。

计算闭集的原像：
$$
\begin{aligned}
\mathfrak q\in(\varphi^*)^{-1}\bigl(V_A(I)\bigr)
&\iff I\subseteq\varphi^{-1}(\mathfrak q)\\
&\iff \varphi(I)\subseteq\mathfrak q\\
&\iff IB\subseteq\mathfrak q.
\end{aligned}
$$
最后一步用到 $\mathfrak q$ 是 $B$ 的理想：包含生成元就包含它们生成的理想。这里不能直接把 $\varphi(I)$ 当作 $B$ 的理想；例如 $k\hookrightarrow k[t]$ 下，整个 $k$ 的像含 $1$，却不等于 $k[t]$。闭集的原像是闭集，所以 $\varphi^*$ 连续。对主开集，$\varphi^{-1}(\mathfrak q)\in D_A(f)$ 当且仅当 $\varphi(f)\notin\mathfrak q$，给出第二个公式。

若还有保幺环同态 $\psi:B\to C$，对 $\operatorname{Spec}C$ 的点 $\mathfrak r$，有 $(\psi\circ\varphi)^{-1}(\mathfrak r)=\varphi^{-1}(\psi^{-1}(\mathfrak r))$，所以 $(\psi\circ\varphi)^*=\varphi^*\circ\psi^*$。恒等同态取原像不改变理想，因此诱导谱上的恒等映射。

保幺条件不能删去：从域 $k$ 到自身的零映射保持加法和乘法，但素理想 $(0)$ 的原像是整个 $k$。若 $B$ 是零环，谱映射从空谱出发，两个原像公式仍成立；若 $A$ 是零环，则保幺条件迫使 $0_B=\varphi(0_A)=\varphi(1_A)=1_B$，所以 $B$ 也只能是零环。

这里还看出了只用极大理想作点的局限。考虑 $k[t]$ 到其分式域 $k(t)$ 的包含同态。域 $k(t)$ 的极大理想 $(0)$ 的原像是 $k[t]$ 中的 $(0)$，它是素理想，却不是极大理想，因为 $(0)\subsetneq(t)\subsetneq k[t]$。如果只保留极大理想，取原像就会漏掉这个落点。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1**　设 $k$ 为域，$A=k\times k$。求出 $A$ 的全部素理想，计算 $D_A(e_1)$ 和 $D_A(e_2)$，其中 $e_1=(1,0)$、$e_2=(0,1)$，并写出谱上的全部开集。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2**　设 $A$ 为交换含幺环，$\mathfrak p\in\operatorname{Spec}A$。证明单点集 $\{\mathfrak p\}$ 的闭包是 $V_A(\mathfrak p)$。再设 $R=k[t]$，其中 $k$ 为任意域，求 $\bigcap_{0\ne f\in R}D_R(f)$，并证明这个交集不是开集。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3**　设 $\varphi:\mathbb R[s]\to\mathbb R[t]$ 由 $F(s)\mapsto F(t^2)$ 给出。对 $b\in\mathbb R$，求 $\varphi^*((t-b))$；再求 $\operatorname{Spec}\mathbb R[s]$ 中两个单点集 $\{(s+1)\}$ 与 $\{(s-1)\}$ 在 $\varphi^*$ 下的原像。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4**　设 $A$ 为交换含幺环，$J$ 为 $A$ 的理想，$\pi:A\to A/J$ 为商映射。证明 $\pi^*$ 把 $\operatorname{Spec}(A/J)$ 同胚地映到 $V_A(J)$，后者取子空间拓扑。写出两边的基本开集怎样对应，并说明 $J=A$ 时的情形。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5**　令 $R=\mathbb C[x,y]$，$U=D_R(x)\cup D_R(y)$。证明不存在 $f\in R$ 使 $U=D_R(f)$。可以只考察由 $\mathbb C^2$ 中的点代入得到的素理想。

</div>
