# 第五章　仿射概形的态射

把一条直线的坐标记作 $s$，另一条的坐标记作 $t$。规定 $t=s^2+1$ 后，输入端取 $s=c$，输出端就得到 $t=c^2+1$。但搬运函数时，走的是反方向：输出端的函数 $t/(t-1)$，到了输入端要写成 $(s^2+1)/s^2$。原来要避开 $t=1$，现在要避开 $s=0$。一次代入既给出了点的去向，也改变了函数可以使用的范围。

到了素谱，点不一定能用坐标的某个取值来表示。前面用结构层记录各开集上的函数，又用茎记录一个函数在某点附近的样子。现在的问题是：能否只凭一次代入，同时确定素理想的去向和各个开集上的函数拉回？反过来，如果知道函数是怎样拉回的，还能找回点的去向吗？

## 5.1　拉回截面与茎上的局部性

设 $f:Y\to X$ 连续。一个只在 $U\subseteq X$ 上给出的函数，拉回后应当定义在 $f^{-1}(U)$ 上：只有当 $f(y)\in U$ 时，才有原来的函数可用。如果把 $U$ 缩小，先限制再拉回，应当与先拉回再限制得到同样的结果。这就需要在所有开集上同时指定拉回。

以下的环都是交换保幺环，允许零环；环同态都保幺。局部环有唯一的极大理想，因此零环不是局部环。

**定义 5.1（局部环空间及其态射）。** 局部环空间 $(X,\mathcal O_X)$ 由拓扑空间 $X$ 和其上的环层 $\mathcal O_X$ 组成，且对每个 $x\in X$，茎 $\mathcal O_{X,x}$ 都是局部环。若局部环 $R,T$ 的极大理想分别为 $\mathfrak m_R,\mathfrak m_T$，则称同态 $\lambda:R\to T$ 为**局部同态**，如果 $\lambda^{-1}(\mathfrak m_T)=\mathfrak m_R$。

局部环空间的态射 $F=(f,f^\#):(Y,\mathcal O_Y)\to(X,\mathcal O_X)$ 由连续映射 $f:Y\to X$ 和层同态 $f^\#:\mathcal O_X\to f_*\mathcal O_Y$ 组成。这里 $(f_*\mathcal O_Y)(U)=\mathcal O_Y(f^{-1}U)$；层同态是指对每个开集 $U\subseteq X$ 给出保幺环同态
$$
f^\#_U:\mathcal O_X(U)\longrightarrow\mathcal O_Y(f^{-1}U),
$$
并且这些同态与限制映射相容。此外，要求对每个 $y\in Y$，诱导的茎同态
$$
f^\#_y:\mathcal O_{X,f(y)}\longrightarrow\mathcal O_{Y,y}
$$
是局部同态。

茎同态的做法是：用 $f(y)$ 的一个开邻域 $U$ 上的截面代表函数芽，先用 $f^\#_U$ 拉回，再在 $y$ 取芽。若换了代表截面，两个代表在 $f(y)$ 的某个更小邻域上相等；由限制相容性，它们的拉回在这个邻域的逆像上也相等。因此所取的芽不变。

前文「局部环与几何邻域」中的单位判别是：在局部环中，极大理想以外的元素恰是单位。保幺同态本来就把单位送到单位。茎上的局部性还要求另一件事：在像点处不可逆的函数芽，拉回后在出发点也不可逆。这里比较的是两个指定的茎，不是截面在整个开集上是否可逆。

若再有态射 $(g,g^\#):Z\to Y$，复合的点映射是 $f\circ g$，在 $U$ 上的截面映射是 $g^\#_{f^{-1}U}\circ f^\#_U$。两次拉回都与限制相容；按取芽的做法，茎上的映射也是两次茎同态的复合。对极大理想依次取逆像，仍得到起始茎环的极大理想，所以复合仍是态射。恒等态射在点和截面上都用恒等映射。

## 5.2　由环同态构造态射

沿用前文「素谱与主开集」的记号：对任意交换保幺环 $R$，主开集 $D_R(u)=\{\mathfrak r\in\operatorname{Spec}R:u\notin\mathfrak r\}$ 构成拓扑的基，且 $D_R(u)\cap D_R(v)=D_R(uv)$。

这里要用前文「结构层与仿射概形」中已证的结构层计算。若 $T=\operatorname{Spec}R$ 配备结构层，则对每个 $u\in R$，有典范同构 $\mathcal O_T(D_R(u))\cong R_u$；对每个 $\mathfrak r\in T$，有典范同构 $\mathcal O_{T,\mathfrak r}\cong R_{\mathfrak r}$。在这些识别下，$a/u^n$ 在 $\mathfrak r\in D_R(u)$ 的芽，就是 $R_{\mathfrak r}$ 中的同一个分式。特别地，取 $u=1$，得到已证的仿射全局截面定理：典范映射 $R\to\Gamma(T,\mathcal O_T)$ 是同构，$a$ 在 $\mathfrak r$ 的芽是 $a/1$。当 $R=0$ 时，谱为空，空集上的截面环也为零环。

另一个要用的判别来自前文「局部环与几何邻域」：若 $\mathfrak r$ 是 $R$ 的素理想，则 $R_{\mathfrak r}$ 的极大理想为 $\mathfrak rR_{\mathfrak r}$；分式 $a/v$（$v\notin\mathfrak r$）属于这个极大理想，当且仅当 $a\in\mathfrak r$。所以，要从环同态找出点的去向，可以问：原来哪些元素，拉回后会在出发点的茎中成为非单位？

**命题 5.2（环同态诱导的态射）。** 设 $A,B$ 为交换保幺环，$X=\operatorname{Spec}A$、$Y=\operatorname{Spec}B$ 都配备结构层。对任意保幺环同态 $\varphi:A\to B$，存在唯一的局部环空间态射 $F_\varphi=(f_\varphi,f_\varphi^\#):Y\to X$，满足
$$
f_\varphi(\mathfrak q)=\varphi^{-1}(\mathfrak q)
\qquad(\mathfrak q\in Y),
$$
并且对每个 $u\in A$，有 $f_\varphi^{-1}(D_A(u))=D_B(\varphi(u))$，其在 $D_A(u)$ 上的截面拉回为
$$
A_u\longrightarrow B_{\varphi(u)},\qquad
\frac{a}{u^n}\longmapsto\frac{\varphi(a)}{\varphi(u)^n}.
$$
对每个 $\mathfrak q\in Y$，记 $\mathfrak p=\varphi^{-1}(\mathfrak q)$，则茎同态为 $A_{\mathfrak p}\to B_{\mathfrak q}$，将 $a/v$ 送到 $\varphi(a)/\varphi(v)$，其中 $v\notin\mathfrak p$。

**证明。** 素理想 $\mathfrak q$ 的逆像是理想，并且不含 $1$。若 $ab$ 在逆像中，则 $\varphi(a)\varphi(b)\in\mathfrak q$，从而 $a$ 或 $b$ 在逆像中。因此 $\varphi^{-1}(\mathfrak q)$ 是素理想。又因为 $u\notin\varphi^{-1}(\mathfrak q)$ 等价于 $\varphi(u)\notin\mathfrak q$，主开集的逆像正是命题所写的主开集。这些开集构成基，故 $f_\varphi$ 连续。

在 $B_{\varphi(u)}$ 中，$\varphi(u)/1$ 是单位。前文「局部化」的泛性质说：从环 $R$ 到环 $T$ 的保幺同态若把乘法集 $S\subseteq R$ 送到单位，就唯一地延拓到 $S^{-1}R\to T$。把它用于 $A\to B\to B_{\varphi(u)}$ 和 $u$ 的各次幂，便得到所写的分式公式。若需要反演幂零元，局部化是零环，因为幂零元可逆会迫使 $1=0$；这一情形不必排除。

现在检查限制。对主开集包含 $D_R(v)\subseteq D_R(u)$，限制映射 $R_u\to R_v$ 延拓了 $R\to R_v$：全局截面 $a/1$ 限制后，各芽仍是 $a/1$，而两个截面若各芽相同，就在每点的某个邻域上相等，因而由层的唯一性在整个开集上相等。于是对 $D_A(v)\subseteq D_A(u)$，先限制后拉回与先拉回后限制，都给出 $A_u\to B_{\varphi(v)}$ 的同态，且都把 $A$ 中的 $a$ 送到 $\varphi(a)/1$。由局部化的唯一性，两条路相同。

对任意开集 $U\subseteq X$，把截面先限制到包含在 $U$ 中的各个主开集，再按分式公式拉回。这些拉回在交集上一致，因为两个主开集的交仍是主开集，而且已经验证了限制相容性。层的粘合公理给出 $f^{-1}_\varphi(U)$ 上的唯一截面。所得映射保加法、乘法和单位，因为这些等式在覆盖的每一片上成立；它也与限制相容，因为缩小 $U$ 后，在小开集的每一片上用的仍是同一个拉回公式。这既构成了层同态，也证明了它由主开集上的拉回唯一确定。

最后，若 $v\notin\mathfrak p$，则 $a/v$ 可用 $D_A(v)$ 上的分式代表。先在该开集上拉回，再在 $\mathfrak q$ 取芽，所得正是 $\varphi(a)/\varphi(v)$。同理，对任意 $u\notin\mathfrak p$，$A_u$ 中的截面先取芽再拉回，或先拉回再取芽，都得到同一个分式。由上述茎环的极大理想判别，
$$
\frac{\varphi(a)}{\varphi(v)}\in\mathfrak q B_{\mathfrak q}
\quad\Longleftrightarrow\quad
\varphi(a)\in\mathfrak q
\quad\Longleftrightarrow\quad
\frac{a}{v}\in\mathfrak p A_{\mathfrak p}.
$$
因此茎同态是局部同态，构造满足定义 5.1。

**例 5.3（二次代入）。** 设 $k$ 为任意域，取 $A=k[t]$、$B=k[s]$，令 $\varphi:A\to B$ 固定 $k$ 且把 $t$ 送到 $s^2+1$。求 $F_\varphi$ 对点 $(s-c)$（$c\in k$）和点 $(0)$ 的作用，写出 $D_A(t-1)$ 上的拉回，以及在 $(s)$ 处的茎同态。

**解。** 对 $h(t)\in A$，$\varphi(h)$ 模 $(s-c)$ 的值为 $h(c^2+1)$。由一次多项式除法，收缩理想是 $(t-(c^2+1))$。另一方面，非零多项式 $h$ 若次数为 $d$，则 $h(s^2+1)$ 的最高次项次数为 $2d$，系数仍是 $h$ 的首项系数。因此 $\varphi$ 的核为零，点 $(0)$ 被送到点 $(0)$。

由命题 5.2，$D_A(t-1)$ 的逆像是 $D_B(s^2)=D_B(s)$，截面拉回为
$$
\frac{h(t)}{(t-1)^n}\longmapsto\frac{h(s^2+1)}{s^{2n}}.
$$
点 $(s)$ 不在这个开集里，但仍有该点上的茎同态 $A_{(t-1)}\to B_{(s)}$。它把 $h(t)/g(t)$ 送到 $h(s^2+1)/g(s^2+1)$。源分母须满足 $g(1)\ne 0$，而拉回后的分母在 $s=0$ 的值也是 $g(1)$。两边的分式落入各自的极大理想，条件都是 $h(1)=0$。

## 5.3　只记住全局截面够不够

在仿射概形上，主开集的截面是把一个全局截面变成单位后得到的。因此，一旦知道点映射和全局拉回，主开集上的拉回就没有多少选择。真正需要弄清的是：全局拉回为什么还能决定点映射？

**定理 5.4（仿射概形的反向对应）。** 设 $A,B$ 为交换保幺环，$X=\operatorname{Spec}A$、$Y=\operatorname{Spec}B$ 配备结构层。取全局截面给出双射
$$
\operatorname{Hom}_{\mathrm{LRS}}(Y,X)
\xrightarrow{\ \sim\ }
\operatorname{Hom}_{\mathrm{Ring}_1}(A,B),
$$
左边是局部环空间的态射，右边是保幺环同态。逆对应为 $\varphi\mapsto F_\varphi$。这个对应使恒等对应恒等，并反转复合的次序。

**证明。** 给定 $F=(f,f^\#):Y\to X$，使用前文「结构层与仿射概形」已证的仿射全局截面定理，即 5.2 节重述的典范同构，把 $f^\#_X$ 识别为 $\varphi:A\to B$。取 $\mathfrak q\in Y$，记 $\mathfrak p=f(\mathfrak q)$。按定义 5.1，从全局截面取芽可知 $f^\#_{\mathfrak q}(a/1)=\varphi(a)/1$。由茎同态的局部性和分子判别，
$$
a\in\mathfrak p
\quad\Longleftrightarrow\quad
a/1\in\mathfrak pA_{\mathfrak p}
\quad\Longleftrightarrow\quad
\varphi(a)/1\in\mathfrak qB_{\mathfrak q}
\quad\Longleftrightarrow\quad
\varphi(a)\in\mathfrak q.
$$
这就迫使 $f(\mathfrak q)=\varphi^{-1}(\mathfrak q)$。

于是 $D_A(u)$ 的逆像是 $D_B(\varphi(u))$。由全局截面到主开集的限制相容性，$f^\#_{D_A(u)}$ 对 $A$ 中元素的作用只能是 $a\mapsto\varphi(a)/1$。局部化的泛性质迫使它等于命题 5.2 的分式拉回。再由该命题中主开集上的唯一性，得到 $F=F_\varphi$。反过来，对 $F_\varphi$ 在 $D_A(1)=X$ 上取截面，确实得到 $\varphi$。复合与恒等的断言来自 5.1 节的截面复合公式。

每个仿射概形按定义都与某个带结构层的谱同构。结合这个态射双射，就得到交换保幺环与仿射概形的反等价。

**反例 5.5（层映射不自动满足局部性）。** 设 $k$ 为域，$A=k[t]$，$K=k(t)$ 为其分式域。令 $g:\operatorname{Spec}K\to\operatorname{Spec}A$ 把唯一一点 $y$ 送到 $(t)$。可以给 $g$ 配上与限制相容的保幺层同态，但下面这个层同态不使它成为局部环空间的态射。

若开集 $U$ 包含 $(t)$，就把 $U$ 上的截面先在 $(t)$ 取芽，再通过 $A_{(t)}\hookrightarrow K$ 送入 $K$。这个嵌入存在，因为允许的分母都是非零多项式。若 $U$ 不含 $(t)$，逆像为空，就用到零环的唯一同态。限制到仍含 $(t)$ 的开集不改变芽；限制到不含 $(t)$ 的开集，两条路都到零环。因此这确实给出了层同态。可是，茎同态 $A_{(t)}\hookrightarrow K$ 把极大理想中的 $t$ 送成了单位，不满足定义 5.1。它的全局同态仍是包含 $A\hookrightarrow K$；按命题 5.2，这个包含真正诱导的局部环空间态射把 $y$ 送到 $(0)$，而不是 $(t)$。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 设 $A=\mathbb R[t]$、$B=\mathbb R[s]$，令 $\varphi:A\to B$ 固定实数并把 $t$ 送到 $s^2$。求点 $\mathfrak q=(s^2+1)$ 的像、$D_A(t+1)$ 的逆像，以及 $1/(t+1)$ 在该主开集上的拉回。求 $\mathfrak q$ 及其像处的茎环的剩余域，并写出拉回诱导的域同态。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 设 $A$ 为交换保幺环，$\mathfrak p\in\operatorname{Spec}A$，$K$ 为域。记 $\kappa(\mathfrak p)=A_{\mathfrak p}/\mathfrak p A_{\mathfrak p}$。证明：把 $\operatorname{Spec}K$ 的唯一一点送到 $\mathfrak p$ 的局部环空间态射，与保幺域同态 $\kappa(\mathfrak p)\to K$ 一一对应。写出从域同态恢复全局截面同态的公式。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 设 $A$ 为交换保幺环，$u\in A$，$\lambda:A\to A_u$ 为典范同态。证明：$F_\lambda$ 的点映射把 $\operatorname{Spec}A_u$ 同胚到 $D_A(u)$；再证明它给出 $\operatorname{Spec}A_u$ 与带限制结构层 $\mathcal O_{\operatorname{Spec}A}|_{D_A(u)}$ 的开子空间 $D_A(u)$ 之间的局部环空间同构。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 设 $A,B$ 为交换保幺环，$I$ 是 $A$ 的理想，$\pi:A\to A/I$ 为商同态，记 $i=F_\pi$。证明 $i$ 的点映射把 $\operatorname{Spec}(A/I)$ 同胚到 $V_A(I)=\{\mathfrak p\in\operatorname{Spec}A:I\subseteq\mathfrak p\}$。给定 $\varphi:A\to B$，证明存在局部环空间态射 $H:\operatorname{Spec}B\to\operatorname{Spec}(A/I)$ 使 $F_\varphi=i\circ H$，当且仅当 $I\subseteq\ker\varphi$，且此时 $H$ 唯一。最后取 $A=k[t]$、$I=(t)$、$B=k[e]/(e^2)$，其中 $k$ 为域，给出一个点映射的像落在 $V_A(I)$ 中、但不满足上述分解条件的 $\varphi$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 设 $A,B$ 为交换保幺环，$u,v\in B$ 且 $uB+vB=B$。给定保幺同态 $\alpha_u:A\to B_u$ 和 $\alpha_v:A\to B_v$，假定将它们分别与到 $B_{uv}$ 的典范同态复合，所得同态相同。证明有唯一的保幺同态 $\alpha:A\to B$，与两个局部化同态复合后分别得到 $\alpha_u,\alpha_v$。再用练习 5.3 说明，这给出了两片上的态射到 $\operatorname{Spec}A$ 的唯一延拓。

</div>
