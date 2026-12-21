# 第十章　仿射模层与射影直线

在射影直线上，两张坐标平面分别用坐标 $t$ 和 $u$，交叠处有 $u=t^{-1}$。若一个线丛的换基系数是 $t^m$，则一份全局截面给出两条多项式表达，它们须在 Laurent 多项式环中相等。要让这项计算也给出高次上同调，需要先证明两片仿射开集及其交的无环性。

关键是把模的局部化看成开集上的限制。这样，有限基本开覆盖上的交叠计算可以在每个分母分别倒过来以后检查。

## 10.1 素谱和基本开集

取含幺交换环 $R$。记 $\operatorname{Spec}R$ 为它的素理想集合。对 $f\in R$，定义 $D(f)=\{\mathfrak p:f\notin\mathfrak p\}$。有 $D(1)=\operatorname{Spec}R$ 及 $D(fg)=D(f)\cap D(g)$，所以这些集合给出一个拓扑的基。

记 $R_f$ 为以 $f$ 的幂作分母的局部化，$M_f$ 为 $R$-模 $M$ 的相应局部化。$R_f$ 的素理想与 $D(f)$ 中的素理想双射。取原像得到不含 $f$ 的素理想，反向用该理想生成的分式理想。后一个理想的商为整环的局部化，故其为素理想。因为分母已是单位，分式是否落在局部化后的理想只取决于分子。这个双射还把 $R_f$ 中的基本开集对应到 $D(f)$ 里的基本开集。

在 $\operatorname{Spec}R$ 中，$(D(f_i))_i$ 覆盖全空间恰当 $(f_i)_i$ 生成单位理想。若生成真理想，则它包含于某个极大理想，该点不在覆盖中。若生成单位理想，没有一个素理想能含所有 $f_i$。$1$ 的等式表达只用到有限个 $f_i$，所以这样的覆盖有有限子覆盖。对 $R_f$ 用同样论证，得到每个 $D(f)$ 准紧。

若 $D(g)\subseteq D(f)$，则 $f$ 在 $R_g$ 中是单位。若它落入 $R_g$ 的某个极大理想，就会得到一个在 $D(g)$ 而不在 $D(f)$ 的点。于是有自然的限制 $M_f\to M_g$。下文用到局部化的正合性，它可用分式直接检验。若某分式的像为零，乘上分母集合中适当元素后其分子已落在原映射的核中，再由原来的正合性找到原像。满射则通过逐个分子取原像检验。

## 10.2 基本开覆盖上的代数复形

**引理 10.1.** 若 $f_1,\ldots,f_m$ 生成 $R$ 的单位理想，则模的增广 Čech 复形

$$
0\longrightarrow M\longrightarrow \prod_i M_{f_i}
\longrightarrow \prod_{i<j}M_{f_if_j}
\longrightarrow \cdots
$$

正合。微分为删除指标后限制的交替和。

**证明.** 局部化正合并保持有限积，所以可将增广复形在各 $f_k$ 处局部化。固定 $k$，局部化后的分母集合已经把 $f_k$ 变为单位。因而对任意指标组 $I$，局部化后的 $M_{f_I}$ 与 $M_{f_k f_I}$ 由限制映射自然识别。将余链按交替规则扩展到任意指标顺序，有重复指标时取零。定义降次映射

$$
(hc)_{i_0\ldots i_{p-1}}=c_{k\,i_0\ldots i_{p-1}},
$$

右边通过上面的识别解读为由 $i_0,\ldots,i_{p-1}$ 所确定的局部化模中的元素。次数 $p=0$ 时它在 $M_{f_k}$ 中，正是局部化后的增广项。若 $p\geq0$，在组 $I=(i_0,\ldots,i_p)$ 上有

$$
\begin{aligned}
(\delta h c)_I
  &=\sum_{j=0}^p(-1)^j c_{k\,i_0\ldots\widehat{i_j}\ldots i_p}|_I,\\
(h\delta c)_I
  &=c_I+\sum_{j=0}^p(-1)^{j+1}
        c_{k\,i_0\ldots\widehat{i_j}\ldots i_p}|_I .
\end{aligned}
$$

第一式在 $p=0$ 时用增广限制，第二式的首项来自删除最前的 $k$。两式相加得到 $c_I$，含重复指标的情形由交替规则得到同一等式。在增广项上，先限制再取第 $k$ 个分量也是恒等。故 $h$ 将局部化后的恒等映射同伦到零，复形正合。

原复形的任一上同调类若非零，其湮灭理想为真理想。由所有 $f_k$ 处的局部化正合，每个 $f_k$ 的某个幂都杀掉该类。包含其湮灭理想的极大理想于是含全部 $f_k$，与生成单位理想矛盾。故原复形正合。零环情形各项均为零，仍成立。$\square$

## 10.3 仿射模层

定义 $\widetilde M(U)$ 为族 $(s_{\mathfrak p}\in M_{\mathfrak p})_{\mathfrak p\in U}$，要求每点附近有基本开集 $D(f)\subset U$，在其上全族来自某个 $M_f$ 的元素。限制丢掉不属于子开集的坐标。相容的族可按点粘合，局部可表示性可在覆盖上检验，所以得到层。对 $M=R$ 得结构层 $\mathcal O_{\operatorname{Spec}R}=\widetilde R$。一般 $\widetilde M$ 由逐坐标乘法成为模层。称模层为拟相干，若每点有仿射开邻域，在其上模层由该仿射环的某个模按这一构造给出。

**命题 10.2.** 有 $\widetilde M(D(f))\cong M_f$ 和 $(\widetilde M)_{\mathfrak p}\cong M_{\mathfrak p}$，识别与限制相容。

**证明.** 对第一式，自然映射将分式送到它在各点的局部化。若 $M_f$ 中一个元素在所有 $D(f)$ 中的点上都变为零，则它在 $R_f$ 的所有素理想处局部化为零。非零元素的湮灭理想包含于极大理想，在该极大理想处，任何下标中不含的元素都无法杀掉它，所以它不会变为零。故该自然映射单射。

对 $D(f)$ 上的任一截面，取其基本表示邻域的有限子覆盖。由刚证的单射性，有限覆盖的代表分式在两重交上相同。将引理 10.1 应用于环 $R_f$ 及模 $M_f$，增广处和零次的正合性给出唯一的 $M_f$ 元素，映到全部这些代表。于是它在每点都给出原截面的值。

对第二式，含 $\mathfrak p$ 的基本开集构成邻域基，所用分母的集合是 $R\setminus\mathfrak p$。每个 $M_{\mathfrak p}$ 的分式来自一个基本开。若两个分式在 $M_{\mathfrak p}$ 中相等，用一个不在 $\mathfrak p$ 中的乘数见证等式，再限制到包含该乘数的乘积所给的更小基本开，二者已相等。故取芽正是取 $M_{\mathfrak p}$。$\square$

当把 $\widetilde M$ 限制到 $D(f)$ 时，$D(fg)$ 上的截面 $M_{fg}$ 也就是 $R_f$-模 $M_f$ 在 $g/1$ 上的局部化。由基本开集构成基，这些识别给出 $\widetilde M|_{D(f)}\cong\widetilde{M_f}$。例如在 $\operatorname{Spec}\mathbb Z$ 的 $D(6)$ 上限制 $\widetilde{\mathbb Z/12\mathbb Z}$，先把 $6$ 变为单位。在该模中 $6^2=0$，故局部化后为零。在 $D(2)$ 上只把 $2$ 变为单位，所得模为 $\mathbb Z/3\mathbb Z$。两个限制来自同一个全局模，且在二者的交上再次局部化得到相同的零模。

**定理 10.2A（仿射图上的模重构）.** 设 $X=\operatorname{Spec}R$，$\mathcal F$ 是一个模层。若有基本开覆盖 $D(g_i)$ 使 $\mathcal F|_{D(g_i)}\cong\widetilde{M_i}$，其中 $M_i$ 为 $R_{g_i}$-模，则 $\mathcal F\cong\widetilde{\mathcal F(X)}$。此外任意两个 $R$-模之间的同态，与其模层之间的态射一一对应。

**证明.** 由准紧性选有限的这种基本开覆盖，记 $N=\mathcal F(X)$。对任一 $f\in R$，在 $D(f)$ 上 $f$ 是可逆函数，因而有自然映射

$$
\theta_f:N_f\longrightarrow\mathcal F(D(f)),\qquad
s/f^n\longmapsto f^{-n}s|_{D(f)}.
$$

分式的等式经限制后仍成立，因为额外乘上的 $f$ 可以约去。对更小基本开集再限制，这个公式与局部化相容。

若 $\theta_f(s/f^n)=0$，则 $s$ 在 $D(f)$ 上的限制为零。在每个 $D(g_i)$ 上，$s$ 由 $s_i\in M_i$ 给出，$s_i$ 在 $(M_i)_f$ 中为零，因此某个 $f^{a_i}$ 杀掉 $s_i$。取这些指数的最大值 $a$，$f^a s$ 在整个基本开覆盖上局部为零，故为零。因此 $s/f^n=0$，$\theta_f$ 单射。

反过来，取 $t\in\mathcal F(D(f))$。在 $D(fg_i)$ 上把它写成 $s_i/f^{n_i}$，其中 $s_i\in M_i$。通分后可设分母都是 $f^n$。在 $D(g_i g_j)$ 上，两个分子通过本来给定的层 $\mathcal F$ 限制和比较。它们的差在进一步限制到 $D(fg_i g_j)$ 时为零，故由某个 $f^{b_{ij}}$ 杀掉。取所有这些指数的最大值 $b$，各 $f^bs_i$ 便在 $D(g_i g_j)$ 上相合。把它们粘成全局截面 $s\in N$，在 $D(f)$ 上有 $s=f^{b+n}t$，故 $s/f^{b+n}$ 映到 $t$。空空间的断言直接来自唯一空截面。

因此 $\theta_f$ 在每个基本开集上是双射，并与限制相容。将普通开集上的截面限制到它的基本开覆盖，用两边的层条件粘合这些局部识别，就得到 $\widetilde N\cong\mathcal F$。最后，模层态射 $\widetilde M\to\widetilde N$ 作用于全局截面给出同态 $\varphi:M\to N$。在 $D(f)$ 上，由线性和与全局限制相容，$m/f^j$ 必映到 $\varphi(m)/f^j$。这在每个基本开集上确定态射，反之这些局部化公式又组成模层态射。$\square$

一个概形是可用仿射概形 $(\operatorname{Spec}R,\widetilde R)$ 作开图的环化空间，开图上的环层与该仿射结构层相识别。在同一仿射图上，$M\mapsto\widetilde M$ 正合，因为每个茎是模在素理想处的局部化。它也保持张量。基本开上的分式配对
$$
M_f\times N_f\longrightarrow (M\otimes_R N)_f,\qquad
(m/f^a,n/f^b)\longmapsto(m\otimes n)/f^{a+b}
$$
与限制相容，因而给出 $\widetilde M\otimes\widetilde N\to\widetilde{M\otimes_R N}$。在每个茎上，反向由 $(m\otimes n)/s\mapsto(m/s)\otimes(n/1)$ 给出。它良定义是因为两边都可将 $s\notin\mathfrak p$ 作为可逆标量，且普通张量的加法、配平关系保持。两种公式在纯张量上互逆，故比较是层同构。

## 10.4 仿射无环性

**定理 10.3.** 对任意 $R$-模 $M$ 及每个基本开集 $D(f)$，有 $H^q(D(f),\widetilde M)=0$ 对 $q>0$ 成立。

**证明.** 对正次数 $n$ 同时在所有基本开集上归纳。设 $0<q<n$ 的断言已成立。取 $c\in H^n(D(f),\widetilde M)$，用内射分解的一个闭截面代表它。分解在每个茎上正合，所以该截面在每点附近是边界。将这些邻域缩为基本开，取有限子覆盖 $\mathcal U$。于是 $c$ 在每个覆盖成员上的限制均为零。

使用第八章的双复形 $\check C^p(\mathcal U,I^q)$。先取横向上同调，行松弛，故总上同调仍为 $H^*(D(f),\widetilde M)$。改为先取纵向，使用定理 9.3 得

$$
E_1^{p,q}=\prod_{i_0<\cdots<i_p}H^q(U_{i_0\ldots i_p},\widetilde M).
$$

交集为基本开。$0<q<n$ 的项由归纳为零，$E_2^{p,0}$ 对 $p>0$ 亦为零，因为零行的 Čech 复形由命题 10.2 化为 $R_f$ 上的代数复形，引理 10.1 给出正合。所以总次数 $n$ 的有限过滤中，正横次数的每项都为零。仅可能留下 $E_\infty^{0,n}$，它嵌入 $E_1^{0,n}$，因为没有来自负横次数的入微分。

这个嵌入与边缘映射的复合，把总上同调类送到它在各 $U_i$ 上的限制。确实 $D(f)$ 上的分解复形通过限制嵌入双复形的零列，投到该列的纵上同调正是限制。因此 $c$ 的像为零，而该映射已证明单射，故 $c=0$。$n=1$ 时无需假设中间的正次数消失，同一证明成立，归纳完成。$\square$

这项证明只使用基本开交叠上的模局部化与有限子覆盖，不预先假设这些交集无环。仿射概形上的一般拟相干层的相同结论，可与标准的仿射模层判据及其 vanishing 证明对照。 [Stacks Project，仿射上的拟相干层](https://stacks.math.columbia.edu/tag/01I6) · [仿射无环性，引理 30.2.2](https://stacks.math.columbia.edu/tag/01XB)

## 10.5 用两张仿射图计算线丛

取域 $k$。把 $U=\operatorname{Spec}k[t]$ 与 $V=\operatorname{Spec}k[u]$ 沿 $D(t)$ 和 $D(u)$ 粘在一起，识别由 $u=t^{-1}$ 给出。空间由两张开图沿各自的开子空间粘成，结构层的截面是两张图上在交叠相同的截面对。这给出射影直线 $\mathbb P^1_k$。交叠的环为 $k[t,t^{-1}]$。

对整数 $m$，以第 5 章的约定取 $e_V=t^m e_U$，得到 $\mathcal O(m)$。它在两张图上均自由秩一，交叠上的限制也自由秩一，因此定理 10.3 使两图覆盖成为无环覆盖。以 $e_U$ 量度交叠系数，Čech 微分为

$$
k[t]\oplus k[u]\longrightarrow k[t,t^{-1}],
\qquad (a(t),b(u))\longmapsto t^m b(t^{-1})-a(t).
$$

零次上同调的截面对满足 $a(t)=t^m b(t^{-1})$。左边的指数非负，右边的指数至多为 $m$。因此 $m\ge0$ 时每个全局截面唯一写成 $(t^j,u^{m-j})$、$0\le j\le m$ 的线性组合，维数为 $m+1$。$m<0$ 时两个指数区间没有交集，只有零截面。

一次上同调的余核为

$$
k[t,t^{-1}]/\bigl(k[t]+t^m k[t^{-1}]\bigr).
$$

要为余核中的类选代表，取 $c(t)=\sum_j c_jt^j$，并令

$$
a(t)=-\sum_{j\ge0}c_jt^j,\qquad b(u)=\sum_{j<0,\ j\le m}c_ju^{m-j}.
$$

从 $c(t)$ 减去 $t^m b(t^{-1})-a(t)$，恰好去掉两张图分别能够吸收的项，只留下 $\sum_{m<j<0}c_jt^j$。这个代表唯一，因为任一余边界所含的指数须满足 $j\ge0$ 或 $j\le m$。例如 $m=-3$ 时，$2t^{-4}+t^{-2}+t^{-1}+t^2$ 的类由 $t^{-2}+t^{-1}$ 代表，去掉的两项来自截面对 $(-t^2,2u)$。

因此 $m\le-2$ 时 $\dim H^1=-m-1$，$m\ge-1$ 时 $H^1=0$。次数 $n\ge2$ 时没有 Čech 项，故 $H^n=0$。特别地，$H^0(\mathcal O(2))$ 的三条截面在 $U$ 上分别由 $1,t,t^2$ 给出，$H^1(\mathcal O(-2))$ 则由 $t^{-1}$ 的类生成。 [《凝聚数学讲义》中的射影直线计算](https://github.com/glenzli/math-library/blob/0decbf8/books/condensed-mathematics/volume-3/H_p1_line_bundle_cech_calculation.md)

**命题 10.4（两组单项式基的对偶）.** 写全局截面 $s\in H^0(\mathbb P^1_k,\mathcal O(-m-2))$ 在 $U$ 上的系数为 $a_s(t)$。配对

$$
H^1(\mathbb P^1_k,\mathcal O(m))\times H^0(\mathbb P^1_k,\mathcal O(-m-2))\longrightarrow k,
\qquad ([c],s)\longmapsto [t^{-1}]\,\bigl(c(t)a_s(t)\bigr)
$$

使两个空间互为线性对偶。这里 $[t^{-1}]$ 表示取 Laurent 多项式中 $t^{-1}$ 的系数。

**证明.** 若 $m\ge-1$，两空间都为零。设 $m\le-2$。$a_s$ 的指数介于 $0$ 与 $-m-2$。为 $c$ 加上 $k[t]$ 中的一项，其乘积只含非负指数。为 $c$ 加上 $t^m k[t^{-1}]$ 中的一项，其乘积的最大指数为 $m+(-m-2)=-2$。两种改变都不影响 $t^{-1}$ 系数，配对在上同调类上定义良好。对 $m<j<0$，截面在 $U$ 上的系数取 $t^{-j-1}$，与 $[t^j]$ 配对得 $1$，与其余单项式类配对得 $0$。当 $j$ 走完整个区间，$-j-1$ 恰走过 $0,\ldots,-m-2$，所以两组基互为对偶。$\square$

## 练习

<div data-mb-exercise="sh-10-1">

**练习 10.1.** 用 $D(2),D(3)$ 覆盖 $\operatorname{Spec}\mathbb Z$，直接验证增广 Čech 复形正合。写明每项的环和最后一项元素的提升。

</div>

<div data-mb-exercise="sh-10-2">

**练习 10.2.** 根据第 10.5 节的转移函数约定，计算 $\mathcal O(-1)$、$\mathcal O(-3)$ 在射影直线上的零次与一次上同调，给出非零群的基。

</div>

<div data-mb-exercise="sh-10-3">

**练习 10.3.** 设 $n\ge2$。计算 $\widetilde{\mathbb Z/n\mathbb Z}$ 在 $\operatorname{Spec}\mathbb Z$ 的泛点及闭点 $(p)$ 的茎，其中 $p$ 为素数。

</div>

[本章解答](SOLUTIONS.md#第十章解答)
