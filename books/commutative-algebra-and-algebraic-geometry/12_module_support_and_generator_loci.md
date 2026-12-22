# 第十二章　有限模的支撑与生成元数

在仿射平面上考虑理想 $(x,y)\subseteq k[x,y]$。在 $x$ 或 $y$ 可逆的地方，这个理想就是整个环，只需一个生成元。但在原点的局部环里，它需要两个生成元。这样的变化可以同时从两处读出：在一点把系数降到剩余域，数一数还剩几个独立方向；在整个谱上看矩阵子式，找出这个数在哪些点跳高。

## 12.1 从剩余域抬回局部环

以下 $A$ 为交换含幺环，$M$ 为 $A$-模。分式模 $M_{\mathfrak p}$ 使用第三章的分母集合 $A\setminus\mathfrak p$；和环的分式一样，$m/1=0$ 当且仅当存在 $s\notin\mathfrak p$ 使 $sm=0$。本章的“有限模”指有限生成的模，不指只含有限多个元素。

给定 $\mathfrak p\in\operatorname{Spec}A$，记 $\kappa(\mathfrak p)=A_{\mathfrak p}/\mathfrak p A_{\mathfrak p}$。$M$ 的**纤维**是剩余域上的向量空间
$$
M(\mathfrak p)=M_{\mathfrak p}/\mathfrak pM_{\mathfrak p}
\cong\kappa(\mathfrak p)\otimes_A M.
$$
这里 $\mathfrak pM_{\mathfrak p}$ 由所有 $a\cdot m$（$a\in\mathfrak p$, $m\in M_{\mathfrak p}$）生成。上式的同构可分两步看：张量 $A_{\mathfrak p}$ 允许把分母放进 $M$，即 $a/s\otimes m\mapsto am/s$，逆映射为 $m/s\mapsto 1/s\otimes m$；再对 $\mathfrak p A_{\mathfrak p}$ 取商，就把 $\mathfrak pM_{\mathfrak p}$ 正好降为零。第二步的一般公式是 $(R/I)\otimes_R N\cong N/IN$，两向由 $(a+I)\otimes n\mapsto an+IN$ 与 $n+IN\mapsto (1+I)\otimes n$ 给出。

局部化的作用是保留一点附近的模，取剩余域则只保留这个点上的线性数据。有限性让点上的线性数据能够回答一些局部问题。

**引理 12.1（Nakayama 的局部生成判据）。** 设 $(R,\mathfrak m)$ 为局部环、$N$ 为有限 $R$-模。$n_1,\ldots,n_r$ 生成 $N$，当且仅当它们的类在 $R/\mathfrak m$ 上张成 $N/\mathfrak mN$。尤其是 $\mathfrak m N=N$ 蕴含 $N=0$。

**证明。** 先证最后一句。若 $N\ne0$，从有限生成列表中选一组个数最少的生成元 $v_1,\ldots,v_d$，其中 $d>0$。由 $N=\mathfrak m N$，再把其中出现的模元素用生成元展开，可写 $v_d=\sum_{i=1}^d a_i v_i$，其中 $a_i\in\mathfrak m$。移项后有
$$
(1-a_d)v_d=\sum_{i<d}a_i v_i .
$$
$1-a_d$ 不在 $\mathfrak m$ 中，因为否则 $1\in\mathfrak m$。局部环中任何非单位都在唯一的极大理想内，故 $1-a_d$ 是单位。于是前 $d-1$ 个元素已经能生成 $N$，矛盾。

现在令 $N'$ 为 $n_1,\ldots,n_r$ 生成的子模。若它们的类张成 $N/\mathfrak m N$，则 $N=N'+\mathfrak mN$，所以有限生成的商模 $Q=N/N'$ 满足 $Q=\mathfrak mQ$。刚证得 $Q=0$，即 $N=N'$。反向只需在任意生成式中对 $\mathfrak m$ 取余。

**推论 12.2（局部最少生成元数）。** 对有限 $A$-模 $M$ 和 $\mathfrak p\in\operatorname{Spec}A$，设 $\mu_{\mathfrak p}(M)$ 为 $M_{\mathfrak p}$ 作为 $A_{\mathfrak p}$-模的最少生成元数，则
$$
\mu_{\mathfrak p}(M)=\dim_{\kappa(\mathfrak p)} M(\mathfrak p).
$$

**证明。** 任一局部生成列表取余后都张成纤维，因此其项数不小于纤维维数。反过来，任选一组纤维基，并将基向量逐个提升到 $M_{\mathfrak p}$。由引理 12.1，这些提升生成 $M_{\mathfrak p}$，达到同样的项数。若纤维是零空间，这里提升的是空组，结论是 $M_{\mathfrak p}=0$。

所以纤维维数数的是需要多少生成元，不会自动告诉我们这些生成元之间有没有关系。比如在局部环 $k[t]_{(t)}$ 上，自由模 $R$ 与商模 $R/tR$ 在闭点的纤维都是一维，但后者的生成元被 $t$ 消去，不能成为一元自由基。

## 12.2 先找出模在哪些地方非零

**定义 12.3（支撑与湮灭理想）。** 令
$$
\operatorname{Supp}_A M=\{\mathfrak p\in\operatorname{Spec}A:M_{\mathfrak p}\ne0\},
\qquad
\operatorname{Ann}_A M=\{a\in A:am=0\text{ 对所有 }m\in M\}.
$$
第一个集合是模的**支撑**；第二个集合对相减和乘以任意环元素封闭，是模的**湮灭理想**。

**命题 12.4（有限模的支撑是闭集）。** 若 $M$ 是有限 $A$-模，则
$$
\operatorname{Supp}_A M=V_A(\operatorname{Ann}_A M)
=\{\mathfrak p:M(\mathfrak p)\ne0\}.
$$
此外，若 $M,N$ 都是有限 $A$-模，则 $\operatorname{Supp}_A(M\otimes_A N)=\operatorname{Supp}_A M\cap\operatorname{Supp}_A N$。

**证明。** 若存在 $a\in\operatorname{Ann}_A M\setminus\mathfrak p$，则 $a$ 在 $A_{\mathfrak p}$ 中成为单位，仍消去整个 $M_{\mathfrak p}$，故后者为零。反过来设 $M_{\mathfrak p}=0$。取 $M$ 的有限个生成元 $m_i$，对每个 $i$ 由分式等零判据选 $s_i\notin\mathfrak p$，使 $s_i m_i=0$。乘积 $s=\prod_i s_i$ 不在素理想 $\mathfrak p$ 内，并消去所有生成元，故 $s\in\operatorname{Ann}_A M\setminus\mathfrak p$。零模时可取空乘积 $1$。这证明了第一个等号；第二个等号来自推论 12.2。

对张量积，分别选两份有限生成列表，所有生成元两两张量便生成 $M\otimes_A N$。把它扩标量到 $\kappa(\mathfrak p)$，得到 $M(\mathfrak p)\otimes_{\kappa(\mathfrak p)}N(\mathfrak p)$：同构在纯张量上把 $c\otimes(m\otimes n)$ 送到 $(c\otimes m)\otimes(1\otimes n)$，逆映射把 $(c\otimes m)\otimes(d\otimes n)$ 送到 $cd\otimes(m\otimes n)$，两式都尊重平衡关系。在域上，任一因子为零时张量积为零；若两因子非零，各取一个非零向量并扩充为基，则其纯张量是张量积基的一项，非零。根据第一个结论用纤维判断支撑，就得到交集公式。

证明中找的是一个分母同时消去所有生成元。若没有有限生成列表，逐元素找到分母并不能保证能用同一个分母。

## 12.3 看出生成元数在哪些点跳高

**命题 12.5（局部生成可扩展到主开邻域）。** 设 $M$ 是有限 $A$-模，$r\ge0$。若 $\mu_{\mathfrak p}(M)\le r$，则存在 $s\notin\mathfrak p$，使 $M_s$ 可以由 $r$ 个元素生成。于是
$$
U_r=\{\mathfrak p\in\operatorname{Spec}A:\mu_{\mathfrak p}(M)\le r\}
$$
是开集。称 $\mu_{\mathfrak p}(M)$ 是**上半连续**的，就指它的这些整数上界集合为开集。

**证明。** 将 $M_{\mathfrak p}$ 的一组生成元逐个写成 $m_i/s_i$，并把各自的分母乘回去；因为 $s_i$ 是单位，$m_i/1$ 仍生成。令 $M'$ 为所有 $m_i$ 在 $M$ 中生成的子模，则局部化的正合性给出 $(M/M')_{\mathfrak p}=0$。按命题 12.4 的证明，可取 $s\notin\mathfrak p$ 同时消去有限生成的商模 $M/M'$。所以 $M_s=M'_s$，由同一批 $m_i$ 在 $A_s$ 上生成（需要时补零至 $r$ 项）。每个 $\mathfrak q\in D_A(s)$ 的局部化还可以从 $M_s$ 得到，故 $\mu_{\mathfrak q}(M)\le r$。于是 $U_r$ 中每一点都有一个留在 $U_r$ 内的主开邻域。

上面说的是“存在一个邻域”，但若已知有限个生成元和关系，就可以把开集直接写出来。说 $M$ **有限呈示**，是指存在一个正合列
$$
A^a\xrightarrow{P}A^b\longrightarrow M\longrightarrow0,
\qquad a,b<\infty.
$$
这里 $P$ 是 $b$ 行 $a$ 列的矩阵，其列给出生成元之间的一组关系；正合是指所有关系都由这些列生成。记 $J_j(P)$ 为所有 $j$ 阶子式生成的理想，约定 $J_0(P)=A$，若 $j>\min(a,b)$ 则 $J_j(P)=(0)$。对理想 $I$，写 $D(I)=\operatorname{Spec}A\setminus V_A(I)$。

**命题 12.6（矩阵子式给出生成元数的上界集合）。** 若 $M$ 有上述有限呈示，则对 $0\le r\le b$，
$$
U_r=D(J_{b-r}(P)).
$$
对 $r>b$，$U_r$ 是整个谱。

**证明。** 取剩余域张量保持余核，故 $M(\mathfrak p)$ 是 $\bar P:\kappa(\mathfrak p)^a\to\kappa(\mathfrak p)^b$ 的余核，$\bar P$ 表示把系数送到 $\kappa(\mathfrak p)$ 所得的矩阵。由推论 12.2，
$$
\mu_{\mathfrak p}(M)=b-\operatorname{rank}\bar P .
$$
域上的矩阵秩至少为 $j>0$ 当且仅当有一个 $j$ 阶子式非零：非零子式给出 $j$ 个独立列；反向从 $j$ 个独立列选出 $j$ 个独立行，就得到一个非零方阵行列式。$A\to\kappa(\mathfrak p)$ 的核是 $\mathfrak p$，所以子式非零等价于原子式不在 $\mathfrak p$ 内。连同 $J_0(P)$ 的约定，这给出了 $U_r$ 的公式。最后 $\mu_{\mathfrak p}(M)\le b$ 由呈示的生成元数直接得到。

这条公式可以换用任意一份有限呈示：右边所得开集都是由 $\mu_{\mathfrak p}(M)$ 定义的同一个集合。这里不必先比较不同呈示给出的子式理想本身。

**例题 12.7（原点多一个生成元）。** 设 $A=k[x,y]$，$M=(x,y)\subseteq A$。求 $\operatorname{Supp}_A M$，并找出 $\mu_{\mathfrak p}(M)=2$ 的点。

**解。** $A$ 是整环且 $x\ne0$，没有非零元素能消去 $M$，所以支撑为整个谱。给定关系 $a x+b y=0$，把它模 $(x)$ 后得到 $\bar b y=0$，而 $A/(x)\cong k[y]$ 是整环，故 $b=xc$。代回并约去 $x$ 得 $a=-yc$。所以 $M$ 的呈示有两个生成元 $x,y$，唯一需要的一列关系为 $(-y,x)^{\mathsf T}$。在 $\mathfrak p$ 处，只要 $x,y$ 至少有一个不在 $\mathfrak p$ 内，矩阵秩就是一，$\mu_{\mathfrak p}(M)=1$；两者都在 $\mathfrak p$ 内时矩阵秩为零。$(x,y)$ 已是极大理想，所以仅在这个点 $\mu=2$。也可以直接看出在 $D(x)$ 和 $D(y)$ 上理想变成整个环，因此在这些点附近确为自由秩一。

## 12.4 怎样从一点的自由基得到邻域上的自由基

**定理 12.8（有限呈示模的自由点有自由邻域）。** 设 $M$ 为有限呈示的 $A$-模。若 $M_{\mathfrak p}$ 自由，则对某个 $s\notin\mathfrak p$，$M_s$ 自由，且秩与 $M_{\mathfrak p}$ 相同。

**证明。** 取前面的有限呈示，令 $j$ 为其矩阵在 $\kappa(\mathfrak p)$ 上的秩。在 $A$ 中选一个不属于 $\mathfrak p$ 的 $j$ 阶子式 $\delta$，若 $j=0$ 就取 $\delta=1$。在 $A_\delta$ 上交换行列，将对应的可逆块 $B$ 放到左上角。对分块矩阵
$$
P=\begin{pmatrix}B&E\\F&G\end{pmatrix},
$$
先把前 $j$ 行乘 $B^{-1}$，再用后面各行减去合适的前 $j$ 行线性组合，消去左下的 $F$；最后用前 $j$ 列消去右上的块。得到 $\operatorname{diag}(I_j,C)$，其中 $C=G-FB^{-1}E$。这些操作都来自可逆的行列变换，因而不改变余核的同构类型；若 $j=0$，直接取 $C=P$。故 $M_\delta\cong\operatorname{coker}(C:A_\delta^{a-j}\to A_\delta^{b-j})$。

在 $\mathfrak p$ 处，局部自由模的秩为纤维维数 $b-j$。于是 $A_{\mathfrak p}^{b-j}\to M_{\mathfrak p}$ 是同秩自由模间的满射。若 $b-j>0$，对剩余域取余后，它仍满，是同维向量空间间的可逆矩阵，所以原矩阵的行列式是局部环中的单位；由伴随矩阵，原映射为同构。若 $b-j=0$，两端都是零模，同样是同构。因此 $C$ 的每一项在 $A_{\mathfrak p}$ 中都变成零。把这些项写成分子除以 $\delta$ 的幂，对每个分子选一个 $\mathfrak p$ 外元素消去它，再将这些元素与 $\delta$ 相乘得到 $s\notin\mathfrak p$。于是在 $A_s$ 上 $C$ 已是零矩阵，余核就是秩 $b-j$ 的自由模。

这一次要同时消去的是**关系**，不是余核的若干生成元，所以有限呈示承担了关键作用。下面的练习 12.5 会给出有限生成但无法把自由点扩成自由邻域的例子。

[下一章](13_cotangent_spaces_and_plane_curves.md)对仿射点的极大理想应用局部生成判据：把二阶项丢去，得到的余切空间可以直接数出极大理想需要几个生成元。

对照资料：[The Stacks Project：Nakayama 引理与支撑](https://stacks.math.columbia.edu/tag/07RC)、[Fitting 理想](https://stacks.math.columbia.edu/tag/07Z6)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1**　取 $A=k[x,y]$ 与 $M=A/(x)\oplus A/(y)$。分别求 $M$ 的支撑、湮灭理想以及 $\mu_{\mathfrak p}(M)$ 在何处取 $0,1,2$。为什么 $M_{(x,y)}$ 不是自由模？

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2**　设 $A=k[x,y]$，$M$ 为矩阵 $\begin{pmatrix}x&y\\0&x\end{pmatrix}$ 的余核。求 $U_0,U_1$ 以及支撑。再证明在 $D(y)$ 上有 $M_y\cong A_y/(x^2)A_y$。比较 $x$ 在这个局部化模上是作用为零，还是作用为平方零。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3**　设 $I,J$ 为交换环 $A$ 的两个理想。构造同构 $(A/I)\otimes_A(A/J)\cong A/(I+J)$，并由支撑交集公式给出 $V_A(I+J)$ 的集合描述。取 $A=k[t]$、$I=(t^2)$，分别令 $J=(t^3)$ 与 $J=(t-1)$，比较两次张量积。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4**　设 $A$ 为整环，$M$ 是有限 $A$-模，$K=\operatorname{Frac}A$，令 $r=\dim_K(K\otimes_A M)$。证明：若 $\mu_{\mathfrak p}(M)=r$，则 $M_{\mathfrak p}$ 自由。再令 $A=k[E]/(E^2)$、$M=A/(E)$，说明没有整环假设时，$\mu_{\mathfrak p}(M)$ 在全谱恒定也不保证 $M$ 局部自由。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5**　令 $A$ 为最终恒定的 $k[T]$-值序列环（逐坐标运算），$J$ 为只在有限个坐标非零且每项都是 $T$ 的倍数的理想。令 $M=A/J$，$\mathfrak p_\infty$ 为“取最终恒定值再令 $T=0$”的核，$\mathfrak p_i$ 为“取第 $i$ 项再令 $T=0$”的核。证明 $M$ 有限生成，$M_{\mathfrak p_\infty}\cong A_{\mathfrak p_\infty}$，但每个 $M_{\mathfrak p_i}$ 都不自由。说明任一包含 $\mathfrak p_\infty$ 的主开集都含某个 $\mathfrak p_i$，并据此判断 $M$ 是否有限呈示。

</div>
