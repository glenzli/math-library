# 第十四章　Noether 环、局部代数与完备化

逐级按 $I,I^2,I^3$ 取商，会保留越来越多的局部信息。若一个子模嵌入整个模，在整体中按 $I^n$ 截去的东西，与在子模中直接按 $I^n$ 截去的东西未必同样多。完备化的正合性需要比较这两套层次。Noether 性将这项比较约束在有限个发生次数中，Artin–Rees 引理把约束化为明确的包含关系。

## 14.1 Noether 性与多项式

称模 $M$ 为 Noether 模，若其子模的递增列都稳定。这个性质等价于每个子模有限生成。若某个子模不有限生成，从其中反复取不在当前有限生成子模中的元素，就得永不稳定的递增列。反向，递增列的并为子模；它的有限个生成元都落在同一项中，因此从该项起稳定。交换环在作为自身的模具备这项性质时称为 Noether 环。

在短正合列中，若两端 Noether，中间也是 Noether。对中间的任一子模，其像从右端有限取生成元，抬到该子模；其与左端交的部分也有限生成。像的任意组合可以用选定的抬起减去，剩下的元落在该交中，故所得两族生成全子模。因此有限个 Noether 模的直和仍 Noether。商也保 Noether 性，用原像比较递增链即可。由此，Noether 环上每个有限生成模都是 Noether。

**Hilbert 基定理。** 若 $R$ Noether，则 $R[t]$ Noether。对 $R[t]$ 的理想 $J$，把非零多项式的首系数连同零放在一起，得到 $R$ 的理想：相加前可乘 $t$ 的幂把次数对齐，首系数相消时所求和就是零；任意标量倍同样可由乘多项式得到或为零。取这个理想的有限个非零生成元，各选实现为首系数的 $f_i\in J$。若该理想为零，则 $J=0$。令 $d$ 为这些 $f_i$ 次数的最大值。任意 $f\in J$ 若次数至少 $d$，可把首系数写成这些生成元的线性组合，用相应 $f_i$ 乘适当 $t$ 幂和标量消去首项。反复降低次数，直到余项次数低于 $d$。低次数的余项全在 $J\cap R[t]_{<d}$ 中，这个子模在有限秩自由模中，故有限生成。它和各 $f_i$ 合在一起生成 $J$，完成证明。归纳得到有限变量的版本，取商还得到 Noether 环的任意有限生成交换代数是 Noether 环。

## 14.2 Nakayama 引理

设 $M$ 是有限生成模，$I$ 包含于 $R$ 的每个极大理想。若 $IM=M$，则 $M=0$。给生成元 $m_1,\ldots,m_r$，由等式写出 $m_i=\sum_j a_{ij}m_j$，其中 $a_{ij}\in I$。于是 $(1-A)m=0$。左乘伴随矩阵便有 $\det(1-A)m=0$。该行列式模 $I$ 等于 $1$，所以它不属于任何极大理想。第 5.3 节的单位判据说明它可逆，故所有 $m_i$ 为零。

特别地，在局部环 $(R,\mathfrak m)$ 中，如果若干元素的像在 $M/\mathfrak mM$ 生成，令 $N$ 为这些元素生成的子模，就有 $M=N+\mathfrak mM$，进而 $(M/N)=\mathfrak m(M/N)$，上述引理给出 $M=N$。这提供了从剩余域上的生成元抬回局部环的判据。

例取 $R=k[t]_{(t)}$，$M=k(t)$。乘 $t$ 在 $M$ 上可逆，所以 $tM=M$，但 $M\ne0$。对任意有限个候选生成元，可找 $N\ge0$ 使它们都在 $t^{-N}R$ 中，因为各分母只需分出有限次 $t$ 幂，余因子在 $R$ 中可逆。这些元素生成的子模也留在 $t^{-N}R$ 内，达不到 $t^{-(N+1)}$。这正是去掉有限生成假设时引理会失效的情形。

**命题（有限呈示、平坦性与局部基）。** 设 $R$ 为交换环，$M$ 为 $R$-模。以下条件等价。

1. $M$ 有限生成且投射。
2. $M$ 有限呈示且平坦。
3. 对每个素理想 $\mathfrak p$，存在 $f\notin\mathfrak p$ 使 $M_f$ 为有限秩自由 $R_f$-模。

在第三个条件中，所取局部基在 $\mathfrak p$ 处的秩为 $\dim_{\kappa(\mathfrak p)} M_{\mathfrak p}/\mathfrak pM_{\mathfrak p}$，其中 $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$。

**证明。** 若 $M$ 有限生成且投射，则有限自由满射 $R^r\to M$ 具有截面。其核是 $R^r$ 的直和项，由标准基在该项上的投影生成，故 $M$ 有限呈示。第十二章已经证明投射模平坦。

从第二个条件推出第三个条件，先在局部环 $(R,\mathfrak m)$ 上证明。取 $M/\mathfrak mM$ 的一组基，提升到 $M$。由 Nakayama 引理，这些提升给出满射 $R^r\to M$。记其核为 $K$。第 9.2 节说明有限呈示的条件与有限生成元的选择无关，故 $K$ 有限生成。由基的选择，$R^r/\mathfrak mR^r\to M/\mathfrak mM$ 是同构，因而 $K\subseteq\mathfrak mR^r$。

现在证明 $K\cap\mathfrak mR^r=\mathfrak mK$。给定交中的元素 $x$，在 $\mathfrak m\otimes_R R^r$ 中取一个乘法像为 $x$ 的代表 $y$。$y$ 在 $\mathfrak m\otimes_R M$ 中的像映到 $M$ 的零元。由 $M$ 平坦，$\mathfrak m\otimes_R M\to R\otimes_R M\cong M$ 单射，故这个像为零。张量的右正合性使 $y$ 来自 $\mathfrak m\otimes_R K$，再取乘法像便得 $x\in\mathfrak mK$。反向包含由乘法直接给出。于是 $K=\mathfrak m K$，再用 Nakayama 得 $K=0$。原来的任一组提升因此已是自由基。

对一般 $R$，先在 $R_{\mathfrak p}$ 上应用刚证明的结论。有限呈示由局部化正合性保持。平坦性也保持，因为对任意 $R_{\mathfrak p}$-模 $N$，$N\otimes_{R_{\mathfrak p}}M_{\mathfrak p}\cong N\otimes_R M$，分母可以移到 $N$ 上。把 $M_{\mathfrak p}$ 的有限基逐个写成分式，并用各自的分母乘回去，得到仍是基的一组元素的像。用这些分子定义 $\phi:R^r\to M$。其余核有限生成且在 $\mathfrak p$ 处局部化为零，故存在 $s\notin\mathfrak p$ 同时消去余核的有限个生成元，得到满射 $\phi_s$。$M_s$ 有限呈示，故 $\ker\phi_s$ 有限生成，又因 $\phi_{\mathfrak p}$ 为同构，该核在 $\mathfrak p$ 处变为零。对其有限个生成元再取分母的共同乘积 $t\notin\mathfrak p$ 消去它们，便有 $\phi_{st}$ 为同构。取 $f=st$ 即得第三个条件。秩可对局部基模去 $\mathfrak pR_{\mathfrak p}$ 读取。

最后，设 $M$ 满足第三个条件。各条基本开集所用的 $f$ 生成单位理想，否则某个极大理想会漏在覆盖之外。从 $1$ 的有限线性组合表示中取出有限覆盖 $D(f_1),\ldots,D(f_m)$。把每个 $M_{f_i}$ 的有限基的分子收在一起，得到 $M$ 的一个有限生成子模。对应商在每个 $f_i$ 处为零，因而在所有极大理想处为零，由第 13.4 节就是零模。于是有有限自由满射 $p:R^a\to M$。$p_{f_i}$ 的目标自由，故有截面 $s_i$。局部化后的核由自由模标准基到该核的投影生成。再次把这些局部生成元的分子收集起来，并用第 13.4 节检验商为零，可知 $\ker p$ 有限生成，所以 $M$ 有限呈示。

对有限呈示的 $M$，从一组有限呈示可把 $\operatorname{Hom}_R(M,N)$ 写成两个 $N$ 的有限幂之间的核。局部化保持这个核，因而 $\operatorname{Hom}_R(M,N)_{f_i}\cong\operatorname{Hom}_{R_{f_i}}(M_{f_i},N_{f_i})$。把 $s_i$ 写成 $u_i/f_i^{d_i}$，其中 $u_i:M\to R^a$。等式 $p_{f_i}s_i=\operatorname{id}_{M_{f_i}}$ 说明在 $\operatorname{Hom}_R(M,M)$ 中再乘一个 $f_i$ 的幂就能消去 $pu_i-f_i^{d_i}\operatorname{id}_M$。于是有 $v_i:M\to R^a$ 与整数 $n_i\ge0$ 使 $pv_i=f_i^{n_i}\operatorname{id}_M$。由于 $D(f_i^{n_i})$ 仍覆盖，取 $c_i\in R$ 使 $\sum_i c_i f_i^{n_i}=1$。则 $\sum_i c_i v_i$ 是 $p$ 的截面，故 $M$ 有限生成且投射。零环时只有零模，三条条件也都成立。证毕。

例取 $R=k\times k$，令 $e=(1,0)$、$M=Re$。由 $R=Re\oplus R(1-e)$，$M$ 投射且平坦。呈示 $R\xrightarrow{1-e}R\to M\to0$ 说明它有限呈示。在基本开集 $D(e)$ 上，$e$ 成为 $1$，$M_e=R_e\cong k$，秩为一。在 $D(1-e)$ 上，$e$ 变为零，$M_{1-e}=0$，秩为零。两个基本开集覆盖 $\operatorname{Spec}R$。若全局存在一组自由基，它在两处局部化应给出同一个秩，所以这里的局部基无法拼成全局基。

## 14.3 Artin–Rees 引理

设 $R$ Noether、$I$ 理想、$M$ 有限生成、$N\subseteq M$。有 $c\ge0$ 使对 $n\ge c$，
$$
N\cap I^nM=I^{n-c}(N\cap I^cM).
$$
考虑分次环 $\mathcal R=\bigoplus_{n\ge0} I^nt^n\subseteq R[t]$。若 $I$ 由 $a_1,\ldots,a_s$ 生成，该环由 $a_it$ 作为 $R$-代数生成，所以 Noether。分次模块 $\bigoplus_{n\ge0}I^nMt^n$ 由 $M$ 的零次有限生成元在 $\mathcal R$ 上生成。于是其子模
$$
\bigoplus_{n\ge0}(N\cap I^nM)t^n
$$
有限生成。把生成元换成它们所有的齐次分量仍生成，取这些次数的最大值 $c$（零子模可取 $c=0$）。一个 $n$ 次元来自这些 $d\le c$ 次生成元与 $I^{n-d}t^{n-d}$ 中系数的积。将 $I^{n-d}$ 写成 $I^{n-c}I^{c-d}$，可见左边包含于右边。反向，乘上 $I^{n-c}$ 保留 $N$ 并把 $I^cM$ 送入 $I^nM$，所以右边包含于左边。

## 14.4 完备化的正合性

对 $R$-模 $M$，其 $I$-进完备化是 $\widehat M=\varprojlim_{n\ge1}M/I^nM$，即各层相容的剩余类族。若 $0\to N\to M\to P\to0$ 是 Noether 环上有限生成模的短正合列，把 $N$ 视为子模，则每层有短正合列
$$
0\to N/(N\cap I^nM)\to M/I^nM\to P/I^nP\to0.
$$
第一箭头的核由交给出；若 $m$ 的像在 $I^nP$ 中，将这个像里各有限项的 $P$-代表抬到 $M$，得到一个 $I^nM$ 中的元，与 $m$ 的差在 $N$；这给出中间的正合。右满射来自原满射。

取逆极限后，两端的核与单射可逐坐标检查。右满射也成立：给定相容的右侧序列，先抬它的第一层，再假定已经抬到第 $n$ 层。任意抬起第 $n+1$ 层后，其下降和已选第 $n$ 层之差来自左项。左项的层间映射是商的满射，故可在第 $n+1$ 层用相应的左项平移，得到相容的抬起。由归纳完成。最后 Artin–Rees 给出
$$
I^nN\subseteq N\cap I^nM,\qquad N\cap I^{n+c}M\subseteq I^nN.
$$
所以左侧极限等于 $\widehat N$。确切地说，按同层取更粗的商给出 $\widehat N\to\varprojlim N/(N\cap I^nM)$；反向在第 $n$ 层从另一系统的第 $n+c$ 层取余，两个复合由相容性恢复原层。于是完备化保持所给短正合列。

对 $R=k[t]$、$I=(t)$，每个相容的截断多项式族决定且由一个形式幂级数决定，故 $\widehat R=k[[t]]$。对 $\mathbb Z$ 与 $(p)$，逆极限由所有兼容的模 $p^n$ 类组成，即 $p$-进整数。模本身映到完备化是否单射仍需检查 $\bigcap I^nM$。例如 $M=k[t]/(t-1)$ 上 $t$ 作用为 $1$，故 $(t)$-进完备化为零。

**交定理的局部版本。** 若 $(R,\mathfrak m)$ 是 Noether 局部环，$M$ 有限生成且 $I\subseteq\mathfrak m$，则 $\bigcap_{n\ge1}I^nM=0$。设 $N$ 为这个交。因为 $N$ 是 Noether 模的子模，所以有限生成。对 $N\subseteq M$ 用 Artin–Rees，取 $n=c+1$，并注意 $N$ 已包含于每个 $I^nM$，得到 $N=IN$。由 Nakayama $N=0$。因此在这里 $M\to\widehat M$ 单射，明确了局部环和理想包含条件被用在何处。

一个有限模可直接检验此前正合性计算中的层次。取 $R=\mathbb Z$、$M=\mathbb Z/12$，按 $(2)$ 完备化。第一层 $2M$ 由 $[2]$ 生成，商是 $\mathbb Z/2$；从第二层开始，$2^nM$ 恰为 $\{[0],[4],[8]\}$，商为 $\mathbb Z/4$，且层间过渡为恒等。第一层则由模二约化确定，所以完备化是 $\mathbb Z/4$，原映射的核是先前的三个元素。这里 $R$ 不是局部环，而允许被多数层保留的部分可以从显示的逆系统直接读出。

**算例（子模的两种滤过可能给出不同完备化）。** 令 $R=k[t]$、$I=(t)$，取 $M=k[t,t^{-1}]/k[t]$，以 $N$ 表示由 $[t^{-1}]$ 生成的子模。$N\cong k$，且 $tN=0$。而 $M$ 中每个 $[t^{-j}]$ 都是 $t[t^{-j-1}]$，这些类在 $k$ 上张成 $M$，故 $tM=M$。于是对所有 $n\ge1$，

$$
I^nN=0,\qquad N\cap I^nM=N.
$$

从而 $\widehat N=N$，但 $\widehat M=0$，完备化后的包含失去单射性。逐层短正合列中的左项 $N/(N\cap I^nM)$ 本来就是零。这里环仍是 Noether 环，失效的条件在于 $M$ 不是有限生成模。任取有限多个 Laurent 多项式代表，在所有负次项中都有一个最低指数。乘以 $k[t]$ 不会产生更低指数，因此这些代表无法生成任意低的幂次。这个例子直接显示了 Artin–Rees 在证明中承担的比较步骤。

## 14.5 完备环的平坦性与忠实平坦性

在有限生成模上，先对系数环完备化再张量，可以得到逐层取余的同一个结果。借此能把上一节的正合性转化为对完备环本身的平坦性检验。

**定理。** 设 $R$ 为交换 Noether 环，$I\subseteq R$ 为理想，$B=\widehat R$ 为 $I$-进完备环。对每个有限生成 $R$-模 $M$ 有自然同构 $B\otimes_R M\cong\widehat M$，且 $B$ 为平坦 $R$-模。环映射 $R\to B$ 忠实平坦当且仅当 $I$ 包含在 $R$ 的每个极大理想中，也就是包含在 Jacobson 根中。特别地，Noether 局部环上按任意包含于极大理想中的理想完备化均忠实平坦。

**证明。** 对 $b=(b_n)_n\in B$ 和 $m\in M$，将 $b\otimes m$ 送到由 $b_n[m]_n\in M/I^nM$ 组成的相容族。该公式是 $R$-平衡的，并与模同态交换。对有限自由模，它是同构，因为有限多个坐标的逆极限逐坐标计算。Noether 性使有限生成模 $M$ 有有限呈示 $R^a\to R^b\to M\to0$。将该列分成关于第一箭头之像的两段短正合列，上一节说明完备化保留这份余核，张量的右正合性则说明 $B\otimes_R(-)$ 也保留它。比较两边的有限自由项，得到自然同构 $B\otimes_R M\cong\widehat M$。

对任意有限生成理想 $J\subseteq R$，映射 $B\otimes_R J\to B$ 在上述识别下是 $\widehat J\to\widehat R$。上一节将它给成单射。由第 12.5 节的理想判据，$B$ 平坦。

平坦环映射称为**忠实平坦**，若张量函子 $B\otimes_R(-)$ 忠实。平坦性使张量保持态射的像，所以忠实等价于任一非零模张量后仍非零。要检验后者，只须检验每个极大理想 $\mathfrak m$ 的 $B/\mathfrak mB$ 非零。事实上，任一非零模中的非零元 $x$ 生成一个嵌入的循环模 $Rx\cong R/\operatorname{Ann}(x)$。将其湮灭理想包含在极大理想 $\mathfrak m$ 中，便有从 $B/\operatorname{Ann}(x)B$ 到 $B/\mathfrak mB$ 的满射。若后者非零，前者也非零，而且由平坦性，它嵌入原模的换底。

对有限模 $R/\mathfrak m$ 使用完备化比较，有 $B/\mathfrak mB\cong\widehat{R/\mathfrak m}$。若 $I\subseteq\mathfrak m$，$I$ 在该域上作用为零，完备化仍为该域。若 $I\nsubseteq\mathfrak m$，$I$ 在域中的像生成单位理想，每一层的商都为零。这给出所述判据。证毕。 [Stacks Project，Noether 环的完备化与忠实平坦性](https://stacks.math.columbia.edu/tag/00MC)

忠实平坦性还可以检验线性方程有没有原环上的解。设 $A:R^s\to R^t$ 是矩阵，$b\in R^t$，并记 $Q=\operatorname{coker}A$。在 $B$ 上可解的条件是 $[b]$ 在 $B\otimes_RQ$ 中为零。任一模 $Q$ 的自然映射 $q\mapsto1\otimes q$ 在忠实平坦时单射。事实上，对它再张量一次得到 $b'\otimes q\mapsto b'\otimes1\otimes q$，以两个 $B$ 因子相乘作左逆。由平坦性，原映射的核张量后为零，由忠实性，该核为零。因此 $[b]=0$，即 $Ax=b$ 在 $R$ 上也有解。

例如 $\mathbb Z\to\mathbb Z_p$ 平坦。对素数 $q\ne p$，$p$ 在 $\mathbb Z/q$ 上可逆，故 $(\mathbb Z/q)^\wedge=0$，从而 $\mathbb Z_p/q\mathbb Z_p=0$，所以此映射不忠实平坦。换成局部环 $\mathbb Z_{(p)}$ 后，$\mathbb Z_{(p)}/(p^n)\cong\mathbb Z/(p^n)$，因为与 $p$ 互素的分母在每层都可逆。完备环仍为 $\mathbb Z_p$，此时映射忠实平坦。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="noetherian-ideal-chain">

**练习 14.1.** 证明交换 Noether 环的任意商环仍 Noether。

</div>

<div data-mb-exercise="nakayama-local-generators">

**练习 14.2.** 令 $R=k[t]_{(t)}$，$M$ 是有限 $R$-模。若 $x\in M$ 的像张成 $M/tM$，证明 $M$ 由 $x$ 生成。

</div>

<div data-mb-exercise="completion-intersection-power">

**练习 14.3.** 令 $R=k[t]$、$I=(t)$、$M=R$ 和 $N=(t^2)$。求 $N\cap I^nM$ 并检验 Artin–Rees 的一个常数。

</div>

<div data-mb-exercise="completion-local-polynomial-fidelity">

**练习 14.4.** 设 $k$ 为域，令 $R=k[x,y]_{(x,y)}$。求 $R$ 的 $(x)$-进完备环，并判定完备化是否忠实平坦。若把 $R$ 换为未局部化的 $k[x,y]$，找一个换底后变为零的非零模。

</div>
