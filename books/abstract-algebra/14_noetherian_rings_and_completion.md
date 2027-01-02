# 第十四章　Noether 环、局部代数与完备化

理想幂 $I,I^2,I^3$ 确定模的降滤过。按 $I^n$ 取原模的商时所诱导的子模滤过，与直接对子模按 $I^n$ 取商所确定的滤过未必相同。本章在 Noether 性条件下建立 Artin–Rees 引理，利用两种滤过的比较证明有限生成模完备化的正合性及完备环的平坦性。

## 14.1 Noether 性与多项式

称模 $M$ 为 Noether 模，若其任意递增子模链均稳定。这个性质等价于每个子模有限生成。若某个子模不有限生成，从其中逐次选取不属于已有有限生成子模的元素，就得严格递增的子模链。反之，递增列的并为子模；它的有限个生成元都属于某一个链成员，因此从该项起稳定。交换环若作为自身的模具有 Noether 性，则称为 Noether 环。

在短正合列中，若首尾两模均为 Noether 模，则中间项亦为 Noether 模。对中间的任一子模，取其像的有限生成系，并在所给子模中选取原像；该子模与左端的交也有限生成。对任意子模中的元素，减去所选原像的相应线性组合，所得元素属于该交，故所得两组元素生成整个子模。因此有限个 Noether 模的直和仍 Noether。商模同样具有 Noether 性，用原像比较递增链即可。由此，Noether 环上每个有限生成模都是 Noether。

**Hilbert 基定理。** 若 $R$ Noether，则 $R[t]$ Noether。对 $R[t]$ 的理想 $J$，取其非零多项式的首系数及零组成集合，得到 $R$ 的理想：将相应多项式乘以 $t$ 的幂，使其次数一致，若首系数之和非零，即为该和多项式的首系数；否则其和为零；任意标量倍若非零，则为相应标量乘积多项式的首系数。取这个理想的有限个非零生成元，逐一选取以此为首系数的多项式 $f_i\in J$。若该理想为零，则 $J=0$。令 $d$ 为这些 $f_i$ 次数的最大值。任意 $f\in J$ 若次数至少 $d$，可把首系数写成这些生成元的线性组合，用相应 $f_i$ 乘适当 $t$ 幂和标量消去首项。重复上述运算使次数下降，直到余项次数低于 $d$。低次余项均属于 $J\cap R[t]_{<d}$，这个子模在有限秩自由模中，故有限生成。该子模及各 $f_i$ 共同生成 $J$，完成证明。归纳得到有限变量的版本，取商还得到 Noether 环的任意有限生成交换代数是 Noether 环。

## 14.2 Nakayama 引理

设 $M$ 是有限生成模，$I$ 包含于 $R$ 的每个极大理想。若 $IM=M$，则 $M=0$。选取生成元 $m_1,\ldots,m_r$，由假设可写出 $m_i=\sum_j a_{ij}m_j$，其中 $a_{ij}\in I$。于是 $(1-A)m=0$。左乘伴随矩阵，得到 $\det(1-A)m=0$。该行列式模 $I$ 等于 $1$，故其不属于任何极大理想。第 5.3 节的单位判据说明它可逆，故所有 $m_i$ 为零。

特别地，在局部环 $(R,\mathfrak m)$ 中，如果若干元素的像在 $M/\mathfrak mM$ 生成，令 $N$ 为这些元素生成的子模，就有 $M=N+\mathfrak mM$，进而 $(M/N)=\mathfrak m(M/N)$，上述引理给出 $M=N$。这提供了由剩余域上生成系的提升判定原模的生成系的判据。

例取 $R=k[t]_{(t)}$，$M=k(t)$。乘 $t$ 在 $M$ 上可逆，所以 $tM=M$，但 $M\ne0$。对任意有限个拟取的生成元，存在 $N\ge0$ 使它们都在 $t^{-N}R$ 中，因为各分母仅含有限次 $t$ 因子，其他因子在 $R$ 中可逆。这些元素生成的子模亦包含于 $t^{-N}R$ 内，不含 $t^{-(N+1)}$。此反例说明有限生成假设不可省略。

**命题（有限呈示、平坦性与局部基）。** 设 $R$ 为交换环，$M$ 为 $R$-模。以下条件等价。

1. $M$ 有限生成且投射。
2. $M$ 有限呈示且平坦。
3. 对每个素理想 $\mathfrak p$，存在 $f\notin\mathfrak p$ 使 $M_f$ 为有限秩自由 $R_f$-模。

在第三个条件中，所取局部基在 $\mathfrak p$ 处的秩为 $\dim_{\kappa(\mathfrak p)} M_{\mathfrak p}/\mathfrak pM_{\mathfrak p}$，其中 $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$。

**证明。** 若 $M$ 有限生成且投射，则有限自由满射 $R^r\to M$ 具有截面。其核是 $R^r$ 的直和项，由标准基在该项上的投影生成，故 $M$ 有限呈示。第十二章已经证明投射模平坦。

从第二个条件推出第三个条件，首先在局部环 $(R,\mathfrak m)$ 上证明。取 $M/\mathfrak mM$ 的一组基，在 $M$ 中选取原像。由 Nakayama 引理，这些原像定义满射 $R^r\to M$。记其核为 $K$。第 9.2 节说明有限呈示性与有限生成系的选取无关，故 $K$ 有限生成。由基的选择，$R^r/\mathfrak mR^r\to M/\mathfrak mM$ 是同构，因而 $K\subseteq\mathfrak mR^r$。

现在证明 $K\cap\mathfrak mR^r=\mathfrak mK$。给定交中的元素 $x$，在 $\mathfrak m\otimes_R R^r$ 中选取乘法映射下的像为 $x$ 的原像 $y$。$y$ 在 $\mathfrak m\otimes_R M$ 中的像在乘法映射下映至 $M$ 的零元。由 $M$ 平坦，$\mathfrak m\otimes_R M\to R\otimes_R M\cong M$ 单射，故这个像为零。张量的右正合性表明 $y$ 来自 $\mathfrak m\otimes_R K$，再应用乘法映射即得 $x\in\mathfrak mK$。反向包含由子模的封闭性及理想乘法即得。于是 $K=\mathfrak m K$，再用 Nakayama 得 $K=0$。故原先选取的基的任一组提升均为模的自由基。

对一般 $R$，先在 $R_{\mathfrak p}$ 上应用上述结论。有限呈示由局部化正合性保持。平坦性也保持，因为对任意 $R_{\mathfrak p}$-模 $N$，$N\otimes_{R_{\mathfrak p}}M_{\mathfrak p}\cong N\otimes_R M$，可将分母移至 $N$ 上。将 $M_{\mathfrak p}$ 的有限基逐个表示为分式，并分别乘以其分母，得到仍是基的一组元素的像。用这些分子定义 $\phi:R^r\to M$。其余核有限生成且在 $\mathfrak p$ 处局部化为零，故存在 $s\notin\mathfrak p$ 同时零化余核的有限个生成元，得到满射 $\phi_s$。$M_s$ 有限呈示，故 $\ker\phi_s$ 有限生成，又因 $\phi_{\mathfrak p}$ 为同构，该核在 $\mathfrak p$ 处为零。对其有限个生成元再取分母的共同乘积 $t\notin\mathfrak p$ 消去它们，便有 $\phi_{st}$ 为同构。取 $f=st$ 即得第三个条件。秩可对局部基模去 $\mathfrak pR_{\mathfrak p}$ 读取。

最后，设 $M$ 满足第三个条件。这些基本开集对应的 $f$ 生成单位理想，否则某个极大理想不属于任何这些开集。从 $1$ 的有限线性组合表示中得到有限子覆盖 $D(f_1),\ldots,D(f_m)$。将每个 $M_{f_i}$ 的有限基的分子合并，得到 $M$ 的一个有限生成子模。相应商模在每个 $f_i$ 处为零，因而在所有极大理想处为零，由第 13.4 节就是零模。于是有有限自由满射 $p:R^a\to M$。$p_{f_i}$ 的目标自由，故有截面 $s_i$。局部化后的核由自由模标准基到该核的投影生成。再取这些局部生成元的分子，并用第 13.4 节检验相应商模为零，可知 $\ker p$ 有限生成，所以 $M$ 有限呈示。

对有限呈示的 $M$，从一组有限呈示可把 $\operatorname{Hom}_R(M,N)$ 写为两个 $N$ 的有限直和之间的同态的核。局部化保持这个核，因而 $\operatorname{Hom}_R(M,N)_{f_i}\cong\operatorname{Hom}_{R_{f_i}}(M_{f_i},N_{f_i})$。将 $s_i$ 表示为 $u_i/f_i^{d_i}$，其中 $u_i:M\to R^a$。等式 $p_{f_i}s_i=\operatorname{id}_{M_{f_i}}$ 说明在 $\operatorname{Hom}_R(M,M)$ 中再乘以一个 $f_i$ 的幂可零化 $pu_i-f_i^{d_i}\operatorname{id}_M$。于是有 $v_i:M\to R^a$ 与整数 $n_i\ge0$ 使 $pv_i=f_i^{n_i}\operatorname{id}_M$。由于 $D(f_i^{n_i})$ 仍覆盖，取 $c_i\in R$ 使 $\sum_i c_i f_i^{n_i}=1$。则 $\sum_i c_i v_i$ 是 $p$ 的截面，故 $M$ 有限生成且投射。零环时只有零模，三条条件也都成立。证毕。

例取 $R=k\times k$，令 $e=(1,0)$、$M=Re$。由 $R=Re\oplus R(1-e)$，$M$ 投射且平坦。呈示 $R\xrightarrow{1-e}R\to M\to0$ 给出有限呈示。在基本开集 $D(e)$ 上，$e$ 等于 $1$，$M_e=R_e\cong k$，秩为一。在 $D(1-e)$ 上，$e$ 等于零，$M_{1-e}=0$，秩为零。两个基本开集覆盖 $\operatorname{Spec}R$。若全局存在一组自由基，它在两处局部化应给出同一个秩，所以此模不存在全局自由基。

## 14.3 Artin–Rees 引理

设 $R$ Noether、$I$ 理想、$M$ 有限生成、$N\subseteq M$。有 $c\ge0$ 使对 $n\ge c$，
$$
N\cap I^nM=I^{n-c}(N\cap I^cM).
$$
考虑分次环 $\mathcal R=\bigoplus_{n\ge0} I^nt^n\subseteq R[t]$。若 $I$ 由 $a_1,\ldots,a_s$ 生成，该环由 $a_it$ 作为 $R$-代数生成，故为 Noether 环。分次模 $\bigoplus_{n\ge0}I^nMt^n$ 由 $M$ 的零次有限生成元在 $\mathcal R$ 上生成。因而其分次子模
$$
\bigoplus_{n\ge0}(N\cap I^nM)t^n
$$
有限生成。将生成元替换为它们的全部齐次分量，仍可生成该子模，令这些分量次数的最大值为 $c$（零子模可取 $c=0$）。一个 $n$ 次齐次元是由这些 $d\le c$ 次生成元与 $I^{n-d}t^{n-d}$ 中系数的积组成的和。将 $I^{n-d}$ 写成 $I^{n-c}I^{c-d}$，可得左边包含于右边。反之，乘以 $I^{n-c}$ 保持 $N$ 并把 $I^cM$ 映入 $I^nM$，所以右边包含于左边。

## 14.4 完备化的正合性

对 $R$-模 $M$，其 $I$-进完备化是 $\widehat M=\varprojlim_{n\ge1}M/I^nM$，即关于过渡映射相容的剩余类族。若 $0\to N\to M\to P\to0$ 是 Noether 环上有限生成模的短正合列，把 $N$ 视为子模，则每层有短正合列
$$
0\to N/(N\cap I^nM)\to M/I^nM\to P/I^nP\to0.
$$
第一箭头的核由交给出；若 $m$ 的像在 $I^nP$ 中，将该像的有限和表示中的各 $P$-元素提升至 $M$，得到 $I^nM$ 中的元，与 $m$ 的差在 $N$；这证明中间项的正合性。末同态满射性来自原满射。

取逆极限后，单射性与中间项的正合性可逐坐标验证。末同态亦为满射：给定相容的右侧序列，先选取其第一层的原像，再假定已选取相容原像至第 $n$ 层。任取第 $n+1$ 层中的原像后，该原像在前一层中的像和已选第 $n$ 层之差属于左项的像。左项的层间映射是商的满射，故可在第 $n+1$ 层减去相应左项的像，得到相容的原像。由归纳完成。最后 Artin–Rees 给出
$$
I^nN\subseteq N\cap I^nM,\qquad N\cap I^{n+c}M\subseteq I^nN.
$$
故左侧逆极限同构于 $\widehat N$。具体地，通过各层自然商映射给出 $\widehat N\to\varprojlim N/(N\cap I^nM)$；反向在第 $n$ 层取另一系统的第 $n+c$ 层中的代表元并取商，两个复合由相容性为各层的恒等映射。于是完备化保持所给短正合列。

对 $R=k[t]$、$I=(t)$，每个相容的截断多项式族唯一对应一个形式幂级数，故 $\widehat R=k[[t]]$。对 $\mathbb Z$ 与 $(p)$，逆极限由所有兼容的模 $p^n$ 类组成，即 $p$-进整数。自然映射的单射性取决于 $\bigcap I^nM$ 是否为零。例如 $M=k[t]/(t-1)$ 中 $t$ 的作用为 $1$，故 $(t)$-进完备化为零。

**交定理的局部版本。** 若 $(R,\mathfrak m)$ 是 Noether 局部环，$M$ 有限生成且 $I\subseteq\mathfrak m$，则 $\bigcap_{n\ge1}I^nM=0$。设 $N$ 为这个交。因为 $N$ 是 Noether 模的子模，所以有限生成。对 $N\subseteq M$ 应用 Artin–Rees，取 $n=c+1$，并注意 $N$ 已包含于每个 $I^nM$，得到 $N=IN$。由 Nakayama $N=0$。因此在这里 $M\to\widehat M$ 单射，其中局部环及理想的包含条件保证可应用 Nakayama 引理。

以下有限模算例可直接计算完备化。取 $R=\mathbb Z$、$M=\mathbb Z/12$，按 $(2)$ 完备化。第一层 $2M$ 由 $[2]$ 生成，商是 $\mathbb Z/2$；自第二层起，$2^nM$ 恰为 $\{[0],[4],[8]\}$，商为 $\mathbb Z/4$，且层间过渡为恒等。到第一层的过渡映射为模二约化，所以完备化是 $\mathbb Z/4$，原映射的核是上述三个元素。这里 $R$ 不是局部环，而完备化仍可由该稳定的逆系统确定。

**算例（子模的两种滤过可能给出不同完备化）。** 令 $R=k[t]$、$I=(t)$，取 $M=k[t,t^{-1}]/k[t]$，令 $N$ 为由 $[t^{-1}]$ 生成的子模。$N\cong k$，且 $tN=0$。而 $M$ 中每个 $[t^{-j}]$ 都等于 $t[t^{-j-1}]$，这些类在 $k$ 上张成 $M$，故 $tM=M$。于是对所有 $n\ge1$，

$$
I^nN=0,\qquad N\cap I^nM=N.
$$

从而 $\widehat N=N$，但 $\widehat M=0$，完备化诱导的映射不再单射。逐层短正合列中的左项 $N/(N\cap I^nM)$ 均为零。这里环仍是 Noether 环，此处不满足 $M$ 为有限生成模的假设。任取有限多个 Laurent 多项式代表，在所有负次项中都有一个最低指数。乘以 $k[t]$ 不会产生更低指数，因而这些代表无法生成指数任意小的负次项。这个例子说明了 Artin–Rees 在证明中承担的比较步骤。

## 14.5 完备环的平坦性与忠实平坦性

在有限生成模上，先对系数环完备化再张量，可以得到与逐层取商所得逆极限相同的模。由此可利用上一节的正合性得到对完备环本身的平坦性检验。

**定理。** 设 $R$ 为交换 Noether 环，$I\subseteq R$ 为理想，$B=\widehat R$ 为 $I$-进完备环。对每个有限生成 $R$-模 $M$ 有自然同构 $B\otimes_R M\cong\widehat M$，且 $B$ 为平坦 $R$-模。环映射 $R\to B$ 忠实平坦当且仅当 $I$ 包含在 $R$ 的每个极大理想中，也就是包含在 Jacobson 根中。特别地，Noether 局部环上按任意包含于极大理想中的理想完备化均忠实平坦。

**证明。** 对 $b=(b_n)_n\in B$ 和 $m\in M$，将 $b\otimes m$ 映至由 $b_n[m]_n\in M/I^nM$ 构成的相容族。该公式是 $R$-平衡的，并与模同态自然相容。对有限自由模，它是同构，因为有限多个坐标的逆极限逐坐标计算。Noether 性使有限生成模 $M$ 有有限呈示 $R^a\to R^b\to M\to0$。将该列分成关于第一箭头之像的两个短正合列，上一节说明完备化保持该余核，张量的右正合性则说明 $B\otimes_R(-)$ 亦保持该余核。比较两边的有限自由项，得到自然同构 $B\otimes_R M\cong\widehat M$。

对任意有限生成理想 $J\subseteq R$，映射 $B\otimes_R J\to B$ 在上述自然同构下对应 $\widehat J\to\widehat R$。由上一节的正合性知其单射。由第 12.5 节的理想判据，$B$ 平坦。

平坦环映射称为**忠实平坦**，若张量函子 $B\otimes_R(-)$ 忠实。平坦性使张量保持同态的像，所以忠实等价于任一非零模张量后非零。要检验后者，只需检验每个极大理想 $\mathfrak m$ 的 $B/\mathfrak mB$ 非零。事实上，非零模中任一非零元素 $x$ 生成一个循环子模 $Rx\cong R/\operatorname{Ann}(x)$。将其湮灭理想包含在极大理想 $\mathfrak m$ 中，便有从 $B/\operatorname{Ann}(x)B$ 到 $B/\mathfrak mB$ 的满射。若后者非零，前者也非零，而且由平坦性，其换底仍嵌入原模的换底。

对有限模 $R/\mathfrak m$ 应用完备化的自然同构，有 $B/\mathfrak mB\cong\widehat{R/\mathfrak m}$。若 $I\subseteq\mathfrak m$，$I$ 在该域上的作用为零，完备化仍为该域。若 $I\nsubseteq\mathfrak m$，$I$ 在域中的像为整个域，每一层的商都为零。这证明所述判据。证毕。 [Stacks Project，Noether 环的完备化与忠实平坦性](https://stacks.math.columbia.edu/tag/00MC)

忠实平坦性还可以检验线性方程在原环上的可解性。设 $A:R^s\to R^t$ 是矩阵，$b\in R^t$，并记 $Q=\operatorname{coker}A$。换底至 $B$ 后可解当且仅当 $[b]$ 在 $B\otimes_RQ$ 中为零。任一模 $Q$ 的自然映射 $q\mapsto1\otimes q$ 在忠实平坦时单射。事实上，再次施行张量函子所得映射为 $b'\otimes q\mapsto b'\otimes1\otimes q$，两个 $B$ 因子的乘法给出左逆。由平坦性，原映射的核张量后为零，由忠实性，该核为零。因此 $[b]=0$，即 $Ax=b$ 在 $R$ 上也有解。

例如 $\mathbb Z\to\mathbb Z_p$ 平坦。对素数 $q\ne p$，$p$ 在 $\mathbb Z/q$ 上可逆，故 $(\mathbb Z/q)^\wedge=0$，故 $\mathbb Z_p/q\mathbb Z_p=0$，所以此映射不忠实平坦。改取局部环 $\mathbb Z_{(p)}$ 后，$\mathbb Z_{(p)}/(p^n)\cong\mathbb Z/(p^n)$，因为与 $p$ 互素的分母在每层商环中均可逆。完备环仍为 $\mathbb Z_p$，此时映射忠实平坦。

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
