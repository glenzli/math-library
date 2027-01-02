# 第十四章　Noether 环、局部代数与完备化

理想幂 $I,I^2,I^3$ 确定模的降滤过。按 $I^n$ 取原模的商时所诱导的子模滤过，与直接对子模按 $I^n$ 取商所确定的滤过未必相同。本章在 Noether 性条件下建立 Artin–Rees 引理，利用两种滤过的比较证明有限生成模完备化的正合性及完备环的平坦性。

## 14.1 Noether 模、Noether 环与 Hilbert 基定理

设 $M$ 为模。称 $M$ 为 Noether 模，若其每一条递增子模链 $M_1\subseteq M_2\subseteq\cdots$ 最终稳定。这等价于 $M$ 的每个子模皆有限生成。若存在非有限生成子模 $N$，令 $N_0=0$，递归选择 $x_{i+1}\in N\setminus N_i$ 并令 $N_{i+1}=N_i+Rx_{i+1}$；因为每个 $N_i$ 有限生成而 $N$ 非有限生成，递归总能继续，故得到严格递增链，与 Noether 性矛盾。反之，递增子模链的并为子模，若其有有限生成系，则全部生成元均属于某个链成员，此后该链恒等于并。因此等价。称交换环 $R$ 为 Noether 环，若它作为自身上的模为 Noether 模，等价于任意理想均有限生成。

Noether 性对子模和商模封闭：对子模结论来自定义；对商模，递增链的原像为原模中的递增链，稳定后取像即得所需结论。给定短正合列 $0\to A\xrightarrow{i}B\xrightarrow{p}C\to0$，若 $A,C$ 为 Noether 模，则 $B$ 亦为 Noether 模。将 $A$ 视为 $B$ 的子模，对任意子模 $N\subseteq B$，取 $p(N)$ 的有限生成系并在 $N$ 中选取原像 $x_i$，再取 $N\cap A$ 的有限生成系 $y_j$。对任一 $x\in N$，用 $x_i$ 的线性组合匹配 $p(x)$，两者之差属于 $N\cap A$，故可由 $y_j$ 生成。所以两组元素共同生成 $N$，即 $B$ Noether。由标准直和短正合列归纳，有限个 Noether 模的直和仍 Noether；因此 Noether 环上的有限生成模作为有限秩自由模的商亦为 Noether 模。

**Hilbert 基定理。** 若交换环 $R$ 为 Noether 环，则 $R[t]$ 为 Noether 环。设 $J\subseteq R[t]$ 为理想，并令 $L\subseteq R$ 为 $J$ 中非零多项式的全部首系数与零所成集合。它为理想：取两个首系数，可将相应多项式乘适当的 $t$ 幂使次数一致；若两首系数之和非零，则此和为所得和多项式的首系数，若为零则仍属 $L$。标量倍若非零，是相应标量乘积多项式的首系数，若为零也属 $L$；故加法、取负及吸收性成立，包括 $R$ 有零因子的情形。由 Noether 性，若 $L=0$ 则 $J=0$；否则取非零有限生成系 $a_1,\ldots,a_s$ 并选择 $f_i\in J$ 的首系数分别为 $a_i$。令 $d=\max_i\deg f_i$（可为零）。对任意非零 $f\in J$ 且 $\deg f\ge d$，将首系数写成 $a_i$ 的线性组合，以相应 $f_i$ 乘标量及 $t$ 的适当非负幂构成同次数的消去项，减去后所得多项式仍在 $J$ 且为零或次数更低。有限步后得到 $J\cap R[t]_{<d}$ 中的余项（当 $d=0$ 时余项必为零）。该交是有限秩自由 $R$-模 $R[t]_{<d}$ 的子模，故有有限 $R$-生成系。此生成系连同各 $f_i$ 生成整个理想 $J$。因此 $R[t]$ Noether。对变元数归纳并应用 Noether 性在取商下的封闭性，即得有限生成交换 $R$-代数亦为 Noether 环。

## 14.2 Nakayama 引理

**Nakayama 引理。** 设 $R$ 为交换含幺环，$M$ 为有限生成 $R$-模，$I$ 为包含于每个极大理想的理想（即 $I\subseteq\operatorname{Jac}(R)$）。若 $IM=M$，则 $M=0$。若 $M$ 的生成系为空，结论立即成立；否则取生成元 $m_1,\ldots,m_r$。由 $IM=M$，每个 $m_i$ 可表示为这些生成元的线性组合 $m_i=\sum_j a_{ij}m_j$，其中 $a_{ij}\in I$（将 $IM$ 中有限和的各模元素再按生成系展开）。令 $A=(a_{ij})$、$m=(m_i)_i$，则 $(1-A)m=0$。因 $R$ 交换，伴随矩阵恒等式成立，左乘伴随矩阵得到 $\det(1-A)m=0$。该行列式模 $I$ 同余于 $1$，故在任一极大理想模下皆等于 $1$，因此不属于任何极大理想。由单位判据，行列式为单位，因而全部 $m_i$ 为零，即 $M=0$。

特别地，设 $(R,\mathfrak m)$ 为局部环且 $M$ 有限生成。若若干元素的像在剩余域 $R/\mathfrak m$ 上生成 $M/\mathfrak mM$，令 $N$ 为这些元素生成的子模，则 $M=N+\mathfrak mM$。于是有限生成商模 $M/N$ 满足 $\mathfrak m(M/N)=M/N$。由 $\mathfrak m$ 为唯一极大理想，Nakayama 引理适用，得 $M/N=0$，故原元素生成 $M$。特别地，若 $M/\mathfrak mM=0$，则 $M=0$。

例取 $R=k[t]_{(t)}$，$M=k(t)$。乘 $t$ 在 $M$ 上可逆，所以 $tM=M$，但 $M\ne0$。对任意有限个拟取的生成元，存在 $N\ge0$ 使它们都在 $t^{-N}R$ 中，因为各分母仅含有限次 $t$ 因子，其他因子在 $R$ 中可逆。这些元素生成的子模亦包含于 $t^{-N}R$ 内，不含 $t^{-(N+1)}$。此反例说明有限生成假设不可省略。

**命题（有限呈示、平坦性与局部基）。** 设 $R$ 为交换环，$M$ 为 $R$-模。以下条件等价。

1. $M$ 有限生成且投射。
2. $M$ 有限呈示且平坦。
3. 对每个素理想 $\mathfrak p$，存在 $f\notin\mathfrak p$ 使 $M_f$ 为有限秩自由 $R_f$-模。

在第三个条件中，所取局部基在 $\mathfrak p$ 处的秩为 $\dim_{\kappa(\mathfrak p)} M_{\mathfrak p}/\mathfrak pM_{\mathfrak p}$，其中 $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$。

**证明。** 若 $M$ 有限生成且投射，则有限自由满射 $R^r\to M$ 具有截面。其核是 $R^r$ 的直和项，由标准基在该项上的投影生成，故 $M$ 有限呈示。第十二章已经证明投射模平坦。

从第二个条件推出第三个条件，首先在局部环 $(R,\mathfrak m)$ 上证明。取 $M/\mathfrak mM$ 的一组基，在 $M$ 中选取原像。由 Nakayama 引理，这些原像定义满射 $R^r\to M$。记其核为 $K$。第 9.2 节说明有限呈示性与有限生成系的选取无关，故 $K$ 有限生成。由基的选择，$R^r/\mathfrak mR^r\to M/\mathfrak mM$ 是同构，因而 $K\subseteq\mathfrak mR^r$。

证明 $K\cap\mathfrak mR^r=\mathfrak mK$。任取 $x\in K\cap\mathfrak mR^r$，因 $x$ 为 $\mathfrak m$ 的元素与 $R^r$ 元素的有限乘积和，存在 $y\in\mathfrak m\otimes_R R^r$，其乘法像为 $x$。将 $y$ 映入 $\mathfrak m\otimes_R M$，再取乘法像，所得为 $x$ 在 $M$ 中的像，即零。因 $M$ 平坦，包含 $\mathfrak m\hookrightarrow R$ 诱导 $\mathfrak m\otimes_R M\to R\otimes_R M\cong M$ 单射，故 $y$ 在 $\mathfrak m\otimes_R M$ 中的像已为零。对 $K\to R^r\to M\to0$ 施行张量函子 $\mathfrak m\otimes_R(-)$，由右正合性，$y$ 来自某个 $\mathfrak m\otimes_R K$ 的元素。再取乘法像，得 $x\in\mathfrak mK$。反向包含因 $K$ 为子模且 $\mathfrak mK\subseteq\mathfrak mR^r$ 成立。由 $K\subseteq\mathfrak mR^r$，等式化为 $K=\mathfrak mK$。$K$ 有限生成，Nakayama 引理给 $K=0$。故原满同态为同构；任意提升剩余域基得到的生成系均为自由基。若基为空，同样由 Nakayama 得 $M=0$。

对一般交换环 $R$ 及素理想 $\mathfrak p$，考虑局部环 $R_{\mathfrak p}$。有限呈示由局部化的正合性保持；平坦性也保持：对任一 $R_{\mathfrak p}$-模 $N$，扩张标量和张量积的泛性质给出自然同构 $N\otimes_{R_{\mathfrak p}}M_{\mathfrak p}\cong N\otimes_R M$，其映射为 $n\otimes(m/s)\mapsto(s^{-1}n)\otimes m$，逆用 $m/1$；故 $R_{\mathfrak p}$-模单射经右侧函子仍为单射。由局部情形，$M_{\mathfrak p}$ 有有限自由基。将每个基元写为分式，再乘以其分母（在局部环中为单位），得到另一组基，其元素均为 $M$ 中分子的像。由这些分子定义 $\phi:R^r\to M$，则 $\phi_{\mathfrak p}$ 为同构。余核有限生成且在 $\mathfrak p$ 处为零；各生成元分别被某个不在 $\mathfrak p$ 的元素零化，取其乘积 $s\notin\mathfrak p$，得满射 $\phi_s$。$M_s$ 仍有限呈示，故 $K_s=\ker\phi_s$ 有限生成；局部化至 $R_{\mathfrak p}$ 后该核为零。将其每个生成元在进一步局部化中为零的见证取为 $R\setminus\mathfrak p$ 的元素（$R_s$ 的分母为 $s$ 的幂，可清除），取这些见证的乘积 $t\notin\mathfrak p$，使 $(K_s)_t=0$。故 $\phi_{st}$ 为同构，取 $f=st$ 即得 $M_f$ 有限自由。空生成系时上述乘积约定为1。其秩等于进一步局部化后模去 $\mathfrak pR_{\mathfrak p}$ 的剩余域向量空间维数。

反之设条件3成立。若 $R$ 为零环，仅有零模，结论立即成立；否则，这些基本开集 $D(f)$ 覆盖 $\operatorname{Spec}R$。全部所取 $f$ 生成单位理想（若为真理想，则包含于某极大理想，后者不在任一这些开集中），故 $1$ 为有限多个 $f_i$ 的线性组合，得到有限覆盖 $D(f_1),\ldots,D(f_m)$。将各 $M_{f_i}$ 的有限基的分子收集成有限集合，令其生成子模为 $M_0$。在每个 $f_i$ 处，因这些分子与原基仅差单位因子，所以 $(M/M_0)_{f_i}=0$。每个极大理想至少属于一个 $D(f_i)$，进一步局部化到该极大理想仍为零。由局部零模判据，$M/M_0=0$，故 $M$ 有限生成。取有限自由满射 $p:R^a\to M$，其核记为 $K$。各局部化 $p_{f_i}$ 的目标自由，故存在截面 $s_i$，且其核为自由模的直和项，由标准坐标向量在该核上的投影有限生成。由局部化正合性，$\ker p_{f_i}=K_{f_i}$，故可将这些局部生成元逐个写为分子属于 $K$ 的分式；收集有限多个分子并令其生成 $K_0$，则 $(K/K_0)_{f_i}=0$ 对全部 $i$ 成立。再用所有极大理想处的零模判据，得 $K=K_0$ 有限生成，因而 $M$ 有限呈示。

对有限呈示的 $M$，取有限呈示 $R^b\to R^a\to M\to0$。任意 $R$-模 $N$ 的 $\operatorname{Hom}_R(M,N)$ 是 $N^a\to N^b$ 的核，由局部化保持核、有限直和及该有限呈示，可得自然同构 $\operatorname{Hom}_R(M,N)_{f_i}\cong\operatorname{Hom}_{R_{f_i}}(M_{f_i},N_{f_i})$，映射由同态局部化及分母标量乘法诱导。于是每个截面 $s_i$ 可写为 $u_i/f_i^{d_i}$，其中 $u_i:M\to R^a$、$d_i\ge0$。等式 $p_{f_i}s_i=\operatorname{id}_{M_{f_i}}$ 和 Hom 的上述识别说明 $pu_i-f_i^{d_i}\operatorname{id}_M$ 在 $\operatorname{Hom}_R(M,M)_{f_i}$ 中为零，因此存在 $e_i\ge0$ 使 $f_i^{e_i}(pu_i-f_i^{d_i}\operatorname{id}_M)=0$。令 $v_i=f_i^{e_i}u_i$、$n_i=d_i+e_i$，则 $pv_i=f_i^{n_i}\operatorname{id}_M$。由于 $D(f_i)\subseteq D(f_i^{n_i})$（若 $n_i=0$ 则后者为全谱），这些开集仍覆盖原谱，故相应 $f_i^{n_i}$ 生成单位理想。取 $c_i\in R$ 使 $\sum_i c_i f_i^{n_i}=1$，于是 $p(\sum_i c_i v_i)=\operatorname{id}_M$。该同态为截面，故 $M$ 为有限自由模的直和项，有限生成且投射。这完成三条件的等价证明。证毕。

例取 $R=k\times k$，令 $e=(1,0)$、$M=Re$。由 $R=Re\oplus R(1-e)$，$M$ 投射且平坦。呈示 $R\xrightarrow{1-e}R\to M\to0$ 给出有限呈示。在基本开集 $D(e)$ 上，$e$ 等于 $1$，$M_e=R_e\cong k$，秩为一。在 $D(1-e)$ 上，$e$ 等于零，$M_{1-e}=0$，秩为零。两个基本开集覆盖 $\operatorname{Spec}R$。若全局存在一组自由基，它在两处局部化应给出同一个秩，所以此模不存在全局自由基。

## 14.3 Artin–Rees 引理

设 $R$ Noether、$I$ 理想、$M$ 有限生成、$N\subseteq M$。有 $c\ge0$ 使对 $n\ge c$，
$$
N\cap I^nM=I^{n-c}(N\cap I^cM).
$$
考虑 Rees 分次环 $\mathcal R=\bigoplus_{n\ge0}I^nt^n\subseteq R[t]$（$I^0=R$）。因为 $R$ Noether，$I$ 有有限生成系 $a_1,\ldots,a_s$，而 $\mathcal R$ 由 $a_it$ 作为 $R$-代数生成，故由 Hilbert 基定理为 Noether 环。令 $\mathcal M=\bigoplus_{n\ge0}I^nMt^n$，形式符号 $t^n$ 记录次数，乘法作用由 $(rt^a)(mt^b)=(rm)t^{a+b}$ 给出。$M$ 的有限生成系置于零次即生成 $\mathcal M$，因此 $\mathcal M$ 为 Noether $\mathcal R$-模。考虑其中的分次子集
$$
\bigoplus_{n\ge0}(N\cap I^nM)t^n
$$
确为子模，因为 $I^a(N\cap I^bM)\subseteq N\cap I^{a+b}M$。由 Noether 性它有限生成。将各生成元拆成有限多个齐次分量，所有分量仍属于该分次子模，且仍生成之。令 $c$ 为其齐次生成元次数的最大值（零子模可取 $c=0$）。对 $n\ge c$，取任一 $x\in N\cap I^nM$，将 $xt^n$ 写成齐次生成元的线性组合并取 $n$ 次分量。展开后每项形如 $u y$，其中 $y\in N\cap I^dM$、$d\le c$，$u\in I^{n-d}=I^{n-c}I^{c-d}$；故可写为 $I^{n-c}$ 乘以 $N\cap I^cM$ 中元素的有限和。因此 $N\cap I^nM\subseteq I^{n-c}(N\cap I^cM)$。反向包含因 $N$ 为子模且 $I^{n-c}I^cM=I^nM$ 成立，即为所需等式。

## 14.4 完备化的正合性

对 $R$-模 $M$，其 $I$-进完备化是 $\widehat M=\varprojlim_{n\ge1}M/I^nM$，即关于过渡映射相容的剩余类族。若 $0\to N\to M\to P\to0$ 是 Noether 环上有限生成模的短正合列，把 $N$ 视为子模，则每层有短正合列
$$
0\to N/(N\cap I^nM)\to M/I^nM\to P/I^nP\to0.
$$
记原满同态为 $p:M\to P$，其核为 $N$；原模的包含诱导 $N/(N\cap I^nM)\to M/I^nM$ 的单射，且复合到 $P/I^nP$ 为零。若 $p(m)\in I^nP$，将其写为有限和 $\sum_j a_j p_j$（$a_j\in I^n,p_j\in P$），并为各 $p_j$ 选取原像 $m_j\in M$。则 $p(m-\sum_j a_jm_j)=0$，而 $\sum_j a_jm_j\in I^nM$，故 $m$ 在 $M/I^nM$ 中的类来自 $N$。这证明中间项正合；末同态满射由 $p$ 满射得到。以上构造与各层自然过渡映射相容。

令 $A_n=N/(N\cap I^nM)$、$B_n=M/I^nM$、$C_n=P/I^nP$。各层 $A_n\to B_n$ 单射，故逆极限上的首同态单射；若相容族 $(b_n)_n$ 映至右侧零族，各层存在唯一 $a_n\in A_n$ 映为 $b_n$，且由交换性及各层单射，这些唯一原像构成相容族。因此中间项正合。末同态也满射：给定相容族 $(c_n)_n$，先选择 $b_1$ 映为 $c_1$。若已选到 $b_n$，任取 $c_{n+1}$ 在 $B_{n+1}$ 的原像 $b'_{n+1}$。其在 $B_n$ 中的像与 $b_n$ 之差映至 $C_n$ 为零，因而等于某个 $a_n\in A_n$ 的像。$A_{n+1}\to A_n$ 由商诱导且满射（因 $N\cap I^{n+1}M\subseteq N\cap I^nM$），故可取提升 $a_{n+1}$ 并从 $b'_{n+1}$ 减去其像，所得 $b_{n+1}$ 仍映为 $c_{n+1}$ 且下降为 $b_n$。递归选择得到相容原像族。于是取逆极限后的列正合。注意此处的左项逆极限尚需与 $N$ 自身的完备化比较；由 Artin–Rees 引理得到
$$
I^nN\subseteq N\cap I^nM,\qquad N\cap I^{n+c}M\subseteq I^nN.
$$
由上述两族降滤过的互相包含，$\widehat N=\varprojlim N/I^nN$ 与 $\varprojlim N/(N\cap I^nM)$ 自然同构。具体地，第一包含给出逐层商映射并诱导正向映射。反向，对相容族在第 $n+c$ 层的剩余类，因 $N\cap I^{n+c}M\subseteq I^nN$，可取其在 $N/I^nN$ 中的像；这些像相容且与代表元无关。正向后反向在第 $n$ 层等于由第 $n+c$ 层下降到第 $n$ 层，因相容性故为原剩余类；反向后正向同理。于是所取逆极限的正合列正是 $0\to\widehat N\to\widehat M\to\widehat P\to0$。因此 Noether 环上有限生成模的 $I$-进完备化函子正合。

若 $R=k[t]$、$I=(t)$，相容的截断多项式族由每个固定次数的稳定系数唯一确定，故与一个形式幂级数一一对应，且加乘逐层相容，所以 $\widehat R\cong k[[t]]$。对 $\mathbb Z$ 与 $(p)$（$p$ 为素数），$\widehat{\mathbb Z}=\varprojlim\mathbb Z/p^n\mathbb Z$ 是 $p$-进整数环 $\mathbb Z_p$（此处完备化取 $(p)$）。自然模同态 $M\to\widehat M,\ m\mapsto(m+I^nM)_n$ 的核为 $\bigcap_{n\ge1}I^nM$，所以单射等价于该交为零。例取非零模 $M=k[t]/(t-1)$，其上 $t$ 作用为恒等，故 $(t)^nM=M$ 对每个 $n$ 成立，所有商均为零，完备化亦为零。

**Krull 交定理的局部形式。** 若 $(R,\mathfrak m)$ 为 Noether 局部环，$M$ 为有限生成模，$I\subseteq\mathfrak m$ 为理想，则 $\bigcap_{n\ge1}I^nM=0$。记交为子模 $N$，由 $M$ Noether 知 $N$ 有限生成。对 $N\subseteq M$ 应用 Artin–Rees，取 $n=c+1$，得到 $N=N\cap I^{c+1}M=I(N\cap I^cM)=IN$，其中最后使用 $N$ 包含于每个 $I^nM$（若 $c=0$，约定 $I^0M=M$）。由 $I\subseteq\mathfrak m=\operatorname{Jac}(R)$ 及 Nakayama 引理，$N=0$。故此条件下自然映射 $M\to\widehat M$ 为单射。

以下有限模算例可直接计算完备化。取 $R=\mathbb Z$、$M=\mathbb Z/12$，按 $(2)$ 完备化。第一层 $2M$ 由 $[2]$ 生成，商是 $\mathbb Z/2$；自第二层起，$2^nM$ 恰为 $\{[0],[4],[8]\}$，商为 $\mathbb Z/4$，且层间过渡为恒等。到第一层的过渡映射为模二约化，所以完备化是 $\mathbb Z/4$，原映射的核是上述三个元素。这里 $R$ 不是局部环，而完备化仍可由该稳定的逆系统确定。

**算例（子模的两种滤过可能给出不同完备化）。** 令 $R=k[t]$、$I=(t)$，取 $M=k[t,t^{-1}]/k[t]$，令 $N$ 为由 $[t^{-1}]$ 生成的子模。$N\cong k$，且 $tN=0$。而 $M$ 中每个 $[t^{-j}]$ 都等于 $t[t^{-j-1}]$，这些类在 $k$ 上张成 $M$，故 $tM=M$。于是对所有 $n\ge1$，

$$
I^nN=0,\qquad N\cap I^nM=N.
$$

从而 $\widehat N=N$，但 $\widehat M=0$，完备化诱导的映射不再单射。逐层短正合列中的左项 $N/(N\cap I^nM)$ 均为零。这里环仍是 Noether 环，此处不满足 $M$ 为有限生成模的假设。任取有限多个 Laurent 多项式代表，在所有负次项中都有一个最低指数。乘以 $k[t]$ 不会产生更低指数，因而这些代表无法生成指数任意小的负次项。这个例子说明了 Artin–Rees 在证明中承担的比较步骤。

## 14.5 完备环的平坦性与忠实平坦性

在有限生成模上，先对系数环完备化再张量，可以得到与逐层取商所得逆极限相同的模。由此可利用上一节的正合性得到对完备环本身的平坦性检验。

**定理。** 设 $R$ 为交换 Noether 环，$I\subseteq R$ 为理想，$B=\widehat R$ 为 $I$-进完备环。对每个有限生成 $R$-模 $M$ 有自然同构 $B\otimes_R M\cong\widehat M$，且 $B$ 为平坦 $R$-模。环映射 $R\to B$ 忠实平坦当且仅当 $I$ 包含在 $R$ 的每个极大理想中，也就是包含在 Jacobson 根中。特别地，Noether 局部环上按任意包含于极大理想中的理想完备化均忠实平坦。

**证明。** 令 $B=\varprojlim R/I^n$。每层 $M/I^nM$ 自然为 $R/I^n$-模，因而 $\widehat M$ 逐层带有 $B$-模结构。对 $b=(b_n)_n\in B$ 和 $m\in M$，令 $(b,m)\mapsto(b_n[m]_n)_n$；该配对相容、分别可加且 $R$-平衡，诱导 $B$-线性映射 $\theta_M:B\otimes_R M\to\widehat M$（$B$ 的标量作用可在纯张量上核验）。它自然于 $M$。对有限秩自由模 $R^r$，两端均自然同构于 $B^r$，此映射恰为对应同构。对任意有限生成模 $M$，由 Noether 性取有限呈示 $R^a\xrightarrow{d}R^b\to M\to0$。令 $J=\operatorname{im}d$，则 $J,\ker d$ 皆有限生成；将呈示分为 $0\to\ker d\to R^a\to J\to0$ 和 $0\to J\to R^b\to M\to0$，由上一节的完备化正合性，$\widehat M$ 是 $\widehat d$ 的余核；张量右正合性则使 $B\otimes_R M$ 成为 $1_B\otimes d$ 的余核。$\theta$ 的自然性给出这两个余核之间由有限自由项同构所诱导的同构，且正是 $\theta_M$。故对每个有限生成模 $\theta_M$ 为自然同构。

对任意有限生成理想 $J\subseteq R$，映射 $B\otimes_R J\to B$ 在上述自然同构下对应 $\widehat J\to\widehat R$。由上一节的正合性知其单射。由第 12.5 节的理想判据，$B$ 平坦。

称平坦环同态 $R\to B$ 忠实平坦，若函子 $B\otimes_R(-)$ 忠实，即任意两个不同同态在换底后仍不同。因函子可加，忠实等价于非零同态换底后非零；平坦性及右正合性使它保持同态的像，故又等价于任一非零模 $M$ 的换底非零（必要性可取非零模的恒等同态；充分性应用于非零同态的像）。此条件等价于每个极大理想 $\mathfrak m$ 均有 $B/\mathfrak m B\ne0$：必要性取非零模 $R/\mathfrak m$。反之对非零模 $M$，取 $0\ne x\in M$，循环子模 $Rx\cong R/\operatorname{Ann}(x)$ 具有真零化理想；选取包含它的极大理想 $\mathfrak m$。由张量与商的同构，$B\otimes_R Rx\cong B/\operatorname{Ann}(x)B$ 满射到非零的 $B/\mathfrak m B$，故自身非零；平坦性使它沿 $Rx\hookrightarrow M$ 嵌入 $B\otimes_R M$，故后者亦非零。

对有限生成模 $R/\mathfrak m$ 应用完备化比较同构，得 $B/\mathfrak mB\cong\widehat{R/\mathfrak m}$。若 $I\subseteq\mathfrak m$，$I$ 在剩余域上作用为零，各层商均为该域，过渡皆为恒等，故完备化为非零的剩余域。若 $I\nsubseteq\mathfrak m$，则 $I$ 的像为域中的非零理想，故为全域，每一正次幂亦为全域，各层商为零。因此对非零环，前一段判据恰等价于 $I$ 包含于全部极大理想，也即包含于 Jacobson 根。若 $R$ 为零环（仅有零模），条件及忠实平坦性均平凡成立。证毕。 [Stacks Project，Noether 环的完备化与忠实平坦性](https://stacks.math.columbia.edu/tag/00MC)

忠实平坦性还可检验有限组线性方程的可解性。设 $A:R^s\to R^t$ 为矩阵，$b\in R^t$，令 $Q=\operatorname{coker}A$。在 $R$ 上存在解 $Ax=b$ 当且仅当 $[b]=0$ 于 $Q$；由张量的右正合性，$B$ 上的相应方程有解当且仅当 $1\otimes[b]=0$ 于 $B\otimes_R Q$。若 $R\to B$ 忠实平坦，则任意 $R$-模 $Q$ 的自然映射 $\eta_Q:Q\to B\otimes_R Q,\ q\mapsto1\otimes q$ 单射。事实上，对 $\eta_Q$ 施行 $B\otimes_R(-)$，所得映射在张量结合律识别下为 $b'\otimes q\mapsto b'\otimes1\otimes q$，由 $b_1\otimes b_2\otimes q\mapsto b_1b_2\otimes q$ 给出左逆，故单射。平坦性使其核等于原核的换底，而忠实性使非零模的换底非零，故原核为零。因此若方程于 $B$ 上有解，则 $[b]=0$ 于 $Q$，即在 $R$ 上有解。反向直接换底即可。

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
