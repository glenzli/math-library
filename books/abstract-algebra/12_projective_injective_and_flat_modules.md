# 第十二章　投射模、内射模与平坦模

投射模的基本性质是相对于满同态的提升，内射模的基本性质是相对于单同态的延拓。平坦模则使张量函子保持单射，从而由右正合性得到正合性。本章研究这三类模的刻画、存在性及其相互关系。

## 12.1 投射模与自由模的直和项

设 $R$ 为含幺环。左 $R$-模 $P$ 称为投射模，若对任意左模满同态 $p:M\twoheadrightarrow N$ 及同态 $f:P\to N$，存在同态 $\ell:P\to M$ 满足 $p\ell=f$。自由模投射：对每个自由生成元选择 $f$ 的值在 $p$ 下的原像，再由自由模泛性质得到所需提升。投射模的直和项仍投射：若 $P$ 是投射模 $Q$ 的直和项，包含 $i:P\to Q$ 及投影 $r:Q\to P$ 满足 $ri=1_P$，则先提升 $fr:Q\to N$，再与 $i$ 复合，即得 $f$ 的提升。反之，若 $P$ 投射，选择自由模的满同态 $F\twoheadrightarrow P$，将恒等同态 $1_P$ 沿它提升得同态截面，故由分裂判据，$P$ 同构于 $F$ 的一个直和项。因而投射模恰是自由模的直和项（至同构）。由于每个左模均为某自由模的满同态像，左模范畴具有足够多的投射对象。

例如取域 $k$，$R=k\times k$，$e=(1,0)$。由中心幂等元 $e$ 和 $1-e$ 相互正交且和为1，得到左模直和分解 $R=Re\oplus R(1-e)$。故 $Re$ 为投射模。它非零且 $1-e=(0,1)\ne0$ 零化其全部元素；然而若一个非零自由模具有非空基，则对任一基元素，乘以 $1-e$ 后相应坐标仍为 $1-e\ne0$。所以非零自由模不能被 $1-e$ 零化，$Re$ 不自由。

## 12.2 内射与理想判据

左模 $J$ 称为内射模，若任意从子模 $A\subseteq B$ 到 $J$ 的同态都可延拓至 $B$。**Baer 判据。** 充要条件是每个左理想 $I\subseteq R$ 上的同态 $I\to J$ 均可延拓至 $R$。

必要性由内射性的定义即得。为证充分性，设左理想上的延拓条件成立。给定包含 $A\subseteq B$ 及同态 $f:A\to J$，在所有满足 $A\subseteq C\subseteq B$、$h:C\to J$ 且 $h|_A=f$ 的二元组 $(C,h)$ 上按延拓关系排序。任一非空链的定义域之并为子模，链上同态相容，故其并定义一个延拓并给出上界；空链以 $(A,f)$ 为上界。由 Zorn 引理存在极大元 $(C,h)$。若 $C\ne B$，取 $b\in B\setminus C$，则 $I=\{r\in R:rb\in C\}$ 为左理想，因为子模封闭于加法、取负及左标量乘法。映射 $I\to J,\ r\mapsto h(rb)$ 为左线性，由假设延拓为 $R\to J$ 的左同态，记 $c$ 为该延拓在1处的值，则其在 $r$ 处的值为 $rc$。定义 $h'(x+rb)=h(x)+rc$（$x\in C,r\in R$）。若 $x+rb=x'+r'b$，则 $(r-r')b=x'-x\in C$，故 $r-r'\in I$，并有 $(r-r')c=h(x')-h(x)$，这证明 $h'$ 良定义。由其公式直接知加法与左标量乘法保持，且延拓 $h$（取 $r=0$）。因 $b\notin C$ 且 $b\in C+Rb$，定义域严格增大，与极大性矛盾。因此 $C=B$，完成 Baer 判据证明。

## 12.3 内射余生成元与内射嵌入

阿贝尔群 $\mathbb Q/\mathbb Z$ 为可除群：任取正整数 $n$ 及 $[q]\in\mathbb Q/\mathbb Z$，有 $n[q/n]=[q]$。故它作为 $\mathbb Z$-模内射，由 Baer 判据即可证明。对非零理想 $n\mathbb Z$（$n>0$），任意同态由 $n$ 的像确定；选择 $c$ 使其 $n$ 倍等于该像，并定义 $1\mapsto c$，得到到 $\mathbb Q/\mathbb Z$ 的延拓。零理想上的同态由零映射延拓。进一步，对阿贝尔群 $A$ 的任意非零 $a$，存在 $\phi:A\to\mathbb Q/\mathbb Z$ 使 $\phi(a)\ne0$：在循环子群 $\langle a\rangle$ 上，若 $a$ 的有限阶为 $n\ge2$，令 $a\mapsto[1/n]$，其阶恰为 $n$，故给出良定义同态；若 $a$ 为无限阶，令 $a\mapsto[1/2]$，也定义同态且像非零。由内射性，这一同态延拓至 $A$。

令 $J=\operatorname{Hom}_{\mathbb Z}(R,\mathbb Q/\mathbb Z)$，其中 $R$ 视为右 $R$-模，定义左模作用 $(r\psi)(s)=\psi(sr)$，其模公理已在第11.2节验证。对左 $R$-模 $M$，每个左线性映射 $u:M\to J$ 给出加法群同态 $\phi(m)=u(m)(1)$。反向，由任意加法群同态 $\phi:M\to\mathbb Q/\mathbb Z$ 定义 $u(m)(s)=\phi(sm)$，则 $u$ 可加且 $u(rm)(s)=\phi(srm)=u(m)(sr)=(ru(m))(s)$。这两个构造互逆，因为 $u(m)(s)=(su(m))(1)=u(sm)(1)$，且 $1m=m$；它们还与对子模取限制相容。若给定 $A\subseteq B$ 及 $A\to J$，则对应的加法群同态 $A\to\mathbb Q/\mathbb Z$ 可由内射性延拓至 $B$，再通过反向对应得到 $B\to J$ 的延拓，所以 $J$ 内射。任意族内射模的积仍内射：将给定同态逐坐标延拓并用积的泛性质合成。对左模 $M$，以全部加法群同态 $\phi:M\to\mathbb Q/\mathbb Z$ 为指标，将其对应的左线性映射合成为 $M\to\prod_\phi J$。若 $m\ne0$，由上一段存在 $\phi(m)\ne0$，即某个积坐标在1处求值非零，故此映射单射。于是每个左模都可嵌入某内射模，即左模范畴有足够多的内射对象。

## 12.4 平坦模及其与投射模的关系

左 $R$-模 $F$ 称为平坦模，若任意右 $R$-模单同态 $A\to B$ 在张量函子 $-\otimes_R F$ 下仍为单同态。由第11章的右正合性（对右模变量通过反环的交换同构得到），这等价于将任意右模短正合列映为阿贝尔群短正合列。若 $F=R^{(S)}$ 为自由左模，张量与左模直和相容且 $M\otimes_R R\cong M$，故 $M\otimes_R R^{(S)}\cong\bigoplus_{s\in S}M$（底阿贝尔群）；此同构关于右模 $M$ 自然，因而右模单射张量自由模对应逐坐标单射的直和，仍为单射。故自由左模平坦。若 $F$ 是平坦模 $G$ 的直和项，其包含 $i:F\to G$ 有左逆 $r$；张量恒等 $ri=1_F$ 给出对每个右模 $M$ 的分裂单同态 $1_M\otimes i$。给定右模单射 $f:A\to B$，若 $(f\otimes1_F)(x)=0$，则由函子性 $(f\otimes1_G)((1_A\otimes i)x)=0$，$G$ 平坦使 $(1_A\otimes i)x=0$，而左逆使 $x=0$。因此 $F$ 平坦。由投射模恰为自由模直和项，得投射模必平坦。

对 $n>1$，$\mathbb Z/n$ 不是平坦的，因为单射 $\mathbb Z\xrightarrow{\times n}\mathbb Z$ 张量后成为 $\mathbb Z/n$ 上的零映射。第 13 章将证明局部化的平坦性。这样，投射刻画具有提升性质的模，平坦刻画保持张量正合性的模。

## 12.5 平坦性的有限生成右理想判据

**判据。** 左 $R$-模 $F$ 平坦，当且仅当对每个有限生成右理想 $I\subseteq R$，映射 $I\otimes_R F\to R\otimes_R F$ 单射。

必要性由定义立即得到。为证充分性，先证明对任意右理想 $I$，包含映射诱导 $I\otimes_R F\to R\otimes_R F$ 单射。设 $x$ 属于该映射的核，写为有限纯张量和 $x=\sum_{i=1}^m a_i\otimes f_i$，其中 $a_i\in I$。令 $I_0=\sum_{i=1}^m a_iR\subseteq I$，则 $I_0$ 是有限生成右理想，且 $x$ 是元素 $x_0=\sum_i a_i\otimes f_i\in I_0\otimes_R F$ 的像。由于包含的复合等于 $I_0\to R$，$x_0$ 的像在 $R\otimes_R F$ 中为零；由假设 $x_0=0$，故 $x=0$。此处并未假设 $I_0\otimes_R F\to I\otimes_R F$ 单射。

再对有限秩自由右模内的任意子模 $N\subseteq R^n$ 证明 $N\otimes_R F\to R^n\otimes_R F$ 单射，按 $n$ 归纳。$n=0$ 时结论显然。设 $n\ge1$，最后一个坐标投影在 $N$ 上的像为右理想 $I$，核为 $N'\subseteq R^{n-1}$，得到短正合列 $0\to N'\to N\to I\to0$。设 $x\in N\otimes_R F$ 的像在 $R^n\otimes_R F$ 中为零。由函子性，其在 $I\otimes_R F$ 中的像继续映至 $R\otimes_R F$ 为零；由上一段的理想单射性，该像为零。右正合性给出 $x'\in N'\otimes_R F$，其像为 $x$。于是 $x'$ 继续映入 $R^{n-1}\otimes_R F$ 再映入 $R^n\otimes_R F$ 为零，后一个映射由于坐标投影提供左逆而单射，故 $x'$ 在 $R^{n-1}\otimes_R F$ 中的像已经为零。由归纳假设，$x'=0$，从而 $x=0$。若自由右模 $P=R^{(S)}$ 的指标集合无限，则任意 $x\in N\otimes_R F$ 的有限纯张量表示中的所有左侧模元素仅涉及有限个坐标，落于 $N\cap P_0$，其中 $P_0$ 为相应有限秩直和项。故 $x$ 有原像 $x_0\in(N\cap P_0)\otimes_R F$。若 $x$ 在 $P\otimes_R F$ 中的像为零，则投影所诱导的左逆使 $x_0$ 在 $P_0\otimes_R F$ 中也映为零，有限秩结论给出 $x_0=0$，故 $x=0$。因此任意自由右模内的子模包含在张量后均保持单射。

最后考虑任意右模的包含 $A\hookrightarrow B$，取自由右模满同态 $\pi:P\to B$，令 $K=\ker\pi$、$N=\pi^{-1}(A)$。有 $K\subseteq N\subseteq P$、$N/K\cong A$、$P/K\cong B$。设 $x\in A\otimes_R F$ 在 $B\otimes_R F$ 中的像为零；由 $N\to A$ 满射及张量右正合性，取原像 $y\in N\otimes_R F$。它在 $P\otimes_R F$ 中的像经 $P\otimes_R F\to B\otimes_R F$ 为零，由正合性可选 $z\in K\otimes_R F$ 使其在 $P\otimes_R F$ 中的像等于该像。令 $y'=y-\operatorname{im}(z)$，其中减项表示 $z$ 经 $K\subseteq N$ 在 $N\otimes_R F$ 中的像。则 $y'$ 在 $P\otimes_R F$ 中为零，由上一段的自由模包含单射性知 $y'=0$。而 $z$ 在 $A\otimes_R F$ 中的像为零，因为复合 $K\to N\to A$ 为零。因此 $x$ 等于 $y'$ 在 $A\otimes_R F$ 中的像，即为零。任意单同态可经像同构视为包含映射，故 $F$ 平坦，判据得证。

设 $R$ 为 PID。每个非零右理想均为主理想 $(a)$，且 $a\ne0$。同构 $R\to(a),\ r\mapsto ar$ 复合包含映射即为 $R$ 上的乘 $a$ 映射。在 $R\otimes_R F\cong F$ 的识别下，理想判据中的张量映射因此对应 $F\xrightarrow{\times a}F$。零理想自动满足单射条件，故平坦等价于对每个非零 $a\in R$，乘 $a$ 在 $F$ 上单射，即无挠性。特别地，$\mathbb Q$ 作为 $\mathbb Z$-模无挠，故平坦，却不投射。否则它同构于某自由阿贝尔群的直和项，从而存在单射 $\mathbb Q\to\mathbb Z^{(S)}$。元素1的像非零，但对每个正整数 $n$，$1=2^n(1/2^n)$ 蕴含该像的每个整数坐标都被 $2^n$ 整除；唯一满足所有此类整除条件的整数为零。所以全部坐标为零，矛盾。这证明平坦性并不蕴含投射性。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="projectives-split-surjection">

**练习 12.1.** 若 $p:B\twoheadrightarrow P$ 且 $P$ 投射，证明 $B\cong\ker p\oplus P$。

</div>

<div data-mb-exercise="injective-integers-not">

**练习 12.2.** 证明整数加法群不是内射 $\mathbb Z$-模。

</div>

<div data-mb-exercise="flat-direct-sum">

**练习 12.3.** 证明平坦左模的任意直和平坦。

</div>
