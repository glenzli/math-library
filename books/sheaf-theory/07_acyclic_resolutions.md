# 第七章　松弛层与无环分解

内射分解中的层往往很难描述，但很多上同调计算只需要分解的各项在全局截面下无环。例如，若任意开集上的截面都可以延长到更大的开集，就能用这份延长来改正局部提升在交叠上的差。这个性质提供了一类可直接构造的无环层。

把每点的芽任意放成一族，便可在新增的点上补零。这种可延拓的层容纳了原来的截面，从它反复取商，就能得到计算用的分解。

## 7.1 用延拓改正交叠处的差

**定义 7.1.** 阿贝尔群层 $F$ 称为松弛层（flasque 或 flabby），若每对开集 $V\subseteq U$ 的限制 $F(U)\to F(V)$ 都满射。

**引理 7.2.** 设 $0\to A\to B\to C\to0$ 是短正合列，且 $A$ 松弛。对任意开集 $U$，$B(U)\to C(U)$ 满射。若 $B$ 也松弛，则 $C$ 松弛。

**证明.** 写短正合列的映射为 $i:A\to B$ 和 $\pi:B\to C$。固定 $c\in C(U)$，考虑所有二元组 $(V,b)$，其中 $V\subseteq U$ 开，$b\in B(V)$ 满足 $\pi_V(b)=c|_V$。令 $(V,b)\leq(W,d)$ 表示 $V\subseteq W$ 且 $d|_V=b$。空开集上的零截面给出起点。任一非空链中的截面在较小成员上都是较大成员的限制，因此在各交叠上相同。把它们粘到开集的并后，新截面的像和 $c$ 在每个链成员上相同，故在并上相同。这提供链的上界，Zorn 引理给出极大提升 $(V,b)$。

若 $x\in U\setminus V$，由茎上满射性可取含 $x$ 的开邻域 $W\subseteq U$ 与提升 $b'\in B(W)$。在 $V\cap W$ 上，差 $b|_{V\cap W}-b'|_{V\cap W}$ 映为零。第三章的逐开集核公式给出唯一的 $a\in A(V\cap W)$ 满足

$$
i_{V\cap W}(a)=b|_{V\cap W}-b'|_{V\cap W}.
$$

取松弛性给出的延拓 $\widetilde a\in A(W)$，置 $b''=b'+i_W(\widetilde a)$。一方面 $\pi_W(b'')=\pi_W(b')=c|_W$。另一方面 $b''|_{V\cap W}=b|_{V\cap W}$，故 $b,b''$ 粘成 $V\cup W$ 上的提升。由于 $x\notin V$，新开集严格增大，违背极大性。因此 $V=U$。

若 $B$ 松弛，给定 $C(V)$ 的截面，先提升到 $B(V)$，再延拓到 $B(U)$，取像即给出它在 $C(U)$ 中的延拓。$\square$

**命题 7.3.** 内射层松弛。对松弛层 $F$ 及任意开集 $U$，$H^n(U,F|_U)=0$ 对 $n>0$ 成立。

**证明.** 对任意层 $F$，有嵌入

$$
F\longrightarrow D(F)=\prod_{x\in X}S_x(F_x).
$$

它在 $U$ 上是取全部芽的映射，单射来自引理 2.3，且 $D(F)(U)=\prod_{x\in U}F_x$。积的限制是坐标投影，能在丢掉的坐标上补零，所以 $D(F)$ 松弛。若 $F=I$ 内射，恒等态射沿 $I\to D(I)$ 延拓给出一个收缩，使 $I$ 成为 $D(I)$ 的直和项。给定 $I$ 的截面，先送入 $D(I)$ 延拓再用收缩送回，证明 $I$ 松弛。

令 $F$ 松弛。在一个内射分解中，把第 $n$ 步写成

$$
0\longrightarrow Q^n\xrightarrow{\alpha_n} I^n
\xrightarrow{\beta_n} Q^{n+1}\longrightarrow 0,\qquad Q^0=F.
$$

已知 $I^n$ 松弛，故引理 7.2 从 $Q^n$ 松弛推出 $Q^{n+1}$ 松弛，并给出 $\beta_n(U)$ 满射。分解的微分是 $\alpha_{n+1}\beta_n$，在 $U$ 上的核等于 $\ker\beta_n(U)=\alpha_n(Q^n(U))$。当 $n>0$ 时，这恰是 $\alpha_n(U)\beta_{n-1}(U)$ 的像，因为 $\beta_{n-1}(U)$ 满射。由此截面复形在每个正次数正合。截面复形可以计算 $H^n(U,F|_U)$，因为第六章已证明内射层限制到开集仍内射。$\square$

## 7.2 Godement 分解与无环计算

设 $0\to F\to L^0\to L^1\to\cdots$ 是层的正合分解。若各 $L^n$ 满足 $H^q(U,L^n|_U)=0$ 对 $q>0$ 成立，则称其为在 $U$ 上无环的分解。这里的无环性是指各项对取截面的导出函子无环。

**命题 7.4（无环分解计算）.** 用在 $U$ 上无环的分解，可计算 $H^n(U,F)=H^n(L^\bullet(U))$。

**证明.** 把分解分为短正合列

$$
0\longrightarrow Q^j\xrightarrow{\alpha_j}L^j
\xrightarrow{\beta_j}Q^{j+1}\longrightarrow0,\qquad Q^0=F .
$$

因为 $d_L^n=\alpha_{n+1}\beta_n$ 且 $\alpha_{n+1}(U)$ 单射，$n$ 次闭截面恰由 $\alpha_n(Q^n(U))$ 给出。在这个识别下，$n$ 次边界对应 $\beta_{n-1}(L^{n-1}(U))$。对 $n>0$，第 $n-1$ 条短正合列的长正合列给出

$$
L^{n-1}(U)\xrightarrow{\beta_{n-1}(U)}Q^n(U)
\xrightarrow{\partial} H^1(U,Q^{n-1})
\longrightarrow H^1(U,L^{n-1})=0.
$$

所以除去边界后得到 $H^1(U,Q^{n-1})$。对任意 $j\geq0$ 和 $k>0$，第 $j$ 条短正合列还有片段

$$
0=H^k(U,L^j)\longrightarrow H^k(U,Q^{j+1})
\xrightarrow{\partial} H^{k+1}(U,Q^j)
\longrightarrow H^{k+1}(U,L^j)=0.
$$

从 $j=n-2,k=1$ 开始递减 $j$、递增 $k$，逐项得到

$$
H^1(U,Q^{n-1})\cong H^2(U,Q^{n-2})\cong\cdots\cong H^n(U,F).
$$

若 $n=1$，第一次取商已经得到 $H^1(U,F)$。零次的闭截面由 $Q^0(U)=F(U)$ 给出，且零次没有边界。对两个分解之间的一条复形映射，它在闭截面和边界上的作用诱导相应 $Q^j$ 之间的映射，使每个短正合列的连接同态交换。因此上述识别的复合也和复形映射交换。$\square$

一个显式选择是令 $Q^0=F$，递推

$$
L^n=D(Q^n),\qquad Q^{n+1}=\operatorname{coker}(Q^n\hookrightarrow D(Q^n)).
$$

记嵌入及商映射分别为 $\iota_n:Q^n\to L^n$ 和 $\pi_n:L^n\to Q^{n+1}$，置 $d_L^n=\iota_{n+1}\pi_n$。$\pi_{n+1}\iota_{n+1}=0$ 给出 $(d_L)^2=0$，而

$$
\ker d_L^n=\ker\pi_n=\operatorname{im}\iota_n,\qquad
\operatorname{im}d_L^{n-1}=\operatorname{im}\iota_n\quad(n>0),
$$

后一式使用 $\pi_{n-1}$ 是层的满态射。于是得到正合的 Godement 分解，每项均松弛。第一个箭头把截面送到芽族，而 $D(F)(U)$ 允许任意芽族。例如对 $\mathbb R$ 上的 $\underline{\mathbb Z}$，$D(F)(U)$ 是 $U$ 上任意整数值函数，$F(U)$ 是局部常值整数函数。

**二点空间的计算.** 取 $X=\{a,b\}$，开集是 $\varnothing,\{b\},X$，并令 $F=\underline{\mathbb Z}$。每个 $a$ 的邻域都包含 $b$，所以 $F(X)=\mathbb Z$，全空间上的常值截面取芽后成为对角嵌入

$$
\mathbb Z\longrightarrow D(F)(X)=\mathbb Z^2,\qquad
n\longmapsto(n,n).
$$

在 $\{b\}$ 上，这个嵌入是 $\mathbb Z$ 的恒等。于是商预层在 $X$ 上为 $\mathbb Z^2/\Delta\mathbb Z$，在 $\{b\}$ 和空集上为零。因为 $X$ 的任何开覆盖都必须含 $X$ 本身，且 $\{b\}$ 的覆盖同样必须含 $\{b\}$，这个商预层已是层 $Q^1$。用 $(u,v)\mapsto v-u$ 将 $Q^1(X)$ 识别为 $\mathbb Z$，则 $Q^1_a=\mathbb Z,\ Q^1_b=0$，而 $Q^1\to D(Q^1)$ 在三个开集上都是同构。故全局截面复形的第一条微分是 $(u,v)\mapsto v-u$，高次项为零。差映射满射，$H^1(X,F)=0$；其核为对角嵌入的 $F(X)$。

## 7.3 乘上单位分解

一个局部有限的连续单位分解 $(\rho_i)$ 是一族非负连续函数，其支撑在各点附近只有有限个相交，且逐点和为 $1$。若 $\operatorname{supp}\rho_i\subseteq U_i$，称它从属于开覆盖 $(U_i)$。例如在紧度量空间中，先取有限个球 $B(x_j,r_j)$ 覆盖空间，使各闭球 $\overline B(x_j,3r_j/2)$ 包含在某个覆盖成员中。函数

$$
b_j(x)=\max\{0,1-2d(x,x_j)/(3r_j)\}
$$

在 $B(x_j,r_j)$ 上为正，支撑包含在对应闭球内。除以有限和 $\sum_j b_j(x)$ 即得单位分解。若若干球选择了同一覆盖成员，可将它们的函数相加。

同一做法适用于欧氏空间的任意非空开子集 $W\subseteq\mathbb R^m$，只是要保持局部有限。对 $n\ge1$ 取紧集

$$
K_n=\{x\in W:\|x\|\le n,\ d(x,\mathbb R^m\setminus W)\ge 1/n\},
$$

其中空补集的距离约定为 $+\infty$，并置 $K_{-1}=K_0=\varnothing$。有 $K_n\subseteq\operatorname{int}K_{n+1}$ 且 $\bigcup_n K_n=W$。对紧集 $K_n\setminus\operatorname{int}K_{n-1}$ 中每一点，可取小球，使它的两倍半径闭球包含于 $\operatorname{int}K_{n+1}\setminus K_{n-2}$ 中并落入指定覆盖的一个成员。每层抽有限个小球，所有层的小球便覆盖 $W$。给定 $x\in\operatorname{int}K_N$，从 $n\ge N+2$ 起，所选闭球均避开 $K_N$，因为它们避开 $K_{n-2}$。所以这些闭球局部有限。在每个小球上使用正值的连续帽函数，把支撑留在两倍半径闭球内，再除以局部有限的正函数和。得到的单位分解从属于原覆盖。若将分配给同一原覆盖成员的函数相加，局部有限性保证相应闭支撑的并仍在该成员内。

一个阿贝尔群层称为细层，若每个局部有限开覆盖都有一族层自同态（这里指从层到自身的态射），它们的支撑分别包含于各覆盖成员，且局部有限地加起来是恒等。这里态射的支撑取所有非零茎映射所在点的闭包。对连续实函数层上的模，乘以 $\rho_i$ 提供这种自同态。

**命题 7.5.** 在每个开覆盖都可取从属的局部有限连续单位分解的空间上，连续实函数层的任意模 $\mathcal M$ 满足 $H^n(X,\mathcal M)=0$ 对 $n>0$ 成立。

**证明.** 先证明这类模的满态射取全局截面仍满射。给定目标截面，选开覆盖上的局部提升 $s_i$ 和从属于该覆盖的单位分解 $\rho_i$。$\rho_i s_i$ 在 $U_i$ 与支撑补集的交上为零，故可通过零截面粘成全局截面 $\widetilde s_i$。对任一点，取一个只与有限多个 $\operatorname{supp}\rho_i$ 相交的邻域，在该邻域只需加这有限多个 $\widetilde s_i$。两个这样的邻域交叠时，未被另一份有限和计入的各项在交叠上为零，所以两份和粘成全局截面 $s$。在任一这样的邻域上，其像为原截面乘以 $\sum_i\rho_i=1$。

Godement 分解也是模层的分解。函数通过自己的芽逐点作用于芽族，这种作用再传给商层。每一段短正合列取全局截面仍正合，所以分解的全局截面复形正次正合。由命题 7.4 得结论。$\square$

## 7.4 实直线上的局部常值层

**命题 7.6.** 设 $U\subseteq\mathbb R$ 为开集，$A$ 为阿贝尔群。对 $n>0$，有 $H^n(U,\underline A)=0$。

**证明.** 令 $D$ 是 $U$ 上所有 $A$ 值函数组成的层，$Q=D/\underline A$ 为余核层。$D$ 松弛。要证明 $Q$ 松弛，先证明任意开集 $W\subseteq U$ 上的 $Q$ 截面可由 $D(W)$ 提升。

每个 $W$ 是它的开区间分支的不交并，故可逐分支提升。设 $J$ 是一个这样的区间，$c\in Q(J)$。固定一点 $x_0\in J$，在包含它的开子区间上取一次函数提升。可能的二元组 $(J',b)$ 由含 $x_0$ 的开子区间与 $c|_{J'}$ 的提升组成，按延拓排序。非空链的区间都含 $x_0$，所以其并仍是开区间，并上各点的值由该点所在的任何链成员确定。由 Zorn 引理取极大提升 $(J',b)$。

若 $J'\ne J$，至少有一个 $J'$ 的端点 $z$ 位于 $J$ 内。可以取 $z$ 的开区间邻域 $V\subseteq J$，使 $c|_V$ 提升为函数 $b'$。$J'\cap V$ 非空且是一个区间。差 $b-b'$ 在这个交上属于 $\underline A(J'\cap V)$，由连通性给出一个常值 $a\in A$。将整段 $V$ 上的 $b'$ 替换为 $b'+a$，不会改变商层中的像，而且它现在和 $b$ 在交上同值。拼接得到 $J'\cup V$ 上的提升，而 $z$ 已进入新的开区间，违背极大性。于是每个分支都可提升到整个分支，将各分支上的函数合并即可提升 $c$。

若 $W\subseteq W'\subseteq U$，先在 $W$ 提升给定的 $Q$ 截面，再把函数在 $W'\setminus W$ 上补零，并取商层像。这说明 $Q$ 松弛。故 $0\to\underline A\to D\to Q\to0$ 是长度一的松弛分解，且其全局截面在最后一项上仍满射。命题 7.4 得所有正次上同调为零。$\square$

## 练习

<div data-mb-exercise="sh-7-1">

**练习 7.1.** 验证任意族松弛层的积仍松弛，及开集上的限制仍松弛。说明为什么松弛层的任意直和项也松弛。

</div>

<div data-mb-exercise="sh-7-2">

**练习 7.2.** 令 $X=\{a,b\}$ 的开集为 $\varnothing,\{b\},X$。取 $\underline{\mathbb Z}$。明确写出 $D(\underline{\mathbb Z})(X)$、$D(\underline{\mathbb Z})(\{b\})$ 和层余核 $Q$ 在这两个开集上的截面。

</div>

<div data-mb-exercise="sh-7-3">

**练习 7.3.** 在紧度量空间上取有限开覆盖。从第 7.3 节构造的归一化函数出发，证明一个模层的截面若在各覆盖成员上可提升，便可全局提升。写出延拓后的求和公式。

</div>

[本章解答](SOLUTIONS.md#第七章解答)
