# 第十四章　同伦直极限与紧性

把一串有限的复形沿箭头排起来，想在最后读出它们的并集。若箭头都是包含，逐次取并不难；一般箭头却可能把一个非零元素送成零，也可能把不同层的元素认成同一个。要在导出范畴中保留这个识别过程，可以把所有层放进一个直和，再用一个映射锥记录相邻两层的关系。这样既能恢复逐次直极限，也能看见为什么从这个极限向外作映射时还会出现一次导出逆极限。

## 14.1 把相邻层的识别写成一个映射

本章用上链复形，$X[1]^j=X^{j+1}$，移位后的微分取负号。设 $R$ 为交换含幺环，以下讨论 $R$-模或其复形。给定序列
$$
X_0\xrightarrow{v_0}X_1\xrightarrow{v_1}X_2\longrightarrow\cdots ,
$$
在模的情形下令 $S=\bigoplus_{n\ge0}X_n$，并记各项的包含为 $\iota_n$。定义向右移一格的映射
$$
\sigma:S\to S,\qquad \sigma\iota_n=\iota_{n+1}v_n .
$$
若 $X_n$ 是复形且 $v_n$ 是链映射，则 $S$ 逐次取直和，$\sigma$ 也是链映射。这里用直和而不是直积，因为每个元素只由有限多个层的元素组成。

**命题 14.1（直极限的直和呈示）。** 在模的情形下，有正合列
$$
0\longrightarrow S\xrightarrow{1-\sigma}S
\longrightarrow\varinjlim_n X_n\longrightarrow0.
$$
记 $v_{n,m}:X_n\to X_m$ 为沿序列的复合，其中 $v_{n,n}=1$。$x\in X_n$ 在直极限中的类为零，当且仅当存在 $m\ge n$ 使 $v_{n,m}(x)=0$。

**证明**　对 $a=(a_0,a_1,\ldots)$，$(1-\sigma)a$ 的零号坐标为 $a_0$，第 $n$ 个坐标为 $a_n-v_{n-1}a_{n-1}$（$n\ge1$）。若各坐标为零，则从 $a_0=0$ 递推所有 $a_n=0$，所以第一箭头单射。其余核中，$\iota_n x$ 与 $\iota_{n+1}v_n(x)$ 的类相等。给定到任一模 $M$ 的相容映射 $f_n:X_n\to M$，这些映射唯一组成 $S\to M$，且恰好消去上述关系，因此唯一地经过余核。这是直极限的泛性质。

若 $v_{n,m}(x)=0$，反复使用相邻关系就把 $\iota_n x$ 认成 $\iota_m(0)$。反过来，若 $\iota_n x=(1-\sigma)a$，选 $m$ 大于 $n$ 与 $a$ 所有非零坐标的编号。把两边中出现的每一项推到第 $m$ 层再相加，右边每个 $a_j$ 的两份贡献相消，左边为 $v_{n,m}(x)$，故它为零。最后，任一有限和的类都可把各项推到足够后的同一层，因此每个直极限元素都可用一个层中的单个元素来表示。

**推论 14.2（序列直极限保持正合）。** 对短正合的模序列系统 $0\to A_n\to B_n\to C_n\to0$，各箭头均与转移相容，逐项取直极限仍得到短正合列。

**证明**　若 $a\in A_n$ 在 $\varinjlim B_n$ 中的像为零，则它的像已在某个 $B_m$ 中归零。由于 $A_m\to B_m$ 单射，$a$ 已在 $A_m$ 中成为零，故左端直极限的箭头单射。任一右端元素来自某个 $C_n$，可在同层 $B_n$ 提升，故右端箭头满射。若 $b\in B_n$ 的像在 $\varinjlim C_n$ 中为零，沿序列推到足够后的 $B_m$，使此时它的像在 $C_m$ 中为零；它在 $B_m$ 的像便来自 $A_m$。这给出了中间的正合。

## 14.2 望远镜的上同调

**定义 14.3（映射望远镜）。** 对上述一列上链复形和实际链映射，定义
$$
\operatorname{Tel}(X_n)=\operatorname{Cone}\!\left(1-\sigma:\bigoplus_n X_n\longrightarrow\bigoplus_n X_n\right).
$$
在导出范畴中，它给出这一序列的**同伦直极限**。本章用固定的逐项链映射来构造望远镜，不需要给任意导出交换图选一套锥的函子结构。

**定理 14.4（望远镜与逐次直极限）。** 有自然拟同构
$$
\operatorname{Tel}(X_n)\longrightarrow\varinjlim_n X_n,
$$
其中右边逐次取模的直极限。于是 $H^j(\operatorname{Tel}(X_n))\cong\varinjlim_n H^j(X_n)$。不同的复形序列若以相容的逐项拟同构比较，得到的望远镜也拟同构。

**证明**　命题 14.1 逐次给出 $0\to S\xrightarrow{1-\sigma}S\to\varinjlim X_n\to0$，而这些箭头都是链映射。记 $f=1-\sigma$。按第三章的升次数锥约定，$\operatorname{Cone}(f)^j=S^j\oplus S^{j+1}$，微分为
$$
(y,x)\longmapsto(dy+f(x),-dx).
$$
取第一分量再模去 $f(S)$ 得到到逐次直极限的满链映射。其核中的第一分量必为 $f(z)$，且由单射性 $z$ 唯一。用 $(f(z),x)\mapsto(z,x)$ 识别该核后，微分是 $(z,x)\mapsto(dz+x,-dx)$，正是 $\operatorname{Cone}(1_S)$。令 $h(z,x)=(0,z)$，则 $dh+hd=1$，故核可缩。上同调长正合列给出所求拟同构。

再由推论 14.2，取序列直极限保持每次从循环到上同调的商短正合列，也保持从复形项到下一项边界的短正合列。因而逐次直极限的循环、边界与上同调分别是原序列相应对象的直极限。例如下一项的边界经直极限仍嵌入下一项，故微分的核恰是循环的直极限。这给出上同调公式。若沿序列比较的各 $X_n$ 都是拟同构，各上同调的直极限就同构，望远镜之间的相容链映射便是拟同构。

**例 14.5（通过反复乘法得到局部化）**　设 $R$ 交换，固定 $f\in R$。把每层 $R$ 放在次数零，相邻映射取乘 $f$。令第 $n$ 层的 $a\in R$ 送到 $a/f^n\in R_f$。该式与层间箭头相容，因为 $fa/f^{n+1}=a/f^n$，而每个分式都有这样的代表，所以给出直极限到 $R_f$ 的满射。若 $a/f^n=0$，由分式等零判据有 $f^k a=0$，故代表已在第 $n+k$ 层归零。于是映射单射。它不要求 $f$ 是非零因子；若 $f$ 幂零，就会得到零环对应的零模。定理 14.4 说明这列复形的望远镜与 $R_f$ 放在零次拟同构。

## 14.3 向外作映射时的 Milnor 项

先确认用于构造的直和确实是导出范畴里的余积。对每个 $X_n$ 取第十三章定理 13.3 给出的 K-投射替代 $P_n\to X_n$。模直和正合，故 $\bigoplus_n P_n\to\bigoplus_n X_n$ 是拟同构。若 $A$ 无环，从 $\bigoplus_nP_n$ 到 $A$ 的链映射就是各 $P_n\to A$ 的链映射的族，每个分量都有一个零同伦，合起来就是原映射的零同伦。因此直和仍 K-投射。由 K-投射模型上的同伦计算，得到
$$
\operatorname{Hom}_{D(R)}\!\left(\bigoplus_n X_n,Y\right)
  \cong\prod_n\operatorname{Hom}_{D(R)}(X_n,Y).
$$
这个结论也适用于任意集合指标的直和；证明只用逐项直和的正合性以及逐个选取同伦。

**定理 14.6（对望远镜作 Hom 的 Milnor 正合列）。** 对任意 $Y\in D(R)$，有自然短正合列
$$
0\longrightarrow
R^1\!\varprojlim_n\operatorname{Hom}_{D(R)}(X_n[1],Y)
\longrightarrow\operatorname{Hom}_{D(R)}(\operatorname{Tel}(X_n),Y)
\longrightarrow\varprojlim_n\operatorname{Hom}_{D(R)}(X_n,Y)
\longrightarrow0 .
$$
两个逆系统都由前合成相应的 $v_n$（或 $v_n[1]$）给出。

**证明**　望远镜的锥三角是 $S\xrightarrow{1-\sigma}S\to\operatorname{Tel}(X_n)\to S[1]$。向 $Y$ 作反变的 Hom，得到长正合列；也可以选择 $Y$ 的 K-内射替代，对锥逐次取内部 Hom，并用第十一章的 Hom 与同伦计算读出同一长正合列。所用的一段为
$$
\operatorname{Hom}_{D(R)}(S[1],Y)\longrightarrow
\operatorname{Hom}_{D(R)}(S[1],Y)\longrightarrow
\operatorname{Hom}_{D(R)}(\operatorname{Tel}(X_n),Y)\longrightarrow
\operatorname{Hom}_{D(R)}(S,Y)\longrightarrow\operatorname{Hom}_{D(R)}(S,Y).
$$
第一张与最后一张箭头分别以前合成 $(1-\sigma)[1]$ 和 $1-\sigma$ 给出（若旋转三角作了整体变号，其核和余核不变）。用直和的余积性质把两边写成积，则前合成 $1-\sigma$ 将族 $(a_n)$ 送到 $(a_n-a_{n+1}\circ v_n)$，因为 $(1-\sigma)\iota_n=\iota_n-\iota_{n+1}v_n$。在移位族上同理。第十三章命题 13.4 的两项计算说明，右侧箭头的核是所要的逆极限，左侧第一个箭头的余核是所要的 $R^1\varprojlim$。在长正合列的中间截取这段，就得到短正合列。

右端记录每一层的映射彼此相容，左端记录在只看这些映射时遗漏了什么。在每层已知上同调，并不保证能从相容的导出态射唯一看出一个全局态射。

## 14.4 哪些对象只需看到有限层

**定义 14.7（紧对象和完美复形）。** $C\in D(R)$ 称为紧对象，若对任意集合指标的族 $(Y_i)_{i\in I}$，自然映射
$$
\bigoplus_{i\in I}\operatorname{Hom}_{D(R)}(C,Y_i)
\longrightarrow\operatorname{Hom}_{D(R)}(C,\bigoplus_{i\in I}Y_i)
$$
是同构。称一个对象完美，若它在 $D(R)$ 中同构于一个有界的、逐项有限生成投射的复形。

**命题 14.8（完美复形的紧性与单位的检测性）。** 每个完美复形都紧。并且 $R[0]$ 的移位检测零对象：若对每个 $j\in\mathbb Z$，$\operatorname{Hom}_{D(R)}(R[-j],Y)=0$，则 $Y\cong0$。

**证明**　取完美对象的有界、逐项有限生成投射模型 $P$。第九章命题 9.3 允许用它直接计算导出 Hom。对有限生成模 $P^a$，从它到直和的任一同态只有有限多个非零的分量，因为一组有限生成元都只用到了有限多个直和指标。反过来，有限多个同态可以合成为到直和的同态，所以普通模的 Hom 与目标直和交换。内部 Hom 在固定总次数只涉及 $P$ 的有限多个非零次数，故可把直和移到内部 Hom 各项之外，且与微分相容。模直和正合，取零次上同调后得到紧性的同构。

对 $R[-j]$，链映射唯一由 $1$ 的像决定，像须是 $Y^j$ 中的闭元；链同伦恰把边界识别为零。因 $R[-j]$ 有界且投射，这个计算给出 $\operatorname{Hom}_{D(R)}(R[-j],Y)=H^j(Y)$。若全为零，则 $Y$ 无环，零映射 $Y\to0$ 是拟同构，故 $Y$ 在导出范畴中为零。

**推论 14.9（从紧对象作映射可在有限层代表）。** 若 $C$ 紧，则对任意序列复形，有自然同构
$$
\varinjlim_n\operatorname{Hom}_{D(R)}(C,X_n)
\ \cong
\operatorname{Hom}_{D(R)}(C,\operatorname{Tel}(X_n)).
$$

**证明**　将 $\operatorname{Hom}_{D(R)}(C,-)$ 作用到锥三角。由紧性，将前两项改写成 $\bigoplus_n\operatorname{Hom}_{D(R)}(C,X_n)$，后面对应 $S[1]$ 的两项同样改写。两处由 $1-\sigma$ 诱导的箭头都是命题 14.1 的直和差映射，因此均单射。长正合段说明中间的 Hom 正是前一张差映射的余核，这就是所求直极限。

因此从完美复形到望远镜的任一导出态射可从某一有限编号的层开始；两个这样的表示若在望远镜中相等，也可在共同的更后层比较。方向很重要：定理 14.6 是**从**望远镜作 Hom，推论 14.9 是**到**望远镜作 Hom，后者还明确假设了源紧。

对照资料：[The Stacks Project：Derived colimits](https://stacks.math.columbia.edu/tag/0A5K)。

## 练习

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ha-telescope-pruefer">

**练习 14.1**　令 $X_n=(\mathbb Z/2^{n+1})[0]$，相邻箭头由乘二给出。证明望远镜仅在零次有上同调，且等于 $\mathbb Z[1/2]/\mathbb Z$。给出单层代表元送到这个商群的公式。

</div>

<div data-mb-exercise="ha-telescope-nilpotent-shift">

**练习 14.2**　设一列链映射满足：任意连续 $m$ 张箭头的复合都是零，其中 $m\ge1$ 为固定整数。证明 $1-\sigma$ 已经在复形范畴中可逆，望远镜可缩。若只知道每张箭头在上同调上为零，仍能说望远镜无环吗？解释你用的是哪一种结论。

</div>

<div data-mb-exercise="ha-telescope-localization-ext">

**练习 14.3**　令 $X_n=\mathbb Z[0]$，相邻箭头为乘二。用定理 14.6 分别求 $\operatorname{Hom}_{D(\mathbb Z)}(\operatorname{Tel}(X_n),\mathbb Z[0])$ 与 $\operatorname{Hom}_{D(\mathbb Z)}(\operatorname{Tel}(X_n),\mathbb Z[1])$。第二问可用第 13.3 节计算过的整数乘二塔；将答案解释为 $\operatorname{Ext}^1_\mathbb Z(\mathbb Z[1/2],\mathbb Z)$。

</div>

<div data-mb-exercise="ha-telescope-infinite-free-not-compact">

**练习 14.4**　设 $R\ne0$，令 $F=(\bigoplus_{n\ge0}R)[0]$。证明 $F$ 不是紧对象。着重解释为什么从 $F$ 到无穷多个 $R[0]$ 的直和的恒等映射，不可能来自左边 Hom 群的直和。

</div>

<div data-mb-exercise="ha-telescope-compact-truncations">

**练习 14.5**　证明 $D(R)$ 的任一紧对象 $C$ 都只有有限个次数可能有非零上同调。提示：选择一个代表复形 $X$，分别令 $X_a=\tau_{\le a}X$、$Y_a=\sigma_{\ge-a}X$（$a\ge0$）；后一记号表示把 $-a$ 以下的项直接设为零，余下微分不变。说明两列望远镜都同构于 $X$，再用推论 14.9 让恒等态射分别经过某个有限编号的层。

</div>
