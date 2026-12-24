# 第六十五章　Galois 数域的分解群与惯性群：剩余域自同构为什么能够提升

圆分域的分解群和惯性群已经有显式的单位指数描述，但当我们只研究一个圆分子域时，不能直接在原群中计算次数而忽略取商所带来的变化。本章先建立适用于任意有限 Galois 数域扩张的三个基础事实：同一底层素理想上方的素理想构成一个轨道；分解群作用到剩余域的自同构群是满射；经过 Galois 子扩张后，分解群和惯性群都是原来群的商像。其中第二条满射是区分分解群与惯性群的关键，不应仅从二者定义形式上推断。

## 65.1 素理想的轨道与分解数据

设 $L/K$ 是有限 Galois 数域扩张，记 $G=\operatorname{Gal}(L/K)$，整数环为 $B=\mathcal O_L$ 与 $A=\mathcal O_K$。本章使用数域整数环的基本理想理论：这些整数环为 Dedekind 环，非零理想唯一分解，非零素理想的剩余域为有限域；因为 $B$ 整于 $A$，每个 $A$ 的非零素理想在 $B$ 中至少有一个上方素理想（整扩张的 lying-over 性质）。

固定 $A$ 中一个非零素理想 $\mathfrak p$，写其扩张理想分解为
$$
 \mathfrak pB=\mathfrak P_1^{e_1}\cdots\mathfrak P_g^{e_g},
$$
其中 $\mathfrak P_i$ 两两不同，恰为 $\mathfrak p$ 上方的素理想。定义剩余域
$$
 k(\mathfrak p)=A/\mathfrak p,\qquad
 k(\mathfrak P_i)=B/\mathfrak P_i,\qquad
 f_i=[k(\mathfrak P_i):k(\mathfrak p)] .
$$
域嵌入由 $A\hookrightarrow B$ 诱导，因为 $\mathfrak P_i\cap A=\mathfrak p$。

**定理。** $G$ 在全部 $\mathfrak p$ 上方的素理想集合上传递作用。

**证明。** 自同构固定 $K$，保持 $B$，并将 $\mathfrak p$ 上方的素理想送到同一集合内。假设某两个素理想 $\mathfrak P,\mathfrak Q$ 不在同一个轨道中。由于不同的非零素理想为不同的极大理想，彼此互素，可用中国剩余定理选 $x\in B$，使得
$$
 x\equiv0\pmod{\mathfrak P},\qquad
 x\equiv1\pmod{\sigma^{-1}\mathfrak Q}\quad(\sigma\in G).
$$
第二组理想允许重复，只需对各不同理想指定一次同余；因为两个轨道不交，这些理想都不同于 $\mathfrak P$，故同余条件相容。

考虑 $y=\prod_{\sigma\in G}\sigma(x)=\operatorname{Norm}_{L/K}(x)$。它为代数整数且属于 $K$，所以 $y\in A$。由于乘积中含有 $x\in\mathfrak P$，得到 $y\in\mathfrak P\cap A=\mathfrak p$，从而 $y\in\mathfrak Q$。但是对每个 $\sigma$，同余条件给出 $\sigma(x)\equiv1\pmod{\mathfrak Q}$，故 $y\equiv1\pmod{\mathfrak Q}$，与前结论矛盾。证毕。

由于传递性以及理想分解的唯一性，所有分歧指数 $e_i$ 都相同，记为 $e$；所有剩余域扩张次数也相同，记为 $f$（自同构诱导剩余域的同构，并固定底层 $k(\mathfrak p)$）。又有基本次数关系
$$
 \boxed{efg=[L:K].}
 \tag{65.1}
$$
为完整说明，可将 $B$ 局部化到 $A_{\mathfrak p}$：$B$ 是有限、无挠的 $A$-模，秩为 $[L:K]$（张量到 $K$ 后就是 $L$）。局部系数环 $A_{\mathfrak p}$ 为离散赋值环，故该有限无挠模为自由模，模其极大理想得到维数 $[L:K]$ 的 $k(\mathfrak p)$ 向量空间。另一方面由于模 $\mathfrak p$ 后局部化不改变这个商，$B/\mathfrak pB$ 可由中国剩余定理分成 $\prod_i B/\mathfrak P_i^e$。每个 $\mathfrak P_i$ 的相邻幂商在剩余域上为一维（局部离散赋值环的一致化元幂给出基），于是 $B/\mathfrak P_i^e$ 在底层剩余域上的维数为 $ef$。相加正是 (65.1)。

## 65.2 分解群与惯性群的定义和满射

固定一个位于 $\mathfrak p$ 上方的素理想 $\mathfrak P$，定义
$$
 D_{\mathfrak P}=\{\sigma\in G:\sigma\mathfrak P=\mathfrak P\},
$$
即该素理想的稳定子。由前节的传递性及轨道—稳定子公式，
$$
 [G:D_{\mathfrak P}]=g,\qquad |D_{\mathfrak P}|=ef .
 \tag{65.2}
$$
每个 $\sigma\in D_{\mathfrak P}$ 诱导剩余域上的 $k(\mathfrak p)$ 自同构，因此有群同态
$$
 \rho:D_{\mathfrak P}\longrightarrow
      \operatorname{Gal}(k(\mathfrak P)/k(\mathfrak p)).
 \tag{65.3}
$$
它的核称为惯性群 $I_{\mathfrak P}$，即在整个剩余域上恒等的分解群元素。由定义，惯性群正规于分解群；但在证明满射之前还不能断言 $|I_{\mathfrak P}|=e$。

**定理。** 同态 (65.3) 为满射，因此
$$
 \boxed{D_{\mathfrak P}/I_{\mathfrak P}
         \simeq\operatorname{Gal}(k(\mathfrak P)/k(\mathfrak p)),
        \qquad |I_{\mathfrak P}|=e.}
 \tag{65.4}
$$

**证明。** 设 $q=|k(\mathfrak p)|$，则 $k(\mathfrak P)$ 有 $q^f$ 个元素。有限域扩张是 Galois 扩张，存在非零元素 $\bar a$ 生成扩张 $k(\mathfrak P)/k(\mathfrak p)$，例如选乘法群生成元；其所有共轭为 $\bar a,\bar a^q,\ldots,\bar a^{q^{f-1}}$，且都非零。这些有限域事实也可由 Frobenius 轨道与最小多项式的讨论得到。

利用中国剩余定理，选取 $a\in B$，使其在 $\mathfrak P$ 模下的像为 $\bar a$，并在其余各个 $\mathfrak p$ 上方的素理想模下像均为零。考虑首一多项式
$$
 F_a(T)=\prod_{\sigma\in G}(T-\sigma(a)).
$$
各系数是代数整数，且被 $G$ 全部固定，故属于 $A$，因此可以模 $\mathfrak p$ 化简。化简后的多项式以 $\bar a$ 为根，故被 $\bar a$ 在 $k(\mathfrak p)$ 上的最小多项式整除。这个最小多项式的全部 $f$ 个不同的根 $\bar a^{q^j}$ 也都为 $\overline{F_a}$ 的根。另一方面在 $k(\mathfrak P)$ 中，$\overline{F_a}$ 已经分解为所有 $\overline{\sigma(a)}$ 对应的线性因子的乘积。因此每个 $\bar a^{q^j}$ 都等于至少一个 $\overline{\sigma(a)}$。

若 $\sigma\notin D_{\mathfrak P}$，则 $\sigma^{-1}\mathfrak P$ 是另一个位于 $\mathfrak p$ 上方的素理想；由 $a$ 的选择，$a$ 在那个素理想模下为零，所以 $\overline{\sigma(a)}=0$。这不可能等于非零的 $\bar a^{q^j}$。因此实现每个共轭根的 $\sigma$ 必在分解群中。因为 $k(\mathfrak P)$ 由 $\bar a$ 生成，每个剩余域自同构由它在 $\bar a$ 上的像唯一确定，所以所有 $f$ 个自同构都在 $\rho$ 的像中。满射性成立。

由第一同构定理得到 (65.4) 的商群公式，又由 (65.2) 和剩余域自同构群的大小 $f$，得到 $|I_{\mathfrak P}|=ef/f=e$。证毕。

这个证明表明，剩余自同构的可提升性不是单纯的有限域性质：选取一个只在指定素理想模下非零的全局代数整数，是保证提升确实保留该素理想的关键。

## 65.3 塔式关系：分解群在子扩张中的像

考虑 Galois 塔
$$
 K\subseteq M\subseteq L,
$$
其中 $L/K$ 与 $M/K$ 都是有限 Galois 扩张。令 $H=\operatorname{Gal}(L/M)$，则 $H$ 是 $G$ 的正规子群，并有自然限制映射
$$
 \pi:G\longrightarrow G/H\simeq\operatorname{Gal}(M/K).
$$
固定 $L$ 的素理想 $\mathfrak P$，令 $\mathfrak q=\mathfrak P\cap\mathcal O_M$，$\mathfrak p=\mathfrak P\cap\mathcal O_K$。记 $D_L,I_L$ 为 $L/K$ 在 $\mathfrak P$ 的分解群和惯性群，$D_M,I_M$ 为 $M/K$ 在 $\mathfrak q$ 的对应群，$D_{L/M},I_{L/M}$ 为 $L/M$ 在 $\mathfrak P$ 的对应群。

**定理。**
$$
 \boxed{\begin{aligned}
  D_{L/M}&=H\cap D_L,\qquad I_{L/M}=H\cap I_L,\\
  \pi(D_L)&=D_M,\qquad\pi(I_L)=I_M .
 \end{aligned}}
 \tag{65.5}
$$

**证明。** 第一行直接来自定义：一个 $L/M$ 自同构本来就在 $H$ 中，而保持 $\mathfrak P$ 的条件与扩张底域无关；如果保持 $\mathfrak P$，在 $k(\mathfrak P)$ 上恒等也是同一个条件。因此相对分解群与惯性群分别是两个交集。

其次 $\pi(D_L)\subseteq D_M$，因为自同构保持 $\mathfrak P$ 就保持它与 $\mathcal O_M$ 的交。要证明反向包含，取 $\bar\sigma\in D_M$，由于限制映射满射，选取 $\sigma\in G$ 使其限制为 $\bar\sigma$。此时 $\sigma\mathfrak P$ 和 $\mathfrak P$ 都位于 $\mathfrak q$ 上方，因为 $\bar\sigma$ 保持 $\mathfrak q$。由 $L/M$ 的素理想传递性，存在 $h\in H$ 使 $h\sigma\mathfrak P=\mathfrak P$。故 $h\sigma\in D_L$，其限制仍为 $\bar\sigma$，得到 $\pi(D_L)=D_M$。

最后 $\pi(I_L)\subseteq I_M$，因为若一个自同构在整个 $k(\mathfrak P)$ 上恒等，则限制到其子域 $k(\mathfrak q)$ 也恒等。反之，取 $\bar\sigma\in I_M$，由刚刚证明的分解群满射，存在 $\sigma\in D_L$ 使 $\pi(\sigma)=\bar\sigma$。于是 $\sigma$ 在 $k(\mathfrak P)$ 上诱导的自同构固定 $k(\mathfrak q)$，属于
$$
 \operatorname{Gal}(k(\mathfrak P)/k(\mathfrak q)).
$$
将 65.2 的剩余自同构提升定理应用于 Galois 扩张 $L/M$，可选 $h\in D_{L/M}=H\cap D_L$，使 $h$ 在 $k(\mathfrak P)$ 上诱导上述自同构的逆。于是 $h\sigma$ 在整个 $k(\mathfrak P)$ 上恒等，属于 $I_L$，而其限制仍为 $\bar\sigma$，故 $\pi(I_L)=I_M$。证毕。

从同构定理立即得到
$$
 D_M\simeq D_L/(D_L\cap H),\qquad
 I_M\simeq I_L/(I_L\cap H).
 \tag{65.6}
$$
这里 $M/K$ 为 Galois 是重要的：它使 $H$ 正规且限制映射确有全体 Galois 群作为商。若中间域不正规，则不能无条件以整个 $G/H$ 当作群使用。

## 65.4 将原域的分歧数据传给子域

仍用上述记号。由 (65.2)、(65.4) 与 (65.6)，$M/K$ 的分歧指数、剩余域次数以及素理想数分别为
$$
 \boxed{\begin{aligned}
 e_M&=\frac{|I_L|}{|I_L\cap H|},\\
 f_M&=\frac{|D_LH|}{|I_LH|},\\
 g_M&=\frac{|G|}{|D_LH|}.
 \end{aligned}}
 \tag{65.7}
$$
例如 $|D_M|=|D_LH|/|H|$，$|I_M|=|I_LH|/|H|$，因为 $D_M,I_M$ 正是商群中的像；故 $f_M=|D_M|/|I_M|$，而 $g_M=[G/H:D_M]$。这些公式直接给出 $e_M f_M g_M=|G|/|H|=[M:K]$。

例如假设 $G$ 是一个十二阶循环群，某素理想的分解群阶六、惯性群阶三。若 $H$ 是四阶子群，则 $|D_L\cap H|=\gcd(6,4)=2$、$|I_L\cap H|=\gcd(3,4)=1$（循环群中各阶子群唯一，可由生成元幂直接计算其交），所以 $|D_M|=3$、$|I_M|=3$，得到 $e_M=3,f_M=1,g_M=1$。若改取三阶子群 $H$，则 $\pi(I_L)$ 平凡而 $\pi(D_L)$ 阶为二，所以 $e_M=1,f_M=2,g_M=2$。这说明同一个上层素数可能在不同子域中呈现完全不同的分歧类型。

下一章将把这一通用塔公式应用于圆分域，因为其分解群和惯性群已由具体整数模群描述，所以任意圆分子域的分裂类型也就成为有限群中的精确商群计算。

## 习题

<div data-mb-exercise="ch65-ex01">

在第一节的传递性证明中，若 $y=\prod_{\sigma\in G}\sigma(x)$，解释为何 $y$ 必为底域整数，而不是仅仅为上层数域中的元素；并重述导致矛盾的两条模 $\mathfrak Q$ 同余。

</div>

<div data-mb-exercise="ch65-ex02">

在第二节的满射证明中，为什么选择非零的剩余域生成元是必要的？若 $a$ 在所有其他上方素理想模下都为零，说明如何由其 Galois 共轭的模值识别分解群元素。

</div>

<div data-mb-exercise="ch65-ex03">

某个有限 Galois 扩张次数为二十四，一个素理想具有分歧指数三与剩余次数二。求上方素理想数、分解群大小和惯性群大小，并说明商群的结构。

</div>

<div data-mb-exercise="ch65-ex04">

设 $G$ 为二十四阶循环群，某上方素理想的分解群阶十二、惯性群阶四。取正规子群 $H$ 为六阶子群，求固定域中的 $e_M,f_M,g_M$。

</div>

<div data-mb-exercise="ch65-ex05">

在一个 Galois 塔中，证明若 $L/K$ 在给定素理想处不分歧，则任意 Galois 子扩张 $M/K$ 在对应素理想处也不分歧。并解释若 $L/K$ 在该处完全分裂，子扩张也完全分裂。

</div>
