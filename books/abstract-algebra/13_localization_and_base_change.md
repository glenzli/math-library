# 第十三章　局部化与换底

局部化通过使指定的一类元素可逆构造新的环及模。与整环的分式域不同，一般交换环有零因子，故分式的等价关系必须考虑分母集合对元素的零化作用。本章给出局部化的构造、泛性质与正合性，并研究换底及素谱上的局部性质。

## 13.1 允许一批分母

以下 $R$ 为交换环，$S\subseteq R$ 含 $1$ 且对乘法封闭，$M$ 为 $R$-模。对 $(m,s),(n,t)\in M\times S$，定义等价关系的条件为存在 $u\in S$ 使 $u(tm-sn)=0$。该关系显然具有自反性与对称性。若 $u(tm-sn)=0$ 且 $v(rn-tw)=0$，将前一差乘以 $r$、后一差乘以 $s$ 再相加，得到 $uvt(rm-sw)=0$，故具有传递性。将等价类记为 $m/s$，全体类为 $S^{-1}M$。特别地，$m/s=0$ 当且仅当某个 $u\in S$ 满足 $um=0$。如果 $0\in S$，所得局部化为零模。

加法定义为 $(m/s)+(n/t)=(tm+sn)/(st)$。若 $m/s=m'/s'$、$n/t=n'/t'$，对两种加法结果作交叉乘积，其差为
$$
tt'(s'm-sm')+ss'(t'n-tn').
$$
将原等价式中的两个分母集合元素相乘，可使此差为零，因此加法良定义。令 $M=R$，同时定义 $(a/s)(b/t)=ab/(st)$；交叉相乘的差可分解为 $t'b(s'a-sa')+sa'(t'b-tb')$，故乘法良定义。类似地验证 $S^{-1}M$ 具有 $S^{-1}R$-模结构，定义 $(a/s)(m/t)=am/(st)$。各运算律可通过将有限个分式通分后应用原环和模的公理得到。

## 13.2 局部化的泛性质与正合性

环同态 $R\to T$ 若把每个 $s\in S$ 均映至单位元，唯一延拓至 $S^{-1}R$，公式为 $a/s\mapsto f(a)f(s)^{-1}$。良定义性来自等价式中的 $u$ 的像亦为单位，故可消去该因子。此公式保持加法及乘法且分式由原环及分母的逆生成，故唯一。对 $T$-模 $N$ 的 $R$-线性映射 $g:M\to N$，类似地可定义 $g'(m/s)=f(s)^{-1}g(m)$，它给出唯一 $S^{-1}R$-线性延拓。

若 $A\xrightarrow{g}M\xrightarrow{h}N$ 在 $M$ 正合，则其局部化也在相应项正合。设 $h(m)/s=0$，则存在 $u\in S$ 使 $h(um)=0$，所以 $um=g(a)$ 对某个 $a\in A$ 成立。利用等式 $m/s=um/(us)$，得到所需来自像的分式。反向属于前一同态像的分式均被后一同态映为零。若局部化前最后一个同态满射，为分子选取原像即得局部化后的满射。在上述正合性中令 $A=0$，得到局部化保持单射。故它保持短正合列。

平衡映射 $(a/s,m)\mapsto am/s$ 给出 $S^{-1}R\otimes_R M\cong S^{-1}M$。反向映射为 $m/s\mapsto(1/s)\otimes m$；若 $u(tm-sn)=0$，两像之差等于 $(1/st)\otimes(tm-sn)=(1/(ust))\otimes u(tm-sn)=0$，所以良定义。两映射在分式及纯张量上互逆。结合正合性，$S^{-1}R$ 是平坦的 $R$-模。

## 13.3 换底与素谱

对交换环同态 $\phi:R\to T$，$T\otimes_R M$ 是扩张标量得到的 $T$-模。给定 $T$-模 $N$，限制标量得到 $R$-模，即令 $r$ 以 $\phi(r)$ 作用。$T$-线性映射 $T\otimes_R M\to N$ 在 $1\otimes m$ 上求值给出 $R$-线性映射 $u:M\to N$；反向定义 $t\otimes m\mapsto tu(m)$，平衡性来自 $u$ 的 $R$-线性。两个构造互逆，所以扩张标量左伴随于限制标量。连续两次换底也满足 $(U\otimes_T (T\otimes_R M))\cong U\otimes_R M$，由 $u\otimes(t\otimes m)\mapsto ut\otimes m$ 和 $u\otimes m\mapsto u\otimes(1\otimes m)$ 在各自平衡关系下互逆。

全体素理想所成集合记为 $\operatorname{Spec}R$。给定理想 $I$，令 $V(I)=\{\mathfrak p:I\subseteq\mathfrak p\}$，将此类集合规定为闭集。空集与全集分别由 $R$ 与零理想给出；任意交对应理想和，两个闭集的并对应理想积。后者由素性验证：若 $IJ\subseteq\mathfrak p$ 而 $I$ 存在元素 $a\notin\mathfrak p$，则每个 $b\in J$ 满足 $ab\in\mathfrak p$，故 $J\subseteq\mathfrak p$。记 $D(a)=\{\mathfrak p:a\notin\mathfrak p\}$，有 $D(a)\cap D(b)=D(ab)$，且 $V(I)$ 的补是所有 $a\in I$ 的 $D(a)$ 的并，所以这些 $D(a)$ 构成开集基。

$S^{-1}R$ 的素理想与 $R$ 中与 $S$ 不交的素理想一一对应。正向取原像，所得素理想不含任何映至单位元的分母。反向对 $\mathfrak p\cap S=\varnothing$，考虑分子属于 $\mathfrak p$ 的分式。等价关系保证该条件不依赖代表元：若 $a/s=b/t$ 且 $a\in\mathfrak p$，则 $u(sb-ta)=0$，由 $us\notin\mathfrak p$ 得 $b\in\mathfrak p$。这些分式构成素理想（分式乘积的分子相乘），两个对应映射的互逆性由 $a/s=(a/1)(1/s)$ 得出。取 $S=R\setminus\mathfrak p$ 时写 $R_{\mathfrak p}$，分子不在 $\mathfrak p$ 的元素均为单位，分子在 $\mathfrak p$ 的元素组成真理想，故该理想是唯一极大理想。

素理想的对应也与拓扑相容。环同态 $\phi:R\to T$ 诱导 $\operatorname{Spec}T\to\operatorname{Spec}R$，$\mathfrak q\mapsto\phi^{-1}(\mathfrak q)$，基本开集 $D(a)$ 的原像是 $D(\phi(a))$，故此映射连续。对 $R\to R_f$，其中 $R_f$ 表示使 $f$ 可逆的局部化，其像为 $D(f)$，而基本开集 $D(a/f^n)$ 对应于 $D(a)\cap D(f)$，因为分母不属于任何素理想。因此 $\operatorname{Spec}R_f$ 与子空间 $D(f)$ 同胚。

## 13.4 用局部化检验正合

对 $R$-模 $M$，若在每个极大理想 $\mathfrak m$ 处均有 $M_{\mathfrak m}=0$，则 $M=0$。若 $x\in M$ 非零，其湮灭理想 $I=\{a:ax=0\}$ 为真理想，故包含于某个极大理想 $\mathfrak m$。取分母集合 $R\setminus\mathfrak m$，其中不存在使元素 $x$ 零化的分母，所以 $x/1\ne0$，矛盾。反之，零模的局部化均为零。零环情形下只允许零模，结论也适用。

将此判据分别应用于一个映射的核与余核可知，单射、满射和同构均可逐个极大理想检验。更一般地，若 $ba=0$，复形 $A\xrightarrow a B\xrightarrow b C$ 在 $B$ 处的同调为 $\ker b/\operatorname{im}a$。局部化的正合性将该商同构地映至局部复形的对应同调，因此全局正合等价于各局部复形正合。这是仿射模层可由各茎检验正合性的一个代数模型。

算例 $R=k[x,y]/(xy)$ 给出非零元素在某些局部化中为零的例子。类 $y$ 非零，因为对 $x$ 生成的理想取商，在所得 $k[y]$ 中它仍非零。但在 $R_x$ 中元素 $x$ 可逆，而 $xy=0$，所以 $y/1=0$。在极大理想 $(x,y)$ 处该元素则非零：任何不在该理想中的 $s$ 在 $k[y]$ 中的像常数项非零，因而 $s y$ 的像非零。所以同一个元素在开集 $D(x)$ 上为零，在原点的局部化中仍非零。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="localization-zero-examples">

**练习 13.1.** 计算 $\mathbb Q\otimes_{\mathbb Z}(\mathbb Z/n)$（$n\ge1$），并比较将 $\mathbb Z/6$ 局部化于 $S=\{1,2,4,\ldots\}$ 的结果。

</div>

<div data-mb-exercise="localization-local-int">

**练习 13.2.** 对素数 $p$，描述 $\mathbb Z_{(p)}$ 的元素、单位与唯一极大理想。

</div>

<div data-mb-exercise="localization-scalar-to-field">

**练习 13.3.** 设 $R=k[t]$，通过 $t\mapsto0$ 将标量扩张到 $k$。计算 $k\otimes_R R/(t^2)$ 与 $k\otimes_R R/(t-1)$。

</div>
