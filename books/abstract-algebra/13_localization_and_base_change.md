# 第十三章　局部化与换底

有理数域从整数出发，允许除以每个非零整数。也可以只允许除以某一个素数的幂，或者允许除以所有不被它整除的整数。这两个选择保留的算术信息不同。对一般环和模，分式还要考虑被允许的分母可能消去非零元素；也正是这项检查，给出了局部化为什么能保持正合列的证明。

## 13.1 允许一批分母

以下 $R$ 为交换环，$S\subseteq R$ 含 $1$ 且对乘法封闭，$M$ 为 $R$-模。对 $(m,s),(n,t)\in M\times S$，规定它们等价当且仅当存在 $u\in S$ 使 $u(tm-sn)=0$。自反、对称直接成立。若 $u(tm-sn)=0$ 且 $v(rn-tw)=0$，把前一差乘 $r$、后一差乘 $s$ 再相加，得到 $uvt(rm-sw)=0$，所以有传递性。记类为 $m/s$，全体类为 $S^{-1}M$。特别地，$m/s=0$ 当且仅当某个 $u\in S$ 满足 $um=0$。如果 $0\in S$，全部元素归零。

加法取 $(m/s)+(n/t)=(tm+sn)/(st)$。若 $m/s=m'/s'$、$n/t=n'/t'$，将两个新分子交叉相乘，其差为
$$
tt'(s'm-sm')+ss'(t'n-tn').
$$
两份等价性的见证相乘便将它消去，因此加法良定义。令 $M=R$，同时定义 $(a/s)(b/t)=ab/(st)$；交叉相乘的差可拆成 $t'b(s'a-sa')+sa'(t'b-tb')$，故乘法良定义。同样的检查赋予 $S^{-1}M$ 以 $S^{-1}R$-模结构，定义 $(a/s)(m/t)=am/(st)$。各运算的公理由将有限个分式统一到共同分母、再用原环和模的公理得到。

## 13.2 局部化的泛性质与正合性

环同态 $R\to T$ 若把每个 $s\in S$ 都送到单位，唯一延伸到 $S^{-1}R$，公式为 $a/s\mapsto f(a)f(s)^{-1}$。良定义性来自等价式中的 $u$ 也映到单位，所以可以消去。此公式保加乘且分式由原环及分母的逆生成，故唯一。对 $T$-模 $N$ 的 $R$-线性映射 $g:M\to N$，同样可令 $g'(m/s)=f(s)^{-1}g(m)$，它给出唯一 $S^{-1}R$-线性延拓。

若 $A\xrightarrow{g}M\xrightarrow{h}N$ 在 $M$ 正合，则其局部化也在相应项正合。设 $h(m)/s=0$，则存在 $u\in S$ 使 $h(um)=0$，所以 $um=g(a)$ 对某个 $a\in A$ 成立。利用等式 $m/s=um/(us)$，得到所需来自像的分式。反向所有来自像的分式都被下一箭头消去。若局部化前最后一张箭头满射，分子逐一抬起即得局部化后的满射。将 $A=0$ 也纳入上述判据，得到局部化保持单射。故它保持短正合列。

平衡映射 $(a/s,m)\mapsto am/s$ 给出 $S^{-1}R\otimes_R M\cong S^{-1}M$。反向用 $m/s\mapsto(1/s)\otimes m$；若 $u(tm-sn)=0$，对应差等于 $(1/st)\otimes(tm-sn)=(1/(ust))\otimes u(tm-sn)=0$，所以良定义。两向在分式与纯张量上互逆。结合正合性，$S^{-1}R$ 是平坦的 $R$-模。

## 13.3 换底与素谱

对交换环同态 $\phi:R\to T$，$T\otimes_R M$ 是扩张标量所得的 $T$-模。给定 $T$-模 $N$，将其限制为 $R$-模的方法是令 $r$ 以 $\phi(r)$ 作用。$T$-线性映射 $T\otimes_R M\to N$ 用 $1\otimes m$ 求值给出 $R$-线性映射 $u:M\to N$；反向令 $t\otimes m\mapsto tu(m)$，平衡性来自 $u$ 的 $R$-线性。两个构造互逆，所以扩张标量左伴随于限制标量。复合换底也满足 $(U\otimes_T (T\otimes_R M))\cong U\otimes_R M$，由 $u\otimes(t\otimes m)\mapsto ut\otimes m$ 和 $u\otimes m\mapsto u\otimes(1\otimes m)$ 在各自平衡关系下互逆。

全体素理想组成集合 $\operatorname{Spec}R$。给定理想 $I$，令 $V(I)=\{\mathfrak p:I\subseteq\mathfrak p\}$，取这些集合为闭集。空集与全集分别由 $R$ 与零理想给出；任意交对应理想和，两项并对应理想积。后者由素性验证：若 $IJ\subseteq\mathfrak p$ 而 $I$ 有元 $a\notin\mathfrak p$，则每个 $b\in J$ 满足 $ab\in\mathfrak p$，故 $J\subseteq\mathfrak p$。记 $D(a)=\{\mathfrak p:a\notin\mathfrak p\}$，有 $D(a)\cap D(b)=D(ab)$，且 $V(I)$ 的补是所有 $a\in I$ 的 $D(a)$ 的并，所以这些 $D(a)$ 是开基。

$S^{-1}R$ 的素理想同 $R$ 中与 $S$ 不交的素理想一一对应。正向取原像，仍素且无法含映到单位的分母。反向对 $\mathfrak p\cap S=\varnothing$，取分子在 $\mathfrak p$ 的分式。等价关系保证这不依赖代表：若 $a/s=b/t$ 且 $a\in\mathfrak p$，则 $u(sb-ta)=0$，由 $us\notin\mathfrak p$ 得 $b\in\mathfrak p$。这些分式构成真素理想（分式乘积的分子相乘），往返由 $a/s=(a/1)(1/s)$ 恢复。取 $S=R\setminus\mathfrak p$ 时写 $R_{\mathfrak p}$，分子不在 $\mathfrak p$ 的元素都可逆，分子在 $\mathfrak p$ 的元素组成真理想，故该理想是唯一极大理想。

素理想的对应也与拓扑相容。环同态 $\phi:R\to T$ 给出 $\operatorname{Spec}T\to\operatorname{Spec}R$，$\mathfrak q\mapsto\phi^{-1}(\mathfrak q)$，基本开集 $D(a)$ 的原像是 $D(\phi(a))$，故此映射连续。对 $R\to R_f$，其中 $R_f$ 表示使 $f$ 可逆的局部化，像恰为 $D(f)$，而基本开集 $D(a/f^n)$ 对应于 $D(a)\cap D(f)$，因为分母在所有素理想外。因此 $\operatorname{Spec}R_f$ 与子空间 $D(f)$ 同胚。

## 13.4 用局部化检验正合

对 $R$-模 $M$，若在每个极大理想 $\mathfrak m$ 处均有 $M_{\mathfrak m}=0$，则 $M=0$。若 $x\in M$ 非零，其湮灭理想 $I=\{a:ax=0\}$ 为真，因而包含于某个极大理想 $\mathfrak m$。取分母集合 $R\setminus\mathfrak m$，其中没有元素能消去 $x$，所以 $x/1\ne0$，矛盾。反过来零模的局部化当然全为零。退化的零环只允许零模，结论也适用。

将这一判据分别应用到一个映射的核与余核可知，单射、满射和同构都可在各极大理想处检验。更一般地，若 $ba=0$，复形 $A\xrightarrow a B\xrightarrow b C$ 在 $B$ 处的同调为 $\ker b/\operatorname{im}a$。局部化的正合性把这个商送到局部复形的对应同调，因此全局正合等价于每个该局部复形正合。这是仿射模层能由茎核查正合性的一个代数模型。

算例 $R=k[x,y]/(xy)$ 说明原空间中的非零数据如何从部分局部化中消失。类 $y$ 非零，因为对 $x$ 再取商所得的 $k[y]$ 中它仍非零。但在 $R_x$ 中已令 $x$ 可逆，而 $xy=0$，所以 $y/1=0$。在极大理想 $(x,y)$ 处则不能消去它：任何不在该理想中的 $s$ 在 $k[y]$ 中的像常数项非零，因而 $s y$ 的像非零。所以同一个元素在开集 $D(x)$ 上为零，在包含坐标原点的局部数据里却能检出。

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
