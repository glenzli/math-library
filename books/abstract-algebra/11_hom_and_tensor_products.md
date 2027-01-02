# 第十一章　Hom 与张量积

张量积用于将双变量的平衡映射转化为单变量的同态。其构造以自由阿贝尔群为基础，取关于加法及标量平衡关系的商。本章从泛性质出发，建立张量积的基本同构、与 Hom 的伴随关系以及正合性。

## 11.1 平衡映射的泛性质

设 $R$ 为含幺环，$M$ 为右 $R$-模，$N$ 为左 $R$-模，$A$ 为阿贝尔群。映射 $b:M\times N\to A$ 称为 $R$-平衡映射，若对两个变量分别保持加法且满足 $b(mr,n)=b(m,rn)$ 对任意 $m\in M,n\in N,r\in R$ 成立。令 $F=\mathbb Z^{(M\times N)}$ 为以有序对为生成元的自由阿贝尔群，在下式所示关系元素中，$(m,n)$ 表示该有序对对应的自由生成元。对所有这样的元素生成的子群取商：
$$
(m+m',n)-(m,n)-(m',n),\qquad
(m,n+n')-(m,n)-(m,n'),\qquad
(mr,n)-(m,rn).
$$
所得阿贝尔群记为 $M\otimes_R N$，配对生成元的像记作 $m\otimes n$，称为纯张量。定义关系保证 $(m,n)\mapsto m\otimes n$ 对两个变量分别可加且 $R$-平衡。给定任意平衡映射 $b:M\times N\to A$，先由自由阿贝尔群的泛性质延拓成群同态；它在全部列出的关系生成元上为零，故唯一经商分解为群同态 $u:M\otimes_R N\to A$，满足 $u(m\otimes n)=b(m,n)$。反之任一这样的群同态与纯张量映射复合便给出平衡映射。这两个构造互逆，称为张量积的泛性质。任意两个具有此泛性质的群及其配对之间存在保持配对的唯一同构：分别由泛性质得到两个方向的同态，其复合保持全部配对，故由唯一性等于恒等映射。

对一般环，若 $g:M\to M'$ 为右模同态、$h:N\to N'$ 为左模同态，则配对 $(m,n)\mapsto g(m)\otimes h(n)$ 为平衡映射，因而诱导群同态 $g\otimes h:M\otimes_R N\to M'\otimes_R N'$。它保持恒等及复合，这些等式只需在纯张量上验证，因为纯张量生成整个群。若 $R$ 交换，将左模 $M$ 视为右模，并定义 $r(m\otimes n)=(rm)\otimes n=m\otimes(rn)$：固定 $r$，映射 $(m,n)\mapsto (rm)\otimes n$ 分别可加，且由 $R$ 交换知 $(r(ms))\otimes n=((rm)s)\otimes n=(rm)\otimes sn$，故平衡并诱导群自同态。标量作用的模公理在纯张量上直接成立，因而定义左 $R$-模结构。此时 $g\otimes h$ 为 $R$-线性，且张量配对对两个变量分别 $R$-线性。对任意到 $R$-模 $A$ 的双线性映射，诱导的群同态在纯张量上保持标量，故为 $R$-线性同态，得到交换环上的双线性泛性质。

对一般环，平衡映射 $(r,n)\mapsto rn$ 给出 $R\otimes_R N\cong N$（底阿贝尔群同构），逆为 $n\mapsto1\otimes n$，因为 $r\otimes n=1\otimes rn$；同理 $M\otimes_R R\cong M$，逆为 $m\mapsto m\otimes1$。若 $R$ 交换，则有结合自然同构 $(M\otimes_R N)\otimes_R P\cong M\otimes_R(N\otimes_R P)$。具体地，固定 $p\in P$，双线性映射 $(m,n)\mapsto m\otimes(n\otimes p)$ 诱导从 $M\otimes_R N$ 到右侧的线性映射。这些映射关于 $p$ 亦线性（在纯张量处验证即可），故再应用泛性质得到由 $(m\otimes n)\otimes p\mapsto m\otimes(n\otimes p)$ 确定的线性同态；对称构造给出逆映射。三元纯张量生成两端，故复合为恒等。对任意环及右模族，$(\bigoplus_i M_i)\otimes_R N\to\bigoplus_i(M_i\otimes_R N)$ 由平衡映射 $((m_i),n)\mapsto(m_i\otimes n)_i$ 诱导，因 $m_i$ 具有有限支撑，故良定义。反向由各包含映射诱导的张量同态，再利用直和泛性质构成。两复合在各纯张量上为恒等，故为自然同构。

## 11.2 张量–Hom 伴随

在交换环上，双线性映射 $(m,n)\mapsto n\otimes m$ 诱导对称自然同构 $M\otimes_R N\to N\otimes_R M$，逆为再次交换因子。一般环情形，令 $R^{\mathrm{op}}$ 为反环，其底加法群与 $R$ 相同而乘法顺序相反。将右 $R$-模视为左 $R^{\mathrm{op}}$-模（定义 $r^{\mathrm{op}}m=mr$），将左 $R$-模视为右 $R^{\mathrm{op}}$-模（定义 $nr^{\mathrm{op}}=rn$）。交换配对 $(m,n)\mapsto n\otimes m$ 对两个变量分别可加且 $R$-平衡，因为 $n\otimes mr=n\otimes r^{\mathrm{op}}m=nr^{\mathrm{op}}\otimes m=rn\otimes m$。故诱导群同态 $M\otimes_R N\to N\otimes_{R^{\mathrm{op}}}M$；按反环同样构造逆，纯张量上的两复合为恒等。因此也是自然群同构，结合右模族的直和公式得到张量积对左模族直和亦相容。当 $R$ 交换时上述各同构均为 $R$-线性。

对阿贝尔群 $A$，令 $\operatorname{Hom}_{\mathbb Z}(M,A)$ 为加法群同态群，定义左 $R$-作用 $(r\varphi)(m)=\varphi(mr)$。两加法分配律由 $\varphi$ 可加及逐点加法得到；结合律为 $(r(s\varphi))(m)=(s\varphi)(mr)=\varphi((mr)s)=\varphi(m(rs))=((rs)\varphi)(m)$，单位元作用恒等。故这是左 $R$-模。任意群同态 $u:M\otimes_R N\to A$ 诱导左 $R$-模同态
$$
N\to\operatorname{Hom}_{\mathbb Z}(M,A),\qquad n\mapsto(m\mapsto u(m\otimes n)).
$$
由纯张量配对的可加性知该映射在 $n,m$ 上分别可加；其左线性来自 $u(m\otimes rn)=u(mr\otimes n)$，右式恰为 $r$ 作用于对应 Hom 元素后在 $m$ 处的值。反之，给定左模同态 $v:N\to\operatorname{Hom}_{\mathbb Z}(M,A)$，令 $b(m,n)=v(n)(m)$，则分别可加且 $b(mr,n)=v(n)(mr)=(rv(n))(m)=v(rn)(m)=b(m,rn)$，故由泛性质诱导唯一群同态 $u:M\otimes_R N\to A$。两构造互逆且保持加法，并与模同态及群同态的前后复合相容，给出自然阿贝尔群同构 $\operatorname{Hom}_{\mathbb Z}(M\otimes_R N,A)\cong\operatorname{Hom}_R(N,\operatorname{Hom}_{\mathbb Z}(M,A))$。若 $R$ 交换且 $M,N,A$ 均为左模，采用双线性张量泛性质，并令 $\operatorname{Hom}_R(M,A)$ 的标量逐点作用，则相同构造给出自然 $R$-模同构 $\operatorname{Hom}_R(M\otimes_R N,A)\cong\operatorname{Hom}_R(N,\operatorname{Hom}_R(M,A))$。

## 11.3 张量积的右正合性及商模

设 $N'\xrightarrow{a}N\xrightarrow{b}N''\to0$ 是左模的正合列。则
$$
M\otimes_R N'\xrightarrow{1\otimes a}M\otimes_R N\xrightarrow{1\otimes b}M\otimes_R N''\to0
$$
这列阿贝尔群同态正合。因 $b$ 满射，任意纯张量 $m\otimes n''$ 均可通过选择 $n$ 使 $b(n)=n''$ 提升，故末同态 $1\otimes b$ 满射。由于 $ba=0$，前一个同态的像包含于末同态的核。令 $Q=(M\otimes_R N)/\operatorname{im}(1\otimes a)$，则映射 $(m,[n])\mapsto[m\otimes n]\in Q$ 良定义，其中 $[n]\in N/\operatorname{im}a$：若两代表元之差为 $a(w)$（$w\in N'$），则两值之差为 $(1\otimes a)(m\otimes w)$，故在商中相等。该映射分别可加且平衡，故由张量泛性质和 $N/\operatorname{im}a\cong N''$ 诱导 $M\otimes_R N''\to Q$。末同态亦诱导 $Q\to M\otimes_R N''$，两复合分别在纯张量和纯张量的剩余类上为恒等，故为互逆同构。这说明 $\ker(1\otimes b)=\operatorname{im}(1\otimes a)$，即所需右正合性。反环的交换同构给出对右模变量同样的右正合性。

例如，对正整数 $m,n$，由呈示 $\mathbb Z\xrightarrow{\times m}\mathbb Z\to\mathbb Z/m\to0$，
$$
(\mathbb Z/n)\otimes_{\mathbb Z}(\mathbb Z/m)
\cong (\mathbb Z/n)/m(\mathbb Z/n)
\cong \mathbb Z/\gcd(m,n).
$$
最后一步因为原整数商中，所取商的关系由 $n$ 与 $m$ 生成，恰为 $\gcd(m,n)$ 的倍数。另一方面，单射 $\mathbb Z\xrightarrow{\times n}\mathbb Z$ 张量 $\mathbb Z/n$ 后变为零映射，当 $n>1$ 时不再单射。下一章研究哪些系数模保持张量下的单射性。

设 $R$ 交换、$I\subseteq R$ 为理想、$N$ 为 $R$-模。令 $IN$ 表示由 $ax$（$a\in I,x\in N$）生成的子模（即有限和的集合）。映射 $([r],x)\mapsto[rx]\in N/IN$ 对第一变量良定义，因为代表元之差属于 $I$；它双线性，故诱导线性同态 $(R/I)\otimes_R N\to N/IN$。反向映射 $x\mapsto[1]\otimes x$ 对每个 $ax$ 均为零，因为 $[1]\otimes ax=[a]\otimes x=0$，因而在 $IN$ 上为零并经商模唯一分解。两复合在纯张量以及任意剩余类上为恒等，故为自然 $R$-模同构 $(R/I)\otimes_R N\cong N/IN$。特别地，若 $J$ 亦为理想，
$$
(R/I)\otimes_R(R/J)\cong R/(I+J),
$$
因为 $I(R/J)$ 是 $I+J$ 在 $R/J$ 中的像。另一方面，对 $f:R/I\to N$，令 $x=f([1])$。线性性要求 $ax=0$ 对一切 $a\in I$，任意满足此条件的 $x$ 都给出良定义映射 $[r]\mapsto rx$。因此
$$
\operatorname{Hom}_R(R/I,N)\cong \{x\in N:Ix=0\}.
$$
例如对 $I=(2)$、$N=\mathbb Z$，前者给出张量积 $\mathbb Z/2$，后者给出 Hom 群为零群。这分别对应对倍数子模取商及求由给定理想零化的元素。

给定左 $R$-模的短正合列 $0\to A\xrightarrow{i}B\xrightarrow{p}C\to0$ 和左 $R$-模 $T$。协变函子 $\operatorname{Hom}_R(T,-)$ 给出阿贝尔群列 $0\to\operatorname{Hom}_R(T,A)\xrightarrow{i\circ-}\operatorname{Hom}_R(T,B)\xrightarrow{p\circ-}\operatorname{Hom}_R(T,C)$，在第一及第二个 Hom 项正合（不要求末映射满射）。由于 $i$ 单射，$i\circ f=0$ 蕴含 $f=0$；若 $pf=0$，则 $f$ 的像属于 $\ker p=i(A)$，而 $i:A\to i(A)$ 为同构，故 $f$ 唯一经 $i$ 分解。反变函子 $\operatorname{Hom}_R(-,T)$ 则给出 $0\to\operatorname{Hom}_R(C,T)\xrightarrow{-\circ p}\operatorname{Hom}_R(B,T)\xrightarrow{-\circ i}\operatorname{Hom}_R(A,T)$，也在第一及第二个 Hom 项正合：$p$ 满射蕴含前同态单射；若 $fi=0$，由商模泛性质及 $C\cong B/i(A)$，同态 $f:B\to T$ 唯一经 $p$ 分解。两列反向包含皆由 $pi=0$ 得到。末箭头满射性分别等价于针对给定短正合列的提升及延拓性质。一般非交换环时这些结论为阿贝尔群的正合性；交换环时还为 $R$-模的正合性。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="tensor-quotient-ideal">

**练习 11.1.** 设 $R$ 交换、$I$ 是理想、$N$ 是 $R$-模。证明 $(R/I)\otimes_R N\cong N/IN$。

</div>

<div data-mb-exercise="tensor-integer-computation">

**练习 11.2.** 计算 $(\mathbb Z/12)\otimes(\mathbb Z/18)$ 及 $(\mathbb Z/4)\otimes(\mathbb Z/9)$。

</div>

<div data-mb-exercise="tensor-torsion-rationals">

**练习 11.3.** 证明有限阶阿贝尔群 $A$ 与 $\mathbb Q$ 在 $\mathbb Z$ 上的张量为零。

</div>
