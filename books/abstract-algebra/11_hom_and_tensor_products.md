# 第十一章　Hom 与张量积

张量积用于将双变量的平衡映射转化为单变量的同态。其构造以自由阿贝尔群为基础，取关于加法及标量平衡关系的商。本章从泛性质出发，建立张量积的基本同构、与 Hom 的伴随关系以及正合性。

## 11.1 平衡映射的泛性质

设 $M$ 为右 $R$-模，$N$ 为左 $R$-模。映射 $b:M\times N\to A$（目标为阿贝尔群）称为平衡映射，如果对两个变量分别可加，且 $b(mr,n)=b(m,rn)$。在 $M\times N$ 上的自由阿贝尔群中，对下列元素生成的子群取商：
$$
(m+m',n)-(m,n)-(m',n),\qquad
(m,n+n')-(m,n)-(m,n'),\qquad
(mr,n)-(m,rn).
$$
所得群为 $M\otimes_R N$，有序对的等价类记为 $m\otimes n$。由定义中的关系可得自然的平衡映射。任何平衡映射在线性延拓后在上述关系生成元上为零，故唯一经此商分解为同态 $M\otimes_R N\to A$。任意两个有此性质的对象有唯一同构保持配对，分别用两端的泛性质可以构造两个方向的同态，其复合保持纯张量，故只能为恒等映射。

若 $R$ 交换且 $M,N$ 是左模，将 $M$ 视为右模。标量乘法规则 $r(m\otimes n)=(rm)\otimes n=m\otimes(rn)$ 与三类关系相容：前两类由加法相容性得到，第三类利用 $rs=sr$。所以它给出左 $R$-模结构。对模同态 $g,h$，映射 $(m,n)\mapsto g(m)\otimes h(n)$ 平衡，从而诱导 $g\otimes h$，保持恒等及复合可在纯张量上检验，纯张量生成整个张量积。

平衡映射 $(r,n)\mapsto rn$ 给出 $R\otimes_R N\cong N$，反向 $n\mapsto1\otimes n$，因为 $r\otimes n=1\otimes rn$。在交换环上，$(M\otimes N)\otimes P\cong M\otimes(N\otimes P)$，两个方向的同态均由 $(m,n,p)$ 的三线性关系分别两次应用泛性质构造，将 $(m\otimes n)\otimes p$ 与 $m\otimes(n\otimes p)$ 相对应。这些三元纯张量生成对应两端，故复合为恒等。张量积与直和相容。明确地说，$(\bigoplus_i M_i)\otimes_R N\to\bigoplus_i(M_i\otimes_R N)$ 由 $(m_i)\otimes n\mapsto(m_i\otimes n)_i$ 给出；反向利用各分量的包含映射诱导的张量同态再取有限和。纯张量上的复合恢复有限分解，因此上述映射互为同构。

## 11.2 张量–Hom 伴随

交换环上的张量具有对称性。$(m,n)\mapsto n\otimes m$ 对两变量线性，所以诱导 $M\otimes_R N\to N\otimes_R M$。施行两次交换，在纯张量上成为恒等映射。这给出自然同构。对一般环，记 $R^{\mathrm{op}}$ 为反转乘法次序所得的反环。右 $R$-模是左 $R^{\mathrm{op}}$-模，左 $R$-模是右 $R^{\mathrm{op}}$-模。相同的换位映射从 $M\otimes_R N$ 诱导到 $N\otimes_{R^{\mathrm{op}}}M$ 的同构，因为 $mr\otimes n=m\otimes rn$ 在交换后即为反环上的平衡关系。

对阿贝尔群 $A$，$\operatorname{Hom}_{\mathbb Z}(M,A)$ 配备左 $R$-作用 $(r\varphi)(m)=\varphi(mr)$。结合律由 $m(rs)=(mr)s$ 推出。一个群同态 $u:M\otimes_R N\to A$ 给出左 $R$-模同态
$$
N\to\operatorname{Hom}_{\mathbb Z}(M,A),\qquad n\mapsto(m\mapsto u(m\otimes n)).
$$
左线性由 $mr\otimes n=m\otimes rn$ 得到。反之，给出此模同态则通过求值构造平衡映射，由泛性质诱导 $u$。两者互逆并与同态的前后复合相容。在交换环的情形，采用 $R$-线性 Hom 并取 $A$ 为 $R$-模，得到 $\operatorname{Hom}_R(M\otimes_R N,A)\cong\operatorname{Hom}_R(N,\operatorname{Hom}_R(M,A))$；求值对两变量的线性对应于左侧的线性。

## 11.3 右正合性和例子

设 $N'\xrightarrow{a}N\xrightarrow{b}N''\to0$ 是左模的正合列。则
$$
M\otimes_R N'\xrightarrow{1\otimes a}M\otimes_R N\xrightarrow{1\otimes b}M\otimes_R N''\to0
$$
正合。因为 $b$ 满射，每个纯张量均有原像，最后一个非零同态为满射。将中间项对 $1\otimes a$ 的像取商，得到 $Q$。定义 $(m,[n])\mapsto[m\otimes n]\in Q$，其中 $[n]\in N/\operatorname{im}a$；代表元的更换仅增加属于 $1\otimes a$ 的像的项，所以良定义且平衡。它诱导 $M\otimes_R N''\to Q$。原来的最后一个非零同态也诱导 $Q\to M\otimes_R N''$；在纯张量上二者互逆，故核恰是前一个同态的像。

例如，对正整数 $m,n$，由呈示 $\mathbb Z\xrightarrow{\times m}\mathbb Z\to\mathbb Z/m\to0$，
$$
(\mathbb Z/n)\otimes_{\mathbb Z}(\mathbb Z/m)
\cong (\mathbb Z/n)/m(\mathbb Z/n)
\cong \mathbb Z/\gcd(m,n).
$$
最后一步因为原整数商中，所取商的关系由 $n$ 与 $m$ 生成，恰为 $\gcd(m,n)$ 的倍数。另一方面，单射 $\mathbb Z\xrightarrow{\times n}\mathbb Z$ 张量 $\mathbb Z/n$ 后变为零映射，当 $n>1$ 时不再单射。下一章研究哪些系数模保持张量下的单射性。

以下比较同一个商模上的张量和 Hom。设 $R$ 交换，$I\subseteq R$ 是理想。映射 $[r]\otimes x\mapsto [rx]$ 给出 $(R/I)\otimes_R N\cong N/IN$：更换代表元仅使乘积改变一个 $IN$ 中的元素，反向映射 $x\mapsto[1]\otimes x$ 在每个 $ax$（$a\in I$）上为零，因为 $[1]\otimes ax=[a]\otimes x=0$。纯张量上的复合与商上的复合都是恒等。特别地，
$$
(R/I)\otimes_R(R/J)\cong R/(I+J),
$$
因为 $I(R/J)$ 是 $I+J$ 在 $R/J$ 中的像。另一方面，对 $f:R/I\to N$，令 $x=f([1])$。线性性要求 $ax=0$ 对一切 $a\in I$，任意满足此条件的 $x$ 都给出良定义映射 $[r]\mapsto rx$。因此
$$
\operatorname{Hom}_R(R/I,N)\cong \{x\in N:Ix=0\}.
$$
例如对 $I=(2)$、$N=\mathbb Z$，前者给出张量积 $\mathbb Z/2$，后者给出 Hom 群为零群。这分别对应对倍数子模取商及求由给定理想零化的元素。

对短正合列 $0\to A\xrightarrow{i}B\xrightarrow{p}C\to0$，$\operatorname{Hom}_R(T,-)$ 给出 $0\to\operatorname{Hom}_R(T,A)\to\operatorname{Hom}_R(T,B)\to\operatorname{Hom}_R(T,C)$，在前两项正合。$i$ 单射蕴含第一个 Hom 同态单射；若 $p f=0$，则 $f$ 的像包含于 $i(A)$，因此唯一经 $A$ 分解。$\operatorname{Hom}_R(-,T)$ 则给出 $0\to\operatorname{Hom}_R(C,T)\to\operatorname{Hom}_R(B,T)\to\operatorname{Hom}_R(A,T)$，其中单射由 $p$ 满射给出，正合性由在 $i(A)$ 上为零的同态唯一经商模分解推出。两列末端同态的满射性分别等价于对给定短正合列的提升与延伸问题。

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
