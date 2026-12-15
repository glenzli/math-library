# 第十一章　Hom 与张量积

有些运算接受两个参数，并且在固定一个参数时对另一个参数可加。例如整数模的乘法系数可以从一个参数移动到另一个参数。如果把这类两变量规则改写成一个线性映射，就能用模的商和正合列统一处理它。张量积的构造正是在自由阿贝尔群里把加法和移动系数所要求的等式全部加入。

## 11.1 平衡映射的泛性质

设 $M$ 为右 $R$-模，$N$ 为左 $R$-模。函数 $b:M\times N\to A$ 到阿贝尔群为平衡映射，如果对两个变量分别可加，且 $b(mr,n)=b(m,rn)$。在 $M\times N$ 上的自由阿贝尔群中，把以下元素生成的子群取商：
$$
(m+m',n)-(m,n)-(m',n),\qquad
(m,n+n')-(m,n)-(m,n'),\qquad
(mr,n)-(m,rn).
$$
所得群为 $M\otimes_R N$，配对的类写作 $m\otimes n$。按关系，它本身提供平衡映射。任何平衡映射在线性延拓后消去这些生成关系，故唯一经此商成为同态 $M\otimes_R N\to A$。任意两个有此性质的对象有唯一同构保持配对，因为分别用两组泛性质互相得到映射，复合保持配对便只能为恒等。

若 $R$ 交换且 $M,N$ 是通常的左模，将 $M$ 兼作右模。规则 $r(m\otimes n)=(rm)\otimes n=m\otimes(rn)$ 保持三类关系：前两类沿相加保持，第三类使用 $rs=sr$。所以它给出左 $R$-模结构。对模同态 $g,h$，配对 $(m,n)\mapsto g(m)\otimes h(n)$ 平衡，从而诱导 $g\otimes h$，恒等和复合可在纯张量上检验，纯张量生成整个群。

配对 $(r,n)\mapsto rn$ 给出 $R\otimes_R N\cong N$，反向 $n\mapsto1\otimes n$，因为 $r\otimes n=1\otimes rn$。交换环下，$(M\otimes N)\otimes P\cong M\otimes(N\otimes P)$，正反双向均从 $(m,n,p)$ 的三线性关系分两次应用泛性质，将 $(m\otimes n)\otimes p$ 与 $m\otimes(n\otimes p)$ 互换。这些三元纯张量生成两端，故复合为恒等。直和也可逐片做张量。明确地说，$(\bigoplus_i M_i)\otimes_R N\to\bigoplus_i(M_i\otimes_R N)$ 由 $(m_i)\otimes n\mapsto(m_i\otimes n)_i$ 给出；反向按每个包含映射做张量再取有限和。纯张量上的复合恢复有限分解，因此是同构。

## 11.2 张量–Hom 伴随

交换环上的张量还可以交换因子。$(m,n)\mapsto n\otimes m$ 对两变量线性，所以诱导 $M\otimes_R N\to N\otimes_R M$。再交换一次就在纯张量上恢复恒等。这给出自然同构。对一般环，记 $R^{\mathrm{op}}$ 为乘法次序反过来所得的反环。右 $R$-模是左 $R^{\mathrm{op}}$-模，左 $R$-模是右 $R^{\mathrm{op}}$-模。同一个换位公式从 $M\otimes_R N$ 给出到 $N\otimes_{R^{\mathrm{op}}}M$ 的同构，因为 $mr\otimes n=m\otimes rn$ 在换位后正是反环上的平衡关系。

对阿贝尔群 $A$，$\operatorname{Hom}_{\mathbb Z}(M,A)$ 带有左 $R$-作用 $(r\varphi)(m)=\varphi(mr)$。结合律由 $m(rs)=(mr)s$ 得到。一个群同态 $u:M\otimes_R N\to A$ 给出左 $R$-模同态
$$
N\to\operatorname{Hom}_{\mathbb Z}(M,A),\qquad n\mapsto(m\mapsto u(m\otimes n)).
$$
左线性恰来自 $mr\otimes n=m\otimes rn$。反之，给出此模同态便可通过求值获得平衡映射，由泛性质产生 $u$。两者互逆并与同态的前后复合相容。在交换环的情形，使用 $R$-线性 Hom 并让 $A$ 是 $R$-模，得到常见的 $\operatorname{Hom}_R(M\otimes_R N,A)\cong\operatorname{Hom}_R(N,\operatorname{Hom}_R(M,A))$；求值对两变量的线性正对应左侧的线性。

## 11.3 右正合性和例子

设 $N'\xrightarrow{a}N\xrightarrow{b}N''\to0$ 是正合的左模列。则
$$
M\otimes_R N'\xrightarrow{1\otimes a}M\otimes_R N\xrightarrow{1\otimes b}M\otimes_R N''\to0
$$
正合。因为 $b$ 满射，纯张量可逐个抬起，末映射满射。将中间项除去 $1\otimes a$ 的像，得到商 $Q$。定义 $(m,[n])\mapsto[m\otimes n]\in Q$，其中 $[n]\in N/\operatorname{im}a$；更换代表元只增加来自 $1\otimes a$ 的项，所以良定义且平衡。它诱导 $M\otimes_R N''\to Q$。原末映射也诱导 $Q\to M\otimes_R N''$；在纯张量上二者互逆，故核恰是前像。

例如，对正整数 $m,n$，由呈示 $\mathbb Z\xrightarrow{\times m}\mathbb Z\to\mathbb Z/m\to0$，
$$
(\mathbb Z/n)\otimes_{\mathbb Z}(\mathbb Z/m)
\cong (\mathbb Z/n)/m(\mathbb Z/n)
\cong \mathbb Z/\gcd(m,n).
$$
最后一步因为原整数商中，被杀掉的关系由 $n$ 与 $m$ 生成，正好是 $\gcd(m,n)$ 的倍数。另一方面，单射 $\mathbb Z\xrightarrow{\times n}\mathbb Z$ 张量 $\mathbb Z/n$ 后变成零映射，当 $n>1$ 时不再单射。下一章研究哪些系数模能保住这样的单射。

再比较同一个商模上的张量和 Hom。设 $R$ 交换，$I\subseteq R$ 是理想。映射 $[r]\otimes x\mapsto [rx]$ 给出 $(R/I)\otimes_R N\cong N/IN$：更换代表只增加 $IN$ 中的元素，而反向 $x\mapsto[1]\otimes x$ 消去每个 $ax$（$a\in I$），因为 $[1]\otimes ax=[a]\otimes x=0$。纯张量上的复合与商上的复合都是恒等。特别地，
$$
(R/I)\otimes_R(R/J)\cong R/(I+J),
$$
因为 $I(R/J)$ 由 $I+J$ 在 $R/J$ 中的像组成。另一方面，对 $f:R/I\to N$，令 $x=f([1])$。线性性要求 $ax=0$ 对一切 $a\in I$，而任意满足这条条件的 $x$ 都给出良定义映射 $[r]\mapsto rx$。因此
$$
\operatorname{Hom}_R(R/I,N)\cong \{x\in N:Ix=0\}.
$$
例如对 $I=(2)$、$N=\mathbb Z$，前一个计算给张量的 $\mathbb Z/2$，后一个计算给 Hom 的零群。这分别是除去倍数关系与寻找被倍数消去的元素。

对短正合列 $0\to A\xrightarrow{i}B\xrightarrow{p}C\to0$，$\operatorname{Hom}_R(T,-)$ 给出 $0\to\operatorname{Hom}_R(T,A)\to\operatorname{Hom}_R(T,B)\to\operatorname{Hom}_R(T,C)$，在前两项正合。$i$ 单射使第一个 Hom 箭头单射；若 $p f=0$，则 $f$ 的像落在 $i(A)$，因此唯一从 $A$ 分解。$\operatorname{Hom}_R(-,T)$ 则给出 $0\to\operatorname{Hom}_R(C,T)\to\operatorname{Hom}_R(B,T)\to\operatorname{Hom}_R(A,T)$，其中单射由 $p$ 满射给出，正合性由消去 $i(A)$ 的映射唯一穿过商给出。两列最右箭头的满射性分别等价于对给定短正合列的提升与延伸问题。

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
