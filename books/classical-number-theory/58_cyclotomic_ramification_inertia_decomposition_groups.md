# 第五十八章　圆分域中的分歧与惯性：把单位根的素数幂部分分离出来

上一章给出不整除 $n$ 的素数在圆分域中的分解：每个素理想的剩余次数由有限域 Frobenius 轨道决定。如果素数整除 $n$，单位根序列在模该素数时会丢失其素数幂阶数，这正是分歧产生的机制。本章从整数环的互素判别式张量结构出发，将素数幂部分的全分歧与互素部分的非分歧分解组合起来，给出任意素数的分歧指数、剩余次数、分解群和惯性群，而不把这些整数环结论当作形式上的域次数推测。

## 58.1 统一记号与素数幂部分的全分歧

取任意有理素数 $p$，将 $n$ 唯一写作
$$
 n=p^r m,\qquad r\ge0,\quad p\nmid m .
$$
设 $A_k=\mathcal O_{K_k}=\mathbb Z[\zeta_k]$（特别规定 $K_1=\mathbb Q$，$A_1=\mathbb Z$）。当 $r\ge1$ 时，记
$$
 e=\varphi(p^r)=p^{r-1}(p-1),\qquad
 \pi=\zeta_{p^r}-1 .
$$
首先要证明 $p$ 与 $\pi^e$ 在全局整数环中相差一个单位，而不仅是局部单位。

由[第五十五章](55_prime_power_cyclotomic_integer_rings_and_discriminants.md)，$\pi$ 满足平移后的 Eisenstein 多项式
$$
 \pi^e=-p u,\qquad
 u=b_0+b_1\pi+\cdots+b_{e-1}\pi^{e-1},\qquad b_0=1 .
$$
同时 $\pi$ 的绝对范数为 $p$，因为其首一最小多项式的常数项为 $p$。对关系取域范数的绝对值，得到 $p^e=p^e|\operatorname{Norm}(u)|$，从而 $|\operatorname{Norm}(u)|=1$。一个代数整数的范数为正负一时必是全局整数环单位：乘以该元素在整基上的矩阵是行列式为正负一的整数矩阵，逆矩阵也是整数矩阵，作用到单位元素便给出该元素在整数环中的逆。

因此
$$
 p A_{p^r}=(\pi)^e,\qquad
 A_{p^r}/(\pi)\simeq\mathbb F_p .
 \tag{58.1}
$$
后一商环等式直接来自
$A_{p^r}=\mathbb Z[T]/(\Phi_{p^r}(T))$，再模掉 $T-1$ 得 $\mathbb Z/(\Phi_{p^r}(1))=\mathbb Z/p\mathbb Z$。所以这里 $(\pi)$ 为唯一位于 $p$ 上方的素理想，剩余次数为一。这是真正的全分歧（包括平凡次数一的情形）。

## 58.2 合成域中的素理想分解

对 $m>1$，置 $f=\operatorname{ord}_m(p)$，$g=\varphi(m)/f$。当 $m=1$ 时，约定 $f=g=1$。若 $r=0$，置 $e=1$，并将以下出现的 $\pi$ 解释为 $p$；若 $r\ge1$，则仍使用 (58.1) 的 $\pi$ 与 $e$。

上章的不分歧分解说明在 $A_m$ 中
$$
 p A_m=\mathfrak q_1\cdots\mathfrak q_g,\qquad
 A_m/\mathfrak q_i\simeq\mathbb F_{p^f}.
 \tag{58.2}
$$
当 $m=1$ 时即是整数环中 $p\mathbb Z$ 的平凡分解。

**定理。** 设 $n=p^r m$ 如上，定义 $e,f,g$ 也如上。则在 $A_n$ 中存在恰好 $g$ 个不同的位于 $p$ 上方的素理想 $\mathfrak P_i$，且
$$
 \boxed{p A_n=\prod_{i=1}^g\mathfrak P_i^e,\qquad
      A_n/\mathfrak P_i\simeq\mathbb F_{p^f},\qquad
      efg=\varphi(n).}
 \tag{58.3}
$$

**证明。** $r=0$ 时这已经由[第五十七章](57_cyclotomic_prime_decomposition_frobenius_orbits.md)证明，以下只需处理 $r\ge1$。由互素判别式整基公式，
$$
 A_n=A_{p^r}A_m\simeq A_{p^r}\otimes_{\mathbb Z} A_m.
 \tag{58.4}
$$
这里同构由 $a\otimes b\mapsto ab$ 给出：两域整基的乘积确实是 $A_n$ 的整基，因此具体的张量映射是双射，而不只是抽象的一般结论。由此以及 $A_{p^r}/(\pi)\simeq\mathbb F_p$，可知
$$
 A_n/(\pi)\simeq
 (A_{p^r}/(\pi))\otimes_{\mathbb Z} A_m
 \simeq A_m/pA_m .
 \tag{58.5}
$$
第一步可用 $A_m$ 的任意整数基检验：每个分量的 $A_{p^r}$ 系数分别模掉 $(\pi)$，便正好得到商环中的元素，各分量乘法仍由原来的整系数乘法表决定。再由 (58.2) 和中国剩余定理，右边同构于 $g$ 个 $\mathbb F_{p^f}$ 的直积。

令 $\mathfrak P_i$ 为各坐标投影核在 $A_n$ 下的原像，它们是互不相同的极大理想，商域为 $\mathbb F_{p^f}$。这些理想的交为 $(\pi)$，又两两互素，所以 $\prod_i\mathfrak P_i=(\pi)$。由 (58.1)，$p A_n=(\pi)^e$，因此
$$
 p A_n=(\mathfrak P_1\cdots\mathfrak P_g)^e
      =\mathfrak P_1^e\cdots\mathfrak P_g^e .
$$
任何位于 $p$ 上方的素理想都含有 $\pi$，因为 $p$ 与 $\pi^e$ 相差一个单位；由 (58.5) 的乘积域结构，它必是这些坐标投影的核之一。最后 $e\cdot fg=\varphi(p^r)\varphi(m)=\varphi(n)$；当 $r=0$ 时同样成立。证毕。

可以将这些素理想更具体地写为
$$
 \mathfrak P_i=(\pi,\widetilde g_i(\zeta_m)),
 \tag{58.6}
$$
其中 $m>1$ 时 $g_i$ 是 $\overline{\Phi_m}$ 在 $\mathbb F_p[T]$ 中的不可约因子，$\widetilde g_i$ 是整数提升。$m=1$ 时直接取 $\mathfrak P_1=(\pi)$。这组公式也显示出剩余域中 $\zeta_{p^r}$ 的像变为一，而 $\zeta_m$ 的像保持确切的阶 $m$。

注意 $p\mid n$ 并不永远意味着非平凡分歧：若 $p=2,r=1$，则 $e=1$，事实上 $m$ 为奇数时 $K_{2m}=K_m$。这也可从 $\zeta_2=-1\in\mathbb Q$ 和合成域公式直接看出。

## 58.3 分解群与惯性群的具体描述

圆分域的 Galois 群通过中国剩余定理分解为
$$
 G_n=\operatorname{Gal}(K_n/\mathbb Q)
 \simeq (\mathbb Z/p^r\mathbb Z)^\times
 \times(\mathbb Z/m\mathbb Z)^\times .
 \tag{58.7}
$$
其中次数一的部分规定单位群为平凡群。分别用 $(a,b)$ 表示在 $\zeta_{p^r}$、$\zeta_m$ 上的幂指数：自同构将它们送到 $\zeta_{p^r}^a,\zeta_m^b$。

固定一个位于 $p$ 上方的素理想 $\mathfrak P$。定义其分解群与惯性群为
$$
 \begin{aligned}
 D(\mathfrak P)&=\{\sigma\in G_n:\sigma(\mathfrak P)=\mathfrak P\},\\
 I(\mathfrak P)&=\{\sigma\in D(\mathfrak P):
       \sigma(x)\equiv x\pmod{\mathfrak P}\ \text{对所有 }x\in A_n\}.
 \end{aligned}
$$
第一群只要求保留该素理想的位置；第二群还要求剩余域中全部元素不动。

**定理。** 在上述分解 (58.7) 下，
$$
 \boxed{
 \begin{aligned}
 D(\mathfrak P)&=(\mathbb Z/p^r\mathbb Z)^\times
                     \times\langle p\bmod m\rangle,\\
 I(\mathfrak P)&=(\mathbb Z/p^r\mathbb Z)^\times\times\{1\},\\
 D(\mathfrak P)/I(\mathfrak P)&\simeq
                 \operatorname{Gal}(\mathbb F_{p^f}/\mathbb F_p).
 \end{aligned}}
 \tag{58.8}
$$
特别 $|D|=ef$、$|I|=e$；不同 $\mathfrak P$ 得到的这些子群完全相同。

**证明。** 在代数闭包 $\overline{\mathbb F}_p$ 中选取一个评价映射 $A_n\to\overline{\mathbb F}_p$，将 $\zeta_{p^r}$（若存在）送到一，将 $\zeta_m$ 送到某个本原 $m$ 次单位根 $\alpha$，并使该映射的核为选定的 $\mathfrak P$。这种映射由 (58.5) 的一个域坐标再嵌入代数闭包给出；其像恰是 $\mathbb F_p(\alpha)=\mathbb F_{p^f}$。当 $m=1$ 时令 $\alpha=1$。

将评价映射与自同构 $(a,b)$ 复合，相当于将上述根一、$\alpha$ 分别替换成一的 $a$ 次幂和 $\alpha^b$。一的幂仍为一，所以素数幂因子的全部自同构都不改变该映射。在互素部分，两个评价映射的核相同，当且仅当 $\alpha$ 与 $\alpha^b$ 具有相同的 $\mathbb F_p$ 最小多项式：由 (58.5)，该核正是模多项式最小因子给出的理想。上章已证明，其所有根正是 $\alpha^{p^j}$。故核不变当且仅当
$$
 \alpha^b=\alpha^{p^j}\text{ 对某个 }j
 \quad\Longleftrightarrow\quad b\in\langle p\bmod m\rangle .
$$
复合映射的核是 $\sigma^{-1}(\mathfrak P)$，它等于 $\mathfrak P$ 等价于 $\sigma(\mathfrak P)=\mathfrak P$，这给出分解群描述。

对于分解群中的 $(a,b)$，剩余域诱导映射将生成元 $\alpha$ 送到 $\alpha^b$。它为恒等映射当且仅当 $\alpha^b=\alpha$，即 $b=1\bmod m$，而对 $a$ 无任何额外限制。这正给出惯性群。剩余域由 $\alpha$ 生成，其 $f$ 个 Frobenius 幂已经是 $f$ 个不同的 $\mathbb F_p$ 自同构；由于一个次数 $f$ 的最小多项式至多有 $f$ 个根，此即全部自同构。因此分解群对剩余域的作用满射到这循环群，核恰是惯性群，从而得到商群同构。证毕。

当 $p\nmid n$ 时，$r=0$，惯性群平凡，分解群即 $\langle p\bmod n\rangle$。当 $m=1$ 时，剩余域就是 $\mathbb F_p$，分解群与惯性群都是整个 Galois 群。一般情形恰是这两种机制的直积。

## 58.4 例子：同一圆分域上不同素数的角色

考察 $K_{60}$，次数 $\varphi(60)=16$。

- 对 $p=2$，写 $60=2^2\cdot15$，$e=\varphi(4)=2$。二模十五的阶为四，故 $f=4$、$g=\varphi(15)/4=2$；两个素理想各以指数二出现，剩余域有十六个元素。分解群大小八，惯性群大小二。
- 对 $p=3$，写 $60=3\cdot20$，$e=2$。三模二十的阶为四，故 $f=4$、$g=2$；剩余域有八十一个元素。
- 对 $p=5$，写 $60=5\cdot12$，$e=4$。五模十二的阶为二，故 $f=2$、$g=2$；剩余域有二十五个元素。
- 对 $p=7$，素数与六十互素，$7^2\equiv49$、$7^4\equiv1\pmod{60}$ 且平方不等于一，所以 $e=1,f=4,g=4$；没有分歧，四个剩余域各有 $7^4$ 个元素。

因此在同一圆分域中，素数的分解类型完全由其是否属于阶数的素数幂部分，以及其在剩余互素部分的乘法阶所决定。这也与第五十六章的圆分判别式公式相协调：当 $r\ge1$ 时，$p$ 在判别式中的指数为 $\varphi(n)(r-1/(p-1))$，仅在 $p=2,r=1$ 时为零；$r=0$ 时本来没有该素因子。可见实际非平凡分歧发生的素数与判别式的素因子一致，这里是通过两套独立的显式公式核对出来的。

## 习题

<div data-mb-exercise="ch58-ex01">

令 $n=45$。分别求素数三与五的 $e,f,g$，写出素理想分解类型和每个剩余域元素数。

</div>

<div data-mb-exercise="ch58-ex02">

对 $K_6$ 中的素数二，解释为何虽整除六却没有非平凡分歧，并计算剩余次数与素理想数。

</div>

<div data-mb-exercise="ch58-ex03">

对 $K_{24}$ 中的素数二，分别给出分解群与惯性群在 $(\mathbb Z/8\mathbb Z)^\times\times(\mathbb Z/3\mathbb Z)^\times$ 中的形式及大小，并核对商群。

</div>

<div data-mb-exercise="ch58-ex04">

对 $K_{21}$ 中的素数三，列出模七的 Frobenius 指数子群、分解群大小与惯性群大小。由此说明是否只有一个素理想。

</div>

<div data-mb-exercise="ch58-ex05">

设 $n=p^r$ 且 $r\ge1$。从 (58.1) 直接给出唯一素理想、分歧指数、剩余域，并解释为何其分解群与惯性群必相等。

</div>
