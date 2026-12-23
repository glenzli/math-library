# 第二十二章　把杨图限制在一个矩形里，能得到怎样的环

乘一个 Schur 多项式时，Pieri 规则允许在杨图上加格子，但只要已经有一行过长，之后不管怎样加都放不回原来的矩形。这个观察使「把矩形外的图丢掉」成为可以连续计算的商环，而不只是做完一道题再删掉几项。我们从有限条对称多项式关系构造这个商，并精确地数出其中各个次数还剩几种图。

## 22.1　用有限条关系要求「不长过矩形」

取正整数 $a,b$，在 $a$ 个变量 $x_1,\ldots,x_a$ 上工作，记整数对称多项式环为 $\Lambda_a$。令 $e_i$ 为初等对称多项式，$h_j$ 为完全对称多项式，约定 $h_0=e_0=1$、$h_j=0$ 若 $j<0$。我们的分次是多项式总次数，所以每格在 Schur 多项式里贡献一次。将分拆补零到 $a$ 项，$\lambda\subseteq(b^a)$ 表示它至多 $a$ 行、每一行至多 $b$ 格。

定义矩形商环
$$
 R_{a,b}=\Lambda_a/J_{a,b},\qquad
       J_{a,b}=(h_{b+1},\ldots,h_{b+a}).
\tag{22.1}
$$
这 $a$ 条关系已经杀掉所有更长的 $h_j$。事实上，
$$
 \left(\sum_{j\ge0}h_jt^j\right)
 \left(\sum_{i=0}^a(-1)^ie_it^i\right)=1
$$
由两者分别是 $\prod_i(1-x_it)^{-1}$ 和 $\prod_i(1-x_it)$ 立即得出。比较第 $j>0$ 次系数可得到递推 $h_j=e_1h_{j-1}-e_2h_{j-2}+\cdots+(-1)^{a+1}e_ah_{j-a}$。从 $b+a+1$ 次起向上归纳，右端每项都已属于 $J_{a,b}$。

**定理 22.1（矩形内的积分 Schur 基）。** $J_{a,b}$ 作为阿贝尔群正好由所有满足 $\lambda_1>b$ 的 $s_\lambda$ 张成，且这些 $s_\lambda$ 线性无关。因而 $R_{a,b}$ 的整数基是 $s_\lambda$ 在商环里的像 $\overline{s_\lambda}$，其中 $\lambda\subseteq(b^a)$。

**证明。** [第四章的 Jacobi–Trudi](04_young_tableaux_and_jacobi_trudi.md) 写出 $s_\lambda=\det(h_{\lambda_i-i+j})_{i,j=1}^a$。若 $\lambda_1>b$，第一行各项都是下标大于 $b$ 的 $h_j$，故按第一行展开即得 $s_\lambda\in J_{a,b}$。

反过来，记由这些矩形外 $s_\lambda$ 整系数张成的群为 $W$。[第五章的 Pieri 规则](05_schur_basis_and_pieri_rule.md)告诉我们 $s_\lambda h_j$ 中的每个 $s_\nu$ 都有 $\nu\supseteq\lambda$，所以仍在矩形外。由 Jacobi–Trudi，所有 Schur 多项式都是各 $h_j$ 的整系数多项式；再由 Schur 基定理，它们已张成整个 $\Lambda_a$。因此只能乘任何 $h_j$ 仍留在 $W$，已经足以推出 $W$ 是理想。$W$ 含 $J_{a,b}$ 的每个生成元，因为 $h_j=s_{(j)}$；所以 $J_{a,b}=W$。原 Schur 基既独立又生成，商掉其中一部分基向量就保留其余部分为整数基。

**例 22.2（逐步删不用怕漏）。** 取 $a=2,b=2$。由 Pieri 规则 $s_{(2)}h_1=s_{(3)}+s_{(2,1)}$。在商环里只保留 $\overline{s_{(2,1)}}$。如果再乘 $h_1$，被丢掉的 $(3)$ 不可能产生一个宽度变回二的形状；所以分步相乘和先相乘再取商给出同一个答案。此处是一个理想的性质，而不是展开方式带来的偶然。

## 22.2　按格子数算 Hilbert 级数

定义 $G_{a,b}(q)=\sum_{\lambda\subseteq(b^a)}q^{|\lambda|}$。于是 $\operatorname{rank}_{\mathbb Z}(R_{a,b})_d$ 就是 $q^d$ 的系数；此环的次数在 $0$ 到 $ab$ 之间，顶次只有满矩形。为递推而允许某条边为零，设 $G_{0,b}=G_{a,0}=1$。

**定理 22.3（矩形的 Gaussian 二项式）。** 有
$$
 G_{a,b}(q)=\prod_{i=1}^{a}\frac{1-q^{b+i}}{1-q^i}.
\tag{22.2}
$$
右式作为有理式计算，实际是整数系数多项式。

**证明。** 若 $\lambda_1<b$，图整个在 $a$ 行、$b-1$ 列的矩形内；若 $\lambda_1=b$，删掉满的第一行，余下在 $a-1$ 行、$b$ 列的矩形内，总格数减少 $b$。于是
$$
 G_{a,b}=G_{a,b-1}+q^bG_{a-1,b}.
$$
记式（22.2）的右式为 $F_{a,b}$。对 $a,b>0$，直接约去共同因子得到
$$
 \frac{F_{a,b-1}}{F_{a,b}}=\frac{1-q^b}{1-q^{a+b}},
 \qquad
 \frac{F_{a-1,b}}{F_{a,b}}=\frac{1-q^a}{1-q^{a+b}}.
$$
前一式与后一式乘 $q^b$ 相加为 $1$，因此 $F$ 满足同一递推，且在一条边为零时都为 $1$。由 $a+b$ 归纳，$F=G$。所以不用从有理式猜整除性；知道它数什么就已经证明是多项式。

例如两行两列按面积排列长度是 $1,1,2,1,1$。其中面积二恰有一横行 $(2)$ 和一竖列 $(1,1)$；[下一章](23_complementary_schubert_pairing_and_grassmannian_degree.md)会说明它们分别与自己相乘时能给顶次，但彼此相乘却给零。

## 22.3　这一商环的几何读法

上面的基与 Hilbert 级数是完全由对称式和分拆证明的。若用到 Grassmann 流形 $\operatorname{Gr}(a,a+b)$，还可另引**经典 Schubert 表示定理**：其整数上同调环（将上同调次数 $2d$ 记为次数 $d$）同构于 $R_{a,b}$，满矩形对应一点的类。若 $x_i$ 形式上记秩 $a$ 的万有子丛之对偶的 Chern 根，则商丛的总 Chern 类给 $h_i$；因为商丛秩为 $b$，$i>b$ 时这些类为零。Giambelli 公式将一般 Schubert 类认作 $s_\lambda$。几何表示定理的证明不在这一两章之内；这里只给出其对称式侧及可复算的乘法，参阅 [Fulton 的《Young Tableaux》之 Grassmann 流形 Schubert 演算部分](https://www.cambridge.org/core/books/young-tableaux/A7570B10D82AE7233E25E5D6F70A07B6)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 取 $a=1$，直接求 $R_{1,b}$、其各次基与总秩。对照式（22.2）验证同样的级数。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 取 $a=2,b=3$。用 Jacobi–Trudi 展开 $s_{(4,1)}$，并用二元完全对称多项式的递推写出 $h_6$。逐条说明它们为什么都落在 $(h_4,h_5)$ 中。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 枚举 $2\times3$ 矩形内所有分拆并按格子数分组。给出 $G_{2,3}(q)$，用式（22.2）的乘积复核。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在 $R_{2,3}$ 用横条规则计算 $\overline{s_{(2)}}\,\overline{h_2}$ 和 $\overline{s_{(1,1)}}\,\overline{h_2}$，指出每种没有保留的候选是因超出宽度、行数还是不满足横条要求。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 不用约分而用杨图转置证明 $G_{a,b}(q)=G_{b,a}(q)$。再用矩形中余格旋转 $180$ 度证明 $q^{ab}G_{a,b}(q^{-1})=G_{a,b}(q)$，并说明这两个结论分别在改变什么。

</div>

[核对本章题解](SOLUTIONS.md#第二十二章)
