# 第八章　有限 Galois 理论

在附加 $\sqrt2$ 以后，有理数无法区分两个根 $\sqrt2$ 和 $-\sqrt2$，但这两种选择对扩张中的元素有确定的影响。再附加 $\sqrt3$，可以分别翻转两个根的符号，也可以只保留让其中某些表达式不变的翻转。Galois 理论把这些可逆的根置换组织成群，并用固定元素说明每个中间域来自哪些对称。

## 8.1 可分分裂域的自同构

称非恒定多项式可分，若它在分裂域中具有与次数相等的不同根。有限扩张 $L/F$ 若是若干可分多项式的分裂域，称为这里的有限 Galois 扩张。记 $\operatorname{Gal}(L/F)$ 为固定 $F$ 的域自同构群。

对这样的扩张，$|\operatorname{Gal}(L/F)|=[L:F]$。把那些多项式的根依次添到 $F$。在已经把前面的域嵌入 $L$ 后，下一个根的最小多项式像仍是一个原多项式的因子，因为系数嵌入固定 $F$。这个因子在 $L$ 中分裂且无重根。因此延拓选择的数目恰为该次扩张的次数。把逐次选择相乘，由次数塔得 $[L:F]$。得到的每个 $L\to L$ 嵌入都保 $F$，从有限维 $F$-线性空间到自身的单射是满射，所以是自同构。若 $F\subseteq E\subseteq L$，$L$ 仍是同一批多项式在 $E$ 上的可分分裂域，故 $|\operatorname{Gal}(L/E)|=[L:E]$。

## 8.2 固定域的次数

对 $\operatorname{Gal}(L/F)$ 的子群 $H$，令
$$
L^H=\{a\in L:\sigma(a)=a\text{ 对每个 }\sigma\in H\}.
$$
保运算性给出一个包含 $F$ 的子域。下列论证证明 $[L:L^H]=|H|$。

先证明不同的域自同构作为 $L$ 值函数，在 $L$ 上线性独立。若有关系 $\sum_i c_i\sigma_i(x)=0$ 对所有 $x$ 成立，取非零项最少的一条。只有一项时用 $x=1$ 矛盾。否则，选 $b$ 使某个 $\sigma_i(b)\ne\sigma_1(b)$。把关系用于 $bx$，再减去用于 $x$ 的关系乘 $\sigma_1(b)$，消除第一项且留下某一非零项，故与最少性矛盾。所有 $H$ 成员都是 $L^H$-线性函数 $L\to L$；这些函数组成的 $L$-向量空间维数为 $[L:L^H]$，因为在一个 $L^H$-基上的取值可自由指定。所以 $|H|\le[L:L^H]$。

反向，令 $m=|H|$，取任意 $m+1$ 个 $x_j\in L$。矩阵 $(\sigma(x_j))_{\sigma\in H,j}$ 有非零零空间向量 $(c_j)$。取非零坐标最少的一个，并把其中一个非零坐标归一为 $1$。对所有方程应用任意 $\tau\in H$，它把行的指标 $\sigma$ 置换为 $\tau\sigma$，故 $(\tau(c_j))$ 也在零空间，且同一坐标仍为 $1$。二者之差的非零坐标若存在将严格更少，矛盾。于是所有 $c_j$ 都属于 $L^H$。取恒等行，得到这些 $x_j$ 在 $L^H$ 上线性相关，故 $[L:L^H]\le m$。

## 8.3 对应、包含和限制

两个赋值
$$
E\longmapsto\operatorname{Gal}(L/E),\qquad H\longmapsto L^H
$$
反转包含关系，并且互逆。的确，$H\subseteq\operatorname{Gal}(L/L^H)$，而两群阶都等于 $[L:L^H]$，故相等。反向，$E\subseteq L^{\operatorname{Gal}(L/E)}$，而两个中间域作为基域测得的 $L$ 的次数都为 $|\operatorname{Gal}(L/E)|$；次数塔迫使两域相等。特别地，$L^{\operatorname{Gal}(L/F)}=F$。

记 $G=\operatorname{Gal}(L/F)$。对 $\sigma\in G$，由固定条件直接有 $\sigma(L^H)=L^{\sigma H\sigma^{-1}}$，所以 $H$ 正规当且仅当 $E=L^H$ 被 $G$ 的全体元素稳定。若 $E/F$ 本身是可分分裂域，它由相关 $F$-多项式的根生成，故被稳定。若它被稳定，对任何 $a\in E$，将其不同 $G$-像作为根构造首一多项式，所得系数被 $G$ 固定，故属于 $F$。该多项式在 $E$ 中分裂且无重根。取 $E$ 的有限生成元，便说明 $E$ 是这些多项式的可分分裂域。此时限制 $G\to\operatorname{Gal}(E/F)$ 满射：从一个 $F$-自同构 $E\to E$ 出发逐个添 $L$ 的分裂根，按第 7 章的嵌入说明将之延拓至 $L$。核恰为 $H$，所以 $\operatorname{Gal}(E/F)\cong G/H$。

## 8.4 两个例子

令 $L=\mathbb Q(\sqrt2,\sqrt3)$。若 $\sqrt3=a+b\sqrt2$（$a,b$ 有理），平方比较 $1,\sqrt2$ 的系数得 $ab=0$；剩下两种可能要求 $3$ 或 $3/2$ 是有理数的平方，都被素因子指数的奇偶性排除。故第二次添根次数为 $2$，$[L:\mathbb Q]=4$。两个根的符号可以独立改变，给出 $C_2\times C_2$。三个二阶子群的固定域分别为 $\mathbb Q(\sqrt2)$、$\mathbb Q(\sqrt3)$、$\mathbb Q(\sqrt6)$：各域被对应的翻转固定，且由次数可知没有更大的固定域。

令 $\alpha=\sqrt[3]2$，$\omega$ 为一个非实三次单位根。$t^3-2$ 不可约且可分，分裂域为 $L=\mathbb Q(\alpha,\omega)$。由于 $\mathbb Q(\alpha)$ 在实数内，$\omega$ 的二次方程 $t^2+t+1$ 在该域内无根，故 $[L:\mathbb Q]=6$。对三个根的置换给出到 $S_3$ 的单射（自同构由根生成元的像决定），阶相同故为同构。复共轭固定 $\alpha$，它的二阶群固定 $\mathbb Q(\alpha)$。而固定 $\omega$ 的自同构子群有阶 $3$，因此是 $A_3$；其固定域是二次 Galois 扩张 $\mathbb Q(\omega)$。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="galois-finite-field">

**练习 8.1.** 求 $\operatorname{Gal}(\mathbb F_{p^r}/\mathbb F_p)$ 并描述其子域如何对应于 $r$ 的因子。

</div>

<div data-mb-exercise="galois-primitive-example">

**练习 8.2.** 证明 $\mathbb Q(\sqrt2+\sqrt3)=\mathbb Q(\sqrt2,\sqrt3)$，并求这个生成元的最小多项式。

</div>

<div data-mb-exercise="galois-nonnormal-cubic">

**练习 8.3.** 说明 $\mathbb Q(\sqrt[3]2)$ 为什么不是 $t^3-2$ 的分裂域，并求它在 $\mathbb Q$ 上的自同构群。

</div>
