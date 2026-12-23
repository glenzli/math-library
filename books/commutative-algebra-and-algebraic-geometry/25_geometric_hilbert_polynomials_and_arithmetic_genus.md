# 第二十五章　从够大的次数读出所有次数的 Euler 示性数

数齐次多项式时，维数通常到了某个次数以后才按多项式增长。对射影概形，另一个量也与这个多项式有关：固定扭数、交错相加所有层上同调的维数。先证明高次时两个计算相同，再用一条局部收缩的正合复形，解释为什么同一个多项式在负次数也给出 Euler 示性数。这样可直接计算两类曲线的算术亏格。

## 25.1　分次维数为何最终是多项式

沿用 $S=k[T_0,\ldots,T_r]$、$X=\mathbf P_k^r$，各变量次数一。设 $M$ 为有限生成分次 $S$-模，生成元取齐次。每个 $M_d$ 有限维，因它是有限个 $S$ 的分次平移的相应齐次片的商；次数在下方有界。定义 Hilbert 级数
$$
H_M(z)=\sum_{d\in\mathbb Z}(\dim_k M_d)z^d
$$
为形式 Laurent 级数。它不涉及收敛半径。

**命题 25.1（Hilbert–Serre 级数）。** $H_M(z)=Q(z)/(1-z)^{r+1}$，其中 $Q(z)$ 是整系数 Laurent 多项式。因此存在唯一 $P_M(t)\in\mathbb Q[t]$，次数不超过 $r$（包括零多项式），使充分大的整数 $d$ 上有 $\dim_k M_d=P_M(d)$。

**证明。** 对变量数归纳。无变量时 $M$ 是有限维分次向量空间，只有有限层非零。去掉变量 $T_r$ 时，记 $K=\{m\in M:T_rm=0\}$、$L=M/T_rM$。$K,L$ 都有限生成，且 $T_r$ 对二者作用为零，故可把它们看成少一个变量的分次模。乘 $T_r$ 给出逐次数正合列
$$
0\to K(-1)\to M(-1)\xrightarrow{T_r}M\to L\to0 .
$$
所以 $(1-z)H_M(z)=H_L(z)-zH_K(z)$，由归纳得所述分母。若 $Q(z)=\sum_aq_a z^a$，则对大 $d$，所有 $d-a\ge0$，而 $(1-z)^{-r-1}$ 的第 $e\ge0$ 项是 $\binom{e+r}{r}$。故
$$
P_M(t)=\sum_a q_a\binom{t-a+r}{r},
\qquad
\binom{u+r}{r}=\frac{(u+r)(u+r-1)\cdots(u+1)}{r!}.
$$
分子中的项有限；相同尾部取值的两个有理多项式相等，因为其差有无穷多个整数根。$\square$

## 25.2　把分次片与全局截面对齐

设 $\mathcal F$ 相干。由第二十四章，选有限扭层表示 $\mathcal E_1\to\mathcal E_0\to\mathcal F\to0$；两个扭层直和之间的矩阵元是合适次数的齐次多项式：从 $\mathcal O_X(-b)$ 到 $\mathcal O_X(-a)$ 的映射相当于 $\mathcal O_X(b-a)$ 的截面，由第二十二章识别为 $S_{b-a}$。故可取对应的分次自由模映射 $E_1\to E_0$，令 $M$ 为其余核。层化正合，故 $\widetilde M\simeq\mathcal F$。$r=0$ 的情况可直接把有限维空间取为某个有限秩自由 $k[T_0]$-模的层化；下述比较只用充分高的齐次片。

**命题 25.2（充分高次数的比较）。** 对任意有限生成分次 $S$-模 $M$，自然映射 $M_d\to H^0(X,\widetilde M(d))$ 在 $d$ 充分大时是同构。

**证明。** 取有限分次自由表示 $E_1\to E_0\to M\to0$，它存在是因为 $S$ 诺特，有限模的关系可选有限个齐次生成元。层化后记 $\mathcal K=\ker(\widetilde E_1\to\widetilde E_0)$、$\mathcal J=\operatorname{im}(\widetilde E_1\to\widetilde E_0)$。扭转后，对于大 $d$，由 $H^1(X,\mathcal K(d))=0$ 知 $H^0(X,\widetilde E_1(d))$ 映满 $H^0(X,\mathcal J(d))$；再由 $H^1(X,\mathcal J(d))=0$，知截面的余核正是 $H^0(X,\widetilde M(d))$。而 $H^0(X,\widetilde E_j(d))=(E_j)_d$，因为每项是扭层；当 $r=0$ 时也在高次数成立。故两种余核与其自然比较映射完全一致。这不能任意降到低次数：例如 $M=S/(T_0,\ldots,T_r)$ 的零次片为 $k$，层化却为零。$\square$

## 25.3　一条处处可收缩的复形给出差分

定义 $\chi(\mathcal F(d))=\sum_{q=0}^r(-1)^q\dim_kH^q(X,\mathcal F(d))$。由上章它对每个整数 $d$ 都有限，在短正合列中可加，这是长正合列取交错维数所得。给定 $\widetilde M\simeq\mathcal F$，消没和命题 25.2 已知对大 $d$ 有 $\chi(\mathcal F(d))=P_M(d)$。

**定理 25.3（所有扭数的 Hilbert 多项式）。** 每个相干层 $\mathcal F$ 恰有一个多项式 $P_\mathcal F(t)\in\mathbb Q[t]$，次数不超过 $r$，对每个整数 $d$ 满足 $P_\mathcal F(d)=\chi(\mathcal F(d))$。特取 $\mathcal F=\widetilde M$ 时它等于命题 25.1 的 $P_M$。

**证明。** 在局部自由层 $\mathcal E=\mathcal O_X(-1)^{\oplus(r+1)}$ 上取线性映射 $u=(T_0,\ldots,T_r):\mathcal E\to\mathcal O_X$。用 $u$ 收缩外幂构成复形，其第 $j$ 项为 $\bigwedge^j\mathcal E$。在 $U_i$ 用标准框架，取第 $i$ 个单位向量 $e_i$，有 $u(e_i)=1$。对任一外幂元素 $\eta$，收缩 $\iota_u$ 满足
$$
\iota_u(e_i\wedge\eta)+e_i\wedge\iota_u(\eta)=\eta,
$$
紧接外幂的反对称收缩公式；同时 $\iota_u^2=0$，因每对被删去的因子次序互换后符号相消。故复形在每张图上可收缩，即使张量上 $\mathcal F(d)$ 也保持正合：上述局部恒等仍成立，而无须假定 $\mathcal F$ 平坦。第 $j$ 项现在是 $\mathcal F(d-j)$ 的 $\binom{r+1}{j}$ 份直和。对此有限正合列取 Euler 示性数，得到
$$
0=\sum_{j=0}^{r+1}(-1)^j\binom{r+1}{j}\chi(\mathcal F(d-j)).
\tag{25.1}
$$
次数不超过 $r$ 的多项式也满足 (25.1)，因为每次后向差分将次数降低一。两个序列在所有高次数相等；(25.1) 中最末项的系数是 $\pm1$，故从高到低递推可得所有整数上的相等。唯一性由高次取值决定。$\square$

另一种证明用高维空间中的超平面截面取差分，见 [Stacks Project, Tag 08A9](https://stacks.math.columbia.edu/tag/08A9)。这里的复形在任意域上都有局部收缩，不需要先选一个避开关联素理想的超平面。

## 25.4　两个曲线的计算

对 $\mathcal O_X$，大 $d$ 时 $H^0$ 的基为次数 $d$ 的全部单项式，所以 $P_{\mathcal O_X}(t)=\binom{t+r}{r}$。由定理 25.3 它在负次也给 $\chi$。以下对子概形使用上一章的闭推前比较，将其结构层视为 $X$ 的相干层。对射影曲线 $C$，把 $1-\chi(\mathcal O_C)$ 记作算术亏格 $p_a(C)$；不要求曲线光滑。

**平面曲线。** 设 $C$ 在 $\mathbf P_k^2$ 由一个非零 $e$ 次齐次式定义，$e\ge1$。因为多项式环是整环，乘该式给单射 $S(-e)\to S$，层化后得到 $\mathcal O_C$ 作余核。Euler 示性数的可加性给
$$
P_{\mathcal O_C}(t)=\binom{t+2}{2}-\binom{t-e+2}{2}
=e t+\frac{e(3-e)}2,\qquad
p_a(C)=\frac{(e-1)(e-2)}2 .
$$
例如光滑二次曲线与一条二重直线可以有同一个 Hilbert 多项式 $2t+1$；这个多项式不能区分平滑与幂零结构。

**空间完全交。** 设 $C$ 在 $\mathbf P_k^3$ 由齐次正则序列 $f,g$ 定义，次数分别为 $a,b\ge1$。映射 $(f,g):S(-a)\oplus S(-b)\to S$ 的所有关系由 $(-g,f)$ 生成：若 $uf+vg=0$，在 $S/(f)$ 中 $g$ 不是零因子，故 $v=wf$，再由 $f$ 不是零因子得 $u=-wg$。第一条箭头 $S(-a-b)\to S(-a)\oplus S(-b)$ 也因 $f$ 不是零因子而单射。层化后对所得正合列使用可加性，得到
$$
P_{\mathcal O_C}(t)=
\binom{t+3}{3}-\binom{t-a+3}{3}-\binom{t-b+3}{3}+\binom{t-a-b+3}{3}
=ab\,t+\frac{ab(4-a-b)}2.
$$
最后一步是对三次多项式 $(t^3+6t^2+11t+6)/6$ 连取步长 $a,b$ 的后向差分。特别，两条二次方程的完全交有多项式 $4t$，故 $p_a=1$。这里正则序列负责的是正合性；没有正合性，随意把两个方程的次数拿进差分并不能给出答案。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 在 $S=k[T_0,T_1,T_2]$ 取 $M=S/(T_0^2,T_0T_1)$。直接用单项式求 $H_M(z)$ 和 $P_M(t)$。与单一直线 $T_0=0$ 的多项式比较，指出次数增长中的差别来自哪个单项式族。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** $C\subset\mathbf P_k^2$ 是任意非零四次齐次式定义的平面曲线。求 $P_{\mathcal O_C}(t)$ 与算术亏格，再算 $d=-1,0,1$ 时 $H^0(C,\mathcal O_C(d))$ 与 $H^1(C,\mathcal O_C(d))$ 的维数，检查与多项式的一致性。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 在 $\mathbf P_k^3$ 中用 $T_0^2,T_1^3$ 定义子概形 $C$。证明这是正则序列；用单项式直接数分次商的维数，并求开始永久等于 Hilbert 多项式的最小非负整数。用空间完全交的公式复算 $p_a(C)$。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 在 $\mathbf P_k^2$ 上已知某相干层 $\mathcal F$ 的 $\chi(\mathcal F(d))$ 在 $d=0,1,2$ 时分别为 $4,9,16$。先不拟合多项式，用 (25.1) 算 $d=-1,-2,-3$ 的值，再写出唯一的 $P_\mathcal F(t)$。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 令 $p(x)\in k[x]$ 是首一不可约多项式，次数 $e\ge1$。在 $\mathbf P_k^1$ 以 $T_0^e p(T_1/T_0)$ 定义闭点 $Z$。证明 $Z$ 没有无穷远部分，计算每个整数 $d$ 的 $\chi(\mathcal O_Z(d))$，并对所有 $d\ge0$ 求齐次商的第 $d$ 次维数。说明二者在小次数何处可能不同。

</div>
