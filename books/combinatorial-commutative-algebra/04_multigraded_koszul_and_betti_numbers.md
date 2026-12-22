# 第四章　面环的多分次 Koszul 复形

两个孤立点的面环里，$x_1$ 和 $x_2$ 都非零，但 $x_1x_2=0$。Hilbert 级数会记下这个单项式消失了，却不直接告诉我们：使它消失的关系有没有被更低次数的关系解释掉？在复形里，乘 $x_1$ 和乘 $x_2$ 是两条不同的边。可以沿这两条边比较同一个乘积，判断哪一份关系留下非零的同调类。

这一次不把次数加成一个总数。将每个标签的指数分开记录，Koszul 微分就在原地核对同一个指数向量，不会混到其他次数去。对面环，若某个标签已经使用了两次，就能沿这个标签写出一个收缩；最后真正需要计算的，只有每个标签最多用一次的那些次数。

## 4.1 让指数留在同一块中

设 $k$ 是任意域，$S=k[x_1,\ldots,x_n]$，并把 $k$ 看成 $S/(x_1,\ldots,x_n)$。用粗体 $\mathbf u_j$ 表示第 $j$ 个标准坐标向量，给 $x_j$ 多次数 $\mathbf u_j$。对 $W\subseteq[n]$，记 $\chi_W=\sum_{j\in W}\mathbf u_j$，并约定 $e_W=e_{w_1}\wedge\cdots\wedge e_{w_i}$，其中 $W=\{w_1<\cdots<w_i\}$、$e_\varnothing=1$。这里 $e_j$ 是外代数基向量，不是次数向量。

**定义 4.1（多分次 Koszul 复形）。** 令
$$
K_i(S)=\bigoplus_{\substack{W\subseteq[n]\\ |W|=i}} S e_W,\qquad
\deg(x^\beta e_W)=\beta+\chi_W .
$$
规定 $K_i(S)=0$ 对 $i\notin[0,n]$，并对 $i\ge1$ 定义 $S$-线性微分
$$
d(x^\beta e_W)=\sum_{j\in W}(-1)^{\,\nu_W(j)}x^{\beta+\mathbf u_j}\,e_{W\setminus\{j\}},
\qquad \nu_W(j)=|\{w\in W:w<j\}|.
$$
$K_0(S)=S$ 处取 $d=0$，另以 $S\to k$ 作增广映射。

每一项从外代数位置去掉一个 $j$，恰好同时给 $x_j$ 多乘一次，因此多次数不变。要检验 $d^2=0$，固定一对 $j<\ell$。先去掉 $j$ 时，$\ell$ 的位置减一；先去掉 $\ell$ 时，$j$ 的位置不变。两种删法最终都乘 $x_jx_\ell$，但符号相反，所以各对的贡献抵消。这个证明也适用于特征二：两项在底域里的和仍为零。

固定多次数 $\alpha\in\mathbb Z_{\ge0}^n$ 和 $J=\operatorname{supp}(\alpha)$，则 $K_i(S)_\alpha$ 的一组基为
$$
b_W^\alpha=x^{\alpha-\chi_W}e_W,\qquad W\subseteq J,\ |W|=i.
$$
微分在这组基上只是带符号地删除 $W$ 中的一个标签。注意这个基描述没有假定 $\alpha$ 是平方自由的。

## 4.2 沿一个标签来回走

**命题 4.2（Koszul 复形分解底域）。** 增广复形 $K_\bullet(S)\to k$ 是多分次自由分解。

**证明。** 每个 $K_i(S)$ 自由。现固定 $\alpha\ne0$，选择 $r\in\operatorname{supp}(\alpha)$，定义提高同调次数一位的线性映射
$$
h_r(b_W^\alpha)=
\begin{cases}
0,&r\in W,\\
(-1)^{\,\nu_W(r)}b_{W\cup\{r\}}^\alpha,&r\notin W.
\end{cases}
$$
证明 $d h_r+h_r d=\operatorname{id}$。若 $r\in W$，$d h_r$ 为零，而在 $h_r d$ 中，只有先删除 $r$ 的项不为零；删与添的符号相同，乘积为 $1$，给出原项。若 $r\notin W$，$d h_r$ 中添 $r$ 后再删除 $r$ 的项同样给出原项。对任一 $j\in W$，另外两条路分别是先添 $r$ 再删 $j$，或先删 $j$ 再添 $r$。若 $j<r$，先删 $j$ 会使 $r$ 的添入符号换号，而先添 $r$ 不影响 $j$ 的删除符号；若 $r<j$，先添 $r$ 会使 $j$ 的删除符号换号，而先删 $j$ 不影响 $r$ 的添入符号。因此这两条路各达同一基项，符号相反而抵消。

这就证明了非零多次数块中的恒等映射可收缩。具体地，若 $d z=0$，则 $z=d(h_r z)$，所以没有同调。多次数 $\alpha=0$ 时，唯一基项是 $K_0(S)_0$ 中的 $1$；增广把它同构地送到 $k$。复形与增广均保多次数，因此整个增广复形正合。

## 4.3 把多项式环换成面环

取含空面的单纯复形 $\Delta$，标签为 $[n]$，记 $R=k[\Delta]$。有些变量可以对应未用标签，因而在 $R$ 中变成零。记
$$
K_i(R)=R\otimes_S K_i(S)
$$
的微分仍为 $d$，同调为 $H_i(K_\bullet(R))=\ker d_i/\operatorname{im}d_{i+1}$。按 Tor 由自由分解计算的定义，因为命题 4.2 已分解第一变量 $k$，这个同调就是 $\operatorname{Tor}^S_i(k,R)$。定义多分次 Betti 数和总次数分组的 Betti 数分别为
$$
\beta_{i,\alpha}(R)=\dim_k H_i(K_\bullet(R)_\alpha),\qquad
\beta_{i,j}(R)=\sum_{|\alpha|=j}\beta_{i,\alpha}(R)\quad(j\ge0).
$$
后面在多次数是一个集合的指示向量时，也写 $\beta_{i,\chi_J}$，以和第二个指标为整数的总次数记法区分。 这里不必先构造 $R$ 的自由分解。

**命题 4.3（哪些基项能留下）。** $K_i(R)_\alpha$ 的基恰由那些 $W\subseteq \operatorname{supp}(\alpha)$、$|W|=i$ 且 $\operatorname{supp}(\alpha-\chi_W)\in\Delta$ 的 $\overline{x^{\alpha-\chi_W}}e_W$ 组成。微分仍按定义 4.1 逐项删去一个外代数位置，但若目标单项式的支撑不是面，该项的值就是零。

**证明。** 张量以后，每个 $W$ 对应 $K_i(R)$ 中的一份 $R$，多次数 $\alpha$ 强制该份系数的多次数为 $\alpha-\chi_W$。若有负坐标，该次数里没有单项式；否则只可能有一个单项式。由第一章命题 1.3，它在商环中非零当且仅当支撑是面，而且非零时张成该多次数部分。对每份 $R$ 直接使用商环中的乘法，就得到所述微分。

**定理 4.4（同调集中在平方自由多次数）。** 若 $\alpha$ 有某个坐标 $\alpha_r\ge2$，则 $K_\bullet(R)_\alpha$ 可收缩，故 $\beta_{i,\alpha}(R)=0$ 对所有 $i$ 成立。

**证明。** 固定 $r$。在 $K_\bullet(S)_\alpha$ 的基上，增删 $W$ 中的 $r$ 只会使该坐标的系数指数在 $\alpha_r,\alpha_r-1$ 中切换，二者都为正；其他坐标不变。因此增删 $r$ 的前后两项的单项式支撑一致：它们在面环里要么同时留下，要么同时被置零。

更精确地，$K_\bullet(S)_\alpha\to K_\bullet(R)_\alpha$ 的核由那些未留下的基项张成。上述观察使命题 4.2 的 $h_r$ 将核送进核，所以 $h_r$ 可下传为 $K_\bullet(R)_\alpha$ 的线性映射。微分本来也下传。因 $dh_r+h_rd=\operatorname{id}$ 在源空间已证，取商后该式仍成立，故同调为零。

**例题 4.5（同一个环的两块次数）。** 设 $R=k[x_1,x_2]/(x_1x_2)$，比较 $(1,1)$、$(2,1)$ 两块 Koszul 复形。

**解。** 在 $(1,1)$ 次数块中，$K_2$ 由 $e_{\{1,2\}}$ 张成，$K_1$ 的基是 $x_2e_{\{1\}},x_1e_{\{2\}}$，$K_0=0$，因为 $x_1x_2=0$。微分将 $e_{\{1,2\}}$ 送到 $x_1e_{\{2\}}-x_2e_{\{1\}}$，此向量非零，所以 $\beta_{1,(1,1)}=1$、同块其他同调为零。在 $(2,1)$ 块，$K_2$ 的唯一基项是 $x_1e_{\{1,2\}}$；$K_1$ 只留下 $x_1^2 e_{\{2\}}$，应在 $e_{\{1\}}$ 前面的 $x_1x_2$ 被置零。$K_0$ 仍为零。微分把唯一源基项送到唯一目标基项，是同构，所以同调全为零，与定理 4.4 一致。

## 4.4 Betti 数怎样回到原来的级数

令 $\mathbf t^\alpha=\prod_j t_j^{\alpha_j}$，并将 Hilbert 级数改成 $H_R(\mathbf t)=\sum_\alpha\dim_k(R_\alpha)\,\mathbf t^\alpha$。再把某个向量的总次数记为 $|\alpha|$。

**推论 4.6（交错和公式）。** 有形式幂级数恒等式
$$
\sum_{i,\alpha}(-1)^i\beta_{i,\alpha}(R)\,\mathbf t^\alpha
=H_R(\mathbf t)\prod_{j=1}^n(1-t_j).
$$
在右式代入 $t_j=t$，得到 $\sum_{i,j}(-1)^i\beta_{i,j}(R)t^j=H_R(t)(1-t)^n$。

**证明。** 固定 $\alpha$，有限维复形的链空间与同调的交错维数和相等。事实上，写 $Z_i=\ker d_i$、$B_i=\operatorname{im}d_{i+1}$，则 $\dim K_i=\dim Z_i+\dim B_{i-1}=\dim H_i+\dim B_i+\dim B_{i-1}$；交错求和时边界维数逐项抵消。此处 $K_i(R)$ 中每一份 $R e_W$ 的级数等于 $\mathbf t^{\chi_W}H_R(\mathbf t)$。按 $i=|W|$ 交错相加，即得右式，因为 $\sum_{W\subseteq[n]}(-1)^{|W|}\mathbf t^{\chi_W}=\prod_{j=1}^n(1-t_j)$。代入共同变量按总次数归组，每个总次数内仅有有限项，故也有效。

Hilbert 级数只能读出同一个次数处的交错和，不会分别给出各同调次数的维数。下一章要直接识别平方自由多次数的复形，而不是从级数反推一个可能不唯一的交错拆分。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 令 $S=k[x_1,x_2,x_3]$、$\alpha=(1,2,1)$，取命题 4.2 的 $r=2$。分别在 $b_{\{3\}}^\alpha$ 和 $b_{\{1,2\}}^\alpha$ 上逐项计算 $dh_2+h_2d$，并标出发生抵消的项。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 令 $R=k[x_1,x_2,x_3]/(x_2)$，视为标签 $\{1,2,3\}$ 上的面环，其中 $2$ 没有被用作顶点。用本章的基和收缩公式，找出所有非零 $\beta_{i,\alpha}$。不得通过删掉环境环的变量来换成另一个 Tor 问题。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 设 $\Delta$ 的极大面为 $\{1,2\},\{2,3\}$。写出 $K_\bullet(k[\Delta])_{(1,1,1)}$ 的全部基和微分，求其各次同调。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 设 $\Delta$ 有三个顶点，没有任何边。直接计算每个平方自由次数块的同调，给出全部非零的 Betti 数并用第一章的 Hilbert 级数核对交错和公式。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 设 $R=k[x_1,x_2,x_3]/(x_1x_2x_3)$。比较 $K_\bullet(R)_\alpha$ 与 $K_\bullet(S)_\alpha$，找出全部非零的 $\beta_{i,\alpha}$。提示：在 $\alpha=(1,1,1)$ 次数块，比较商掉前后零次链空间的变化。

</div>
