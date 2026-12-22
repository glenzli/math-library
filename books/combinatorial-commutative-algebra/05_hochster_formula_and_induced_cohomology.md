# 第五章　Hochster 公式：从诱导子复形读取 Betti 数

四个点围成一个没有填面的方框。从面环看，对角线对应两个被置为零的乘积；从整副图看，四条边还围成一个圈。两个缺掉的乘积是同一类代数数据吗？它们都是关系，但圈给出的信息出现在更高同调次数，不能仅靠数缺边得到。

上一章已经将计算分成「每个标签只用一次」的次数块。本章对一块具体地换一种记法：在给定标签集合中，外代数位置选了哪些标签，能够完全用「其余标签构成的面」来记录。Koszul 微分从前一组删去一个标签，在后一组看来就是添上一个顶点。把符号也对齐之后，得到的就是诱导子复形的约化上链复形。

## 5.1 给面添一个顶点

**定义 5.1（诱导子复形）。** 对标签为 $[n]$ 的单纯复形 $\Delta$ 和 $J\subseteq[n]$，记
$$
\Delta_J=\{F\in\Delta:F\subseteq J\}.
$$
这里 $J$ 仍是标签集。若 $\{j\}\notin\Delta$，即使 $j\in J$ 也不会成为 $\Delta_J$ 的顶点。特别地，$\Delta_\varnothing=\{\varnothing\}$，它含空面，但没有顶点。

**定义 5.2（约化单纯上链复形）。** 对有限单纯复形 $\Gamma$，令 $\widetilde C^q(\Gamma;k)$ 以大小为 $q+1$ 的面所对应的符号 $F^*$ 为基；$q<-1$ 时取零。特别地，$\widetilde C^{-1}$ 由 $\varnothing^*$ 张成。对每个基项定义
$$
\delta(F^*)=\sum_{\substack{v\notin F\\F\cup\{v\}\in\Gamma}}
  (-1)^{\,\nu_F(v)}(F\cup\{v\})^*,\qquad
\nu_F(v)=|\{f\in F:f<v\}|,
$$
其中标签沿用原顺序。令 $\widetilde H^q(\Gamma;k)=\ker(\delta:\widetilde C^q\to\widetilde C^{q+1})/\operatorname{im}(\delta:\widetilde C^{q-1}\to\widetilde C^q)$。

要核对 $\delta^2=0$，固定两个将添入的顶点 $v<w$。只要最终结果仍是面，两种添法的中间结果都自动是面。若先添 $v$，在添 $w$ 时前面多一个顶点；若先添 $w$，它不会影响后来添 $v$ 的位置。因此两种顺序的符号相反，逐项抵消。由定义，$\delta(\varnothing^*)$ 是各顶点基项之和；当复形没有顶点时它等于零，所以 $\{\varnothing\}$ 的约化上同调只在次数 $-1$ 处非零，且该处为 $k$。保留这一项，才能在 $J=\varnothing$ 时读出面环的常数生成元。

## 5.2 把已选标签取补集

设 $R=k[\Delta]$，沿用第四章的 Koszul 基项记号。固定 $J\subseteq[n]$，在多次数 $\chi_J$ 处，对每个 $W\subseteq J$ 有
$$
b_W^{\chi_J}=\overline{x_{J\setminus W}} e_W .
$$
按命题 4.3，这个基项存在当且仅当 $F=J\setminus W$ 是面。因此 $\lvert W\rvert=i$ 时，补面对应的上链次数为 $\lvert F\rvert-1=\lvert J\rvert-i-1$。这个补集对应已把两边的基对齐，剩下的是符号。

**定理 5.3（Hochster 公式）。** 对任意 $J\subseteq[n]$ 与 $i\ge0$，有 $k$-线性同构
$$
\operatorname{Tor}_i^S(k,k[\Delta])_{\chi_J}
\cong \widetilde H^{\,|J|-i-1}(\Delta_J;k).
$$
若多次数不是平方自由的，相应 Tor 分量为零。因此对总次数 $j\ge0$，
$$
\beta_{i,j}(k[\Delta])
=\sum_{\substack{J\subseteq[n]\\|J|=j}}
  \dim_k\widetilde H^{\,j-i-1}(\Delta_J;k).
$$

**证明。** 在平方自由多次数 $\chi_J$ 中，对每个存在的基项定义
$$
\Phi_i(b_W^{\chi_J})=
  (-1)^{\,\sum_{w\in W}\nu_J(w)}(J\setminus W)^* .
$$
它是从 $K_i(R)_{\chi_J}$ 到 $\widetilde C^{|J|-i-1}(\Delta_J;k)$ 的向量空间同构：取补集是一一对应，符号是可逆标量。$d$ 降低 $i$ 一位，而目标上链次数则上升一位。

固定 $v\in W$。微分中的相应目标基项存在，当且仅当 $F\cup\{v\}\in\Delta_J$，这正是上链微分中添 $v$ 那项存在的条件。两条路的符号，其指数分别为
$$
\nu_W(v)+\sum_{w\in W\setminus\{v\}}\nu_J(w)
\qquad\text{和}\qquad
\sum_{w\in W}\nu_J(w)+\nu_F(v).
$$
由于 $J=W\sqcup F$，有 $\nu_J(v)=\nu_W(v)+\nu_F(v)$。后一指数减前一指数等于 $\nu_J(v)+\nu_F(v)-\nu_W(v)=2\nu_F(v)$，所以奇偶性相同。故逐项有 $\Phi_{i-1}d=\delta\Phi_i$；若目标项缺失，两边都给零。于是 $\Phi$ 对应两个复形的循环与边界，得到所述同调同构。若 $J=\varnothing$，两边恰好分别是 $K_0(R)_0$ 中的 $1$ 与 $\widetilde C^{-1}(\{\varnothing\};k)$ 中的 $\varnothing^*$，证明同样适用。若 $i>|J|$，两边都是零。

非平方自由部分已由第四章定理 4.4 排除。总次数 $j$ 的各平方自由次数正对应 $|J|=j$ 的子集；对它们的有限直和取维数，得到第二个公式。可参看 [Hochster 原文第 5 节](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2026/03/Cohen-Macaulay-Rings-Combinatorics-and-Simplicial-Complexes.pdf#page=23)。

## 5.3 先用小图算出缺边与圈

**引理 5.4（图的约化上同调）。** 若 $\Gamma$ 的面至多含两个顶点，且它有 $v>0$ 个顶点、$e$ 条边、$c$ 个连通分量，则
$$
\dim_k\widetilde H^0(\Gamma;k)=c-1,\qquad
\dim_k\widetilde H^1(\Gamma;k)=e-v+c,
$$
其余次数的约化上同调为零。

**证明。** 零上链在每个顶点给一个标量。对有序边 $i<j$，它的上边界值为顶点 $j$ 的标量减去顶点 $i$ 的标量，这可由定义 5.2 的两个添点符号直接读出。所以上边界为零恰要求每一分量内的标量恒定，核维数为 $c$。次数 $-1$ 送来的常数向量在至少有一个顶点时非零，像维数为一，故 $\widetilde H^0$ 的维数为 $c-1$。从零次到一次的上边界秩为 $v-c$，一次空间有 $e$ 个边基向量，且没有二次空间，故一次上同调维数为 $e-v+c$。最后，$-1$ 次的上边界非零，源一维，故在此处也没有核，余下次数全部为零。

**例题 5.5（四边形的边界）。** 取 $\Delta$ 为四边形的边界，标签顺序为 $1,2,3,4$，边为 $12,23,34,14$，没有更高维面。求 $\beta_{i,j}(k[\Delta])$ 的全部非零项。

**解。** 空集贡献 $\beta_{0,0}=1$。单点诱导子复形的约化上同调为零。两点子集中，只有 $\{1,3\},\{2,4\}$ 诱导两个不连通的点，$\widetilde H^0$ 一维；由 $|J|-i-1=0$ 得 $i=1$，因此 $\beta_{1,2}=2$。其余两点诱导一条边，没有约化上同调。任意三点诱导由两条边构成的连通路径，$c-1=e-v+c=0$，故没有贡献。四点诱导整个四边形，由引理 5.4 有 $\dim\widetilde H^1=4-4+1=1$；此时 $4-i-1=1$，所以 $\beta_{2,4}=1$。所有其他项为零。

代数上，这两条缺边对应 $x_1x_3$ 与 $x_2x_4$。在次数四，这两个关系可以乘上对方，得到同一个单项式，也给出一条关系之间的约束。Hochster 公式从同一个四点集合上的圈读出了这一份二次同调信息。作为检查，第四章推论 4.6 给出 $H_R(t)=(1-2t^2+t^4)/(1-t)^4$，也等于 $(1+t)^2/(1-t)^2$；用第一章的面数公式，四个点、四条边算出的级数正是 $1+4t/(1-t)+4t^2/(1-t)^2$。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 设 $J=\{1,2,3\}$，$\Delta$ 的极大面是 $\{1,2\},\{1,3\}$。对 $b_{\{1,2\}}^{\chi_J}$，算出 $\Phi_2$ 的值，直接核对 $\Phi_1d$ 和 $\delta\Phi_2$ 的值，特别说明哪个候选项为零。再说明在 $J=\varnothing$ 时对应的上链次数。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 设 $\Delta$ 由两条互不相接的边 $\{1,2\},\{3,4\}$ 和它们的子面组成。按诱导子集的大小逐类求出全部非零总次数 Betti 数。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 对标签为 $[n]$ 的复形 $\Delta$ 添一个新锥尖 $v$，形成第三章中的锥。证明锥面环的 Betti 数在不含 $v$ 的多次数处与原环一致，含 $v$ 的多次数处全部为零。可在平方自由次数的 Koszul 块中，沿 $v$ 使用第四章的收缩公式。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 记 $I=I_\Delta$、$\mathfrak m=(x_1,\ldots,x_n)$。只用第四章自由分解的正合性，证明 $H_1(K_\bullet(R))\cong I/\mathfrak m I$ 为多分次向量空间同构。由此说明 $\beta_{1,\chi_J}=1$ 当且仅当 $J$ 为极小非面，其余多次数的第一 Betti 数为零。提示：把一个一次循环提升到 $K_1(S)$，再对提升取微分。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 设 $\Delta$ 为五边形的边界。用公式求全部非零总次数 Betti 数。统计三点诱导子图的贡献时，可将每一图中的边数相加，而不必逐一画出十张图。

</div>
