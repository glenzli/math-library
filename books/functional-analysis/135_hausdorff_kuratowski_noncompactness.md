# 第一百三十五章 Hausdorff 与 Kuratowski 非紧性指标、凸包及本质范数

前两章使用平移和尾部约束判别函数族的相对紧致性，并研究紧性插值。在分析非线性问题时，映射的像可能并非紧集，而其非紧性程度可能低于原集合。为此引入定义于有界集的非紧性度量。本章从有限覆盖定义两类常用非紧性指标，证明它们对闭包、凸包和 Minkowski 运算的稳定性，并建立 Hausdorff 非紧性指标与 Hilbert 值域线性算子的本质范数的关系。

## 135.1 Hausdorff 与 Kuratowski 非紧性指标

令 $X$ 为 Banach 空间（实或复），$A\subset X$ 为有界非空集合。定义 Hausdorff 非紧性指标
$$
\chi(A)=\inf\{r>0:A\subset\bigcup_{j=1}^N B(x_j,r)
\text{ 对某有限 }N,\ x_j\in X\}.
$$
这里球心允许取自整个 $X$，无须属于 $A$，且 $B$ 表示开球。另定义 Kuratowski 指标
$$
\alpha(A)=\inf\{\delta>0:A\subset\bigcup_{j=1}^N A_j,\;
\operatorname{diam}A_j\le\delta,\ N<\infty\}.
$$
将各覆盖集与 $A$ 相交并舍去空交集，不增大直径；故可假设覆盖集均为 $A$ 的非空子集。约定空集的两个指标均为零。两个指标对有界集均有限，一个足够大球或 $A$ 本身即可覆盖。若 $A$ 由有限个半径 $r$ 的开球覆盖，各球与 $A$ 的交集直径不超过 $2r$，故 $\alpha(A)\le2r$；对所有可行 $r$ 取下确界得 $\alpha(A)\le2\chi(A)$。反之，若有限非空覆盖集的直径均不超过 $\delta$，从每个覆盖集取一点作中心，该覆盖集包含于半径 $\delta+\epsilon$ 的开球内。故 $\chi(A)\le\delta+\epsilon$；令 $\epsilon\downarrow0$ 再对可行 $\delta$ 取下确界，得到
$$
\boxed{\chi(A)\le\alpha(A)\le2\chi(A).}
$$
$\chi(A)=0$ 等价于全有界：对于任意正半径存在有限覆盖。Banach 空间完备，故这又等价于 $\overline A$ 紧；由上述比较不等式，同样等价于 $\alpha(A)=0$。尽管两个指标的零点相同，正值并不一定相同。

## 135.2 基本性质

用 $\beta$ 表示 $\chi$ 或 $\alpha$。从有限覆盖直接得到以下性质（讨论的各集合有界）：
$$
\begin{aligned}
&A\subset C\ \Rightarrow\ \beta(A)\le\beta(C),\\
&\beta(A\cup C)=\max\{\beta(A),\beta(C)\},\\
&\beta(\overline A)=\beta(A),\\
&\beta(aA+b)=|a|\beta(A),\\
&\beta(A+C)\le\beta(A)+\beta(C),
\end{aligned}
$$
其中 $a$ 为标量、$b$ 为固定向量，$A+C=\{x+y:x\in A,y\in C\}$。前两式来自覆盖的限制与合并。对 $\chi$，有限开球覆盖 $A$ 后，$\overline A$ 包含于相应有限闭球之并，将半径任意略微增大即得开球覆盖；反向由单调性得。对 $\alpha$，各覆盖集取闭包不增大直径，且有限个闭集的并为闭集，故仍覆盖 $\overline A$，反向同样由单调性。若 $a\ne0$，由映射 $x\mapsto ax+b$ 及其逆分别将覆盖半径或直径乘以 $|a|$ 及 $1/|a|$，得缩放等式；若 $a=0$，所得集合为空集或单点集，指标均为零。关于 Minkowski 和，若任一集合为空则不等式成立；否则将两个有限覆盖逐对作 Minkowski 和，球覆盖的和包含于半径为两半径之和、中心为两中心之和的球，直径覆盖的和的直径则不超过直径之和。对可行的覆盖尺度取下确界，得到次可加性。

设 $Y$ 为 Banach 空间。对于 $\alpha$，若映射 $T:A\to Y$ 为 $K$-Lipschitz，则将有限直径覆盖与 $A$ 相交后取像，得到 $\alpha(TA)\le K\alpha(A)$。对于 $\chi$，当 $T:X\to Y$ 在整个空间上为 $K$-Lipschitz 时，以有限覆盖球心的像为中心即可得到 $\chi(TA)\le K\chi(A)$（$K=0$ 时像为空集或单点集；$K>0$ 时直接乘覆盖半径）。若 $T$ 仅定义于 $A$ 或其包含域上，外部球心的像未必有定义；由比较不等式仍可得 $\chi(TA)\le\alpha(TA)\le K\alpha(A)\le2K\chi(A)$。

## 135.3 非紧性指标的闭凸包不变性

**定理。** 对任意有界非空 $A\subset X$，
$$
\chi(\overline{\operatorname{conv}}A)=\chi(A),\qquad
\alpha(\overline{\operatorname{conv}}A)=\alpha(A).
$$

先证明 $\chi$ 的等式。若 $A$ 由有限个半径为 $r$、中心为 $x_i$ 的开球覆盖，对任意有限凸组合 $\sum_j t_ja_j$，可为各项选取相应球心 $c_j$，使
$$
\left\|\sum_jt_ja_j-\sum_jt_jc_j\right\|
\le\sum_jt_j\|a_j-c_j\|<r.
$$
有限个球心的凸包在有限维空间中紧（为有限单纯形的连续像），可由有限个半径为 $\epsilon$ 的球覆盖，所以 $\operatorname{conv}A$ 被有限个半径为 $r+\epsilon$ 的球覆盖。令覆盖尺度趋近 $\chi(A)$ 并利用闭包不变性及单调性，便得等式。

对于 $\alpha$，取 $A$ 的有限覆盖子集 $A_i$，各子集非空且直径不超过 $\delta$；允许重叠，无须构成分割。对 $\operatorname{conv}A_i$ 中任意两点，写成凸组合 $p=\sum t_ja_j, q=\sum u_kb_k$，则
$$
\|p-q\|=\left\|\sum_{j,k}t_ju_k(a_j-b_k)\right\|\le\delta.
$$
故每个凸包的直径仍不超过 $\delta$。若 $A$ 包含于半径 $R$ 球（以原点为中心），每个凸包也在其闭球内。任意 $\operatorname{conv}A$ 中的点可写成 $\sum_{i=1}^N\lambda_i v_i$，$v_i\in\operatorname{conv}A_i$、$\lambda$ 属于有限维概率单纯形（将其凸组合中的各原始点按所选覆盖集分组；权重为零者任取一个代表点）。对固定 $\lambda$，集合 $\sum_i\lambda_i\operatorname{conv}A_i$ 的直径不超过 $\sum_i\lambda_i\delta=\delta$。

由于单纯形紧，选有限个权重向量 $\mu^{(\ell)}$ 构成 $\ell^1$ 范数下的 $\epsilon$ 网。将 $\lambda$ 替换成附近的 $\mu^{(\ell)}$ 时，保持同一组 $v_i$，所得误差至多 $R\epsilon$。因此 $\operatorname{conv}A$ 包含于有限个直径不超过 $\delta+2R\epsilon$ 的集合中：即各固定权重 Minkowski 集的 $R\epsilon$ 邻域。令 $\epsilon\to0$、$\delta\downarrow\alpha(A)$ 得 $\alpha(\operatorname{conv}A)\le\alpha(A)$。利用闭包不变性与反向包含关系得到等式。证毕。作为推论，Banach 空间中相对紧集的闭凸包仍紧，因为非紧性指标为零且闭凸包闭。

## 135.4 有限维逼近与线性算子的本质范数

对非空有界 $A$，有
$$
\boxed{\chi(A)=\inf_{\dim F<\infty}\sup_{x\in A}\operatorname{dist}(x,F)}
$$
其中 $F$ 为线性子空间。若 $A$ 被有限半径 $r$ 球覆盖，球心张成的有限维空间给距离上界 $r$，从而右边不大于左边。反向，若到某有限维 $F$ 的距离一致不超过 $r$，对每个 $x$ 取 $v_x\in F$ 使 $\|x-v_x\|<r+\epsilon$。因 $A$ 有界，$v_x$ 有共同范数上界，有限维内可用有限 $\epsilon$ 网覆盖这些 $v_x$，所以 $A$ 有有限 $r+2\epsilon$ 覆盖。对逼近误差取极限即得等式。

令 $T:X\to H$ 为有界线性算子，$H$ 是 Hilbert 空间，$B_X$ 为单位闭球。定义本质范数
$$
\|T\|_{\mathrm{ess}}=\inf_{K:X\to H\ \text{紧线性}}\|T-K\|.
$$
对有限维 $F\subset H$，由正交投影 $P_F$ 的最佳逼近性质， $\sup_{\|x\|\le1}\operatorname{dist}(Tx,F)=\|(I-P_F)T\|$。故以有限秩算子 $P_FT$ 逼近，得 $\|T\|_{\mathrm{ess}}\le\chi(TB_X)$。反向，对任意紧 $K$ 有 $TB_X\subset KB_X+(T-K)B_X$，于是
$$
\chi(TB_X)\le\chi(KB_X)+\chi((T-K)B_X)\le0+\|T-K\|.
$$
取下确界给
$$
\boxed{\|T\|_{\mathrm{ess}}=\chi(TB_X).}
$$
该论证使用 Hilbert 值域的正交投影，不能据此推出任意 Banach 值域的等号。

例如 $H=\ell^2$，有界对角算子 $Te_j=c_je_j$，其中 $\sup_j|c_j|<\infty$。令 $T_N$ 保留前 $N$ 个对角元，则 $\|(T-T_N)x\|^2=\sum_{j>N}|c_j|^2|x_j|^2\le(\sup_{j>N}|c_j|)^2\|x\|^2$，考察各 $e_j$ 得 $\|T-T_N\|=\sup_{j>N}|c_j|$，故本质范数不超过 $\limsup_j|c_j|$。任取紧线性算子 $K$，由 $e_j\rightharpoonup0$ 得 $Ke_j\rightharpoonup0$；若其范数不趋零，则可选范数有正下界的子列，并由紧性取得范数收敛子列，极限必为零，与正下界矛盾。于是 $\|Ke_j\|\to0$，故 $\|T-K\|\ge\limsup_j\|(T-K)e_j\|\ge\limsup_j|c_j|$。由本质范数公式 $\chi(TB_H)=\|T\|_{\mathrm{ess}}=\limsup_j|c_j|$。特别地，无限维 $\ell^2$ 的闭单位球的 Hausdorff 非紧性指标等于一。

## 习题

<div data-mb-exercise="ch135-ex01">

证明两种指标的比较界、闭包及有限并不变性，说明指标为零与相对紧的等价性。

</div>
<div data-mb-exercise="ch135-ex02">

证明两种指标的 Minkowski 和上界与闭凸包不变性，说明直径覆盖需要有限权重网的原因。

</div>
<div data-mb-exercise="ch135-ex03">

在 $\ell^2$ 中令 $A=\{e_n:n\ge1\}$。证明 $\chi(A)=1$ 而 $\alpha(A)=\sqrt2$。

</div>
<div data-mb-exercise="ch135-ex04">

证明有限维子空间距离公式，并由此证明 Hilbert 值域算子的本质范数等于单位球像的 Hausdorff 非紧性指标。

</div>
<div data-mb-exercise="ch135-ex05">

若 $\ell^2$ 上对角线 $c_{2j}=1/j$、$c_{2j-1}=(-1)^j(1/2+1/j)$，计算本质范数并判断紧性。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十五章)
