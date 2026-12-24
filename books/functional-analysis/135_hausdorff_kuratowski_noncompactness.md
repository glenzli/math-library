# 第一百三十五章 Hausdorff 与 Kuratowski 非紧性指标、凸包及本质范数

前两章使用平移和尾部约束判别函数族的相对紧致性，并研究紧性的插值传递。但在分析非线性问题时，映射的像可能并非紧集，仍然比原来的集合更接近紧集。为了表达这种定量改进，需要一个对任意有界集合定义的非紧性数值。本章从有限覆盖构造两个常用指标，证明它们对闭包、凸包和 Minkowski 运算的稳定性，并说明其中一个指标怎样精确计算 Hilbert 值域线性算子的本质范数。

## 135.1 两种有限覆盖半径

令 $X$ 为 Banach 空间（实或复），$A\subset X$ 为有界非空集合。定义 Hausdorff 非紧性指标
$$
\chi(A)=\inf\{r>0:A\subset\bigcup_{j=1}^N B(x_j,r)
\text{ 对某有限 }N,\ x_j\in X\}.
$$
这里球心可在整个 $X$ 中，不限制在 $A$，且 $B$ 表示开球。另定义 Kuratowski 指标
$$
\alpha(A)=\inf\{\delta>0:A\subset\bigcup_{j=1}^N A_j,\;
\operatorname{diam}A_j\le\delta,\ N<\infty\}.
$$
允许非空覆盖集用 $A$ 的子集代替。空集约定两个指标均为零。它们对有界集有限，因为一个足够大球或 $A$ 本身即可覆盖。若球半径小于 $r$，球与 $A$ 的交集直径不超过 $2r$；反向若每个覆盖集直径不超过 $\delta$，从每个非空覆盖集选一点作中心，则它包含在半径 $\delta+\epsilon$ 的开球内。因此
$$
\boxed{\chi(A)\le\alpha(A)\le2\chi(A).}
$$
$\chi(A)=0$ 恰表示全有界：对于任意半径存在有限覆盖。Banach 空间完备，故这又等价于 $\overline A$ 紧；通过二者比较，同样等价于 $\alpha(A)=0$。尽管两个指标的零点相同，正值并不一定相同。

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
其中 $a$ 为标量、$b$ 为固定向量，$A+C=\{x+y:x\in A,y\in C\}$。前两式来自限制覆盖和合并两份有限覆盖。闭包性质：对于 $\chi$，有限开球覆盖 $A$ 后，闭包含在有限闭球之并，稍放大半径为开球即可；对于 $\alpha$，有限覆盖集分别取闭包，直径不增加，且有限并的闭性给覆盖 $\overline A$。缩放和平移不改变覆盖的结构，距离改变乘数 $|a|$；$a=0$ 时集合退化为一点（空集另行约定），亦得等式。对和运算，将两份有限覆盖逐对相加，球半径之和或直径之和给新的覆盖尺度，再对可用覆盖尺度取下确界得上式。

对于 $\alpha$，若映射 $T:A\to Y$ 是 $K$-Lipschitz，则 $\alpha(TA)\le K\alpha(A)$，因为直径在作用下至多乘 $K$。对于 $\chi$，当 $T:X\to Y$ 在整个空间上 $K$-Lipschitz 时，同样 $\chi(TA)\le K\chi(A)$，用球心的像即可。若 $T$ 只定义在 $A$ 或其包含域上，外部球心的像未定义，不能照搬后一条；从 $\alpha$ 比较仍可得到 $\chi(TA)\le2K\chi(A)$。这种区别在使用 Hausdorff 指标处理非线性定义域时不可忽略。

## 135.3 闭凸包不改变非紧性

**定理。** 对任意有界非空 $A\subset X$，
$$
\chi(\overline{\operatorname{conv}}A)=\chi(A),\qquad
\alpha(\overline{\operatorname{conv}}A)=\alpha(A).
$$

先看 $\chi$。若 $A$ 被有限半径 $r$ 的开球中心 $x_i$ 覆盖，任意有限凸组合 $\sum_j t_ja_j$ 可选对应中心 $c_j$，使
$$
\left\|\sum_jt_ja_j-\sum_jt_jc_j\right\|
\le\sum_jt_j\|a_j-c_j\|<r.
$$
有限中心的凸包在有限维空间中紧（为有限单纯形的连续像），能被有限 $\epsilon$ 球覆盖，所以 $\operatorname{conv}A$ 被有限半径 $r+\epsilon$ 球覆盖。令参数逼近 $\chi(A)$ 并利用闭包不变性及单调性，便得等式。

对于 $\alpha$，将 $A$ 划入有限个非空覆盖子集 $A_i$，每个直径不超过 $\delta$；可交叠，不要求分割。对于任意两个 $\operatorname{conv}A_i$ 中的点，写成凸组合 $p=\sum t_ja_j, q=\sum u_kb_k$，则
$$
\|p-q\|=\left\|\sum_{j,k}t_ju_k(a_j-b_k)\right\|\le\delta.
$$
故每个凸包仍直径不超过 $\delta$。若 $A$ 包含于半径 $R$ 球（以原点为心），每个凸包也在其闭球内。任意 $\operatorname{conv}A$ 中的点可写成 $\sum_{i=1}^N\lambda_i v_i$，$v_i\in\operatorname{conv}A_i$、$\lambda$ 属于有限维概率单纯形（将其凸组合中的原元素按所属覆盖集分组；权重为零者任取一个代表）。对固定 $\lambda$，集合 $\sum_i\lambda_i\operatorname{conv}A_i$ 的直径不超过 $\sum_i\lambda_i\delta=\delta$。

由于单纯形紧，选有限个权重向量 $\mu^{(\ell)}$ 形成 $\ell^1$ 范数小于 $\epsilon$ 的网。将 $\lambda$ 替换成附近的 $\mu^{(\ell)}$ 时，同一组 $v_i$ 给误差至多 $R\epsilon$。因此 $\operatorname{conv}A$ 落在有限个直径不超过 $\delta+2R\epsilon$ 的集合中：即各固定权重 Minkowski 集的 $R\epsilon$ 邻域。令 $\epsilon\to0$、$\delta\downarrow\alpha(A)$ 得 $\alpha(\operatorname{conv}A)\le\alpha(A)$。闭包与反向包含给等式。证毕。作为推论，Banach 空间中相对紧集的闭凸包仍紧，因为非紧性指标为零且闭凸包闭。

## 135.4 有限维逼近与线性算子的本质范数

对非空有界 $A$，有
$$
\boxed{\chi(A)=\inf_{\dim F<\infty}\sup_{x\in A}\operatorname{dist}(x,F)}
$$
其中 $F$ 为线性子空间。若 $A$ 被有限半径 $r$ 球覆盖，中心所张成的有限维空间给距离上界 $r$，从而右边不大于左边。反向，若到某有限维 $F$ 的距离统一不超过 $r$，对每个 $x$ 取 $v_x\in F$ 使 $\|x-v_x\|<r+\epsilon$。因 $A$ 有界，$v_x$ 有共同范数上界，有限维内可用有限 $\epsilon$ 网覆盖这些 $v_x$，所以 $A$ 有有限 $r+2\epsilon$ 覆盖。取极限得等式。

令 $T:X\to H$ 为有界线性算子，$H$ 是 Hilbert 空间，$B_X$ 为单位闭球。定义本质范数
$$
\|T\|_{\mathrm{ess}}=\inf_{K\ \text{紧}}\|T-K\|.
$$
对有限维 $F\subset H$，正交投影 $P_F$ 使 $\sup_{\|x\|\le1}\operatorname{dist}(Tx,F)=\|(I-P_F)T\|$。因此用有限秩算子 $P_FT$ 作比较，得 $\|T\|_{\mathrm{ess}}\le\chi(TB_X)$。反向，对任意紧 $K$ 有 $TB_X\subset KB_X+(T-K)B_X$，于是
$$
\chi(TB_X)\le\chi(KB_X)+\chi((T-K)B_X)\le0+\|T-K\|.
$$
取下确界给
$$
\boxed{\|T\|_{\mathrm{ess}}=\chi(TB_X).}
$$
该论证使用 Hilbert 值域的正交投影，不能未经额外条件推广为任意 Banach 值域的等号。

例如 $H=\ell^2$，对角算子 $Te_j=c_je_j$，$\sup_j|c_j|<\infty$。截断前 $N$ 项得有限秩近似，误差界 $\sup_{j>N}|c_j|$；任意紧 $K$ 有 $\|Ke_j\|\to0$（标准正交列弱趋零，紧像的任意收敛子列只能范数趋零），所以 $\|T-K\|\ge\limsup_j\|(T-K)e_j\|\ge\limsup_j|c_j|$。因此 $\chi(TB_H)=\limsup_j|c_j|$。特别恒等算子在无限维 $\ell^2$ 上的单位球非紧性半径恰为一。

## 习题

<div data-mb-exercise="ch135-ex01">

证明两种指标的比较界、闭包及有限并不变性，说明为什么指标为零等价于相对紧。

</div>
<div data-mb-exercise="ch135-ex02">

证明两种指标的 Minkowski 和上界与闭凸包不变性，尤其解释直径覆盖需要有限权重网的原因。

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
