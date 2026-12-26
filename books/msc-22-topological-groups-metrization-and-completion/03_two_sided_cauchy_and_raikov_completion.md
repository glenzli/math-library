# 第三章　双侧 Cauchy 序列与 Raĭkov 完备化

在自然数的置换群上，一列置换可以在每个固定输入处逐渐稳定，却让某个固定输出的原像不断向后移动。这样得到的逐点极限可能已经不是置换。为了作一个仍有群运算的完备化，需要同时控制元素和逆元素的靠近。对于可度量拓扑群，这两项控制可以放在同一个度量里，再从 Cauchy 序列构造完备群。

## 3.1 乘积为何仍是双侧 Cauchy

令 $G$ 为 Hausdorff 可度量拓扑群。由[第二章](02_birkhoff_kakutani_invariant_metrics.md)取相容左不变度量 $d_L$，并令
$$
d_R(x,y)=d_L(x^{-1},y^{-1}),\qquad
\Delta(x,y)=d_L(x,y)+d_R(x,y).
$$
$\Delta$ 是相容度量，而且它的 Cauchy 序列恰是双侧 Cauchy 序列。这里双侧 Cauchy 的意思是，对[第一章](01_identity_neighbourhoods_and_group_uniformities.md)的每个单位邻域 $U$，存在 $N$ 使 $m,n\ge N$ 时 $x_m^{-1}x_n$、$x_mx_n^{-1}$ 都属于 $U$。等价性来自 $d_L,d_R$ 分别衡量这两个差值到单位的距离。反转序列中的每一项会交换两个条件，所以不会破坏双侧 Cauchy 性。

逐项相乘时出现共轭，其中共轭因子沿序列移动。需要先说明一个 Cauchy 尾段的这些共轭可以用同一个小邻域控制。

**引理 3.1（Cauchy 尾段的共轭控制）。** 若 $(a_n)$ 双侧 Cauchy，则对每个单位邻域 $U$，存在对称开单位邻域 $V$ 和指标 $n_0$，使 $n\ge n_0$ 时
$$
a_n^{-1}Va_n\subseteq U,\qquad a_nVa_n^{-1}\subseteq U .
$$

**证明。** 取对称开单位邻域 $W$ 使 $W^3\subseteq U$。由双侧 Cauchy 性，取 $n_0$ 使对所有 $n\ge n_0$ 都有 $a_{n_0}^{-1}a_n\in W$ 与 $a_na_{n_0}^{-1}\in W$。写 $a=a_{n_0}$，并选
$$
V=(aWa^{-1})\cap(a^{-1}Wa).
$$
由 $a_n=a v_n$（$v_n\in W$）和 $a^{-1}Va\subseteq W$，有 $a_n^{-1}Va_n=v_n^{-1}(a^{-1}Va)v_n\subseteq W^3$。由 $a_n=w_n a$（$w_n\in W$）和 $aVa^{-1}\subseteq W$，又有 $a_nVa_n^{-1}=w_n(aVa^{-1})w_n^{-1}\subseteq W^3$。这给出两个包含。

**命题 3.2（双侧 Cauchy 序列可逐项相乘）。** 若 $(x_n)$、$(y_n)$ 双侧 Cauchy，则 $(x_n y_n)$ 也是双侧 Cauchy。

**证明。** 对任一单位邻域 $U$，取对称开单位邻域 $W$ 使 $W^2\subseteq U$。两个差值可分别重写为
$$
\begin{aligned}
(x_m y_m)^{-1}(x_ny_n)&=
   \big(y_m^{-1}(x_m^{-1}x_n)y_m\big)(y_m^{-1}y_n),\\
(x_m y_m)(x_ny_n)^{-1}&=
   \big(x_m(y_my_n^{-1})x_m^{-1}\big)(x_mx_n^{-1}).
\end{aligned}
$$
对第一式，用引理 3.1 控制 $y_m^{-1}$ 对一份足够小的邻域的共轭。取 $m,n$ 充分大，由 $x_m^{-1}x_n$ 属于那份邻域，第一个因子在 $W$ 内，第二个因子也最终在 $W$ 内。对第二式，用引理控制 $x_m$ 的共轭，再由 $y_my_n^{-1}$、$x_mx_n^{-1}$ 的 Cauchy 条件得到两个因子也最终都在 $W$ 内。两式都落入 $W^2\subseteq U$。

## 3.2 在等价类上延拓群运算

令 $\overline G$ 是度量空间 $(G,\Delta)$ 的通常完备化。它的元素可记为 Cauchy 序列的等价类 $[(x_n)]$，其中等价意味着 $\Delta(x_n,x_n')\to0$。完备化距离为 $\overline\Delta([(x_n)],[(y_n)])=\lim_n\Delta(x_n,y_n)$。以常值序列将 $G$ 视为 $\overline G$ 的稠密度量子空间。

**定理 3.3（可度量拓扑群的双侧完备化）。** 逐项相乘和求逆在 $\overline G$ 上定义拓扑群运算，且 $G\to\overline G$ 是稠密的拓扑群嵌入。$\overline\Delta$ 的度量一致结构是该群的双侧一致结构。

**证明。** 命题 3.2 保证乘积序列 Cauchy。若 $(x_n)\sim(x'_n)$、$(y_n)\sim(y'_n)$，则分别把两组序列成对交织，得到两个双侧 Cauchy 序列。这是因为各组内部 Cauchy，而同指标的距离趋零，混合指标间可用三角不等式经过同指标比较。交织序列逐项相乘仍 Cauchy，其奇、偶项分别为 $x_ny_n$ 和 $x'_ny'_n$，所以这两组乘积等价。因此乘法与代表元无关。求逆交换 $d_L,d_R$，故是 $\Delta$ 的等距映射，也尊重等价。群公理逐项成立，常值序列的嵌入保群运算。

求逆在完备化上仍等距。为检验乘法连续，设 $A_n\to A$、$B_n\to B$ 是 $\overline G$ 中的序列。对每个 $n$，从 $A_n,B_n$ 的代表序列取同一个足够靠后的指标，选出 $a_n,b_n\in G$，使它们到 $A_n,B_n$ 的距离以及 $a_nb_n$ 到 $A_nB_n$ 的距离都小于 $1/n$。第三个条件可同时满足，因为代表序列的逐项积代表 $A_nB_n$。于是 $a_n\to A$、$b_n\to B$，所以 $(a_n),(b_n)$ 分别代表 $A,B$，从而 $a_nb_n\to AB$。再用 $\overline\Delta(a_nb_n,A_nB_n)<1/n$ 得 $A_nB_n\to AB$。在度量空间中序列连续性即连续性，因此乘法连续。

最后令 $\ell(g)=d_L(e,g)$，由左不变性和对称性有 $\ell(g^{-1})=\ell(g)$。对 $G$ 中的点，
$$
\Delta(e,g)=2\ell(g),\qquad
\Delta(x,y)=\ell(x^{-1}y)+\ell(xy^{-1}).
$$
在 $\overline G$ 中置 $\bar\ell(Z)=\overline\Delta(e,Z)/2$。由于运算已经证明连续，且 $G\times G$ 在 $\overline G\times\overline G$ 中稠密，第二个等式延伸为
$$
\overline\Delta(X,Y)=\bar\ell(X^{-1}Y)+\bar\ell(XY^{-1}).
$$
若两个差值都在 $\overline\Delta$ 的单位开球 $B(e,r)$ 中，右边小于 $r$。反过来若 $\overline\Delta(X,Y)<r$，两个差值各在 $B(e,2r)$ 中。因此度量的一致结构与双侧一致结构相同。

## 3.3 完备性及延拓的连续性

延拓的目标群可以不是度量空间。空间上的真滤子是一族子集，这一族非空、不含空集，并对有限交与向上包含封闭。在拓扑群 $H$ 上，称一个真滤子为双侧 Cauchy，如果对每个单位邻域 $U$，它都有一个成员 $F$，使任意 $x,y\in F$ 满足 $x^{-1}y,xy^{-1}\in U$。若每个这样的滤子都收敛，就称 $H$ 为 Raĭkov 完备。收敛于一个点指滤子含有该点的每个邻域。双侧 Cauchy 序列的尾集生成双侧 Cauchy 滤子。

上节构造的 $\overline G$ 确实 Raĭkov 完备。因为 $\overline\Delta$ 诱导双侧一致结构，对任意双侧 Cauchy 滤子可选成员 $F_n$，使其直径小于 $2^{-n}$。把它们逐次取有限交使 $F_n$ 嵌套，再各选 $x_n\in F_n$。该序列按 $\overline\Delta$ 是 Cauchy，故收敛到某个 $X$。给定 $X$ 的任一开球，充分大的 $F_n$ 因为包含靠近 $X$ 的 $x_n$ 且直径很小，整个落在这个球里。这就给出了滤子的收敛。因此称此构造为可度量情形的 Raĭkov 完备化。

**定理 3.4（连续同态的唯一延拓）。** 若 $G$ 如上，$H$ 是任意 Hausdorff Raĭkov 完备拓扑群，则任何连续同态 $f:G\to H$ 唯一延拓为连续同态 $\bar f:\overline G\to H$。

**证明。** 由第一章的点对条件或直接用 $f(x^{-1}y)=f(x)^{-1}f(y)$ 等式，知 $f$ 把双侧 Cauchy 序列送到双侧 Cauchy 序列。因此 $f(x_n)$ 的尾滤子在 $H$ 中收敛，定义 $\bar f([(x_n)])=\lim_n f(x_n)$。若两列等价，它们的交织仍双侧 Cauchy，其像收敛到同一个点。两个子列随它收敛，且 $H$ Hausdorff，所以定义良定。由乘法的连续性，$\bar f$ 保持乘法，并显然延拓 $f$。

对任一单位开邻域 $U$（在 $H$ 中），取对称开单位邻域 $V$ 使 $V^2\subseteq U$。有 $\overline V\subseteq V^2$，因为若 $h\in\overline V$，则开集 $hV$ 含 $h$，故遇到 $V$，从而 $h\in VV^{-1}=V^2$。由 $f$ 在单位处连续，选 $\epsilon>0$ 使 $f$ 将 $G$ 中的 $\Delta$ 球 $B(e,\epsilon)$ 送入 $V$。若 $X\in\overline G$ 且 $\overline\Delta(e,X)<\epsilon/2$，则代表 $X$ 的序列最终落入 $B(e,\epsilon)$，所以 $\bar f(X)\in\overline V\subseteq U$。故 $\bar f$ 在单位处连续，由平移得处处连续。唯一性来自 $G$ 稠密且 $H$ Hausdorff。

**例题 3.5（单侧极限丢失了满射性）。** 对 $\mathbb N_0=\{0,1,2,\ldots\}$ 的置换群取点态拓扑，即以规定有限多个值为开集基。两道置换的复合在有限个输入处的值只依赖两个分量各自的有限个值，且要使逆置换在 $i$ 处取 $j$，只需原置换在 $j$ 处取 $i$。所以乘法与求逆连续。相容左不变度量为
$$
d_L(s,t)=\sum_{i\ge0}2^{-i-1}\mathbf 1_{\{s(i)\ne t(i)\}} .
$$
左复合一个置换不改变任何坐标是否相等。固定有限多个坐标可使这个距离任意小，反过来距离足够小也会固定任一指定的有限组坐标。

令 $\sigma_n$ 在 $0,\ldots,n$ 上作一圈循环 $0\mapsto1\mapsto\cdots\mapsto n\mapsto0$，固定其余点。对每个固定 $i$，最终有 $\sigma_n(i)=i+1$，所以它关于 $d_L$ 是 Cauchy，逐点极限是没有满射到 $0$ 的右移。但是 $\sigma_n^{-1}(0)=n$，逆序列在第零坐标上始终变化，所以 $(\sigma_n)$ 不关于 $d_R$ Cauchy。这说明为何完备化构造要同时控制原序列和逆序列。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（有理数的两侧给出同一个完备化）。** 在加法群 $\mathbb Q$ 上取通常距离作 $d_L$。求 $d_R$、$\Delta$，并辨认其 Raĭkov 完备化及嵌入。说明双侧 Cauchy 在任意阿贝尔群中为何等同于左 Cauchy。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（单侧完备化包含哪些映射）。** 在例题 3.5 中，证明每个 $d_L$-Cauchy 置换序列的逐点极限都是单射，而任一单射 $\mathbb N_0\to\mathbb N_0$ 都是某个这种序列的逐点极限。说明不同单射不会代表同一个完备化点。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（滤子的聚点与极限）。** 称 $x$ 为滤子的聚点，如果 $x$ 的每个邻域都与滤子的每个成员相交。证明双侧 Cauchy 滤子若有聚点 $x$，就收敛于 $x$。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（辨认一个已知的稠密嵌入）。** 设 $H$ 为可度量的 Hausdorff Raĭkov 完备群，$G$ 是它的稠密子群并取子空间拓扑。证明 $H$ 就是 $G$ 的 Raĭkov 完备化。可先在 $H$ 选相容的左不变度量，再限制到 $G$。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（余数拓扑的完备化）。** 在加法群 $\mathbb Z$ 上规定 $p^n\mathbb Z$（$n\ge1$）构成零的邻域基，其中 $p$ 是素数。证明其 Raĭkov 完备化是 $\varprojlim_n\mathbb Z/p^n\mathbb Z$，并说明一个 Cauchy 序列在第 $n$ 个坐标对应怎样的余数。

</div>
