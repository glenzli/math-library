# 第二十章　为什么粘起来的空间需要检查对角线

把两条仿射直线的去原点部分用恒等映射粘起来，会得到一个有两个原点的概形。用同一条带参数的曲线趋近原点，两个原点都能作极限。把其中一张图的坐标反过来，以倒数粘合，却得到只有一个合适极限的射影直线。区分这两种粘合，不必追踪所有曲线；只需看表示「两点相同」的对角线是否闭。

## 20.1　从等式的泛性质到对角线

沿用[第五章](05_morphisms_of_affine_schemes.md)的仿射反向对应和[第八章](08_finite_morphisms_and_integral_elements.md)的纤维。纤维积 $X\times_S Y$ 表示这样一对态射：从同一概形到 $X,Y$，且到 $S$ 的复合相同。若三者都是仿射，仿射反向对应和张量积的泛性质给出
$$
\operatorname{Spec}A\times_{\operatorname{Spec}R}\operatorname{Spec}B
=\operatorname{Spec}(A\otimes_R B).
$$
可在三个概形的仿射开图上先做这个构造，再用[第六章](06_gluing_schemes_and_projective_line.md)粘合：把任一因子换成开子概形，所求空间就限制为相应投影的开逆像。在主开上这正是
$$
(A\otimes_R B)_{a\otimes1}\cong A_a\otimes_R B.
$$
在一般开重叠上取主开覆盖、逐块使用同一泛性质，就能唯一沿重叠拼合。对任意测试概形，也可先对它取仿射覆盖再粘合构造的态射，所以泛性质不限于仿射测试对象。

**定义 20.1（分离态射）。** 设 $f:X\to S$ 是概形态射。相对对角态射 $\Delta_{X/S}:X\to X\times_S X$ 由两个恒等态射确定。若 $\Delta_{X/S}$ 是闭浸入，就称 $f$ 为分离态射。这里的闭是纤维积内的概形条件，并不是要求所有素谱作为拓扑空间都是 Hausdorff。

用一次局部代数把[第七章](07_closed_subschemes_and_nilpotent_structure.md)的闭浸入判据补充完整。闭浸入在目标开覆盖上可检验：闭像、到闭像的同胚和茎的满射都可以逐开集核对。

**引理 20.2（闭浸入到仿射概形）。** 若 $i:Z\hookrightarrow\operatorname{Spec}A$ 是闭浸入，则存在理想 $I\subseteq A$，使 $i$ 同构于 $\operatorname{Spec}(A/I)\to\operatorname{Spec}A$。

**证明。** 先设 $Z=\operatorname{Spec}B$。若 $\mathfrak p$ 不在闭像中，则也没有像内的素理想包含于 $\mathfrak p$，于是 $B\otimes_A A_{\mathfrak p}$ 无素理想、为零环。若 $\mathfrak p$ 在闭像中，记其唯一逆像为 $\mathfrak q$。由于到闭像的同胚保持专门化，从 $\mathfrak p$ 的各个一般化点拉回来的素理想都包含于 $\mathfrak q$。所以 $B\otimes_A A_{\mathfrak p}$ 的唯一极大理想来自 $\mathfrak q$，这个环已经是 $B_{\mathfrak q}$。此时 $A_{\mathfrak p}\to B\otimes_A A_{\mathfrak p}$ 就是茎上的满射。故 $A\to B$ 的余核在每个素理想局部化后都是零，其本身也是零：一个非零余核元素在包含其湮灭理想的极大理想处仍非零。于是 $A\to B$ 满射。

对一般 $Z$，由于它同胚于闭像，任取像内一点，可选主开 $D(g)$，使其逆像包含在 $Z$ 的某个仿射开图里；这里的逆像是该仿射开图上 $g$ 的主开，故仍仿射。闭像外的点可用无逆像的主开覆盖。取有限个这样的 $D(g_\ell)$ 覆盖 $\operatorname{Spec}A$，在其上由前半证明得到理想 $I_\ell\subseteq A_{g_\ell}$，限制到重叠时相同。令 $I$ 是所有在每个局部化都落进相应 $I_\ell$ 的元素。要证明 $I_{g_j}=I_j$，取 $a/g_j^s\in I_j$；对每个 $\ell$，在重叠上它落入 $I_\ell$ 的局部化，故乘足够多次 $g_j$ 可使 $a$ 在 $A_{g_\ell}$ 落入 $I_\ell$。取有限多个指数的最大值，得到 $g_j^N a\in I$，所以原分式属于 $I_{g_j}$。因而 $\operatorname{Spec}(A/I)$ 与 $Z$ 的所有这些仿射图及过渡相同，所求同构成立。

## 20.2　用两张仿射图实际检查分离性

**命题 20.3（交集判据）。** 设 $S=\operatorname{Spec}R$，且 $X$ 由仿射开 $U_i=\operatorname{Spec}A_i$ 覆盖。$X\to S$ 分离，当且仅当对每对 $i,j$，交集 $U_i\cap U_j$ 仿射，且两个限制映射诱导的同态
$$
A_i\otimes_R A_j\longrightarrow\Gamma(U_i\cap U_j,\mathcal O_X),
\qquad a\otimes b\longmapsto a|_{U_i\cap U_j}\,b|_{U_i\cap U_j}
\tag{20.1}
$$
满射。

**证明。** $U_i\times_S U_j$ 覆盖 $X\times_S X$，并且由对角态射的定义，它在 $X$ 中的逆像是 $U_i\cap U_j$。限制后的对角态射正对应 (20.1)。闭浸入是目标局部的，于是由引理 20.2 和第七章的商环构造得到等价条件。特别地，每个仿射概形到仿射底的态射都分离：只需一张图，乘法 $A\otimes_R A\to A$ 满射，因为 $a$ 是 $a\otimes1$ 的像。

**例 20.4（同一交集，两种粘法）。** 过域 $k$ 取两张直线图，坐标分别为 $x,y$。用 $y=x^{-1}$ 粘合，交集为 $\operatorname{Spec}k[x,x^{-1}]$，(20.1) 把 $x,y$ 分别送至 $x,x^{-1}$，所以满射，核是 $(xy-1)$；这给出射影直线的分离性。改用 $y=x$ 粘合，交集仍同构于 $\operatorname{Spec}k[x,x^{-1}]$，但环同态的像只有 $k[x]$，不含 $x^{-1}$，故双原点直线不分离。几何上，混合两图的对角线只包含 $x=y\ne0$ 的点，闭包却含 $x=y=0$，后者对应两个不同的原点。

## 20.3　换底、复合和极限的唯一性

**命题 20.5。** 分离态射在任意换底下仍分离，两条分离态射的复合也分离。

**证明。** 闭浸入在换底下保持，因为在仿射图中，$A\to A/I$ 的换底仍为商映射 $A'\to A'/IA'$。闭浸入也能复合；这在闭像嵌入和茎满射的定义中可直接读出。$\Delta_{X/S}$ 换底后是 $X\times_S S'$ 相对 $S'$ 的对角态射，故分离性保持。对分离的 $X\to Y\to S$，将 $X\to X\times_S X$ 分解为
$$
X\xrightarrow{\Delta_{X/Y}}X\times_Y X\longrightarrow X\times_S X.
$$
后一个态射是沿 $X\times_S X\to Y\times_S Y$ 拉回 $\Delta_{Y/S}$ 得到的闭浸入。故复合对角也是闭浸入。

**推论 20.6（极限若存在则唯一）。** 若 $X\to S$ 分离，$T$ 是约化概形，且两个 $S$-态射 $T\to X$ 在同一稠密开子概形上一致，则它们在 $T$ 上一致。

**证明。** 由这两个态射构造 $T\to X\times_S X$，拉回对角态射，得到两者相等处的闭子概形。它含稠密开集，因此闭像是整个 $T$。按引理 20.2，局部定义理想包含在每个素理想中，只能由幂零元组成；$T$ 约化，故理想为零。这样 $T$ 的整个态射因子都落进对角线，两态射确实相同，而不只是点像相同。

例如令 $T=\operatorname{Spec}k[[t]]$，同一个泛点 $\operatorname{Spec}k((t))\to X$ 有两个延伸时，两者在稠密开 $D(t)$ 一致。分离性排除了这种歧义；双原点直线的两张图各自用参数 $t$ 就给出两个不同延伸。至于某个泛点是否能延伸，是另一个问题，将在[下一章](21_projective_spaces_and_universal_closedness.md)看到一个由射影空间提供的直接构造。

进一步阅读：[The Stacks Project：Separation axioms](https://stacks.math.columbia.edu/tag/01KH)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 对 $X=\operatorname{Spec}(k[u]/(u^2))$，写出 $X\times_k X$ 的坐标环和对角态射的定义理想。为什么只看这个纤维积的点数不足以读出该理想？

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 两张直线图沿 $y=\lambda/x$ 粘合，其中 $\lambda\in k^\times$。写出混合图上的对角理想，证明该概形是分离的，并显式把它认成射影直线。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 把两张 $\mathbb A^2_k$ 沿去原点开集用恒等映射粘合。用 $D(x)\cup D(y)$ 算该交集的全局截面环；证明交集不仿射，并据此检验新概形的分离性。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 取 $T=\operatorname{Spec}(k[\epsilon]/(\epsilon^2))$。分别由 $u\mapsto0$ 与 $u\mapsto\epsilon$ 给出 $T$ 到 $\mathbb A^1_k$ 的两个态射。求它们的概形等化子；虽然两个态射在所有点的取值相同，为什么不违反推论 20.6？

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 设 $Y\to S$ 分离，$h:X\to Y$ 为 $S$-态射。证明图态射 $(\mathrm{id}_X,h):X\to X\times_S Y$ 是闭浸入，并明确是哪一个对角态射的换底。

</div>
