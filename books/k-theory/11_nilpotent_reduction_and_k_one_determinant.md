# 第十一章　幂零约化下的 K₁ 与相对行列式

[第八章](08_nilpotent_invariance_of_algebraic_k_zero.md)证明，去掉幂零理想不会改变代数 $K_0$，因为投射模的稳定类能沿着它提升。但若改问一个可逆矩阵的稳定换基类，情况便不同：$1+\varepsilon$ 在 $\varepsilon^2=0$ 的环中是可逆的，去掉 $\varepsilon$ 后却只剩 $1$。对交换环来说，消失的这份信息可以完整地用一个单位记下。

以下 $J$ 为含幺结合环 $R$ 的双侧理想，写 $\overline R=R/J$，矩阵和元素的约化记上横线。说 $J$ 幂零，指存在正整数 $N$ 使 $J^N=0$，不是只要求各元素分别幂零。

## 11.1　可逆矩阵可以抬起来

定义稳定的约化核
$$
GL(R,J)=\ker\bigl(GL(R)\longrightarrow GL(\overline R)\bigr).
$$
在某个有限尺寸下，它由 $g\equiv I_n\pmod{J}$ 的可逆矩阵代表。这里先取的是**矩阵群**的核，还不是已经取初等商后的 $K_1$ 的核。

**命题 11.1（幂零理想上的矩阵提升）。** 若 $J$ 幂零，则对每个 $n$，$GL_n(R)\to GL_n(\overline R)$ 满射。因此 $K_1(R)\to K_1(\overline R)$ 也满射。对任意双侧理想（不要求幂零），这个 $K_1$ 映射的核恰为 $GL(R,J)$ 在 $K_1(R)$ 中的像。

**证明。** $J^N=0$ 时，若矩阵 $X$ 的条目都在 $J$，则 $X^N=0$，因为乘积的每个条目是 $N$ 个 $J$ 元素的乘积之和。因此 $I_n+X$ 有有限几何和给出的双侧逆。对 $\overline g\in GL_n(\overline R)$，分别任取 $\overline g$ 与 $\overline g^{-1}$ 的矩阵提升 $g,h$。则 $gh$、$hg$ 均在模 $J$ 下等于 $I_n$，由上一步均可逆。$h(gh)^{-1}$ 是 $g$ 的右逆，$(hg)^{-1}h$ 是它的左逆；左逆乘 $g$ 再乘右逆即可看出两者相同。所以 $g$ 可逆，确实给出提升。稳定后取商，$K_1$ 的满性成立。

下面不再假定 $J$ 幂零。若 $[g]\in K_1(R)$ 约化为单位类，那么在足够大的共同尺寸中，$\overline g$ 可写成一串初等倍加矩阵的积。把各初等条目的系数任取提升，便得到 $e\in E(R)$，在这一尺寸下有 $\overline e=\overline g$。于是 $ge^{-1}$ 属于 $GL(R,J)$，而 $[ge^{-1}]=[g]$。反向，任何模 $J$ 为单位的矩阵类当然约化为单位类。故所述像正是核。

这说明两个步骤各管一件事：幂零性让我们抬起可逆矩阵，初等倍加的逐项提升让我们把落在商群核里的类改写成真正靠近单位的矩阵。后一件事在非幂零理想上仍有效，却不保证约化满射。

## 11.2　交换环里，相对块只留下一个单位

现在加上交换性假设。若 $J$ 幂零，则
$$
1+J=\{1+x:x\in J\}\subseteq R^\times
$$
是一个乘法子群，也是 $R^\times\to\overline R^\times$ 的核。对其元素取一阶矩阵，得到群同态 $1+J\to K_1(R)$。

**定理 11.2（幂零约化的相对行列式）。** 若 $R$ 交换且 $J$ 幂零，则有短正合列
$$
1\longrightarrow 1+J
 \overset{u\mapsto[u]}{\longrightarrow}
 K_1(R)\longrightarrow K_1(\overline R)\longrightarrow1.
\tag{11.1}
$$
左端嵌入与核上的行列式互为逆。更精确地，下面的同态是同构：
$$
K_1(R)\ \longrightarrow\
R^\times\times_{\overline R^\times}K_1(\overline R),
\qquad [g]\longmapsto(\det g,[\overline g]).
\tag{11.2}
$$
纤维积右边是所有满足 $\overline u=\det(\kappa)$ 的对 $(u,\kappa)$，运算逐分量进行。

**证明。** 先取 $g\in GL_n(R,J)$。左上条目属于 $1+J$，可逆；它以下的首列条目都在 $J$，所以用系数在 $J$ 中的行倍加便能清掉。第一行剩余的非对角条目仍在 $J$，用系数在 $J$ 中的列倍加将其清掉。得到 $\operatorname{diag}(u,g_1)$，其中 $u\in1+J$，且 $g_1\equiv I_{n-1}\pmod J$。对 $g_1$ 重复，终得对角阵 $\operatorname{diag}(u_1,\ldots,u_n)$，每个 $u_i\in1+J$。整个消元只用了初等倍加，故
$$
[g]=[u_1]\cdots[u_n]=[\det g].
$$
由命题 11.1，对一般的 $K_1$ 约化核中元素，可先改用某个这样的矩阵代表。因此核中的类都来自 $1+J$；而其像再取行列式还原 $u$，故映射是单射且核上的逆正是行列式。这证明 (11.1)。

对 (11.2)，它取值于所述纤维积，因为交换环的行列式与约化相容。若右边两个坐标都是单位，则类在约化核内且行列式为 $1$，刚证的核上单射性迫使该类为单位。为证满射，给定 $(u,\kappa)$，由命题 11.1 选 $\eta\in K_1(R)$ 提升 $\kappa$。相容性给出 $u(\det\eta)^{-1}\in1+J$。于是
$$
[u(\det\eta)^{-1}]\,\eta
$$
约化后仍给 $\kappa$，行列式则改为 $u$。这证明满射和同构。

相对消元没有用到 $R$ 是局部环。其中每个要选的主元都已经是 $1+J$ 中的单位，和上一章任意矩阵先寻找一个单位主元的情形不同。定理也没有把非交换环上的普通行列式当作已定义的对象；对非交换环，命题 11.1 的提升和核的描述仍适用，但不能照用 (11.1)。

## 11.3　逐阶看消失的单位

**命题 11.3（单位滤过与平方零情形）。** 在定理 11.2 的条件下，对每个整数 $m\ge1$，
$$
(1+J^m)/(1+J^{m+1})\cong (J^m/J^{m+1},+),
\qquad
1+x\longmapsto x\bmod J^{m+1}.
\tag{11.3}
$$
若 $J^2=0$ 且矩阵 $A$ 的条目在 $J$ 中，则
$$
\det(I_n+A)=1+\operatorname{tr}(A).
\tag{11.4}
$$

**证明。** 对 $x,y\in J^m$，$(1+x)(1+y)=1+x+y+xy$，且 $xy\in J^{2m}\subseteq J^{m+1}$，故约化到下一层就是加法。每个 $J^m$ 中的 $x$ 确实给一个单位，故满射；核恰为 $1+J^{m+1}$。对第二式，用行列式的置换展开。取一条非恒等置换时，至少移走两个对角位置，所以该项至少含两个 $A$ 的条目，在 $J^2=0$ 下为零。恒等置换给 $\prod_i(1+A_{ii})$，其中取两项或更多项的乘积同样为零，剩下 $1+\sum_i A_{ii}$。

这说明逐层是加法，不意味着整个 $1+J$ 是 $J$ 的加法群。比如 $R=\mathbb F_2[\varepsilon]/(\varepsilon^3)$ 中，
$$
(1+\varepsilon)^2=1+\varepsilon^2\ne1,\qquad
(1+\varepsilon)^4=1.
$$
$1+(\varepsilon)$ 的四个元素组成四阶循环群，而 $(\varepsilon)$ 的加法群每个非零元素的阶都是 $2$。两层各自都是两元素加法群，但拼回去得到的群不一定是两层的直积。

## 11.4　能除以整数时，对数把各层一起加起来

若 $R$ 是交换 $\mathbb Q$-代数，$J^N=0$，则有限和
$$
\log(1+x)=\sum_{j=1}^{N-1}(-1)^{j+1}\frac{x^j}{j},\qquad
\exp(y)=\sum_{j=0}^{N-1}\frac{y^j}{j!}
$$
给出 $1+J$ 的乘法群与 $J$ 的加法群的互逆同构。这里 $x,y\in J$，取任何不小于幂零指数的截断都得到相同结果。

理由是 $\mathbb Q[[T]]$ 中的形式等式 $\log(\exp T)=T$：两边对 $T$ 求导都为 $1$，常数项都为零。$T\mapsto\exp(T)-1$ 的一次项为 $T$，故可逐系数解出唯一的形式复合逆，$\log(1+T)$ 同时也是另一方向的逆。对交换变量，二项式展开又给 $\exp(S+T)=\exp(S)\exp(T)$。代入 $J$ 中的元素时只需有限次，因为总次数至少 $N$ 的项全部为零。因此这确实是群同构，不只是两个集合之间的双射。

例如在 $\mathbb Q[\varepsilon]/(\varepsilon^3)$ 中，$1+a\varepsilon+b\varepsilon^2$ 的对数是 $a\varepsilon+(b-a^2/2)\varepsilon^2$；第二层的二次修正恰好抵消正则乘法中的交叉项。上节的特征 $2$ 例子说明，不可将这个对数证明照搬到不能除以 $2$ 的环。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 令 $R=S[\varepsilon]/(\varepsilon^2)$，其中 $S$ 是交换含幺环。对 $A\in M_n(S)$，求 $[I_n+\varepsilon A]$ 在 $K_1(R)$ 的相对核中对应的单位。证明当且仅当 $\operatorname{tr}A=0$ 时，此矩阵在稳定初等矩阵群中。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在 $R=\mathbb F_2[\varepsilon]/(\varepsilon^3)$ 上取 $J=(\varepsilon)$。分别描述 $K_1(R)$、$K_1(R/J)$ 和约化的核，并写出单位滤过的两个非零层。为什么这两层的直积不能给出原来的核？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 对素数 $p$ 和 $m\ge2$，在 $R=\mathbb F_p[t]/(t^m)$ 中计算 $(1+t)^{p^j}$，求 $1+t$ 的确切乘法阶，并求幂零约化 $K_1(R)\to K_1(\mathbb F_p)$ 的核的大小。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 对交换含幺环 $S$，考虑 $S[\varepsilon]/(\varepsilon^2)\to S$。利用常数多项式的截面证明 $K_1(S[\varepsilon]/(\varepsilon^2))\cong K_1(S)\times(S,+)$，不假设 $S$ 局部。再在 $\mathbb Q[\varepsilon]/(\varepsilon^3)$ 中计算 $(1+a\varepsilon+b\varepsilon^2)(1+c\varepsilon+d\varepsilon^2)$ 的对数，直接核对两项相加。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 对约化 $\mathbb Z\to\mathbb F_5$，证明 $GL(\mathbb Z)\to GL(\mathbb F_5)$ 与 $K_1(\mathbb Z)\to K_1(\mathbb F_5)$ 均不满射。指出命题 11.1 中哪一步不能使用，并说明“初等矩阵能够提升”为什么仍是真的。

</div>
