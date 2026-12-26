# 第二章　在平方覆盖的重叠上检验下降

去掉原点以后，方程 $t^2=z$ 在每个复数值上有两支。我们可以把其中一个根当作新的坐标，从而得到一张覆盖。若换成另一份根坐标，原来的函数必须给出同一个值。为检验这项条件，要让两份根坐标同时出现，并算清它们的纤维积。这个重叠的计算会直接告诉我们哪些函数确实来自底。

## 2.1　覆盖为何会出现两重重叠

对一个概形 $X$，**小 étale 站点** $X_{\mathrm{\acute et}}$ 的对象是 étale 态射 $U\to X$，态射是 $X$ 上的概形态射。一族 $U_i\to U$ 给出覆盖，条件是各 $U_i\to U$ 为 étale 态射，且这些态射的像联合覆盖 $U$ 的底层空间。任意 étale 覆盖可沿底上的态射拉回为 étale 覆盖，一次覆盖各块以后再覆盖，也给出覆盖。这里引用一般的站点构造及这些稳定性结论。 [Stacks Project，定义 34.4.1 和引理 34.4.3](https://stacks.math.columbia.edu/tag/0214) · [小 étale 站点的定义](https://stacks.math.columbia.edu/tag/021B)

例如 Zariski 开覆盖也是 étale 覆盖。对仿射主开集 $D(a)\subseteq\operatorname{Spec} A$，坐标环 $A[1/a]$ 可写成有限表示 $A[T]/(aT-1)$。若 $a$ 在模平方零理想的商中成为单位，就已经在原环成为单位，且逆元唯一。这正好给形式 étale 的唯一提升，故 $D(a)\to\operatorname{Spec} A$ 为 étale。上一章的满射首一方程给出另一类覆盖，可以只用一个非开浸入的箭头。

对任意覆盖 $U_i\to U$，一个重叠由纤维积 $U_i\times_U U_j$ 给出。在仿射情形，若 $U=\operatorname{Spec} A$、$U_i=\operatorname{Spec} B_i$，相应环是 $B_i\otimes_A B_j$。设 $\mathcal F$ 为一个集合值预层，覆盖的粘合条件就是要求

$$
\mathcal F(U)\longrightarrow\prod_i\mathcal F(U_i)
\rightrightarrows
\prod_{i,j}\mathcal F(U_i\times_U U_j)
$$

为等化子图。也就是说，若一族截面沿每对重叠的两个投影拉回后都相同，就应当来自 $U$ 上唯一的截面。对于一张覆盖 $Y\to X$，仍有两份投影 $Y\times_XY\rightrightarrows Y$。下面直接计算这两个投影对正则函数的作用。

## 2.2　平方覆盖连通，沿自身换底后分裂

设 $k$ 是特征不等于二的域。取 Laurent 多项式环

$$
A=k[z,z^{-1}],\qquad B=k[t,t^{-1}],\qquad A\longrightarrow B,\quad z\longmapsto t^2.
$$

记 $X=\operatorname{Spec}A$、$Y=\operatorname{Spec}B$，于是 $Y\to X$ 是上一章的秩二有限 étale 覆盖。$k=\mathbb C$ 时，它在每个非零复数值的纤维都是两个互异的点。可是 $B$ 为整域，所以 $Y$ 本身连通。

**命题 2.1（平方覆盖与自身的纤维积）。** $Y\to X$ 没有全局截面。沿 $Y\to X$ 拉回之后，覆盖 $Y\times_XY\to Y$ 分解成两份 $Y$。在环的方向上，两个拉回分别为

$$
\begin{aligned}
p_1^\sharp:B&\longrightarrow B\times B,& b(t)&\longmapsto (b(t),b(t)),\\
p_2^\sharp:B&\longrightarrow B\times B,& b(t)&\longmapsto (b(t),b(-t)).
\end{aligned}
$$

**证明。** 若有截面，就有一个 $A$-代数同态 $B\to A$，把 $t$ 送到 Laurent 多项式 $b(z)$，并满足 $b(z)^2=z$。对任何两个非零 Laurent 多项式，其最低指数在相乘时相加，因为最低次项的系数之积非零。于是 $b^2$ 的最低指数为偶数，而 $z$ 的最低指数为 $1$，矛盾。

计算重叠时，保留第一因子的变量 $t$，把第二因子的变量改记为 $s$。两个 $z$ 像相等，故

$$
B\otimes_A B \simeq B[s,s^{-1}]/(s^2-t^2).
$$

在 $B$ 上，$s-t$ 与 $s+t$ 的差为单位 $2t$，所以这两个因子生成的理想互素。中国剩余定理把该商变为两份 $B$ 的直积，两个分量是分别代入 $s=t$、$s=-t$。这些代入都使 $s$ 为单位。第一投影在两份重叠上都保留 $t$，第二投影使用 $s$，由此得到两条所给公式。按第一投影看，每份重叠到 $Y$ 都为恒等。$\square$

$s=t$ 这一支比较同一份根，$s=-t$ 这一支比较两份相反的根。连通性和沿自身换底后分裂可以同时成立，因为换底后的底已带有一份根坐标。

## 2.3　下降的函数恰取同一个值

**定理 2.2（这个覆盖的函数等化子）。** 对命题 2.1 的平方覆盖，环同态 $A\to B$ 单射，并把 $A$ 识别为两个拉回

$$
B\rightrightarrows B\otimes_A B
$$

的等化子。

**证明。** 由命题 2.1，一个 $b\in B$ 被两个拉回送到同一元素当且仅当 $b(t)=b(-t)$。将 $b$ 写成有限和 $\sum_{j\in\mathbb Z}b_j t^j$，比较 Laurent 单项式的系数。因为 $2$ 在 $k$ 中可逆，$b(t)=b(-t)$ 恰等价于所有奇数 $j$ 的系数为零。于是

$$
b(t)=\sum_{n\in\mathbb Z} b_{2n} t^{2n}
$$

唯一来自 $A$ 中的 $\sum_n b_{2n}z^n$。不同的 $z$ 次数映成不同的 $t$ 次数，所以单射性也得到证明。$\square$

例如 $t^4+t^{-2}$ 在重叠上相容，下降为 $z^2+z^{-1}$。而 $t^3$ 在 $s=-t$ 的分量上会反号，故不能下降为底上的正则函数。这里验证的是这个覆盖中正则函数的粘合，后续讨论一般模或概形的下降时还需相应的下降数据。

## 2.4　习题

<div data-mb-exercise="fec-square-pullbacks">

**习题 2.1。** 在本章的平方覆盖中，分别写出 $t+t^{-1}$ 和 $t^2+t^{-4}$ 沿两次投影的拉回。判断哪一个能下降，并给出下降所得的函数。

</div>

<div data-mb-exercise="fec-cubic-overlap">

**习题 2.2。** 在 $k=\mathbb C$ 时，改取 $z=t^3$ 并选一个原始三次单位根 $\omega$。证明这是有限 étale 覆盖，说明它的两重重叠怎样分裂成三份，列出两个投影的环同态，并求函数等化子。

</div>

<div data-mb-exercise="fec-parity-of-base-change">

**习题 2.3。** 在 $\mathbb C$ 上，沿 $z=w^m$（$m\ge1$）拉回平方覆盖，其中 $w$ 可逆。证明 $m$ 偶数时覆盖分裂为两份底，$m$ 奇数时仍连通且无截面。给出奇数情形的一个 Laurent 坐标。

</div>

<div data-mb-exercise="fec-zariski-equalizer">

**习题 2.4。** 在 $\operatorname{Spec}\mathbb Q[z]$ 上取主开覆盖 $D(z),D(z-1)$。求重叠的坐标环，并用分式约分证明，两份在重叠上相同的正则函数来自唯一的 $\mathbb Q[z]$ 元素。

</div>

<div data-mb-exercise="fec-characteristic-two-overlap">

**习题 2.5。** 在 $k=\mathbb F_2$ 上仍取 $A=k[z,z^{-1}]\to B=k[t,t^{-1}]$、$z=t^2$。写出 $B\otimes_A B$，解释重叠为何不分裂成两份 $B$。用 $\epsilon=s-t$ 写两个投影，再判断函数等化子是否仍为 $k[t^2,t^{-2}]$。

</div>
