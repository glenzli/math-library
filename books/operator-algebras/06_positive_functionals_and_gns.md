# 第六章　从一个态造出它的表示

第二章用密度矩阵记录一个矩阵态。可逆密度矩阵和秩一密度矩阵，都能把同一批矩阵读成数；但前者允许分别看见多个输入方向，后者只需要一个方向。到了没有现成矩阵坐标的算子代数，能不能反过来，从读数规则本身造出一个 Hilbert 空间？

办法是把代数元素 $a$ 当作一个候选向量，用 $\varphi(a^*a)$ 当作它的长度平方。如果某个元素在这条规则下长度为零，就把它和零向量视为相同。剩下要解决的是：乘一个算子后，原来不可区分的两个向量会不会突然变得可区分？

## 6.1 正泛函的 Cauchy–Schwarz 不等式

以下设 $\mathcal A$ 是非零的具体含幺 $C^*$ 代数，单位记为 $I$，继续采用内积对第二变量线性的约定。

**定义 6.1（正泛函与态）。** 复线性泛函 $\varphi:\mathcal A\to\mathbb C$ 若满足 $\varphi(a^*a)\ge0$ 对任意 $a\in\mathcal A$ 成立，就称为正泛函。若还满足 $\varphi(I)=1$，则称为态。由推论 5.5，正性等价于对每个正算子取非负实数。这里不先假设泛函连续。

**命题 6.2（正性控制范数）。** 若 $\varphi$ 为正泛函，则 $\varphi(a^*)=\overline{\varphi(a)}$，且对任意 $a,b\in\mathcal A$，
$$
|\varphi(a^*b)|^2\le\varphi(a^*a)\varphi(b^*b).
$$
此外 $\varphi$ 有界，$\|\varphi\|=\varphi(I)$。

**证明。** 若 $h=h^*$，$\|h\|I+h$ 是正算子，所以 $\varphi(h)=\varphi(\|h\|I+h)-\|h\|\varphi(I)$ 为实数。一般 $a$ 可以写成 $a=h+\mathrm i k$，其中 $h=(a+a^*)/2$、$k=(a-a^*)/(2\mathrm i)$ 均自伴；比较 $a$ 与 $a^*=h-\mathrm i k$ 的读数，得到所述共轭关系。于是 $q(a,b)=\varphi(a^*b)$ 是半正 Hermite 形式，引理 5.2 给出 Cauchy–Schwarz 不等式。

由 $a^*a\le\|a\|^2I$ 和正性，$\varphi(a^*a)\le\|a\|^2\varphi(I)$。在 Cauchy–Schwarz 估计中以 $I$ 与 $a$ 配对，便得 $|\varphi(a)|\le\varphi(I)\|a\|$。取 $a=I$ 表明此界恰能取到。也因此，正泛函若在单位上取零，就只能是零泛函。

## 6.2 GNS 构造：从商空间到算子

**定理 6.3（Gelfand–Naimark–Segal 构造）。** 对 $\mathcal A$ 上任一态 $\varphi$，存在 Hilbert 空间 $H_\varphi$、含幺星表示 $\pi_\varphi:\mathcal A\to\mathcal B(H_\varphi)$ 与单位向量 $\xi_\varphi$，使得
$$
\varphi(a)=\langle\xi_\varphi,\pi_\varphi(a)\xi_\varphi\rangle\qquad(a\in\mathcal A),
\qquad
\overline{\{\pi_\varphi(a)\xi_\varphi:a\in\mathcal A\}}=H_\varphi.
$$
第二个条件称为 $\xi_\varphi$ 是表示的**循环向量**。任何也满足这两个条件的含幺星表示与单位向量组，都与此组酉等价，且把指定循环向量送到指定循环向量的交织酉算子唯一。

**证明。** 定义
$$
N_\varphi=\{a\in\mathcal A:\varphi(a^*a)=0\}.
$$
由命题 6.2，这是形式 $q(a,b)=\varphi(a^*b)$ 中同所有向量正交的零空间，所以它是复线性子空间。商空间上的内积 $\langle[a],[b]\rangle_\varphi=\varphi(a^*b)$ 与代表元无关，并且正定。记其 Hilbert 完备化为 $H_\varphi$。

对任意 $a,c\in\mathcal A$，由 $c^*c\le\|c\|^2I$，有
$$
a^*c^*ca\le\|c\|^2 a^*a. \tag{6.1}
$$
这是因为用 $a^*(\,\cdot\,)a$ 夹住一个正算子后仍为正，其二次型只是在向量 $ax$ 处取值。施加 $\varphi$ 后得 $\varphi((ca)^*(ca))\le\|c\|^2\varphi(a^*a)$。因此 $a\in N_\varphi$ 蕴含 $ca\in N_\varphi$，也就是 $N_\varphi$ 是左理想。故定义
$$
\pi_\varphi(c)[a]=[ca]
$$
与代表元无关；同一不等式还表明 $\|\pi_\varphi(c)[a]\|\le\|c\|\|[a]\|$，所以左乘作用可连续延拓到完备化。线性、乘法与单位规则可直接在商空间上核对，再取稠密极限。伴随规则来自
$$
\langle\pi_\varphi(c)[a],[b]\rangle_\varphi
=\varphi(a^*c^*b)=\langle[a],\pi_\varphi(c^*)[b]\rangle_\varphi.
$$
取 $\xi_\varphi=[I]$，由于 $\varphi(I)=1$，它是单位向量；$\pi_\varphi(a)\xi_\varphi=[a]$，所以既有读数公式，也有循环性。

若 $(\rho,K,\eta)$ 也给出同一个态，且 $\eta$ 循环，定义 $U[a]=\rho(a)\eta$。因
$$
\langle\rho(a)\eta,\rho(b)\eta\rangle
=\langle\eta,\rho(a^*b)\eta\rangle=\varphi(a^*b),
$$
这个映射良定义且等距，像在 $K$ 中稠密。故它延拓为从 $H_\varphi$ 到 $K$ 的酉算子。由左乘公式，$U\pi_\varphi(c)=\rho(c)U$，并且 $U\xi_\varphi=\eta$。任何满足这两条的酉算子都必须在稠密的 $[a]$ 上同这个 $U$ 相同，故唯一。

零长度空间 $N_\varphi$ 不必是右理想，也不等于表示的核。事实上，
$$
\ker\pi_\varphi=\{c\in\mathcal A:\varphi(a^*c^*ca)=0\text{ 对所有 }a\in\mathcal A\}.
$$
这来自 $\pi_\varphi(c)$ 在所有商向量 $[a]$ 上为零的刻画。若 $\varphi(a^*a)>0$ 对每个 $a\ne0$ 成立，称 $\varphi$ 忠实，此时 $N_\varphi=\{0\}$，故 $\pi_\varphi$ 忠实（单射）。反过来并不成立，因为 $c$ 即使在 $\xi_\varphi$ 上作用为零，也可能在另一条 $[a]$ 上作用非零。

## 6.3 回到密度矩阵：秩决定了几个副本

**例题 6.4（矩阵态的 GNS 空间）。** 取 $\mathcal A=M_n(\mathbb C)$，$\varphi(a)=\operatorname{Tr}(Ra)$，其中 $R\ge0$、$\operatorname{Tr}R=1$，其秩为 $r$。求 $H_\varphi$ 的维数和表示，并判断它是否忠实。

**解。** 在矩阵空间中用 Hilbert–Schmidt 内积 $\langle X,Y\rangle_{\mathrm{HS}}=\operatorname{Tr}(X^*Y)$。映射 $[a]\mapsto aR^{1/2}$ 是等距的，因为
$$
\operatorname{Tr}\big((aR^{1/2})^*bR^{1/2}\big)=\operatorname{Tr}(R a^*b).
$$
令 $P$ 为 $\mathbb C^n$ 上到 $R$ 值域的正交投影，记 $E=P\mathbb C^n$。由于 $R^{1/2}$ 在 $E$ 上可逆，在 $E^\perp$ 上为零，映射的像恰是 $\{X:XP=X\}$：一方面 $aR^{1/2}P=aR^{1/2}$；另一方面，给定 $X=XP$，把 $R^{1/2}$ 在 $E$ 上的逆延拓为其正交补上的零算子 $L$，取 $a=XL$，便有 $aR^{1/2}=X$。这个像有限维，已经完备。选取 $E$ 的一组正交归一基，读取 $X$ 在这 $r$ 个方向上的列，就得到 $H_\varphi\cong M_{n,r}(\mathbb C)$，维数为 $nr$。

在作用上，$\pi_\varphi(c)$ 是左乘 $c$，而循环向量对应于 $R^{1/2}$。因为 $r\ge1$，可选 $v\in PH$ 为单位向量。任意 $x\in\mathbb C^n$ 都可写成某个 $X=XP$ 在 $v$ 上的像，例如取 $X=xv^*$。所以若 $cX=0$ 对所有 $X=XP$ 成立，则对所有 $x$ 有 $cx=0$，即 $c=0$；表示忠实。秩一的矩阵态虽不一定忠实（$n>1$ 时确有零长度元），它的 GNS 表示仍忠实，正好说明上一节不能倒推。

## 6.4 纯态与不可约表示

若一个闭子空间对 $\pi(\mathcal A)$ 的每个算子都不变，则其正交补也不变：用伴随把算子移到另一个内积变量即可。表示若没有非零真闭不变子空间，就称为**不可约**。记
$$
\pi(\mathcal A)'=\{D\in\mathcal B(H_\varphi):D\pi(a)=\pi(a)D\text{ 对所有 }a\in\mathcal A\},
$$
称为表示的**交换子代数**。下面把“从一个态里拆出一块正泛函”翻译成这个交换子中的正算子。

**引理 6.5（受支配泛函）。** 固定态 $\varphi$ 及其 GNS 表示。记 $0\le\psi\le\varphi$ 表示 $\psi$ 和 $\varphi-\psi$ 都是正泛函。这样的 $\psi$ 恰对应交换子中满足 $0\le D\le I$ 的算子，公式为
$$
\psi(a)=\langle\xi_\varphi,D\pi_\varphi(a)\xi_\varphi\rangle.
$$
对应是一一的。

**证明。** 若 $0\le\psi\le\varphi$，同样用命题 6.2，得
$$
|\psi(a^*b)|^2\le\psi(a^*a)\psi(b^*b)
\le\|[a]\|^2\|[b]\|^2.
$$
因此它良定义一个有界半线性形式 $q_\psi([a],[b])=\psi(a^*b)$，并延到 $H_\varphi$ 整体。由 Hilbert 空间 Riesz 表示（对每个第二变量分别应用），存在唯一有界线性算子 $D$ 使 $q_\psi(x,y)=\langle x,Dy\rangle$。这个形式 Hermite，且 $0\le q_\psi(x,x)\le\|x\|^2$，故 $0\le D\le I$。

对 $c\in\mathcal A$，有 $q_\psi([a],\pi_\varphi(c)[b])=\psi(a^*cb)=q_\psi(\pi_\varphi(c^*)[a],[b])$。用 $D$ 的表示和 $\pi_\varphi$ 的伴随规则，得 $\langle[a],D\pi_\varphi(c)[b]\rangle=\langle[a],\pi_\varphi(c)D[b]\rangle$。由稠密性，$D$ 与每个 $\pi_\varphi(c)$ 交换。在这个形式中取第一个变量为 $[I]=\xi_\varphi$，即得读数公式。

反过来，给定交换子中的正收缩 $D$，记公式定义的泛函为 $\psi_D$。因 $D$ 与表示交换，
$$
\psi_D(a^*a)=\langle \pi_\varphi(a)\xi_\varphi,D\pi_\varphi(a)\xi_\varphi\rangle
\in[0,\varphi(a^*a)],
$$
这证明 $0\le\psi_D\le\varphi$。同样交换和移动伴随，可读出 $\psi_D(a^*b)=\langle[a],D[b]\rangle$。这些矩阵元在稠密子空间上决定 $D$，故两边的构造互逆。

**定理 6.6（纯态判据）。** 一个态不能表示成两个不同态的非平凡凸组合（即为纯态），当且仅当其 GNS 表示不可约。

**证明。** 先说明纯性等价于每个 $0\le\psi\le\varphi$ 都是 $\varphi$ 的非负标量倍数。对这样的 $\psi$，令 $t=\psi(I)\in[0,1]$。若 $t=0$ 或 $t=1$，命题 6.2 应用于 $\psi$ 或 $\varphi-\psi$，可知 $\psi$ 只能是 $0$ 或 $\varphi$。若 $0<t<1$，则 $\psi/t$ 与 $(\varphi-\psi)/(1-t)$ 都是态，并且以 $t,1-t$ 加权得 $\varphi$。纯性强制两态等于 $\varphi$。反向，把任意非平凡凸分解中的第一项乘其权重，便得到受支配的正泛函，因此纯性刻画成立。

由引理 6.5，纯性因而等价于交换子里每个正收缩都是标量。交换子对取伴随封闭，因为 $\pi_\varphi(\mathcal A)$ 自己对取伴随封闭；因此若存在非标量元素，它的实部或虚部必有一个是非标量自伴元 $S$。用 $(S+\|S\|I)/(2\|S\|)$ 归一化就得到非标量的正收缩。故纯性也等价于交换子只含标量算子。

最后，若表示有非零真闭不变子空间，它是约化子空间（正交补也不变），相应投影就是交换子里的非标量元素。反之，若交换子有非标量自伴元 $S$，则其谱至少含两个点；否则由连续演算的等距性，$\|S-\lambda I\|=0$，其中 $\lambda$ 为唯一谱点。取两个在谱上连续且非零的函数 $f,g$，使其支撑不交：可在所选两个谱点附近取不相交的实区间，再取各自在该点非零的连续尖顶函数。由命题 5.4 的演算及多项式逼近，$f(S),g(S)$ 非零、与表示交换，且 $g(S)f(S)=0$。于是 $\overline{\operatorname{ran} f(S)}$ 是非零闭不变子空间，并且包含于真子空间 $\ker g(S)$ 中。这证明交换子只含标量当且仅当表示不可约。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　把 $\mathbb C^m$ 视为具体对角代数。设 $\varphi(a)=\sum_{j=1}^m p_j a_j$，其中 $p_j\ge0$ 且 $\sum_j p_j=1$。求 $N_\varphi$、$H_\varphi$、循环向量和 $\pi_\varphi$。何时表示忠实？何时 $\varphi$ 是纯态？

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　对 $M_3(\mathbb C)$ 的态 $\varphi(a)=\operatorname{Tr}(Ra)$，取 $R=\operatorname{diag}(1/2,1/2,0)$。用矩阵列描述 $N_\varphi$，举例说明它不是右理想。求 GNS 空间维数，并判断态与表示各自是否忠实。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　把 $C([0,1])$ 表示为 $L^2([0,1])$ 上的连续乘子。对它取态 $\varphi(f)=2\int_0^{1/2}f(x)\,dx$。给出 GNS 空间和循环表示的具体实现，求表示核，并解释为什么有非零连续乘子在这个表示中消失。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　设 $\varphi=t\varphi_1+(1-t)\varphi_2$，其中 $0<t<1$，两个态各有 GNS 三元组 $(\pi_i,H_i,\xi_i)$。证明 $\varphi$ 的 GNS 表示酉等价于 $\pi_1\oplus\pi_2$ 在向量 $\sqrt t\,\xi_1\oplus\sqrt{1-t}\,\xi_2$ 生成的闭循环子空间上的限制。若 $\varphi_1=\varphi_2$ 且取完全相同的三元组，写出这个闭子空间并判断它是否等于整个直和。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　沿用例题 6.4，在 $M_{n,r}(\mathbb C)$ 上考察左乘表示。证明其交换子恰是右乘所有 $r\times r$ 矩阵的算子。由此重新得到矩阵态为纯态当且仅当其密度矩阵的秩为一。

</div>
