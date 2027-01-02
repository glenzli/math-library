# 第二十三章　Dunford–Pettis 定理：一致可积性与弱紧性

在有限测度空间上，积分范数有界的函数族未必相对弱紧，其在有界测试函数空间上的弱星极限也未必由可积函数表示。Dunford–Pettis 定理给出相对弱紧性的充要条件，即一致可积性，且该条件等价于任意序列具有弱收敛子列。

## 23.1 L¹ 的等距嵌入与一致可积性

设 $(X,\mathcal A,\mu)$ 是有限测度空间，本章考虑实值 $L^1(\mu)$。记
$$
Jf(g)=\int_X fg\,\mathrm d\mu,\qquad g\in L^\infty(\mu).
$$
这是 $L^1\to(L^\infty)^*$ 的等距嵌入：Hölder 不等式给范数上界，取 $g=\operatorname{sgn}(f)$ 达到 $\|f\|_1$。第十四章的 $L^1$ 对偶定理说明，$L^1$ 的弱拓扑正是 $J$ 的像由 $(L^\infty)^*$ 的弱星拓扑诱导的子空间拓扑。弱星拓扑允许考虑未必由 $L^1$ 函数表示的泛函。

设 $\mathcal U$ 为非空的 $L^1$ 函数族。一致可积采用第十二章的截尾定义。等价地，$\mathcal U$ 在 $L^1$ 有界，且有共同的小集估计
$$
\eta(\delta):=\sup_{\substack{f\in\mathcal U,\ E\in\mathcal A\\\mu(E)\le\delta}}
                    \int_E |f|\,\mathrm d\mu \ \longrightarrow\ 0
\qquad(\delta\downarrow0).
$$
下文用一致绝对连续估计证明极限集合函数的可数可加性。

## 23.2 一致可积性蕴含相对弱紧性

**定理 23.1（Dunford–Pettis，有限测度版）。** 以下条件等价：

1. $\mathcal U$ 一致可积。
2. $\mathcal U$ 在 $L^1$ 的弱拓扑中相对紧，即弱闭包弱紧。
3. $\mathcal U$ 中任一序列都有弱收敛到某个 $L^1$ 函数的子列。

**证明。** 设条件 1 成立，$M=\sup_{f\in\mathcal U}\|f\|_1$。由 Banach–Alaoglu 定理，$(L^\infty)^*$ 的闭 $M$ 球在弱星拓扑中紧：可将其视为乘积
$$
\prod_{g\in L^\infty}[-M\|g\|_\infty,M\|g\|_\infty]
$$
中由线性约束定义的闭集。在这个紧球内取 $J\mathcal U$ 的闭包 $K_*$。对任意 $T\in K_*$，令 $\nu(E)=T(\mathbf 1_E)$。线性性使 $\nu$ 有限可加，而弱星闭包中的逐测试不等式给出
$$
|\nu(E)|\le\sup_{f\in\mathcal U}\int_E |f|\,\mathrm d\mu
\le\eta\bigl(\mu(E)\bigr).
\tag{23.1}
$$
该估计适用于每个可测集，无须预先假设 $T$ 是某列积分泛函的弱星极限。

对两两不交的 $E_j$，令 $E=\bigcup_{j\ge1}E_j$、$R_n=\bigcup_{j>n}E_j$。有限测度给 $\mu(R_n)\to0$。有限可加性写成
$$
\nu(E)=\sum_{j=1}^n\nu(E_j)+\nu(R_n),
$$
最后一项由式 (23.1) 趋零，证明可列可加。对任一有限可测分割，取值为各块上 $\nu$ 的符号的简单函数，得到这些块的 $|\nu(E_j)|$ 的总和至多为 $\|T\|\le M$；对分割取上确界即得总变差的统一上界。于是 $\nu$ 是有限实符号测度，且显然 $\nu\ll\mu$。

由 Radon–Nikodym 定理得 $f_T\in L^1$，使 $\nu(E)=\int_E f_T\,\mathrm d\mu$。$T$ 与 $Jf_T$ 在示性函数上相同，因线性性在简单函数上相同；有界可测函数可在 $L^\infty$ 中用简单函数逼近，故两个连续泛函相同。故 $K_*$ 包含于 $J(L^1)$ 内。它在该子空间的拓扑下仍紧，且恰是 $J\mathcal U$ 在子空间中的闭包，故条件 2 成立。

## 23.3 相对弱紧性、弱序列紧性与一致可积性

**由条件 2 到条件 3。** 给定 $(f_j)\subset\mathcal U$，令 $Y$ 为它们在 $L^1$ 中的范数闭线性张成。$Y$ 可分，而且由 Hahn–Banach 分离定理，范数闭线性子空间也弱闭。因此 $K\cap Y$ 弱紧，其中 $K$ 是 $\mathcal U$ 的弱闭包。若 $Y\ne\{0\}$，从其单位球面选稠密列 $(v_m)$。用 Hahn–Banach 选范数为一的实泛函 $\lambda_m$ 并延拓至 $L^1$，使 $\lambda_m(v_m)=1$。这些泛函分离 $Y$ 的点：对非零 $v$，取 $v_m$ 距 $v/\|v\|_1$ 小于 $1/2$，就有 $\lambda_m(v/\|v\|_1)>1/2$。于是
$$
K\cap Y\longrightarrow\mathbb R^\mathbb N,\qquad
v\longmapsto(\lambda_m(v))_{m\ge1}
$$
是从紧空间到可度量 Hausdorff 空间的连续单射，因而是到其紧像的同胚。紧度量空间中可抽收敛子列，取同胚的逆像即得所需弱收敛子列。$Y=\{0\}$ 时结论直接成立。这没有假设整个 $L^1$ 可分，也没有假设其对偶可分。

**由条件 3 到条件 1。** 首先，弱收敛序列在 $L^1$ 中有界：其积分泛函在每个 $g\in L^\infty$ 上有界，用一致有界原理和 $J$ 的等距性即可。如果 $\mathcal U$ 不有界，可取范数趋无穷的序列，便无弱收敛子列。因此 $\mathcal U$ 有界。若一致绝对连续性不成立，便有 $\varepsilon>0$、$f_n\in\mathcal U$ 和 $\mu(E_n)\to0$，然而 $\int_{E_n}|f_n|\ge\varepsilon$。按条件 3 抽弱收敛子列 $(f_{n_j})$。对任何可测 $E$，符号测度 $\nu_j(E)=\int_E f_{n_j}\,\mathrm d\mu$ 的值收敛，因为 $\mathbf1_E$ 是有界测试函数。由[第二十章](20_measure_algebra_and_vitali_hahn_saks.md)的 Vitali–Hahn–Saks 定理，$(|\nu_j|)$ 对 $\mu$ 一致绝对连续，特别地 $\int_{E_{n_j}}|f_{n_j}|\to0$，矛盾。由第十二章的小集判据，条件 1 成立。$\square$

## 23.4 积分集中导致相对弱紧性失效

在 $(0,1)$ 的 Lebesgue 测度上令 $f_n=n\mathbf1_{(0,1/n)}$。各范数等于 $1$，但 $E_n=(0,1/n)$ 的测度趋零，$\int_{E_n}|f_n|=1$；因此不存在弱 $L^1$ 收敛子列。若把高度改为 $n^{1/p}$，其中 $p>1$，$L^p$ 范数仍恒为 $1$，而 $L^1$ 范数为 $n^{1/p-1}\to0$。决定一致可积性的不是函数的最大值，而是其绝对值积分在小测度集上的一致控制。这个紧性判据可追溯到 [Dunford 与 Pettis 的原论文](https://pmc.ncbi.nlm.nih.gov/articles/PMC1077964/)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 设 $\mu(X)=1$、$M\ge1$。证明 $\{f\in L^1:f\ge0,\ \int f=1,\ \int f^2\le M\}$ 是弱紧集。为证明二次积分约束在弱拓扑下闭，可把它表示为有界测试函数产生的仿射泛函的上确界。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 在 $(0,1)$ 上，令 $r_n$ 在每个长度 $2^{-n}$ 的二进子区间上交替取 $+1,-1$。证明 $r_n\rightharpoonup0$ 于 $L^1$，但不强收敛。说明为什么这和定理 23.1 不矛盾。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 对本章的尖峰 $f_n=n\mathbf1_{(0,1/n)}$，在 $(L^\infty)^*$ 的弱星闭单位球内，取 $Jf_n$ 的各尾集弱星闭包的任一公共点 $T$。证明 $E\mapsto T(\mathbf1_E)$ 不可能是可列可加测度。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 在 $X=\mathbb N$ 上令 $\mu(\{j\})=2^{-j}$（$j\ge1$）。证明相对弱紧的 $L^1(\mu)$ 函数族在范数下也相对紧。直接利用尾集估计和有限坐标投影，不引用 $\ell^1$ 的 Schur 性质。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 设 $\mathcal U$ 一致可积。证明它在 $L^1$ 中的弱闭凸包仍一致可积，从而弱紧。特别说明证明小集的一致积分估计在取弱闭凸包后仍然成立。

</div>
