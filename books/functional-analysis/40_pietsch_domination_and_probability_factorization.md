# 第四十章　每列数据可以各选一个探针，怎样换成同一份测量方案

绝对求和不等式的右端允许对每个有限输入列分别选取最有利的单位线性泛函。Pietsch 支配定理则建立统一的概率积分表示：可以选取同一个概率测度，使所有输入向量的输出范数由对应求值函数的积分范数控制，并保留最优绝对求和常数。

## 40.1 目标是不随输入而变的概率分布

设 $X,Y$ 是同一标量域上的实或复 Banach 空间，$1\le p<\infty$。令 $K=B_{X^*}$ 带弱星拓扑。由[第二十三章定理 23.1](23_banach_alaoglu_goldstine_and_reflexivity.md)，它是紧 Hausdorff 空间。每个固定的 $x\in X$ 对应一个连续函数 $a\mapsto a(x)$。因此可以在对偶单位球上考虑正则 Borel 概率测度及连续求值函数的积分。

**定理 40.1（Pietsch 支配定理）。** 有界线性算子 $T:X\to Y$ 是绝对 $p$-求和的，当且仅当存在 $K$ 上的 Radon 概率测度 $\mu$ 和常数 $0\le C<\infty$，使
$$
 \|Tx\|\le C
         \left(\int_K |a(x)|^p\,d\mu(a)\right)^{1/p}
 \qquad(x\in X).
 \tag{40.1}
$$
在同时允许选取 $\mu$ 的条件下，使该式成立的最小常数为 $\pi_p(T)$。

**证明。** 先证支配条件蕴含绝对求和性。若 (40.1) 成立，对任意有限列 $x_i$ 的支配不等式取 $p$ 次幂并求和，就有
$$
 \sum_i\|Tx_i\|^p
 \le C^p\int_K\sum_i|a(x_i)|^p\,d\mu(a)
 \le C^p w_p((x_i))^p.
$$
最后一步用到 $\mu(K)=1$，故任意满足 (40.1) 的常数至少为 $\pi_p(T)$。

## 40.2 由有限列上的分离得到统一测度

**外部输入（紧 Hausdorff 空间上的 Riesz–Markov 表示）。** 设 $K$ 为紧 Hausdorff 空间。$C(K;\mathbb R)$ 上的每个有界正线性泛函 $L$，均由唯一有限正则 Borel 测度 $\mu$ 表示，即 $L(f)=\int_K f\,\mathrm d\mu$ 对每个 $f\in C(K;\mathbb R)$ 成立。正性要求 $L(f)\ge0$ 对所有逐点非负的 $f$ 成立，表示测度的质量是 $\mu(K)=L(1)$。这里的正则性指每个 Borel 集的质量可从内用紧集、从外用开集逼近。探针球的弱星拓扑可能不可度量，因此需要紧 Hausdorff 版本，而非仅限紧度量空间的版本。可直接采用 Walter Rudin 的 [*Real and Complex Analysis*, 3rd ed.](https://books.google.com/books?id=Z_fuAAAAMAAJ)（McGraw-Hill，1987，第 2 章，定理 2.14）在局部紧 Hausdorff 空间上对正泛函的表示定理。这里 $K$ 紧，$C_c(K)=C(K)$，所得测度质量有限；对 Borel 集的补集使用外正则性，即得到该集合的内正则性。实正泛函也可先作复线性延拓，保持在非负实函数上的正性，因此适用同一版本。本章不重证测度表示。

反向设 $\pi_p(T)<\infty$。若 $T=0$，取零泛函处的点质量和 $C=0$ 即可；以下设 $T\ne0$，记 $C=\pi_p(T)>0$。$\mathcal P(K)$ 表示 $K$ 上的 Radon 概率测度集。由上述外部输入，它对应于 $C(K;\mathbb R)^*$ 中满足 $L(1)=1$ 的正泛函。正性与归一化均为弱星闭条件。由 $-\|f\|_\infty1\le f\le\|f\|_\infty1$，正泛函满足 $|L(f)|\le\|f\|_\infty L(1)$，在 $f=1$ 时取等，故 $\|L\|=L(1)$。因而这些泛函构成实对偶单位球的弱星闭子集，由定理 23.1，$\mathcal P(K)$ 在连续函数积分诱导的拓扑下紧。

先固定有限个输入 $x_1,\dots,x_m$，令 $f_i(a)=|a(x_i)|^p$，$b_i=C^{-p}\|Tx_i\|^p$。相应的全部积分向量构成紧凸集
$$
 V=\left\{\left(\int f_1\,d\mu,\dots,\int f_m\,d\mu\right):
                 \mu\in\mathcal P(K)\right\}\subset\mathbb R^m.
$$
若没有一种测度能同时使这 $m$ 个积分分别至少等于 $b_i$，则 $V$ 和 $b+[0,\infty)^m$ 不交。记后一闭凸集为 $Q$。由于 $V$ 紧、$Q$ 闭且不交，它们在欧氏范数下的距离严格为正，并由某对 $v_0\in V,z_0\in Q$ 取得：先约束在某个有界距离内，再对近极小的点列取收敛子列。令 $\lambda=z_0-v_0$；分别沿 $V,Q$ 内的线段对距离平方在这两个点取右导数，得 $\lambda\cdot(v-v_0)\le0$、$\lambda\cdot(z-z_0)\ge0$。由于 $\lambda\cdot(z_0-v_0)=\|\lambda\|_2^2>0$，故
$$
 \sup_{v\in V}\lambda\cdot v <
 \inf_{z\in b+[0,\infty)^m}\lambda\cdot z.
$$
右侧集合沿每个正坐标方向无界，因而每个 $\lambda_i\ge0$，故右端等于 $\sum_i\lambda_i b_i$。左端等于 $\max_{a\in K}\sum_i\lambda_i |a(x_i)|^p$：积分不超过最大值，取达到最大值的点质量即取等号。现在把 (39.2) 应用于 $\lambda_i^{1/p}x_i$，得
$$
 \sum_i\lambda_i b_i\le
 \max_{a\in K}\sum_i \lambda_i|a(x_i)|^p,
$$
与严格分离不等式矛盾。故任意有限组约束均可同时满足。

对单个 $x$，满足 (40.1) 的测度在 $\mathcal P(K)$ 中形成一个闭集，因为 $a\mapsto |a(x)|^p$ 连续。由上述有限组约束的可解性，这些闭集具有有限交性质，由紧性可选取同时属于所有闭集的概率测度。本论证不要求 $\mathcal P(K)$ 可分，也不假定 $X$ 可分。$\square$

分离泛函的系数非负是此证明的关键；绝对求和不等式对各输入分别作非负标量缩放仍成立，因此可排除相应的严格分离。

## 40.3 通过一个具体的 $L^p$ 子空间因子化

由支配测度定义 $J:X\to L^p(\mu)$，$Jx$ 表示函数 $a\mapsto a(x)$ 在相应函数空间中的等价类。$J$ 是范数不超过一的线性映射。若 $Jx=Jx'$，(40.1) 说明 $Tx=Tx'$；所以 $Jx\mapsto Tx$ 在 $J(X)$ 上定义良好并有界，范数不超过 $C$。记 $Z=\overline{J(X)}$，则该映射唯一连续延拓为 $U:Z\to Y$，
$$
                 X\xrightarrow{\ J\ } Z
                   \xrightarrow{\ U\ }Y,\qquad T=UJ.
 \tag{40.2}
$$
此处中间空间为 $L^p(\mu)$ 中的实际闭子空间，并不保证 $U$ 可延拓到整个 $L^p(\mu)$。若 $J$ 具有非零核，因子分解亦良定义，因为 (40.1) 保证 $T$ 在该核上恒为零。

**推论 40.2（求和范数对指数的单调性）。** 若 $1\le p\le q<\infty$，则 $\pi_q(T)\le\pi_p(T)$。

**证明。** 在 $\pi_p(T)<\infty$ 的情形，对同一概率测度，Hölder 不等式给 $\|Jx\|_p\le\|Jx\|_q$；将同一测度 $\mu$ 及同一支配常数 $C$ 应用于指数 $q$，再由定理得到结论。$\square$

## 40.4 无限维二求和却不紧

取包含 $I:\ell^1\to\ell^2$。令 $x_1,\dots,x_m\in\ell^1$。对每个 $N$ 令 $a_\varepsilon$ 为取前 $N$ 个坐标的独立随机符号加权和、在其余坐标上为零的线性泛函；它在 $(\ell^1)^*$ 中范数为一。符号正交性给
$$
 \sum_{i=1}^m\sum_{j=1}^N |x_{i,j}|^2
 = \mathbb E_\varepsilon\sum_{i=1}^m|a_\varepsilon(x_i)|^2
 \le w_2((x_i))^2.
$$
令 $N\to\infty$，得到 $\pi_2(I)\le1$。对 $e_1$ 作单项估计即得反向下界，所以 $\pi_2(I)=1$。但 $(I e_j)$ 的两两距离为 $\sqrt2$，没有范数收敛子列；该二求和算子并不紧。因此绝对二求和性本身不蕴含紧性。上一章借助 Hilbert–Schmidt 表示证明紧性的论证使用了输入和输出的 Hilbert 结构；但紧性本身并不要求输出也是 Hilbert 空间，习题 40.3 将证明输入为 Hilbert 空间已足够（对于任意有限 $p$ 的绝对求和算子）。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1** 对非零秩一算子 $Tx=a_0(x)y$，给出一个支持在单点上的支配测度，达到最优常数。说明 $a_0=0$ 时如何处理。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2** 对 $\ell^2_n$ 上的恒等算子，在 $n$ 个坐标探针上取等权测度。直接验证 $p=2$ 的支配，并说明对于同一测度和 $p=4$ 的最优支配常数仍是 $\sqrt n$。本题不要求求出 $\pi_4(I)$ 的精确值。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3** 若 (40.1) 对某 $\mu$ 成立，证明当 $x_m$ 弱收敛到 $x$ 时，$Tx_m$ 范数收敛到 $Tx$。用这个结论给出 Hilbert 空间为输入时的紧性证明，不使用 (39.5)。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4** 对不全为零的序列 $(d_j)\in\ell^2$，令 $De_j=d_j e_j$。在各坐标探针上构造一个离散概率测度，使 (40.1) 对 $p=2$ 取到最优常数，并求 $Z=\overline{J(\ell^2)}$。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5** 在实空间 $\ell^1_n$ 上，证明恒等算子满足 $\sqrt n\le\pi_1(I)\le\sqrt{3n}$。提示：下界可取全体符号向量作为输入列；上界可用第三十五章的 $\mathbb E|\sum_j\varepsilon_j x_j|\ge 3^{-1/2}\|x\|_2$。进而利用变号和坐标置换，求出 $\pi_1(I)$ 以 $n$ 个独立均匀符号之和的绝对值期望表示的精确公式。

</div>

[本章习题解答](SOLUTIONS.md#第四十章)
