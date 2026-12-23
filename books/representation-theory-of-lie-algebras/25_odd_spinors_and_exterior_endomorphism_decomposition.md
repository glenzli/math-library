# 第二十五章　奇数维自旋模的端同态为什么只需要半数外幂

偶数维时，二次 Clifford 算子从不改变外积次数的奇偶性。加上一个与旧空间正交的方向后，情况立刻改变：这个方向由奇偶算子实现，与它配对的二次算子能一次加进或删去一个因子，原来的两份半自旋模因此连成一个不可约模。接下来要数的不是权，而是整个端同态空间。一组正交坐标给出 Clifford 单项式，最高次数单项式又把互补指标集联系起来。选每对中较短的一项，就能看清外幂分解恰好停在中间。

## 25.1　奇数维的新方向是奇偶算子

沿用[第二十四章](24_clifford_operators_and_even_half_spin_weights.md)的 $V,b,S,\gamma$。令 $W=V\oplus\mathbb C z$，且 $z$ 与 $V$ 正交、$b(z,z)=2$。在 $S$ 上记 $P(s)=(-1)^j s$（$s\in\bigwedge^j U$），定义 $\gamma(z)=P$。楔乘、缩并都改变奇偶性，故 $P$ 与每个 $\gamma(v)$ 反交换；$P^2=I$ 也使新方向满足式 (24.1)。依第二十四章完全相同的计算，公式 (24.2) 与 (24.3) 给出 $\mathfrak{so}(W,b)$ 的表示及其与 $\gamma$ 的协变关系。

**命题 25.1（奇数维不可约性）。** $S$ 是一个维数 $2^n$ 的不可约 $\mathfrak{so}_{2n+1}(\mathbb C)$ 模；限制到保持 $V$ 且满足 $Tz=0$ 的子代数时，得到原偶、奇两份模。用旧的 $H_i$ 看权，所有半整数符号组合都出现一次。

**证明。** 诸 $H_i$ 的作用不变，故仍能从非零子模抽出某个 $s_J$。新二次算子 $\rho(T_{u_i,z})=\varepsilon(u_i)P$、$\rho(T_{\xi_i,z})=\iota(\xi_i)P$ 能添或删单个指标，且当相应操作允许时系数不为零。因而每个基向量都能从这个 $s_J$ 到达。限制到旧代数只出现两两组合的操作，所以又按奇偶拆开。维数与权重数直接由指标集计数。$\square$

## 25.2　端同态中如何认出外幂

**引理 25.2（偶 Clifford 单项式基）。** 设 $d=2n+1$，取 $W$ 的一组 $b$-正交归一基 $w_1,\ldots,w_d$。由 $\gamma(w_i)$ 按递增指标相乘得到单项式 $\Gamma_J$（空集给 $I_S$）。所有 $|J|$ 为偶数的 $\Gamma_J$ 构成 $\operatorname{End}(S)$ 的一组基。

**证明。** 不同的正交基 Clifford 算子反交换，各自平方为 $I_S/2$。故由偶数个 Clifford 因子相乘所得的算子全落在偶单项式的张成空间，该空间也对乘法封闭。为说明它包含所有端同态，先记 $N_i=\varepsilon(u_i)\iota(\xi_i)$，则 $P=\prod_i(I_S-2N_i)$，这可以逐个外积基检验。在此偶单项式张成空间里已有 $N_i$ 与 $P$，也有 $\gamma(v)\gamma(z)=\gamma(v)P$，所以右乘 $P$ 后得到每个 $\gamma(v)$，$v\in V$。特别地它含所有楔乘和缩并。向指定 $s_J$ 基线的投影由 $\prod_{i\in J}N_i\prod_{i\notin J}(I_S-N_i)$ 给出；接下来删掉 $J$ 的因子，再依次添上目标指标集 $I$ 的因子，就得到只把 $s_J$ 送到 $\pm s_I$、其余基向量送到零的矩阵单位。故偶单项式张成全部端同态，而其个数是 $2^{d-1}=2^{2n}=\dim\operatorname{End}(S)$，所以线性独立。$\square$

**定理 25.3（端同态外幂分解）。** 在端同态用交换子作用时，有 $\mathfrak{so}(W,b)$ 模同构
$$
\bigoplus_{j=0}^n\bigwedge^j W\ \simeq\ \operatorname{End}(S).
\tag{25.1}
$$
第 $j$ 槽的映射是 Clifford 乘积的反对称化：
$$
q_j(v_1\wedge\cdots\wedge v_j)
=\frac{1}{j!}\sum_{\sigma\in\mathfrak S_j}\operatorname{sgn}(\sigma)
       \gamma(v_{\sigma(1)})\cdots\gamma(v_{\sigma(j)}) .
$$

**证明。** 反对称化给出定义良好的线性映射；式 (24.3) 和 Leibniz 规则证明它等变。对正交基的外积，反对称化恰为对应的 $\Gamma_J$，因为每个重新排列所得的 Clifford 符号已经由反交换给出。令 $\Omega=\Gamma_{\{1,\ldots,d\}}$。任一 $\gamma(w_i)$ 与 $\Omega$ 交换，因为穿过其余 $d-1$ 个因子的符号为正；因这些因子生成整个端同态代数，$\Omega$ 是标量。它又可逆，所以该标量非零。将 $\Omega\Gamma_J$ 中重复的指标配对消去，每个平方因子为 $I_S/2$，结果是非零标量倍的 $\Gamma_{J^c}$。故 $\Gamma_J$ 与 $\Gamma_{J^c}$ 成比例。选 $|J|\le n$ 恰在每对互补指标集中选一项，因为 $d=2n+1$。每对正好有一项为偶次，所以这些选择和引理 25.2 的偶基一一对应，仅差非零倍数，从而得到同构。$\square$

例如 $n=2$ 时，$S$ 四维，端同态按 $1+5+10$ 分成标量、自然五维模与二次外幂模。这里给出的是各分量的明确嵌入，并非仅核对维数。

## 25.3　Clifford 乘法给出一个张量直和项

**命题 25.4。** 映射 $m:W\otimes S\to S$，$m(v\otimes s)=\gamma(v)s$，是满的模态射，且其右逆可写为
$$
\sigma(s)=\frac{2}{d}\sum_a w_a\otimes\gamma(w_a)s .
\tag{25.2}
$$
因此 $W\otimes S=\sigma(S)\oplus\ker m$，而 $\dim\ker m=(d-1)2^n$。

**证明。** 式 (24.3) 直接给 $m$ 的等变性。$\sum_a w_a\otimes w_a$ 是 $b$ 的逆张量，与正交归一基的选择无关，也被 $\mathfrak{so}(W,b)$ 固定：一个斜对称矩阵在第一和第二槽的作用逐项相消。式 (24.3) 因而保证 $\sigma$ 等变。由 $\gamma(w_a)^2=I_S/2$，有 $m\sigma=I_S$；于是 $y\mapsto y-\sigma m(y)$ 在张量积上投影到核，给出直和，维数由满射计算。我们没有在此证明核不可约。$\square$

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 取 $n=1$，在 $S$ 的基 $1,u_1$ 上，写出 $\rho(T_{u_1,z})$、$\rho(T_{z,\xi_1})$ 的矩阵，验证括号对应 $2H_1$。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 取 $n=2$，用定理 25.3 给出 $\operatorname{End}(S)$ 的三个具体子空间及各自维数，说明哪个子空间是正交李代数的像。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 取 $n=2$，用 $N_i,\varepsilon(u_i),\iota(\xi_i)$ 写出一个算子，只将 $u_1\wedge u_2$ 送到 $u_2$，而将另三个外积基向量送到零。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 取 $n=2$，用 $z,u_1\in W$ 与 $1\in S$构造 $\ker m$ 中一个明确的非零向量，再计算此核的维数。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 对正交归一基构成的 $\Omega=\gamma(w_1)\cdots\gamma(w_d)$，计算 $\Omega^2$，说明把它当成非零标量不依赖先选哪一个平方根。

</div>
