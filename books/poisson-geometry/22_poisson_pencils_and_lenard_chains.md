# 第二十二章　两个 Poisson 括号怎样给出同一串守恒量

同一个向量场有时能用两种办法写成 Hamilton 速度：一个括号配一个函数，另一个括号配另一个函数。这样的重合之所以有用，不是因为多了一种记号，而是它有机会反复使用。每两步之间的等式，可以把两个函数的括号换到更接近的一对；换到最后，同一个函数与自己作括号，或相邻两项被迫等于自己的负值。本章先查两种括号能否组合，再精确说明一条有限的递推链已经能推出什么，又有哪些条件不能从相容性本身得到。

## 22.1 混合的 Jacobi 项要单独检查

设 $\pi_0,\pi_1$ 是光滑流形 $M$ 上两个 Poisson 双向量。写 $\{f,g\}_a=\pi_a(df,dg)$，锚 $\rho_a=\pi_a^\sharp$ 取 $\beta(\rho_a\alpha)=\pi_a(\alpha,\beta)$ 的约定。特别地，$dg(\rho_a df)=\{f,g\}_a$。如果 $\pi_0+s\pi_1$ 对每个实数 $s$ 都是 Poisson 双向量，就称两者相容，所得线性族称为 Poisson 铅笔。这里的参数是一个常数，不能换成位置的函数而保持同样的结论。

**命题 22.1（相容性的混合判据）。** 两个已知的 Poisson 双向量相容，当且仅当对任意 $f,g,h$ 有
$$
\sum_{\mathrm{cyc}}\big(\{f,\{g,h\}_1\}_0+\{f,\{g,h\}_0\}_1\big)=0.
\tag{22.1}
$$
局部只需检查坐标三元组。

**证明。** 把 $\{\cdot,\cdot\}_0+s\{\cdot,\cdot\}_1$ 放进 Jacobiator。常数项和二次项分别在原来的两种括号内等于零；一次项就是（22.1）。对任何实数 $s$，这个组合已满足反对称和 Leibniz 法则，故第一章的三导子论证适用。也可以直接看 $s=1$ 时的 Jacobiator，正是这个混合项，从而得坐标判别。相容还等价于任意常系数线性组合都是 Poisson：第一系数不为零时提取它，第一系数为零时只剩 $\pi_1$ 的倍数。

**例 22.2（分别合法的两个括号不能照加）。** 在坐标 $(x,y,z,w)$ 中设
$$
\pi_0=\partial_x\wedge\partial_y+\partial_z\wedge\partial_w,
\qquad
\pi_1=x\,\partial_z\wedge\partial_w .
$$
$\pi_0$ 系数常，$\pi_1$ 只在 $z,w$ 两个方向作括号。后一式中 $x,y$ 为 Casimir，固定它们后是在二维中作括号，所以由坐标三元组判别可知两者各自 Poisson。但组合有 $\{x,y\}_s=1$ 和 $\{z,w\}_s=1+sx$，其余独立坐标对为零。在 $(y,z,w)$ 上的 Jacobiator 只有一项 $\{y,1+sx\}_s=-s$。坏掉的正是原来位于另一对坐标里的系数，被加入的新速度方向求了导数。

## 22.2 沿着一条链把括号换到一起

一列光滑函数 $H_0,\ldots,H_m$ 称为这里的有限 Lenard 链，如果对 $0\le k<m$ 满足
$$
\rho_1\,dH_k=\rho_0\,dH_{k+1}.
\tag{22.2}
$$
这表示同一个速度有两个生成函数。注意，从头到尾都要求是真正的函数微分；即使能得到某个一形式，它也未必是恰当微分。

**命题 22.3（有限链的双重对合）。** 如果（22.2）成立，则对所有 $0\le i,j\le m$，
$$
\{H_i,H_j\}_0=\{H_i,H_j\}_1=0.
\tag{22.3}
$$
以链上任意函数作生成函数的 Hamilton 流，都保持所有链成员；各同括号的 Hamilton 场相互交换。

**证明。** 两个指标相等时由反对称性已知。若 $i<j$，先把第二个输入的 $\rho_0dH_j$ 换为 $\rho_1dH_{j-1}$，再把第一个输入的 $\rho_1dH_i$ 换为 $\rho_0dH_{i+1}$，得到
$$
\{H_i,H_j\}_0
=\{H_i,H_{j-1}\}_1
=\{H_{i+1},H_{j-1}\}_0.
$$
第一等号用反对称性把第二输入的锚移到前面，第二等号直接使用递推。两指标之差每次少二，最终是同一函数的括号，或是相邻两项的括号等于交换后自身的负值。因此 $\{\cdot,\cdot\}_0$ 的结论成立；再对 $i<j$ 用 $\{H_i,H_j\}_1=\{H_{i+1},H_j\}_0$ 得另一半。沿 $\rho_a dH_i$ 求 $H_j$ 的导数就是（22.3）。最后由 Jacobi 恒等式，$[\rho_a dH_i,\rho_a dH_j]=\rho_a d\{H_i,H_j\}_a=0$，给出向量场交换。证明只有最后一步用原括号各自的 Jacobi，递推的对合计算并不需要混合 Jacobi。这不能反过来把一条链的存在当成整个 Poisson 铅笔的相容证据。

**例 22.4（每一对坐标只看自己的位置）。** 在 $\mathbb R^{2d}$ 取 $\pi_0=\sum_j\partial_{q_j}\wedge\partial_{p_j}$，$\pi_1=\sum_j q_j\partial_{q_j}\wedge\partial_{p_j}$。组合中每一对只含本对变量，任一由三个不同坐标组成的 Jacobiator 都为零。若
$$
H_k(q,p)=\frac1{k+1}\sum_{j=1}^d q_j^{k+1},
$$
则 $\rho_0 dH_k=\sum_j q_j^k\partial_{p_j}$，$\rho_1dH_k$ 的各项再乘一个 $q_j$，正好得到 $\rho_0 dH_{k+1}$。链的互相对合还可直接看出：每个函数都与动量无关。

## 22.3 多项式 Casimir 会同时规定链的两端

令 $\mathcal P_t=\pi_1-t\pi_0$，并组成 $C(t)=\sum_{k=0}^m t^{m-k}H_k$。注意 $dC(t)$ 只对流形变量求微分，$t$ 固定。展开得
$$
\mathcal P_t^\sharp dC(t)
=-t^{m+1}\rho_0dH_0
 +\sum_{k=0}^{m-1}t^{m-k}(\rho_1dH_k-\rho_0dH_{k+1})
 +\rho_1dH_m .
\tag{22.4}
$$
因此 $C(t)$ 是整个 Poisson 铅笔逐参数的 Casimir，当且仅当既有递推，又有 $\rho_0dH_0=0$、$\rho_1dH_m=0$。这是逐个多项式系数比较；只检查一个参数不够。反过来，Lenard 链的两端若未满足这两式，（22.4）一般不会是 Casimir。若 $\rho_0$ 可逆，第一个边界等式就迫使 $dH_0=0$，再用（22.2）逐步推出每个 $dH_k=0$。所以在非退化的起点上，不能以非恒定的有限多项式 Casimir 作为构造链的通法。

Lenard 递推在双 Hamilton 系统中的历史背景可参考 [Magri 关于可积 Hamilton 方程的原始论文](https://doi.org/10.1063/1.523777)。这里的结论有限维、只用给定的一条有限链，并未从相容性直接推断出足够多独立守恒量。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 在 $\mathbb R^4$ 中，令 $\pi_0=\partial_x\wedge\partial_y+\partial_z\wedge\partial_w$，$\pi_1=f\,\partial_x\wedge\partial_y$，其中 $f$ 为任意光滑函数。求相容性的充要条件。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 对例 22.4 只留两个模式，取 $H_0=q_1+q_2$。求直到 $H_3$ 的一条 Lenard 链，并求 $\rho_0dH_2$ 的时间 $t$ 流。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 在 $\mathbb R^3$ 中取 $\pi_0=\partial_y\wedge\partial_x$、$\pi_1=\partial_y\wedge\partial_z$。直接检验两者相容，并找一阶多项式 Casimir $C(t)=tH_0+H_1$，其中 $H_0=z$。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在平面上取 $\pi_0=\partial_x\wedge\partial_y$、$\pi_1=x\pi_0$。两者相容时，能否从 $H_0=y$ 在任一点邻域开始 Lenard 链？

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 假设 $\rho_0$ 处处可逆、$M$ 连通，$C(t)$ 对每个实数 $t$ 都是 $\mathcal P_t$ 的 Casimir。若 $C(t)$ 对 $t$ 为有限多项式，证明所有系数都是常数；并用例 22.4 中的 $H_0,H_1$ 算出一个不是 Casimir 的系数项，说明此结论不排除非平凡的 Lenard 链。

</div>
