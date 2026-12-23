# 第二十三章　一般紧流形上的 Hodge 分解与 Green 算子

平直环面的 Hodge 分解可以把零频留作调和项，再把所有别的频率分别除以它们的特征值。一般紧流形没有全局 Fourier 基，这个思路却还有一半能保留：真正妨碍求逆的仍只是调和核，只要在它的正交补上能给能量一个正下界，便可用弱方程构造逆。本章说明这个下界来自一阶估计和紧嵌入，而不是来自事先知道谱；由此建立全局光滑分解，并证明每个 de Rham 类不仅至多而且恰有一个调和代表。

## 23.1　弱调和核之外为什么有正的能量间隔

设 $M$ 是紧的光滑定向 Riemann 流形，无边界。固定阶数 $k$，记 $L^2_k$ 为平方可积的 $k$ 阶形式，$H^1_k$ 为具有一阶弱导数也平方可积的 Sobolev 空间，可以用
$$
\|u\|_{H^1}^2=\|u\|_2^2+\|\nabla u\|_2^2
$$
从光滑形式完成。记能量双线性型为 $Q(u,v)=\langle du,dv\rangle_2+\langle\delta u,\delta v\rangle_2$。由[上一章的 Weitzenböck 估计](22_weitzenbock_curvature_energy_and_bochner_vanishing.md)及曲率有界，$Q(u,u)+\|u\|_2^2$ 与 $\|u\|_{H^1}^2$ 在常数倍意义下等价：一边由曲率积分的范数上界给出，另一边由 $d,\delta$ 是具有有界局部系数的一阶算子给出，先在光滑形式上算，再由稠密性延拓。

以下明确采用两个局部分析结果：紧流形上 $H^1_k\hookrightarrow L^2_k$ 的紧嵌入（Rellich），以及具有光滑系数、椭圆的 Laplacian 型方程的弱解正则性。具体地，当 $u\in H^1_k$ 在弱意义下满足 $\Delta u=f$ 且 $f$ 光滑时，$u$ 光滑。前文的 Weitzenböck 公式说明 $\Delta$ 的主符号为 $|\xi|_g^2I$，所以这一椭圆正则性适用于这里的形式算子。可对照 [Dyatlov 的分析讲义](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf)中的紧流形 Sobolev 理论和 Hodge 一章。

**命题 23.1（调和维数有限与能量间隔）。** 弱调和核
$$
\mathcal H^k=\{u\in H^1_k:du=0,\ \delta u=0\}
$$
由光滑形式组成且是有限维的。存在 $c>0$，使对所有 $u\in H^1_k$ 且 $u\perp_{L^2}\mathcal H^k$，
$$
Q(u,u)\ge c\|u\|_2^2.
$$

**证明。** 弱调和形式满足 $Q(u,v)=0$ 对所有 $v\in H^1_k$，故 $\Delta u=0$ 分布意义成立，由正则性可知光滑。在核内，上一段的范数等价给 $\|u\|_{H^1}\le C\|u\|_2$。若核无限维，可在内取一列 $L^2$ 正交规范向量；它们有统一的 $H^1$ 界，故有 $L^2$ 收敛子列，与每两项的距离相同且非零矛盾。于是核有限维，并在 $L^2$ 中闭。

若能量间隔失效，可在核的正交补内取 $u_j$，满足 $\|u_j\|_2=1$、$Q(u_j,u_j)\to0$。这些点在 $H^1$ 有界，故可取同一子列在 $H^1$ 弱收敛、在 $L^2$ 强收敛到 $u$。因为 $d,\delta:H^1\to L^2$ 连续，而 $du_j,\delta u_j$ 都强趋零，极限满足 $du=\delta u=0$。另一方面，强 $L^2$ 极限仍与核正交且范数为一，矛盾。$\square$

## 23.2　Green 算子与三个相互正交的部分

写 $P_k$ 为 $L^2_k$ 到 $\mathcal H^k$ 的正交投影。有了命题 23.1，$Q$ 在 $H^1_k\cap(\mathcal H^k)^\perp$ 上不仅非负，而且强制：将 $\|u\|_{H^1}^2\le C(Q(u,u)+\|u\|_2^2)$ 与间隔合用，得 $Q(u,u)\ge c'\|u\|_{H^1}^2$。这个子空间在 $H^1$ 中闭，因而本身是 Hilbert 空间。

**定理 23.2（Green 算子与 Hodge 分解）。** 对每个 $f\in L^2_k$，有唯一的 $G_k f\in H^1_k\cap(\mathcal H^k)^\perp$ 满足
$$
\Delta G_kf=f-P_kf
$$
的弱形式。若 $f$ 光滑，则 $G_k f$ 光滑。每个光滑 $k$ 阶形式 $\alpha$ 有分解
$$
\alpha=P_k\alpha+d\delta G_k\alpha+\delta dG_k\alpha,
$$
三项分别为调和、恰当和余恰当形式，且 $L^2$ 两两正交。

**证明。** 在核的正交补上，$v\mapsto\langle f-P_k f,v\rangle_2$ 是有界泛函，$Q$ 有界且强制，所以 Lax–Milgram 定理给存在唯一的 $u=G_k f$，使 $Q(u,v)=\langle f-P_kf,v\rangle_2$ 对该子空间的 $v$ 成立。对 $v\in\mathcal H^k$ 两边都为零；拆任意 $v\in H^1_k$ 为核分量和正交分量，知弱方程在全部测试上成立。若 $f$ 光滑，右端也光滑，因为 $P_k$ 的像是有限维的光滑核，故正则性给 $G_kf$ 光滑。展开 Laplacian 就得到三项公式。

调和形式与恰当、余恰当形式正交，由 $d h=\delta h=0$ 与积分分部。对任意光滑 $\beta,\gamma$，$\langle d\beta,\delta\gamma\rangle_2=\langle d(d\beta),\gamma\rangle_2=0$，故后两类也正交，分解三项唯一。若阶数为零或顶阶，超出范围的形式空间约定为零，同一结论仍成立。$\square$

在光滑形式上还可看出 Green 算子与 $d,\delta$ 交换（右侧记在对应阶数上的 Green 算子）。例如从 $\Delta d=d\Delta$ 得 $\Delta dG_k\alpha=d\alpha$；因为 $d\alpha$ 和 $dG_k\alpha$ 都是恰当形式，它们均与对应调和核正交。由正规化弱逆的唯一性，$dG_k\alpha=G_{k+1}d\alpha$。对 $\delta$ 使用 $\Delta\delta=\delta\Delta$ 和余恰当性同理。这些交换式不需要把 $G_k$ 当作可在调和核上取逆的算子。

## 23.3　从分解返回到 de Rham 类

**推论 23.3（调和代表与最小范数）。** 每个 $H^k_{\mathrm{dR}}(M)$ 中的类有唯一调和代表，而且这个代表在同类的光滑闭形式中有最小 $L^2$ 范数。

**证明。** 若 $d\alpha=0$，上式的余恰当项为零，例如由交换式 $dG_k\alpha=0$ 直接得到。故 $\alpha$ 只差一个恰当形式就等于 $P_k\alpha$。若两个调和代表同类，其差既调和又恰当，与自身正交，必为零。任何同类代表形如 $h+d\eta$，由正交性有 $\|h+d\eta\|_2^2=\|h\|_2^2+\|d\eta\|_2^2$，所以最小。$\square$

由 $\delta$ 与 Hodge 星的关系，$d h=\delta h=0$ 推出 $d(\star h)=\delta(\star h)=0$。非零调和 $h$ 满足 $\int_M h\wedge\star h=\|h\|_2^2>0$，于是得到[第十三章的积分对偶](13_integration_pairing_and_de_rham_duality.md)在紧定向流形上的另一种解释：用度量从每个非零上同调类选出一个确实与它配对非零的类。这里只在紧、无边界情形工作；有边界时积分分部会留下边界项，需要指定边界条件后再谈相应分解。

## 习题

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 对紧定向无边界的 $n$ 维流形，描述 $\mathcal H^0$ 与 $\mathcal H^n$。如果流形有 $r$ 个连通分支，这两个空间的维数各是多少？

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 设 $k\ge1$，若 $\alpha$ 是光滑闭 $k$ 阶形式，证明 $\beta=\delta G_k\alpha$ 给规范化的原始势 $d\beta=\alpha-P_k\alpha$，且 $\delta\beta=0$、$\beta\perp\mathcal H^{k-1}$。再证明满足这两个附加条件的势至多有一个。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 对紧连通无边界的 $M$，给定光滑函数 $f$。求 $\Delta u=f$ 存在光滑解的充要条件，并证明在 $\int_M u=0$ 的条件下解唯一，且 $\|u\|_2\le c^{-1}\|f\|_2$，其中 $c$ 是零阶能量间隔常数。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 在周长为 $L$ 的平直圆周上，对 $f(s)=a+\cos(2\pi m s/L)$（$m$ 为非零整数）求 $P_0 f$ 与 $G_0f$。直接代回算子，核对 Green 方程没有试图反解常数项。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 利用上一章对 $S^2\times\mathbb T^2$ 的调和一形式的描述，求 $b_1$ 和 $b_3$。任选一个明确的一阶调和形式，写出其对偶的三阶调和形式，并验证两者积分配对非零。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十三章)
