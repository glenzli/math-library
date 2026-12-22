# 第十章　紧群上的矩阵系数为什么足够多

第九章已经算出不同不可约表示的矩阵系数彼此正交，可是正交不等于完备：也许还有非零函数与所有矩阵系数都正交。要排除这种可能，可以先用单位元附近的一小团质量，对函数作一个几乎不改变原貌的平均。平均是一种紧算子，它的非零特征空间维数有限，又对右平移不变。于是这些特征函数本身就可以读成有限维表示的矩阵系数。这个证明把普通 Fourier 级数中「三角函数足够多」的事实推广到不可交换的紧李群。

## 10.1 同右平移交换的卷积算子

设 $G$ 是紧李群，$e$ 为单位元，$\mu$ 是归一化双侧 Haar 测度。反演保持 $\mu$：反演的推前是同样归一化的 Haar 测度（可用左、右不变性和唯一性），所以换元可以用 $y^{-1}$。$L^2$ 内积取 $\langle f,g\rangle=\int_G\overline f g\,\mathrm d\mu$，对第二个变量线性。对连续核 $k:G\to\mathbb C$，定义
$$
(T_k f)(x)=(k*f)(x)=\int_G k(xy^{-1})f(y)\,\mathrm d\mu(y)
=\int_G k(t)f(t^{-1}x)\,\mathrm d\mu(t).
\tag{10.1}
$$
令右平移 $(R_a f)(x)=f(xa)$，则 $R_aR_b=R_{ab}$，并且由 Haar 右不变性，各 $R_a$ 都为酉算子。

**引理 10.1（紧性、对称性与右平移）。** $T_k$ 从 $L^2(G)$ 有界映入 $C(G)$，$\|T_k f\|_\infty\le \|k\|_2\|f\|_2$；视为 $L^2$ 上的算子时它紧。如果 $k(t^{-1})=\overline{k(t)}$，则 $T_k$ 自伴。对任意 $k$，都有 $T_kR_a=R_aT_k$。

**证明。** 对固定 $x$，$y\mapsto k(xy^{-1})$ 的 $L^2$ 范数正是 $\|k\|_2$，所以 Cauchy–Schwarz 给所述范数界。核 $K(x,y)=k(xy^{-1})$ 在紧空间 $G\times G$ 上连续，故当 $x$ 变化很小时，其关于 $y$ 的变化一致很小。具体地，
$$
|T_k f(x)-T_k f(x')|\le\|f\|_2\,\|K(x,\cdot)-K(x',\cdot)\|_2 .
$$
因此单位球的像等度连续且一致有界。Arzelà–Ascoli 定理给它在 $C(G)$ 中相对紧；由 $\|g\|_2\le\|g\|_\infty$，在 $L^2$ 中也相对紧。若 $k$ 满足反演共轭条件，则 $K(x,y)=\overline{K(y,x)}$，交换积分并共轭便得自伴性。在 $T_kR_a$ 中用 $z=ya$ 换元，得到核 $k(xaz^{-1})$，正是 $R_aT_k$ 的核。

## 10.2 用单位元附近的连续核逼近

**引理 10.2（自伴近似恒等核）。** 对单位元任意邻域 $U$，存在非负连续实核 $k$，支撑在 $U$ 中，满足 $k(t)=k(t^{-1})$、$\int_G k\,\mathrm d\mu=1$。对每个 $f\in C(G)$，当支撑缩向 $e$ 时，$\|T_k f-f\|_\infty\to0$。

**证明。** 在 $U\cap U^{-1}$ 内取支撑紧含其中且在 $e$ 为正的连续非负函数 $h$，用度量球的截断距离函数即可构造。$h(t)+h(t^{-1})$ 的积分为正，因为每个非空开集的 Haar 测度为正（正的光滑 Haar 密度已经在第八章构造）；除以其积分得到 $k$。由紧性和乘法连续，对任意 $\delta>0$ 有单位元邻域 $V$，使 $|f(t^{-1}x)-f(x)|<\delta$ 对所有 $x\in G$ 和 $t\in V$ 同时成立。只要核支撑在 $V$，由 (10.1) 与核的归一化，误差上界就是 $\delta$。

**定理 10.3（Peter–Weyl 的一致稠密部分）。** 连续有限维不可约酉表示的矩阵系数的线性张成在 $C(G)$ 的一致范数下稠密。

**证明。** 固定实对称核 $k$。由引理 10.1，它在 $L^2(G)$ 上是紧自伴算子。引用紧自伴谱定理：非零特征空间 $E_\lambda$ 有限维，全部非零特征空间的正交闭包等于 $(\ker T_k)^\perp$。每个 $E_\lambda$ 中的向量 $v$ 有连续代表元 $\lambda^{-1}T_kv$，且因 Haar 对非空开集赋正质量，这个代表元唯一。因为 $R_a$ 与算子交换，$E_\lambda$ 在右平移下不变；在该有限维空间中，这给连续酉表示，连续性可由对每个连续 $v$ 的 $\|R_av-R_{a_0}v\|_\infty\to0$ 验证。求值 $v\mapsto v(e)$ 是这个有限维空间上的线性泛函。对 $v\in E_\lambda$，
$$
v(x)=(R_xv)(e),
$$
所以 $v$ 是该表示的矩阵系数：若线性泛函写成 $\langle h,\cdot\rangle$，右侧就是 $\langle h,R_xv\rangle$。第九章的完全可约性将它表示成不可约矩阵系数的有限线性组合。

给定 $f\in L^2(G)$，将它分解为 $f=f_0+f_\perp$，其中 $f_0\in\ker T_k$，并取 $s$ 为有限个非零特征空间中的向量之和，使 $\|f_\perp-s\|_2$ 任意小。$T_k f_0$ 的连续代表元恒为零，故
$$
\|T_k f-T_k s\|_\infty\le\|k\|_2\|f_\perp-s\|_2 .
$$
右侧可以趋零，且 $T_k s$ 已是有限个矩阵系数的线性组合。最后对 $f\in C(G)$，先用引理 10.2 选 $k$，使 $T_k f$ 一致逼近 $f$，再对这个固定的核用有限谱空间逼近 $T_k f$。两步合起给出一致稠密性。这里的关键是第二步用 $T_k:L^2\to C$ 的界把平方积分收敛提升到一致收敛；并没有断言任意 Fourier 部分和对连续函数都一致收敛。可对读 [MIT 的 Peter–Weyl 证明讲义](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec10.pdf)。

## 10.3 Fourier 读数由数值变为矩阵

**推论 10.4（正交基与 Parseval）。** 每种不可约酉表示选一个代表 $\rho$，取酉基，记 $d_\rho=\dim V_\rho$，矩阵读数为
$$
\widehat f(\rho)=\int_G f(x)\rho(x)^*\,\mathrm d\mu(x).
$$
则 $\{\sqrt{d_\rho}\,\rho_{ij}\}_{\rho,i,j}$ 是 $L^2(G)$ 的正交归一基。于是
$$
f=\sum_\rho d_\rho\,\operatorname{tr}\!\big(\widehat f(\rho)\rho(\cdot)\big)
\quad\text{在 } L^2 \text{ 中},\qquad
\|f\|_2^2=\sum_\rho d_\rho\|\widehat f(\rho)\|_{\rm HS}^2,
\tag{10.2}
$$
其中 $\|A\|_{\rm HS}^2=\sum_{i,j}|A_{ij}|^2$。

**证明。** 由第九章的 Schur 正交，矩阵元乘上 $\sqrt{d_\rho}$ 后已经正交归一；定理 10.3 给出它们在 $C(G)$ 中的一致稠密性。由于 $\mu$ 是紧度量空间上的有限正则测度，$C(G)$ 在 $L^2$ 中稠密：可用内紧外开的集夹逼指示函数，再取介于零和一的连续函数，以测度差控制平方积分误差；最后用简单函数逼近一般 $L^2$ 函数。于是正交系统完备。由 $\widehat f(\rho)_{ji}=\int f(x)\overline{\rho_{ij}(x)}\,\mathrm d\mu(x)$，每种 $\rho$ 的基展开正合为迹式，Hilbert 空间的 Parseval 恒等式给第二式。

**例 10.5。** 对圆群，$d_\rho=1$、$\rho(e^{i\theta})=e^{in\theta}$（$n\in\mathbb Z$），(10.2) 就是平方积分意义下的 Fourier 级数。非交换群的区别是同一个不可约标签往往对应一整块矩阵。例如固定 $L^2$ 函数 $f=\rho_{ij}$，它的读数在 $\rho$ 之外全为零，在 $\rho$ 处是 $E_{ji}/d_\rho$；转置的指标来自 Fourier 读数中的伴随而不是另加的约定。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在圆群取 $k(\theta)=1+\cos\theta$。求 $T_k$ 在 $e^{in\theta}$ 上的特征值、像空间和核，说明它为何是有限秩自伴算子。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 对圆群的 $k_N(\theta)=N^{-1}|\sum_{j=0}^{N-1} e^{ij\theta}|^2$，证明它非负、偶对称、积分为一，但不必紧支撑在一个小角区间。证当 $\delta\le|\theta|\le\pi$ 时 $k_N\le[N\sin^2(\delta/2)]^{-1}$，由此证明 $T_{k_N}f\to f$ 对连续 $f$ 一致成立。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 设 $\rho,\sigma$ 是不同构的不可约酉表示且 $d_\rho\ge2$，取 $f=3\rho_{12}-2\rho_{21}+\chi_\sigma$。算出它在 $\rho,\sigma$ 两个代表处的读数、所有其他读数和 $\|f\|_2^2$。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 对函数 $f=\rho_{ij}$，计算共轭平均 $C f(x)=\int f(a^{-1}xa)\,\mathrm d\mu(a)$。说明为什么所得函数在共轭下不变，并证明 $C^2=C$ 对所有连续 $f$ 成立。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 按 (10.1) 的卷积与 (10.2) 的伴随约定，证明 $\widehat{f*g}(\rho)=\widehat g(\rho)\widehat f(\rho)$，注意顺序。对 $f=\rho_{12},g=\rho_{21}$（$d_\rho\ge2$）用此式求 $f*g$ 和 $g*f$。

</div>
