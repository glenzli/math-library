# 第七十三章　可数生成的模怎样吸收标准无限列模

有限维 Hilbert 空间总能通过正交补成为更大空间的一部分，但前面已经见到，Hilbert 模的闭子模可能没有正交补，单纯把一个模等距嵌入另一个模并不够用。对于可数生成的 Hilbert 模，我们却能从上一章的稠密生成行中构造一个特殊的等距嵌入，其伴随也被显式控制。这使得它的像成为标准无限列模的正交直和分量，再经过无限坐标的重排，便得到吸收整份模的稳定化定理。

## 73.1　可数直和与坐标重排

对可数族 Hilbert $\mathcal A$ 模 $(E_j)$，定义
$$
\bigoplus_{j\ge1}E_j
=\left\{(x_j):x_j\in E_j,\quad
\sum_{j\ge1}\langle x_j,x_j\rangle_{E_j}\text{ 范数收敛}\right\},
$$
装备内积 $\sum_j\langle x_j,y_j\rangle_{E_j}$。其交叉级数收敛性、完备性和有限支撑向量稠密性可用[第七十章](70_standard_infinite_hilbert_modules_and_compact_matrices.md)的同样有限片段估计证明；这里逐项空间从 $\mathcal A$ 变为 $E_j$，但命题 70.1 证明中只需要每个坐标空间完备、有限直和范数三角不等式及正平方和的坐标范数界，这三条在第七十二章已成立。

记由标准模 $H_{\mathcal A}$ 的可数份副本构成的直和为 $H_{\mathcal A}^{(\infty)}$。固定一个双射 $\mathbb N_{\ge1}\times\mathbb N_{\ge1}\to\mathbb N_{\ge1}$，对只有有限个非零双下标坐标的向量进行重排，定义到 $H_{\mathcal A}$ 的等距内积保持映射：两侧的内积都是同一有限和。这样的双有限支撑向量稠密于 $H_{\mathcal A}^{(\infty)}$，因为可以先截断到有限行，再在每行保留有限坐标。其像恰为普通有限支撑列，所以也稠密。两边完备，映射唯一延拓为满射、保持内积的模同构
$$
H_{\mathcal A}^{(\infty)}\cong H_{\mathcal A}.
$$
满射的内积保持同态以逆为伴随，因为 $\langle Vx,Vz\rangle=\langle x,z\rangle$ 可用 $Vz$ 替换任意目标向量。这样的映射称为酉模同构。可数直和的分量重排也按同样方式在有限支撑向量上定义，再通过完备性延拓。

## 73.2　把生成行变为真正带正交补的等距嵌入

**定理 73.1（可伴随等距嵌入）。** 设 $E$ 可数生成，则存在可伴随算子 $V:E\to H_{\mathcal A}^{(\infty)}$，满足 $V^*V=1_E$。从而 $E$ 与标准无限列模的一个正交直和分量酉同构。

**证明。** 零模情形直接成立。若 $E\ne0$，由定理 72.1 取收缩生成行 $T:H_{\mathcal A}\to E$ 和 $h=TT^*$，令 $q=1_E-h$，这是正收缩。因为 $h$ 值域稠密，对 $x=hy$ 有
$$
\|q^Nx\|
\le\|q^Nh\|\|y\|
\le\sup_{0\le t\le1} t(1-t)^N\|y\|\le\frac{\|y\|}{N+1}.
$$
最后的不等式由 $t(1-t)^N$ 在 $[0,1]$ 上的最大值在 $t=1/(N+1)$ 处取得（$N\ge1$）。由 $\|q^N\|\le1$ 和稠密性推广到任意 $x\in E$：$q^Nx\to0$。

定义 $Vx$ 的第 $j+1$ 行为 $T^*q^{j/2}x$，$j=0,1,\ldots$。有限行的内积之和满足
$$
\begin{aligned}
\sum_{j=0}^{N-1}\langle T^*q^{j/2}x,T^*q^{j/2}y\rangle
&=\sum_{j=0}^{N-1}\langle x,hq^j y\rangle\\
&=\langle x,(1_E-q^N)y\rangle .
\end{aligned}
$$
这里 $h=1_E-q$ 与 $q$ 交换，故正平方和为伸缩求和。取 $y=x$ 并令 $N\to\infty$，证明 $Vx$ 属于直和且 $\langle Vx,Vx\rangle=\langle x,x\rangle$。任取两个向量，上式给出保持内积的等式。故 $V$ 是等距模同态。

还必须证明它可伴随。先考虑有限行的分析算子 $V_N:E\to\bigoplus_{j=0}^{N-1}H_{\mathcal A}$，其伴随有限和为
$$
V_N^*(y_0,\ldots,y_{N-1})=\sum_{j=0}^{N-1}q^{j/2}T y_j .
$$
该公式由有限内积展开得到。由于 $V_N^*V_N=1_E-q^N$，范数不超过一；所以 $\|V_N^*\|\le1$。对任意 $y=(y_j)_{j\ge0}$ 属于可数直和，有限和 $\sum_{j=0}^{N-1}q^{j/2}Ty_j$ 为 Cauchy：从第 $m$ 项到第 $n$ 项的尾和可以用 $V_{n+1}^*$ 作用于仅该区间保留的截断列，故范数不超过此尾段直和范数，趋于零。由完备性定义 $U(y)$ 为这些和的极限，它有界且 $\|U\|\le1$。对有限截断写伴随恒等式再取极限，知 $\langle Vx,y\rangle=\langle x,U y\rangle$，故 $U=V^*$，且 $V^*V=1_E$。可伴随性的证明不能从“$V$ 等距”一语跳过。

最后 $VV^*$ 是自伴投影，像恰为 $VE$，并且
$$
H_{\mathcal A}^{(\infty)}
=VE\oplus(1-VV^*)H_{\mathcal A}^{(\infty)}.
$$
这由投影的互补分解和交叉内积为零成立。借助 73.1 节的重排酉同构读回标准模，即得到所述正交分量。

## 73.3　稳定化与吸收

**定理 73.2（Kasparov 稳定化，含幺基础代数情形）。** 若 $E$ 是可数生成 Hilbert $\mathcal A$ 模，则有酉模同构
$$
E\oplus H_{\mathcal A}\cong H_{\mathcal A}.
$$

**证明。** 由定理 73.1，存在闭 Hilbert 子模 $F$ 使 $H_{\mathcal A}\cong E\oplus F$。取可数直和并利用 73.1 节坐标重排，
$$
\begin{aligned}
H_{\mathcal A}
&\cong \bigoplus_{j\ge1}H_{\mathcal A}\\
&\cong\left(\bigoplus_{j\ge1}E\right)
\oplus\left(\bigoplus_{j\ge1}F\right).
\end{aligned}
$$
第二个映射通过在每个行内使用原酉同构，再将整个 $E$ 分量族和 $F$ 分量族分开得到，保持有限和内积并延拓至完备模。现在额外增加的一份 $E$ 可以通过把所有旧 $E$ 分量向后移动一位，把新增的放在首位来吸收，$F$ 分量保持不变。这个分量重排是满的内积等距同构，所以
$$
E\oplus H_{\mathcal A}
\cong \left(\bigoplus_{j\ge1}E\right)
\oplus\left(\bigoplus_{j\ge1}F\right)
\cong H_{\mathcal A}.
$$
这并不说明 $E$ 本身必须是有限列模或标准无限列模；结论需要加上完整的标准模，而且本章不把含幺情形的证明默认为任意非含幺基础代数的完整论证。

构造还提供一套代数值的 Parseval 公式。将 $T$ 的生成行写作第七十二章中 $\xi_i$，则 $Vx$ 的双下标坐标为 $\langle \xi_i,q^{j/2}x\rangle=\langle q^{j/2}\xi_i,x\rangle$。经过重排可得到序列 $(\eta_k)$，每个 $\eta_k$ 为某个 $q^{j/2}\xi_i$，满足
$$
\langle x,y\rangle=\sum_{k\ge1}\langle x,\eta_k\rangle\langle\eta_k,y\rangle,\qquad
x=\lim_{N\to\infty}\sum_{k=1}^N\eta_k\langle\eta_k,x\rangle .
$$
第一式来自 $V$ 保持内积，第二式来自对标准列模的有限截断 $P_N$ 使用 $V^*P_NVx\to V^*Vx=x$，其中把 $V$ 与重排酉同构复合。这样的向量族称为 Parseval 模框架；它不被要求正交。注意范数极限在模向量上成立，相应的算子和严格趋于单位，并不必在算子范数下收敛。

## 习题

[查看本章题解](SOLUTIONS.md#第七十三章)

<div data-mb-exercise="ch73-ex01">

**练习 73.1（单坐标生成的伸缩级数）。** 令 $E=\mathcal A$，$Ta=r a_1$，其中 $0<r\le1$。写出定理 73.1 构造的 $Vx$，并通过几何级数直接验证它保持内积。

</div>

<div data-mb-exercise="ch73-ex02">

**练习 73.2（逐向量误差不一定有一致速度）。** 取 $E=H_{\mathcal A}$，$T=D_{(2^{-j}1)}$，$h=TT^*$，$q=1-h$。证明 $q^N x\to0$ 对每个 $x$ 成立，但每个 $N\ge1$ 时 $\|q^N\|=1$。指出这对 $\|1-V_N^*V_N\|$ 的影响。

</div>

<div data-mb-exercise="ch73-ex03">

**练习 73.3（可伴随等距映射的补模）。** 若 $V:E\to F$ 可伴随且 $V^*V=1_E$，证明 $VE$ 为闭子模且其正交补恰为 $\ker V^*$。写出任意 $z\in F$ 两个分量的公式。

</div>

<div data-mb-exercise="ch73-ex04">

**练习 73.4（有限列模的直接吸收）。** 对 $E=\mathcal A^m$，写出无需生成行的具体酉同构 $\mathcal A^m\oplus H_{\mathcal A}\to H_{\mathcal A}$。验证它和逆都保持内积。

</div>

<div data-mb-exercise="ch73-ex05">

**练习 73.5（有限 Parseval 框架并不正交）。** 在 $E=\mathcal A$ 中取 $\eta_1=\eta_2=2^{-1/2}1$。验证 73.3 节的两个框架恒等式，计算它们的交叉内积，求对应的分析算子 $V:E\to\mathcal A^2$ 的像投影。

</div>
