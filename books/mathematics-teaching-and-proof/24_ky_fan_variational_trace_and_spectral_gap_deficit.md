# 第二十四章　选出最优子空间：最大迹变分与谱隙亏量

上一章讨论实对称矩阵的谱和对角线之间的完整主序条件。它的一个自然后续问题是：如果不要求整条对角线，只想选出若干个相互正交的方向，让这些方向的二次型读数之和尽量大，最优答案是什么？用谱定理可以把问题变为一组介于零和一之间的权，但证明不仅要给出上界，还应识别达到上界的具体子空间以及没达到上界时的误差。以下从投影的迹公式出发，建立一份可以逐项核对的亏量证书。

## 24.1 正交投影的谱权重

设 $A\in\mathbb R^{n\times n}$ 是实对称矩阵，特征值按非增次序为

$$
\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_n,
$$

对应一组标准正交特征向量 $e_1,\ldots,e_n$。若 $E$ 是 $k$ 维子空间（$1\le k\le n$），用 $P_E$ 表示它的正交投影，取 $E$ 的标准正交基 $v_1,\ldots,v_k$，则

$$
\operatorname{tr}(P_E A)
=\sum_{j=1}^k v_j^\mathsf T A v_j
=\sum_{i=1}^n\lambda_i p_i,\qquad
p_i=\|P_E e_i\|_2^2.
$$

第一式用 $P_E=\sum_j v_jv_j^\mathsf T$ 及迹的循环性质；第二式可在 $A$ 的特征基中直接读取对角元素。权重满足

$$
0\le p_i\le1,\qquad \sum_i p_i=\operatorname{tr}(P_E)=k.
$$

这里第一条来自正交投影不增加范数，第二条因为投影的本征值在其像空间上为一、核空间上为零。并非任意满足这两个简单条件的数列都必须在某个证明步骤被实现为投影权重；下面只需要把投影实际给出的权重放入这些限制中。

## 24.2 最大迹及逐项非负亏量

定义前 $k$ 个特征值之和 $S_k(A)=\sum_{i=1}^k\lambda_i$。

**定理 24.1（Ky Fan 最大迹原理）。** 对实对称矩阵 $A$，

$$
S_k(A)=\max_{\dim E=k}\operatorname{tr}(P_EA)
=\max_{\substack{v_1,\ldots,v_k\\\text{标准正交}}}
\sum_j v_j^\mathsf TAv_j.
$$

当 $k<n$ 时，选任意 $\eta\in[\lambda_{k+1},\lambda_k]$，对任意 $k$ 维子空间有精确亏量

$$
S_k(A)-\operatorname{tr}(P_EA)=
\sum_{i\le k}(\lambda_i-\eta)(1-p_i)
+\sum_{i>k}(\eta-\lambda_i)p_i.
$$

两组求和均逐项非负。

**证明。** 原亏量展开为 $\sum_{i\le k}\lambda_i(1-p_i)-\sum_{i>k}\lambda_i p_i$。由 $\sum_i p_i=k$，有 $\sum_{i\le k}(1-p_i)=\sum_{i>k}p_i$，故加入和减去同一个 $\eta$ 倍数不改变原式，得到精确亏量公式。因为 $\eta$ 介于两个相邻特征值之间，两个非负和的每个系数和权重均非负，从而得到最大值的上界。取 $E=\operatorname{span}(e_1,\ldots,e_k)$，这时前 $k$ 个 $p_i=1$、其余为零，亏量为零，上界确实能达到。当 $k=n$，唯一全空间投影为单位矩阵，结论直接为迹等式。$\square$

这份证明的要点不是仅说“大特征值应获得更多权重”，而是给出一个确切的恒等式，每个非负项都记录了某部分谱权重的错误分配。选择中间位置的 $\eta$ 只是一种账目整理方式，不是额外的参数假设。

等号条件也可以从同一恒等式读出：当 $k<n$ 时，若 $\lambda_i>\eta$ 则在最优解中必有 $p_i=1$；若 $\lambda_i<\eta$ 则必有 $p_i=0$。正交投影满足 $p_i=1$ 当且仅当 $e_i\in E$，因为 $\|e_i\|^2=\|P_Ee_i\|^2+\|(\operatorname{Id}-P_E)e_i\|^2$；而 $p_i=0$ 等价于 $e_i$ 与 $E$ 垂直。于是最大化子空间必须包含所有严格大于临界值的特征空间、与所有严格小于临界值的特征空间垂直，其余维数可以从特征值恰为临界值的空间中选择。存在重根时这类最大化子空间未必唯一。

## 24.3 谱隙提供子空间误差控制

现在假定 $1\le k<n$ 且 $\gamma=\lambda_k-\lambda_{k+1}>0$，令 $E_*$ 为前 $k$ 个特征向量张成的子空间。它不依赖在重根子空间内部如何选基，因为谱隙位于第 $k$ 个特征值之后。

**定理 24.2（亏量控制投影距离）。** 对任意 $k$ 维子空间 $E$，记 $\Delta=S_k(A)-\operatorname{tr}(P_EA)$，则

$$
\Delta\ge\frac{\gamma}{2}\|P_E-P_{E_*}\|_{\mathrm F}^2.
$$

此外 $E_*$ 是最大化子空间的唯一选择。

**证明。** 在定理24.1 的亏量公式中取 $\eta=\lambda_{k+1}$。第一组系数至少为 $\gamma$，第二组非负，所以

$$
\Delta\ge\gamma\sum_{i\le k}(1-p_i)
=\gamma\sum_{i>k}p_i.
$$

另一方面，用两个投影的自伴性、幂等性和相同迹，

$$
\begin{aligned}
\|P_E-P_{E_*}\|_{\mathrm F}^2
&=\operatorname{tr}(P_E)+\operatorname{tr}(P_{E_*})
-2\operatorname{tr}(P_EP_{E_*})\\
&=2k-2\sum_{i\le k}p_i
=2\sum_{i\le k}(1-p_i).
\end{aligned}
$$

结合得到结论。如果达到最大迹，则亏量为零，正谱隙迫使投影距离为零，即 $E=E_*$。$\square$

这一界的系数还是锐的。将 $E_*$ 中的 $e_k$ 换为 $\cos\vartheta\,e_k+\sin\vartheta\,e_{k+1}$，其余 $e_1,\ldots,e_{k-1}$ 不变。新的读数只损失 $(\lambda_k-\lambda_{k+1})\sin^2\vartheta$，而投影距离平方为 $2\sin^2\vartheta$，恰取等。

如果没有谱隙，这个不等式右侧恒为零，不能证明某个指定最优子空间附近的稳定性。确实若 $\lambda_k=\lambda_{k+1}$，上述旋转能改变子空间而完全不改变最优迹。稳定性的前提不可由最大值结论自动补出。

## 24.4 极小极大中为何需要维数相交

另一个常见谱变分方式是不求一组正交方向的和，而是在子空间中考察单位向量的最小二次型值。

**命题 24.3（Courant–Fischer 的一侧形式）。** 有

$$
\lambda_k(A)=
\max_{\dim E=k}\ \min_{\substack{x\in E\\\|x\|_2=1}}x^\mathsf TAx.
$$

**证明。** 取前 $k$ 个特征向量的张成空间，任意其中的单位向量的读数是 $\lambda_1,\ldots,\lambda_k$ 的非负单位和加权平均，故最小值为 $\lambda_k$。这提供所求最大值的下界。反过来，任意 $k$ 维子空间 $E$ 与后 $n-k+1$ 个特征向量张成的子空间 $F$ 有非零交集，因为维数之和为 $n+1$。取交集中某单位向量，由它在 $F$ 中，读数不超过 $\lambda_k$，故 $E$ 内的最小值不超过 $\lambda_k$。两个方向合并即得结论。$\square$

这个证明用的是一个必然存在的具体交向量，不需要假设任意子空间都含有某个特征向量。用维数保证非空，是证明极小极大时常见的关键步骤。

如果对称矩阵 $A,B$ 满足 $\|A-B\|_{\rm op}\le\varepsilon$，则所有单位向量上的二次型读数差都不超过 $\varepsilon$。对命题24.3 的内层最小值和外层最大值，逐次保持这一统一误差，得

$$
|\lambda_k(A)-\lambda_k(B)|\le\varepsilon.
$$

对于 $S_k$，也可直接使用最大迹原理：任意秩 $k$ 投影在 $A-B$ 上的迹读数绝对值不超过 $k\varepsilon$，所以 $|S_k(A)-S_k(B)|\le k\varepsilon$。不同形式的变分证书各自突出不同对象，一个控制单个特征值，一个控制选出一组方向后的总读数。

## 习题

<div data-mb-exercise="ch24-ex01">

设 $A=\operatorname{diag}(7,4,1,-2)$，取 $E=\operatorname{span}(e_1,\frac{\sqrt3}{2}e_2+\frac12e_3)$。计算在该二维空间上的迹读数、亏量以及投影距离平方。核对谱隙亏量界是否取等。

</div>

<div data-mb-exercise="ch24-ex02">

设 $A=\operatorname{diag}(5,3,3,1)$，$k=2$。刻画所有达到最大迹的二维子空间，并给出两个不同的例子。说明为何没有唯一性。

</div>

<div data-mb-exercise="ch24-ex03">

对于谱为 $(8,5,2,0)$ 的实对称矩阵，若某二维子空间的迹读数为 $12.7$，通过谱隙亏量界给出其投影相对最优投影的 Frobenius 距离上界。

</div>

<div data-mb-exercise="ch24-ex04">

设 $A=\operatorname{diag}(5,3,1)$。根据极小极大证明 $\lambda_2=3$，具体写出一个达到最大下界的子空间，并说明为何每个二维子空间中都有二次型读数不超过三的单位向量。

</div>

<div data-mb-exercise="ch24-ex05">

设 $A,B$ 为四阶实对称矩阵且 $\|A-B\|_{\rm op}\le1/5$。已知 $A$ 的特征值按非增次序为 $6,4,2,0$。给出 $B$ 每个特征值的包含区间以及前两个特征值之和的误差上界；说明这些估计是否要求知道 $A,B$ 的特征向量相近。

</div>
