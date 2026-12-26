# 习题解答

## 第一章　一条线性轨道怎样走进每个开集

<div data-mb-solution="sol-hypercyclic-01-01" data-mb-for="hypercyclic-01-01">

**1.1** $T^m x$ 的轨道恰为从 $T^m x$ 开始的尾轨道，删去有限前缀保持稠密。对 $\gamma\ne0$，连续可逆映射 $y\mapsto\gamma y$ 把稠密集送到稠密集，而 $T^n(\gamma x)=\gamma T^n x$，所以 $\gamma x$ 也超循环。最后从 $T x$ 起的尾轨道都包含在 $T(X)$ 中，故 $T(X)$ 的闭包为 $X$。

</div>

<div data-mb-solution="sol-hypercyclic-01-02" data-mb-for="hypercyclic-01-02">

**1.2** 由 $\varphi(T^n x)=\mu^n\varphi(x)$，任一轨道的泛函值列是等比序列。若 $\varphi(x)=0$，它恒为零。若 $\varphi(x)\ne0$ 且 $|\mu|\leq1$，它有界；若 $|\mu|>1$，所有项的模都至少为 $|\varphi(x)|$。三种情形都不能在 $\mathbb K$ 中稠密。另一方面，非零线性泛函满射到 $\mathbb K$，且连续，因此若某条轨道稠密，则其泛函值应稠密。确切地说，$\mathbb K$ 中任一非空开集有非空开原像，必与稠密轨道相交。这就得到矛盾。在非零有限维复空间中，复线性对偶算子 $\varphi\mapsto\varphi\circ T$ 有特征值和非零特征泛函，故可应用此障碍。

</div>

<div data-mb-solution="sol-hypercyclic-01-03" data-mb-for="hypercyclic-01-03">

**1.3** 向左移 $n$ 个坐标不会增大上确界范数，故 $\|B^n\|\leq1$。若 $e_n$ 只在第 $n$ 坐标取一，则 $B^n e_n=e_0$，所以范数恰为 $1$。由 $(\lambda B)^n=\lambda^nB^n$，得 $\|(\lambda B)^n\|=|\lambda|^n$。若 $|\lambda|\leq1$，这些范数连同 $\|T^0\|=1$ 一致有界，因此没有稠密轨道。

</div>

<div data-mb-solution="sol-hypercyclic-01-04" data-mb-for="hypercyclic-01-04">

**1.4** 给定 $X\times X$ 中两个非空开集 $U,V$，用最大范数可找到非空开矩形 $U_1\times U_2\subseteq U$、$V_1\times V_2\subseteq V$。由 $T$ 混合，对每个 $i=1,2$，充分大的每个 $n$ 都有 $x_i\in U_i$ 使 $T^n x_i\in V_i$。取两个起始时刻阈值的较大者，从此之后可以同时选 $x_1,x_2$，且 $(T\oplus T)^n(x_1,x_2)=(T^n x_1,T^n x_2)\in V$。因此 $T\oplus T$ 混合。

</div>

<div data-mb-solution="sol-hypercyclic-01-05" data-mb-for="hypercyclic-01-05">

**1.5** 为每个 $k$ 取 $m_k\geq0$ 使 $v^{(k)}$ 在 $j>m_k$ 时坐标为零。令 $n_0=0$，递归选 $n_k$ 充分大，使 $n_k>n_{k-1}+m_{k-1}$（首次只要求 $n_1>0$）和

$$
|\lambda|^{-n_k}\|v^{(k)}\|_\infty\leq2^{-k}|\lambda|^{-n_{k-1}} .
$$

因为 $|\lambda|>1$，每步都可以达到。各项的范数之和至多 $\sum_k2^{-k}$，所以级数在完备的 $c_0$ 中收敛。令 $T=\lambda B$。应用 $T^{n_k}$ 时，所有之前各项的支撑都位于第 $n_k$ 个坐标以前，故被消去。第 $k$ 项恰变为 $v^{(k)}$，因为 $B^{n_k}R^{n_k}=I$。余下部分的范数至多

$$
\sum_{j>k}|\lambda|^{n_k-n_j}\|v^{(j)}\|_\infty
\leq\sum_{j>k}2^{-j}|\lambda|^{n_k-n_{j-1}}
\leq2^{-k}.
$$

因稠密集的每个元素在 $v^{(k)}$ 中出现在任意大的指标上，轨道能任意精确地逼近这些元素，因此稠密。

</div>

## 第二章　一长串权重什么时候足以放大目标

<div data-mb-solution="sol-hypercyclic-02-01" data-mb-for="hypercyclic-02-01">

**2.1** 乘积消去中间因子，得到 $P_n=n+1$，故由定理 2.2 得拓扑混合。对任意 $j\geq0$，迭代读数的放大系数为 $(n+j+1)/(j+1)=1+n/(j+1)$，最大值 $n+1$ 在 $j=0$ 取得。逐坐标估计给 $\|T_w^n\|\leq n+1$，输入 $e_n$ 使第 $0$ 坐标恰取此值，所以范数等于 $n+1$。

</div>

<div data-mb-solution="sol-hypercyclic-02-02" data-mb-for="hypercyclic-02-02">

**2.2** 记两个权序列分别为 $w_j$ 和 $\widetilde w_j$，相应乘积为 $P_n$、$\widetilde P_n$。若两列在 $j>J$ 时相同，则对 $n\geq J$，

$$
\widetilde P_n=\frac{\widetilde P_J}{P_J}P_n.
$$

比值是固定非零常数。乘积绝对值有无上界，以及乘积绝对值能否趋于无穷，均不因这个因子或前有限项而改变。分别应用定理 2.1 和 2.2 即得结论。

</div>

<div data-mb-solution="sol-hypercyclic-02-03" data-mb-for="hypercyclic-02-03">

**2.3** 有界性仍保证 $w_{j+1}x_{j+1}\to0$，所以后移在 $c_0$ 上有定义。迭代的逐项乘积公式仍成立，不必除以任何权。若 $w_j=0$，则当 $n\geq j$ 时 $(T_w^n x)_0=(\prod_{r=1}^n w_r)x_n=0$。这使任一轨道在第 $0$ 坐标上只读到有限个可能值，无法在 $\mathbb K$ 中稠密。因坐标读数连续且满射，原轨道也不能稠密。

</div>

<div data-mb-solution="sol-hypercyclic-02-04" data-mb-for="hypercyclic-02-04">

**2.4** 对 $n\geq0$，有 $P_{2n}=(ab)^n$、$P_{2n+1}=a(ab)^n$。若 $|ab|>1$，两个子列的绝对值都趋于无穷，故 $T_w$ 混合，从而超循环。若 $|ab|\leq1$，两个子列都有界，故 $T_w$ 不能超循环，也不能混合。因此两性质的充要条件在这个周期模型中都为 $|ab|>1$。

</div>

<div data-mb-solution="sol-hypercyclic-02-05" data-mb-for="hypercyclic-02-05">

**2.5** 由迭代公式，满足 $T_w^n x=v$ 当且仅当对每个 $j\geq0$ 有 $x_{n+j}=v_j P_j/P_{n+j}$。这些都是固定坐标，在 $j>\ell$ 时为零。只有前 $n$ 个坐标可以自由取值。因此

$$
\min_{T_w^n x=v}\|x\|_\infty
=\max_{0\leq j\leq\ell}|v_j|\,\frac{|P_j|}{|P_{n+j}|}.
$$

前 $n$ 个坐标取零便给出一个达到此范数的有限支撑向量。定理 2.1 的修正正是该最小范数解。借助固定目标窗口的乘积下界，可直接把最小修正范数压到所需的任意误差以内。

</div>
