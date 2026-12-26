# 习题解答

## 第一章　倒序权重与比较

<div data-mb-solution="mf-01-regular-weight-answer" data-mb-for="mf-01-regular-weight">

**1.1** $N_p$ 的系数非负且行和一，因此只需看固定列。第零列是 $p_n/P_n$，它趋零必要。反过来，固定 $k$ 时
$$
0\le \frac{p_{n-k}}{P_n}\le \frac{p_{n-k}}{P_{n-k}}\longrightarrow0,
$$
因为 $P_n\ge P_{n-k}>0$，所以其余列也趋零。这给出正则性。对于 $p_n=n+1$，比值为 $2/(n+2)\to0$；对于 $p_n=2^n$，比值为 $2^n/(2^{n+1}-1)\to1/2$。后者取 $x=e_0=(1,0,\ldots)$，原极限是零，变换极限是 $1/2$。

</div>

<div data-mb-solution="mf-01-higher-weight-answer" data-mb-for="mf-01-higher-weight">

**1.2** 因为 $\sum_{k=0}^n(k+1)=(n+1)(n+2)/2$，正向卷积数列恒为一。累积权重是 $P_n=(n+1)(n+2)/2$ 与 $Q_n=(n+1)(n+2)(n+3)/6$，所以正向比较第 $n$ 行为 $P_k/Q_n$，$0\le k\le n$。行非负且行和一，固定列趋零。反向因为 $q_n-q_{n-1}=p_n$（$q_{-1}=0$），只有卷积系数 $1,-1$，故对 $n\ge1$，
$$
(N_p x)_n=\frac{n+3}{3}(N_q x)_n-\frac n3(N_q x)_{n-1}.
$$
行绝对值和 $(2n+3)/3$ 无界，反向保值包含失败。更明确地指定 $y_n=(-1)^n/(n+1)$，借三角递推取 $x=N_q^{-1}y$。正向输出 $N_qx=y\to0$，反向输出对 $n\ge1$ 为 $(-1)^n((n+3)/(3(n+1))+1/3)$，偶子列和奇子列分别趋于 $2/3$ 与 $-2/3$。

</div>

<div data-mb-solution="mf-01-signed-two-step-answer" data-mb-for="mf-01-signed-two-step">

**1.3** 正向卷积系数是 $r_0=1,\ r_1=-a$，其余为零。$P_n=n+1$，$Q_n=1+n(1-a)$。当 $a<1$，第 $n$ 行绝对值和为
$$
\frac{n+1+an}{1+n(1-a)}\le \frac{1+a}{1-a}
$$
（$n=0$ 时也是如此）。固定列从 $n\ge k+2$ 起为零，故正向比较正则。反向卷积系数为 $r'_j=a^j$，其中 $r'_0=1$。用 $r*r'=\delta_0$ 可核对：零次项为一，$j\ge1$ 的系数为 $a^j-aa^{j-1}=0$。反向矩阵各行非负、行和一，固定列的系数 $a^{n-k}Q_k/P_n$ 趋零。故两方法互相保值包含。

当 $a=1$，$q$ 仅在零处取一，$N_q$ 是恒等变换。由算术平均的正则性，$N_p$ 保值包含 $N_q$。但 $x_n=(-1)^n$ 经过算术平均趋于零，原列不收敛，所以相反方向失败。

</div>

<div data-mb-solution="mf-01-l1-convolution-answer" data-mb-for="mf-01-l1-convolution">

**1.4** 由 $N_p$ 正则知 $p_n/P_n\to0$。对固定 $j$，$n\ge j$ 时
$$
0\le 1-\frac{P_{n-j}}{P_n}
=\sum_{h=0}^{j-1}\frac{p_{n-h}}{P_n}
\le \sum_{h=0}^{j-1}\frac{p_{n-h}}{P_{n-h}}\longrightarrow0 .
$$
$j=0$ 时差恒为零。将 $Q_n/P_n=\sum_{j=0}^n r_jP_{n-j}/P_n$ 拆成固定前缀和尾；每项权重不超过一，尾绝对值至多 $\sum_{j>J}|r_j|$。先令 $n\to\infty$，再令前缀长度 $J\to\infty$，得比值趋于 $R$。

因此 $Q_n/P_n$ 最终下界为 $R/2$，此前有限项也严格为正。比较行绝对值和至多 $(P_n/Q_n)\sum_j |r_j|$，一致有界。对固定 $k$，$r_{n-k}\to0$ 且 $Q_n\ge q_0>0$，于是列条件成立。定理 1.2 给出保值包含。

</div>

<div data-mb-solution="mf-01-transitive-matrix-answer" data-mb-for="mf-01-transitive-matrix">

**1.5** 记 $V_n=\sum_{k=0}^n v_k$。由有限卷积结合律，$v=(s*r)*p$；结合律只需对固定总下标重新排列有限项。两步矩阵乘积的第 $(n,k)$ 项为
$$
\sum_{\ell=k}^n \frac{s_{n-\ell}Q_\ell}{V_n}
                   \frac{r_{\ell-k}P_k}{Q_\ell}
=\frac{P_k}{V_n}\sum_{\ell=k}^n s_{n-\ell}r_{\ell-k}
=\frac{P_k(s*r)_{n-k}}{V_n}.
$$
这就是直接比较的系数。若输入读数列收敛，正则的第一个比较使中间输出趋于同值，正则的第二个比较保留这个中间极限，故合成也正则。

</div>

## 第二章　收敛域和求值

<div data-mb-solution="mf-02-finite-core-answer" data-mb-for="mf-02-finite-core">

**2.1** 对 $y\in c$，令 $\ell=\lim y_n$，则 $y-\ell\mathbf1\to0$。将后者截断为有限支撑列，其一致范数误差是尾项绝对值的上确界，趋于零。因 $A^{-1}:c\to c_A$ 等距，应用于这些由 $\mathbf1,e_j$ 生成的近似，就得到所求稠密性。算术平均的逆为 $x_n=(n+1)y_n-ny_{n-1}$，其中 $n=0$ 时后项为零。因此 $A^{-1}\mathbf1=\mathbf1$，$A^{-1}e_j=(j+1)e_j-(j+1)e_{j+1}$。

</div>

<div data-mb-solution="mf-02-test-limit-functional-answer" data-mb-for="mf-02-test-limit-functional">

**2.2** 第零行的三个输入位置都等于零，合并后系数为一。当 $n\ge1$，对角系数为 $1/2$，余项均非负，重合坐标（例如 $n=1$ 的两项都落在零处）直接相加。每行系数和为一，因此 $\|Ty\|_\infty\le\|y\|_\infty$，以 $\mathbf1$ 取等。对 $y_n\to\ell$，也有 $y_{\lfloor n/2\rfloor}\to\ell$，所以输出极限为 $3\ell/4+y_0/4$。这对 $y=e_0$ 给出 $1/4$ 而不是零，故不正则。

</div>

<div data-mb-solution="mf-02-coordinate-norm-answer" data-mb-for="mf-02-coordinate-norm">

**2.3** 连乘递推给出
$$
x_n=2^n y_0-\sum_{k=1}^n2^{n-k}y_k .
$$
因此 $|x_n|\le(2^n+\sum_{k=1}^n2^{n-k})\|y\|_\infty=(2^{n+1}-1)\|x\|_A$，空和时亦成立。设 $y_0=1$，$1\le k\le n$ 时取 $y_k=-1$，所有剩余坐标取零。这个 $y$ 属于 $c$ 且范数为一，取 $x=A^{-1}y$ 就达到上界。

</div>

<div data-mb-solution="mf-02-closed-convergent-component-answer" data-mb-for="mf-02-closed-convergent-component">

**2.4** 若 $x=A^{-1}y$ 通常收敛，它有界，所以 $F(y)=\lim 2^{-n}x_n=0$。反过来，$F(y)=0$ 则由无穷和与部分和之差得到
$$
x_n=2^n\sum_{k>n}2^{-k}y_k=\sum_{j\ge1}2^{-j}y_{n+j}.
$$
后式的权重非负、总和一，所以 $|x_n-\lim y_k|\le\sup_{k>n}|y_k-\lim y_k|\to0$。由等距同构 $A$，$c$ 对应于 $c$ 中的闭超平面 $\ker F$，其中 $F$ 连续且 $F(e_0)=1$。对任意 $x\in c_A$ 设
$$
\Pi x=x-F(Ax)A^{-1}e_0 .
$$
取 $A$ 变换后为 $Ax-F(Ax)e_0$，它在 $\ker F$ 中；因此 $\Pi x\in c$，且在 $c$ 上 $\Pi$ 是恒等。由 $|F(y)|\le2\|y\|_\infty$ 得 $\|\Pi x\|_A\le3\|x\|_A$，故投影连续。

</div>

<div data-mb-solution="mf-02-density-forces-values-answer" data-mb-for="mf-02-density-forces-values">

**2.5** 在 $c_A$ 上，$L_A$ 连续，而 $L_B$ 与定理 2.2 给出的连续包含映射复合后也连续。因为 $A,B$ 正则，它们在通常收敛的每个 $x$ 上都等于通常极限，即在子空间 $c$ 上相等。假设 $A(c)$ 在 $c$ 中稠密，等距同构便说明 $c$ 在 $c_A$ 中稠密，所以两个泛函处处相等。对算术平均，2.1 题已给出 $A^{-1}e_j$（有限支撑）和 $A^{-1}\mathbf1$（常值）都通常收敛，因此 $A(c)$ 含所有 $e_j$ 及 $\mathbf1$ 的线性组合，这些列在 $c$ 中稠密。

</div>

## 第三章　有界输入与行范数

<div data-mb-solution="mf-03-mixture-outside-answer" data-mb-for="mf-03-mixture-outside">

**3.1** 若 $\varepsilon_n\to0$，则 $\|a_n-e_0\|_1=2\varepsilon_n\to0$，定理 3.1 给出对所有有界输入的极限 $x_0$。若所有有界输入都有极限，行必在 $\ell^1$ 中收敛。固定的零号坐标以外各坐标都最终为零，故行极限只可能在零坐标有质量；行质量恒一，利用连续的求和泛函，极限必为 $e_0$，于是 $\varepsilon_n\to0$。正则性以 $e_0$ 测试要求 $1-\varepsilon_n\to0$。若 $\varepsilon_n\to1$，对 $x_n\to\ell$，减去 $\ell$ 后的输出为 $(1-\varepsilon_n)(x_0-\ell)+\varepsilon_n(x_n-\ell)\to0$，故也充分。两个条件所要求的 $\varepsilon_n$ 极限不同。

</div>

<div data-mb-solution="mf-03-signed-two-point-answer" data-mb-for="mf-03-signed-two-point">

**3.2** 若 $x_k\to\ell$，$(x_{2n}-x_{2n+1})/2\to(\ell-\ell)/2=0$。取 $x_{2n}=(-1)^n,\ x_{2n+1}=-(-1)^n$，则输出恰为 $(-1)^n$，不收敛。这里逐行绝对值和恒一，虽然所有固定列与通常收敛列的读数都趋零。

</div>

<div data-mb-solution="mf-03-nonnegative-mass-answer" data-mb-for="mf-03-nonnegative-mass">

**3.3** 必要性来自 $|\sum_k a_{nk}-\sum_k a_k|\le\|a_n-a\|_1$。反之，给定 $\eta>0$，取 $K$ 使 $\sum_{k>K}a_k<\eta$。由于总质量和有限前缀和都收敛，尾质量 $\sum_{k>K}a_{nk}$ 也收敛到 $\sum_{k>K}a_k$，最终小于 $2\eta$。逐项绝对差的前缀和最终小于 $\eta$。非负性给出尾绝对差不超过两个尾质量之和，故总体绝对差最终小于 $4\eta$。若取消非负性，取 $a_n=e_n-e_{n+1}$、$a=0$：每个固定坐标趋零，行和都等于零，但绝对值和恒二。带符号尾质量不提供绝对差的上界。

</div>

<div data-mb-solution="mf-03-uniform-error-sharp-answer" data-mb-for="mf-03-uniform-error-sharp">

**3.4** 平均与极限都在 $[-1,1]$，故误差至多二。对指定 $n$，在 $k\le n$ 取 $x_k=1$，以后取 $x_k=-1$，平均为一而极限为负一，达到二。取等输入随 $n$ 改变；对固定 $x$，给定小误差后可以先找到它自己的稳定尾，再增长 $n$ 使有限前缀的权重趋零。逐输入收敛和在单位球上一致收敛是不同量词，不矛盾。

</div>

<div data-mb-solution="mf-03-positive-subsequences-answer" data-mb-for="mf-03-positive-subsequences">

**3.5** 从 $m_0=-1$ 出发，在第 $j\ge1$ 步先选比此前更大的 $n_j$，使 $\sum_{k\le m_{j-1}}a_{n_j,k}<2^{-j}$；这是固定有限前缀逐项趋零的结果。再选 $m_j>m_{j-1}$ 盖住该行全部支撑。于块 $m_{j-1}<k\le m_j$ 上，若 $j$ 为奇数取 $x_k=1$，若为偶数取 $x_k=0$。在第 $n_j$ 个输出中，块后没有质量，块前质量不足 $2^{-j}$，本块质量大于 $1-2^{-j}$。因此奇数 $j$ 的读数落在 $(1-2^{-j},1]$，偶数 $j$ 的读数落在 $[0,2^{-j})$，所求两子列极限成立。

</div>
