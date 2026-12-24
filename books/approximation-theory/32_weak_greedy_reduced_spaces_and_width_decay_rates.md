# 第三十二章　每次加入最难逼近的一点，长期能追上最优多快

要得到一个能逼近整族对象的空间，可以先算当前空间漏掉了谁，再把它放进来。这种做法不用预先掌握整族对象的最优空间，也不用翻案删掉已选方向；问题是它会不会早早用掉大量方向却没有降低误差。证明的关键是把连续几次新增方向看成一个三角行列式：每一条新增方向都要占据不小的对角值，但最优低维空间的存在会限制这组行列式能有多大。

## 32.1 每一步在当前空间之外取一个方向

设 $\mathcal K$ 是实 Hilbert 空间 $H$ 中的非空紧集，取 $0<\gamma\le1$。从 $V_0=\{0\}$ 开始，记
$$
 \sigma_n=\sup_{f\in\mathcal K}\|f-P_{V_n}f\|.
$$
若 $\sigma_n>0$，选择 $f_n\in\mathcal K$ 使残差至少为 $\gamma\sigma_n$，再令 $V_{n+1}=V_n+\mathbb R f_n$。这叫弱贪心选择，$\gamma=1$ 时是精确地选当前最坏对象。紧性使精确最大值存在。每个非零残差使空间多一维；若某一步 $\sigma_n=0$，整族均已纳入空间，约定以后误差全为零。

由宽度定义，$\sigma_n\ge d_n(\mathcal K)$。另一方面，$\sigma_n$ 不增，因为空间逐次扩大。下面的问题是能否用最优宽度倒过来控制这些贪心误差。简记 $d_n=d_n(\mathcal K;H)$。

## 32.2 把一批新增方向装成行列式

**定理 32.1（弱贪心的块乘积估计）。** 对 $N\ge0$、$K\ge2$ 和 $1\le m<K$，
$$
 \prod_{i=0}^{K-1}\sigma_{N+i}^2
 \le \gamma^{-2K}
 \left(\frac Km\right)^m
 \left(\frac K{K-m}\right)^{K-m}
 \sigma_N^{2m}d_m^{2(K-m)}.
 \tag{32.1}
$$
这类乘积估计见 DeVore、Petrova、Wojtaszczyk 的 [Greedy Algorithms for Reduced Bases in Banach Spaces](https://arxiv.org/abs/1204.2290)；以下证明采用 Hilbert 空间的正交坐标。

**证明。** 若左侧有零，结论直接成立。否则记规范化的新残差为 $q_j=(f_j-P_{V_j}f_j)/\|f_j-P_{V_j}f_j\|$，各 $q_j$ 正交归一。用 $W=\operatorname{span}\{q_N,\ldots,q_{N+K-1}\}$ 的这组坐标，把 $f_N,\ldots,f_{N+K-1}$ 在 $W$ 上的投影作为方阵的 $K$ 行。矩阵写为
$$
 A_{ij}=\langle f_{N+i},q_{N+j}\rangle,\qquad 0\le i,j<K.
$$
当 $j>i$ 时，$f_{N+i}$ 已在 $V_{N+j}$ 中，故该条目为零。于是 $A$ 为下三角，其第 $i$ 个对角值是第 $N+i$ 步残差，至少为 $\gamma\sigma_{N+i}$。所以
$$
 |\det A|^2\ge \gamma^{2K}\prod_{i=0}^{K-1}\sigma_{N+i}^2 .
$$

每一行长度至多 $\sigma_N$，因为 $W\perp V_N$，投到 $W$ 上不大于离开 $V_N$ 的残差。任取 $\eta>0$，按宽度定义可找一个维数至多 $m$ 的空间将各行对应的原 $f$ 逼近到误差 $d_m+\eta$ 以内；投影到 $W$ 后，这些逼近点仍离各行至多 $d_m+\eta$，且同落在一个维数至多 $m$ 的空间里。将该空间必要时补到 $m$ 维，再在 $W$ 中换正交基，使其成为前 $m$ 个坐标方向。矩阵的行列式绝对值不变，而设换基后的列为 $c_j$，就有
$$
 \sum_{j\le m}\|c_j\|^2\le K\sigma_N^2,\qquad
 \sum_{j>m}\|c_j\|^2\le K(d_m+\eta)^2
$$
（此处列从 $1$ 编号）。Hadamard 不等式给 $|\det A|^2\le\prod_{j=1}^K\|c_j\|^2$，对头 $m$ 列和尾 $K-m$ 列分别用算术—几何平均不等式，于是
$$
 |\det A|^2\le
 \left(\frac{K\sigma_N^2}{m}\right)^m
 \left(\frac{K(d_m+\eta)^2}{K-m}\right)^{K-m}.
$$
合并行列式上下界，再令 $\eta$ 下降至零，得 (32.1)。

## 32.3 多走一段路，便追上宽度的衰减阶

**推论 32.2（局部两倍尺度界）。** 对每个 $n\ge1$ 和 $N\ge0$，
$$
 \sigma_{N+2n}\le \frac{\sqrt2}{\gamma}
          \sqrt{\sigma_N d_n}.
 \tag{32.2}
$$

**证明。** 在 (32.1) 中取 $K=2n,m=n$，左侧各因子至少为 $\sigma_{N+2n}^2$，右侧为 $\gamma^{-4n}2^{2n}\sigma_N^{2n}d_n^{2n}$；取 $4n$ 次方根即得。这里使用当前的 $\sigma_N$，而不必总从初始范数出发。

**定理 32.3（代数阶保持）。** 若有 $C>0,\alpha>0$ 使所有 $n\ge1$ 上 $d_n\le Cn^{-\alpha}$，则也有常数 $C'$ 使 $\sigma_n\le C'n^{-\alpha}$。

**证明。** 对二的幂 $N\ge2$，在 (32.2) 取 $n=N/2$。若 $\sigma_N\le DN^{-\alpha}$，则
$$
 \sigma_{2N}\le \frac{\sqrt{2DC}}{\gamma}
                2^{\alpha/2}N^{-\alpha}.
$$
选 $D\ge\max(2^\alpha\sigma_0,2^{3\alpha+1}C/\gamma^2)$，右侧不超过 $D(2N)^{-\alpha}$，且从 $N=2$ 就能开始归纳。对非二的幂，取不超过它的最大二的幂 $N$；因为 $N$ 大于该数之半，误差单调性给同样的代数阶，只需再将常数放大 $2^\alpha$（$n=1$ 用初值界）。证明没有保证每一步达到 $d_n$，而是保证整个贪心序列不会将代数衰减变成一个更慢的阶。

## 32.4 习题

<div data-mb-exercise="ch32-ex01">

**32.1** 对第三十一章的紧算子椭球，构造一种精确贪心序列，每一步都恰达到 Kolmogorov 宽度。若算子只有有限秩，说明何时停止。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2** 取无权坐标凸包 $\operatorname{conv}\{\pm e_i:1\le i\le M\}$。证明存在合法的精确贪心选择，直到选满 $M$ 个方向前，误差一直为 $1$。对比 $d_{M-1}$，说明逐步最坏选择不等于逐步最优。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3** 在 (32.1) 中取 $K=4,m=1$，写出四个连续误差的乘积界，再用单调性给 $\sigma_{N+4}$ 的界。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4** 若 $d_n\le C\exp(-cn^\beta)$，其中 $C,c,\beta>0$，用 (32.2) 证明贪心误差也有拉伸指数形式 $C'\exp(-c'n^\beta)$，并给出可用常数。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5** 若 $\mathcal K$ 的线性张成空间恰有有限维数 $r$，证明对于任意弱贪心参数 $\gamma>0$，它至迟在 $r$ 步后达到零误差；此前能否提前达到零？

</div>

[查看习题解答](SOLUTIONS.md#第三十二章)
