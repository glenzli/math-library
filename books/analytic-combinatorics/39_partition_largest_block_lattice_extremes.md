# 第三十九章　最大块的晶格极值：到达临界大小的块数趋于 Poisson

知道最大块约为 $\mathrm e r$ 还不能预测它是落在某个整数的左边还是右边。要把观测精度收紧到几个点，Stirling 公式里的平方根因子就不能再丢：它把中心向下移了半个 $\log r$。在该中心附近，一块大小增加一个标号，候选块的期望便约缩为原来的 $1/\mathrm e$。于是与其直接求最大值，不如数一数有多少个块超过某个整数门槛。它们在极限中成为 Poisson 变量，而「没有这样的块」正给出最大块的分布。取整相位会保留下来，不能从结论里抹掉。

## 39.1 移动的整数阈值与尾权重

定义实数中心

$$
 b_n=\mathrm e r-\tfrac12\log r,\qquad
 A=\frac{1}{\sqrt{2\pi\mathrm e}\,(1-\mathrm e^{-1})}.
$$

取整数阈值 $j_n$，且沿所考察的序列（可以是子列）有 $j_n-b_n\to t$，其中 $t$ 为有限实数。令 $\lambda_\ell=r^\ell/\ell!$。由于 $j_n=\mathrm e r+O(\log r)$，设 $j_n=\mathrm e r+a_n$ 后，有

$$
 j_n(1+\log r-\log j_n)=-a_n+O(a_n^2/r).
$$

Stirling 的对数因子是 $-\frac12\log(2\pi j_n)$，所以

$$
 \lambda_{j_n}\longrightarrow \frac{\mathrm e^{-t}}{\sqrt{2\pi\mathrm e}},
 \qquad
 \sum_{\ell\ge j_n}\lambda_\ell\longrightarrow A\mathrm e^{-t}.
$$

后一个极限因为对每个固定 $h\ge0$，$\lambda_{j_n+h}/\lambda_{j_n}\to\mathrm e^{-h}$，而这些比统一被某个 $1$ 以下的数的 $h$ 次幂控制（看相邻比 $r/(\ell+1)$）。所以尾权重极限是第一项极限乘几何级数。若把 $r$ 换成[上一章的截尾参数](38_bell_uniform_shifts_and_largest_block_scale.md) $\rho=r/(1-r^{-2})$，同一结论仍成立：首项多乘 $(\rho/r)^{j_n}\to1$，相邻比仍趋 $1/\mathrm e$。

## 39.2 阈值以上的块数

令 $D_n=\sum_{\ell\ge j_n}C_\ell$。由按顺序标记块的计数，对固定 $k\ge1$，

$$
 \mathbb E(D_n)_{\underline{k}}
 =\sum_{\substack{\ell_1,\ldots,\ell_k\ge j_n\\s=\sum_i\ell_i\le n}}
       \frac{n^{\underline s}B_{n-s}}{B_n\prod_i\ell_i!}.
$$

取任意固定 $C>\mathrm e$，先限制 $\ell_i\le Cr$。在这部分 $s\le kCr$，故[统一比值引理](38_bell_uniform_shifts_and_largest_block_scale.md)使被加项一致等于 $\prod_i\lambda_{\ell_i}$ 乘 $1+o(1)$。其和就是截断尾权重的 $k$ 次方。截断没有改变尾权重极限：从 $\lfloor Cr\rfloor+1$ 开始第一项指数小，后续按几何级数控制，所以这部分的极限为 $(A\mathrm e^{-t})^k$。

要除掉限制，上一章的长块统一截尾上界给出：至少一个 $\ell_i>Cr$ 的贡献至多

$$
 k\left(\sum_{\ell>Cr}\frac{\rho^\ell}{\ell!}\right)
  \left(\sum_{\ell\ge j_n}\frac{\rho^\ell}{\ell!}\right)^{k-1}+o(1).
$$

第一个括号趋零，后一个括号有界，因此尾贡献趋零。故 $D_n$ 的每个固定阶乘矩都趋于平均 $A\mathrm e^{-t}$ 的 Poisson 阶乘矩。一阶矩给紧性，更高阶矩保证任一固定阶矩在子列极限中保持，Poisson 的指数生成函数唯一决定分布（与[短循环阶乘矩论证](34_ewens_permutation_weights_and_small_cycle_limits.md)相同）。于是

$$
 D_n\Longrightarrow \operatorname{Poisson}(A\mathrm e^{-t}).
$$

## 39.3 最大块的阈值律为何还要记住取整

最大块小于 $j_n$，恰等价于 $D_n=0$。由整数值 Poisson 极限，

$$
 \Pr(L_n<j_n)\longrightarrow\exp(-A\mathrm e^{-t})
 \qquad\text{若 }j_n-b_n\to t.
$$

函数 $\exp(-A\mathrm e^{-t})$ 有熟悉的极值形状，但它只在满足条件的移动整数阈值上读值。若简单写 $j_n=\lceil b_n+t\rceil$，差值 $j_n-b_n$ 通常只在 $[t,t+1]$ 之间摇摆，不会自动趋于 $t$。因此必须记录 $b_n$ 的小数部分，或者声明取在哪条相位稳定的子列。这个晶格现象和首阶集中 $L_n/r\to\mathrm e$ 并不冲突：相差一个整数对对数级尺度不明显，但在固定个数的块长误差上就是全部信息的一部分。

## 习题

<div data-mb-exercise="ch39-ex01">

在 $j_n-b_n\to t$ 的序列上，求 $\lambda_{j_n+1}/\lambda_{j_n}$ 的极限。若把门槛改为 $j_n+1$，阈值以上块数的 Poisson 平均怎样变化？

</div>

<div data-mb-exercise="ch39-ex02">

记 $\mu=A\mathrm e^{-t}$。求恰有一个块达到或超过 $j_n$ 的极限概率，以及至少有一个这样的块的极限概率。

</div>

<div data-mb-exercise="ch39-ex03">

令 $j_n=\lceil b_n+t\rceil$，但不假定小数相位收敛。利用任意子列的相位再取子列，给 $\Pr(L_n<j_n)$ 的下极限与上极限各一个明确的界。

</div>

<div data-mb-exercise="ch39-ex04">

证明 $b_n$ 最终递增、发散且 $b_{n+1}-b_n\to0$。由此给出两条小数相位不同的子列，解释为什么 $L_n-b_n$ 在不选相位时并没有全序列弱极限。

</div>

<div data-mb-exercise="ch39-ex05">

在 $j_n-b_n\to t$ 的相位下，对固定正整数 $d$，求 $\Pr(j_n\le L_n<j_n+d)$ 的极限。

</div>
