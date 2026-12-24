# 第三十八章　Bell 数的统一移位：分拆的最大块为何约为对数的 $\,\mathrm e\,$ 倍

若只问大小固定的块，Bell 数中把标号数减去几个的比值已够用。然而最大块随样本一起长大，不能沿用只对固定移位成立的渐近式。我们先从离散鞍点的尾估计出发，把比值统一到对数级的许多移位；再用块的阶乘矩，看大量候选块在哪里开始变成稀有事件。还有一处需要小心：极大的块可能超过这个统一窗口。盒数模型能处理这部分，但不能简单说小盒数不常见就丢掉它，必须控制小盒数在这些矩里被放大后的贡献。

## 38.1 从固定移位到对数级统一移位

沿用[Bell 数的鞍点记号](37_bell_discrete_saddle_and_partition_block_fluctuations.md)：$r\mathrm e^r=n$、$x=\mathrm e^r$、$\sigma^2=x/(1+r)$，盒数 $M$ 的概率正比于 $m^n/m!$。令 $\Delta=x/r^2$。上一章的区间凹性估计给

$$
 \Pr(|M-x|>\Delta/2)=O(\exp(-c x/r^3))
$$

对某个 $c>0$ 成立。确实，在 $[x/2,2x]$ 内，距离超过 $\Delta/2$ 的指数损失至少为 $\Delta^2/(32\sigma^2)\ge x/(32r^3)$；各项的 Stirling 因子、项数及总权的归一化只贡献至多 $x,r$ 的固定幂。在两端更远处已有指数损失 $x(r+1)$ 的固定倍数。把这些多项式因子吸收到稍小的 $c$ 即可。

**引理。** 对每个固定 $C>0$，在整数 $0\le s\le Cr$ 上一致有

$$
 \frac{B_{n-s}}{B_n}=x^{-s}(1+o(1)),\qquad
 n^{\underline s}=n^s(1+o(1)).
$$

**证明。** 充分大时 $s<n$，故 $x^s B_{n-s}/B_n=\mathbb E(x/M)^s$。在 $|M-x|\le\Delta$ 上，$\log(x/M)=O(r^{-2})$，于是 $(x/M)^s=1+o(1)$ 一致成立。在偏大的尾部，被积项至多为一；偏小的尾部，被积项至多 $x^{Cr}=\exp(Cr^2)$，而概率界 $\exp(-c x/r^3)$ 足以淹没这个放大。第二式在 $\prod_{i=0}^{s-1}(1-i/n)$ 上取对数，总误差为 $O(s^2/n)=o(1)$。

## 38.2 很长的块如何统一截尾

记 $\rho=n/(x-\Delta)=r/(1-r^{-2})$。对于固定正整数 $k$，任意一族正整数大小序列 $\mathcal S$，对每个序列记 $s=\ell_1+\cdots+\ell_k$。则

$$
 \sum_{\substack{(\ell_1,\ldots,\ell_k)\in\mathcal S\\s\le n}}
 \frac{n^{\underline s}B_{n-s}}{B_n\prod_i\ell_i!}
 \le \sum_{(\ell_1,\ldots,\ell_k)\in\mathcal S}
           \prod_i\frac{\rho^{\ell_i}}{\ell_i!}+o(1),
$$

误差可以与 $\mathcal S$ 无关。这个不等式正好估计标记了 $k$ 个块时，某些块长过统一比值窗口的贡献。

**证明。** 若 $s<n$，Bell 比值为 $\mathbb E M^{-s}$；若 $s=n$，要额外加 $1/(\mathrm e B_n)$，因为盒数分布不含 $m=0$ 的项。所有这类额外项的和至多 $k^n/(\mathrm e B_n)=o(1)$，由多项式定理及 Bell 渐近式可知。对 $M\ge x-\Delta$ 的部分，以 $n^{\underline s}\le n^s$ 给出右侧的泊松型权重。其余部分若取消对 $\mathcal S$ 的限制，并允许 $\ell_i=0$，则由多项式定理，整个和被

$$
 \mathbb E\bigl[(1+k/M)^n\,\mathbf1_{\{M<x-\Delta\}}\bigr]
 =\mathbb E\bigl[M^{\underline k}\,
                \mathbf1_{\{k+1\le M<x-\Delta+k\}}\bigr]
$$

控制。等号直接把盒数和式里的 $m$ 换成 $m+k$；右边至多 $O(x^k)$ 乘一个偏小的尾概率，而对于固定 $k$，$x-\Delta+k<x-\Delta/2$ 终将成立。上一节的指数尾界让该期望趋零。这就是不能只看小盒数概率的原因：先换元，才能把其上乘着的指数放大化成多项式。

## 38.3 最大块的首阶量级

令 $L_n$ 为均匀集合分拆的最大块大小。则

$$
 \frac{L_n}{r}\longrightarrow\mathrm e\quad\text{依概率}.
$$

**证明。** 先取 $0<\alpha<\mathrm e$，$j=\lceil\alpha r\rceil$。对大小 $j$ 的块数 $C_j$，统一比值和[阶乘矩公式](36_dobinski_bell_numbers_and_poisson_empty_boxes.md)给

$$
 \mathbb E C_j\sim\lambda_j:=r^j/j!,\qquad
 \mathbb E(C_j)_{\underline 2}\sim\lambda_j^2.
$$

由 Stirling，$\log\lambda_j=\alpha r(1-\log\alpha)+O(\log r)\to+\infty$。于是 $\operatorname{Var}(C_j)=o((\mathbb E C_j)^2)$，Chebyshev 不等式得 $\Pr(C_j=0)\to0$。故 $L_n$ 至少达到 $\alpha r$ 的概率趋于一。

反向取 $\beta>\mathrm e$，$j=\lceil\beta r\rceil$。上一节取 $k=1$ 及所有 $\ell\ge j$，从而

$$
 \Pr(L_n\ge j)\le\mathbb E\sum_{\ell\ge j}C_\ell
 \le\sum_{\ell\ge j}\frac{\rho^\ell}{\ell!}+o(1).
$$

第一项权重的对数为 $\beta r(1-\log\beta)+O(\log r)\to-\infty$，后续项相对于前一项的比为 $\rho/(\ell+1)$，从 $j$ 开始统一小于某个固定的 $1$ 以下的数。故整个和趋零。两边夹住即得结论。由于 $r\sim\log n$，也可说最大块首阶为 $\mathrm e\log n$；若要再问它究竟离这个中心差几个点，就必须改看更窄的阈值。

## 习题

<div data-mb-exercise="ch38-ex01">

计算 $\Delta/\sigma$ 的渐近量级。说明对 $s\le Cr$，为什么小盒数尾界仍可压住最多为 $x^{Cr}$ 的倒数幂放大。

</div>

<div data-mb-exercise="ch38-ex02">

取 $j=\lfloor r\rfloor$。用统一比值说明 $\mathbb E C_j\to\infty$ 且 $\operatorname{Var}(C_j)/(\mathbb E C_j)^2\to0$。

</div>

<div data-mb-exercise="ch38-ex03">

若 $j+1>\rho>0$，给出用 $\rho^j/j!$ 表示 $\sum_{\ell\ge j}\rho^\ell/\ell!$ 的一个明确上界，并说明 $j=\lceil\beta r\rceil$、$\beta>\mathrm e$ 时为何趋零。

</div>

<div data-mb-exercise="ch38-ex04">

直接用盒数的概率质量函数证明，对任意实数 $a$，

$$
 \mathbb E[(1+2/M)^n\mathbf1_{\{M<a\}}]
 =\mathbb E[M(M-1)\mathbf1_{\{3\le M<a+2\}}].
$$

说明这里为什么是降阶乘而不是 $M^2$。

</div>

<div data-mb-exercise="ch38-ex05">

由 $L_n/r\to\mathrm e$ 推出 $L_n/\log n$ 的极限，并说明 $L_n/x$ 的极限为何是零。这两个分母在盒数模型里分别表示什么量级？

</div>
