# 第五十三章　频率振荡的 packing 维数为什么读出最大的熵，而 Baire 典型与概率典型为何完全不同

上一章用无穷多个低熵尺度覆盖振荡点集，求出 Hausdorff 维数的熵最小值公式。但 packing 维数允许研究在任意细尺度上局部最大可能的复杂性，它的结果取决于整个振荡区间的最大熵，而非较小的两个端点熵。本章将进一步证明这一准确公式，并展示一个奇特但严谨的现象：在 Cantor 集的 Baire 范畴意义下，大部分点具有最极端的频率振荡，却落在 Hausdorff 维数为零的集合中。

## 53.1 Packing 维数的可数覆盖描述

沿用符号空间 $\Sigma$ 的超度量 $\rho$、熵 $h$ 及振荡集合 $E(a,b)$。在有界度量空间中，packing 维数可用下列标准外部输入表示：

$$
 \dim_P E=\inf\left\{\sup_j\overline{\dim}_B E_j:
       E\subset\bigcup_{j=1}^\infty E_j\right\},
 \tag{53.1}
$$

其中 $\overline{\dim}_B$ 是上盒维数。这是 packing 维数的改良上盒维数刻画；在 $\Sigma$ 这样紧致度量空间中成立。在此尺度 $3^{-n}$ 的柱集是一种天然分割，因此 $\overline{\dim}_B E=\limsup_n \log N_n(E)/(n\log3)$，$N_n(E)$ 为与 $E$ 相交的 $n$ 位柱集数。开闭覆盖球的区别至多改变一层。式 (53.1) 说明 packing 维数不是任一个稠密子集的普通上盒维数。

## 53.2 熵最大值给 packing 上界

任给 $\epsilon>0$，令 $J_\epsilon=[a-\epsilon,b+\epsilon]\cap[0,1]$，并设

$$
 E_N^\epsilon=\{x:F_n(x)\in J_\epsilon
                              \ \text{对所有 }n\ge N\}.
$$

定义 (52.2) 直接给 $E(a,b)\subset\bigcup_{N\ge1}E_N^\epsilon$。对 $n\ge N$，任何与 $E_N^\epsilon$ 相交的柱集都具有频率属于 $J_\epsilon$ 的前缀。因此用 (52.4) 得

$$
 N_n(E_N^\epsilon)\le(n+1)e^{n\sup_{p\in J_\epsilon}h(p)}.
$$

于是上盒维数至多 $\sup_{J_\epsilon}h/\log3$。通过可数覆盖公式 (53.1) 并令 $\epsilon\downarrow0$，由 $h$ 连续得

$$
 \dim_P E(a,b)\le\frac{\max_{a\le p\le b}h(p)}{\log3}.
 \tag{53.2}
$$

这一估计不再从无穷多次靠近低熵端点的时刻中任意挑选覆盖，而是将最终频率全都落入某个固定区间的集合分开，控制其所有充分深尺度的上盒维数。

## 53.3 上局部维数的下界工具

**引理 53.1。** 设 $\nu$ 是 $\Sigma$ 上的 Borel 概率测度且 $\nu(E)=1$。若 $\nu$ 几乎每点 $x\in E$ 的上局部维数

$$
 \overline d_\nu(x)=\limsup_n
       \frac{-\log\nu([x_1\ldots x_n])}{n\log3}
       \ge d,
$$

则 $\dim_P E\ge d$。

**证明。** 若 $\dim_P E<d$，由 (53.1) 可取可数覆盖 $E\subset\bigcup_j E_j$ 使 $\sup_j\overline{\dim}_B E_j<d$。选两个数 $t,s$，满足

$$
 \sup_j\overline{\dim}_B E_j<t<s<d.
$$

可将每个 $E_j$ 替换为闭包而不改变柱集交数（因为柱集为开闭集），从而保证可测性。于是至少一个 $\nu(E_j)>0$。固定该 $j$，充分大 $n$ 时相交柱集数不超过 $3^{nt}$。在其中选质量小于 $3^{-ns}$ 的柱集，其并与 $E_j$ 的交质量至多为 $3^{nt}3^{-ns}$。这些上界对 $n$ 可求和。由 Borel–Cantelli 引理，对 $\nu$ 几乎每个 $E_j$ 内的点，其所属柱集在所有充分大 $n$ 都有质量至少 $3^{-ns}$。这样 $\overline d_\nu(x)\le s<d$ 在正测度集合上成立，与假设矛盾。证毕。

这个证明也说明为何下局部维数对应 Hausdorff 下界，而上局部维数则能证 packing 下界：后者要排除可数多个分别具有低上盒维数的覆盖。

## 53.4 一个同时具有正确两种维数的块测度

取 $c\in[a,b]$ 为熵的最大点（若区间包含 $1/2$ 就取 $c=1/2$，否则取靠近 $1/2$ 的端点）。沿用上一章的极长块端点 $N_j=2^{j^2}$，但把每位的独立 Bernoulli 参数按块循环取 $a,b,c,a,b,c,\ldots$。记所得测度为 $\nu$。

因为所有参数在 $[a,b]$，且块末端由最后块主导，期待频率在三个子列分别趋 $a,b,c$；独立变量强大数律仍给 $F_n-\mathbb EF_n\to0$ 几乎处处。故 $\nu(E(a,b))=1$。

对位信息量 $Z_i$ 再用 (52.7) 的论证，由参数只在三个值内取、实际非零概率的信息量有统一上界，

$$
 \frac{-\log\nu([X_1\ldots X_n])}{n}
   -\frac1n\sum_{i=1}^n h(p_i)\to0.
$$

这三个参数熵的最小值为 $\min(h(a),h(b))$（由凹性且 $c$ 是最大点），最大值为 $h(c)$。在所有尺度上熵平均被这两个值夹住，同时三个块末子列记住对应熵。因此几乎处处有

$$
 \underline d_\nu(X)=\frac{\min(h(a),h(b))}{\log3},
 \qquad
 \overline d_\nu(X)=\frac{\max_{p\in[a,b]}h(p)}{\log3}.
 \tag{53.3}
$$

由引理 53.1 得 packing 维数下界，和 (53.2) 合并。

**定理 53.2（振荡集合的 packing 谱）。** 对任何 $0\le a\le b\le1$，

$$
 \boxed{\dim_P E(a,b)=
       \frac{\max_{a\le p\le b}h(p)}{\log3}.}
 \tag{53.4}
$$

**证明。** 式 (53.2) 是所需上界，式 (53.3) 的上局部维数配合引理 53.1 给同一数值的下界，故 (53.4) 成立。证毕。

式 (53.3) 给出一个具体几何测度，同时实现该集合的 Hausdorff 与 packing 两种局部维数端点。例如 $a=0,b=1$ 时，下局部维数为零、上局部维数为 $\log2/\log3$，即整个 Cantor 集的维数；其测度具有极端的尺度不均匀性。此处并非把局部维数的一个常数错误地指定给这类振荡测度。

## 53.5 概率典型、Baire 典型与维数

对任何 $p\in[0,1]$，通常的固定参数 Bernoulli 测度下，大数律给 $F_n\to p$ 几乎处处。因此完全振荡集合 $E(0,1)$ 以及所有不收敛频率组成的集合

$$
 \mathcal I=\{x:\lim_n F_n(x)\text{ 不存在}\}
$$

都具有 Bernoulli 测度零（任意固定 $p$）。但在 Baire 范畴意义下，结论相反。

对正整数 $k,N$ 定义

$$
 U_{k,N}^-=\bigcup_{n\ge N}\{F_n<1/k\},\qquad
 U_{k,N}^+=\bigcup_{n\ge N}\{F_n>1-1/k\}.
$$

每个集合都是柱集的并，所以开。在任意非空柱集已有的有限前缀之后，附上足够长的连续零，可使新的整前缀频率小于 $1/k$ 且长度至少 $N$；附上一串足够长的一则可使频率大于 $1-1/k$。所以二者也都是稠密集。并且

$$
 E(0,1)=\bigcap_{k,N\ge1}(U_{k,N}^-\cap U_{k,N}^+).
 \tag{53.5}
$$

由于 $\Sigma$ 为完备度量空间，Baire 范畴定理给该可数交稠密，且是一个剩余集。由 (52.9)、(53.4)，

$$
 \dim_H E(0,1)=0,\qquad
 \dim_P E(0,1)=\frac{\log2}{\log3}.
$$

另一方面，不规则频率全集 $\mathcal I$ 的两种维数都等于 Cantor 集维数。Packing 已由 $E(0,1)\subset\mathcal I$ 得到下界；对 Hausdorff 维数，任取 $\epsilon\in(0,1/2)$，因为 $E(1/2-\epsilon,1/2+\epsilon)\subset\mathcal I$，由 (52.9) 有

$$
 \dim_H\mathcal I\ge
       h(1/2-\epsilon)/\log3.
$$

令 $\epsilon\downarrow0$ 即得全维。这也说明稠密性与维数不可互换：所有合法的 $E(a,b)$ 都可以延拓任意有限前缀而不改变振荡端点，所以它们都稠密并具有全上盒维数，但 (53.4) 的 packing 值有时小于该上盒维数。范畴、概率、Hausdorff 和 packing 是四个不同的问题。

## 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 计算 $E(1/8,1/4)$ 的 Hausdorff 和 packing 维数，说明为什么该区间上的最大熵在右端点。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 计算 $E(1/4,3/4)$ 的两种维数并说明其不同。再比较 $E(1/2,1/2)$。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 在引理 53.1 中，若每层柱集相交数不超过 $3^{nt}$，取质量阈值 $3^{-ns}$ 且 $s>t$，直接求被选小质量柱集的测度上界，并用 Borel–Cantelli 解释为何不能有上局部维数大于 $s$ 的正测度子集落在该覆盖集内。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 给定有限前缀 $10110$，演示怎样延拓它使数字频率小于 $1/100$；再延拓到频率大于 $99/100$。解释这一有限操作如何证明 (53.5) 所涉集合的稠密性。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 证明 $E(1/4,1/4)$ 的普通上盒维数为 $\log2/\log3$，并与其 packing 维数比较。说明这与 (53.1) 不矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第五十三章)
