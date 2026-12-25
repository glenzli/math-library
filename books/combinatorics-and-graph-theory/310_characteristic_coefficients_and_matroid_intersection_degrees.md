# 第三百一十章　拟阵特征多项式与交数：秩三的显式 Hodge 指标怎样推出系数对数凹性？

拟阵特征多项式由所有子集的秩与符号组合决定。在秩三时，可以从平坦格的 Möbius 函数直接求系数；另一方面，上一章建立的 Chow 环有一个恰含一个正方向的度数配对。将两者联系起来，会发现约化特征多项式的系数恰可表示为两个特殊一次类的交数。这使秩三系数的对数凹性变成一个具体的 Hodge 指标不等式，也展示一般秩深刻 Hodge 理论为何在拟阵组合计数中发挥作用。

## 310.1 平坦格的 Möbius 系数

设 $M$ 是有限简单秩三拟阵，有 $n$ 个点与一族秩二平坦（线）$\mathcal L$，记每条线的点数为 $s_L=|L|$。定义特征多项式
$$
 \chi_M(t)=\sum_{A\subseteq E}(-1)^{|A|}t^{3-r(A)}.
$$
由[第 172 章](172_matroid_tutte_and_characteristic_polynomials.md)的秩求和公式，可以将它按平坦分组写成
$$
 \chi_M(t)=\sum_{F\text{ 为平坦}}\mu(\varnothing,F)t^{3-r(F)},
 \tag{310.1}
$$
其中 $\mu$ 是平坦格的 Möbius 函数。这也可直接核对：令 $g(F)=\sum_{A:\operatorname{cl}(A)=F}(-1)^{|A|}$。其在任一平坦 $G$ 以下的和为 $\sum_{A\subseteq G}(-1)^{|A|}$，在 $G=\varnothing$ 时为一，在其他平坦时为零。由 Möbius 函数的定义递推，$g(F)=\mu(\varnothing,F)$。同闭包的各子集秩相同，因而式 (310.1) 成立。

现在计算每层的值：

- 对空平坦，Möbius 值为一。
- 对点 $p$，其严格下方只有空平坦，故 $\mu(\varnothing,p)=-1$。
- 对线 $L$，严格下方有空平坦和 $s_L$ 个点，故 $\mu(\varnothing,L)=-(1-s_L)=s_L-1$。
- 对整个 $E$，Möbius 值为以上所有真平坦 Möbius 值之和的相反数。

令 $S=\sum_{L\in\mathcal L}(s_L-1)$，由此得到
$$
 \chi_M(t)=t^3-nt^2+St-(1-n+S).
 \tag{310.2}
$$
因为地面集非空，$\chi_M(1)=\sum_{A\subseteq E}(-1)^{|A|}=0$。定义约化特征多项式 $\overline\chi_M(t)=\chi_M(t)/(t-1)$，式 (310.2) 化为
$$
 \overline\chi_M(t)=t^2-(n-1)t+[S-(n-1)].
 \tag{310.3}
$$
记其交替符号系数的非负大小为 $\mu_0=1$、$\mu_1=n-1$、$\mu_2=S-(n-1)$。

为直接核对末项为非负，任选一个点 $p$。由于每个其他点 $q$ 与 $p$ 恰决定一条线，所有经过 $p$ 的线所含的其他点恰好分割 $E\setminus\{p\}$，故 $\sum_{L\ni p}(s_L-1)=n-1$。全体线的和 $S$ 至少为这个值，所以 $\mu_2\ge0$。事实上秩为三时，可取任何包含 $p$ 的基 $\{p,q_1,q_2\}$，线 $\operatorname{cl}\{q_1,q_2\}$ 不包含 $p$，它对 $S$ 贡献至少一，故 $\mu_2>0$。

## 310.2 两个特殊一次类

在[上一章的秩三 Chow 环](309_matroid_chow_ring_and_rank_three_hodge_index.md)中，已定义与点 $p$ 无关的类
$$
 \alpha=\sum_{F\ni p}x_F .
$$
现在定义第二个类
$$
 \beta=\sum_{F\not\ni p}x_F.
$$
这里求和仍只取非空真平坦。因为 $\alpha+\beta=\sum_F x_F$ 与点的选择无关，且 $\alpha$ 已知无关，因此 $\beta$ 同样与参考点无关。

在秩三情形，记 $A^1$ 的基为 $\alpha$ 和各线变量 $x_L$。由上一章的关系 $x_p=\alpha-\sum_{L\ni p}x_L$，
$$
 \sum_p x_p=n\alpha-\sum_{L\in\mathcal L}s_L x_L.
$$
故
$$
 \beta=\sum_px_p+\sum_L x_L-\alpha
      =(n-1)\alpha-\sum_{L\in\mathcal L}(s_L-1)x_L.
 \tag{310.4}
$$

一次配对在该基上的矩阵为 $\operatorname{diag}(1,-1,\ldots,-1)$。因此
$$
 \deg(\alpha^2)=1,\qquad
 \deg(\alpha\beta)=n-1,\qquad
 \deg(\beta^2)=(n-1)^2-\sum_L(s_L-1)^2.
 \tag{310.5}
$$
利用任何两个不同点恰位于一条共同线，计算点对总数，
$$
 \sum_L\binom{s_L}{2}=\binom n2 .
$$
从而
$$
 \sum_L(s_L-1)^2
 =\sum_L s_L(s_L-1)-\sum_L(s_L-1)
 =n(n-1)-S.
$$
代回式 (310.5)，得到 $\deg(\beta^2)=S-(n-1)$。因此式 (310.3) 的三个交替符号系数恰由交数给出：
$$
 (\mu_0,\mu_1,\mu_2)=(\deg(\alpha^2),\deg(\alpha\beta),\deg(\beta^2)).
 \tag{310.6}
$$

## 310.3 Hodge 指标不等式与秩三对数凹性

由于度数配对恰有一个正方向，且 $\deg(\alpha^2)=1>0$，可以直接应用[反向 Cauchy–Schwarz 不等式](297_homogeneous_hessian_signature_and_rank_two_matroids.md)，得
$$
 \deg(\beta^2)
 \le\frac{\deg(\alpha\beta)^2}{\deg(\alpha^2)}.
$$
于是 $\mu_1^2\ge\mu_0\mu_2$，即秩三约化特征多项式的交替符号系数大小为对数凹数列。在本情形中，其差还可由秩三配对的具体对角形式精确计算：
$$
 \mu_1^2-\mu_0\mu_2=\sum_L(s_L-1)^2>0 .
 \tag{310.7}
$$
由于至少有一条秩二线且 $s_L\ge2$，在简单秩三拟阵中，这个内部对数凹不等式实际上严格。

例如 Fano 拟阵可从 $\mathbb F_2^3$ 的七个非零向量给出。它的每条秩二线对应一个二维子空间中的三个非零向量，共七条线。因此 $n=7$、$s_L=3$、$S=14$，式 (310.3) 给
$$
 \overline\chi_M(t)=t^2-6t+8=(t-2)(t-4).
$$
而交环计算给 $\deg\alpha^2=1,\deg(\alpha\beta)=6,\deg\beta^2=6^2-7\cdot2^2=8$。对数凹差为 $36-8=28$，恰等于七条线各贡献四的总和。

对一般有限秩三无环拟阵，若存在平行元素，可选择每个平行类的一个代表作简化。平坦恰由若干平行类的联合组成，其所对应的代表点集是简化后的平坦，且秩与包含关系保持；因此平坦格的 Möbius 函数与特征多项式保持不变。上述系数结论也由此推广到秩三无环非简单拟阵。

## 310.4 一般秩的深层结论及其数学结构

对任意有限无环拟阵，若其秩为 $d+1$，定义约化特征多项式
$$
 \overline\chi_M(t)=\sum_{k=0}^d(-1)^k\mu_k t^{d-k}.
$$
任意秩的平坦 Chow 环仍可按式 (309.1) 定义。此时 Adiprasito、Huh 与 Katz 的一般拟阵 Hodge 理论（作为本书在此处引用的深定理）给出一个在最高次数 $A^d(M)$ 上的度数映射，使每条极大真非空平坦链的变量乘积度数为一；对仍按包含与不包含参考元素定义的 $\alpha,\beta$，有交数恒等式
$$
 \deg(\alpha^{d-k}\beta^k)=\mu_kqquad(0\le k\le d).
 \tag{310.8}
$$
该理论还证明全部内部系数满足
$$
 \mu_k^2\ge\mu_{k-1}\mu_{k+1}\qquad(1\le k\le d-1).
 \tag{310.9}
$$
这就是拟阵特征多项式的约化系数对数凹定理。它是任意秩的非平凡结论，而不是以前的秩求和公式单独能推出的。

从我们已经掌握的秩三例子可以看懂一般 Hodge 方法的关键形状：对固定 $k$，所需比较的三个交数可写为一个一次类双线性配对的三个值。形式地定义
$$
 Q_k(a,b)=\deg\bigl(ab\alpha^{d-k-1}\beta^{k-1}\bigr).
$$
则 $Q_k(\alpha,\alpha)=\mu_{k-1}$，$Q_k(\alpha,\beta)=\mu_k$，$Q_k(\beta,\beta)=\mu_{k+1}$。若能验证相应配对至多一个正方向并且 $Q_k(\alpha,\alpha)>0$，反向 Cauchy–Schwarz 便立刻给式 (310.9)。这说明 Hodge–Riemann 型理论提供何种核心谱约束能够将复杂计数压缩为二次型不等式。由于 $\alpha,\beta$ 在一般秩中处在凹性的边界，建立混合交配对所需符号结论以及处理边界、度数恒等式，都要依赖更深入的理论；这里不能直接把秩三对角化或任意齐次 Hessian 的一个正方向套用为一般秩证明。

本章完整证明的是秩三情形，式 (310.8) 与式 (310.9) 在一般秩的情形作为已建立的深定理引用。这一范围区分很重要：虽然前面 Mason 独立集计数的证明同样遇到 Hessian 单正方向，但这里的 Chow 环交数并没有由此前的基多项式 Hessian 论证自动得到。

## 习题

<div data-mb-exercise="ch310-ex01">

对 $U_{3,4}$，计算 $S=\sum_L(s_L-1)$、特征多项式及约化特征多项式。利用式 (310.5) 求三个交数，核对与系数一致。

</div>

<div data-mb-exercise="ch310-ex02">

在简单秩三拟阵中，固定一点 $p$，证明经过 $p$ 的各条线除了 $p$ 之外恰好分割其他点，并由此说明式 (310.3) 中的常数项严格正。

</div>

<div data-mb-exercise="ch310-ex03">

在 Fano 拟阵中，已知有七个点、七条线且每线三个点，写出 $\beta$ 在一次基中的表示，并直接求 $\deg(\beta^2)$ 和 $\deg(\alpha\beta)^2-\deg(\alpha^2)\deg(\beta^2)$。

</div>

<div data-mb-exercise="ch310-ex04">

证明任意简单秩三拟阵中 $\sum_L\binom{s_L}{2}=\binom n2$，再由此导出式 (310.7) 的明确对数凹差。

</div>

<div data-mb-exercise="ch310-ex05">

假定一般秩的交数恒等式 (310.8) 已成立。对 $1\le k\le d-1$ 核对本章配对 $Q_k$ 的三个交数，并说明若其至多有一个正方向且 $Q_k(\alpha,\alpha)>0$，怎样推出所需系数不等式。指出这个推导本身还需要哪一个没有在一般秩中由本章证明的事实。

</div>
