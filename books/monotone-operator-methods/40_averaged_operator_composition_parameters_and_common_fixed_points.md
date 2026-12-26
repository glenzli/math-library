# 第四十章　多个平均映射复合后还可以平均到什么程度：参数合成与共同不动点

第三十八章从非扩张映射的松弛迭代建立了 Fejér 下降和弱收敛，并介绍了平均映射的概念。实际的分裂或投影过程往往在一轮内依次应用多个这样的映射，或者先分别计算再取加权平均。本章给出平均映射的精确平方判据，通过残差在中间步骤的可加性求得统一的复合平均参数，并证明在共同不动点非空时，复合与正权平均都不会额外创造新的不动点。这些结果将直接用于下一章的循环与同步投影。

## 40.1　平均性等价于哪条残差平方不等式

设 $H$ 为实 Hilbert 空间，$T:H\to H$ 为映射。给定 $0<\alpha<1$，称 $T$ 为 $\alpha$-平均映射，若存在非扩张映射 $N:H\to H$ 使

$$
 T=(1-\alpha)I+\alpha N,\qquad
        \|Nx-Ny\|\le\|x-y\|.
 \tag{40.1}
$$

于是 $T$ 本身非扩张，但它还具有一般非扩张映射未必具备的残差平方耗散。

**定理 40.1（平均映射的平方判据）。** $T$ 为 $\alpha$-平均映射，当且仅当对所有 $x,y\in H$，

$$
 \|Tx-Ty\|^2\le\|x-y\|^2
       -\frac{1-\alpha}{\alpha}
             \|(I-T)x-(I-T)y\|^2.
 \tag{40.2}
$$

**证明。** 令 $d=x-y$、$r=(I-T)x-(I-T)y$，则 $Tx-Ty=d-r$。由 (40.1)，候选非扩张映射不得不为 $N=(1-\alpha^{-1})I+\alpha^{-1}T$，它的两点差为 $d-r/\alpha$。非扩张性等价于

$$
 \|d-r/\alpha\|^2\le\|d\|^2
             \quad\Longleftrightarrow\quad
        2\langle d,r\rangle\ge\alpha^{-1}\|r\|^2 .
$$

另一方面，将 $d-r$ 的平方展开，(40.2) 同样等价于
$2\langle d,r\rangle\ge\alpha^{-1}\|r\|^2$。两条件等价，即得。证毕。

特别当 $\alpha=1/2$ 时，$T$ 是坚定非扩张映射；(40.2) 成为两部分残差平方和的界。若 $T$ 为 $\alpha$-平均，则对任何 $\alpha\le\beta<1$ 也为 $\beta$-平均，因为 (40.2) 中的系数 $(1-\alpha)/\alpha$ 随 $\alpha$ 增大而减小。平均参数越小，给出的平方不等式越强。

还可将 (40.2) 理解为 $I-T$ 的余强单调性：上述等价式意味着
$\langle(I-T)x-(I-T)y,x-y\rangle\ge(2\alpha)^{-1}\|(I-T)x-(I-T)y\|^2$。这与第五章对余强单调的定义一致，但现在从平均算子的几何形式直接得到。

## 40.2　顺序复合的参数由各步残差系数组成

设 $T_i:H\to H$ 为 $\alpha_i$-平均映射，$0<\alpha_i<1$，$1\le i\le m$。令

$$
 T=T_m\circ\cdots\circ T_1,\qquad
 a_i=\frac{1-\alpha_i}{\alpha_i}>0,\qquad
 \xi=\sum_{i=1}^m a_i^{-1}.
$$

给任意两点 $x,y$，定义中间序列 $x^0=x,y^0=y$，$x^i=T_ix^{i-1},y^i=T_iy^{i-1}$。其差为 $d_i=x^i-y^i$，中间两点的残差差值为 $r_i=d_{i-1}-d_i$。特别

$$
 \sum_{i=1}^m r_i=(I-T)x-(I-T)y .
 \tag{40.3}
$$

**定理 40.2（有限复合的一致平均参数）。** 上述复合映射 $T$ 为 $\alpha$-平均映射，其中可取

$$
 \alpha=\frac{\xi}{1+\xi}
       =\frac{\sum_{i=1}^m\alpha_i/(1-\alpha_i)}
              {1+\sum_{i=1}^m\alpha_i/(1-\alpha_i)}.
 \tag{40.4}
$$

此为由各参数给出的普遍充分参数，不主张它对每个特定复合都最小。

**证明。** 对第 $i$ 步使用 (40.2)，$\|d_i\|^2\le\|d_{i-1}\|^2-a_i\|r_i\|^2$。相加并消去各中间距离，得到

$$
 \|Tx-Ty\|^2\le\|x-y\|^2-\sum_{i=1}^m a_i\|r_i\|^2.
$$

由加权 Cauchy–Schwarz，

$$
 \begin{aligned}
 \left\|\sum_i r_i\right\|^2
 &\le\left(\sum_i\|r_i\|\right)^2
       =\left(\sum_i a_i^{-1/2}a_i^{1/2}\|r_i\|\right)^2\\
 &\le\left(\sum_i a_i^{-1}\right)
                      \left(\sum_i a_i\|r_i\|^2\right).
 \end{aligned}
$$

因此

$$
 \|Tx-Ty\|^2\le\|x-y\|^2-\xi^{-1}
                   \|(I-T)x-(I-T)y\|^2.
$$

因为 $\alpha=\xi/(1+\xi)$ 满足 $(1-\alpha)/\alpha=\xi^{-1}$，定理40.1给平均性结论。证毕。

若每个 $T_i$ 都坚定非扩张，则 $\alpha_i=1/2$、$a_i=1$，故 $\xi=m$，可取 $\alpha=m/(m+1)$。特别两步的平均参数可取 $2/3$，而仅将两个输入表达式机械作凸组合展开，会给较弱的某些参数界。这里的核心是保留各中间残差的平方耗散，再用加权不等式转为总残差。

## 40.3　并行凸组合与复合的不同参数

另一种组合不是先后应用各映射，而是对同一个输入计算所有输出后取平均。给定 $\omega_i>0,\sum_i\omega_i=1$，令

$$
 Sx=\sum_{i=1}^m\omega_i T_i x,\qquad
     \bar\alpha=\sum_i\omega_i\alpha_i .
$$

**定理 40.3（凸组合的平均参数）。** $S$ 为 $\bar\alpha$-平均映射。

**证明。** 写 $T_i=(1-\alpha_i)I+\alpha_i N_i$，其中 $N_i$ 非扩张，则

$$
 S=(1-\bar\alpha)I+\bar\alpha\,\overline N,\qquad
 \overline N=\sum_i\frac{\omega_i\alpha_i}{\bar\alpha}N_i .
$$

$\overline N$ 是非扩张映射的正权凸组合：对 $x,y$，由三角不等式，其距离不超过 $\sum_i(\omega_i\alpha_i/\bar\alpha)\|x-y\|=\|x-y\|$。故结论成立。证毕。

例如 $m$ 个坚定非扩张映射的并行凸组合仍是 $1/2$-平均，和顺序复合的 $m/(m+1)$ 不同。这不是说并行方法一定收敛得更快：两个过程的真实残差、固定点结构、每轮成本及涉及的几何条件可能不同；这里只比较由平均性保证的单步参数。

## 40.4　共同不动点非空时不会产生新的不动点

假设

$$
 F=\bigcap_{i=1}^m\operatorname{Fix}(T_i)\ne\varnothing.
$$

当然任意 $p\in F$ 都是复合 $T$ 和平均 $S$ 的不动点，反向则需要证明。

**定理 40.4（共同不动点刻画）。** 当所有 $\alpha_i\in(0,1)$、权重 $\omega_i>0$ 及 $F\ne\varnothing$ 时，

$$
 \operatorname{Fix}(T_m\circ\cdots\circ T_1)
   =\operatorname{Fix}\left(\sum_{i=1}^m\omega_i T_i\right)=F.
 \tag{40.5}
$$

**证明。** 固定 $p\in F$。对顺序复合取 $y=p$，于是所有中间 $y^i=p$，定理40.2 证明中的逐步平方下降成为

$$
 \|Tx-p\|^2\le\|x-p\|^2
      -\sum_i a_i\|x^{i-1}-x^i\|^2.
$$

若 $Tx=x$，两端初末距离相等，所有非负下降项均为零；$a_i>0$ 使 $x^0=x^1=\cdots=x^m=x$，即每个 $T_i x=x$，故 $x\in F$。

对于并行凸组合，由平方范数凸性与 (40.2)（取 $y=p$），

$$
 \begin{aligned}
 \|Sx-p\|^2
 &\le\sum_i\omega_i\|T_ix-p\|^2\\
 &\le\|x-p\|^2-\sum_i\omega_i a_i\|x-T_ix\|^2.
 \end{aligned}
$$

若 $Sx=x$，则各项仍必须为零，因为权重与 $a_i$ 均严格正；所以所有 $T_ix=x$。反向包含在开头已说明，证毕。

这里共同不动点的非空性是证明中选择 $p$ 的基础；若不满足，仍可能出现复合或平均的不动点。比如在实线上取 $T_1x=x+1$、$T_2x=x-1$，两者均为任意 $\alpha\in(0,1)$ 的平均映射（取相应平移为 $N$），自身均无不动点，但 $T_2T_1=I$、等权平均也为恒等。该反例说明共同不动点假设的必要用途。另外若允许零权重，平均算子自然不再约束那些未被使用的映射。

## 40.5　一整轮复合的残差界与弱收敛

在共同不动点非空的条件下，对 $T=T_m\circ\cdots\circ T_1$ 直接迭代 $x_{k+1}=Tx_k$。由定理40.2，它是 $\alpha=\xi/(1+\xi)$-平均映射，写 $T=(1-\alpha)I+\alpha N$，$N$ 非扩张。$(x_k)$ 正是第38章以常数松弛 $\alpha\in(0,1)$ 迭代 $N$ 的序列；由定理40.4，$\operatorname{Fix}N=\operatorname{Fix}T=F$。故第38章的弱收敛结果给 $x_k$ 弱收敛到 $F$ 中某点。在有限维空间，该收敛就是范数收敛。

对总轮残差 $r_k=\|x_k-Tx_k\|$，由 $T$ 非扩张，

$$
 r_{k+1}=\|Tx_k-T(Tx_k)\|\le r_k .
$$

由 (40.2) 对不动点 $p$ 的平方下降，

$$
 \|x_{k+1}-p\|^2\le\|x_k-p\|^2-\xi^{-1}r_k^2.
$$

求和，并使用不动点集合闭凸（第38章引理38.1）及投影到 $F$，得到

$$
 r_k\le\sqrt{\frac{\xi}{k+1}}\operatorname{dist}(x_0,F).
 \tag{40.6}
$$

若还观察每一轮内部差值 $x_k^i-x_k^{i-1}$，则第40.4节的逐步下降给

$$
 \sum_{k=0}^{\infty}\sum_{i=1}^m
              a_i\|x_k^{i-1}-x_k^i\|^2
       \le\operatorname{dist}(x_0,F)^2 .
 \tag{40.7}
$$

所以每个固定的内部步骤残差也必趋零。这比仅观察一轮首尾的总残差更能说明多个映射实际上如何共同接近其不动点条件。

**小结。** 平均映射的平方判据把逐步残差显式纳入下降式；顺序复合与并行凸组合分别给不同参数，且共同不动点非空时两类组合都保持同一个固定集。由常数平均参数与已有非扩张迭代理论，还能直接控制总轮残差并得到弱收敛。

## 习题

<div data-mb-exercise="ch40-ex01">

设 $T(x)=c x$ 为非零实 Hilbert 空间上的标量乘法，$-1<c<1$。利用 (40.2) 求使其成为 $\alpha$-平均映射的最小 $\alpha$，并核对 $c=0$ 时的值。

</div>

<div data-mb-exercise="ch40-ex02">

若三个映射的平均参数分别为 $1/2,1/3,2/3$，求定理40.2 给出的复合平均参数；再求三个映射取等权平均时的平均参数。

</div>

<div data-mb-exercise="ch40-ex03">

若 $T_1,T_2$ 都坚定非扩张且有共同不动点，证明其复合所给的残差界 (40.6) 为 $\sqrt{2/(k+1)}\operatorname{dist}(x_0,F)$，并解释为何这不是直接逐项残差界。

</div>

<div data-mb-exercise="ch40-ex04">

在实线上令 $T_1x=0$、$T_2x=1$。证明二者都为坚定非扩张映射，但没有共同不动点。求它们复合及等权平均的不动点集合，说明为什么不违反定理40.4。

</div>

<div data-mb-exercise="ch40-ex05">

令 $T$ 为 $\alpha$-平均映射。对任意 $0<\lambda<1/\alpha$，说明松弛算子 $S_\lambda=(1-\lambda)I+\lambda T$ 为 $\lambda\alpha$-平均映射，并证明其不动点集合与 $T$ 相同。注意允许 $\lambda>1$。

</div>
