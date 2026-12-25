# 第三十三章　天空的一些区域看不清，角功率之间为何会串到一起

真实天空的某些区域会受到前景辐射或不同测量质量的影响，观测者常对天空乘一个空间权重，再计算球谐系数。即使原始天空的每个角阶都相互独立，这种加权也会让它们发生混合。与其将“少看了一些天空”简单替换成一个小一些的样本数，我们先给出严格的有限维谱耦合公式，再具体计算一个最简单的非均匀权重。

## 33.1　加权天空在球谐系数空间中是一个矩阵

沿用 (32.1) 的实有限带宽天空，原始系数记为向量 $a$，其协方差为块对角矩阵
$$
 \Sigma=\bigoplus_{j=0}^{L} C_j I_{2j+1}.
$$
取实有界球面权重 $w(\boldsymbol n)$。它可能表示观测窗口或测量质量权重；本章不考虑随天空实现随机变化的权重。把加权图 $\widetilde X=wX$ 投影到欲观测的有限角阶集合（可以比原始带宽更大）上，
$$
 b_{\ell m}=\int_{S^2}w(\boldsymbol n)X(\boldsymbol n)
              Y_{\ell m}(\boldsymbol n)\,d\Omega
 =\sum_{j=0}^{L}\sum_{n=-j}^j
      K_{\ell m,jn}a_{jn},
 \tag{33.1}
$$
其中 $K_{\ell m,jn}=\int wY_{\ell m}Y_{jn}\,d\Omega$。所以加权图系数仍是中心高斯，协方差矩阵为
$$
 B=K\Sigma K^{\mathsf T}.
 \tag{33.2}
$$
将加权图直接得到的角谱记为 $\widetilde C_\ell=(2\ell+1)^{-1}\sum_m b_{\ell m}^2$，也常称为伪角谱。下面精确算出它的均值与协方差，不将它直接视为理论谱 $C_\ell$ 的无偏估计。一般的部分天空伪角谱与窗口耦合方法可以参看原始 [Hivon 等人的 MASTER 论文](https://arxiv.org/abs/astro-ph/0105302)，这里仅研究无额外噪声的有限带宽数学模型。

**定理 33.1（伪角谱的均值耦合与协方差）。** 以 $K_{\ell j}$ 表示矩阵 $K$ 中从第 $j$ 个角阶到第 $\ell$ 个角阶的块，则
$$
 M_{\ell j}=\frac{\|K_{\ell j}\|_{\mathrm F}^2}{2\ell+1},\qquad
 \mathbb E\widetilde C_\ell=\sum_{j=0}^L M_{\ell j} C_j .
 \tag{33.3}
$$
以 $B_{\ell r}$ 表示 (33.2) 的角阶协方差块，有
$$
 \operatorname{Cov}(\widetilde C_\ell,\widetilde C_r)
 =\frac{2}{(2\ell+1)(2r+1)}\|B_{\ell r}\|_{\mathrm F}^2 .
 \tag{33.4}
$$

**证明。** 由 (33.2)，$B_{\ell\ell}=\sum_j C_j K_{\ell j}K_{\ell j}^{\mathsf T}$。取迹再除以 $2\ell+1$，得到 (33.3)。对任意实中心高斯的两个系数 $b_{\ell m},b_{rn}$，四阶矩公式（同定理 32.2 的证明）给出 $\operatorname{Cov}(b_{\ell m}^2,b_{rn}^2)=2B_{\ell m,rn}^2$。把它对两个角阶的所有基索引求和乘归一系数，得到 (33.4)。证毕。

注意即使 $C_j$ 的斜率很平缓，非零的 $B_{\ell r}$ 仍会让不同角阶的伪角谱相关。在 $w\equiv1$ 时，$K$ 是原始投影矩阵，原有角阶上 $M_{\ell j}=\delta_{\ell j}$，并且 (33.4) 回到定理 32.1。对于常数 $w=d$，则所有保留角阶的伪角谱是原角谱估计量乘 $d^2$。真正引入角阶混合的是空间变化，不是一个共同的幅度。

## 33.2　一个不依赖方位角的简单非均匀权重

令极角 $\theta\in[0,\pi]$ 从选定球面轴量起，取 $w(\theta)=1+\epsilon\cos\theta$，$|\epsilon|<1$，所以权重始终正。它是一种平滑权重而不是覆盖某个精确天空面积比例的二元掩膜。为计算 (33.1)，利用球谐的余弦乘法公式
$$
 \cos\theta\,Y_{\ell m}
 =A_{\ell+1,m}Y_{\ell+1,m}+A_{\ell,m}Y_{\ell-1,m},
 \qquad A_{j,m}=\sqrt{\frac{j^2-m^2}{(2j-1)(2j+1)}} .
 \tag{33.5}
$$
公式中不合法的负角阶或 $|m|>j$ 项规定为零。该式可由缔合 Legendre 多项式的三项递推
$(2\ell+1)xP_\ell^m=(\ell-m+1)P_{\ell+1}^m+(\ell+m)P_{\ell-1}^m$，乘正交归一系数得到。由于 $\cos\theta$ 不含方位角，实余弦、正弦基的分支也遵循相同系数。

将 (33.5) 代回加权投影，可写成
$$
 b_{\ell m}=a_{\ell m}+\epsilon A_{\ell,m}a_{\ell-1,m}
                  +\epsilon A_{\ell+1,m}a_{\ell+1,m}.
 \tag{33.6}
$$
这里带宽之外的 $a_{\ell m}$ 和相应功率 $C_\ell$ 也规定为零。这一项非常具体：每个新系数不但包含原角阶，还包含相邻两个角阶的同一方位索引的系数。

**命题 33.2（余弦权重的精确伪谱平均）。** 在 (33.6) 下，
$$
 \mathbb E\widetilde C_\ell=C_\ell+
 \frac{\epsilon^2}{3(2\ell+1)}
 [\ell C_{\ell-1}+(\ell+1)C_{\ell+1}].
 \tag{33.7}
$$
其中 $\ell=0$ 时第一邻居项为零。

**证明。** 原始不同角阶系数独立，故 (33.6) 平方取期望后交叉项均为零。对每个 $m$ 得 $C_\ell+\epsilon^2 A_{\ell,m}^2 C_{\ell-1}+\epsilon^2 A_{\ell+1,m}^2C_{\ell+1}$。利用
$$
 \sum_{m=-\ell}^\ell m^2=\ell(\ell+1)(2\ell+1)/3
$$
代入 (33.5) 有 $\sum_m A_{\ell+1,m}^2=(\ell+1)/3$ 以及 $\sum_m A_{\ell,m}^2=\ell/3$（$\ell=0$ 时全项为零）。对 $m$ 求和再除以 $2\ell+1$，即得 (33.7)。证毕。

若理论谱在 $\ell$ 及两邻居处都等于同一常数 $C$，则 $\mathbb E\widetilde C_\ell=(1+\epsilon^2/3)C$，恰是谱乘球面积平均的 $w^2$。然而如果只有当前角阶的原功率不为零，两个相邻的伪角谱平均也可能为正，显然不再只需一个统一乘法因子。

## 33.3　相邻角阶的伪谱协方差怎样显式算出来

**定理 33.3（有限带宽余弦权重的协方差）。** 对 $\ell\ge0$，在 (33.6) 的假设下，
$$
 \begin{aligned}
 \operatorname{Cov}(\widetilde C_\ell,\widetilde C_{\ell+1})
 &=\frac{2\epsilon^2(\ell+1)(C_\ell+C_{\ell+1})^2}
        {3(2\ell+1)(2\ell+3)},\\
 \operatorname{Cov}(\widetilde C_\ell,\widetilde C_{\ell+2})
 &=\frac{4\epsilon^4(\ell+1)(\ell+2) C_{\ell+1}^2}
        {15(2\ell+1)(2\ell+3)(2\ell+5)}.
 \end{aligned}
 \tag{33.8}
$$
若 $|r-\ell|>2$，则 $\widetilde C_\ell$ 与 $\widetilde C_r$ 独立，特别地协方差为零。

**证明。** (33.6) 的不同 $m$ 分支仍然不互相混合。同一个 $m$ 同时出现在 $\ell$、$\ell+1$ 的加权系数中，在原始角阶 $\ell$、$\ell+1$ 各有一个重合项。因此
$$
 B_{\ell m,(\ell+1)m}=\epsilon A_{\ell+1,m}(C_\ell+C_{\ell+1})
 \quad (|m|\le\ell)
$$
且其余方位索引不同的协方差项为零。使用定理 33.1 和上一命题的 $A_{\ell+1,m}^2$ 求和，得到 (33.8) 第一式。对相隔两个角阶的 $b_{\ell m},b_{\ell+2,m}$，只有一个共同输入角阶 $\ell+1$，所以协方差为 $\epsilon^2 A_{\ell+1,m} A_{\ell+2,m}C_{\ell+1}$。结合下列有限和公式，
$$
 \begin{aligned}
 \sum_{m=-\ell}^{\ell}m^4
 &=\ell(\ell+1)(2\ell+1)(3\ell^2+3\ell-1)/15,\\
 \sum_{m=-\ell}^{\ell} A_{\ell+1,m}^2 A_{\ell+2,m}^2
 &=\frac{2(\ell+1)(\ell+2)}{15(2\ell+3)}.
 \end{aligned}
$$
第二行由展开 $[(\ell+1)^2-m^2][(\ell+2)^2-m^2]$，用 $\sum m^2,\sum m^4$ 再除以 (33.5) 两个分母的乘积得到。代入 (33.4) 即得 (33.8) 第二式。若两角阶相隔超过 $2$，(33.6) 中两组所依赖的原始系数互不相交，因而独立；伪谱作为其函数也独立。证毕。

两式的 $\epsilon$ 幂次不同：相邻角阶共享的是一次混入与未混入的信号，而相隔两级共享的是各自的一次混入信号。这个例子提供了一个无需近似有效样本数就能检验的协方差结构。对更复杂的权重，只需使用 (33.1) 的相应矩阵，便能计算 (33.3) 和 (33.4) 的有限模型结果，而不要求权重是某个简单球谐函数。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　不同的常数归一化不等于掩膜。** 对 $w=d$，其中 $d\ne0$ 是常数，求 $\mathbb E\widetilde C_\ell$、$\operatorname{Var}(\widetilde C_\ell)$。证明用 $\widetilde C_\ell/d^2$ 恢复的估计量与全空估计量相同，宇宙方差不变。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　窗口的面积平方平均。** 证明对一般有界实权重，若令输入角阶 $j$ 的求和上限趋于无穷，则 $\sum_{j\ge0}M_{\ell j}=(4\pi)^{-1}\int w^2\,d\Omega$。提示：对 $wY_{\ell m}$ 使用 Parseval 及同一角阶的球谐平方和恒等式 $\sum_mY_{\ell m}^2=(2\ell+1)/(4\pi)$。解释为什么这不要求将无限白谱当成有限方差的天空函数。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　一种只含偶极的原始天空。** 设 $C_1=C>0$，所有其他原始角阶功率均为零。对余弦权重 $w=1+\epsilon\cos\theta$，求 $\widetilde C_0,\widetilde C_1,\widetilde C_2$ 的期望以及 $\operatorname{Cov}(\widetilde C_0,\widetilde C_2)$。是否有 $\ell\ge3$ 的加权功率？

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　显式相邻伪谱方差。** 取有限带宽内的三个相邻功率均为 $C>0$，考虑中间的 $\ell\ge1$。求该角阶 $b_{\ell m}$ 的方差以及 $\operatorname{Var}(\widetilde C_\ell)$ 的精确有限和；验证当 $\epsilon=0$ 时恢复全空结果。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　知道耦合矩阵就能永远无偏恢复谱吗。** 选择有限输入角阶和有限输出角阶，把 $\mathbb E\widetilde{\boldsymbol C}=M\boldsymbol C$ 看成线性方程。若 $M$ 列满秩，写出一个左逆得到的无偏输入谱估计及其协方差。若 $M$ 不列满秩，证明不存在适用于全部非负输入谱的线性无偏恢复器。

</div>

[查看习题解答](SOLUTIONS.md#第三十三章)
