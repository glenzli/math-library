# 第二十一章　矩阵的特征值重了，为什么矩阵函数仍能求导

把矩阵平方根逐个特征值开方，不意味着受到扰动时要逐个追踪特征向量。若两个特征值重合，整个特征子空间内都可以另选基；追踪其中某一根向量会产生虚假的不稳定。这里的目标是直接写出矩阵函数的线性变化，把同一特征值对应的子空间当成一整块，不让选择的基进入答案。

## 21.1　先算多项式里只含一次扰动的项

设 $A$ 是有限维 Hermitian 矩阵，写其谱分解为 $A=\sum_\lambda \lambda P_\lambda$，求和对不同特征值，每个 $P_\lambda$ 是整个特征子空间的正交投影。实对称情形是同一构造的实数版本；可与[第七章](07_spectral_theorem_for_real_symmetric_matrices.md)的谱分解同读。对定义在谱上的实函数 $f$，令 $f(A)=\sum_\lambda f(\lambda)P_\lambda$。若 $f$ 在谱的开区间邻域上为 $C^1$，定义其一阶差商为
$$
f^{[1]}(\lambda,\mu)=
\begin{cases}
\dfrac{f(\lambda)-f(\mu)}{\lambda-\mu},&\lambda\ne\mu,\\[4pt]
f'(\lambda),&\lambda=\mu.
\end{cases}
\tag{21.1}
$$

**定理 21.1（Hermitian 矩阵函数的 Fréchet 导数）。** 固定 $A$，令 $E$ 在 Hermitian 矩阵空间趋于零。以算子范数计，
$$
f(A+E)=f(A)+L_f(A)[E]+o(\|E\|_{\mathrm{op}}),\qquad
L_f(A)[E]=\sum_{\lambda,\mu}f^{[1]}(\lambda,\mu)P_\lambda E P_\mu .
\tag{21.2}
$$
因此重特征值不需要拆成个别的特征向量；它与自身对应的整个块乘以 $f'(\lambda)$。

**证明。** 常数多项式在每个谱块上的差商都是零，矩阵函数也保持常值。对单项式 $p(t)=t^k$（$k\ge1$），在 $(A+E)^k$ 中所有只含一个 $E$ 的项为 $\sum_{j=0}^{k-1}A^j E A^{k-1-j}$；至少两个 $E$ 的项合计是 $O(\|E\|_{\rm op}^2)$。代入谱分解，$P_\lambda E P_\mu$ 的系数为 $\sum_{j=0}^{k-1}\lambda^j\mu^{k-1-j}$，由差幂分解正是 (21.1)，当两值相等时为 $k\lambda^{k-1}$。线性组合即证多项式情形。

对一般 $f$，选择同时匹配每个 $\lambda$ 的函数值与一阶导数的 Hermite 插值多项式 $p$。其存在可显式核对：置
$$
b_\lambda(t)=\prod_{\mu\ne\lambda}\left(\frac{t-\mu}{\lambda-\mu}\right)^2,\qquad
d_\lambda(t)=(t-\lambda)b_\lambda(t).
$$
$b_\lambda-b'_\lambda(\lambda)d_\lambda$ 在 $\lambda$ 的值为一、导数为零；$d_\lambda$ 在该处值零、导数一，两者在其他谱点的值和导数均为零。相应线性组合得到 $p$。余量 $r=f-p$ 在每个谱点值和一阶导数均零；且若 $(A+E)v=\nu v$、$\|v\|=1$，则
$$
\operatorname{dist}(\nu,\sigma(A))\le\|(A-\nu I)v\|=\|Ev\|\le\|E\|_{\rm op},
$$
其中第一步由 $A$ 的正交谱块逐项平方得出。谱点有限，所以在每个 $\nu$ 附近都有一致的 $|r(\nu)|=o(\|E\|_{\rm op})$；对 $A+E$ 作谱分解便得 $\|r(A+E)\|_{\rm op}=o(\|E\|_{\rm op})$，而 $r(A)=0$。多项式导数式遂同样适用，且 $p^{[1]}$ 在原谱上的各个值和 $f^{[1]}$ 完全一致。这个证法不假定扰动前后特征向量可以连续一一配对。

## 21.2　用两套谱投影直接比较两个函数值

**命题 21.2（Frobenius 范数下的标量 Lipschitz 界）。** 若 $f$ 在包含 $A,B$ 的谱的实区间是 $K$-Lipschitz，则对 Hermitian 矩阵 $A,B$，
$$
\|f(A)-f(B)\|_F\le K\|A-B\|_F .
\tag{21.3}
$$
这条界不要求 $f$ 可微，也不需要 $A$ 和 $B$ 对易。

**证明。** 写 $A=\sum_\lambda\lambda P_\lambda$、$B=\sum_\mu\mu Q_\mu$，注意左右使用不同的正交投影。直接计算有
$$
P_\lambda[f(A)-f(B)]Q_\mu=(f(\lambda)-f(\mu))P_\lambda Q_\mu,\qquad
P_\lambda(A-B)Q_\mu=(\lambda-\mu)P_\lambda Q_\mu .
$$
当 $\lambda=\mu$ 时两块都为零；否则两块相差的比例绝对值不超过 $K$。矩阵的各 $P_\lambda ZQ_\mu$ 块在 Frobenius 内积下两两正交：左右任一指标不同都可用相应的投影正交性使迹为零。因此两边按块取平方和，得到 (21.3)。这里保留下来的是 Frobenius 范数的平方可加性，没有从标量 Lipschitz 性直接推出同常数的算子范数结论。

**例 21.3（为什么不是简单相乘）。** 取 $A=\operatorname{diag}(1,4)$，扰动只有两个相等的非零对称块 $E_{12}=E_{21}=1$。对 $f(t)=\sqrt t$，两个块在导数中都乘 $(2-1)/(4-1)=1/3$；而 $f'(A)E$ 在相应位置分别取 $1/2,1/4$，甚至不再对称。

对一般 $f$，由 (21.2) 可知，$L_f(A)[E]=f'(A)E$ 当且仅当每个非零块 $P_\lambda E P_\mu$ 都满足 $f^{[1]}(\lambda,\mu)=f'(\lambda)$。这是因为 $f'(A)E$ 的同一块等于 $f'(\lambda)P_\lambda E P_\mu$。若 $A,E$ 对易，由 $P_\lambda(AE-EA)P_\mu=(\lambda-\mu)P_\lambda E P_\mu$，只留下 $\lambda=\mu$ 的谱块，等式自然成立。仍用本例的 $A,E$，若改取 $f(t)=t+(t-1)^2(t-4)^2$，它在 $1,4$ 处的函数值与一阶导数都同 $t\mapsto t$，故所有差商都为一。此时 $L_f(A)[E]=E=f'(A)E$，而 $(AE-EA)_{12}=-3$。

下一章把平方根的差商变成一条可直接求解的矩阵方程。

## 习题

<div data-mb-exercise="ch21-ex01">

**习题 21.1。** 对 $f(t)=t^3$，先由乘法展开求 $L_f(A)[E]$，再用 (21.1) 核对同一谱块和不同谱块的系数。

</div>

<div data-mb-exercise="ch21-ex02">

**习题 21.2。** 在定理 21.1 条件下证明 $A\mapsto\operatorname{tr}f(A)$ 的导数为 $E\mapsto\operatorname{tr}(f'(A)E)$。解释为何迹读不到非对角谱块上的差商。

</div>

<div data-mb-exercise="ch21-ex03">

**习题 21.3。** 设 $A=\operatorname{diag}(1,4)$、$f(t)=\log t$，求对一般 Hermitian $E$ 的导数矩阵。说明若 $E$ 的两个非对角块不为零，为何通常不能用 $f'(A)E$。

</div>

<div data-mb-exercise="ch21-ex04">

**习题 21.4。** 对 $f(t)=|t|$，验证 (21.3) 可取 $K=1$，但矩阵函数在零矩阵处不可 Fréchet 微分。哪两条方向足以得出矛盾？

</div>

<div data-mb-exercise="ch21-ex05">

**习题 21.5。** 取 $A=\operatorname{diag}(\lambda,\lambda,\mu)$、$\lambda\ne\mu$，将 $E$ 写成前两个坐标与最后一个坐标的 $2+1$ 分块。写出导数，并验证更换前两个坐标的任意酉基不会改变它所代表的线性映射。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
