# 第二十一章　Hermitian 矩阵函数的 Fréchet 导数与差商

Hermitian 矩阵函数的谱定义只依赖特征值及相应的正交谱投影，而不依赖重特征空间中的具体基。本章利用一阶差商构造矩阵函数的 Fréchet 导数公式，并在 Frobenius 范数下证明由标量 Lipschitz 性得到的矩阵函数扰动界。

## 21.1　谱差商与 Fréchet 导数

设 $A$ 是有限维 Hermitian 矩阵，写其谱分解为 $A=\sum_\lambda \lambda P_\lambda$，求和遍历所有不同特征值，每个 $P_\lambda$ 是整个特征子空间的正交投影。实对称情形是同一构造的实数版本；参照[第七章](07_spectral_theorem_for_real_symmetric_matrices.md)的谱分解。对定义在谱上的实函数 $f$，令 $f(A)=\sum_\lambda f(\lambda)P_\lambda$。若 $f$ 在谱的开区间邻域上为 $C^1$，定义其一阶差商为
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
因此重特征值无需通过选取个别特征向量处理，其对应的对角谱块整体乘以 $f'(\lambda)$。

**证明。** 常数多项式的所有一阶差商均为零，矩阵函数也保持常值。对单项式 $p(t)=t^k$（$k\ge1$），在 $(A+E)^k$ 中恰含一个 $E$ 的项为 $\sum_{j=0}^{k-1}A^j E A^{k-1-j}$；至少两个 $E$ 的项合计是 $O(\|E\|_{\rm op}^2)$。代入谱分解，$P_\lambda E P_\mu$ 的系数为 $\sum_{j=0}^{k-1}\lambda^j\mu^{k-1-j}$，由差幂分解正是 (21.1)，当两值相等时为 $k\lambda^{k-1}$。由线性性得到多项式情形。

对一般 $f$，选择同时匹配每个 $\lambda$ 的函数值与一阶导数的 Hermite 插值多项式 $p$。其存在性可由下述显式构造证明：置
$$
b_\lambda(t)=\prod_{\mu\ne\lambda}\left(\frac{t-\mu}{\lambda-\mu}\right)^2,\qquad
d_\lambda(t)=(t-\lambda)b_\lambda(t).
$$
$b_\lambda-b'_\lambda(\lambda)d_\lambda$ 在 $\lambda$ 的值为一、导数为零；$d_\lambda$ 在该处值零、导数一，两者在其他谱点的值和导数均为零。相应线性组合得到 $p$。余项 $r=f-p$ 在每个谱点值和一阶导数均零；且若 $(A+E)v=\nu v$、$\|v\|=1$，则
$$
\operatorname{dist}(\nu,\sigma(A))\le\|(A-\nu I)v\|=\|Ev\|\le\|E\|_{\rm op},
$$
其中第一步由 $A$ 的正交谱块逐项平方得出。由 $r(\lambda)=r'(\lambda)=0$，在每个 $\lambda\in\sigma(A)$ 处均有 $r(\lambda+h)=o(|h|)$。给定任意 $\eta>0$，利用有限谱点的共同邻域可选 $\delta>0$，使对全部这些 $\lambda$ 及 $|h|<\delta$ 均有 $|r(\lambda+h)|\le\eta|h|$，并保证 $\lambda+h$ 属于 $f$ 的定义域。当 $\|E\|_{\rm op}<\delta$ 时，对 $A+E$ 的任意特征值 $\nu$，选最近的谱点 $\lambda$，上式谱距离估计给 $|\nu-\lambda|\le\|E\|_{\rm op}$，故 $|r(\nu)|\le\eta\|E\|_{\rm op}$。因此该估计关于 $A+E$ 的全部特征值一致；对 $A+E$ 作谱分解便得 $\|r(A+E)\|_{\rm op}=o(\|E\|_{\rm op})$，而 $r(A)=0$。多项式导数式遂同样适用，且 $p^{[1]}$ 在原谱上的各个值和 $f^{[1]}$ 完全一致。该证明不要求扰动前后的特征向量能够连续对应。

## 21.2　Frobenius 范数下的 Lipschitz 估计

**命题 21.2（Frobenius 范数下的标量 Lipschitz 界）。** 若 $f$ 在包含 $A,B$ 的谱的实区间是 $K$-Lipschitz，则对 Hermitian 矩阵 $A,B$，
$$
\|f(A)-f(B)\|_F\le K\|A-B\|_F .
\tag{21.3}
$$
这条界不要求 $f$ 可微，也不需要 $A$ 和 $B$ 对易。

**证明。** 写 $A=\sum_\lambda\lambda P_\lambda$、$B=\sum_\mu\mu Q_\mu$，分别使用两组正交谱投影。直接计算有
$$
P_\lambda[f(A)-f(B)]Q_\mu=(f(\lambda)-f(\mu))P_\lambda Q_\mu,\qquad
P_\lambda(A-B)Q_\mu=(\lambda-\mu)P_\lambda Q_\mu .
$$
当 $\lambda=\mu$ 时两块都为零；否则两块的比例系数的绝对值不超过 $K$。矩阵的各 $P_\lambda ZQ_\mu$ 块在 Frobenius 内积下两两正交：左右任一指标不同都可用相应的投影正交性使迹为零。因此利用各谱块的 Frobenius 范数平方可加性，得到 (21.3)。上述证明依赖 Frobenius 范数的平方可加性，不能据此推出同一常数下的算子范数 Lipschitz 界。

**例 21.3（矩阵函数导数与左乘标量导数的区别）。** 取 $A=\operatorname{diag}(1,4)$，扰动只有两个相等的非零对称块 $E_{12}=E_{21}=1$。对 $f(t)=\sqrt t$，两个块在导数中都乘 $(2-1)/(4-1)=1/3$；而 $f'(A)E$ 在相应位置分别取 $1/2,1/4$，甚至不再对称。

对一般 $f$，由 (21.2) 可知，$L_f(A)[E]=f'(A)E$ 当且仅当每个非零块 $P_\lambda E P_\mu$ 都满足 $f^{[1]}(\lambda,\mu)=f'(\lambda)$。这是因为 $f'(A)E$ 的同一块等于 $f'(\lambda)P_\lambda E P_\mu$。若 $A,E$ 对易，由 $P_\lambda(AE-EA)P_\mu=(\lambda-\mu)P_\lambda E P_\mu$，因此仅 $\lambda=\mu$ 的谱块可能非零，故等式成立。仍用本例的 $A,E$，若改取 $f(t)=t+(t-1)^2(t-4)^2$，它在 $1,4$ 处的函数值与一阶导数都同 $t\mapsto t$，故所有差商都为一。此时 $L_f(A)[E]=E=f'(A)E$，而 $(AE-EA)_{12}=-3$。

下一章利用 Sylvester 方程进一步刻画矩阵平方根的导数及扰动估计。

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
