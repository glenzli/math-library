# 第一百八十五章 圆周求积怎样变成可证误差的谱投影滤波

移位逆变换可以突出一个邻近谱点。若目标不是单个特征值，而是一个闭合谱窗口里面的全部特征空间，就需要一个同时保留簇内分量、过滤掉簇外分量的算子。对实对称矩阵，在复平面围绕窗口做圆周积分能够精确定义这种谱投影；把积分替换成等距取样，还可得到一个有显式滤波误差的有理近似。它把[第11章](11_analytic_periodic_trapezoidal_rule.md)的周期求积和[第183章](183_shift_invert_eigen_residual_transfer.md)的移位线性求解连接在一起。

## 185.1 围住一段实谱的正交投影

设 $A\in\mathbb R^{n\times n}$ 实对称，特征分解为 $A=U\operatorname{diag}(\lambda_i)U^T$，$U$ 正交。给定实圆心 $c$、半径 $R>0$，假定没有特征值满足 $|\lambda_i-c|=R$。令 $z(t)=c+Re^{\mathrm i t}$，$0\le t\le2\pi$，定义

$$
P=\frac1{2\pi\mathrm i}\int_{|z-c|=R}(zI-A)^{-1}\,dz
=\frac1{2\pi}\int_0^{2\pi} Re^{\mathrm it}(z(t)I-A)^{-1}\,dt ,
$$

其中圆周取逆时针方向，矩阵积分逐元素定义。由于对称矩阵可正交对角化，只需计算单个谱点 $\lambda$ 对应的积分。记 $w=(\lambda-c)/R$，则标量被积函数为

$$
\frac{Re^{\mathrm it}}{c+Re^{\mathrm it}-\lambda}
=\frac{1}{1-we^{-\mathrm it}} .
$$

当 $|w|<1$，它有一致收敛的几何级数 $\sum_{j=0}^\infty w^je^{-\mathrm ijt}$；积分的平均只有常数项留下，值为1。当 $|w|>1$，改写为 $-\sum_{j=1}^\infty w^{-j}e^{\mathrm ijt}$，也是一致收敛，平均各项均为0。由此得

$$
P=U\operatorname{diag}(\mathbf 1_{|\lambda_i-c|<R})U^T .
$$

所以 $P$ 恰是实谱窗口 $(c-R,c+R)$ 内全部特征空间的实正交投影（包含重数，每个完整的重特征空间要么被保留，要么被删除）。它满足 $P^2=P=P^T$，并与 $A$ 交换。

## 185.2 等距圆周取样的精确有理滤波函数

对整数 $N\ge1$，记 $\omega_k=e^{2\pi\mathrm ik/N}$、$z_k=c+R\omega_k$（$0\le k<N$）。圆周梯形近似（周期端点只采一次）为

$$
P_N=\frac{R}{N}\sum_{k=0}^{N-1}\omega_k(z_kI-A)^{-1}.
$$

所有这些移位都避开谱点，因为真实谱不在圆周上。对应标量滤波函数

$$
p_N(w)=\frac1N\sum_{k=0}^{N-1}\frac1{1-w\omega_k^{-1}} .
$$

**命题（离散圆周滤波的闭式）。** 对实 $w$、$|w|\ne1$，上述近似恰为

$$
p_N(w)=\frac1{1-w^N}.
$$

**证明。** 由单位根的正交平均，$N^{-1}\sum_k\omega_k^j$ 当且仅当整数 $j$ 是 $N$ 的倍数时等于1，否则为0。当 $|w|<1$，把几何级数代入有限取样和得到 $\sum_{\ell=0}^\infty w^{N\ell}=1/(1-w^N)$；当 $|w|>1$，用外部展开得到 $-\sum_{\ell=1}^\infty w^{-N\ell}=-w^{-N}/(1-w^{-N})=1/(1-w^N)$。所有交换有绝对收敛保证。证毕。

因此 $P_N=U\operatorname{diag}(p_N(w_i))U^T$，尽管计算用到复数线性系统，精确输出仍是实对称矩阵。数值实现也可配对共轭节点的线性系统，避免无意义的虚部舍入积累。这个有理滤波并不一定半正定，也不是精确投影；例如偶数 $N$ 时 $|w|>1$ 对应 $p_N(w)<0$。

## 185.3 统一谱误差及近投影证书

假定已知两个常数 $0\le a<1$、$0\le b<1$，使每个圆内特征值满足 $|w_i|\le a$，圆外特征值满足 $|w_i|^{-1}\le b$（若一侧为空，可以将相应常数设为0）。内侧误差与外侧误差分别满足

$$
|p_N(w)-1|\le\frac{|w|^N}{1-|w|^N}\quad(|w|<1),\qquad
|p_N(w)|\le\frac{|w|^{-N}}{1-|w|^{-N}}\quad(|w|>1).
$$

由于 $P_N$ 与 $P$ 被同一正交变换对角化，谱范数误差获得精确标量最大值的上界

$$
\|P_N-P\|_2\le\epsilon_N=
\max\left\{\frac{a^N}{1-a^N},\frac{b^N}{1-b^N}\right\}.
$$

这是一个统一的指数型误差证书，常数仅取决于经过认证的谱间隔。若 $r=\max(a,b)>0$，为了使 $\epsilon_N\le\epsilon$（$\epsilon>0$），取满足 $r^N\le\epsilon/(1+\epsilon)$ 的整数 $N\ge1$ 即可；$r=0$ 时滤波界对任意 $N\ge1$ 已为0。

**推论（近投影与计数）。** 在同样假设下，

$$
\|P_N^2-P_N\|_2\le\epsilon_N(1+\epsilon_N),\qquad
|\operatorname{tr}P_N-\operatorname{rank}P|\le n\epsilon_N .
$$

证明：内侧特征值写为 $1+\delta$、外侧写为 $\delta$，其中 $|\delta|\le\epsilon_N$，它们的二次幂减自身的绝对值均不超过 $\epsilon_N(1+\epsilon_N)$。迹差的绝对值最多是全部 $n$ 个特征值误差绝对值之和。故若再有可证迹计算误差 $\tau$ 且 $n\epsilon_N+\tau<1/2$，将计算迹舍入到最近整数就能认证窗口内的特征值数（包含重数）。没有该严格不等式时，直接舍入不保证正确。

## 185.4 圆半径如何影响滤波速度

设窗口希望保留与圆心距离至多 $d_{\rm in}$ 的一组谱点，删除距离至少 $d_{\rm out}$ 的其它点，且 $0<d_{\rm in}<d_{\rm out}$。可选 $R\in(d_{\rm in},d_{\rm out})$，则

$$
a=d_{\rm in}/R,\qquad b=R/d_{\rm out}.
$$

如果只考虑上述统一的滤波指数，$\max(a,b)$ 的最小值在两者相等时达到，即 $R=\sqrt{d_{\rm in}d_{\rm out}}$，最优比率为 $\sqrt{d_{\rm in}/d_{\rm out}}$。更小的半径使内侧比率变大，更大的半径使外侧比率变大。在实际计算中，复移位求解器的条件数、可用分解和谱计数的精度也是重要考虑，这个半径选择只优化离散积分的统一滤波界，不声称优化所有计算成本。

## 习题

<div data-mb-exercise="ch185-ex01">

取 $A=\operatorname{diag}(-1/2,1/4,2)$，$c=0,R=1,N=2$。直接用两个圆周求积节点计算 $P_N$，并用闭式核对。求 $\|P_N-P\|_2$。

</div>

<div data-mb-exercise="ch185-ex02">

若 $a=b=1/2$，给出使 $\epsilon_N\le10^{-5}$ 的最小正整数 $N$（按正文统一界，而非某个具体矩阵的实际误差）。

</div>

<div data-mb-exercise="ch185-ex03">

令某个圆外谱点对应 $w=-2$，分别计算 $N=3,4$ 的滤波函数值，解释其符号为何不同。说明不能要求 $P_N$ 一定半正定。

</div>

<div data-mb-exercise="ch185-ex04">

对于 $n=20$ 的矩阵，若已证 $\epsilon_N\le0.01$，计算得到迹3.18且已认证迹计算误差不超过0.02，求目标窗口内的谱点重数。说明舍入认证的严格条件。

</div>

<div data-mb-exercise="ch185-ex05">

设 $d_{\rm in}=2,d_{\rm out}=8$。求第185.4节使统一滤波比率最小的圆半径，并比较 $R=3$ 与 $R=6$ 时的两个比率和它们的最大值。

</div>

[本章习题解答](SOLUTIONS.md#第一百八十五章)
