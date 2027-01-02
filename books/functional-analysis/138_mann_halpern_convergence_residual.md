# 第一百三十八章 Krasnoselskii–Mann 平均迭代的弱收敛与 Halpern 的强锚定

上一章说明非扩张映射可以借助带固定锚点的隐式压缩近似得到锚点在不动点集上的投影，但确定每个隐式近似需要求解一个固定点方程。本章研究两种显式的迭代：先在原迭代点与其映射值之间取平均，利用 Hilbert 空间范数的平方恒等式证明残差衰减和弱收敛；再以逐步减小的权重引入固定锚点，证明迭代强收敛于锚点在不动点集上的投影。两个方法的结论不同，由此区分残差消失、弱收敛和范数收敛之间的差距。

## 138.1 Krasnoselskii–Mann 迭代与 Fejér 能量

令 $H$ 为实 Hilbert 空间，复 Hilbert 空间可视为实 Hilbert 空间，以下的内积记号在复情形均指原内积的实部。设 $C\subset H$ 非空、闭、凸，$T:C\to C$ 非扩张且 $F=\operatorname{Fix}(T)\ne\varnothing$。取 $x_0\in C$ 及 $0\le\lambda_k\le1$，定义
$$
x_{k+1}=(1-\lambda_k)x_k+\lambda_kTx_k .
$$
所有迭代点均属于 $C$。对任意 $p\in F$，凸组合的平方恒等式给出
$$
\begin{aligned}
\|x_{k+1}-p\|^2
&=(1-\lambda_k)\|x_k-p\|^2+\lambda_k\|Tx_k-p\|^2
-\lambda_k(1-\lambda_k)\|x_k-Tx_k\|^2\\
&\le\|x_k-p\|^2-\lambda_k(1-\lambda_k)d_k^2,
\quad d_k=\|x_k-Tx_k\|.
\end{aligned}
$$
这称为关于 $F$ 的 Fejér 单调性：迭代点到任一不动点的距离均单调非增。因此序列有界，且每个固定 $p\in F$ 的距离有极限。求和得
$$
\sum_{k=0}^{N-1}\lambda_k(1-\lambda_k)d_k^2
\le\|x_0-p\|^2-\|x_N-p\|^2\le\|x_0-p\|^2.
$$
残差本身也单调非增：
$$
\begin{aligned}
d_{k+1}&=\|x_{k+1}-Tx_{k+1}\|\\
&\le\|x_{k+1}-Tx_k\|+\|Tx_k-Tx_{k+1}\|\\
&\le(1-\lambda_k)d_k+\lambda_k d_k=d_k .
\end{aligned}
$$
因此当 $\sum_{k=0}^{N-1}\lambda_k(1-\lambda_k)>0$，
$$
\boxed{d_N\le
\frac{\operatorname{dist}(x_0,F)}
{\sqrt{\sum_{k=0}^{N-1}\lambda_k(1-\lambda_k)}}.}
$$
右端通过对 $p\in F$ 取下确界得到。若步长固定 $\lambda\in(0,1)$，残差为 $O(N^{-1/2})$；若 $\sum_{k=0}^\infty\lambda_k(1-\lambda_k)=\infty$，则残差趋零。该估计不直接给出到不动点集的距离界：实 $\ell^2$ 上的对角算子 $Te_n=(1-1/n)e_n$ 为非扩张线性自映射，且 $F=\{0\}$（每个坐标的乘数均严格小于一）。对每个 $e_n$，有 $\|e_n-Te_n\|=1/n\to0$，但 $\operatorname{dist}(e_n,F)=1$。因此仅由非扩张性不能推出全局误差界 $\operatorname{dist}(x,F)\le C\|x-Tx\|$，即使限制于单位球也不成立。

## 138.2 在残差趋零条件下的弱收敛

假设上述加权和发散。由 Fejér 单调性知序列有界，任意弱收敛子列的极限均由上一章的半闭性原则知属于 $F$。为证明弱子列极限唯一，设 $p,q$ 分别是两个弱子列极限，二者都在 $F$。Fejér 性质保证 $\|x_k-p\|^2$ 和 $\|x_k-q\|^2$ 各有整个序列的极限，因此差也有极限。另一方面
$$
\|x_k-p\|^2-\|x_k-q\|^2
=2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2 .
$$
沿弱收敛于 $p$ 的子列，该差趋 $-\|p-q\|^2$；沿弱收敛于 $q$ 的子列则趋 $+\|p-q\|^2$。两个子列极限必须相等，故 $p=q$。Hilbert 有界列有弱收敛子列，故至少存在一个弱子列极限。若整个序列不弱收敛于唯一极限 $p$，存在连续线性泛函及一个子列，其泛函值与在 $p$ 处的值相差至少某个正数；该子列又有弱收敛子列，其弱极限仍为 $p$，矛盾。因此整个序列弱收敛到某 $p\in F$。

上述结论一般仅保证弱收敛。若完全取消平均、令 $\lambda_k=1$，则加权和为零。即使 $T(x)=-x$（全实线上的等距映射，不动点为零），对任意非零初值 $x_0$，直接迭代也在 $x_0,-x_0$ 之间交替而不收敛；对于零初值则恒为零。固定平均参数 $\lambda_k=\lambda=1/2$ 时，任意初值经一次迭代即得到零点。

## 138.3 Halpern 锚定迭代及消失残差

固定锚点 $a\in C$，令 $\alpha_k=1/(k+2)$，从任意 $x_0\in C$ 出发采用
$$
x_{k+1}=\alpha_k a+(1-\alpha_k)Tx_k .
$$
不同于上一章的隐式近似，待求的 $x_{k+1}$ 不出现在右端映射 $T$ 的自变量中。任取 $p\in F$，有
$$
\|x_{k+1}-p\|\le\alpha_k\|a-p\|+(1-\alpha_k)\|x_k-p\|
\le \max(\|a-p\|,\|x_k-p\|).
$$
所以整个序列有界，$\|a-Tx_k\|\le B$ 对某个有限常数 $B$ 成立。

记 $e_k=\|x_k-x_{k-1}\|$，$k\ge1$。相邻两步相减，
$$
x_{k+1}-x_k=(1-\alpha_k)(Tx_k-Tx_{k-1})
+(\alpha_k-\alpha_{k-1})(a-Tx_{k-1}).
$$
故
$$
e_{k+1}\le(1-\alpha_k)e_k+B|\alpha_k-\alpha_{k-1}|
=\frac{k+1}{k+2}e_k+\frac{B}{(k+1)(k+2)} .
$$
两边乘以 $k+2$ 并从 $k=1$ 求和至 $N-1$，得
$$
(N+1)e_N\le2e_1+B\sum_{k=1}^{N-1}\frac1{k+1}=O(1+\log N).
$$
于是 $e_N\to0$。由迭代式得
$$
\|x_k-Tx_k\|\le\|x_k-x_{k+1}\|+\|x_{k+1}-Tx_k\|
\le e_{k+1}+\alpha_kB\longrightarrow0 .
$$
因此任一弱子列极限均属于 $F$。这个证明使用了所选锚定权重的变化率；不能仅凭 $\alpha_k\downarrow0$ 即推出任意权重方案的残差收敛。

## 138.4 Halpern 迭代的强投影收敛

令 $p=P_Fa$，由上一章的投影变分不等式， $\langle a-p,q-p\rangle\le0$ 对所有 $q\in F$。由上一节的有界性与残差趋零性质，
$$
\limsup_{k\to\infty}\langle a-p,x_{k+1}-p\rangle\le0 .
$$
证明：内积序列由迭代点的范数有界性而有界。若上极限为正，则可选取相应迭代点子列使其内积趋于这个正上极限，并从该有界子列再提取弱收敛子列；其弱极限 $q\in F$，内积沿之收敛于 $\langle a-p,q-p\rangle\le0$，矛盾。

令 $b=(1-\alpha_k)(Tx_k-p)$，$c=\alpha_k(a-p)$，则 $x_{k+1}-p=b+c$。展开 $\|b+c\|^2=\|b\|^2+2\langle c,b+c\rangle-\|c\|^2$，舍去最后的非正项并用非扩张性，有
$$
\begin{aligned}
\|x_{k+1}-p\|^2
&\le(1-\alpha_k)^2\|x_k-p\|^2
+2\alpha_k\langle a-p,x_{k+1}-p\rangle\\
&\le(1-\alpha_k)\|x_k-p\|^2
+\alpha_k b_k,
\quad b_k=2\langle a-p,x_{k+1}-p\rangle .
\end{aligned}
$$
这里 $\limsup b_k\le0$。对任意 $\epsilon>0$，当 $k$ 充分大时 $b_k\le\epsilon$，记 $A_k=\|x_k-p\|^2$，则
$$
A_{k+1}-\epsilon\le(1-\alpha_k)(A_k-\epsilon).
$$
设 $N>K$，由递推不等式得 $A_N\le\epsilon+\max(0,A_K-\epsilon)\prod_{k=K}^{N-1}(1-\alpha_k)$，其中 $\max$ 保证右端递推余量非负。由于 $\alpha_k=1/(k+2)$，乘积可直接计算为 $(K+1)/(N+1)\to0$。故 $\limsup_{N\to\infty}A_N\le\epsilon$；令 $\epsilon\downarrow0$，由 $A_N\ge0$ 得 $A_N\to0$，即
$$
\boxed{x_k\to P_Fa\quad\text{于范数}.}
$$
因此该 Halpern 迭代强收敛于指定锚点在不动点集上的投影；而 Mann 平均迭代在本章假设下仅保证弱收敛于某个不动点。上述证明不提供到投影点距离的统一收敛率；残差的收敛率与到指定不动点距离的收敛率并不相同。

## 习题

<div data-mb-exercise="ch138-ex01">

证明 Mann 迭代的 Fejér 平方下降式和残差单调性，给出末次残差的加权和上界，并说明固定 $\lambda\in(0,1)$ 时为何是 $O(N^{-1/2})$。

</div>
<div data-mb-exercise="ch138-ex02">

在 $\sum_k\lambda_k(1-\lambda_k)=\infty$ 条件下证明 Mann 迭代序列弱收敛，并证明其弱子列极限唯一。

</div>
<div data-mb-exercise="ch138-ex03">

对 $T(x)=-x$、$H=\mathbb R$，计算固定参数 $\lambda$ 的 Mann 迭代，讨论 $\lambda=1,1/2$ 及 $0<\lambda<1$ 时的收敛性质。

</div>
<div data-mb-exercise="ch138-ex04">

对 $\alpha_k=1/(k+2)$ 的 Halpern 方案证明有界性、相邻迭代点的距离满足 $O((1+\log k)/k)$ 和残差趋零。

</div>
<div data-mb-exercise="ch138-ex05">

证明 Halpern 迭代强收敛于 $P_Fa$，详细说明弱子列极限、内积的上极限与标量递推的作用。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十八章)
