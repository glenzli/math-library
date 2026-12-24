# 第三十三章　熬过很多代的临界家系，各类型会按什么比例留下来

有一棵临界多型家系已经连续存活很久。这样的事情虽越来越少发生，但一旦发生，家系的总大小可能随代数一同增大。与此同时，家系中最初是哪个类型这件事，会不会还决定很久以后的组成？上一章的非线性递推已经给出了存活事件的精确概率。这里再把同一个递推用来计算很小参数下的 Laplace 变换，找出条件在尚未灭绝时整份类型计数的联合极限。

## 33.1 把初值从全一换成很小的概率向量

沿用[上一章](32_critical_multitype_poisson_survival_constants.md)的独立 Poisson 繁殖、原始临界均值矩阵 $M$ 与归一化向量 $u,v$，以及 $b=\tfrac12\sum_j v_j u_j^2$。设 $Z_n$ 为各类个体数的行向量，从一个 $i$ 型个体开始。其概率生成函数在 $s\in[0,1]^d$ 处是 $\mathbb E_i\prod_j s_j^{Z_{n,j}}$。按第一代分枝，它由单步函数 $f(s)_i=\exp[\sum_j M_{ij}(s_j-1)]$ 复合 $n$ 次得到。换成列向量差值 $1-f(s)$ 后，递推还原成（32.2）。

**引理 33.1（小初值经过整整 n 代的递推）。** 对一个固定的非负列向量 $\lambda$，令
$$
 q^{(n)}_0=1-e^{-\lambda/n},\qquad
 q^{(n)}_{m+1}=\Psi(q^{(n)}_m)\quad(0\le m<n),
$$
指数逐坐标取。记 $c=v^{\mathsf T}\lambda$。则
$$
 n q^{(n)}_n\longrightarrow \frac{c}{1+bc}\,u.
 \tag{33.1}
$$

**证明。** 若 $\lambda=0$，递推恒为零，结论直接成立。以下 $c>0$。暂去上标 $(n)$，记 $\eta_m=v^{\mathsf T}q_m$、$w_m=(I-P)q_m$。由于 $q_m\ge0$、$v>0$，有 $\|q_m\|\le C\eta_m$。利用 $1-e^{-x}\le x$ 及 Taylor 展开，$0<\eta_m\le\eta_0=O(1/n)$，且 $\eta_{m+1}\ge\eta_m-C\eta_m^2\ge\eta_m(1-C'/n)$。由 $\eta_0\sim c/n$，在 $0\le m\le n$ 的整个区间内，$\eta_m$ 均处于两固定正常数乘 $1/n$ 之间。非主方向满足 $w_{m+1}=A w_m+O(n^{-2})$（$A=M-P$）；用 $\|A^k\|\le C r^k$ 求和，得 $\|w_m\|\le C'(r^m/n+1/n^2)$，其中包括 $m=0$ 的初始误差。

将 $Mq_m=\eta_m u+Mw_m$ 代入平方展开，得到
$$
 \eta_{m+1}=\eta_m-b\eta_m^2
                 +O(r^m/n^2+n^{-3}).
$$
因为 $\eta_m,\eta_{m+1}$ 都在 $1/n$ 的尺度上，将差除以两者乘积，有
$$
 \eta_{m+1}^{-1}-\eta_m^{-1}
       =b+O(r^m+1/n).
$$
从 $m=0$ 加到 $n-1$，误差总和有界；再除以 $n$ 得 $1/(n\eta_n)\to 1/c+b$。最后 $n w_n\to0$，所以（33.1）成立。这一论证控制的是两个方向不同的误差：主参数的慢变化在 $n$ 步内累积，而其它方向的初始比例在几何时间上迅速消失。

## 33.2 条件于仍非空的整个类型向量

**定理 33.2（临界多型 Poisson 的 Yaglom 极限）。** 从任意一个起始类型 $i$ 出发，有
$$
 \frac{Z_n}{n}\ \bigg|\ Z_n\ne0 \quad\Rightarrow\quad W v^{\mathsf T},
 \qquad \Pr(W>x)=e^{-x/b}\quad(x\ge0).
 \tag{33.2}
$$
尤其条件总个体数除以 $n$ 趋于平均为 $b$ 的指数变量，条件类型比例趋于确定向量 $v^{\mathsf T}$，与起始类型无关。

**证明。** 取非负 $\lambda$，由生成函数复合关系，
$\mathbb E_i e^{-Z_n\lambda/n}=1-q^{(n)}_{n,i}$。灭绝状态的指数因子恒为一，故
$$
 \mathbb E_i(e^{-Z_n\lambda/n}\mid Z_n\ne0)
  =1-\frac{q^{(n)}_{n,i}}{p_{n,i}}
  \longrightarrow 1-\frac{bc}{1+bc}=\frac1{1+bc},
 \qquad c=v^{\mathsf T}\lambda .
$$
这里分子来自（33.1），分母来自（32.3），所以起始类型的因子 $u_i$ 正好相消。最后的变换是 $W v^{\mathsf T}$ 的 Laplace 变换。为看出联合分布收敛，注意 $\mathbb E_i Z_n=e_i^{\mathsf T}M^n$（$e_i$ 是第 $i$ 个坐标单位列向量）；$M^n$ 一致有界，而 $np_{n,i}\to u_i/b>0$，故条件下 $Z_n/n$ 的总量均值一致有界。这给非负向量条件律的紧性，每个子列极限由上述 Laplace 变换唯一确定。于是（33.2）成立。由于 $\sum_j v_j=1$，条件总量的极限就是 $W$；它几乎必然大于零，可对类型向量再除以总量作连续映射，得到确定的类型比例极限。这里的收敛都指条件分布，不是说一个几乎必然最终灭绝的家系会在所有代一直保有这个比例。

## 33.3 矩也收敛，需要补一份计算

**命题 33.3（条件一、二阶矩）。** 在定理 33.2 的条件下，
$$
 \mathbb E_i(Z_n/n\mid Z_n\ne0)\to b v^{\mathsf T},
 \qquad
 \mathbb E_i(Z_n^{\mathsf T}Z_n/n^2\mid Z_n\ne0)
             \to 2b^2 vv^{\mathsf T}.
 \tag{33.3}
$$

**证明。** 记行均值 $m_n=e_i^{\mathsf T}M^n$、协方差矩阵 $C_n=\operatorname{Cov}(Z_n^{\mathsf T})$。给定上一代，各类总后代数是独立 Poisson，条件均值为 $Z_n M$，因此由全协方差式，
$$
 C_{n+1}=M^{\mathsf T}C_nM+\operatorname{diag}(m_{n+1}),\quad C_0=0,\qquad
 C_n=\sum_{k=1}^n(M^{n-k})^{\mathsf T}
             \operatorname{diag}(m_k)M^{n-k}.
$$
当 $k$ 和 $n-k$ 都很大时，使用 $M^l\to uv^{\mathsf T}$，单项就一致地接近
$u_i(\sum_j v_j u_j^2)vv^{\mathsf T}=2b u_i vv^{\mathsf T}$。所有单项有统一上界，两端只留下任意固定有限个差项；除以 $n$ 后这些有限项消失，再放大两端阈值可把中间误差任意压小。因此 $C_n/n\to2b u_i vv^{\mathsf T}$。非条件原二阶矩为 $C_n+m_n^{\mathsf T}m_n$，后一部分有界；在灭绝事件两个矩所平均的量都为零，故条件矩就是原矩除以 $p_{n,i}$。最后用 $np_{n,i}\to u_i/b$ 及 $m_n\to u_i v^{\mathsf T}$，得到（33.3）。分布极限本身不自动提供二阶矩，这个独立计算还核对了指数变量的平方矩。

## 33.4 小结：存活选择保留了一个总量方向

临界家系活到大代数的机会很小；条件于这一事件后，随机规模在代数尺度上保留下来，而类型比例却迅速趋向同一个主方向。独立 Poisson 繁殖的条件方差递推还能核实这份分布极限所预言的矩。若类型矩阵不是原始的，周期结构需要另外处理；若允许其它子代分布，二次修正常数也必须按相应生成函数重新计算。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 若 $M$ 的每行和为一，求（33.2）中总个体数的指数极限平均，并核对单型 Poisson 情形。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 对例题 32.3 的矩阵，求两个类型的条件规模除以 $n$ 的联合极限、两坐标的条件极限均值及极限比例。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 从 Poisson 各类子代的条件方差直接推导命题 33.3 的协方差递推，特别检查 $M^{\mathsf T}$ 与 $M$ 各在矩阵的哪一侧。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 若初始各类型各有有限个确定个体、总数至少一，说明第 $n$ 代非空后其条件规模仍有（33.2）的联合极限。可利用多个初始家系独立，以及同时有两个家系存活的概率至多为 $O(n^{-2})$。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 根据（33.3）求条件规模极限的协方差矩阵。若一个列向量 $a$ 满足 $v^{\mathsf T}a=0$，求 $Z_na/n$ 在条件律下的二阶矩极限，并解释这种退化与个体生育的随机性是否矛盾。

</div>
