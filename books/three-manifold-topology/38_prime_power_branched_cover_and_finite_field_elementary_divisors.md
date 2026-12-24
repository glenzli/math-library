# 第三十八章　素数幂重的分支覆盖，为什么一定看不到同一个素数的同调

前一章用复单位根读取循环分支覆盖的一阶同调秩和有限群阶，但如果我们想知道某个素数是否在群中出现，复数分解就不再直接有效。在特征为 $p$ 的域中，$p$ 次单位根会合并为重根，不能只按原先的根逐个计算核维数。本章把循环层关系换成有限域上的初等因子问题，由此给出素数幂覆盖的基本同调结论，并精确计算任意层数下的模 $p$ 维数。

## 38.1 把同调呈示改为有限域运算

沿用[Seifert 矩阵和循环分支覆盖](37_cyclic_branched_cover_homology_and_symmetric_seifert_matrix.md)的记号。$K\subset S^3$ 是定向结，$V$ 为亏格 $g$ 的 Seifert 矩阵，$\Delta(t)=\det(tV-V^{\mathsf T})$ 且 $\Delta(1)=1$。第 $n$ 重循环分支覆盖的一阶同调具有整数呈示

$$
H_1(\Sigma_n(K);\mathbb Z)
\cong\operatorname{coker}_{\mathbb Z[t]/(t^n-1)}(tV-V^{\mathsf T}).
$$

这里由于 $t^n=1$，$t$ 已自动可逆，所以无需另写 Laurent 变量。取素数 $p$，由整数呈示张量到 $\mathbb F_p$ 的右正合性以及同调的万有系数定理（$H_0=\mathbb Z$ 无挠），得到

$$
H_1(\Sigma_n(K);\mathbb F_p)\cong
\operatorname{coker}_{\mathbb F_p[t]/(t^n-1)}
(t\overline V-\overline V^{\mathsf T}).
\tag{38.1}
$$

上划线表示模 $p$ 化。这一步一般不是把整数同调变成“有限群的阶”来求余数，而是实际计算模 $p$ 的线性空间维数。

## 38.2 素数幂覆盖的有限同调阶与 $p$ 互素

若 $n=p^k$（$k\ge1$），在特征 $p$ 的域中，由 Frobenius 恒等式

$$
t^{p^k}-1=(t-1)^{p^k}.
$$

因此 $\mathbb F_p[t]/(t^n-1)$ 是一个局部 Artin 环，元素可逆当且仅当其在 $t=1$ 的值非零：若 $f(1)\ne0$，写 $f=f(1)+(t-1)g$，幂零部分 $(t-1)g$ 的有限几何级数给逆；若 $f(1)=0$，它本身幂零，不可能可逆。

由于 $\det(t\overline V-\overline V^{\mathsf T})$ 在 $t=1$ 取一，所以在此商环内是单位。伴随矩阵公式给出矩阵的可逆性，(38.1) 的余核为零。因此

$$
\boxed{H_1(\Sigma_{p^k}(K);\mathbb F_p)=0.}
\tag{38.2}
$$

整数一阶同调是有限生成交换群。若它有自由部分，该部分模 $p$ 后不会消失；若有阶为 $p^e$ 的非平凡循环因子，其模 $p$ 商也非零。所以 (38.2) 同时证明 $H_1(\Sigma_{p^k}(K);\mathbb Z)$ 有限且阶与 $p$ 互素。对闭定向三维流形再用 $\mathbb F_p$ 上的 Poincaré 对偶，二次同调也为零，零次与三次各为一维，故 $\Sigma_{p^k}(K)$ 是模 $p$ 同调三球面。这个结论不要求 $\Delta(t)$ 在任意别的单位根处都非零，也不表示整数同调必为零。

## 38.3 任意层数的精确模 $p$ 维数

写 $n=p^k m$，其中 $k\ge0$、$(p,m)=1$。在 $\mathbb F_p[t]$ 中

$$
t^n-1=(t^m-1)^{p^k}.
$$

由于 $t^m-1$ 的导数 $m t^{m-1}$ 与其互素，它分解为互异首一不可约多项式的乘积，记这些因子为 $f_1,\ldots,f_s$。中国剩余定理给

$$
\mathbb F_p[t]/(t^n-1)
\cong\bigoplus_{j=1}^s\mathbb F_p[t]/(f_j^{p^k}).
$$

在多项式 PID $\mathbb F_p[t]$ 上对 $P(t)=t\overline V-\overline V^{\mathsf T}$ 作 Smith 标准形，非零对角项记为 $d_i(t)$（$i=1,\ldots,2g$）。它们都非零，因为 $\det P(1)=1$，行列式不恒为零。对每个 $f_j$ 令 $e_{ij}$ 为 $f_j$ 在 $d_i$ 中的次数。整套 Smith 变换在取商后仍为可逆矩阵，故可逐个标量循环因子计算：

$$
\operatorname{coker}_{\mathbb F_p[t]/(f_j^{p^k})}(d_i)
\cong \mathbb F_p[t]/(f_j^{\min(e_{ij},p^k)}).
$$

这是因为不含 $f_j$ 的因子在该局部环中为单位，余核仅剩幂次理想之和。其 $\mathbb F_p$ 维数为 $\deg(f_j)\min(e_{ij},p^k)$（指数零表示零空间）。所以

$$
\boxed{
\dim_{\mathbb F_p}H_1(\Sigma_n(K);\mathbb F_p)
=\sum_{j=1}^s\deg(f_j)\sum_{i=1}^{2g}\min(e_{ij},p^k).
}
\tag{38.3}
$$

当 $p\nmid n$ 时，$k=0$，每个正指数只计一份；这就是没有重根的有限域分解。若 $p\mid n$，重根的幂次会留下更多的信息。仅知道 $\Delta(t)$ 的因子重数等于 $\sum_i e_{ij}$，不一定足以确定每个被截断的和，因此不能从行列式的重数直接推出任意层数的模 $p$ 维数。

如果只问该维数是否为零，条件反而简单：它非零当且仅当 $\overline\Delta(t)$ 与 $t^m-1$ 有非平凡公因子。若事先知道整数同调有限，这又等价于其群阶可被 $p$ 整除；若有自由部分，则模 $p$ 正维还会记录自由秩，不能单靠它断言挠群的阶或指数。

## 38.4 一个矩阵，两种特征下的重根行为

取前章的例子

$$
V=\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad
P(t)=\begin{pmatrix}t-1&-1\\t&t-1\end{pmatrix},
\qquad \Delta(t)=t^2-t+1.
$$

因为矩阵中有单位 $-1$，在任何 $\mathbb F_p[t]$ 上 Smith 形的一项为一，另一项为 $\overline\Delta$。

- 当 $p=2$，$\overline\Delta=t^2+t+1$ 不可约，根为三次非平凡单位根。若 $n=2^km$ 且 $m$ 为奇数，则当 $3\mid m$ 时唯一相关因子次数二、指数一，故模二维数为二；否则为零。
- 当 $p=3$，$\overline\Delta=(t+1)^2$。令 $n=3^km$ 且 $3\nmid m$，若 $m$ 为偶数，相关因子 $t+1$ 的指数为二，因此模三维数为 $\min(2,3^k)$。若 $m$ 为奇数，$-1$ 不满足 $t^m=1$，所以维数为零。

这说明当层数含有特征素数时，不能只看单位根是否出现：同一个模三根既可能贡献一维，也可能贡献二维。对于纯素数幂层数，仍然与 38.2 的零结论相合。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 证明在 $\mathbb F_p[t]/((t-1)^{p^k})$ 中，一个常数项（以 $t-1$ 为变量）非零的元素一定可逆，写出实际逆元的有限几何级数。解释为何这适用于 Seifert 呈示矩阵的行列式。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 对 38.4 的 Seifert 矩阵，计算 $n=3,4,6,9,12$ 的模二一阶同调维数。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 对同一矩阵计算 $n=2,6,8,9,18$ 的模三一阶同调维数。说明 $n=2$ 与 $n=6$ 虽然具有相同的与三互素的部分，为什么结果不同。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 取 $V=\begin{pmatrix}1&0\\1&-1\end{pmatrix}$。计算模五 Alexander 多项式的分解，并求 $n=2,4,5,10$ 时的模五一阶同调维数。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 两个多项式矩阵的 Smith 对角项在某个不可约二次因子 $f$ 处的指数列表分别为 $(2,2)$ 与 $(0,4)$。若 $f$ 出现在 $t^m-1$ 中，且 $p=3$，分别求第 $n=m$ 及 $n=3m$ 时来自该因子的维数贡献。由此说明行列式重数一样为什么仍不够。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
