# 第三十三章　有限矩代数上可以反解，为何 Hilbert 矩阵的误差却按指数放大

本章继续研究 $[0,1]$ 上的矩问题，但把未知对象限制为平方可积的密度函数（允许带符号）。单项式在多项式空间组成一组基，却不是正交基；由它们产生的矩阵虽然可逆，却会在次数增高时变得很不稳定。我们用移位 Legendre 多项式同时找出显式反演、矩阵条件数的指数率以及有先验正则性时的截断误差。

## 33.1 矩与正交多项式系数的关系

设 $f\in L^2([0,1])$ 为实函数，观测矩 $m_j=\int_0^1 x^jf(x)dx$。在此正交体系记作

$$
 \begin{aligned}
 R_n(x)&=\frac1{n!}\frac{d^n}{dx^n} \big(x^n(x-1)^n\big),\\
 p_n(x)&=\sqrt{2n+1}\ R_n(x),\qquad n=0,1,\ldots .
 \end{aligned}
 \tag{33.1}
$$

$n$ 次多项式 $R_n$ 的最高项系数为 $\binom{2n}{n}$。由于 $x^n(x-1)^n$ 在两个端点都有 $n$ 重零点，分部积分 $n$ 次（没有边界项），可知 $R_n$ 与次数小于 $n$ 的一切多项式正交。特别有
$$
 \begin{aligned}
 \int_0^1 R_n(x)x^n dx&=\int_0^1 x^n(1-x)^n dx
      =\frac{n!^2}{(2n+1)!},\\
 \int_0^1 R_n(x)^2 dx&=\binom{2n}{n}\int_0^1R_n(x)x^n dx
      =\frac1{2n+1}.
 \end{aligned}
$$
Beta 积分的整数式可由重复分部积分推出。因此 $p_n$ 正交归一；多项式稠密于 $L^2([0,1])$，故它们组成正交归一基。这是通常 Legendre 多项式在移位后的一种归一化。

**命题 33.1（显式矩系数）。** 写 $p_n(x)=\sum_{j=0}^n c_{nj}x^j$，有
$$
 c_{nj}=(-1)^{n-j}\sqrt{2n+1}\binom nj\binom{n+j}j,
 \qquad
 a_n:=\langle f,p_n\rangle=\sum_{j=0}^n c_{nj}m_j.
 \tag{33.2}
$$

**证明。** 将 $(x-1)^n$ 按二项式展开，乘 $x^n$ 再求 $n$ 阶导数，$x^{n+j}$ 的系数乘 $(n+j)!/(n!j!)=\binom{n+j}j$，即得 (33.2)。用线性积分得到第二式。证毕。

从前 $N+1$ 个精确矩，可以求出 $f$ 在次数不超过 $N$ 的多项式空间中的正交投影 $\sum_{n=0}^N a_n p_n$，但还不能唯一得到整个 $L^2$ 函数。反例是 $f$ 与 $f+p_{N+1}$ 具有完全相同的这些矩。

## 33.2 Hilbert 矩阵的指数条件数

令 $H_N=(1/(i+j+1))_{0\le i,j\le N}$，即单项式基的 Gram 矩阵。任何非零向量 $v$ 对应非零多项式 $q_v=\sum v_i x^i$，且 $v^{\mathsf T}H_Nv=\int q_v^2>0$，故 $H_N$ 严格正定。记下三角矩阵 $C_N=(c_{nj})_{0\le n,j\le N}$（$j>n$ 时补零），正交归一性恰为 $C_NH_NC_N^{\mathsf T}=I$。因下三角对角元非零，

$$
 H_N^{-1}=C_N^{\mathsf T}C_N .
 \tag{33.3}
$$

为估计系数和，置 $\varrho=(1+\sqrt2)^2=3+2\sqrt2$。

**引理 33.2（移位 Legendre 系数的指数和）。** 对任意 $n\ge0$，
$$
 \frac{\sqrt{2n+1}}{n+1}\varrho^n
 \le \sum_{j=0}^n |c_{nj}|
 \le \sqrt{2n+1}\varrho^n .
 \tag{33.4}
$$

**证明。** (33.2) 中的符号为 $(-1)^{n-j}$，故行的绝对值之和为 $\sqrt{2n+1}(-1)^nR_n(-1)$。另一方面由 (33.1) 的 Leibniz 公式，原多项式还可写为
$$
 R_n(x)=\sum_{j=0}^n\binom nj^2 x^j(x-1)^{n-j}.
$$
取 $x=-1$ 后变成 $(-1)^n\sum_{j=0}^n\binom nj^2 2^{n-j}=(-1)^n\sum_{j=0}^n(\binom nj\,(\sqrt2)^j)^2$。令 $v_j=\binom nj(\sqrt2)^j\ge0$，则 $\sum_jv_j=(1+\sqrt2)^n$，而 Cauchy 不等式与非负性给
$(\sum v_j)^2/(n+1)\le\sum v_j^2\le(\sum v_j)^2$。代回即得。证毕。

**定理 33.3（Hilbert 矩阵的精确指数率）。** 以欧氏算子范数定义条件数 $\kappa_2(H_N)=\|H_N\|_2\|H_N^{-1}\|_2$，有
$$
 \lim_{N\to\infty}\frac{\log\kappa_2(H_N)}N
 =2\log\varrho=4\log(1+\sqrt2).
 \tag{33.5}
$$

**证明。** 由 (33.3)，$\|H_N^{-1}\|_2=\|C_N\|_2^2$。记 $c_n$ 为第 $n$ 行。矩阵的算子范数至少为任一行的二范数，而平方至多为 Frobenius 范数平方 $\sum_{n=0}^N\|c_n\|_2^2$。用行的维数及 (33.4) 得
$$
 \begin{aligned}
 \|H_N^{-1}\|_2&\ge\|c_N\|_2^2
 \ge\frac{(2N+1)\varrho^{2N}}{(N+1)^3},\\
 \|H_N^{-1}\|_2&\le\sum_{n=0}^N
             \left(\sum_{j=0}^n |c_{nj}|\right)^2
 \le (N+1)(2N+1)\varrho^{2N}.
 \end{aligned}
$$

两边取对数除以 $N$，多项式因子不贡献极限。另一方面 $1\le\|H_N\|_2\le\operatorname{tr} H_N\le N+1$，左边由第一对角元为一所得，右边用正定。所以这个范数的对数除以 $N$ 趋零，合成 (33.5)。证毕。

此处计算的是指数增长率，不是说实际条件数恰等于 $\varrho^{2N}$。天然的单项式 Gram 矩阵在次数增加时表现出指数病态；即便改用正交基表示未知量，原始观测矩到正交系数的变换仍然带有大系数。

## 33.3 带噪矩怎样合理截断

假设已知至第 $N$ 阶的矩带有确定性绝对误差 $|\widetilde m_j-m_j|\le\delta$。用 (33.2) 求 $\tilde a_n$，定义
$\tilde f_N=\sum_{n=0}^N\tilde a_n p_n$。假设事先知道未知 $f$ 满足加权正交系数条件

$$
 \sum_{n\ge0}(1+n)^{2s}|a_n|^2\le R^2,\qquad s>0,\ R>0 .
 \tag{33.6}
$$

这是一种具体的正则性先验；这里不把它不经证明地等同于某个通常的边界 Sobolev 范数。

**命题 33.4（误差分解及对数型上界）。** 对上述误差模型，
$$
 \|f-\tilde f_N\|_2
 \le \frac{R}{(N+2)^s}
    +\delta\sqrt{(N+1)(2N+1)}\,\varrho^N.
 \tag{33.7}
$$
在 $\delta/R\downarrow0$ 时，若可选择观测次数并取
$N=\lfloor\log(R/\delta)/(2\log\varrho)\rfloor$，则
$\|f-\tilde f_N\|_2=O_s(R(\log(R/\delta))^{-s})$。

**证明。** 由 (33.2) 与 (33.4)，$|\tilde a_n-a_n|\le\delta\sqrt{2n+1}\,\varrho^n$。投影内的误差平方等于这些系数误差平方和，故范数至多为 (33.7) 第二项。正交投影尾部的平方和 $\sum_{n>N}|a_n|^2$ 由 (33.6) 至多 $R^2/(N+2)^{2s}$；取平方根及三角不等式给总误差。取所给 $N$ 时 $\varrho^N\le(R/\delta)^{1/2}$；第二项至多常数倍 $R(\delta/R)^{1/2}(1+\log(R/\delta))$，比 $R(\log(R/\delta))^{-s}$ 小。第一项恰为相应的对数阶上界。证毕。

这表明在该先验下，可通过缓慢增加拟合次数来抑制矩误差的累积。当无正则性界或观测阶数不足时不能直接使用这一收敛率，也没有在本章证明这个上界是整个观测模型的最优极小极大率。

**例题 33.5（第零与第一系数的误差方向）。** $p_0=1$、$p_1=\sqrt3(2x-1)$。从观测矩得到 $\tilde a_0=\tilde m_0$、$\tilde a_1=\sqrt3(2\tilde m_1-\tilde m_0)$。若 $\tilde m_1-m_1=\delta$、$\tilde m_0-m_0=-\delta$，则第一系数的误差恰为 $3\sqrt3\,\delta$。高阶时 (33.4) 的符号交错让同样的现象按指数增强，而不仅是简单相加的线性误差。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 求 $p_2(x)$ 的明确式以及 $a_2$ 关于 $m_0,m_1,m_2$ 的表达式。直接验证 $p_2$ 与 $p_0,p_1$ 的正交性。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 对 $H_1=\left(\begin{smallmatrix}1&1/2\\1/2&1/3\end{smallmatrix}\right)$，用 (33.3) 计算逆矩阵；再直接相乘检查。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 证明在 $|\tilde m_j-m_j|\le\delta$ 的确定性误差约束下，对固定系数 $a_n$ 的误差绝对值最大恰为 $\delta\sum_{j=0}^n|c_{nj}|$。说明为何这结论仅针对这一误差约束（没有对扰动后矩的可行性另加限制）。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 对最高项系数为一的任意 $N$ 次实多项式 $q$，求其最小 $L^2$ 范数平方并给出取等式的多项式。用此证明 $\lambda_{\min}(H_N)\le[(2N+1)\binom{2N}{N}^2]^{-1}$。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 假定只知道精确矩 $m_0,\ldots,m_N$，未知函数满足 (33.6)。构造两个满足先验且观测相同的函数，证明任何从这些观测产生的估计量，其最坏误差至少为 $R/(N+2)^s$。将结果和 (33.7) 在 $\delta=0$ 时比较。

</div>
