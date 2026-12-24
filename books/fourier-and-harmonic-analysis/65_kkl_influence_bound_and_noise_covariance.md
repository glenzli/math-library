# 第六十五章　KKL 型影响度下界与噪声协方差

上一章的 Tribes 例子表明，在方差保持正值的情形下，每个坐标的影响度仍然可以降到 $\log n/n$ 的量级。如果函数的每个影响度都非常小，那么其较低频率的 Fourier 能量就必须受到限制；但为了维持方差，高频部分又需要消耗较多的总影响度。本章通过第62章的超收缩性将这两种限制结合，给出 Kahn–Kalai–Linial（KKL）定理的一种明确常数版本，并导出一个噪声协方差趋零的充分条件。

## 65.1 用超收缩性控制低频

继续设 $f:\Omega_n\to\{-1,1\}$，记 $\delta=\max_i I_i(f)$、$I=I(f)$。第62章已经证明噪声算子 $T_\rho$ 的对偶超收缩估计

$$
\|T_{1/\sqrt3}g\|_2\le\|g\|_{4/3}.
$$

代入 $g=D_i f$。由于 $|D_i f|$ 只取零或一，其 $L^{4/3}$ 范数平方为 $I_i(f)^{3/2}$。另一方面，Fourier 展开给出

$$
\|T_{1/\sqrt3}D_i f\|_2^2
=\sum_{S\ni i}3^{-|S|}|\widehat f(S)|^2
\le I_i(f)^{3/2}.
$$

对 $i$ 相加有

$$
\sum_{S\ne\varnothing}|S|3^{-|S|}|\widehat f(S)|^2
\le\sum_i I_i(f)^{3/2}\le\sqrt\delta\,I.
$$

对整数 $k\ge1$，在 $1\le |S|\le k$ 时，$|S|3^{-|S|}\ge3^{-k}$。故低频能量满足

$$
\sum_{1\le|S|\le k}|\widehat f(S)|^2\le
3^k\sum_i I_i(f)^{3/2}\le3^k\sqrt\delta\,I.
$$

对 $k=0$，左侧为空和，也满足同样不等式。高频部分则由总影响度公式直接控制：

$$
\sum_{|S|>k}|\widehat f(S)|^2
\le\frac{I}{k+1}.
$$

两部分相加得到对所有 $k\ge0$ 成立的估计

$$
\operatorname{Var}(f)\le I\left(3^k\sqrt\delta+\frac1{k+1}\right).
$$

若最大影响度小，选取中等次数的截断，就能迫使总影响度较大。

## 65.2 明确常数的 KKL 下界

对非恒定布尔函数，$\delta>0$：若全部影响度为零，则由 Fourier 公式所有非空子集的系数都为零，$f$ 恒定。先设 $\delta<1$，记 $L=\log(1/\delta)>0$，取

$$
k=\left\lfloor\frac{L}{4\log3}\right\rfloor.
$$

于是 $3^k\sqrt\delta\le e^{L/4-L/2}=e^{-L/4}$，且 $k+1>L/(4\log3)$，所以

$$
\operatorname{Var}(f)\le I\left(e^{-L/4}+\frac{4\log3}{L}\right).
$$

注意 $Le^{-L/4}\le4/e$，故令 $C_*=4/e+4\log3$，得到

$$
I\ge\frac{\operatorname{Var}(f)}{C_*}\log(1/\delta).
$$

这个结论在 $\delta=1$ 时右侧为零，仍然成立。接下来用 $I\le n\delta$ 提取一个最大的影响度。对 $n\ge2$，若 $\delta\ge n^{-1/2}$，因 $\log n\le\sqrt n$ 且 $\operatorname{Var}(f)\le1$，直接有 $\delta\ge\operatorname{Var}(f)\log n/n$。若 $0<\delta<n^{-1/2}$，则 $\log(1/\delta)>\tfrac12\log n$，使用上式得到

$$
n\delta\ge I\ge \frac{\operatorname{Var}(f)}{2C_*}\log n.
$$

统一两种情形，得

$$
\boxed{\max_i I_i(f)\ \ge\
\frac{\operatorname{Var}(f)\log n}{2C_*n}}
\qquad(n\ge2).
$$

恒定函数的方差为零，不等式也成立。这是 KKL 下界常用形式的一个明确常数证明，并不主张常数 $1/(2C_*)$ 最优。上一章的 Tribes 例子已经表明，当方差保持正值时，对维数 $n$ 的量级不能统一改善到严格超过 $(\log n)/n$。

## 65.3 固定噪声下的中心化协方差

对某个 $0\le\rho<1$，考虑与上一章相同的相关点对 $(x,y)$。稳定性包括均值带来的零频贡献，若均值不为零，不能把稳定性趋零作为失去相关性的标准。中心化协方差应写为

$$
\operatorname{Cov}_\rho(f)=\mathbb E[f(x)f(y)]-(\mathbb E f)^2
=\sum_{S\ne\varnothing}\rho^{|S|}|\widehat f(S)|^2.
$$

它非负且至多为方差。令 $A(f)=\sum_i I_i(f)^{3/2}$。对任意整数 $k\ge0$，应用 65.1 的较精细低频界以及 $\sum_S|\widehat f(S)|^2=1$，

$$
0\le\operatorname{Cov}_\rho(f)
\le 3^k A(f)+\rho^{k+1}.
$$

理由是低频的 $\rho^{|S|}\le1$，而高频 $|S|>k$ 时 $\rho^{|S|}\le\rho^{k+1}$。因此对于不同维数上的一列布尔函数 $f_n$，若 $A(f_n)\to0$，则对每个固定 $0\le\rho<1$ 有 $\operatorname{Cov}_\rho(f_n)\to0$：先令维数趋于无穷、保持 $k$ 固定，得到上极限不超过 $\rho^{k+1}$；再令 $k\to\infty$。在最大影响度趋零且总影响度一致有界时，也满足这一充分条件，因为 $A(f_n)\le\sqrt{\delta_n}I(f_n)$。

这是一份直接从二到四超收缩性得到的充分判据，不是所有噪声敏感序列的必要条件。通常可以进一步研究其他影响度幂次的条件，但本章只使用已经证明的超收缩估计，因此保留这里的 $3/2$ 指数，不把它替换成未经本章论证的更弱要求。

## 65.4 Tribes 的噪声敏感性

回顾 $k$ 个坐标一块、块数 $m=2^k$ 的 Tribes 函数，维数 $n=k2^k$。第64章已经计算

$$
I_i=2^{1-k}(1-2^{-k})^{m-1}\le2^{1-k}.
$$

所以

$$
A(f)=\sum_i I_i^{3/2}\le k2^k(2^{1-k})^{3/2}
=2^{3/2}k2^{-k/2}\longrightarrow0.
$$

故对每个固定的相关参数 $\rho<1$，其中心化协方差趋零。与此同时均值趋于 $1-2/e$，方差趋于 $4e^{-1}(1-e^{-1})$。所以稳定性不趋于零，而是趋于均值极限的平方 $(1-2/e)^2$；噪声敏感概率则趋于

$$
\frac{1-(1-2/e)^2}{2}=\frac2e(1-e^{-1}).
$$

该值等于极限方差的二分之一，对应两次独立取值具有相同的极限不同值概率。此例同时说明 KKL 下界的维数量级与固定噪声下相关性消失的现象，两者均可以由同一套 Fourier 估计理解。

## 65.5 习题

<div data-mb-exercise="ch65-ex01">

对 $D_i f$ 使用 $T_{1/\sqrt3}:L^{4/3}\to L^2$ 的范数估计，严格推导低频能量界与高频能量界。

</div>

<div data-mb-exercise="ch65-ex02">

从 65.1 的方差估计，选择整数 $k$ 并证明 $I\ge \operatorname{Var}(f)\log(1/\delta)/C_*$，然后推导 KKL 最大影响度形式。

</div>

<div data-mb-exercise="ch65-ex03">

设一列布尔函数的 $A(f_n)=\sum_iI_i(f_n)^{3/2}\to0$，证明固定 $\rho<1$ 时中心化噪声协方差趋零。解释为什么不能因此断言稳定性也趋零。

</div>

<div data-mb-exercise="ch65-ex04">

对 $m=2^k$ 的 Tribes 函数，计算 $A(f)$ 的显式上界；给出固定噪声下稳定性与敏感性的极限，并核对与均值极限的关系。

</div>

<div data-mb-exercise="ch65-ex05">

令 $f_n(x)=x_1\cdots x_n$。它的最大影响度与总影响度是什么？判断其是否满足 $A(f_n)\to0$，再计算固定 $\rho<1$ 的中心化噪声协方差，说明充分条件并非必要条件。

</div>

[本章习题解答](SOLUTIONS.md#第六十五章)
