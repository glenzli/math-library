# 第三十七章　向量值 Rademacher 矩与二点超收缩

对于 Banach 空间中的向量值随机符号和，一般不能像实标量情形那样直接展开高次矩，也不具有 Hilbert 空间的内积结构。本章首先证明二点概率空间上的超收缩不等式，再通过混合范数估计将其推广至有限符号立方体，最后利用正平均算子导出不同阶范数矩之间的双侧估计。

## 37.1 随机符号扰动算子与二点超收缩

在均匀概率空间 $\Xi_N=\{-1,1\}^N$ 中，固定 $0\le\rho\le1$。给定 $x$，独立选 $y_i=x_i$ 的概率为 $(1+\rho)/2$、$y_i=-x_i$ 的概率为 $(1-\rho)/2$。令 $T_\rho f(x)$ 为上述条件分布下 $f(y)$ 的期望。对于 $N=1$，$f(x)=a+bx$ 在该算子下的像为 $a+\rho bx$。在一般的立方体上，令 $w_J(x)=\prod_{j\in J}x_j$，独立性给
$$
 T_\rho w_J=\rho^{|J|}w_J.
 \tag{37.1}
$$
这里的 $T_\rho$ 是一个以非负系数作条件平均的线性算子；下文同时利用其对 Walsh 字符的次数缩放性质及正性。

**引理 37.1（二点超收缩）。** 对实标量函数 $f$，整数 $m\ge1$，当 $0\le\rho\le(2m-1)^{-1/2}$ 时，
$$
 \|T_\rho f\|_{L^{2m}(\Xi_1)}\le\|f\|_{L^2(\Xi_1)}.
 \tag{37.2}
$$
若要对二点空间上的所有 $f$ 都成立，这个 $\rho$ 的上限不能增大。

**证明。** 对 $f=a+bx$，左端范数的 $2m$ 次幂展开为 $\sum_{j=0}^m\binom{2m}{2j}\rho^{2j}a^{2m-2j}b^{2j}$。而
$$
 \frac{\binom{2m}{2j}}{\binom mj}
   =\prod_{k=0}^{j-1}\frac{2m-2k-1}{2j-2k-1}
   \le(2m-1)^j.
$$
所以左侧逐项不超过 $(a^2+b^2)^m$，即右端范数的 $2m$ 次幂。若取 $f=1+bx$ 并令 $b\to0$，两侧 $2m$ 次方的二次项系数分别是 $m(2m-1)\rho^2$ 与 $m$。当 $\rho$ 超过给定上限时，足够小的非零 $b$ 将违反该不等式。$\square$

## 37.2 超收缩不等式的张量化

**定理 37.2（有限立方体上的偶阶估计）。** 在任意 $\Xi_N$，若 $m\ge1$ 为整数、$0\le\rho\le(2m-1)^{-1/2}$，则对实标量函数
$$
 \|T_\rho f\|_{2m}\le\|f\|_2.
 \tag{37.3}
$$

**证明。** 写 $q=2m$。考察符号变量分为两个坐标块 $x,y$ 的情形：各块的算子分别记为 $T_x,T_y$，总算子是 $T_xT_y$。先对每个固定 $y$ 使用 $T_x$ 的估计，再应用混合范数的比较不等式：
$$
 \|T_xT_y f\|_{L^q_{x,y}}
 \le\|T_y f\|_{L^q_y(L^2_x)}
 \le\|T_y f\|_{L^2_x(L^q_y)}
 \le\|f\|_{L^2_{x,y}}.
$$
中间的不等式是把 $\|\mathbb E_x|H(x,\cdot)|^2\|_{L^{q/2}_y}$ 应用相应空间的三角不等式估计，再取平方根。最后对固定 $x$ 使用 $T_y$ 的估计。由二点不等式开始逐坐标块归纳，即得任意有限立方体上的估计，常数与维数无关。$\square$

相关证明方法见 [Bonami 关于 Fourier 系数的论文](https://www.numdam.org/articles/10.5802/aif.357/)。本章只使用从 $2$ 到偶数次指数的超收缩不等式，不涉及一般两指数的参数范围。

## 37.3 Banach 值 Rademacher 和的矩比较

在实 Banach 空间 $X$ 中任取有限向量列 $x_1,\ldots,x_N$，令 $S(\varepsilon)=\sum_j\varepsilon_jx_j$，记
$$
 \mathcal M_p(S)=\bigl(\mathbb E\|S(\varepsilon)\|_X^p\bigr)^{1/p}.
$$
由三角不等式，Banach 值平均满足 $\|T_\rho S(\varepsilon)\|_X\le T_\rho(\|S\|_X)(\varepsilon)$。对任意正整数 $m$，取 $\rho=(2m-1)^{-1/2}>0$。由 $T_\rho S=\rho S$ 及 (37.3) 对实标量函数 $\|S\|_X$ 的估计，得 $\rho\mathcal M_{2m}(S)\le\mathcal M_2(S)$，即
$$
 \mathcal M_{2m}(S)\le\sqrt{2m-1}\,\mathcal M_2(S).
 \tag{37.4}
$$
对一般 $p\ge2$ 用相邻的较大偶数阶即可。对 $1\le p<2$，令 $\theta=p/(4-p)$，由标量 Hölder 插值和 $m=2$ 的 (37.4)（若 $\mathcal M_2=0$ 则各矩都为零）有
$$
 \mathcal M_2\le\mathcal M_p^\theta\mathcal M_4^{1-\theta},
 \qquad
 \mathcal M_p\ge3^{-(2-p)/p}\mathcal M_2.
 \tag{37.5}
$$
对 $1\le p<2$，另一方向 $\mathcal M_p\le\mathcal M_2$ 来自概率测度上的范数单调性。结合 (37.4)、(37.5)，对任意固定 $1\le p,q<\infty$，归一化范数矩 $\mathcal M_p(S),\mathcal M_q(S)$ 之间存在仅依赖指数的正有限双侧比较常数。此为向量值 Kahane–Khintchine 不等式的一个版本，本章未讨论小于一的指数或全部最优常数。与[第三十五章的标量结论](35_rademacher_sums_and_khintchine_geometry.md)不同，右端 $\mathcal M_2$ 是 Banach 范数下的随机和二阶范数矩，一般不能直接换成 $\bigl(\sum_j\|x_j\|_X^2\bigr)^{1/2}$。下一章以型与余型刻画这两类量之间的比较关系。

上述正平均算子估计同样适用于仅含同一次数 $k$ 的齐次 Walsh 向量值多项式：由 (37.1)，此时缩放因子为 $\rho^k$，所以 $2m$ 矩至多为 $(2m-1)^{k/2}$ 倍的二阶矩。一般非齐次 Banach 值 Walsh 多项式的各齐次部分具有不同的特征乘子，不能直接应用同一缩放因子。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1　二元符号立方体的次数乘子。** 在 $\Xi_2$ 上取 $f(x)=2+x_1-3x_2+5x_1x_2$。给出 $T_\rho f$，再计算其二阶矩，并解释为何两个一次项具有相同的特征乘子。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2　二点空间的六阶超收缩估计。** 对 $m=3$，展开 $\mathbb E|a+\rho b\varepsilon|^6$，用 $\rho=1/\sqrt5$ 证明 (37.2) 并指出展开式中系数取等的各项。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3　向量值随机和的一阶矩下界。** 对任意 Banach 值一阶 Rademacher 和，利用 $\mathcal M_4\le\sqrt3\,\mathcal M_2$ 与 Hölder 直接得到 $\mathcal M_1\ge\mathcal M_2/3$。说明该论证不依赖内积结构的原因。

</div>

<div data-mb-exercise="ch37-ex04">

**37.4　非齐次标量 Walsh 多项式的矩估计。** 若实标量 $f=\sum_{|J|\le k}c_Jw_J$，证明 $\|f\|_{2m}\le(2m-1)^{k/2}\|f\|_2$。提示：构造经 $T_\rho$ 映为 $f$ 的 Walsh 多项式，并利用标量 Walsh 字符的正交性。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5　随机和恒定范数的实例。** 在 $\ell^\infty(\Xi_N)$ 中令 $x_j$ 的 $\eta$ 分量等于 $\eta_j$。证明对每个符号向量 $\varepsilon$，$\|\sum_j\varepsilon_jx_j\|_\infty=N$。从而对任意 $1\le p<\infty$，$\mathcal M_p(S)=N$；但个体向量范数的平方和根 $\big(\sum_j\|x_j\|_\infty^2\big)^{1/2}$ 仅为 $\sqrt N$。

</div>

[本章习题解答](SOLUTIONS.md#第三十七章)
