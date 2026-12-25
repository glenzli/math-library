# 第二百四十二章　分拆数的精确对数渐近：给每个部分大小独立投一次几何分布，再用集中性找回单个系数

上一章已用分拆生成函数给出了平方根指数上界，但生成函数的数值是全部分拆数的加权和。要确定上界中的常数是否也能达到，需要把整个加权和的质量推到指定整数附近。每种部分的重数恰有一个几何级数，这使得我们可以定义独立的几何随机变量：随机分拆的总大小具有容易计算的均值与方差，进一步能用窄于总规模的波动将系数从生成函数中恢复出来。

## 242.1 一组独立几何重数给分拆总和一个概率分布

固定 $t>0$，对每个部分大小 $j\ge1$ 定义独立的非负整数变量 $X_j$，其分布为
$$
 \mathbb P(X_j=m)=(1-e^{-tj})e^{-tjm},\qquad m=0,1,2,\ldots.
$$
把 $X_j$ 个 $j$ 当作随机分拆中的部分，记总和 $N_t=\sum_{j\ge1}jX_j$。几何级数求导得到 $\mathbb EX_j=e^{-tj}/(1-e^{-tj})$，而
$$
 \sum_j j\mathbb EX_j\le\frac1{1-e^{-t}}\sum_j je^{-tj}<\infty.
$$
由非负随机和的单调收敛，总大小的期望有限，从而 $N_t$ 几乎必然有限；于是产生的确实是一个有限分拆。对任意一个固定分拆 $\lambda$，其具体重数序列出现的概率为
$$
 \prod_j(1-e^{-tj})e^{-t|\lambda|}
 =\frac{e^{-t|\lambda|}}{P(e^{-t})}.
$$
先固定所有非零重数，再逐次要求更多其余重数为零；这些事件递减，由概率的上连续性取极限；其归一化因子由前章的收敛乘积保证。所有总和为 $m$ 的分拆有 $p(m)$ 种，所以
$$
 \mathbb P(N_t=m)=\frac{p(m)e^{-tm}}{P(e^{-t})}.
 \tag{242.1}
$$
这解释了为什么生成函数的某个实值会自然成为一个概率归一化常数。

## 242.2 总大小均值的主要项来自一个积分

计算均值，
$$
 \mathbb E N_t=\sum_{j\ge1}\frac{j}{e^{tj}-1},
 \qquad
 t^2\mathbb EN_t=t\sum_{j\ge1}f(tj),\quad f(x)=\frac{x}{e^x-1}.
$$
定义 $f(0)=1$ 后函数连续，且在正轴上递减：导数分子为 $e^x-1-xe^x$，从零处值零开始严格递减。函数还可积（在无穷远按 $xe^{-x}$ 的量级衰减）。因为它非负递减，左、右矩形和夹住积分，
$$
 \int_0^\infty f(x)\,dx-t f(0)
 \le t\sum_{j\ge1}f(tj)\le\int_0^\infty f(x)\,dx.
$$
将 $1/(e^x-1)=\sum_{m\ge1}e^{-mx}$ 展开，利用非负项交换积分与求和，得
$$
 \int_0^\infty f(x)\,dx
 =\sum_{m\ge1}\int_0^\infty xe^{-mx}\,dx
 =\sum_{m\ge1}\frac1{m^2}=A .
$$
因此
$$
 \mathbb E N_t\sim A/t^2\qquad(t\downarrow0).
 \tag{242.2}
$$
这里的 $A$ 与[生成函数对数的主要项](241_partition_growth_and_generating_function_bounds.md)是同一个常数，并不是在方差近似中临时选出来的参数。

## 242.3 方差比均值的平方小一阶

几何变量的方差为 $e^{-tj}/(1-e^{-tj})^2$，由独立性，
$$
 \operatorname{Var}N_t
 =\sum_{j\ge1}\frac{j^2 e^{-tj}}{(1-e^{-tj})^2}
 =t^{-2}\sum_{j\ge1}h(tj),
 \qquad h(x)=\frac{x^2e^{-x}}{(1-e^{-x})^2}.
$$
将 $h$ 写成 $(x/(2\sinh(x/2)))^2$，定义 $h(0)=1$，可见它也是非负、连续、递减的可积函数：$y/\sinh y$ 的导数分子的 $\sinh y-y\cosh y$ 为负（其导数是 $-y\sinh y$，起始值为零）；无穷远处 $h$ 按 $x^2e^{-x}$ 的量级衰减。故 $t\sum_{j\ge1}h(tj)\le\int_0^\infty h(x)\,dx<\infty$，得到
$$
 \operatorname{Var}N_t=O(t^{-3}).
 \tag{242.3}
$$
上面的方差加法对无穷和也合法：先作有限截断，居中后的独立随机和的尾部平方期望等于相应方差之和；总方差级数有限意味着居中截断在 $L^2$ 收敛。截断的均值也收敛，且总大小几乎必然有限，故该 $L^2$ 极限正是 $N_t-\mathbb EN_t$。这给了所用的方差公式，而不必把无穷和当成有限和处理。

## 242.4 把质量放在 n 略偏左的区间，夹出精确指数

**定理。** 当 $n\to\infty$，整数分拆数满足
$$
 \log p(n)\sim 2\sqrt{An}=\pi\sqrt{\frac{2n}{3}},
 \qquad A=\sum_{m\ge1}m^{-2}=\pi^2/6.
 \tag{242.4}
$$
这是对数渐近，不直接给完整的分拆数乘法渐近公式。

**证明。** 上章式 (241.4) 已给上界。为证下界，固定 $0<\delta<1/3$，令
$$
 t_n=\sqrt{\frac{A}{(1-\delta)n}}.
$$
由式 (242.2)，$\mathbb E N_{t_n}\sim(1-\delta)n$；由式 (242.3)，方差为 $O(n^{3/2})$。因此对足够大的 $n$，均值距区间 $[(1-2\delta)n,n]$ 的两端分别至少 $\delta n/2$。Chebyshev 不等式给
$$
 \mathbb P((1-2\delta)n\le N_{t_n}\le n)=1-o(1).
$$
又因为 $p(k)\le p(n)$（$k\le n$ 时在分拆中添加 $n-k$ 个一给注入），用式 (242.1) 中的这些概率项可得
$$
 1-o(1)
 =\frac{\sum_{(1-2\delta)n\le k\le n}p(k)e^{-t_nk}}{P(e^{-t_n})}
 \le \frac{(n+1)p(n)e^{-t_n(1-2\delta)n}}{P(e^{-t_n})}.
$$
因此
$$
 \log p(n)\ge
 \log P(e^{-t_n})+t_n(1-2\delta)n-\log(n+1)+\log(1-o(1)).
$$
式 (241.5) 给 $\log P(e^{-t_n})\sim A/t_n$。除以 $\sqrt n$ 取下极限，
$$
 \liminf_{n\to\infty}\frac{\log p(n)}{\sqrt n}
 \ge\sqrt{A(1-\delta)}+(1-2\delta)\sqrt{\frac{A}{1-\delta}} .
$$
最后令固定参数 $\delta\downarrow0$，得到下极限至少 $2\sqrt A$，与前面的上界相合，证毕。

这里使用 Basel 求和的经典值 $A=\pi^2/6$。例如对 $[-\pi,\pi]$ 上的函数 $f(x)=x$，其正弦 Fourier 系数为 $2(-1)^{m+1}/m$，余弦与常数系数为零；应用通常的 Fourier Parseval 恒等式，$\pi^{-1}\int_{-\pi}^{\pi}x^2dx=4A=2\pi^2/3$，即得所用常数。

## 习题

<div data-mb-exercise="ch242-ex01">

令 $X$ 的分布为 $\mathbb P(X=m)=(1-r)r^m$（$0<r<1,m\ge0$）。由几何级数的求导严格导出均值与方差，再代入 $r=e^{-tj}$ 核对本章的 $X_j$ 两阶矩。

</div>

<div data-mb-exercise="ch242-ex02">

对递减函数 $f(x)=x/(e^x-1)$（$f(0)=1$），用每个长度为 $t$ 的小区间上的积分比较，推导
$$
 0\le A-t\sum_{j\ge1}f(tj)\le t .
$$
说明它对式 (242.2) 所给的不只是一个极限。

</div>

<div data-mb-exercise="ch242-ex03">

证明 $h(x)=x^2e^{-x}/(1-e^{-x})^2$ 在 $x>0$ 时至多一，并在 $x\ge1$ 时不超过常数乘 $x^2e^{-x}$。核对其积分收敛，这两条界分别控制了积分的哪一端？

</div>

<div data-mb-exercise="ch242-ex04">

在 242.4 中固定 $\delta=1/4$，算 $t_n$、均值的主项及概率趋于一的大小区间。再写出这个固定 $\delta$ 给 $\log p(n)/\sqrt n$ 的下极限常数。

</div>

<div data-mb-exercise="ch242-ex05">

设两个正数列分别是 $u_n=e^{C\sqrt n}$、$v_n=e^{C\sqrt n}/n$（$C>0$）。证明二者对数都渐近于 $C\sqrt n$，却有 $v_n/u_n\to0$。这一点为什么说明定理 (242.4) 不是 $p(n)$ 的完整乘法渐近结果？

</div>
