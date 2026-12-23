# 第十七章　三台仪表各读一次，为什么一起估反而更准

三台已经去掉标称值的仪表，各给一个带噪读数。若分别估真实偏差，直接报告这三个读数是自然的做法，每一个都无偏。但若评价的是三台仪表的平方误差之和，事情就不同了：将整组读数按一个依赖总幅度的比例缩向零，可以对每一组真实偏差都降低总平均误差。这里并不假定真实偏差集中在零附近。本章从高斯分部积分算出改进的确切大小，并解释为什么决定成败的是同时估计了多少个坐标。

## 17.1 固定参数上的频率学风险

设 $X\sim N_d(\theta,\sigma^2I_d)$，其中 $\sigma>0$ 已知、$\theta\in\mathbb R^d$ 是固定未知向量。记估计量 $\delta(X)$ 的平方误差风险为
$$
R(\theta,\delta)=\mathbb E_\theta\|\delta(X)-\theta\|^2.
$$
直接报告 $X$ 的风险恒为 $d\sigma^2$。在[第五章](05_hierarchical_normal_partial_pooling.md)的层级模型里，平均风险可以依照组间先验再平均；本章先不这样做，而是对每一份固定的 $\theta$ 分别比较。要让收缩方向的偏差被方差下降补偿，需要计算一个与噪声有关的交叉项，不能只看拟合变小多少。

## 17.2 分部积分把未知均值从交叉项里拿掉

记高斯密度为 $\varphi_\theta$，有 $\partial_i\varphi_\theta(x)=-(x_i-\theta_i)\varphi_\theta(x)/\sigma^2$。对平滑且增长控制到可分部积分的向量场 $g$，
$$
\mathbb E_\theta[(X-\theta)^\top g(X)]
=\sigma^2\mathbb E_\theta[\operatorname{div}g(X)].
$$
例如 $g$ 及其一阶导数至多多项式增长时，高斯尾使无穷远的边界项消失。将 $\delta(X)=X+g(X)$ 代入平方损失，得到
$$
R(\theta,\delta)=d\sigma^2+\mathbb E_\theta\!\left[\|g(X)\|^2+2\sigma^2\operatorname{div}g(X)\right].
$$
更重要的是，该恒等式也能用于本章那个只在原点有奇点的收缩场；原点边界要另行核对，不能直接用平滑版本套过去。

**定理 17.1（径向收缩的风险）。** 当 $d\ge3$，设
$$
\delta_a(X)=X-\frac{aX}{\|X\|^2}\quad(X\ne0),\qquad \delta_a(0)=0.
$$
对任意实常数 $a$，
$$
R(\theta,\delta_a)=d\sigma^2+
\bigl[a^2-2a\sigma^2(d-2)\bigr]\mathbb E_\theta\|X\|^{-2}.
$$
取 $a=(d-2)\sigma^2$ 得到 James–Stein 规则；它对每个固定 $\theta$ 都严格优于直接报告 $X$ 的总风险，并在这个常数 $a$ 的族中最优。

**证明。** 在环域 $\epsilon<\|x\|<M$ 上分部积分。若 $g(x)=-ax/\|x\|^2$，则内球面的法向场绝对值至多 $|a|/\epsilon$，密度有界，球面面积为 $O(\epsilon^{d-1})$，故内边界项为 $O(\epsilon^{d-2})$，趋于零。外球面的项由高斯尾控制。由于 $d>2$，$\|x\|^{-2}$ 在原点邻域的径向积分 $\int_0^1 r^{d-3}dr$ 有限，故平方项和导数项都可积。直接求导给
$$
\|g(x)\|^2=a^2/\|x\|^2,\qquad
\operatorname{div}g(x)=-a(d-2)/\|x\|^2.
$$
代入风险恒等式即得。期望因子严格为正，方括号是 $a$ 的二次函数，最小于 $a=(d-2)\sigma^2$，最小值严格小于零。$\square$

$\theta=0$ 时，$\|X\|^2/\sigma^2\sim\chi_d^2$，其倒数期望为 $1/(d-2)$，所以最优规则的总风险是 $2\sigma^2$，而不是 $d\sigma^2$。方向也不必固定为真正的原点：对事先确定的中心 $b$，将 $X,\theta$ 同时平移 $-b$ 就得到向 $b$ 收缩的同样结论。若从同一批数据里任意选一个中心，则不能原样使用这个平移论证。原始风险比较见 [James 与 Stein 的论文](https://www.stat.yale.edu/~hz68/619/Stein-1961.pdf)。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 取 $d=5,\sigma^2=2$，观察 $x=(3,0,0,0,0)$。求 James–Stein 估计，并在 $\theta=0$ 时比较它与直接估计的总风险。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在 $d\ge3$ 时，求哪些 $a$ 使 $\delta_a$ 对每个 $\theta$ 都严格改进直接估计。区间端点和区间外分别怎样？

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 在 $d=2$ 时，只要 $a\ne0$，证明上述未截断的径向规则有无穷平方误差风险。说明问题并不只是把公式里的 $d-2$ 换成零。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 对固定中心 $b\in\mathbb R^d$ 写出向 $b$ 收缩的 James–Stein 规则。若真实 $\theta=b$，总风险是多少？

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 对一元正态 $X\sim N(\theta,\sigma^2)$，用分部积分直接求 $\mathbb E[(X-\theta)X^2]$，再把 $X$ 写成 $\theta+\varepsilon$ 核对。这个多项式验算中会遇到原点奇点吗？

</div>

[查看本章题解](SOLUTIONS.md#第十七章)
