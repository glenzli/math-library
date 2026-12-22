# 第十二章　把回拉系数放在离一只有一格的地方

若系数固定等于一，扰动便一直积下来；若系数固定低于一，足够久之后，早期影响会被衰减。实践中却可能只有一段不算长的记录，而每步回拉实在太弱，看起来和没有回拉几乎一样。为了模拟这种边界情形，本章让系数和样本数一起变化，把偏离一的距离设为 $c/n$。一步虽小，合起 $n$ 步却能产生可见的偏移。我们将从离散递推直接得到那条连续曲线，再计算它怎样改变单位根回归的极限。

## 12.1 用 Brownian 增量把离散递推放到单位时间

固定 $c\in\mathbb R,\ \sigma>0$。第 $n$ 行为
$$
Y_{n,k}=(1+c/n)Y_{n,k-1}+\varepsilon_{n,k},\qquad Y_{n,0}=0,\quad
\varepsilon_{n,k}\overset{\mathrm{iid}}{\sim}N(0,\sigma^2),\qquad 1\le k\le n.
$$
只规定各行的分布，不要求各行之间独立。和[上一章](11_unit_root_and_nonstandard_ols.md)一样，以标准布朗运动 $B$ 的分割增量来生成每一行。记
$$
X_n(t)=\frac{Y_{n,\lfloor nt\rfloor}}{\sigma\sqrt n},\qquad
J_c(t)=B(t)+c\int_0^t e^{c(t-s)}B(s)\,ds .
$$

**定理 12.1（局部单位根的路径尺度）。** 用同一 $B$ 表示每一行的创新，可以使 $X_n\to J_c$ 在 $[0,1]$ 上一致成立、几乎必然。$J_c$ 等价地由 $J_c(t)=B(t)+c\int_0^t J_c(s)\,ds$ 唯一确定。

**证明。** 代入给出的 $J_c$，交换有限区间上的普通积分，可验证它满足所写的线性积分方程；唯一性由 Gronwall 不等式。用 $\varepsilon_{n,k}/(\sigma\sqrt n)=B(k/n)-B((k-1)/n)$，将递推求和得到
$$
X_n(t)=B(\lfloor nt\rfloor/n)+c\int_0^{\lfloor nt\rfloor/n}X_n(s)\,ds.
$$
对任一连续的 $B$ 路径，$|X_n(t)|\le\|B\|_\infty+|c|\int_0^t|X_n(s)|\,ds$，由 Gronwall 得 $X_n$ 的一致上界 $\|B\|_\infty e^{|c|}$。两条积分方程相减：布朗项的误差不超过连续模 $\omega_B(1/n)$，把最后的不足一步补齐的代价不超过 $|c|\|X_n\|_\infty/n$。其余被积项为两个过程之差，再用 Gronwall 得到
$$
\|X_n-J_c\|_\infty\le e^{|c|}\bigl(\omega_B(1/n)+|c|\|X_n\|_\infty/n\bigr)\longrightarrow0 .
$$
布朗路径几乎必然连续，故结论成立。 $\square$

$J_c$ 也可写成 $\int_0^t e^{c(t-s)}\,dB(s)$：对确定的光滑指数核在有限网格上作分部求和，连续路径使普通积分项收敛到定义式。独立布朗增量平方可积，给出
$$
\operatorname{Cov}(J_c(s),J_c(t))
=e^{c(t-s)}\int_0^s e^{2c(s-r)}\,dr,\qquad 0\le s\le t.
$$
这里 $c<0$ 时是从零起步的均值回归过程，而非事先已进入平稳状态的过程。$c=0$ 则还原 $B$。

## 12.2 终值平方、增量平方与轨迹能量

就这一行计算无截距 OLS $\widehat\rho_n$ 和 $D_n=\sum_kY_{n,k-1}^2$，用上一章的定义拟合残差方差。

**定理 12.2（局部备择下的回归极限）。** 令 $I_c=\int_0^1J_c(s)^2ds$，则 $I_c>0$ 几乎必然，且
$$
n(\widehat\rho_n-1)\Rightarrow \frac{J_c(1)^2-1}{2I_c},\qquad
n(\widehat\rho_n-(1+c/n))\Rightarrow \frac{J_c(1)^2-1-2cI_c}{2I_c}.
$$
残差方差趋于 $\sigma^2$；检验 $\rho=1$ 的 $t$ 统计量趋于 $(J_c(1)^2-1)/(2\sqrt{I_c})$。

**证明。** 路径极限给终值 $Y_{n,n}/(\sigma\sqrt n)\to J_c(1)$，并给 $D_n/(\sigma^2n^2)=\int_0^1 X_n(s)^2ds\to I_c$。若 $I_c=0$，连续性和积分方程迫使 $J_c$ 与 $B$ 都恒零，这是零概率事件。对增量平方，以 $X$ 表示标准化变量。$\Delta X_{n,k}=\Delta B_k+cX_n((k-1)/n)/n$；漂移部分的平方和至多 $c^2\|X_n\|_\infty^2/n$，趋于零。布朗增量平方和依概率趋于 $1$（期望为 $1$、方差 $2/n$），交叉项由 Cauchy–Schwarz 同样趋零。因此
$$
\frac1{\sigma^2 n}\sum_{k=1}^n(Y_{n,k}-Y_{n,k-1})^2\ \longrightarrow\ 1
$$
依概率。耳熟的端点平方恒等式现在给第一个比值，减去 $c$ 给第二个。用真实 $\rho_n=1+c/n$ 的误差是 $\varepsilon_{n,k}$；平方残差修正项为 $D_n(\widehat\rho_n-\rho_n)^2/n=O_{\mathbb P}(n^{-1})$，故仍有一致的方差估计。连续映射给最后的统计量极限。 $\square$

为什么不直接把 $c/n$ 忽略？$c/n$ 和系数估计误差正是同一个尺度；它不仅平移中心，还改变路径 $J_c$ 自身。若把 $c<0$ 的近单位根用一个固定的平稳模型作近似，则也会弄错从零起步的瞬态方差。关于这种参数距离的早期严格理论，见 [Phillips 的原始论文](https://doi.org/10.1093/biomet/74.3.535)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 将 $J_c(t)=B(t)+c\int_0^t e^{c(t-s)}B(s)\,ds$ 代入 $\int_0^tJ_c(s)\,ds$。用交换二重积分核对积分方程，并验证 $c=0$ 时回到单位根路径。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 在 $c=-1$ 时，求 $J_{-1}(t)$ 的方差和 $J_{-1}(s),J_{-1}(t)$ 的协方差（$s\le t$）。解释为何这里不能把边缘方差写成平稳值 $1/2$。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 改取 $Y_{n,0}=\sigma\sqrt n\,x$，其中 $x$ 固定。求新的路径极限，以及 $n(\widehat\rho_n-1)$ 的极限。说明若初值原本是与 $n$ 无关的有限常数，为什么不需要纳入这个修正。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 用定理 12.2 的第一个式子写出围绕真实参数 $\rho_n$ 的估计误差极限，核对 $c=0$ 时的结果。这个中心平移是否意味着对不同 $c$ 使用的是同一分布整体平移？

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 比较从零出发的两条高斯 AR(1)：一条系数固定为 $0.8$，另一条第 $n$ 行系数为 $1-1/n$。用有限几何级数直接求两者的 $\lim_{n\to\infty}\operatorname{Var}(Y_{n,n})/(\sigma^2n)$，不借助路径极限定理。

</div>
