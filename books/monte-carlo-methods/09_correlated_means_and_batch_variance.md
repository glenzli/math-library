# 第九章　样本挨得太近，误差还能除以根号次数吗

模拟出来的第一千个值和第一千零一个值，可能只差一步很小的更新。如果把它们和独立样本一样计数，就会把重复看到的那部分信息也当成新信息。相反，有些序列会正负交替，两个相邻误差反而能互相抵消。本章先从有限样本的协方差平方和算标准误差，再研究一种无需逐个估计滞后协方差的方法：把连续输出分成几批，观察整批均值的变化。这个办法有两道门槛，批必须够长，批的数量也必须够多。

## 9.1 长期方差把相关性合在一起

令 $(X_t)_{t\in\mathbb Z}$ 为严格平稳实序列，$\mu=\mathbb E X_0$，且 $\mathbb E X_0^2<\infty$。写 $\gamma_h=\operatorname{Cov}(X_0,X_h)$ 与 $\bar X_n=n^{-1}\sum_{t=1}^nX_t$。

**命题 9.1（均值的精确方差）。** 有
$$
n\operatorname{Var}(\bar X_n)=\gamma_0+2\sum_{h=1}^{n-1}(1-h/n)\gamma_h.
$$
若 $\sum_{h\ge1}|\gamma_h|<\infty$，则 $n\operatorname{Var}(\bar X_n)\to\Gamma=\gamma_0+2\sum_{h\ge1}\gamma_h\ge0$，称 $\Gamma$ 为长期方差。

**证明。** 展开 $\operatorname{Var}(\sum_t X_t)$，对角有 $n$ 项 $\gamma_0$，每个正滞后 $h$ 有 $n-h$ 对协方差，负滞后贡献相同。除以 $n$ 得有限公式。对每个固定 $h$，权重趋于一而始终不超过一；由绝对可和，先截掉远尾再取极限即可获得 $\Gamma$。左侧始终非负，故极限也非负。 $\square$

若 $\gamma_0,\Gamma>0$，方差等效样本量的第一阶近似为 $n\gamma_0/\Gamma$：这是让独立均值的方差 $\gamma_0/n_{\mathrm{eff}}$ 与 $ \Gamma/n$ 对齐，不是新的独立样本个数。负相关时它可能超过 $n$。若 $\Gamma=0$，要回到精确方差公式寻找下一阶尺度，而不能把估计的有效样本量报成无穷。比如 $X_t=\varepsilon_t-\varepsilon_{t-1}$，其中创新独立、均值零、方差 $\sigma^2>0$，则 $\sum_{t=1}^n X_t=\varepsilon_n-\varepsilon_0$，因此均值方差是 $2\sigma^2/n^2$，确实比 $1/n$ 小一阶。

## 9.2 用批均值代替逐个滞后

将 $N=b\ell$ 个观测分为 $b$ 个连续不重叠批，每批 $\ell$ 项。写
$$
B_j=\ell^{-1}\sum_{t=(j-1)\ell+1}^{j\ell}X_t,\qquad
\widehat\Gamma_{b,\ell}=\frac{\ell}{b-1}\sum_{j=1}^b(B_j-\bar B)^2,\qquad b\ge2.
$$
一个长度为 $\ell$ 的均值的方差本就接近 $\Gamma/\ell$，故把批均值的样本方差乘回 $\ell$，是在估计序列对整个均值的影响。相邻批可能相关，不能假装真有 $b$ 个完全独立的值。

**定理 9.2（有限依赖时批均值的一致性）。** 假设存在整数 $m\ge0$，对每个整数 $k$，$\sigma(X_t:t\le k)$ 与 $\sigma(X_t:t\ge k+m+1)$ 独立；再假设 $\mathbb E|X_0|^4<\infty$。若 $b,\ell$ 都趋于无穷，则 $\widehat\Gamma_{b,\ell}\to\Gamma$ 依概率。这里 $\gamma_h=0$ 对 $h>m$，故长期方差存在。

**证明。** 令 $Z_j=\sqrt\ell(B_j-\mu)$。先看单批的四阶矩：把一批内时刻按模 $m+1$ 分组，同一余数类内的中心化变量相互独立（逐个用间隔独立性），且四阶矩相同。对 $r$ 个独立零均值变量的和展开四次方，只剩单个四次项和两两平方乘积，四阶矩因此为 $O(r^2)$。对 $m+1$ 组的和用
$$
\left|\sum_{i=1}^{m+1}u_i\right|^4\le(m+1)^3\sum_{i=1}^{m+1}|u_i|^4,
$$
即得 $\sup_{\ell,j}\mathbb E|Z_j|^4<\infty$。

当 $\ell>m$ 时，不相邻的批隔得足够远，两批随机变量独立。$b^{-1}\sum_j Z_j^2$ 的方差只留下至多 $b+2(b-1)$ 个协方差，每个都被统一四阶矩界控制，所以方差为 $O(1/b)$。其期望是 $\ell\operatorname{Var}(B_1)\to\Gamma$（命题 9.1）。同理，零均值变量的批均值 $\bar Z$ 满足 $\mathbb E\bar Z^2=O(1/b)$。最后
$$
\widehat\Gamma_{b,\ell}=\frac b{b-1}\left(b^{-1}\sum_j Z_j^2-\bar Z^2\right),
$$
两项各自收敛便得结论。 $\square$

如果只加长批数而不加长每批，通常得到的是固定窗口下的 $\ell\operatorname{Var}(B_1)$，并非 $\Gamma$。上面的有限依赖是为了给出短而完整的证明；对一般 Markov 链，批均值的一致性和能否报告正态区间还需另外验证，见 [Flegal 与 Jones 的原始研究](https://doi.org/10.1214/09-AOS735)。协方差绝对可和只给二阶方差极限，不能单独推出中心极限定理。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 平稳 AR(1) 序列 $X_t=\tfrac12 X_{t-1}+\varepsilon_t$ 的独立创新均值为零、方差为 $1$，且与过去独立。求 $\gamma_0,\Gamma$ 以及第一阶方差等效样本量。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 将上一题的系数改为 $-1/2$。求长期方差与第一阶方差等效样本量，解释为什么这并不是从 $n$ 个数据里产生了更多独立观测。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对差分序列 $X_t=\varepsilon_t-\varepsilon_{t-1}$，求完整协方差序列、$\Gamma$ 及精确均值方差。用“方差相同”的定义求有限 $n$ 的等效样本量。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 若 $X_t=\varepsilon_t+\varepsilon_{t-1}/2$、创新独立且方差 $1$、四阶矩有限，求 $\Gamma$。设每批长度始终为 $4$，当批数增加时估计量收敛到多少？

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 令 $Z$ 以各 $1/2$ 的概率取 $1,2$，与独立等概率符号序列 $\varepsilon_t$ 独立；整条序列都使用同一个 $Z$，令 $X_t=Z\varepsilon_t$。证明所有非零滞后协方差都为零，但标准化和的极限并非中心正态。这为什么不违背命题 9.1？

</div>
