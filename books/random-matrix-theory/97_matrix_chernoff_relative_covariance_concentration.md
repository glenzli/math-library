# 第九十七章　半定矩阵的 Chernoff 控制：白化之后的相对协方差精度

一般有界矩阵和的 Bernstein 估计给绝对范数误差。若随机项半正定，并且它们的期待本身是单位阵的标量倍数，则可以进一步利用正谱区间上的指数函数弦线界，得到直接控制最小、最大特征值相对于期待值的矩阵 Chernoff 不等式。在协方差估计中，通过真实总体协方差进行白化就能形成这样的各向同性模型。因此谱近似可以从绝对误差升级为半定序意义下相对误差，并传递给所有二次型、逆矩阵和对数行列式。

## 97.1　正谱上的指数弦线

设 $Y_1,\ldots,Y_m$ 为独立的随机 $n$ 阶 Hermitian 半正定矩阵，满足 $0\preceq Y_i\preceq LI$ 几乎必然，$L>0$。假设 $\mathbb E Y_i=\mu_i I$，$0\le\mu_i\le L$，并记 $Y=\sum_iY_i$、$\mu=\sum_i\mu_i>0$。

**引理 97.1（正矩阵指数矩的标量界）。** 对任意实 $\theta$，
$$
\mathbb E e^{\theta Y_i}\preceq
\exp\left(\mu_i\frac{e^{\theta L}-1}{L}\right) I.
\tag{97.1}
$$

**证明。** 标量函数 $e^{\theta t}$ 对 $t$ 凸，故在 $0\le t\le L$ 区间上不超过连接端值的弦：
$$
e^{\theta t}\le1+\frac{e^{\theta L}-1}{L}\,t.
$$
对任意 Hermitian $Y_i$ 在自身谱分解逐特征值应用后取期待，得 $\mathbb E e^{\theta Y_i}\preceq [1+\mu_i(e^{\theta L}-1)/L]I$。括号可为小于一的正数，但对每个实数 $u$ 仍有 $1+u\le e^u$，因此得到 (97.1)。证毕。

关键假设是每个期待本身是标量单位阵；这使所有指数矩的上界也是标量单位阵。不要求实际样本矩阵相互交换。

## 97.2　相对最小与最大特征值的尾界

**定理 97.2（标量期待矩阵 Chernoff）。** 定义
$$
h_+(\delta)=(1+\delta)\log(1+\delta)-\delta\quad(\delta>0),\qquad
h_-(\delta)=\delta+(1-\delta)\log(1-\delta)\quad(0<\delta<1).
$$
则有
$$
\begin{aligned}
\Pr(\lambda_{\max}(Y)\ge(1+\delta)\mu)&\le n e^{-\mu h_+(\delta)/L},\\
\Pr(\lambda_{\min}(Y)\le(1-\delta)\mu)&\le n e^{-\mu h_-(\delta)/L}.
\end{aligned}
\tag{97.2}
$$
从而对 $0<\delta<1$，
$$
\Pr\big((1-\delta)\mu I\preceq Y\preceq(1+\delta)\mu I\big)
\ge 1-2n\exp(-\mu\delta^2/(3L)).
\tag{97.3}
$$

**证明。** 应用上一章命题 96.2 的 Golden–Thompson 累积（它允许任何实 $\theta$），由 (97.1) 得
$$
\mathbb E\operatorname{Tr} e^{\theta Y}\le
n\exp\left(\mu\frac{e^{\theta L}-1}{L}\right).
$$
对于上尾，用 $\theta>0$ 以及 $\operatorname{Tr}e^{\theta Y}\ge e^{\theta\lambda_{\max}(Y)}$，概率至多
$$
n\exp\left(\mu\frac{e^{\theta L}-1}{L}-\theta(1+\delta)\mu\right).
$$
选择 $\theta=L^{-1}\log(1+\delta)>0$，得到第一式。对于下尾用负 $\theta$，因为 $e^{\theta t}$ 在 $t$ 上递减，此时 $\operatorname{Tr}e^{\theta Y}\ge e^{\theta\lambda_{\min}(Y)}$。在 $\lambda_{\min}(Y)\le(1-\delta)\mu$ 事件上，指数迹至少 $e^{\theta(1-\delta)\mu}$。于是以 $\theta=L^{-1}\log(1-\delta)<0$ 代入指数 Markov 界，得到第二式。

最后 $h_+(\delta)=\int_0^\delta\log(1+t)dt\ge\int_0^\delta(t-t^2/2)dt\ge\delta^2/3$ 在 $0<\delta\le1$ 时成立：$\log(1+t)\ge t-t^2/2$ 可由求导验证。$h_-(\delta)=\int_0^\delta-\log(1-t)dt\ge\int_0^\delta t\,dt=\delta^2/2$，因 $-\log(1-t)\ge t$。对上下尾事件取并集即得 (97.3)。证毕。

注意如果 $\mu=0$，所有正半定 $Y_i$ 都恒零几乎必然，直接处理即可。公式中的 $0<\delta<1$ 条件是为了下尾相对阈值为正；上尾的第一式对所有 $\delta>0$ 成立。

## 97.3　样本协方差的白化与相对精度

设独立同分布的 $x_i\in\mathbb C^n$ 具有正定二阶矩阵 $\Sigma=\mathbb E x_i x_i^*$。令 $\widehat\Sigma=m^{-1}\sum_i x_i x_i^*$。假设白化范数满足确定界
$$
\|\Sigma^{-1/2}x_i\|_2^2\le L\quad\text{几乎必然}.
\tag{97.4}
$$
例如原向量有 $\|x_i\|^2\le B$ 时，取 $L=B/\lambda_{\min}(\Sigma)$ 即可；直接用白化范数通常更准确。若向量均值零，这里就是协方差；非零均值时是未中心化二阶矩。

**定理 97.3（相对协方差浓缩）。** 在 (97.4) 下，对 $0<\delta<1$，
$$
\Pr\!\left((1-\delta)\Sigma\preceq\widehat\Sigma\preceq(1+\delta)\Sigma\right)
\ge 1-2n\exp(-m\delta^2/(3L)).
\tag{97.5}
$$

**证明。** 令 $y_i=\Sigma^{-1/2}x_i$ 为白化向量，$Y_i=y_i y_i^*$。其期待为 $I$，由 (97.4) 有 $0\preceq Y_i\preceq LI$。用定理 97.2 取 $\mu_i=1$、$\mu=m$，得
$$
(1-\delta)I\preceq m^{-1}\sum_iY_i\preceq(1+\delta)I
$$
的概率下界。将两侧以 $\Sigma^{1/2}$ 夹乘（保持半定序），中间成为 $\widehat\Sigma$，即得原式。证毕。

例如给定 $0<\varepsilon<1$ 与失败概率 $0<\zeta<1$，只需取
$$
m\ge \frac{3L}{\varepsilon^2}\log\frac{2n}{\zeta}
\tag{97.6}
$$
就能以至少 $1-\zeta$ 的概率得到相对误差不超过 $\varepsilon$ 的协方差半定序近似。这是上一章 Markov 型高概率估计的改进：失败概率只通过对数进入样本量，而非倒数的高次幂。若 $\Sigma=I$ 且 $L=O(n)$，其量级是 $n\log(n/\zeta)/\varepsilon^2$，与上一章坐标抽样的可逆门槛相容。

## 97.4　相对精度传递给逆与行列式

**推论 97.4（逆二次型与对数行列式）。** 在 (97.5) 给出的事件上，样本二阶矩严格正定，且
$$
(1+\delta)^{-1}\Sigma^{-1}\preceq \widehat\Sigma^{-1}
\preceq(1-\delta)^{-1}\Sigma^{-1},
\tag{97.7}
$$
以及
$$
n\log(1-\delta)\le
\log\det\widehat\Sigma-\log\det\Sigma
\le n\log(1+\delta).
\tag{97.8}
$$

**证明。** 在该事件，白化矩阵 $T=\Sigma^{-1/2}\widehat\Sigma\Sigma^{-1/2}$ 的特征值均在 $[1-\delta,1+\delta]$ 内，且下界严格正。取各特征值的倒数可知 $(1+\delta)^{-1}I\preceq T^{-1}\preceq(1-\delta)^{-1}I$，由 $\Sigma^{-1/2}$ 夹乘即得 (97.7)。又 $\det T=\det\widehat\Sigma/\det\Sigma$，对其所有特征值取对数求和，得到 (97.8)。证毕。

若总体二阶矩 $\Sigma$ 半正定但不满秩，可在其值域中应用同一论证：对任意 $u\in\ker\Sigma$，$\mathbb E|u^*x_i|^2=0$，故 $x_i$ 几乎必然在其正交补中（取有限个核基向量同时成立）。在值域中 $\Sigma$ 严格正定，若该值域维数为 $r$ 且在其中有白化范数界，则 (97.5) 的维数因子可改成 $r$，但逆的结论仅在值域内适用，不能声称得到原空间的普通可逆矩阵。

此外，当随机正矩阵 $Y_i$ 的期待并非标量单位阵时，以上证明仅能先白化那些同一个总体矩阵的样本（如独立同分布协方差），并未证明一般正矩阵和中以各向异性期待总和为尺度的最强 Chernoff 公式。保留这一适用条件才能准确使用所得相对误差界。

## 习题

[查看本章题解](SOLUTIONS.md#第九十七章)

<div data-mb-exercise="ch97-ex01">

**习题 97.1。** 令 $Y_i$ 取 $0$ 或 $LI$，分别概率 $1-p,p$。计算 $\mathbb EY_i$ 与 $\mathbb E e^{\theta Y_i}$，核查引理 97.1 中弦线不等式此时为等式，而随后指数界一般不为等式。

</div>

<div data-mb-exercise="ch97-ex02">

**习题 97.2。** 对各向同性向量 $\Sigma=I_n$、范数平方至多 $n$，若希望所有特征值落入 $[0.9,1.1]$ 的概率至少为 $0.99$，给出 (97.6) 的显式样本量下界。

</div>

<div data-mb-exercise="ch97-ex03">

**习题 97.3。** 若 $\Sigma$ 正定、已知 $\|x_i\|^2\le B$，而最小特征值为 $\lambda_*>0$，给出可由定理 97.3 获得的白化范数界及样本量；再解释为什么较小的实际白化范数统一上界可改进它。

</div>

<div data-mb-exercise="ch97-ex04">

**习题 97.4。** 设相对精度事件以参数 $\delta=1/4$ 成立。对任何向量 $u$ 给出 $u^*\widehat\Sigma^{-1}u$ 相对于 $u^*\Sigma^{-1}u$ 的二次型界，再写出归一化对数行列式差的区间。

</div>

<div data-mb-exercise="ch97-ex05">

**习题 97.5。** 对上一章的坐标抽样模型，白化范数上界为多少？利用 (97.5) 给 $m\ge c n\log n$ 时的一个固定相对误差高概率充分条件（三个参数为 $c,\delta,\zeta$），并解释这与“刚好可逆”的集齐门槛为何不是同一要求。

</div>
