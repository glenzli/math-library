# 第三十章　随机压缩行数，怎样保住最小二乘的整个残差空间

上一章随机选择的是矩阵的输入方向，以得到一个小的候选值域。对于高而窄的最小二乘问题，可以反过来压缩它的输出坐标，也就是减少方程的行数。只要压缩没有明显改变所有可能的残差向量的长度，解压缩后的较小问题就能近似解决原问题。不过，一个方向的长度被保住并不代表整个子空间都被保住；还需要在概率上同时控制所有方向。本章先从一个高斯向量的平方长度出发，再用球面的有限覆盖取得子空间结论。

## 30.1 单个高斯方向的长度浓缩

设 $S\in\mathbb R^{s\times m}$ 的元素独立服从 $N(0,1/s)$。对于任意固定的单位向量 $u\in\mathbb R^m$，$Su$ 的 $s$ 个分量相互独立且服从 $N(0,1/s)$，因此
$$
 \|Su\|_2^2\ \stackrel{\mathrm d}=\ \frac{X}{s},
 \qquad X\sim\chi_s^2.
$$

**引理 30.1（单方向尾概率）。** 对 $0<\eta<1$，
$$
 \mathbb P\bigl(|\|Su\|_2^2-1|>\eta\bigr)
          \le2e^{-s\eta^2/8}.
$$

**证明。** 标准高斯平方的矩生成函数为 $(1-2t)^{-1/2}$，对 $s$ 个独立变量相乘得 $\mathbb E e^{tX}=(1-2t)^{-s/2}$，$t<1/2$。对上尾使用指数 Markov 不等式，并取 $t=\eta/(2(1+\eta))$，得到
$$
 \mathbb P(X\ge s(1+\eta))
    \le \exp\left[-\frac{s}{2}(\eta-\log(1+\eta))\right].
$$
因为 $\eta-\log(1+\eta)=\int_0^\eta t/(1+t)\,dt\ge\eta^2/4$ 对 $0<\eta<1$ 成立，因此得到上尾界 $e^{-s\eta^2/8}$。对下尾取 $t=-\eta/(2(1-\eta))<0$ 作同样的指数估计，得到
$$
 \mathbb P(X\le s(1-\eta))
    \le\exp\left[-\frac{s}{2}(-\eta-\log(1-\eta))\right].
$$
而 $-\eta-\log(1-\eta)=\int_0^\eta t/(1-t)\,dt\ge\eta^2/2$。合并两尾即得声明。

## 30.2 把有限测试变成全子空间的保证

在 $\mathbb R^d$ 的单位球面上，有一个半径为 $0<a<1$ 的有限网 $\mathcal N$，即任何单位向量都有一个网点与之距离不超过 $a$，并可使
$$
 |\mathcal N|\le (1+2/a)^d .
$$
构造方法是取一组极大 $a$-分离的单位向量。以各点为中心的半径 $a/2$ 小球内部互不交叠，都含在半径 $1+a/2$ 的球中，体积比给出上述数量上界；极大性保证这些点已经构成网。

对实对称矩阵 $M$，任取单位向量 $v$ 与它的一个网点 $w$，有
$$
 |v^TMv-w^TMw|\le |(v-w)^T Mv|+|w^TM(v-w)|
 \le 2a\,\|M\|_2 .
$$
由于 $\|M\|_2=\sup_{\|v\|_2=1}|v^TMv|$，对 $a<1/2$ 这给
$$
 \|M\|_2\le \frac{\max_{w\in\mathcal N}|w^TMw|}{1-2a}.
$$

**定理 30.2（高斯子空间嵌入）。** 给定固定（不依赖于 $S$）的 $d$ 维子空间 $\mathcal U\subset\mathbb R^m$，以及 $0<\varepsilon,\delta<1$。若
$$
 s\ge \frac{32}{\varepsilon^2}\left(d\log9+\log\frac2\delta\right),
$$
则以至少 $1-\delta$ 的概率，同时对所有 $u\in\mathcal U$ 有
$$
 (1-\varepsilon)\|u\|_2^2\le\|Su\|_2^2\le
 (1+\varepsilon)\|u\|_2^2 .
$$
并且在同一成功事件上，对所有 $u,v\in\mathcal U$，
$$
 |\langle Su,Sv\rangle-\langle u,v\rangle|\le
                 \varepsilon\|u\|_2\|v\|_2 .
$$

**证明。** 取 $Q$ 为 $\mathcal U$ 的正交归一基矩阵，令 $M=Q^TS^TSQ-I_d$。在 $\mathbb R^d$ 单位球面取 $a=1/4$ 的网，故点数至多 $9^d$。对每个网点 $w$，$Qw$ 为固定单位向量，所以引理 30.1 以阈值 $\varepsilon/2$ 给失败概率至多 $2\exp(-s\varepsilon^2/32)$。对这些有限事件取并集上界，失败概率至多 $2\cdot9^d\exp(-s\varepsilon^2/32)\le\delta$，不需要假设网点之间的测试独立。在成功事件上，网的二次型误差至多 $\varepsilon/2$，上面的网估计于是给 $\|M\|_2\le\varepsilon$。

现在 $\|SQx\|_2^2-\|Qx\|_2^2=x^TMx$，而内积差为 $x^TMy$，由谱范数控制即得两个同时成立的结论。若 $\mathcal U$ 的维数为零，所有结论自动成立。这里的常数旨在让有限网的证明可直接核对，并未追求最优抽样常数。随机嵌入的更多算法及理论见 [Martinsson 与 Tropp 的综述](https://arxiv.org/abs/2002.01387)。

## 30.3 压缩最小二乘需要保住所有可能的残差

考虑原问题 $\min_x\|Ax-b\|_2$，其中 $A\in\mathbb R^{m\times n}$、$b\in\mathbb R^m$，并令 $x_*$ 为任一原问题最小化解，$r_*=Ax_*-b$。压缩问题为 $\min_x\|S(Ax-b)\|_2$，令 $\widehat x$ 为任一最小化解。下文使用的子空间是
$$
 \mathcal U=\operatorname{span}(\operatorname{ran}A,b)
$$
而不是只包含 $\operatorname{ran}A$ 的子空间。

**定理 30.3（压缩解的残差与预测误差）。** 若 $S$ 在上述 $\mathcal U$ 上满足定理 30.2 的嵌入界，则
$$
 \|A(\widehat x-x_*)\|_2\le
             \frac{\varepsilon}{1-\varepsilon}\|r_*\|_2,
$$
并且
$$
 \|A\widehat x-b\|_2
 \le\sqrt{1+\frac{\varepsilon^2}{(1-\varepsilon)^2}}\,\|r_*\|_2 .
$$
若 $A$ 满列秩，还可得 $\|\widehat x-x_*\|_2\le\varepsilon\|r_*\|_2/((1-\varepsilon)\sigma_{\min}(A))$。

**证明。** 先看只用最小化与长度保持的弱一些的界：
$$
 (1-\varepsilon)\|A\widehat x-b\|_2^2
 \le\|S(A\widehat x-b)\|_2^2
 \le\|S r_*\|_2^2\le(1+\varepsilon)\|r_*\|_2^2 .
$$
这个比较尚未利用原残差的正交性。为得到更精确的结果，令 $e=A(\widehat x-x_*)$。原问题的正规方程给 $r_*\perp\operatorname{ran}A$，故 $\langle e,r_*\rangle=0$。压缩问题的正规方程又给 $\langle Se,S(e+r_*)\rangle=0$。于是
$$
 (1-\varepsilon)\|e\|_2^2\le\|Se\|_2^2
  =-\langle Se,Sr_*\rangle
  \le \varepsilon\|e\|_2\|r_*\|_2 .
$$
最后一步使用嵌入对内积的同时估计，以及 $\langle e,r_*\rangle=0$。若 $e\ne0$ 可约掉其范数，若 $e=0$ 结论直接成立。再由正交分解 $\|A\widehat x-b\|_2^2=\|e\|_2^2+\|r_*\|_2^2$，得更强的残差界。最后满列秩时 $\|A(\widehat x-x_*)\|_2\ge\sigma_{\min}(A)\|\widehat x-x_*\|_2$，得到系数误差估计。

这还区分了预测误差与系数误差：即使残差空间被很好地保持，原矩阵的病态小奇异值仍可能放大系数误差。

## 30.4 只保持列空间的另一个用途：预处理

**推论 30.4（由压缩 QR 建立右预处理）。** 若 $A$ 满列秩，且 $S$ 仅在 $\operatorname{ran}A$ 上满足 $(1\pm\varepsilon)$ 的平方长度界，作压缩矩阵的薄 QR 分解 $SA=\widetilde Q R$，则 $R$ 可逆，且
$$
 \kappa_2(AR^{-1})\le
     \sqrt{\frac{1+\varepsilon}{1-\varepsilon}} .
$$

**证明。** 由于嵌入下界为正，$SA$ 的列保持线性无关，所以 $R$ 可逆。对任意 $v$，$\|SAR^{-1}v\|_2=\|\widetilde Qv\|_2=\|v\|_2$。而 $AR^{-1}v$ 总在原列空间中，故嵌入给
$$
 \frac{\|v\|_2^2}{1+\varepsilon}\le\|AR^{-1}v\|_2^2
                 \le\frac{\|v\|_2^2}{1-\varepsilon}.
$$
最小、最大奇异值于是分别有相应的平方根界，代入条件数定义就得到结论。实践上可通过三角求解来应用 $R^{-1}$，无须显式形成逆矩阵。与直接求压缩问题不同，这里的预处理目的只需要原列空间，不要求保持额外的 $b$ 方向；它仍是在原问题的迭代求解中使用。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　一个方向的均值与方差。** 对固定的非零向量 $u$ 和本章的高斯矩阵 $S$，计算 $\|Su\|_2^2$ 的期望及方差。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　更换网半径有什么代价。** 在定理 30.2 的证明中使用一般的 $0<a<1/2$ 的网。给出为保证同一区间嵌入精度所需的一种显式 $s$ 下界，并核对取 $a=1/4$ 能还原原式。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　为什么必须把右端向量也带上。** 令 $A=(1,0)^T$、$b=(0,1)^T$，取压缩行向量 $S=(1,M)$。计算原问题和压缩问题的最小化解，说明即使 $\operatorname{ran}A$ 的长度保持毫无误差，原问题残差仍可能被任意放大。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　同样的读数精度，三种误差界。** 在定理 30.3 中，设 $A$ 满列秩、$\sigma_{\min}(A)=0.01$、$\|r_*\|_2=2$、$\varepsilon=0.1$。分别给出预测误差、原问题残差范数和系数误差范数的显式上界。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　预处理奇异值的精确范围。** 在推论 30.4 假设下取 $\varepsilon=1/3$，给出 $AR^{-1}$ 的奇异值范围及条件数上界。说明为什么这个结论并不意味着原矩阵 $A$ 自身的条件数也有相同上界。

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
