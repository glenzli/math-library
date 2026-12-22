# 第十章　Bartlett 滞后窗与谱估计的一致性

单个周期图读数明确区分了频率，却没有积累足够的独立信息。无条件把整张图平均，又会抹掉真正的谱峰。本章用 Bartlett 滞后窗在两者之间留出尺度：样本越长，平滑的频带可以越窄，但不能窄到只剩一两个频率读数。对应的协方差权重是一座三角形，能同时保住总能量和谱估计的非负性。

## 10.1　截去长滞后，但不硬切

仍用第九章的已知零均值估计 $G_n(h)$，频率的积分都相对于 $m(d\omega)=d\omega/(2\pi)$。对整数 $1\le M<n$，令
$$
w_M(h)=\left(1-\frac{|h|}{M+1}\right)_+,\qquad
\widehat f_{n,M}(\omega)=\sum_{|h|\le M}w_M(h)G_n(h)e^{-ih\omega},
$$
其中 $a_+=\max(a,0)$。若 $u,v$ 是圆周上的可积函数，以下只在卷积有定义的情形写 $(u*v)(\omega)=\int u(\omega-\lambda)v(\lambda)\,dm(\lambda)$。

**命题 10.1（Bartlett 窗就是 Fejér 平滑）。** 对任意实样本，
$$
\widehat f_{n,M}=K_{M+1}*I_n,\qquad
\widehat f_{n,M}\ge0,\qquad
\int \widehat f_{n,M}\,dm=G_n(0).
\tag{10.1}
$$

**证明。** 展开 $K_{M+1}$ 定义中的平方，滞后 $h$ 恰出现 $M+1-|h|$ 次，所以其 Fourier 系数为 $w_M(h)$。又由 (9.1)，$I_n$ 的 Fourier 系数为 $G_n(h)$。把两个有限展开代入卷积，$\int e^{i(h-k)\lambda}\,dm(\lambda)$ 只在 $h=k$ 时保留系数，得到第一式。由于核与被平均的周期图都非负，卷积非负；积分取零阶 Fourier 系数，等于 $G_n(0)$。

若只取 $G_n(h)$ 的前 $M$ 项并给它们权重一，对应的频域核会取负值；这样的操作不再是把周期图做局部加权平均。Bartlett 窗少保留了一些滞后幅度，换来对任何样本都成立的非负性。

**例题 10.2（手算一次平滑）。** 取上章数据 $x=(1,2,1,0)$ 和 $M=2$。代入 $G_4(0)=3/2,\ G_4(1)=1,\ G_4(2)=1/4$，得 $\widehat f_{4,2}(\omega)=3/2+(4/3)\cos\omega+(1/6)\cos(2\omega)$。未平滑的 $I_4(\pi)$ 是零，平滑后的值却是 $1/3$，因为 $\pi$ 处的零只是一个读数，邻近频率的非零能量仍可通过平滑进入。两个版本的总积分都等于 $3/2$。

## 10.2　先算偏差：两次卷积的代价

**命题 10.3（偏差）。** 若真实谱密度 $f$ 连续，且 $M=M_n\to\infty$，则 $\|\mathbb E\widehat f_{n,M_n}-f\|_\infty\to0$。若再有 $C_1=\sum_{h\in\mathbb Z}|h|\,|\gamma(h)|<\infty$，则
$$
\big\|\mathbb E\widehat f_{n,M}-f\big\|_\infty
\le C_1\left(\frac1{M+1}+\frac1n\right).
\tag{10.2}
$$

**证明。** 由 (9.2) 和 (10.1)，$\mathbb E\widehat f_{n,M}=K_{M+1}*(K_n*f)$。卷积核非负且积分为一，故它在一致范数下是压缩映射。加减 $K_{M+1}*f$ 后，误差不超过 $\|K_n*f-f\|_\infty+\|K_{M+1}*f-f\|_\infty$，两项均由定理 9.2 的近似恒等核论证趋于零。

在加强的假设下，协方差绝对可和。由 (9.2) 的 Fourier 展开和一致收敛，$f(\omega)=\sum_h\gamma(h)e^{-ih\omega}$：一方面 $K_n*f$ 一致趋于 $f$，另一方面其系数 $(1-|h|/n)_+\gamma(h)$ 绝对可和并逐项趋于 $\gamma(h)$，给出同一个极限。另一方面 $\mathbb E G_n(h)=(1-|h|/n)\gamma(h)$ 对 $|h|<n$ 成立。对 $|h|\le M$，合并窗口因子后的系数差至多 $(|h|/(M+1)+|h|/n)|\gamma(h)|$；对 $|h|>M$，整个遗漏系数的模不超过 $|h|\,|\gamma(h)|/(M+1)$。对所有滞后求和即得 (10.2)。

## 10.3　高斯过程：控制同一条记录的二次型

**定理 10.4（高斯谱估计的均方一致性）。** 设 $(X_t)$ 为实值、均值零的平稳高斯过程，真实谱密度 $f$ 连续。若 $M_n\to\infty$ 且 $M_n/n\to0$，则
$$
\sup_{\omega\in\mathbb T}\mathbb E\big|\widehat f_{n,M_n}(\omega)-f(\omega)\big|^2\longrightarrow0.
\tag{10.3}
$$

**证明。** 令 $\Gamma=(\gamma(i-j))_{0\le i,j<n}$，以及
$$
A_{ij}=\frac1n w_M(i-j)\cos((i-j)\omega).
$$
把正、负滞后配起来得 $\widehat f_{n,M}(\omega)=X^{\mathsf T}AX$，其中 $X=(X_0,\ldots,X_{n-1})^{\mathsf T}$。对任意实向量 $v$，谱表示与 Parseval 恒等式给
$$
0\le v^{\mathsf T}\Gamma v
=\int f(\lambda)\left|\sum_j v_j e^{ij\lambda}\right|^2\,dm(\lambda)
\le \|f\|_\infty\|v\|_2^2 .
$$
故 $\|\Gamma\|_{\rm op}\le\|f\|_\infty$。即使 $\Gamma$ 奇异，$X$ 也与 $\Gamma^{1/2}Z$ 同分布，$Z$ 为标准高斯向量。正交对角化 $B=\Gamma^{1/2}A\Gamma^{1/2}$，原二次型分布等于 $\sum_j b_jZ_j^2$，$b_j$ 是 $B$ 的特征值。独立性及 $\operatorname{Var}(Z_j^2)=2$ 给
$$
\operatorname{Var}(\widehat f_{n,M}(\omega))
=2\|B\|_F^2
\le 2\|f\|_\infty^2\|A\|_F^2
\le 2\|f\|_\infty^2\frac{2M+1}{n}.
\tag{10.4}
$$
这里 $\|A\|_F^2=\sum_{i,j}|A_{ij}|^2$；至多有 $n(2M+1)$ 个非零元素，每个模至多 $1/n$。将方差和偏差平方相加，再用命题 10.3，得到 (10.3)。

带宽 $M$ 变大时，保留下来的滞后更多，频率分辨更精细，却更难压低方差。若 $C_1<\infty$，取 $M_n$ 为 $n^{1/3}$ 的量级，(10.2) 与 (10.4) 给出均方误差上界 $O(n^{-2/3})$。这是这组假设与估计器给出的上界，不是关于所有谱估计器的最优性定理。式 (10.3) 的上确界在期望外面，是每个确定频率的均方误差有同一个统一界；把上确界移到期望里面，则必须额外控制整条随机曲线。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对 $M=2$ 写出 $K_3$ 的三角展开与 $\widehat f_{n,2}$ 的三个样本系数。说明为何即使某个 $G_n(h)$ 为负，估计也不会变成负谱。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 已知均值零的 MA(1) 谱为 $\gamma(0)+2\gamma(1)\cos\omega$。对任意 $1\le M<n$，求 Bartlett 估计的期望和最大绝对偏差。在这个特例中，(10.2) 的哪一项可以进一步精确写出？

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对方差 $\sigma^2$ 的高斯白噪声，在 $\omega=0$ 用 (10.4) 的精确方差式求 $\operatorname{Var}(\widehat f_{n,M}(0))$；若 $M\to\infty$ 且 $M/n\to0$，求其关于 $M/n$ 的首项。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 在高斯白噪声下，平均 $q$ 个不同的内部正频格点周期图读数，求均值和方差。若再加入这 $q$ 个频率的共轭点，问平均值和有效独立频点数是否改变。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 在定理 10.4 与 $C_1<\infty$ 下，取 $M=\lfloor n^\alpha\rfloor$、$0<\alpha<1$。求 (10.2) 和 (10.4) 给出的两个主阶，选择平衡它们的 $\alpha$。这个计算能否推出 $\mathbb E\sup_\omega|\widehat f_{n,M}(\omega)-f(\omega)|^2$ 的同阶界？

</div>
