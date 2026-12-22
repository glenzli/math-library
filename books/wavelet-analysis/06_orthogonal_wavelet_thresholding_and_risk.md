# 第六章　小波阈值怎样把噪声和细节分开

上一章把阶跃曲线变成了少数非零细节。现在把同一条曲线交给有测量误差的传感器，原本恰为零的小波系数也会冒出许多小数。继续保留最大几项当然可做，却需要事先知道该留多少；而且留下来的项也带着噪声。本章让噪声的尺度决定阈值，先说明为什么正交变换不改变白噪声的分布，再把“有多接近真实信号”写成可直接检查的误差界。

## 6.1　把白噪声搬到系数空间

取整数 $N\ge2$，真实向量 $f\in\mathbb R^N$ 确定，观测为 $X=f+\varepsilon$，其中 $\varepsilon\sim N(0,\sigma^2 I_N)$、$\sigma>0$。用上一章的任一固定实正交变换 $W$，记
$$
\theta=Wf,\qquad Y=WX=\theta+\eta,\qquad \eta=W\varepsilon .
$$
$\eta$ 仍为 $N(0,\sigma^2 I_N)$：正交变换的 Jacobian 绝对值为一，且 $\|W^{\mathsf T}\eta\|_2=\|\eta\|_2$，所以联合密度不变，仍是 $N$ 个同方差一维高斯密度的乘积。由估计的系数 $\widehat\theta(Y)$ 重建 $\widehat f=W^{\mathsf T}\widehat\theta$，则对每次观测都有
$$
\|\widehat f-f\|_2^2=\sum_{j=1}^N|\widehat\theta_j-\theta_j|^2.
\tag{6.1}
$$
本文报告总平方误差；若要看每点平均，只需除以 $N$。没有去噪时用 $X$ 估计 $f$，其总期望平方误差是 $N\sigma^2$。

对 $\lambda>0$，定义硬阈值 $H_\lambda(y)=y\mathbf1_{\{|y|>\lambda\}}$，相等时此处取零。软阈值定义为
$$
S_\lambda(y)=\operatorname{sign}(y)(|y|-\lambda)_+,\qquad
\operatorname{sign}(0)=0,\quad v_+=\max\{v,0\}.
$$
两者都把小项置零；超过阈值时，硬阈值保留原值，软阈值向零拉回 $\lambda$。硬阈值在边界处会跳，软阈值是连续的，且 $|S_\lambda(a)-S_\lambda(b)|\le |a-b|$（由三个线性片段的斜率 $0$ 或 $1$ 得出）。

软阈值也可从一个单坐标选择问题得出：
$$
S_\lambda(y)=\operatorname*{argmin}_{u\in\mathbb R}\left\{\tfrac12(y-u)^2+\lambda|u|\right\}.
\tag{6.2}
$$
若 $y>0$，把负的 $u$ 换成 $|u|$ 不增加惩罚，却减小平方距离，所以可只在 $u\ge0$ 上取最小。该半直线上的最小点是 $\max\{y-\lambda,0\}$；$y<0$ 可整体反号，$y=0$ 时直接取 $u=0$。平方项严格凸，故最小点唯一。对各坐标相加，软阈值等于在系数空间用绝对值和作惩罚的最小二乘。

## 6.2　一次没有超阈值的噪声，能给什么保证

**引理 6.1（软阈值的逐坐标误差）。** 对实数 $\theta,e$，令 $a(\theta)=\min\{|\theta|,2\lambda\}$。则
$$
|S_\lambda(\theta+e)-\theta|
\le a(\theta)+(|e|-\lambda)_+ .
\tag{6.3}
$$

**证明。** 先设 $|e|\le\lambda$ 且 $\theta\ge0$。此时 $\theta+e\ge-\lambda$，故输出是 $\max\{\theta+e-\lambda,0\}$，落在 $[0,\theta]$。若输出非零，误差为 $\lambda-e\le2\lambda$；若输出为零，则 $\theta+e\le\lambda$，同样有 $\theta\le2\lambda$。故这一情形的误差至多 $a(\theta)$。若 $\theta<0$，把 $\theta,e$ 一起反号，结论不变。对一般 $e$，先把它截在 $[-\lambda,\lambda]$，得到 $\bar e$；用上述界控制 $S_\lambda(\theta+\bar e)$，再利用软阈值的 $1$-Lipschitz 性，增加的误差至多为 $|e-\bar e|=(|e|-\lambda)_+$。证毕。

一个很小的真系数在这个界里只贡献自己的能量；一个大系数则贡献阈值量级的误差，不必承受其全部能量。由 (6.1) 和 (6.3)，在所有 $|\eta_j|\le\lambda$ 的事件上，
$$
\|\widehat f-f\|_2^2\le\sum_{j=1}^N\min\{\theta_j^2,4\lambda^2\},
\qquad\widehat\theta_j=S_\lambda(Y_j).
\tag{6.4}
$$
如果有许多小的真系数，这个估计不需要把信号硬分成“严格为零”和“严格非零”两类。

## 6.3　把最大噪声的尾部变成一个期望风险界

记 $\varphi(z)=e^{-z^2/2}/\sqrt{2\pi}$ 为标准正态密度，并取
$$
u=\sqrt{2\log N},\qquad \lambda=\sigma u .
\tag{6.5}
$$
取这个阈值是为了同时控制一组坐标，而不只是控制一个坐标。对标准正态 $Z$ 和 $u>0$，有 $\mathbb P(|Z|>u)\le 2\varphi(u)/u$：在 $[u,\infty)$ 的尾概率里，用 $z/u\ge1$ 放大被积函数，再用 $\varphi'=-z\varphi$ 积分。因此并集界给
$$
\mathbb P(\max_j |\eta_j|>\lambda)\le
2N\varphi(u)/u=\frac1{\sqrt{\pi\log N}}.
\tag{6.6}
$$
这个概率界本身只使用各坐标的边缘分布，不需要它们相互独立。

**定理 6.2（有限正交阈值的期望平方误差）。** 在第 6.1 节的模型和阈值 (6.5) 下，软阈值的重建满足
$$
\mathbb E\|\widehat f-f\|_2^2\le
2\sum_{j=1}^N\min\{\theta_j^2,4\lambda^2\}
+\frac{8\sigma^2}{\sqrt{2\pi}\,u^3}.
\tag{6.7}
$$
特别地，若真系数至多 $s$ 项非零，平方误差的期望至多 $8s\lambda^2+8\sigma^2/(\sqrt{2\pi}\,u^3)$。

**证明。** 由 (6.3) 和 $(a+b)^2\le2a^2+2b^2$，在 (6.1) 的和中，只需另控制 $2\sum_j \mathbb E(|\eta_j|-\lambda)_+^2$。对标准正态，
$$
\mathbb E(|Z|-u)_+^2
=2\varphi(u)\int_0^\infty y^2 e^{-uy-y^2/2}\,dy
\le\frac{4\varphi(u)}{u^3},
$$
末步删除 $e^{-y^2/2}\le1$，并两次分部积分计算 $\int_0^\infty y^2e^{-uy}\,dy=2/u^3$。乘 $\sigma^2$，再对 $N$ 个坐标相加及乘前面的 $2$，即得第二项，因为 $N\varphi(u)=1/\sqrt{2\pi}$。当至多 $s$ 项真系数非零，第一项至多 $8s\lambda^2$。证毕。

**例 6.3（阈值没有识别出一个真实信号的全部结构）。** 若 $\lambda=2$，读到两个系数 $5,-1$，硬阈值给 $(5,0)$，软阈值给 $(3,0)$。若真实系数为 $(3,0)$，这次软阈值恰好复原；若真实系数为 $(5,0)$，这次硬阈值更准。式 (6.7) 控制的是重复观测下的平均平方损失，不保证软阈值在每份记录上优于硬阈值，也没有证明这个阈值对每个信号都是最佳的。表面同样平滑的输出，可以有不同的偏差来源。

如果噪声不是同方差白噪声，正交变换虽仍保能量，却未必保独立。可以从系数的边缘方差定阈值，但不能在没有核对协方差的情况下把原来的白噪声概率解释搬过来。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（不同惩罚，不同阈值）。** 证明最小化 $\tfrac12(y-u)^2+\tfrac12\lambda^2\mathbf1_{\{u\ne0\}}$ 会得到硬阈值规则，并说明 $|y|=\lambda$ 时有几个最小点。取 $\lambda=2$，在 $y=-3,0,2,5$ 四点比较硬、软输出。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（平均值不做阈值）。** 取 $N=16$ 的分满层数的 Haar 变换，真实信号在下标 $0,\ldots,7$ 取 $0$、在 $8,\ldots,15$ 取常数 $A\ne0$。说明有几个真细节非零，若保留观测到的最粗尺度系数、只对细节做 (6.5) 的阈值，给出相应的总期望平方误差上界。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（只有噪声时，有几项误留）。** 取 $f=0$，用 (6.5) 对所有坐标阈值。对给定 $N$、$u$，写出保留的非零系数的个数分布和至少留一项的概率，并用 (6.6) 中的尾估计给概率上界。从中说明哪一步用到了独立性。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（不同方差经过两点 Haar）。** 设两个观测误差独立、中心化高斯，方差分别为 $\sigma_1^2$、$\sigma_2^2$。求 Haar 和通道、差通道误差的方差与协方差，说明何时可以把它们视为独立。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（各坐标用各自的阈值）。** 假设 $\eta_j$ 的边缘分布为 $N(0,\sigma_j^2)$、各 $\sigma_j>0$，不要求独立。给定 $\delta\in(0,1)$，取 $\lambda_j=\sigma_j\sqrt{2\log(2N/\delta)}$。证明以至少 $1-\delta$ 的概率，逐坐标软阈值的平方误差总和至多为 $\sum_j\min\{\theta_j^2,4\lambda_j^2\}$。可使用正态矩生成函数作双侧尾界。

</div>
