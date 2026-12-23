# 第十七章　样本协方差的主方向，到底和尖峰有多近

找到了最显眼的方向，不等于找到了原来的方向。当样本和变量一样多时，即使总体沿某轴的方差是背景的三倍，样本第一主成分也可能只在那条轴上留下约一半的平方投影。本章计算这个比例。上章把样本协方差换成一个加法秩一矩阵来读特征值，这一步不能直接拿来读向量：两个矩阵的非零特征值一样，特征向量却要经过一次变换。把变换写出来后，重叠只依赖上章的两个方向谱读数。它们的不同分工，也解释了为什么谱顶偏移很小的时候，方向重叠的大小不能仅凭那个偏移量判断。

## 17.1　把向量变换回样本坐标

沿用[第十六章](16_spiked_sample_covariance_outlier.md)的 $S,\widetilde S,W,\Sigma,T,w,u,\theta,\lambda_n,g_n,H_n$。取 $S$ 的单位顶端特征向量 $\widehat u$，用平方重叠 $c_n=|\langle \widehat u,u\rangle|^2$ 比较两条轴，避免特征向量的正负号问题。几乎必然 $\lambda_n>\lambda_1(W)$，对应的特征空间是一维的：由秩一特征方程，每个非零解都与 $(\lambda_n I-W)^{-1}w$ 共线。

**命题 17.1（有限维平方重叠）。** 几乎必然成立
$$
c_n
=\frac{(1+\theta)g_n(\lambda_n)^2}{\lambda_n H_n(\lambda_n)}
=\frac{1+\theta}{\lambda_n\theta^2 H_n(\lambda_n)}.
\tag{17.1}
$$

**证明。** 上章的特征方程给出 $\widetilde S$ 的单位顶端特征向量（任选整体正负号）
$$
v=\frac{(\lambda_n I-W)^{-1}W^{1/2}u}{\sqrt{H_n(\lambda_n)}}.
$$
由 $ST=T\widetilde S$ 和 $\|Tv\|^2=v^\mathsf T\widetilde S v=\lambda_n$，可取 $\widehat u=Tv/\sqrt{\lambda_n}$。用 $u^\mathsf T\Sigma^{1/2}=\sqrt{1+\theta}\,u^\mathsf T$ 后，
$$
u^\mathsf T Tv=\sqrt{1+\theta}\;
\frac{u^\mathsf T W(\lambda_n I-W)^{-1}u}{\sqrt{H_n(\lambda_n)}}.
$$
平方并除以 $\lambda_n$ 得第一式；再由 $\theta g_n(\lambda_n)=1$ 得第二式。这个映射不要求 $W$ 可逆，也不要求 $\Sigma$ 与 $W$ 可交换。

**例 17.2（相同特征值，角度不同）。** 若 $W=\operatorname{diag}(2,0)$、$u=(1,1)^\mathsf T/\sqrt2$、$\theta=1$，则 $w=e_1$，$\widetilde S=\operatorname{diag}(3,0)$，其顶端方向 $e_1$ 与 $u$ 的平方重叠为 $1/2$。$S$ 的顶端方向却由 $\Sigma^{1/2}e_1$ 归一化得到，它沿 $u$ 的分量被乘 $\sqrt2$，沿 $u^\perp$ 的分量不变，所以平方重叠为 $2/3$。这两个数字不能互换。

## 17.2　过了阈值，平方重叠才有正极限

**定理 17.3（高斯样本协方差的方向相变）。** 若 $p/n\to\gamma\in(0,\infty)$，且 $\theta>0$ 固定，则
$$
c_n\xrightarrow{\mathbb P} c_\gamma(\theta)=
\begin{cases}
0,&0<\theta\le\sqrt\gamma,\\[3pt]
\dfrac{1-\gamma/\theta^2}{1+\gamma/\theta},&\theta>\sqrt\gamma .
\end{cases}
\tag{17.2}
$$

**证明。** 记 $b=(1+\sqrt\gamma)^2$。先设 $\theta>\sqrt\gamma$，并令 $z_*=(1+\theta)(1+\gamma/\theta)>b$。在 $z>\lambda_1(W)$ 上，$H_n(z)$ 由非负权重的各项 $x/(z-x)^2$ 相加而成，因此单调不增。取固定 $\varepsilon>0$ 使 $z_*-\varepsilon>b$。以趋于一的概率，$\lambda_n$ 落在 $z_*\pm\varepsilon$ 之间，且这对端点都在样本谱右侧，所以
$$
H_n(z_*+\varepsilon)\le H_n(\lambda_n)\le H_n(z_*-\varepsilon).
$$
两端可用固定 $z$ 的收敛，再让 $\varepsilon\downarrow0$，由 $H$ 在 $z_*$ 连续得 $H_n(\lambda_n)\to H(z_*)$ 依概率。对上章 $z=1+\gamma+g^{-1}+\gamma g$ 求导，在 $z_*$ 处用 $g(z_*)=1/\theta$，得到
$$
H(z_*)=-g'(z_*)=\frac{1}{\theta^2-\gamma}.
$$
将此和 $z_*$ 代入 (17.1)，约去 $1+\theta$，便得正的极限。

若 $0<\theta\le\sqrt\gamma$，取任意固定 $\delta>0$。由上章顶点极限，以趋于一的概率有 $\lambda_1(W)<\lambda_n\le b+\delta$，所以 $H_n(\lambda_n)\ge H_n(b+\delta)$。右边趋于 $H(b+\delta)$；当 $\delta\downarrow0$ 时 $g(b+\delta)\uparrow1/\sqrt\gamma$，故 $H(b+\delta)=[g(b+\delta)^{-2}-\gamma]^{-1}\to\infty$。对任何固定上限，先选足够小的 $\delta$，再取 $n\to\infty$，就得 $H_n(\lambda_n)\to+\infty$ 依概率。因为 $\lambda_n\to b>0$，(17.1) 给出零重叠极限。整个证明没有在离随机谱极近的移动点上直接使用固定点的变换收敛。

## 17.3　怎样读相变曲线

**例 17.4（谱隙刚打开时）。** 记 $r=\sqrt\gamma$，设总体尖峰 $\theta=r+s,\ s>0$。代入定理得到
$$
z_*-b=\theta+\frac{\gamma}{\theta}-2r=\frac{s^2}{r+s},\qquad
c_\gamma(r+s)=\frac{s(2r+s)}{(r+s)(r+r^2+s)}.
\tag{17.3}
$$
固定 $r>0$ 后再让 $s\downarrow0$，前者是二阶，后者以 $2s/[r(1+r)]$ 为一阶主项。也就是说，“谱顶高出边界多少”与“方向对准多少”不能用同一条线近似。这里先对固定总体尖峰做大维极限，再展开极限曲线，不说明样本大小有限时阈值附近的随机波动。

**例 17.5（把方向误差写成矩阵距离）。** 用 $P=uu^\mathsf T$ 和 $\widehat P=\widehat u\widehat u^\mathsf T$ 表示两条轴时，
$$
\|\widehat P-P\|_{\mathrm F}^2
=\operatorname{tr}(\widehat P^2)+\operatorname{tr}(P^2)-2\operatorname{tr}(\widehat PP)
=2(1-c_n).
$$
例如 $\gamma=1,\ \theta=2$ 时样本谱顶趋于 $9/2$，但这个方向误差仍趋于 $1$。只以 $\lambda_n$ 判断“找到了信号”会遗漏这部分角度误差。反过来，本章的 $c_n\to0$ 只说**样本协方差**的第一主方向在该模型下渐近不对齐，不是在所有估计方法或有额外先验的模型上宣布不可能恢复。

总体尖峰的样本特征结构可参见 [Paul（2007）](https://www3.stat.sinica.edu.tw/statistica/j17n4/j17n418/j17n418.html)。本章在一个固定的正尖峰与高斯白噪声背景下给出了上述公式的推导。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 若 $\gamma=1,\theta=2$，算出顶点、平方重叠和投影平方误差的极限。当把 $\widehat u$ 换成 $-\widehat u$，三个答案会不会变？

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 取 $\gamma=4,\theta=3$，求顶点与白噪声的极限间隙以及平方重叠。说明为何样本协方差有大量零特征值不妨碍这两个结论。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 固定 $\gamma>0$，用 (17.3) 算出样本顶点极限作为 $\theta$ 的函数在 $\sqrt\gamma$ 的左右一阶导数和左右二阶导数。再算平方重叠极限的左右一阶导数。为何不能把这些导数当成临界窗口中的样本误差？

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 沿用练习 16.1 的 $W,u,\theta$，分别算出 $\widetilde S$ 和 $S$ 的顶端特征向量与 $u$ 的平方重叠，并用 (17.1) 复核后者。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 固定 $\theta>0$，先按本章取大维极限，然后令 $\gamma\downarrow0$。求样本顶点极限和平方重叠极限的值，另算 $1-c_\gamma(\theta)$ 的首项。为何这不是对任意 $p_n/n\to0$ 的联合极限定理？

</div>
