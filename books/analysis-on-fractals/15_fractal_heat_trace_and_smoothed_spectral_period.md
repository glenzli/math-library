# 第十五章　热迹会把跳跃磨平，却不会把周期抹掉

频率计数会在同一个频率突然跨过许多特征形状。测热量的方式不一样：它没有一条硬阈值，而是让每个频率按指数权重贡献一部分。直觉上，尖锐的跳跃会被这种平均磨平；但跳跃承载的重复尺度是否也会一起消失，并不显然。本章精确写出这个平均，把计数轮廓转成一条光滑曲线，再逆向证明：如果热迹的领先系数没有波动，那么原来的计数轮廓也不可能有跳跃。

## 15.1 先把有界计数误差传给热迹

沿用第九章的热迹 $Z(t)=\sum_j e^{-t\lambda_j}$（$t>0$）。第十四章的 $F$ 满足 $0\le F-N\le3/2$。定义只保留该计数轮廓的热迹
$$
Z_F(t)=t\int_0^\infty e^{-t\Lambda}F(\Lambda)\,d\Lambda.
$$
积分存在，因为 $F(\Lambda)\le C\Lambda^\alpha$。用（9.5）与 $t\int_0^\infty e^{-t\Lambda}d\Lambda=1$，立即得
$$
0\le Z_F(t)-Z(t)\le\tfrac32 .
\tag{15.1}
$$
变量换成 $5\Lambda$，再用 $F(5\Lambda)=3F(\Lambda)$，得 $Z_F(5t)=Z_F(t)/3$，因此 $t^\alpha Z_F(t)$ 在时间按五倍缩放后恢复原值。

**命题 15.1（读到的周期轮廓）。** 写 $\ell=\log5$，$s=\log(1/t)$，令 $Q(s)=e^{-\alpha s} Z_F(e^{-s})$。则 $Q$ 有周期 $\ell$，光滑、严格为正且有正下界，并有
$$
\begin{aligned}
Q(s)&=\int_0^\infty e^{-r}r^\alpha P(s+\log r)\,dr,\\
t^\alpha Z(t)&=Q(\log(1/t))+O(t^\alpha)\qquad(t\downarrow0).
\end{aligned}
\tag{15.2}
$$

**证明。** 第一式从 $r=t\Lambda$ 和 $F(\Lambda)=\Lambda^\alpha P(\log\Lambda)$ 得出，第二式就是（15.1）。周期性可见于积分式，$P$ 的正下界经过正核积分仍给正下界。$Z_F$ 可以任意次对 $t$ 微分：在任何紧的正时间区间上，被积函数各阶导数，都由一个关于 $\Lambda$ 的多项式增长因子乘一个固定指数衰减控制，因此可以在积分内微分。复合换元使 $Q$ 光滑。这里并没有把跳跃的 $P$ 当成可微函数；平滑来自核。关于更一般自相似集的热迹渐近以及比（15.1）更细的余项，可参见 [Kajino 的原论文](https://www.kurims.kyoto-u.ac.jp/~nkajino/preprints/SPFSC20a.pdf)。

## 15.2 为什么光滑了仍不能成为常数

**定理 15.2（领先热迹系数确有波动）。** $Q$ 不是常数。因此 $t^\alpha Z(t)$ 在 $t\downarrow0$ 时没有极限，但沿任一固定比例的时间序列 $t_j=e^{-s}5^{-j}$，它收敛到 $Q(s)$。

**证明。** 若 $Q$ 恒为常数 $c$，则 $Z_F(t)=c\,t^{-\alpha}$ 对每个 $t>0$ 都成立。而以
$$
F_0(\Lambda)=\frac{c}{\Gamma(1+\alpha)}\,\Lambda^\alpha,\qquad
\Gamma(1+\alpha)=\int_0^\infty e^{-r}r^\alpha\,dr
$$
代入 $Z_F$ 的积分也产生同一个量。故 $D(\Lambda)=F(\Lambda)-F_0(\Lambda)$ 满足 $\int_0^\infty e^{-t\Lambda}D(\Lambda)\,d\Lambda=0$ 对所有 $t>0$ 成立。

取 $t=j+1$（$j$ 为非负整数），令 $x=e^{-\Lambda}$，得
$$
\int_0^1 x^j D(-\log x)\,dx=0 .
$$
函数 $D(-\log x)$ 在 $(0,1)$ 可积，因为 $D(\Lambda)$ 被常数乘 $\Lambda^\alpha$ 控制。由多项式在 $[0,1]$ 上一致逼近连续函数，积分对任意连续测试函数都为零。若某个 $\Lambda_0>0$ 上 $D(\Lambda_0)\ne0$，右连续性会给它右侧一个同号且远离零的区间。在该区间对应的 $x$ 区间内放一个非零、非负的连续测试函数，所得积分必非零，矛盾。所以 $F$ 与连续幂函数 $F_0$ 逐点相等，这与定理 14.2 的跳跃矛盾。最后一句由（15.2）的余项趋零及 $Q$ 的周期性直接得到；两个不同的相位便给不同的子列极限。

## 15.3 哪些周期成分受平均影响最大

记 $\widehat P_k$ 为周期 $\ell$ 内按 $e^{-2\pi i k s/\ell}$ 计算的 Fourier 系数，$\widehat Q_k$ 同理。由（15.2）、Fubini 定理和对 $s$ 的平移，有
$$
\widehat Q_k=\widehat P_k\,\int_0^\infty e^{-r}r^{\alpha+i\omega_k}\,dr,\qquad
\omega_k=2\pi k/\ell .
\tag{15.3}
$$
右边积分在 $r=e^v$ 后是核 $K(v)=\exp((1+\alpha)v-e^v)$ 的振荡积分。$K$ 的每阶导数都等于 $K$ 乘 $e^v$ 的一个多项式，因此可积，且各阶导数趋零于两端。反复分部积分给任意整数 $p\ge1$ 的上界 $C_p|\omega_k|^{-p}$（当 $k\ne0$）。所以热权重对高序号谐波会强烈压低；它把谱跳跃磨平，却不能把整个非恒定轮廓变成常数。不要把这种平滑和给某一频率强行去掉重数混为一谈。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 将 $Z_F(t)$ 写为对 $F$ 的 Stieltjes 积分，说明 $Z_F'(t)<0$，并推导 $Z_F'(5t)$ 与 $Z_F'(t)$ 的关系。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 对练习 14.2 的模型谱写出热迹及其领先热迹 $Z_{F_{\mathrm{mod}}}(t)$ 的级数，证明二者的差至多 $1/2$。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 设模型轮廓 $P(s)=1+\varepsilon\cos(2\pi s/\ell)$。给出保证 $F(\Lambda)=\Lambda^\alpha P(\log\Lambda)$ 严格单调的条件，并写出热轮廓 $Q$。当 $\varepsilon$ 非零且满足条件，证明其余弦和正弦项不可能同时消失。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 求 $Z(5t)/Z(t)$ 在 $t\downarrow0$ 的极限。推广到 $c>0$，证明 $Z(ct)/Z(t)$ 有极限当且仅当 $\log c$ 是 $Q$ 的一个周期，并算出存在时的值。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 设 $0\le F-N\le B$。证明 $|Z_F'(t)-Z'(t)|\le 2B/(et)$，然后写出 $-t^{\alpha+1}Z'(t)$ 的领先周期轮廓。

</div>
