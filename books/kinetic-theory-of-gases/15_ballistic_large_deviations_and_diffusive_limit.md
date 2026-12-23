# 第十五章　一条异常快的轨迹，要付出怎样的概率代价

双速粒子在长时间里通常走出扩散量级的位移，但也有很少数一路偏向一侧，走到与时间同阶的距离。只用中心附近的高斯曲线去估计这些轨迹，常常会漏掉真正的指数代价。上一章的点源分布甚至在最快的两条轨迹上有原子。本章通过指数倾斜找出整个速度区间上的代价，最后再回到中心的高斯尺度。

## 15.1 将位移的指数矩化成两维矩阵

仍从零出发，初始速度两侧等权，速率 $v>0$、翻转率 $\lambda>0$。对实 $\theta$，定义 $u_\pm(t)=\mathbb E[e^{\theta X_t}\mid\epsilon_0=\pm1]$。在第一个小时间段先按当前速度走，再按该段结束时的符号续跑，得到
$$
\binom{\dot u_+}{\dot u_-}
=\begin{pmatrix}v\theta-\lambda&\lambda\\
\lambda&-v\theta-\lambda\end{pmatrix}
\binom{u_+}{u_-},\qquad u_\pm(0)=1.
$$
加回 $\lambda I$ 后矩阵的平方等于 $D(\theta)^2 I$，其中 $D(\theta)=\sqrt{\lambda^2+v^2\theta^2}$。将矩阵指数按偶次和奇次幂分开，并对初态取等权平均，得到
$$
M_t(\theta):=\mathbb E e^{\theta X_t}
=e^{-\lambda t}\bigl(\cosh(tD)+(\lambda/D)\sinh(tD)\bigr).
$$
最大指数项前的系数是 $(1+\lambda/D)/2>0$，所以 $\psi(\theta):=\lim_{t\to\infty} t^{-1}\log M_t(\theta)=D(\theta)-\lambda$。

## 15.2 从指数估计得到全区间的大偏差率

**定理 15.1（时间平均速度的大偏差）。** 令 $Z_t=X_t/t$，其时间尺度 $t$ 的速率函数是
$$
I(w)=\begin{cases}
\lambda\left(1-\sqrt{1-w^2/v^2}\right),&|w|\le v,\\
+\infty,&|w|>v.
\end{cases}
$$
具体地，任意闭集 $F$ 的 $t^{-1}\log\mathbb P(Z_t\in F)$ 上极限至多 $-\inf_F I$，任意开集 $G$ 的对应下极限至少 $-\inf_G I$。

**证明。** 先最大化 $\theta w-\psi(\theta)$。对 $|w|<v$，令导数为零得 $\theta_w=\lambda w/(v\sqrt{v^2-w^2})$，代入即得 $I(w)$。$|w|=v$ 时，同号的 $\theta$ 趋于无穷使此量趋于 $\lambda$，且它不可能更大；超过速度上限时取同样极限则给无穷。由指数 Markov 界，若 $|Z_t-w|<\delta$，有 $\theta Z_t\ge\theta w-|\theta|\delta$，所以
$$
\mathbb P(|Z_t-w|<\delta)\le M_t(\theta)e^{-t(\theta w-|\theta|\delta)} .
$$
对闭集仅需考虑紧集 $F\cap[-v,v]$。若它非空，在每一点 $w$ 选有限的 $\theta$，让 $\theta w-\psi(\theta)$ 至少为 $\inf_F I$ 减一个任意小误差，再缩小速度邻域保持该误差界。用有限个邻域覆盖，上界的有限项求和不改变指数速率，令误差趋零即可。若交为空，概率为零。

对开集内一点 $|w|<v$，取 $\theta=\theta_w$，并用密度比 $e^{\theta X_t}/M_t(\theta)$ 定义倾斜概率。在此概率下，$Z_t$ 超过 $w+\delta$ 的指数上界是 $\psi(\theta+s)-\psi(\theta)-s(w+\delta)$，其中 $s>0$。取足够小的 $s$，由 $\psi'(\theta)=w$ 知它严格负；下尾用负的 $s$ 同样得到。于是小邻域在倾斜概率下趋于一。换回原概率，该邻域至少有
$$
M_t(\theta)e^{-t(\theta w+|\theta|\delta)}
\mathbb P_\theta(|Z_t-w|<\delta).
$$
令 $\delta$ 缩小，给下界 $-I(w)$。若开集含边缘 $w=\pm v$，上一章的端点原子恰给下界 $-\lambda$。对开集各点择优取界，就是所求下界。

这说明最快的轨迹并非连续密度估计的例外噪声：端点所在的指数代价和有限时间无换向的精确概率一致。对于中心的典型涨落，则要用另一种归一化。

**推论 15.2（扩散尺度）。** $X_t/\sqrt t$ 趋于均值零、方差 $v^2/\lambda$ 的正态分布。

**证明。** 将 $\theta=s/\sqrt t$ 代入精确矩母函数。此时 $D=\lambda+v^2s^2/(2\lambda t)+O(t^{-2})$，正指数项的前因子趋于一、负指数项衰减，于是 $\mathbb E e^{sX_t/\sqrt t}\to\exp(v^2s^2/(2\lambda))$。这是在零点邻域有限的正态矩母函数，由矩母函数连续性定理得结论。也可从 $I(w)=\lambda w^2/(2v^2)+O(w^4)$ 读取与该方差一致的中心曲率，但曲率本身不是中心极限定理的证明。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 检查精确矩母函数在 $\theta=0$ 等于一，再按 $\theta$ 求二阶项，核对第十四章的方差。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 求事件 $X_t/t\ge v/2$ 的指数率，分别说清用哪一个闭集和开集得两个方向的界。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 比较事件 $X_t/t=v$ 与 $X_t/t>v$ 的概率，并核对值域端点的速率取值。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 要让平均速度在倾斜分布下集中到 $v/2$，应使用怎样的 $\theta$？若目标换成 $-v/2$ 呢？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 用二阶 Taylor 近似得到的抛物线代价，在 $w=v$ 给出什么值？解释为什么这个估算在传播前缘是错的。

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
