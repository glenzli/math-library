# 第四十五章　比较一组相关高斯读数时，为什么只看两两增量的方差就能限制最大值

给定同一个标准高斯向量，沿多条方向作内积，所得读数通常彼此相关。若要估计它们的最大值，逐个检查方差只会得到一个引入总方向数的上界；而在方向密集且相似时，这个上界可能非常松。本章从平滑最大值函数出发，通过高斯插值把最大值的比较化成两两增量方差的比较。正因为相关结构在这个计算中以距离的形式出现，我们可以从几何点集的分离尺度推出高斯宽度的下界。这为下一章从多尺度覆盖推出反向上界准备了必要工具。

## 45.1 有限高斯族和平滑最大值

设 $X=(X_1,\ldots,X_N)$ 与 $Y=(Y_1,\ldots,Y_N)$ 都是有限中心高斯向量。协方差矩阵分别为 $\Sigma_X,\Sigma_Y$，允许退化。比较的是各自边缘分布，可以先在独立的两个概率空间上实现为独立随机向量。

对 $\beta>0$，定义平滑最大值

$$
 f_\beta(z)=\beta^{-1}\log\left(\sum_{i=1}^N e^{\beta z_i}\right).
$$

它满足

$$
 \max_i z_i\le f_\beta(z)\le\max_i z_i+\frac{\log N}{\beta}.
 \tag{45.1}
$$

这由指数和夹在最大指数与 $N$ 倍最大指数之间直接得到。令 $p_i(z)=e^{\beta z_i}/\sum_j e^{\beta z_j}$，则

$$
 \partial_i f_\beta=p_i,\qquad
 \partial_{ij}f_\beta=\beta(p_i\delta_{ij}-p_ip_j),\qquad \sum_i p_i=1.
 \tag{45.2}
$$

这些一、二阶导数均有界；$f_\beta$ 增长至多线性，因而后面微分期望与极限都有适当可积控制。

## 45.2 高斯分部积分与插值微分

对于标准一维高斯 $g$，分部积分给 $\mathbb E[g\phi(g)]=\mathbb E[\phi'(g)]$。对有界一阶导数且至多线性增长的函数，这由高斯密度导数为 $-x$ 倍密度及无穷远边界项消失得到。若 $X$ 是中心高斯向量、协方差为 $\Sigma$，可以表示 $X=Bg$，$\Sigma=BB^T$，其中 $g$ 是某个标准高斯向量。逐坐标分部积分，即使 $B$ 不可逆也成立：

$$
 \mathbb E[X_i\phi(X)]=\sum_j\Sigma_{ij}\mathbb E[\partial_j\phi(X)].
 \tag{45.3}
$$

另取独立 $X,Y$，令 $Z_t=\sqrt t\,X+\sqrt{1-t}\,Y$，$0\le t\le1$。

**引理 45.1（高斯插值微分）。** 对上述 $f_\beta$，在 $0<t<1$ 有

$$
 \frac d{dt}\mathbb E f_\beta(Z_t)
 =\frac12\sum_{i,j}(\Sigma_X-\Sigma_Y)_{ij}
 \mathbb E[\partial_{ij}f_\beta(Z_t)].
 \tag{45.4}
$$

**证明。** 在 $t$ 的任意内部紧区间，$f_\beta$ 的一阶导数有界，$dZ_t/dt$ 的范数由可积的 $|X|+|Y|$ 乘常数控制，故可以在期望内求导。所得各项为 $\mathbb E[\partial_i f_\beta(Z_t)X_i]/(2\sqrt t)$ 和 $-\mathbb E[\partial_i f_\beta(Z_t)Y_i]/(2\sqrt{1-t})$。条件于 $Y$，由 (45.3) 及链式导数，首项等于 $\frac12\sum_j(\Sigma_X)_{ij}\mathbb E[\partial_{ij}f_\beta(Z_t)]$；另一项对称得到负符号。求和即得。期望对 $t=0,1$ 也连续（由有界梯度和 $Z_t$ 在 $L^1$ 中连续），因此在内部验证导数符号即可比较两端。证毕。

## 45.3 Sudakov–Fernique 型最大值比较

**定理 45.2（增量方差比较）。** 若对所有指标 $i,j$，

$$
 \mathbb E(X_i-X_j)^2\ge\mathbb E(Y_i-Y_j)^2,
 \tag{45.5}
$$

则 $\mathbb E\max_i X_i\ge\mathbb E\max_i Y_i$。

**证明。** 写 $C=\Sigma_X-\Sigma_Y$。用 (45.2) 代入 (45.4)，并注意 $\sum_i p_i=1$，得

$$
 \begin{aligned}
 \frac d{dt}\mathbb E f_\beta(Z_t)
 &=\frac{\beta}{2}\mathbb E\left[\sum_i C_{ii}p_i-\sum_{i,j}C_{ij}p_ip_j\right]\\
 &=\frac\beta4\mathbb E\sum_{i,j}p_ip_j(C_{ii}+C_{jj}-2C_{ij})\ge0.
 \end{aligned}
$$

后一符号来自 (45.5)，因为括号内是两个增量方差之差。由端点连续性得到 $\mathbb E f_\beta(X)\ge\mathbb E f_\beta(Y)$。再令 $\beta\to\infty$，由 (45.1) 的一致误差界得到最大值比较。证毕。

这个比较不要求各读数本身的方差相同。例如若给整组 $Y_i$ 同时加上独立中心高斯随机变量，增量方差不变，最大值的期望也不变。这里真正进入的是相关读数之间的差，而不是它们各自的均方值。

## 45.4 高斯宽度和独立最大值的下界

对非空有界紧集 $T\subset\mathbb R^d$，标准高斯 $g\sim\mathcal N(0,I_d)$，定义

$$
 w(T)=\mathbb E\sup_{x\in T}\langle g,x\rangle.
 \tag{45.6}
$$

该上确界为紧集的支撑函数，有限且连续于 $g$，期望可积。平移 $T$ 只给上确界加上中心随机变量 $\langle g,v\rangle$，故宽度不变。由于可以固定 $T$ 中任一点作下界，$w(T)\ge0$。将集合缩放正数 $r$，则宽度乘 $r$。

有限方向点集 $x_i$ 的读数 $X_i=\langle g,x_i\rangle$ 恰满足

$$
 \mathbb E(X_i-X_j)^2=\|x_i-x_j\|_2^2.
 \tag{45.7}
$$

所以在几何距离较大的点集上，可与独立高斯向量比较。为此需要一个独立最大值的普适下界。

**引理 45.3（独立高斯最大值下界）。** 存在绝对常数 $c_0>0$，使标准独立 $g_1,\ldots,g_N$ 对 $N\ge2$ 满足

$$
 \mathbb E\max_i g_i\ge c_0\sqrt{\log N}.
 \tag{45.8}
$$

**证明。** 令 $a=\tfrac12\sqrt{\log N}$。由标准高斯密度单调性，$p=\mathbb P(g_1\ge a)\ge(2\pi)^{-1/2}e^{-(a+1)^2/2}$，因为可以只在区间 $[a,a+1]$ 积分。又 $(a+1)^2/2\le a^2+1$，故 $p\ge (e\sqrt{2\pi})^{-1}N^{-1/4}$。将样本分为大小 $k=\lfloor N/2\rfloor$ 的第一组与其余第二组，$k\ge N/3$；第一组至少有一项 $\ge a$ 的概率至少为 $1-e^{-kp}\ge\eta$，其中 $\eta=1-\exp(-1/(3e\sqrt{2\pi}))>0$。第二组至少有一项 $\le0$ 的概率至少一半，且两组独立。所以全体的最大值减最小值至少为 $a$ 的概率不低于 $\eta/2$。由高斯取负的对称性，
$\mathbb E\max_i g_i=\frac12\mathbb E(\max_i g_i-\min_i g_i)\ge a\eta/4=(\eta/8)\sqrt{\log N}$。取 $c_0=\eta/8$ 即得。证毕。

使用极差的技巧避免了最大值本身仍可能为负时直接将期望下界写作正阈值乘概率的漏洞。

**推论 45.4（Sudakov 下界）。** 若 $T$ 中包含 $N\ge2$ 个彼此距离至少 $\varepsilon>0$ 的点，则

$$
 \boxed{w(T)\ge\frac{c_0}{\sqrt2}\varepsilon\sqrt{\log N}.}
 \tag{45.9}
$$

**证明。** 取这些点的读数 $X_i=\langle g,x_i\rangle$，另取 $Y_i=(\varepsilon/\sqrt2)g_i$，其中 $g_i$ 独立标准高斯。对不同指标，$\mathbb E(Y_i-Y_j)^2=\varepsilon^2$，而 (45.7) 的原增量方差至少为 $\varepsilon^2$；同指标两者都为零。由定理 45.2，原宽度不小于 $\mathbb E\max_iY_i$，再用 (45.8) 即得。证毕。

这个结论是尺度和分离个数共同决定的下界。它并没有声称对任意几何点集宽度都正好是一个单尺度公式；下一章将以多尺度覆盖来捕捉这种区别。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 取 $N=2,z=(0,a)$，写出 $f_\beta(z)$，并验证它与真正最大值之差在 $[0,\log2/\beta]$ 内。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 若 $Z$ 为中心高斯随机变量且与 $X$ 独立，证明将同一个 $Z$ 加到全组所有 $X_i$ 后，增量方差与最大值期望均不变。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 取 $T=\{-v,v\}$，求其高斯宽度的精确值；比较与 (45.9) 的下界。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 令 $X_1=g,X_2=-g$，而 $Y_1=h_1,Y_2=h_2$ 为独立标准高斯。利用增量方差比较判断哪组最大值期望更大，并直接算两个期望。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** $T\subset\mathbb R^d$ 包含 $d$ 个标准坐标单位向量。求这些点两两分离距离，写出由 (45.9) 得到的下界，并解释当 $d=1$ 时为何不能套用 $N\ge2$ 的结论。

</div>
