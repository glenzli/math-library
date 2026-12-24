# 第十九章　正弦模态的涨落与线段排斥混合时间

从最左配置出发，正弦高度在初时与平衡均值差得很远。在一个谱隙时间内，这个偏移只缩小一个固定倍数，并不会立刻被涨落淹没。要把这个想法变成混合下界，需要既算出初始偏移，又给出随时间的方差上界。本章完成这两个量的比较，然后用上一章的耦合给出上界。

## 19.1 初始偏移恰好有一个闭式

沿用[第十八章](18_segment_exclusion_height_coupling_and_spectral_gap.md)的 $\theta=\pi/N$、$\lambda=2(1-\cos\theta)$、$a_j=\sin(j\theta)$ 和正弦高度 $F$。当把对高度的加权和换成对占据数的加权和时，定义格点权重
$$
b_i=\frac{\cos((i-\tfrac12)\theta)}{2\sin(\theta/2)}
\qquad (1\le i\le N).
$$
它们与边上的正弦权重有不同身份，满足 $b_i-b_{i+1}=a_i$ 和 $b_{N+1-i}=-b_i$。

**命题 19.1（极端偏移量）。** 设 $\rho=k/N$。则
$$
F(\eta)=\sum_{i=1}^N b_i(\eta_i-\rho),\qquad
F(\eta^{\mathrm{L}})=\frac{\sin(k\theta)}{\lambda},\qquad
F(\eta^{\mathrm{R}})=-\frac{\sin(k\theta)}{\lambda}.
\tag{19.1}
$$

**证明。** 写 $a_j=b_j-b_{j+1}$，对中心化高度求和分部，边界高度皆为零；留下的是 $b_i$ 乘前缀的差分 $\eta_i-\rho$。$\sum_i b_i=0$，所以最左配置给出 $\sum_{i=1}^k b_i$。恒等式
$$
2\sin(\theta/2)\cos((i-\tfrac12)\theta)=\sin(i\theta)-\sin((i-1)\theta)
$$
使这项和望远镜消去，剩 $\sin(k\theta)/(4\sin^2(\theta/2))=\sin(k\theta)/\lambda$。最右配置由反射得到，而反射使各 $b_i$ 变号。故两端高度距离 $D_0$ 正好是 $2\sin(k\theta)/\lambda$。

## 19.2 一次跳动只改变一项正弦权重

定义瞬时平方跳幅
$$
\Gamma_F(\eta)=\mathcal L(F^2)(\eta)-2F(\eta)\mathcal L F(\eta).
$$

**命题 19.2（非平衡方差界与平稳方差）。** 令
$$
B=\frac{\min\{N/2,\ 2k,\ 2(N-k)\}}{2\lambda}.
$$
对任意确定初态和任一 $t\ge0$，有
$$
\operatorname{Var}_\eta(F(\eta_t))\le B(1-e^{-2\lambda t}),\qquad
\operatorname{Var}_\nu F=\frac{k(N-k)}{2\lambda(N-1)}\le B .
\tag{19.2}
$$

**证明。** 从（18.1）直接展开平方，每个非平凡交换只改变 $H_j$ 一格，$F$ 的增量是 $a_j$ 或 $-a_j$。于是
$$
\Gamma_F(\eta)=\sum_{j=1}^{N-1}a_j^2\,\mathbf1_{\{\eta_j\ne\eta_{j+1}\}}.
\tag{19.3}
$$
平方权重总和为 $N/2$：由 $\sin^2(j\pi/N)=(1-\cos(2j\pi/N))/2$，对 $0\le j<N$ 求和并用非平凡 $N$ 次单位根的和为零。每条活跃边有一个粒子端点、一个空位端点，每个端点最多接两边。再用 $a_j^2\le1$，得到 $\Gamma_F(\eta)\le \min\{N/2,2k,2(N-k)\}$。

由 $\mathcal L F=-\lambda F$，有限链的期望方程给出
$$
\frac{d}{dt}\mathbb E_\eta F(\eta_t)^2
=-2\lambda \mathbb E_\eta F(\eta_t)^2+\mathbb E_\eta\Gamma_F(\eta_t).
$$
平均的平方也按指数 $-2\lambda$ 衰减，从前式减掉它可知，方差满足同一个一阶方程且初值为零。乘积分因子 $e^{2\lambda t}$ 并用 $\Gamma_F$ 的上界，即得非平衡方差界。

平稳时 $\nu(F)=0$。令上式左端为零，有 $2\lambda\operatorname{Var}_\nu F=\mathbb E_\nu\Gamma_F$。在均匀 $k$ 粒子配置中，一条指定边的左点有粒子而右点无粒子的概率是 $k(N-k)/(N(N-1))$；另一方向一样。代入（19.3），再用 $\sum_j a_j^2=N/2$，得到平稳方差的精确值。它同时小于等于 $B$。

精确平稳方差不能直接用来估计任意初态的早期波动；上面先分别证明了一个对确定初态有效的瞬时界，才能把两种分布放在一张图上比较。

## 19.3 总变差曲线的上下界

记
$$
d(t)=\max_\eta \bigl\|P_t(\eta,\cdot)-\nu\bigr\|_{\mathrm{TV}},\qquad
t_{\mathrm{mix}}(\epsilon)=\inf\{t\ge0:d(t)\le\epsilon\}
\quad(0<\epsilon<1).
$$
令 $f_0=\sin(k\theta)/\lambda>0$。上一章夹逼极端链的证明给出
$$
d(t)\le \min\left\{1,\frac{2f_0}{\sin\theta}e^{-\lambda t}\right\}.
\tag{19.4}
$$

**命题 19.3（从确定初态辨别平衡）。** 任意 $t\ge0$，都有
$$
d(t)\ge \max\left\{0,1-\frac{8B e^{2\lambda t}}{f_0^2}\right\}.
\tag{19.5}
$$

**证明。** 从最左态出发，时刻 $t$ 的 $F$ 平均为 $m_t=e^{-\lambda t}f_0$。平稳时平均为零；两边的方差都不超过 $B$。考虑事件 $E_t=\{F\ge m_t/2\}$。在从最左态出发的分布下，$E_t$ 失败要求偏离其均值至少 $m_t/2$，概率由 Chebyshev 不等式至多 $4B/m_t^2$。在平稳分布下，$E_t$ 成立也要求偏离均值至少 $m_t/2$，同样概率至多 $4B/m_t^2$。两概率之差至少为 $1-8B/m_t^2$，且总变差距离是对所有事件取的最大概率差，由此得到（19.5）。

**推论 19.4（正密度的混合时间阶）。** 固定 $\delta\in(0,1/2)$ 和 $\epsilon\in(0,1)$。若 $\delta N\le k\le(1-\delta)N$，当 $N$ 变大时，$t_{\mathrm{mix}}(\epsilon)$ 的量级是 $N^2\log N$。

**证明。** 用 $\lambda=4\sin^2(\theta/2)$，结合 $\frac{2}{\pi}u\le\sin u\le u$ 在 $0\le u\le\pi/2$ 上成立，得 $4/N^2\le\lambda\le\pi^2/N^2$，且 $\sin\theta\ge2/N$。因此（19.4）的指数前系数至多 $N^3/4$，当 $\lambda t\ge 3\log N+\log(1/\epsilon)$ 时已低于 $\epsilon$。

在另一侧，把（19.5）右端保持大于 $\epsilon$，只要求 $e^{\lambda t}< f_0\sqrt{1-\epsilon}/\sqrt{8B}$。由 $\sin(k\theta)\ge\sin(\delta\pi)$ 与 $B\le N/(4\lambda)$，有
$$
\frac{f_0\sqrt{1-\epsilon}}{\sqrt{8B}}
\ge \frac{\sin(\delta\pi)\sqrt{1-\epsilon}}{\sqrt2\,\pi}\sqrt N.
$$
故 $\lambda t_{\mathrm{mix}}(\epsilon)\ge \frac12\log N-O_{\delta,\epsilon}(1)$。结合上一上界和 $\lambda$ 的 $N^{-2}$ 两侧界，得到量级结论。

两界没有对齐精确首项常数，也不证明混合突变。更精细的线段结论需要控制接近平衡后的耦合，参见 [Lacoin 的原始研究](https://arxiv.org/abs/1309.3873)。本章区分了三个量：谱隙、最偏初态的信号幅度、可比较的涨落尺度。

## 习题

<div data-mb-exercise="ch19-ex01">

直接从根单位公式证明 $\sum_{j=1}^{N-1}\sin^2(j\pi/N)=N/2$。在 $N$ 为偶数时，给出达到 $\Gamma_F=N/2$ 的配置及所需的粒子数。

</div>

<div data-mb-exercise="ch19-ex02">

利用均匀 $k$ 粒子配置的不同格点占据协方差和格点权重 $b_i$，独立验证（19.2）中的平稳方差等式，不用生成元平方公式。

</div>

<div data-mb-exercise="ch19-ex03">

在 $N=2,k=1$ 时从最左态开始，直接用二状态链求 $F$ 的均值及方差曲线，核对命题 19.2 的非平衡界在这个例子中是否为等号。

</div>

<div data-mb-exercise="ch19-ex04">

当 $N$ 为偶数且 $k=N/2$ 时，求 $N^{-2} f_0$ 与 $N^{-3}\operatorname{Var}_\nu F$ 的极限，解释两个尺度分别如何进入混合下界。

</div>

<div data-mb-exercise="ch19-ex05">

设 $1\le k\le N/2$，利用 $B\le k/\lambda$ 将（19.5）的下界时间写成 $\lambda^{-1}(\tfrac12\log k-c_\epsilon)$ 的形式，给出一个只依赖 $\epsilon$ 的可用常数。当 $k$ 不随 $N$ 增长时，这一步能否推出 $N^2\log N$ 下界？

</div>
