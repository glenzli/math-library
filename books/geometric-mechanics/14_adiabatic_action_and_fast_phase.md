# 第十四章　参数缓慢改变时，作用量为什么几乎不变

把一只没有阻尼的弹簧振子调得越来越硬，原振动的能量并不守恒：调节弹簧的人在做功。但如果转动旋钮所用的时间远长于振子的周期，把每一瞬间的能量除以相应的角频率，这个商却很少变化。这不是因为每一时刻的变化都可以忽略，而是因为一圈内有增有减，快速振荡抵消了大部分变化。本章把这一点写成一个可逐项核算的不等式，并指出快速相位何时会失去这种抵消作用。

## 14.1　快的是角，慢的是外部参数

第十三章用的是每圈为 $1$ 的角；本章改用弧度角 $\theta\in\mathbb R/2\pi\mathbb Z$。同时把原作用量除以 $2\pi$，仍记作 $I$，于是辛形式仍是 $\omega=d\theta\wedge dI$，闭轨上的 $I$ 是 $\oint p\,dq/(2\pi)$。选两个时间变量：$t$ 是运动的时间，$s=\varepsilon t$ 是调节的进度，其中 $0<\varepsilon\le1$。考虑
$$
K_\varepsilon(\theta,I,t)=H_0(I,s)+\varepsilon H_1(\theta,I,s),
\qquad \nu(I,s)=\partial_I H_0(I,s). \tag{14.1}
$$
$\nu$ 是冻结参数后主运动的角频率。沿用 $\iota_{X_K}\omega=d_{\theta,I}K$ 的约定，运动方程为
$$
\dot I=-\varepsilon\partial_\theta H_1,\qquad
\dot\theta=\nu+\varepsilon\partial_I H_1. \tag{14.2}
$$

仅由 $|\dot I|\le C\varepsilon$，在 $t=S/\varepsilon$ 时只能得到 $O(1)$ 的变化，不能得到绝热结论。真正有用的是 $\partial_\theta H_1$ 的一整圈积分为零。要把这个事实用在沿轨道的时间积分中，可以先找到一个函数，使其**沿主运动的导数**恰好等于 $\partial_\theta H_1$。

## 14.2　用一个周期修正抵消一阶变化

**定理 14.1（单相位的一阶绝热估计）。** 取紧区间 $\mathcal I=[I_-,I_+]$，令 $H_0,H_1$ 在 $\mathcal I\times[0,S]$ 的邻域上光滑，$H_1$ 对角 $\theta$ 是光滑周期函数。假定存在 $\nu_*>0$ 使 $|\nu(I,s)|\ge\nu_*$。存在只依赖这些数据的 $C\ge0$，使一切停留在 $\mathcal I$ 内的解在 $0\le t\le S/\varepsilon$ 满足
$$
|I(t)-I(0)|\le C\varepsilon. \tag{14.3}
$$
若初值与 $\partial\mathcal I$ 的距离严格大于 $C\varepsilon$，则这条轨道确实存在到 $S/\varepsilon$ 且一直在区间内部。

**证明。** 记 $\langle H_1\rangle(I,s)=(2\pi)^{-1}\int_0^{2\pi}H_1(\alpha,I,s)\,d\alpha$，定义
$$
B(\theta,I,s)=\frac{H_1(\theta,I,s)-\langle H_1\rangle(I,s)}{\nu(I,s)},
\qquad I^\sharp=I+\varepsilon B(\theta,I,s).
$$
因为 $\nu$ 不依赖 $\theta$，正好有 $\nu\partial_\theta B=\partial_\theta H_1$。沿真实轨道求导，点号表示 $t$ 的导数：
$$
\begin{aligned}
\dot I^\sharp
&=-\varepsilon\partial_\theta H_1+
\varepsilon\bigl[
(\partial_\theta B)(\nu+\varepsilon\partial_I H_1)
-(\partial_I B)\varepsilon\partial_\theta H_1+\varepsilon\partial_s B
\bigr]\\
&=\varepsilon^2 R,\qquad
R=\partial_s B+(\partial_\theta B)(\partial_I H_1)
-(\partial_I B)(\partial_\theta H_1).
\end{aligned}
$$
$B,R$ 在所取的紧圆柱上有界。对 $I^\sharp$ 积分再换回 $I$，便得
$$
|I(t)-I(0)|\le 2\varepsilon\|B\|_\infty+t\varepsilon^2\|R\|_\infty
\le \varepsilon(2\|B\|_\infty+S\|R\|_\infty).
$$
取括号内为 $C$。当初值到边界的距离严格大于 $C\varepsilon$，若发生第一次碰边，前面的估计在该时刻仍成立，矛盾。一般的常微分方程延拓准则又保证：只要角在紧圆周上、$I$ 不离开紧区间，就不可能在 $S/\varepsilon$ 前失去解。$\square$

这个证明不要求角速度恒定，也不要求初始相位特别选取。它没有说原作用量严格守恒，没有给出无限长时间的结论，也没有说真实的角一定紧跟冻结方程的角：$O(\varepsilon)$ 的速度差在足够长的时间内可以积成 $O(1)$ 的相位差。

## 14.3　算一遍慢变振子：能量改变，作用量变化很小

**例 14.2。** 取 $H=(p^2+\lambda(s)^2q^2)/2$，其中 $\lambda>0$ 光滑且在 $[0,S]$ 有正下界。对每个固定 $s$，作变量替换
$$
q=\sqrt{2I/\lambda(s)}\sin\theta,\qquad
p=\sqrt{2I\lambda(s)}\cos\theta .
$$
于是 $I=H/\lambda$，而 $\theta$ 沿冻结振子的方向增大。为免漏掉移动坐标的影响，像第九章那样在含时间的空间里计算一形式：
$$
p\,dq=I\,d\theta+d(I\sin\theta\cos\theta)
-\frac{\lambda'(s)}{2\lambda(s)}I\sin(2\theta)\,ds.
$$
固定 $s$ 取外微分可核对 $dq\wedge dp=d\theta\wedge dI$。沿 $s=\varepsilon t$，从 $p\,dq-H\,dt$ 中去掉恰当微分后，新的 Hamilton 量是
$$
K_\varepsilon=\lambda(s)I+
\varepsilon\frac{\lambda'(s)}{2\lambda(s)}I\sin(2\theta). \tag{14.4}
$$
如果只把旧的 $H$ 写成 $\lambda I$，就会漏掉第二项，并错误地得到 $I$ 严格恒定。给定正作用量初值，先取一个包含该值于内部、远离 $I=0$ 的紧区间，再取 $\varepsilon$ 足够小，定理 14.1 保障坐标全过程有效并给出
$$
H(t)=\lambda(\varepsilon t)I(0)+O(\varepsilon)
\qquad (0\le t\le S/\varepsilon).
$$
例如 $\lambda(s)=1+s$、$S=1$ 时，能量最后约为初能量的两倍；几乎不变的是 $H/\lambda$。

## 14.4　总听见振动，不等于听见了快相位

在有两个弧度角的正则模型中，取
$$
K_\varepsilon=I_1+I_2+\varepsilon\cos(\theta_1-\theta_2).
$$
两个角速度都是 $1$，但控制作用量交换的相位是差 $\theta_1-\theta_2$，它**不动**。若初始相位差为 $\pi/2$，则 $\dot I_1=\varepsilon,\ \dot I_2=-\varepsilon$，到 $t=S/\varepsilon$ 分别改变 $S$ 与 $-S$。这里的问题不是单个轨道走得太慢，而是扰动恰好只看见一个静止的相位组合。这是两个频率共振的最小例子，并不与单相位定理矛盾。

即便只有一个角，它的频率也可能逼近零。下一章用理想单摆算出：分界轨道附近，走一圈的时间趋于无穷，此时不再能用统一的 $\nu_*$ 控制修正函数。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**14.1** 取 $H_0=\nu_0 I$、$H_1=a\cos\theta$，其中 $\nu_0\ne0$、$a$ 为常数。直接解出 $\theta(t)$、$I(t)$，并检验本章给出的 $I^\sharp$ 是否严格恒定。使 $I$ 的实际变化为非零的一阶量，给出一组初相位与观测时刻。

</div>

<div data-mb-exercise="ch14-ex02">

**14.2** 若 $H_0=\nu(s)I$、$H_1=b(s)I$，其中 $\nu$ 非零，精确求 $\theta(t)$ 和 $I(t)$。取 $b=1$，比较真实角与删掉 $\varepsilon H_1$ 的角在 $t=1/\varepsilon$ 的差异；比较时使用从同一点出发的连续实值提升。

</div>

<div data-mb-exercise="ch14-ex03">

**14.3** 不借助一形式，直接从 $\dot q=p,\ \dot p=-\lambda(s)^2q$ 求例 14.2 的 $\dot I$、$\dot\theta$。取 $\lambda(s)=1+s$，写出 $I^\sharp$，并分别给出 $t=1/\varepsilon$ 时能量和作用量的估计。

</div>

<div data-mb-exercise="ch14-ex04">

**14.4** 取 $H_0=0$、$H_1=a(s)\cos\theta$。解出固定慢时刻 $s=S$ 时的作用量。对 $a(s)=1$，给出初相位使其精确改变 $S$，再给出另一个初相位使作用量根本不变，说明频率假设为什么不能删而还保留对所有初相位的估计。

</div>

<div data-mb-exercise="ch14-ex05">

**14.5** 把两角例子改成 $H_0=\nu_1 I_1+\nu_2 I_2$，保持 $H_1=\cos(\theta_1-\theta_2)$。当 $\nu_1\ne\nu_2$ 时求两个作用量的变化，说明哪一个线性组合严格守恒。再取 $\nu_1-\nu_2=\varepsilon$，在相同的 $t=1/\varepsilon$ 比较两角频率不同和作用量变化很小这两件事。

</div>
