# 第二章　布朗驱动怎样改变边界点的命运

上一章的竖直裂缝在实轴上固定起点。若让驱动在实轴上按布朗运动上下波动，流会随这一条实路径改变。我们可以等到一个预先定好的时刻，把剩余区域重新送回上半平面，并把此时的驱动移回原点。在这张新图里，后续驱动仍有同样的概率律。与之同时，可以跟踪起点右边的一个实标记，计算它何时与驱动相碰。

## 2.1 缩放与确定时刻的重心移动

在满足通常条件的滤过 $(\mathcal F_t)_{t\ge0}$ 上取标准实布朗运动 $B_t$。它从 0 开始、路径连续，未来增量独立于当时的滤过，且 $B_t-B_s$ 的分布为 $N(0,t-s)$。对参数 $\kappa\ge0$，用 $U_t=\sqrt\kappa B_t$ 驱动[第一章](01_chordal_loewner_ode.md)的弦 Loewner 方程，所得流称为弦 $\mathrm{SLE}_\kappa$。

**命题 2.1（缩放和确定时刻后的流）。** 任取尺度 $r>0$，对驱动 $r^{-1}U_{r^2s}$，相应的解域和映射分别是 $r^{-1}D_{r^2s}$ 与 $z\mapsto r^{-1}g_{r^2s}(rz)$。这个缩放驱动与原驱动同分布。另给定确定时刻 $t\ge0$，记
$$
U^{(t)}_s=U_{t+s}-U_t,\qquad
h_s^{(t)}(w)=g_{t+s}\bigl(g_t^{-1}(w+U_t)\bigr)-U_t.
\tag{2.1}
$$
后一个式子的定义域是 $g_t(D_{t+s})-U_t$。它由驱动 $U^{(t)}$ 按原方程从恒等映射开始演化。该驱动与原驱动同分布，并独立于 $\mathcal F_t$。

**证明。** 路径满足这些确定性的变换公式，可以逐条连续驱动验证。缩放后映射的时间导数为
$$
\frac{d}{ds}\left[\frac{g_{r^2s}(rz)}r\right]
=\frac{2}{r^{-1}g_{r^2s}(rz)-r^{-1}U_{r^2s}}.
$$
初值仍为 $z$。由唯一性，它正是缩放驱动的解。反向缩放给出最大时间的对应，故解域也按题述变化。对于式（2.1），$w+U_t$ 在 $\mathbb H$ 内，因此 $g_t^{-1}$ 有定义。式中的初值在 $s=0$ 为 $w$，时间导数为 $2/(h_s^{(t)}(w)-U_s^{(t)})$。从已演化的点接上新解，或者把原路径在时间 $t$ 后重新计时，由唯一性得到同一解，定义域也随之对应。

将时间乘以 $r^2$、空间除以 $r$ 时，各布朗增量仍独立，方差仍为对应的新时间长度。于是 $r^{-1}B_{r^2s}$ 与 $B_s$ 的有限维分布相同。确定时刻 $t$ 后移到 $B_{t+s}-B_t$，也从零开始，有相同的增量律，且未来增量向量与 $\mathcal F_t$ 独立。取在每个有限时间段上一致收敛的拓扑，连续路径空间的 Borel $\sigma$ 代数由有理时刻坐标生成。因此这些分布与独立性结论成立于驱动路径。

固定点上的映射和它在给定时刻是否仍有定义，都是驱动的可测函数。可直接用第一章的高度估计验证。若某条驱动下的解在 $[0,T]$ 上虚部至少为 $\eta>0$，对邻近驱动 $V$，在两解相差不到 $\eta/2$ 的时段内，相减方程给出
$$
|\dot g_s^U(z)-\dot g_s^V(z)|
\le \frac{4}{\eta^2}\bigl(|g_s^U(z)-g_s^V(z)|+\|U-V\|_{[0,T]}\bigr).
$$
这里 $\|\cdot\|_{[0,T]}$ 是上确界范数。令 $C=4/\eta^2$、$d=\|U-V\|_{[0,T]}$，定义积分上界 $A(s)=C\int_0^s(|g_u^U(z)-g_u^V(z)|+d)\,du$。由两解初值相同，解差至多为 $A(s)$，所以 $A'(s)\le C(A(s)+d)$。对 $e^{-Cs}(A(s)+d)$ 求导，得到 $A(s)\le d(e^{Cs}-1)$。驱动足够接近时，这个界小于 $\eta/2$，且正高度保证解继续到 $T$。所以解活到 $T$ 的驱动集是开集，映射值在该开集内连续。对其他驱动给映射值赋一个专门的终止标记，便得到可测的取值。于是命题的驱动结论可用于任意有限组固定点上的流观测。

## 2.2 从实轴出发的正距离

实标记需要使用定义在实轴上的方程。**定义 2.2（实标记的正距离）。** 固定实数 $x>0$，令 $V_0=x$，当 $V_t-U_t>0$ 时解 $\dot V_t=2/(V_t-U_t)$。记 $R_t=V_t-U_t$，其保持正值的最大解区间为 $[0,\zeta)$。若 $\zeta$ 有限，且当 $t\uparrow\zeta$ 时 $R_t\to0$，称标记在时间 $\zeta$ 碰到驱动。

这个实方程可用全局截断构造。对 $0<\epsilon<x$，取方程 $\dot V=2/\max(V-U_t,\epsilon)$，其右端有界，关于 $V$ 全局 Lipschitz，故逐次逼近可步进到任意有限时刻。截断解在差值达到 $\epsilon$ 前满足原方程。不同截断在离开共同正区域前相同。令 $\epsilon$ 沿一列正数降到零，把相容的截断解接起来，就得到唯一的最大正解，并且 $\zeta$ 是相应低端首达时刻的递增极限。逐次逼近只使用截至当前时刻的驱动，所以解适应于布朗滤过。

有限正寿命确实只能结束于零距离。若正解在有限时段 $[0,T]$ 内考察，令 $M=\max_{0\le t\le T}|U_t|$。$V_t$ 在寿命内递增，而且一旦 $V_t\ge M+1$，其增长率至多为 2。因此 $V_t\le\max(x,M+1)+2T$，不会在有限时段内增到无穷。若 $\zeta$ 有限，$V_t$ 在其左侧有有限极限，连续的 $U$ 也有极限。距离若停在严格正值，截断方程就会把原方程继续延长。故 $R_t\to0$。

令 $W=-B$，它仍为标准布朗运动。把实方程写成积分形式，在 $\zeta$ 之前得到
$$
R_t=x+\sqrt{\kappa}\,W_t+\int_0^t\frac{2}{R_s}\,ds.
\tag{2.2}
$$
这是只在距离保持为正时使用的局部随机微分方程。

## 2.3 在远离零的区间内做停止计算

对 $0<a<x<b$，令 $\tau_a,\tau_b$ 分别为正寿命内首次到达 $a,b$ 的时间，未到达时取 $+\infty$。记 $\tau=\tau_a\wedge\tau_b$。用 $\epsilon<a$ 的全局截断过程离开 $(a,b)$ 的时刻来定义 $\tau$，可得到同一时刻。连续适应路径在 $[0,t]$ 上的最大值和最小值可由稠密时间集求得，因此这个离开时刻是停时。

**外部输入。** 以下计算使用《随机微积分》定理 7.4 的一维连续 Itô 公式、命题 8.1 的停止积分以及定理 6.2 的平方可积积分为零初值鞅。取任意 $C^2$ 函数 $f$ 定义在 $[a,b]$ 邻域，可用在两端匹配至二阶导数的二次多项式将它从 $[a,b]$ 扩为 $\mathbb R$ 上的 $C^2$ 函数。只沿停在 $[a,b]$ 内的路径应用公式。此时漂移 $2/r$ 和随机项系数 $\sqrt{\kappa}f'(r)$ 都有界，在任意有限的确定时段内，停止后的随机积分平方可积且期望为零。[连续积分定理 6.2](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/stochastic-calculus/06_continuous_ito_integral_and_quadratic_variation.md) · [Itô 公式 7.4](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/stochastic-calculus/07_ito_formula_for_continuous_ito_processes.md) · [停止公式 8.1](https://github.com/glenzli/math-library/blob/be7a4444c4a6a83aed3e98e295687dd8ae78b1ad/books/stochastic-calculus/08_stopped_integrals_local_martingales.md)

**命题 2.3（有限区间的离开时间和低端概率）。** 对 $\kappa>0$，定义 $\nu=1-4/\kappa$ 和函数
$$
s_\kappa(r)=
\begin{cases}
(r^\nu-1)/\nu,&\nu\ne0,\\
\log r,&\nu=0
\end{cases}
\qquad(r>0).
$$
在式（2.2）的假设下，
$$
\mathbb E\tau\le\frac{b^2-x^2}{\kappa+4},
\qquad
\mathbb P(\tau_a<\tau_b)=
\frac{s_\kappa(b)-s_\kappa(x)}{s_\kappa(b)-s_\kappa(a)}.
\tag{2.3}
$$

**证明。** 停止前距离至少为 $a$，将式（2.2）截在 $\tau$，布朗项可写成 $\sqrt\kappa\int_0^t 1_{\{s\le\tau\}}\,dW_s$，漂移项写成 $\int_0^t 1_{\{s\le\tau\}}2/R_{s\wedge\tau}\,ds$。对这个停止过程应用 Itô 公式并取期望，得到
$$
\mathbb E f(R_{t\wedge\tau})=
f(x)+\mathbb E\int_0^{t\wedge\tau}\mathcal L f(R_s)\,ds,\qquad
\mathcal L f(r)=\frac{\kappa}{2}f''(r)+\frac2r f'(r).
$$
取 $f(r)=b^2-r^2$，则 $\mathcal L f=-(\kappa+4)$，并且 $f(R_{t\wedge\tau})\ge0$，故 $\mathbb E(t\wedge\tau)\le(b^2-x^2)/(\kappa+4)$。单调收敛给出 $\mathbb E\tau$ 的同一上界，尤其 $\tau<\infty$ 几乎必然。这个界与 $a$ 无关。

现在取 $f=s_\kappa$。两种情形都满足 $s_\kappa'(r)=r^{-4/\kappa}>0$，$s_\kappa''(r)=-(4/\kappa)r^{-4/\kappa-1}$，所以 $\mathcal Ls_\kappa=0$。因此 $\mathbb E s_\kappa(R_{t\wedge\tau})=s_\kappa(x)$。在闭区间内 $s_\kappa$ 有界，令 $t\to\infty$ 得 $\mathbb E s_\kappa(R_\tau)=s_\kappa(x)$。路径连续，退出时只能在 $a$ 或 $b$，由这两个值的加权平均解出低端概率，得到第二式。

## 2.4 让低端趋于零

**定理 2.4（固定实标记的碰撞阈值）。** 对任意固定的 $x>0$，若 $0\le\kappa\le4$，则 $\zeta=\infty$ 几乎必然。若 $\kappa>4$，则 $\zeta<\infty$ 几乎必然，且对 $b>x$，
$$
\mathbb P(\zeta<\tau_b)=1-(x/b)^{1-4/\kappa}.
\tag{2.4}
$$

**证明。** $\kappa=0$ 时 $U$ 恒为零，直接解得 $R_t=\sqrt{x^2+4t}$。下面设 $\kappa>0$。固定 $b>x$，取 $a_n\downarrow0$ 且 $0<a_n<x$。事件 $A_n=\{\tau_{a_n}<\tau_b\}$ 随 $n$ 递减，而停止时刻 $T_n=\tau_{a_n}\wedge\tau_b$ 随 $n$ 递增。命题 2.3 给出的期望上界对全部 $n$ 相同，所以单调收敛保证 $\lim_n T_n$ 几乎必然有限。

在 $\bigcap_n A_n$ 上，$T_n=\tau_{a_n}$。其极限就是最大正寿命。若极限在寿命之内，正且连续的距离不可能在一列趋向该时刻的时间上取值 $a_n\to0$。而极限也不能超过寿命。因此在这个事件上，$\zeta$ 有限且 $\zeta\le\tau_b$。有限的 $\tau_b$ 只能发生在正寿命内部，故这里的比较为严格小于。反过来，若 $\zeta<\tau_b$，距离在 $\zeta$ 处趋于零，必逐次经过全部 $a_n$ 且还未到达 $b$。于是
$$
\mathbb P(\zeta<\tau_b)=
\lim_{n\to\infty}\frac{s_\kappa(b)-s_\kappa(x)}{s_\kappa(b)-s_\kappa(a_n)}.
$$

若 $0<\kappa\le4$，则 $\nu\le0$，$s_\kappa(a_n)\to-\infty$，这个概率为零。任何有限时间碰撞的路径在碰撞以前有上界，因此若 $\zeta$ 有限，总能取一个足够大的整数 $b$ 使 $\zeta<\tau_b$。对这些整数取可数并，得到 $\mathbb P(\zeta<\infty)=0$。若 $\kappa>4$，则 $\nu>0$，$s_\kappa(a_n)\to-1/\nu$，得到式（2.4）。这个式子的右侧随 $b\to\infty$ 趋于一，而每个 $\{\zeta<\tau_b\}$ 都包含在 $\{\zeta<\infty\}$ 中，故 $\zeta<\infty$ 几乎必然。

例如 $\kappa=8$、$x=1$、$b=4$ 时，实标记的距离在升到 4 以前先碰到零的概率是 $1-\sqrt{1/4}=1/2$。这里的阈值描述一个实标记和驱动的局部距离。若要由此研究弦流如何在原平面画出曲线，还需要关于解域边界的进一步定理。

## 习题

<div data-mb-exercise="loewner-02-scaled-future">

**练习 2.1。** 令 $\kappa=2$，在时刻 1 后取新驱动 $\widetilde U_s=(U_{1+9s}-U_1)/3$。求 $(\widetilde U_1,\widetilde U_2)$ 的两个方差和协方差，说明它与 $\mathcal F_1$ 的关系，并把新驱动的流写成原映射的复合。

</div>

<div data-mb-exercise="loewner-02-logarithmic-scale">

**练习 2.2。** 令 $\kappa=4,x=2,b=8$。先求 $a=1$ 时 $\mathbb P(\tau_a<\tau_b)$ 和 $\mathbb E(\tau_a\wedge\tau_b)$ 的上界。再令 $a=2^{-n}$，算出低端先达概率随 $n$ 的变化。

</div>

<div data-mb-exercise="loewner-02-square-root-scale">

**练习 2.3。** 令 $\kappa=8,x=4,a=1,b=9$。计算 $\mathbb P(\tau_a<\tau_b)$。在同一上端 $b$ 下，求 $\mathbb P(\zeta<\tau_b)$。

</div>

<div data-mb-exercise="loewner-02-exit-time-exact">

**练习 2.4。** 用命题 2.3 的同一个函数 $f(r)=b^2-r^2$，证明 $\mathbb E(\tau_a\wedge\tau_b)$ 可以由两个端点的首达概率精确表示。对 $\kappa=4,a=1,x=2,b=4$ 算出其值。

</div>

<div data-mb-exercise="loewner-02-boundary-time-scaling">

**练习 2.5。** 对固定 $\kappa\ge0$，把实距离从初值 $x>0$ 出发的正寿命写作 $\zeta_x$。对式（2.2）缩放，证明 $\zeta_x$ 与 $x^2\zeta_1$ 同分布。这些变量允许取 $+\infty$。

</div>
