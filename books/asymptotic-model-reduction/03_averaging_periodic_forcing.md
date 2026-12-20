# 第三章　周期振荡什么时候能用平均效应代替

一辆小车的速度有规律地起伏：前半圈比平时快，后半圈比平时慢。把周期缩得很短，最快和最慢的速度却保持原样。如果只按平时的速度预测位置，小车会不会越走越偏？若车速还随位置而变，问题就更微妙了：后半圈的小车已不在前半圈经过的地方，即使外界的驱动正负相抵，两段位移也未必恰好抵消。前两章讨论删项以后哪里还准，以及不同尺度上的近似怎样接合。这里的快变化不集中在端点附近，而是贯穿整个观测时段。我们要比较的不是某一刻的速度，而是一段时间里积累的位置变化。关键是，走完一圈留下多少误差，走过许多圈以后这些误差又会积到多大。

## 3.1 速度还在摆，位置已经很接近

**例 3.1（正弦起伏留下多少位移）。** 设 $\varepsilon>0$，小车从位置 $0$ 出发，在时间 $t\ge 0$ 的速度为 $1+\sin(t/\varepsilon)$。若以常速 $1$ 代替实际速度，位置和速度各有多大的偏差？

**解。** 实际位置可直接积分：
$$
x_\varepsilon(t)=\int_0^t\bigl(1+\sin(s/\varepsilon)\bigr)\,ds
=t+\varepsilon\bigl(1-\cos(t/\varepsilon)\bigr).
$$
每圈用时 $2\pi\varepsilon$，正弦在整圈上的积分是零。用常速 $1$ 得到的位置是 $\bar x(t)=t$。在整圈的终点，两条轨道恰好相遇；即使停在半途，位置偏差也不超过 $2\varepsilon$。对任意固定的 $T>0$，只要 $\pi\varepsilon\le T$，在 $t=\pi\varepsilon$ 就取到这个上界。

速度偏差却是 $\sin(t/\varepsilon)$。只要 $\pi\varepsilon/2\le T$，它在 $[0,T]$ 上的最大绝对值就是 $1$。所以位置可以一致接近，速度却不必一致接近。抵消发生在带符号的积分里；若先对速度差取绝对值，正负两段就不能再互相抵消。

也可以用另一只钟来描述同一过程。用 $\tau$ 记快时间，设实值状态 $u_\varepsilon$ 满足一阶方程
$$
\frac{du_\varepsilon}{d\tau}=\varepsilon f(u_\varepsilon,\tau),
$$
其中 $f$ 在第二个变量上以 $P>0$ 为周期。若在所考察的状态范围内有 $|f|\le M$，快时间走过一圈，状态的变化至多为 $\varepsilon MP$。为了在状态能积累出可观变化的尺度上观察它，令 $t=\varepsilon\tau$，并记 $x_\varepsilon(t)=u_\varepsilon(t/\varepsilon)$。链式法则给出
$$
x_\varepsilon'(t)=f(x_\varepsilon(t),t/\varepsilon).
\tag{3.1}
$$
这里的撇号表示对慢时间 $t$ 求导。在这只钟上，一圈只占 $\varepsilon P$。固定慢时间区间 $[0,T]$，说的是取 $\varepsilon\to0$ 时不改变观测终点 $T$，并不是要求 $T$ 恰好落在某一圈的终点。

## 3.2 把状态冻住，再算一圈

速度若依赖位置，就不能把实际走完的一圈当作在同一位置上经历的一圈。不过，可以先把位置视为参数，算出这个位置上应当采用的平均速率，再估计冻结位置所带来的误差。

**定义 3.2（一周期平均）。** 设 $P>0$，$f:\mathbb R\times\mathbb R\to\mathbb R$ 连续，且对所有 $x,\theta\in\mathbb R$ 有 $f(x,\theta+P)=f(x,\theta)$。称
$$
\bar f(x)=\frac1P\int_0^P f(x,\theta)\,d\theta
\tag{3.2}
$$
为 $f$ 在状态 $x$ 处的一周期平均，记 $g(x,\theta)=f(x,\theta)-\bar f(x)$。这里积分的是整个右端，状态 $x$ 在积分中保持不变。由定义，$g$ 在每个固定状态处的一周期积分为零。

要控制冻结位置的代价，不必要求 $f$ 对位置可微。只需要两种位置引起的速率差不超过位置差的固定倍数，而且所有相位都能用同一个倍数。

**引理 3.3（Lipschitz 界与有界周期原函数）。** 设 $P>0$，$f:\mathbb R\times\mathbb R\to\mathbb R$ 连续且在第二个变量上以 $P$ 为周期。设存在 $L\ge0$，使得对所有 $x,y,\theta\in\mathbb R$，
$$
|f(x,\theta)-f(y,\theta)|\le L|x-y|.
$$
则定义 3.2 中的 $\bar f$ 是 Lipschitz 的，常数可取 $L$；$g$ 对状态一致 Lipschitz，常数可取 $2L$。函数
$$
G(x,\theta)=\int_0^\theta g(x,\sigma)\,d\sigma
$$
联合连续，对每个固定的 $x$ 是 $g(x,\cdot)$ 的一个 $P$-周期原函数，且 $G(x,0)=0$。对任意非空紧集 $K\subset\mathbb R$，
$$
\sup_{x\in K,\,\theta\in\mathbb R}|G(x,\theta)|
\le P\max_{x\in K,\,0\le\theta\le P}|g(x,\theta)|.
$$

**证明。** 将两个状态处的均值相减，再用假设中的 Lipschitz 界，得到
$$
|\bar f(x)-\bar f(y)|
\le \frac1P\int_0^P L|x-y|\,d\theta=L|x-y|.
$$
把这一界与 $f$ 的 Lipschitz 界相加，便得到 $g$ 的常数 $2L$。因此 $g$ 连续，微积分基本定理给出 $\partial_\theta G=g$。

固定 $x$。函数 $\alpha\mapsto\int_\alpha^{\alpha+P}g(x,\sigma)\,d\sigma$ 的导数是 $g(x,\alpha+P)-g(x,\alpha)=0$，而它在 $\alpha=0$ 处的值为零。因此 $G(x,\theta+P)-G(x,\theta)=0$。估计 $G$ 时，可以把任意 $\theta$ 移回 $[0,P]$；在这个区间上直接估计积分，就得到所述上界。同样，在移回一圈之后积分 $g(x,\cdot)-g(y,\cdot)$，可得
$$
|G(x,\theta)-G(y,\theta)|\le 2LP|x-y|.
$$
这个界对 $\theta$ 一致，再加上 $G$ 对相位的连续性，就得到联合连续性。$\square$

有界并非周期函数的原函数自动具有的性质。一个连续的 $P$-周期函数若均值为 $m$，它的任意原函数 $Q$ 都满足 $Q(nP)-Q(0)=nPm$，其中 $n$ 是正整数。只要 $m\ne0$，这些值就无界。减去均值，正是为了去掉每圈都会累积的那一部分。

由引理 3.3 的周期性，冻结状态后，从任意时刻 $a\ge0$ 开始取一整圈，都有
$$
\frac1{\varepsilon P}\int_a^{a+\varepsilon P}f(x,s/\varepsilon)\,ds=\bar f(x).
$$
这才是这里所说的时间平均。它并不宣称：把积分中的固定状态 $x$ 换成正在移动的 $x_\varepsilon(s)$ 后，等式依然成立。

## 3.3 固定慢时间内，误差有多大

比较两条轨道时，可以先沿平均轨道计算没有抵消干净的振荡，再估计轨道分开后造成的速率差。这样，只需知道平均轨道一圈之内走了多远，不必先掌握实际轨道的细节。

**命题 3.4（固定慢时间误差界）。** 设 $P>0$、$L\ge0$，$f:\mathbb R\times\mathbb R\to\mathbb R$ 连续，在第二个变量上以 $P$ 为周期，且对所有 $x,y,\theta\in\mathbb R$ 有 $|f(x,\theta)-f(y,\theta)|\le L|x-y|$。给定 $x_0\in\mathbb R$、$T>0$，则对每个 $\varepsilon>0$，以下两个初值问题在 $[0,T]$ 上各有唯一的 $C^1$ 解：
$$
\begin{aligned}
x_\varepsilon'(t)&=f(x_\varepsilon(t),t/\varepsilon), & x_\varepsilon(0)&=x_0,\\
\bar x'(t)&=\bar f(\bar x(t)), & \bar x(0)&=x_0.
\end{aligned}
\tag{3.3}
$$
取定义 3.2 中的 $\bar f$ 和引理 3.3 中的 $G$，并令
$$
V_T=\max_{0\le s\le T}|\bar x'(s)|,\qquad
B_T=\max_{\substack{0\le s\le T\\0\le\theta\le P}}
|G(\bar x(s),\theta)|.
$$
则
$$
\sup_{0\le t\le T}|x_\varepsilon(t)-\bar x(t)|
\le \varepsilon\bigl(B_T+LPV_TT\bigr)e^{LT}.
\tag{3.4}
$$
特别地，固定 $f,x_0,T$ 时，$x_\varepsilon$ 在 $[0,T]$ 上一致收敛到 $\bar x$。

**证明。** 使用常微分方程存在唯一性定理的全局 Lipschitz 版本：若右端在 $[0,T]\times\mathbb R$ 上连续，且对状态全局一致 Lipschitz，则从任意实初值出发，在整个 $[0,T]$ 上有唯一的 $C^1$ 解。第一式由假设满足这些条件，第二式由引理 3.3 满足这些条件。$V_T,B_T$ 由连续性和紧致性取到，且都不依赖 $\varepsilon$。

将两式积分相减，在实际速率与平均速率之间加减 $f(\bar x(s),s/\varepsilon)$。记
$$
d(t)=|x_\varepsilon(t)-\bar x(t)|,\qquad
I_\varepsilon(t)=\int_0^t g(\bar x(s),s/\varepsilon)\,ds.
$$
初值相同，故由 $f$ 的 Lipschitz 界，
$$
d(t)\le L\int_0^t d(s)\,ds+|I_\varepsilon(t)|.
$$

下面估计沿平均轨道的振荡积分。令 $h=\varepsilon P$，从 $0$ 开始，将 $[0,t]$ 分成长度为 $h$ 的整段和至多一段不足 $h$ 的余段。若 $t<h$，就只有余段。对其中任一段 $[a,b]$，先把状态冻在 $\bar x(a)$。冻结后的积分是
$$
\int_a^b g(\bar x(a),s/\varepsilon)\,ds
=\varepsilon\bigl[G(\bar x(a),b/\varepsilon)
                 -G(\bar x(a),a/\varepsilon)\bigr].
$$
在整段上，两端相位恰好相差 $P$，所以该积分为零。在余段上，$a/\varepsilon$ 是 $P$ 的整数倍，因此第二项为零，第一项乘上 $\varepsilon$ 后的绝对值不超过 $\varepsilon B_T$。

冻结所引入的误差也能逐段算出。因为 $|\bar x(s)-\bar x(a)|\le V_T(s-a)$，由引理 3.3 中 $g$ 的 Lipschitz 界，
$$
\begin{aligned}
&\int_a^b |g(\bar x(s),s/\varepsilon)-g(\bar x(a),s/\varepsilon)|\,ds\\
&\qquad\le 2LV_T\int_a^b(s-a)\,ds
=LV_T(b-a)^2.
\end{aligned}
$$
各段长度至多为 $h$，长度之和是 $t$，所以长度的平方之和至多为 $ht$。加上余段的冻结积分，得到
$$
|I_\varepsilon(t)|\le \varepsilon B_T+LV_Tht
\le \varepsilon(B_T+LPV_TT)=:A.
$$
最后令 $w(t)=A+L\int_0^t d(s)\,ds$。由 $d\le w$ 可知 $w'=Ld\le Lw$，于是 $(e^{-Lt}w(t))'\le0$。因此 $d(t)\le w(t)\le Ae^{Lt}$，得到式 (3.4)。$\square$

这里有两笔误差：余下的一小段来不及抵消，完整的每一圈又因为状态在动而抵消得不完全。每圈的冻结误差至多与圈长的平方成正比，所以即使圈数增加，把它们加起来仍只得到量级为 $\varepsilon$ 的误差。整个论证没有对 $f$ 或 $G$ 的状态变量求导。

**例 3.5（车速也随位置变）。** 对 $\varepsilon>0$，求
$$
x_\varepsilon'(t)=\frac{1+\cos(t/\varepsilon)}{1+x_\varepsilon(t)^2},
\qquad x_\varepsilon(0)=0
$$
的平均解，并比较两条轨道。

**解。** 令 $q(x)=1/(1+x^2)$。由 $2|x|\le 1+x^2$ 可知 $|q'(x)|\le 1$，故右端 $f(x,\theta)=(1+\cos\theta)q(x)$ 对状态一致 Lipschitz，常数可取 $2$。它连续，周期取 $2\pi$。按定义 3.2，$\bar f=q$；按引理 3.3，$G(x,\theta)=q(x)\sin\theta$。由于 $q(0)=1$ 且 $0<q\le1$，命题 3.4 中 $V_T=B_T=1$，从而在任意固定的 $[0,T]$ 上，误差至多为 $\varepsilon(1+4\pi T)e^{2T}$。

这个方程还能直接算。令 $H(x)=x+x^3/3$，则 $H'(x)=1+x^2$。分别对 $H(x_\varepsilon(t))$ 和 $H(\bar x(t))$ 求导，再用初值积分，得到
$$
H(x_\varepsilon(t))=t+\varepsilon\sin(t/\varepsilon),
\qquad H(\bar x(t))=t.
$$
$H$ 严格递增，值域为 $\mathbb R$，所以这两式分别确定实际解和平均解。又因 $H'\ge1$，中值定理给出 $|x_\varepsilon(t)-\bar x(t)|\le\varepsilon$，对所有 $t\ge0$ 都成立。固定时段的通用估计并不排斥某个具体方程在更长时段上仍然算得准。

## 3.4 零均值为什么还不够

命题 3.4 的小量不只是出现在界里的 $\varepsilon$。还要看乘在它后面的量是否受控。下面保留正弦的零均值，分别改变迫动强度和观测时长。

**反例 3.6（圈越短，迫动却越强）。** 对 $\varepsilon>0$，令 $x_\varepsilon'(t)=\varepsilon^{-1}\sin(t/\varepsilon)$，$x_\varepsilon(0)=0$。每个 $\varepsilon$ 对应的迫动在一圈上的均值仍是零，但
$$
x_\varepsilon(t)=1-\cos(t/\varepsilon),
$$
而按零均值得到的轨道是 $\bar x(t)=0$。对任意固定 $T>0$，只要 $\pi\varepsilon\le T$，在 $[0,T]$ 上的最大位置偏差就是 $2$。这也不是起点附近才有的现象：在任意长度为正的固定子区间内，当 $\varepsilon$ 足够小时，仍能找到 $\pi\varepsilon$ 的奇数倍。这里的右端随 $\varepsilon$ 改变，快相位原函数 $(1-\cos\theta)/\varepsilon$ 没有统一上界。乘回 $\varepsilon$ 后，半圈留下的位移并不小。

**反例 3.7（迫动不强，偏差却有时间长大）。** 对 $0<\varepsilon<1$，令 $x_\varepsilon'(t)=x_\varepsilon(t)+\sin(t/\varepsilon)$，$x_\varepsilon(0)=0$。此时 $f(x,\theta)=x+\sin\theta$ 满足命题 3.4 的条件，$L=1$，平均方程为 $\bar x'=\bar x$，从零初值给出 $\bar x=0$。用积分因子得到
$$
x_\varepsilon(t)=e^t\int_0^t e^{-s}\sin(s/\varepsilon)\,ds
=\frac{\varepsilon}{1+\varepsilon^2}
\bigl(e^t-\cos(t/\varepsilon)-\varepsilon\sin(t/\varepsilon)\bigr).
$$
第二个等号可通过求导验算：$e^{-s}(\cos(s/\varepsilon)+\varepsilon\sin(s/\varepsilon))$ 的导数为 $-(\varepsilon+\varepsilon^{-1})e^{-s}\sin(s/\varepsilon)$。若观测终点取 $T_\varepsilon=\log(1/\varepsilon)$，则 $\varepsilon e^{T_\varepsilon}=1$，而括号内两个振荡项乘上 $\varepsilon$ 后趋于零。因此 $x_\varepsilon(T_\varepsilon)-\bar x(T_\varepsilon)\to1$。快迫动仍然只留下小偏差，但右端的状态项会放大它。固定 $T$ 的结论不能直接用到这种随 $\varepsilon$ 延长的时段上。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（先平方还是先平均）。** 给定 $x_0,\phi\in\mathbb R$，令 $x_\varepsilon'(t)=\cos^2(t/\varepsilon+\phi)$，$x_\varepsilon(0)=x_0$。求一周期均值、平均解和实际解，给出对所有 $t\ge0$ 和所有 $\phi$ 成立的误差界。若先把余弦换成它的零均值，再取平方，所得轨道在固定 $t>0$ 处有什么误差？

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（经过不可微的状态）。** 设 $x_\varepsilon'=1+|x_\varepsilon|\cos(t/\varepsilon)$，$x_\varepsilon(0)=-1$。核对命题 3.4 的条件，并在 $[0,2]$ 上算出一个明确的误差界 $C\varepsilon$。证明当 $\varepsilon$ 充分小时，实际轨道在 $[0,2]$ 内至少有一个零点，且其中每个零点距 $1$ 都不超过 $C\varepsilon$。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（任意初相与初值偏差）。** 在命题 3.4 的条件下，考虑 $z_\varepsilon'=f(z_\varepsilon,t/\varepsilon+\phi_\varepsilon)$，$z_\varepsilon(0)=x_0+\delta_\varepsilon$，其中 $\phi_\varepsilon,\delta_\varepsilon$ 是任意实数。仍用从 $x_0$ 出发的平均解 $\bar x$ 定义 $B_T,V_T$。证明
$$
\sup_{0\le t\le T}|z_\varepsilon(t)-\bar x(t)|
\le e^{LT}\bigl[|\delta_\varepsilon|+\varepsilon(2B_T+LPV_TT)\bigr].
$$
指出为什么余段的估计里会出现 $2B_T$。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（迫动强度的临界指数）。** 给定 $\alpha\in\mathbb R$，设 $x_\varepsilon'=\varepsilon^{-\alpha}\cos(t/\varepsilon)$，$x_\varepsilon(0)=0$。对固定 $T>0$，求充分小的 $\varepsilon$ 下实际轨道与零轨道在 $[0,T]$ 上的最大偏差，并判定哪些 $\alpha$ 给出一致收敛。在临界指数下，对任意固定的 $t>0$，$x_\varepsilon(t)$ 有极限吗？

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（偏差不被放大时）。** 给定 $a\ge0$、$x_0\in\mathbb R$，令 $x_\varepsilon'=-a x_\varepsilon+\sin(t/\varepsilon)$，$x_\varepsilon(0)=x_0$。求平均解。用积分因子和正弦项的有界原函数，证明对每个 $\varepsilon>0$，在所有 $t\ge0$ 上均有 $|x_\varepsilon(t)-\bar x(t)|\le2\varepsilon$，包括 $a=0$ 的情形。

</div>
