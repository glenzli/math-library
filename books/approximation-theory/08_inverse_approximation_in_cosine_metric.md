# 第八章　逼近得快，究竟说明哪一种光滑

同样是最佳误差按 $n^{-\alpha}$ 下降，一个函数可以在中间相当平滑，却在端点有尖角。若只问普通水平距离上的连续性，这两处会得到一个偏弱的共同答案。第七章解释了原因：多项式在端点附近本来就能变化得更快。把区间看成余弦投影，换回等距的角度坐标，才读得出逼近速度的恰当逆结论。

## 8.1 把次数当成角方向的频率

对 $f\in C([-1,1],\mathbb R)$，仍令 $E_n(f)=\inf_{p\in\mathcal P_n}\|f-p\|_\infty$。设 $g(t)=f(\cos t)$，它是实值、连续、$2\pi$ 周期的偶函数。把 $g$ 用次数至多 $n$ 的三角多项式逼近，最优一致误差恰为 $E_n(f)$：代数多项式经 $\cos t$ 代入变成偶三角多项式；反过来，偶三角多项式由 $\cos(jt)=T_j(\cos t)$ 变回代数多项式。若候选三角多项式不偶，可与它在 $-t$ 的值求平均，误差不增。这里采用的角距离为
$$
d_{\cos}(x,y)=|\arccos x-\arccos y|\qquad(-1\le x,y\le1).
$$
在 $[0,\pi]$ 上直接用这个距离即可；而对周期函数 $g$，也可以在整条实线上用角坐标差 $|s-t|$ 来写估计。

**定理 8.1（角尺度的直接与逆界）。** 固定 $0<\alpha<1$。存在有限常数 $C_1(\alpha),C_2(\alpha)$，使下列两件事成立。

若 $|g(s)-g(t)|\le H|s-t|^\alpha$ 对所有 $s,t\in\mathbb R$ 成立，则 $E_n(f)\le C_1(\alpha)H(n+1)^{-\alpha}$ 对每个 $n\ge0$ 成立。反之，若存在 $A\ge0$ 使
$$
E_n(f)\le A(n+1)^{-\alpha}\quad(n\ge0),
$$
则 $|g(s)-g(t)|\le C_2(\alpha)A|s-t|^\alpha$ 对所有 $s,t\in\mathbb R$ 成立。

**证明。** 直接界用第五章的偶、非负、归一化核 $J_m$。它的平均距离 $\int |u|J_m(u)\,d\mu(u)$ 至多为 $C_0/m$（$C_0=3\pi/2$，引理 5.3）。卷积 $g*J_m$ 为次数至多 $2m-2$ 的偶三角多项式，且
$$
\|g-g*J_m\|_\infty
\le H\int |u|^\alpha J_m(u)\,d\mu(u)
\le H(C_0/m)^\alpha .
$$
最后一个不等式来自 $r\mapsto r^\alpha$ 的凹性。取 $m=\lfloor n/2\rfloor+1$ 即得一个只依赖 $\alpha$ 的常数。

为证明逆界，先减去一个最佳常数，使 $\|f\|_\infty=E_0(f)\le A$，这不改变误差和函数增量。对每个 $j\ge0$，取一个次数至多 $2^j$ 的最佳多项式 $p_j$，由第二章知它存在。令
$$
P_j(t)=p_j(\cos t),\qquad D_j(t)=P_{j+1}(t)-P_j(t).
$$
有 $\|P_j-g\|_\infty\le A2^{-\alpha j}$、$\|P_0\|_\infty\le2A$，所以
$$
g=P_0+\sum_{j=0}^{\infty}D_j,\qquad
\|D_j\|_\infty\le2A2^{-\alpha j},\qquad
\|D_j'\|_\infty\le4A2^{(1-\alpha)j}.
$$
前两式由逐项相减和一致收敛得到，导数界由定理 7.1 乘上最高次数 $2^{j+1}$ 得到。

设 $\delta=|s-t|\in(0,1]$，取整数 $J\ge0$ 使 $2^{-(J+1)}<\delta\le2^{-J}$。在 $j<J$ 的部分，用导数界控制每项增量；在 $j\ge J$ 的部分，只需用每项两倍的最大值。于是
$$
|g(s)-g(t)|
\le 2A\delta+4A\delta\sum_{j<J}2^{(1-\alpha)j}
+4A\sum_{j\ge J}2^{-\alpha j}.
$$
两个几何和分别不超过只依赖 $\alpha$ 的常数乘 $\delta\,2^{(1-\alpha)J}$ 与 $2^{-\alpha J}$，都被常数倍的 $\delta^\alpha$ 控制。若 $\delta>1$，用 $|g(s)-g(t)|\le2A$。逆界完成。

这也给普通坐标上的两个读法。在 $x,y\in[-r,r]$、$0<r<1$ 时，$d_{\cos}(x,y)\le |x-y|/\sqrt{1-r^2}$，所以在固定内区能保留指数 $\alpha$。在全区间，设 $x=\cos s,y=\cos t$、$s,t\in[0,\pi]$，则
$$
|x-y|=2\sin((s+t)/2)\sin(|s-t|/2)
\ge2\sin^2(|s-t|/2)\ge \frac{2}{\pi^2}|s-t|^2 .
$$
这里 $\sin((s+t)/2)$ 不小于 $\sin(|s-t|/2)$，因为前一个角在 $|s-t|/2$ 与 $\pi-|s-t|/2$ 之间。因此在全区间可统一推出的是指数 $\alpha/2$ 的普通 Hölder 界。

**例题 8.2（端点为什么会损失一半指数）。** 取 $f(x)=(1-x)^{\alpha/2}$，则 $g(t)=2^{\alpha/2}|\sin(t/2)|^\alpha$。对 $a,b\ge0$，$|a^\alpha-b^\alpha|\le |a-b|^\alpha$：固定差 $d=a-b\ge0$，函数 $(b+d)^\alpha-b^\alpha$ 随 $b$ 增大而不增，所以至多为 $d^\alpha$。再用 $|\sin(t/2)|$ 的 Lipschitz 界，便知 $g$ 按角度是 $\alpha$-Hölder，故 $E_n(f)=O(n^{-\alpha})$。但 $|f(1-h)-f(1)|=h^{\alpha/2}$，在端点无法把普通坐标的指数换成任何更大的数。降一半并非证明中无谓的放宽。

## 8.2 临界指数一：一阶差有对数，二阶差没有

**命题 8.3（临界角尺度）。** 若 $E_n(f)\le A/(n+1)$ 对所有 $n\ge0$ 成立，则存在常数 $C$，使对所有 $t\in\mathbb R$、$0<\delta\le1$，
$$
|g(t+\delta)-g(t)|\le C A\delta(1+\log(1/\delta)),\qquad
|g(t+\delta)-2g(t)+g(t-\delta)|\le C A\delta .
$$

**证明。** 沿用定理 8.1 的分解和截断点 $J$。现在 $\|D_j'\|_\infty\le4A$，低频增量和至多 $4A\delta J$，高频和仍为 $O(A\delta)$，连同 $P_0$ 即得第一式。对二阶对称差，任意二次连续可微的 $h$ 满足
$$
|h(t+\delta)-2h(t)+h(t-\delta)|
\le\delta^2\|h''\|_\infty ;
$$
用两次微积分基本定理，把差写成在 $[0,\delta]^2$ 上对 $h''(t+u-v)$ 的二重积分，即得此界。因三角次数不因求导增加，定理 7.1 连用两次给 $\|D_j''\|_\infty\le8A2^{j}$。低频的二阶差和至多为 $8A\delta^2\sum_{j<J}2^j=O(A\delta)$；高频按 $4\|D_j\|_\infty$ 估计，仍为 $O(A\delta)$。$P_0$ 的二阶差至多 $2A\delta^2$，故得第二式。

**反例 8.4（临界条件不能直接读成 Lipschitz）。** 取
$$
f(x)=\sum_{k=2}^{\infty}2^{-k} T_{2^k+1}(x).
$$
由 $\|T_n\|_\infty=1$，级数一致收敛。若 $2^J+1\le n<2^{J+1}+1$，截去 $k>J$ 后得 $E_n(f)\le2^{-J}$；连同 $n<5$ 的几个次数可统一写成 $E_n(f)\le3/(n+1)$。但令 $t_0=\pi/2$、$\delta_J=2^{-J-2}$，则 $g(t_0)=0$，而
$$
g(t_0+\delta_J)=-\sum_{k=2}^{\infty}2^{-k}\sin((2^k+1)\delta_J).
$$
在 $2\le k\le J$ 时，正弦自变量在 $(0,1/2]$，所以每项的绝对值至少是 $\delta_J/2$，且同号。尾和的绝对值不超过 $2^{-J}=4\delta_J$。于是
$$
\frac{|g(t_0+\delta_J)-g(t_0)|}{\delta_J}\ge \frac{J-1}{2}-4\longrightarrow+\infty.
$$
故 $g$ 不是 Lipschitz；由于 $|\cos(t_0+\delta_J)-\cos t_0|\le\delta_J$，$f$ 连在中点 $0$ 处的 Lipschitz 界也不满足。这次失败与端点坐标压缩无关，而是许多低频段的斜率可以同向叠加。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1（两个端点一起变尖）。** 对 $0<\alpha<1$，设 $f(x)=(1-x^2)^{\alpha/2}$。证明 $E_n(f)=O((n+1)^{-\alpha})$，且在任一端点附近无法用大于 $\alpha/2$ 的普通 Hölder 指数约束和端点的差。不要把这个上界误读成已经求出了最佳误差的精确渐近式。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2（只知道二进尺度上的误差）。** 若只对 $n=2^j$ 知道 $E_n(f)\le A2^{-j\alpha}$（$j\ge0$，$0<\alpha<1$），证明对所有 $n\ge1$ 有 $E_n(f)\le 2^\alpha A n^{-\alpha}$。再证明减去一个固定的一次多项式后，余下部分满足定理 8.1 的逆界假设，并讨论原函数的角度 Hölder 界还需加上什么量。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3（更快的速率先保证角导数）。** 若 $1<\alpha<2$ 且 $E_n(f)\le A(n+1)^{-\alpha}$ 对所有 $n\ge0$ 成立，证明 $g$ 连续可微且 $g'$ 是 $\alpha-1$ 阶 Hölder 函数。再证明 $|f(x)-f(1)|\le C_\alpha A(1-x)^{\alpha/2}$。可在定理 8.1 的分解中先证明导数级数一致收敛。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4（用二阶差做一次直接估计）。** 若 $g(t)=f(\cos t)$ 满足 $|g(t+u)-2g(t)+g(t-u)|\le A|u|$ 对所有 $t,u\in\mathbb R$ 成立，用第五章核的偶性证明 $E_n(f)\le C A/(n+1)$。与命题 8.3 合在一起说明临界速率实际刻画的是哪种差分条件。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5（何时连普通导数也能在端点收敛）。** 若 $\alpha>2$ 且 $E_n(f)\le A(n+1)^{-\alpha}$ 对所有 $n\ge0$ 成立，证明 $f\in C^1[-1,1]$（端点取单侧导数）。对每个最佳多项式 $p_n\in\mathcal P_n$、$n\ge1$，再证明 $\|p_n'-f'\|_\infty\le C_\alpha A n^{2-\alpha}$。

</div>
