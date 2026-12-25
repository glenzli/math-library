# 第三十章　一个材料有无数个松弛时钟，最快的信号由谁决定

前两章只需跟踪一个能够松弛的支路，就已看出有限传播和长波近似是两件事。现在让材料拥有一整列、甚至连续分布的松弛速率。瞬时模量有限时，哪些时钟会抬高最快的波速？波前到达以后，测量值是否一定会突然跳起来？答案分别用到谱权重的总量和速率的一阶矩。两者可以一项有限、一项无穷，因而有有限的到达时间并不等于有明显的冲击跳跃。

## 30.1　所有支路各有一只弹簧，但功率只走一条通道

取一维均匀材料，密度 $\rho>0$，已完全松弛的模量 $G_\infty\ge0$。用 $(0,\infty)$ 上的非负有限测度 $\mu(dr)$ 记录速率 $r$ 所占的模量。设瞬时模量
$$
                   G_0=G_\infty+\mu((0,\infty))>0 .
$$
记速度为 $v$、应变为 $\varepsilon$，令 $b_r$ 是速率 $r$ 支路的弹性应变。它系着自己的弹簧，在应变改变时积累，在应变保持时以速率 $r$ 放松。方程为
$$
 \varepsilon_t=v_x,\qquad
 \rho v_t=\sigma_x,\qquad
 \partial_t b_r=v_x-r b_r,\qquad
 \sigma=G_\infty\varepsilon+\int b_r\,\mu(dr).
\tag{30.1}
$$
这是上一章单支路的延伸；当 $\mu$ 是若干带正权重的点质量时，积分就是并联支路的应力和。把 $v,\varepsilon,b_r$ 分别乘进各自方程，得到
$$
 \mathcal E=\tfrac12\rho v^2+\tfrac12 G_\infty\varepsilon^2
                            +\tfrac12\int b_r^2\,\mu(dr),\qquad
                  \mathcal E_t-(v\sigma)_x=-\int r b_r^2\,\mu(dr).
\tag{30.2}
$$
以下能量论证应用于足够光滑、可以在积分下求导的解。对于支路初值为零且 $v_x$ 有界的有限时间窗，公式 $b_r(t)=\int_0^t e^{-r(t-\tau)}v_x(\tau)d\tau$ 含有因子上界 $\min(t,1/r)$，可直接控制 $r b_r^2$ 及 $b_r\partial_t b_r$ 的谱积分；并不需要假定 $\int r\,d\mu$ 为有限值。

**命题 30.1（有限能量传播锥）。** 总能量的传输速度不超过 $c_\infty=\sqrt{G_0/\rho}$，即 $|v\sigma|\le c_\infty\mathcal E$。若初始状态在某区间内全为零，则在该区间两端各以 $c_\infty$ 向内移动所围成的区域中，$v$ 与 $\sigma$ 保持零。

**证明。** 对应变与全部 $b_r$ 作带权 Cauchy–Schwarz：
$$
           |\sigma|^2\le G_0\left(G_\infty\varepsilon^2+\int b_r^2d\mu\right).
$$
再将速度的平方计入 (30.2)，用 $2ab\le a^2+b^2$ 得通量界。在缩小的区间上积分 (30.2)，两个移动端点各扣去 $c_\infty\mathcal E$，至多抵消进入的通量；内部耗散非正，故区间能量至多保持初始零值。于是 $v=0$ 且由应力不等式 $\sigma=0$。这证明传播限制，既不假定能量穿过波前后有跳跃，也不宣称任意资料的解必然存在。$\square$

## 30.2　半直线里，拉普拉斯变换分出延迟和衰减

让初始状态为零，边界 $x=0$ 给定速度 $f(t)$，在 $x>0$ 取向空间无穷远衰减的拉普拉斯解。以波浪号表示时间拉普拉斯变换，先对实 $s>0$ 计算。由 (30.1)，$s\widetilde\varepsilon=\widetilde v_x$、$(s+r)\widetilde b_r=\widetilde v_x$，所以
$$
 \widetilde\sigma=\frac{M(s)}s\,\widetilde v_x,\qquad
 M(s)=G_\infty+\int\frac{s}{s+r}\,\mu(dr).
$$
动量式给 $\widetilde v_{xx}=\rho s^2\widetilde v/M(s)$；$M(s)>0$，因此取衰减支得到
$$
   \widetilde v(x,s)=\widetilde f(s)e^{-xB(s)},\qquad
              B(s)=s\sqrt{\frac{\rho}{M(s)}} .
\tag{30.3}
$$
由 $M(s)\to G_0$，$B(s)=s/c_\infty+o(s)$。因而把传播写成 $e^{-xs/c_\infty}$ 这一时延因子与余下的 $e^{-x A(s)}$，其中 $A(s)=B(s)-s/c_\infty\ge0$。这两项不宜混为一个「随频率变化的时间」；取 $s$ 很大时，后一个因子的大小由下面的量决定。一般正谱的复波数和波前分析可参阅 [Hanyga 的工作](https://doi.org/10.1016/j.wavemoti.2013.03.002)。

## 30.3　谱权重总量有限，并不保证速率平均值有限

**命题 30.2（速率矩与阶跃的波前高度）。** 置 $m_1=\int r\,\mu(dr)\in[0,\infty]$。则
$$
                       \lim_{s\to\infty} A(s)=\frac{m_1}{2G_0c_\infty},
\tag{30.4}
$$
允许右边为正无穷。给单位速度阶跃 $f(t)=1$（$t>0$），若固定 $x>0$ 的响应是局部有界、指数阶、在 $t<x/c_\infty$ 为零且在到达点有右极限，那么其右极限等于 $e^{-xm_1/(2G_0c_\infty)}$，无穷时取零。

**证明。** 写 $\Delta(s)=G_0-M(s)$。有 $s\Delta(s)=\int sr/(s+r)\,\mu(dr)$，积分的被积函数单调趋于 $r$，所以 $s\Delta(s)\to m_1$。再用恒等式
$$
          A(s)=\frac{s\Delta(s)}
          {G_0c_\infty\sqrt{1-\Delta(s)/G_0}\,[1+\sqrt{1-\Delta(s)/G_0}]} ,
$$
由于 $\Delta(s)\to0$，即得 (30.4)。若 $\tau=x/c_\infty$，延迟后的响应 $w(t)=v(x,t+\tau)$ 的变换是 $s^{-1}e^{-xA(s)}$。对存在右极限的 $w$，$s\int_0^\infty e^{-st}w(t)\,dt\to w(0^+)$：在短小区间用右连续极限估计，远处尾部因指数阶且 $s$ 大而消失。应用这个初值结论便得所述高度。$\square$

这里只在右极限存在时给出了跳跃数值，不能从拉普拉斯极限反向宣布所有曲线都有右极限。但是，对非零边界阶跃，若响应满足这些局部有界和增长条件、并且已知不早于 $x/c_\infty$，它也不可能在该时刻以后再空白一个正长度的时段：额外延迟 $\delta>0$ 会迫使 $s\widetilde v=O(e^{-s(x/c_\infty+\delta)})$，与 $B(s)/s\to1/c_\infty$ 不符。到达得早与能否在第一次到达时量到跳跃是不同问题。下一章给一个右极限为零、但到点后立即非零的显式解。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　通量上界能否在某个状态取等。** 假设 $G_\infty>0$ 且 $\mu$ 非零，求应力的 Cauchy–Schwarz 界和速度配对不等式同时取等时的非零状态。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　一段均匀的松弛速率。** 设 $\mu$ 在 $[r_1,r_2]$ 上均匀、总量为 $G_1>0$，其中 $0<r_1<r_2$。计算 $M(s),c_\infty$ 与 (30.4) 的极限；在命题的右极限条件下给阶跃跳幅。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　回到单支 Maxwell。** 令 $G_\infty=0,\ \mu=G_1\delta_{r_0}$。求精确的 $B(s)$ 及其在 $s\downarrow0$ 与 $s\to\infty$ 的首项；高频展开另外写出常数项。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　总量有限却没有速率均值。** 取 $\mu(dr)=G_1\beta r_0^\beta r^{-1-\beta}\mathbf1_{[r_0,\infty)}\,dr$，$G_1,r_0>0,\ 0<\beta<1$。算 $G_0,m_1$，再作 $r=sy$，给 $A(s)$ 的领先幂次与系数。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　边界不是阶跃也没有额外的暗延迟。** 令边界速度 $f(t)=t^k$（$t>0$，$k$ 是非负整数）。由 (30.3) 算 $s\to\infty$ 时 $-s^{-1}\log|\widetilde v(x,s)|$ 的极限，说明该极限对局部有界、指数阶响应的额外延迟意味着什么。

</div>

[查看习题解答](SOLUTIONS.md#第三十章)
