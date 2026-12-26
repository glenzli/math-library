# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

$H=-4$ 位于固相支，温度是 $-4/2=-2$，液相分数为 $0$。$H=0,1,3$ 都有温度 $0$，其液相分数分别是 $0,1/3,1$。$H=5$ 在液相支，温度是 $(5-3)/1=2$，液相分数为 $1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

左液右固时 $[H]=0-\ell=-4$，$[q]=3-7=-4$。故 $s'=[q]/[H]=1$，界面向右移动。交换通量读数后，$[q]=4$，而焓跳跃的方向未变，得到 $s'=-1$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

当 $T<0$，必有 $H=c_s T<0$；当 $T>0$，必有 $H=c_lT+\ell>\ell$。当 $T=0$，允许 $H\in[0,\ell]$。固相、液相两支都严格递增，且它们的非零温度符号相反，所以不同的焓只会在平段上给出相同温度。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

左侧为固相，故 $H_-=0$，右侧为液相，故 $H_+=\ell$。于是 $[H]=\ell$，代入跨界面守恒得到 $\ell s'=q_+-q_-$。相态交换改变焓跳跃的符号，因此同一个有符号通量差对应相反的速度。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

全熔化时 $H=\ell$，还需输入 $\ell-\ell/4=3\ell/4$。若只加这一半，即 $3\ell/8$，则新焓为 $\ell/4+3\ell/8=5\ell/8$，液相分数为 $5/8$。新旧状态都在相变平段上，温度保持为零。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

原温度为 $(-2,0,1)$。内向右的温度差分别为 $2,1$，按相邻差更新的焓增量为 $(1/4)(2,-1,-1)$。故新焓为 $(-3/2,3/4,15/4)$，温度为 $(-3/2,0,3/4)$。第一格仍为固相，第二格液相分数为 $(3/4)/3=1/4$，第三格全为液相。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

$0,1,2$ 都在平段 $[0,2]$ 中，所以温度分别为 $0,0,0$。每条格间边的温差为零，因此对任意 $\lambda$ 显式步都保持原焓值。这些格子可有不同的焓，分别对应液相分数 $0,1/2,1$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

三格都在固相支且 $c_s=1$，原温度就是 $(-2,-1,-2)$。两端各接收 $3/4$，更新为 $-5/4$；中格向两端各送 $3/4$，更新为 $-1-3/2=-5/2$。总和为 $-5/4-5/2-5/4=-5$，与原值一致。新的最小焓 $-5/2$ 低于原来的 $-2$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

$c_s^{-1}=1/2$、$c_l^{-1}=2$，故 $L_\beta=2$。$\lambda=K\Delta t/(\Delta x)^2=16\Delta t$，将它代入 $2\lambda L_\beta\le1$ 得 $64\Delta t\le1$，即充分条件是 $\Delta t\le1/64$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

由比较原则，$S_\lambda H\le S_\lambda K_0$。所以更新后各分量绝对差之和等于 $\sum_j[(S_\lambda K_0)_j-(S_\lambda H)_j]$。由守恒，这等于 $\sum_j(K_{0,j}-H_j)$，即原绝对差之和。乘 $\Delta x$ 得加权距离相同。推论 2.2 允许等号，逐分量有序的情形正给出一种等号条件。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

令 $T_1<0$ 且 $T_2>0$，于是 $H_1=T_1$、$H_2=1+T_2$。两格方程化为
$$
(1+\lambda)T_1-\lambda T_2=-1,\qquad
-\lambda T_1+(1+\lambda)T_2=1 .
$$
相加给 $T_1+T_2=0$，代回得 $T_1=-1/(1+2\lambda),T_2=1/(1+2\lambda)$。任何有限 $\lambda\ge0$ 都使 $T_1<0<T_2$，故分支自洽。所求焓是 $(-1/(1+2\lambda),1+1/(1+2\lambda))$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

假设 $T_2=0$，则第一格的输入为负迫使取 $T_1=H_1=-1/2$，它满足 $H_1+(T_1-0)=-1$。第二格要求 $H_2+(0-T_1)=1/2$，给出 $H_2=0$。这在 $[0,1]$ 中，故其温度确为零。由唯一性，温度为 $(-1/2,0)$，焓也是 $(-1/2,0)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

令 $a=\min_jY_j$、$b=\max_jY_j$。常量状态 $H_j=a$ 或 $H_j=b$ 的温度均为常量，故它们分别是以该常量焓为输入时的隐式解。把 $Y$ 夹在这两个输入之间，比较原则便把输出 $H$ 夹在 $a,b$ 之间。证明只用温度映射的单调性与常态的格间零通量，不必预先选择相态分支。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

若 $Y=H$，因 $\lambda>0$，方程给出 $\mathsf L T=0$。乘以 $T_j$ 并对格子求和，有 $\sum_j T_j(\mathsf LT)_j=\sum_{j=1}^{N-1}(T_{j+1}-T_j)^2=0$，故连通网格上 $T$ 为常量。反之，常温度确实给出不动点。若这温度不为零，$\beta$ 的对应焓值唯一，所以所有格子焓相同。若温度为零，每格可独立取任意 $H_j\in[0,\ell]$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

旧温度为 $(-1,1)$，所以显式步加上 $2(2,-2)$，得到 $(3,-2)$，超出原输入区间 $[-1,2]$。隐式步由练习 3.1 的公式给出 $(-1/5,6/5)$，仍在原区间内。显式输出总和是 $3-2=1$，隐式输出总和是 $-1/5+6/5=1$，二者都与原输入总和一致。

</div>
