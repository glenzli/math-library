# 第十七章　走出锁频区间，为什么转速只按平方根抬升

锁频区间的右端点上，返回映射刚好和对角线相切。参数只多走一点，周期点确实消失了，但每圈经过原接触点附近时，位置仍然只能慢慢挪。这个局部等待拖慢了整圈的平均速度，而且不同接触点的等待要一处处相加，不能只看其中最慢的一点。本章直接数离散迭代的步数，把近乎停止的局部时间与跨过整圈的速率接在一起。这样既得到平方根次方，也得到由局部曲率、参数方向和一圈中接触点个数共同决定的常数。

## 17.1 先在一个接触点附近数步

设 $G_\delta$ 是保向圆同胚的提升，在 $\delta=0$ 附近对参数和相位联合 $C^3$，写 $\Delta_\delta(x)=G_\delta(x)-x$。假设 $\Delta_0(x)\ge0$，每周期恰有有限个零点 $x_1,\ldots,x_m$，且
$$
a_j=\partial_\delta\Delta_\delta(x_j)|_{\delta=0}>0,\qquad
b_j=\tfrac12\partial_x^2\Delta_0(x_j)>0.
$$
这里索引 $j$ 指本周期中哪个接触点；在接触点两侧，相位偏移用 $u=x-x_j$。本章只让正的 $\delta$ 趋于零，即朝离开锁频的一侧走。

**引理 17.1（局部积分与实际步数）。** 对充分小且固定的 $r>0$，从左向右跨过 $[x_j-r,x_j+r)$ 的一步步迭代中，记 $N_j(\delta)$ 为起点在该半开区间的步数，再记
$$
I_j(\delta,r)=\int_{-r}^r\frac{du}{\Delta_\delta(x_j+u)}.
$$
若轨道从不高于 $x_j-r$ 的相位开始，且后来确实跨出区间，则存在与 $r,\delta$ 无关的常数 $C$ 和只依赖 $r$ 的常数 $C_r$，在充分小的正 $\delta$ 下使得
$$
(1-Cr)(I_j(\delta,r)-C_r)\le N_j(\delta)
\le(1+Cr)(I_j(\delta,r)+C_r),\qquad
\sqrt\delta\,I_j(\delta,r)\to\frac{\pi}{\sqrt{a_jb_j}}.
$$

**证明。** Taylor 展开以及 $\partial_x\Delta_0(x_j)=0$ 给出
$$
\Delta_\delta(x_j+u)=a_j\delta+b_j u^2+
O(\delta^2+\delta|u|+|u|^3).
$$
因为 $a_j,b_j>0$，在固定的充分小邻域以及充分小的正 $\delta$ 下，这个量夹在两个正的常数乘 $(\delta+u^2)$ 之间。对积分作代换 $u=\sqrt\delta\,y$，把区间外的被积函数延成零。$\delta/\Delta_\delta(x_j+\sqrt\delta\,y)$ 逐点趋于 $(a_j+b_j y^2)^{-1}$，并由 $C/(1+y^2)$ 控制，所以支配收敛给 $\sqrt\delta I_j\to\int_{\mathbb R}(a_j+b_j y^2)^{-1}dy=\pi/\sqrt{a_jb_j}$。

再看首次越过左端点和首次越过右端点时的相位。因 $G_\delta$ 递增，任何一次从端点左边跳过去，落点都不会超过这个端点的一步像。端点处的位移为 $O(r^2+\delta)$，因此当 $0<\delta\le r^2$ 时，入口和出口的超越量均不超过 $C'r^2$；取小 $r$ 保证没有跳过瓶颈区间。实际行走覆盖区间与固定积分区间的差，只是边缘处宽为 $O(r^2)$ 的两小段。在这些小段上 $|u|\ge r/2$，所以它们对积分值的影响至多是只依赖 $r$ 的常数。

在每一步 $[x,G_\delta(x)]$（起点在瓶颈区间）上，由光滑性和零点的一阶相位导数为零，$\sup|\partial_x\Delta_\delta|\le Cr$，因为整步仍位于 $|u|\le2r$。于是任意步内点 $z$ 满足
$$
|\Delta_\delta(z)-\Delta_\delta(x)|
\le Cr\,\Delta_\delta(x).
$$
每一步的长度就是 $\Delta_\delta(x)$，故 $\int_x^{G_\delta(x)} dz/\Delta_\delta(z)$ 介于 $(1+Cr)^{-1}$ 与 $(1-Cr)^{-1}$ 之间。对所有瓶颈步求和，再加入入口与出口的小段误差，得到给定的不等式。这个比较用的是离散映射的一步长度，没有把它直接替换成微分方程。

## 17.2 一圈的总时间必须把各处瓶颈相加

**定理 17.2（脱锁的平方根律）。** 在上述假设下，对充分小的 $\delta>0$ 有 $\rho(G_\delta)>0$，且
$$
\lim_{\delta\downarrow0}\frac{\rho(G_\delta)}{\sqrt\delta}
=\left(\pi\sum_{j=1}^m\frac{1}{\sqrt{a_j b_j}}\right)^{-1}.
$$

**证明。** 引理的局部正下界加上补集上 $\Delta_0$ 的正最小值，给出每个小 $\delta>0$ 的 $\Delta_\delta$ 处处严格正，故旋转数严格正。将 $r$ 取到使各瓶颈不相交；把一个周期的起点 $y$ 选在第一个瓶颈的左端点。考虑从 $y$ 出发的轨道，记首次到达 $[y+k,\infty)$ 的迭代编号为 $n_k$，$k=0,1,\ldots$。这些编号都有限，因步长有正下界。对相邻两个编号之间的步数 $n_{k+1}-n_k$，引理给出本周期各个瓶颈的步数上、下界。对恰在第一瓶颈入口开始的周期，起点仍然位于它的左端与该点一步像之间，所以入口同样符合引理中的误差估计。

瓶颈外每一步的起点处有统一正下界（固定 $r$），因此其步数在每周期至多 $O_r(1)$，对周期编号一致。这也可从总行走距离至多 $1+\sup\Delta_\delta$ 直接推出。故任意一圈的步数，在只依赖 $r$ 的加性误差之外，被 $(1-Cr)\sum_j I_j$ 和 $(1+Cr)\sum_j I_j$ 夹住。参数固定时，$G_\delta^{n_k}(y)$ 在 $y+k$ 与 $y+k+\sup\Delta_\delta$ 之间；第十五章的旋转数极限给 $\rho(G_\delta)=\lim_{k\to\infty} k/n_k$。于是同一对界也夹住 $1/\rho(G_\delta)$。乘 $\sqrt\delta$ 并令 $\delta\downarrow0$，引理给出同一常数的 $(1-Cr)$、$(1+Cr)$ 倍，再令 $r\downarrow0$ 即得结论。

这个常数是等待时间总和的倒数，不是各瓶颈速率的平均。若接触更平（例如首项是四次而非二次），逐步积分比较仍可用，但尺度会变；练习 17.5 给出具体例子。连续系统鞍结的相关尺度和退化情形可参见 [Kuehn 的研究](https://arxiv.org/abs/0807.1546)；上面的论证直接针对本书的离散返回映射。

## 17.3 回到有理锁频舌的端点

**推论 17.3（从返回映射换回原旋转数）。** 设第十六章的 $f$ 另外属于 $C^3$。固定 $\varepsilon$，令 $\omega_0=\max W_\varepsilon(x)$ 为 $p/q$ 锁频区间的上端点，并假设每个全局最大值都是非退化的，即在最大点 $W'_\varepsilon=0,\ W''_\varepsilon<0$。令
$$
\Delta_\delta(x)=F_{\omega_0+\delta,\varepsilon}^q(x)-p-x.
$$
则第 17.2 节的常数适用，且
$$
\rho(F_{\omega_0+\delta,\varepsilon})-\frac pq
=\frac{\sqrt\delta}{q\pi\sum_j(a_j b_j)^{-1/2}}+o(\sqrt\delta).
$$

**证明。** 由第十六章 $H_\omega>0$ 且 $H(x,W_\varepsilon(x))=0$，故 $\Delta_0\ge0$，零点正是 $W_\varepsilon$ 的全局最大点。非退化最大点孤立，且这些最大点构成闭子集，所以在一周期中只有有限个。对隐方程求两次相位导数，在最大点给出 $\Delta_0''(x_j)=-H_\omega W_\varepsilon''(x_j)>0$，参数导数 $a_j=H_\omega>0$。取 $G_\delta=F_{\omega_0+\delta,\varepsilon}^q-p$ 后，$G_\delta^n=F_{\omega_0+\delta,\varepsilon}^{qn}-np$，故 $\rho(G_\delta)=q\rho(F_{\omega_0+\delta,\varepsilon})-p$。代入定理即可。

**例题 17.4（读出整数上端点的常数）。** 设 $F_\omega(x)=x+\omega-A\sin(2\pi x)$，其中 $0<2\pi A<1$，整数 $m$ 的锁频上端是 $\omega_0=m+A$。求上端点外的转速首项。

**解。** 这里 $q=1$，返回映射位移为 $\delta+A(1-\sin(2\pi x))$。唯一接触点是 $x=1/4$ 模一，局部参数系数为 $1$，相位二次系数为 $2\pi^2 A$。因此
$$
\rho(F_{\omega_0+\delta})-m=\sqrt{2A}\sqrt\delta+o(\sqrt\delta).
$$
即便此时映射恰在别的有理区间上，公式仍约束实值旋转数的抬升；它没有假定脱锁以后立刻进入全无周期点的区域。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 取 $r\ge1$ 为整数，$G_\delta(x)=x+\delta+c(1-\cos(2\pi r x))$，其中 $0<2\pi r c<1$。求 $\rho(G_\delta)/\sqrt\delta$ 的极限，并解释 $r$ 为什么在结果中消掉。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 令 $\Delta_\delta(x)=\delta+c(1-\cos(4\pi x))(2+\cos(2\pi x))$，其中 $0<c<1/(16\pi)$。核对 $G_\delta(x)=x+\Delta_\delta(x)$ 严格递增，求两个瓶颈共同决定的旋转数首项。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 对例 17.4 的整数下端点 $\omega=m-A$，再向下移动 $\delta>0$。用反射把左向运动变成右向运动，给出此时 $\rho(F_\omega)-m$ 的首项。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 对既约 $p/q$，考虑 $F_\delta(x)=x+p/q+\delta+c(1-\cos(2\pi qx))$，其中 $0<2\pi q c<1$。分别用可交换的平移分解，以及把推论 17.3 中的方法直接用于 $F_\delta^q-p$，计算脱锁后的 $\rho(F_\delta)-p/q$ 首项。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 取 $G_\delta(x)=x+\delta+c(1-\cos(2\pi x))^2$，其中 $0<c<1/(8\pi)$。解释定理 17.2 为什么不能直接使用，再用单步积分比较证明 $\rho(G_\delta)$ 的阶数是 $\delta^{3/4}$，即它夹在两个正的常数乘 $\delta^{3/4}$ 之间。

</div>
