# 第三十一章　双井振子走一趟分界轨道，驱动力最多能补回多少阻尼损失

一个双井振子可以留在一个势阱里，也可以跨过中央的坡顶。恰在两类运动之间的分界轨道上，振子从坡顶很慢地出发，在一侧折回，又渐近返回原处。若加入微弱的阻尼和周期外力，原来的分界环不再能靠机械能守恒判断。本章先找出未受力的精确同宿轨道，再算沿这一整趟运动的能量收支：损失与补偿的相对大小，会决定后面可不可能出现横截相交。

## 31.1　一条在两端都回到原点的曲线

取无量纲双井振子
$$
 \dot q=p,\qquad \dot p=q-q^3+\varepsilon[-d p+g\cos(\omega t)],
 \tag{31.1}
$$
其中 $d>0,\ g\ge0,\ \omega>0$ 固定，$\varepsilon$ 为小正参数。未扰动机械能为
$$
 H(q,p)=\tfrac12p^2-\tfrac12 q^2+\tfrac14 q^4 .
$$
势函数在 $q=\pm1$ 有极小值，$q=0$ 是坡顶；原点对应的线性化有特征值 $\pm1$，所以它是双曲鞍点。这与[单摆分界轨道](10_pendulum_separatrix_and_log_period.md)一样，等能量运动可在鞍点附近停得越来越久，但这里有两只对称的分界环。

**命题 31.1（右侧同宿轨道）。** 当 $\varepsilon=0$ 时，$H=0$ 的右侧环可参数化为
$$
 q_h(t)=\sqrt2\,\operatorname{sech}t,\qquad
 p_h(t)=-\sqrt2\,\operatorname{sech}t\,\tanh t.
 \tag{31.2}
$$

**证明。** 第一式求导即得第二式。再用 $\operatorname{sech}''t=\operatorname{sech}t-2\operatorname{sech}^3t$，得 $q_h''=q_h-q_h^3$。两端 $t\to\pm\infty$ 都有 $(q_h,p_h)\to(0,0)$，故守恒的 $H$ 恒为零。右侧零能曲线满足 $p^2=q^2(1-q^2/2)$、$0\le q\le\sqrt2$；解先经过 $p>0$ 的一支，到 $q=\sqrt2$ 后折回 $p<0$ 的一支，所以覆盖整只右环。$\square$

## 31.2　耗散部分固定，外力部分由相位与频率决定

沿真实运动，$\dot H=\varepsilon[-d p^2+g p\cos(\omega t)]$。先沿未扰动的同宿轨道代入这个瞬时功率，令 $t_0$ 为经过折返点时的外力时间相位（按周期取模），得到一阶做功积分
$$
 M(t_0)=\int_{-\infty}^{\infty}
   \left[-d p_h(t)^2+g p_h(t)\cos(\omega(t+t_0))\right]\,dt .
 \tag{31.3}
$$
这称为该同宿环的 Melnikov 函数。两端因 $p_h$ 指数衰减而绝对可积。这里还没把它等同于真实受扰动轨道上的有限能差；这个关系需要下一章中的稳定、非稳定流形估计。

**定理 31.2（右环的一阶能量账）。** 式 (31.3) 可化为
$$
 M(t_0)=-\frac{4d}{3}
       +\frac{\sqrt2\pi g\omega}{\cosh(\pi\omega/2)}\sin(\omega t_0).
 \tag{31.4}
$$

**证明。** 对阻尼部分令 $s=\tanh t$，则 $\int p_h^2dt=2\int_{-1}^1 s^2ds=4/3$。驱动部分用 $p_h=\dot q_h$ 分部积分，没有边缘项，得到 $\omega\int q_h(t)\sin(\omega(t+t_0))dt$。$q_h$ 偶，所以只剩 $\omega\sin(\omega t_0)$ 乘 $\int q_h(t)\cos(\omega t)dt$。

为求这最后一项，取 $\operatorname{sech}z\,e^{i\omega z}$，在高度 $i\pi$ 的矩形上积分后放宽左右边。上边上 $\operatorname{sech}(z+i\pi)=-\operatorname{sech}z$、指数多出 $e^{-\pi\omega}$，再计入反向积分，实轴积分的总系数为 $1+e^{-\pi\omega}$。左右边趋零；唯一内部极点 $i\pi/2$ 的留数为 $e^{-\pi\omega/2}/i$。因而实轴上的变换是 $2\pi e^{-\pi\omega/2}/(1+e^{-\pi\omega})=\pi/\cosh(\pi\omega/2)$。乘 $\sqrt2$ 即得所需余弦积分。$\square$

## 31.3　零点、切触与无法补足是三个不同情形

记 $A=\sqrt2\pi g\omega/\cosh(\pi\omega/2)$。$A<4d/3$ 时 $M$ 所有相位都为负；$A=4d/3$ 时只在正弦峰值处与零切触；$A>4d/3$ 时每周期有两个简单零点。判断能否在这一阶能量账上清零，比只比较 $g$ 和 $d$ 多一个频率因素。

对于固定阻尼，外力很慢时 $A/g$ 与 $\omega$ 成正比，因为一次同宿往返里近乎恒定的力对起、终状态相同的位移不起净功；外力过快时，正负相位迅速抵消，$A/g$ 反而指数变小。所以最有利的频率居中。这里只论理想小参数下的同宿环分裂问题；典型的受驱 Duffing 振子及其 Poincaré 映射研究见 [Holmes 的原论文](https://doi.org/10.1098/rsta.1979.0068)。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　分界环的转折点在哪里。** 从 $H=0$ 直接解出右侧两段 $p(q)$，找出最大 $q$ 和速度的符号，并检查 (31.2) 对每一段的覆盖。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　同一个驱动在左环上会怎样。** 用 $(-q_h,-p_h)$ 重算一阶做功，写出相位依赖，并说明临界驱动幅值是否变化。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　阻尼消耗积分为什么是常数。** 从 $H=0$ 的 $p(q)$ 直接对两段计算 $\int p_h^2 dt=\int p_h\,dq_h$，独立于双曲函数换元核对其值。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　最省驱动力的频率。** 固定 $d>0$，求使一阶临界幅值 $g_{\rm cr}(\omega)$ 最小的频率方程，证明正频解唯一，并比较零频和无穷频两端。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　怎样确保不是切触。** 当 $A>4d/3$，写出一个周期内两个零点的相位方程，并求零点处 $|M'(t_0)|$。与 $A=4d/3$ 时比较。

</div>

[查看习题解答](SOLUTIONS.md#第三十一章)
