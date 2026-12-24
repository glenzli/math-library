# 第七十九章　Stieltjes 反演：复平面上的读数，怎样还原实轴上的质量

实轴上的质量可以集中在一点，也可以平滑地分布在一段区间。二者放进同一个 Cauchy 核都会变成全纯函数。若只在实轴上逐点读极限，尖峰可能几乎处处看不见；若先让虚部在一个区间里累积，再让高度趋零，隐藏的质量就会回来。本章给出这种先积分后取极限的精确反演，并说明如何单独从一个点读出原子大小。

## 79.1 虚部是一份归一化的 Poisson 平均

令 $\mu$ 为实轴上的有限正 Borel 测度。对 $z\notin\mathbb R$ 定义
$$
                           m_\mu(z)=\int_{\mathbb R}\frac{d\mu(t)}{t-z}.
 \tag{79.1}
$$
分母次序与 [上一章](78_cauchy_boundary_values_and_plemelj_jumps.md) 相同，但这里不乘 $1/(2\pi i)$。当 $y>0$，
$$
 \frac1\pi\operatorname{Im}m_\mu(x+i y)
  =\int_{\mathbb R}P_y(x-t)\,d\mu(t),\qquad
 P_y(s)=\frac1\pi\frac{y}{s^2+y^2}.
 \tag{79.2}
$$
右侧非负；把它对 $x$ 在整条实轴积分，由 Tonelli 定理及 $\int_{\mathbb R}P_y=1$，得到 $\mu(\mathbb R)$。所以升到虚轴高度 $y$ 会模糊点与区间的区别，但不会增减总质量。此约定下正测度在上半平面产生非负虚部。

## 79.2 区间反演：端点各收到一半

**定理 79.1（Stieltjes 反演）。** 对固定的实数 $a<b$，
$$
 \lim_{y\downarrow0}\frac1\pi\int_a^b\operatorname{Im}m_\mu(x+i y)\,dx
 =\mu((a,b))+\tfrac12\mu(\{a\})+\tfrac12\mu(\{b\}).
 \tag{79.3}
$$

**证明。** 对每个 $t$ 先积核函数，得
$$
 K_y(t)=\int_a^b P_y(x-t)\,dx
 =\frac1\pi\left[
       \arctan\frac{b-t}{y}-\arctan\frac{a-t}{y}
             \right].
$$
核质量归一化，故 $0\le K_y\le1$。当 $y\to0$ 时，相减的两个反正切对 $t$ 在区间内、区间外、端点分别给出极限 $1,0,1/2$。按式（79.2）交换积分，再对 $t$ 用支配收敛，即得式（79.3）。

这个式子不需要测度有密度，所以能读回奇异质量。端点处的半权不是人为约定，而是对称核使夹在端点上的原子有半份质量落进积分窗口。

## 79.3 一个点的原子，与邻近的连续密度如何区分

**命题 79.2（点原子读数）。** 固定 $x$，则
$$
 \lim_{y\downarrow0}y\operatorname{Im}m_\mu(x+iy)=\mu(\{x\}).
 \tag{79.4}
$$
实际上整个复数满足 $y m_\mu(x+iy)\to i\,\mu(\{x\})$。

**证明。** 对虚部，其核是 $y^2/((t-x)^2+y^2)$，由 $1$ 支配，逐点趋于 $\mathbf1_{\{x\}}$。整个复数的核 $y/(t-x-iy)$ 的模也不超过 $1$；在 $t=x$ 的值是 $i$，其余点趋零。两个结论都由有限测度下的支配收敛得到。

例如 $\mu=\delta_0$ 时，$m_\mu(z)=-1/z$，虚部 $y/(x^2+y^2)$ 对每个固定 $x\ne0$ 都趋零。若因为这个逐点行为就宣布质量消失，会漏掉一个完整的原子；式（79.3）和式（79.4）都能看见它。

如果 $\mu$ 在 $x$ 附近恰由在 $x$ 连续的密度 $g$ 给出，则式（79.2）的边界极限等于 $g(x)$。证明时将密度截到一个较小邻域，正核归一和小尾性给出近似恒等；远处剩余测度的贡献由 $O(y)$ 控制。这里的边界极限与原子读数是不同数量：前者没有再乘 $y$，并要排除该邻域内的奇异部分。

## 79.4 以连续试函数复核恢复过程

对有界一致连续 $\varphi$，
$$
 \int_{\mathbb R}\varphi(x)\frac{\operatorname{Im}m_\mu(x+iy)}\pi\,dx
        \longrightarrow\int_{\mathbb R}\varphi(t)\,d\mu(t).
 \tag{79.5}
$$
交换积分后，括号里的内层是 $P_y$ 对 $\varphi$ 的平均。固定 $\delta>0$，在 $|x-t|<\delta$ 用一致连续性控制 $\varphi(x)-\varphi(t)$，其余区间只需用
$$
        \int_{|s|\ge\delta}P_y(s)\,ds\le\frac{2y}{\pi\delta}.
$$
先让 $y\to0$，再让 $\delta\to0$，内层平均一致趋于 $\varphi(t)$，乘有限测度便得式（79.5）。这给区间恢复以外另一种等价的辨认方式：积分过的边界数据可以区分有限测度，即使单独的逐点极限看不出这一点。

## 习题

<div data-mb-exercise="ch79-ex01">

**79.1** 取 $\mu=c\delta_{t_0}$，$c>0$。直接求 $m_\mu(z)$ 和式（79.4）的极限，再分别说明 $t_0$ 位于 $(a,b)$、在 $a$、或在 $[a,b]$ 之外时式（79.3）给什么。

</div>

<div data-mb-exercise="ch79-ex02">

**79.2** 对 $g(t)=\tfrac12\mathbf1_{[-1,1]}(t)$ 所给的概率测度，直接算 $\operatorname{Im}m_\mu(iy)$，并用式（79.3）计算在 $x\in[0,2]$ 对归一化虚部积分的极限。

</div>

<div data-mb-exercise="ch79-ex03">

**79.3** 令 $\mu=2\delta_0+\mathbf1_{[-1,1]}(t)dt$。求 $\operatorname{Im}m_\mu(iy)$，以及将它乘 $y$ 后的极限。再求式（79.3）在 $a=0,b=1$ 的值，指出其中原子贡献多少。

</div>

<div data-mb-exercise="ch79-ex04">

**79.4** 对有界且 Lipschitz 的 $\varphi$，用式（79.5）的分段估计给出具体的 $O(\sqrt y)$ 收敛上界。只需要测试函数的统一界、Lipschitz 常数和测度总质量。

</div>

<div data-mb-exercise="ch79-ex05">

**79.5** 设两份有限正测度 $\mu,\nu$ 在某列高度 $y_j\downarrow0$ 上，对每个实 $x$ 有 $\operatorname{Im}m_\mu(x+i y_j)=\operatorname{Im}m_\nu(x+i y_j)$。证明 $\mu=\nu$。若只知道两份上半平面虚部趋向实轴的逐点极限几乎处处相同，这个结论是否还成立？

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
