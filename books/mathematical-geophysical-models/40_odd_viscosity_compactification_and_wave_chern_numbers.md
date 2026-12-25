# 第四十章　波数无穷远处的极化，为什么决定另一个整数

上章在固定旋转方向的海面上算出一个整数，但顺着两条不同的波数射线走到远处，波的极化并不会越走越像。现在给方程增加一个只在很短波长下才显著的项。它没有普通黏性的耗散，却会把所有短波极化推向同一个极限。想象逐次扩大测量波数的圆盘：在任何给定圆盘上，新增的项都能小到几乎看不出来；如果先把整个频域都测完，却会得到另一个整数。这一章把两种极限的差额算清，并区分真正的波带不变量和边界上到底会出现几支波的问题。

## 40.1　一个不耗散的高波数修正

把 (39.1) 动量式中的 $f$ 换成空间算子 $f+\nu\Delta$，其中 $\Delta=\partial_x^2+\partial_y^2$，$\nu\neq0$ 是有符号常量。动量式仍然分别是 $u_t=(f+\nu\Delta)v-\phi_x$ 和 $v_t=-(f+\nu\Delta)u-\phi_y$。在整平面上取足够快衰减的光滑解，或取周期边界。新加项在积分能量中的贡献为
$$
 \nu\int (u\Delta v-v\Delta u)\,dx\,dy=0,
$$
因为分部积分把两项变成同一个量再相减。它称为奇黏性，本章只使用这种具体的、能量守恒的线性算子；不把它理解成测得的短波海洋流变定律。

在 Fourier 空间，
$$
 b(r)=f-\nu r^2,\qquad
 \boldsymbol d(\boldsymbol k)=(k_y,-k_x,-b(r)),\qquad
 \omega_m=m\sqrt{r^2+b(r)^2}.
 \tag{40.1}
$$
若 $f\neq0$，三个频带在每个有限波数都互不相交，因为 $r^2+b(r)^2=0$ 必先有 $r=0$，而 $b(0)=f$。特别地，当 $f\nu>0$ 时，$b$ 会在 $r=\sqrt{f/\nu}$ 换号，波带间隔在那里仍为正。不能用高波数修正后「有效 Coriolis 参数为零」单独判断频带是否合拢。

## 40.2　无穷远的极化补得上，曲率才成为 Chern 数

**命题 40.1（光滑的一点紧化）。** 若 $f\nu\neq0$，(40.1) 的三个谱投影光滑延伸到 $\mathbb R^2$ 的一点紧化球面。该球面以原平面 $dk_x\wedge dk_y$ 延伸来的取向定向。

**证明。** 用 $\boldsymbol K=\boldsymbol k/|\boldsymbol k|^2$ 作无穷远邻域坐标；补点是 $\boldsymbol K=0$。由 (40.1)，方向 $n=\boldsymbol d/|\boldsymbol d|$ 写作
$$
 n(\boldsymbol K)=
 \frac{(K_y,-K_x,\nu-f|\boldsymbol K|^2)}
 {\sqrt{|\boldsymbol K|^2+(\nu-f|\boldsymbol K|^2)^2}}.
 \tag{40.2}
$$
分母在零处为 $|\nu|>0$，故补点光滑，且 $n(\infty)=(0,0,\operatorname{sgn}\nu)$。谱投影是 $i[n]_\times$ 的固定多项式 (39.9)，当然也光滑延伸。注意延伸的是极化线，不是发散的本征频率。$\square$

这里可用初等拼相位的方法理解第一 Chern 数：闭合取向曲面上的一维复本征空间，局部可以选单位态；在两块选取的区域的公共边界上，两种单位态差一个取值于单位圆的函数。用 Stokes 公式，曲率积分除以 $2\pi$ 是这个相位沿边界绕行的有符号整数。对于此处的单位球面标架，$e^{i m\varphi}w_m$ 在北极延伸，$e^{-i m\varphi}w_m$ 在南极延伸；在交叠区域，两者相差 $e^{2im\varphi}$。延伸可从 (39.4) 的球坐标分量看出：乘相位后在相应极点出现的二次角项总带因子 $1\mp\cos\theta=\sin^2\theta/(1\pm\cos\theta)$，可以写成局部直角坐标的光滑二次式。将这套局部规范拉回波数球面，便能直接用 (39.5) 的曲率定义
$$
 C_m=\frac{1}{2\pi}\int_{\mathbb R^2\cup\{\infty\}}\mathcal F_m.
 \tag{40.3}
$$
可计算这个整数而不必实际找出任何单一的全域单位本征向量。

**定理 40.2（旋转浅水的波带 Chern 数）。** 对 $f\nu\neq0$，$C_0=0$，且
$$
 C_m=m\big(\operatorname{sgn}f+\operatorname{sgn}\nu\big),\qquad m=\pm1.
 \tag{40.4}
$$
有限半径的曲率通量和曲率密度分别为
$$
 \begin{aligned}
 \mathscr C_m(R)&=m\left(\operatorname{sgn}f-\frac{f-\nu R^2}{\sqrt{R^2+(f-\nu R^2)^2}}\right),\\
 \mathcal F_m&=\frac{m(f+\nu r^2)}{\big[r^2+(f-\nu r^2)^2\big]^{3/2}}\,dk_x\wedge dk_y .
 \end{aligned}
 \tag{40.5}
$$

**证明。** 对一般光滑径向 $b(r)$，$\boldsymbol d=(k_y,-k_x,-b)$ 的方位角是波数极角减 $\pi/2$，且
$\cos\theta=-b(r)/\sqrt{r^2+b(r)^2}$。在 $r>0$ 使用 (39.5) 的球坐标联络，曲率密度为
$$
 \frac{m}{r}\frac{d}{dr}\left(\frac{-b(r)}{\sqrt{r^2+b(r)^2}}\right)
 =\frac{m[b(r)-r b'(r)]}{[r^2+b(r)^2]^{3/2}} .
 \tag{40.6}
$$
在圆环上积分后令内半径趋零，$\cos\theta\to-\operatorname{sgn} f$；得到 (40.5) 的两式。外半径趋于无穷时 $\cos\theta\to\operatorname{sgn}\nu$。由命题 40.1，补上的单点没有额外曲率质量，所以 (40.3) 正是这个极限。零带全域使用光滑的实单位 $n$，直接有 $C_0=0$。$\square$

## 40.3　修正可以很小，但通量可以跑得很远

固定 $f\neq0$，让 $\nu\to0$，同时约定它始终保持一个符号 $\sigma$。对每个有限 $R$，(40.5) 收敛到 (39.8)，然而
$$
 \lim_{R\to\infty}\lim_{\nu\to0}\mathscr C_m(R)=m\operatorname{sgn}f,\qquad
 \lim_{\nu\to0,\,\operatorname{sgn}\nu=\sigma}\lim_{R\to\infty}\mathscr C_m(R)
 =m(\operatorname{sgn}f+\sigma).
 \tag{40.7}
$$
要看到差额在哪出现，取 $R=\rho/|\nu|$，保持 $\rho>0$ 固定。将分子、分母同时乘 $|\nu|$，得到
$$
 \lim_{\nu\to0,\,\operatorname{sgn}\nu=\sigma}
 \mathscr C_m(\rho/|\nu|)
 =m\left(\operatorname{sgn}f+\sigma\frac{\rho}{\sqrt{1+\rho^2}}\right).
 \tag{40.8}
$$
所以额外的一个单位通量是在很远的波数尺度上积出的，不在有效旋转参数刚好换号的位置集中起来。若两地的 $f$ 分别一正一负且用同一种 $\nu$，其正频带整数按「北减南」差 $2$，与第 39 章的三参数球面计算一致；若改变 $\nu$ 的符号，即使有限波数的低阶方程几乎没变，单个体相的整数也会换。

[Tauber、Delplace 与 Venaille（2020）](https://doi.org/10.1103/PhysRevResearch.2.013147)给出了这种连续模型在边界上的一个重要提醒：边界条件可以改变有限波数看到的边缘模计数，还可能出现高波数端漏记的分支。本章的 (40.4) 仅是均匀体相的结果，不能代替给定边界条件后的谱问题；第 37–38 章推导的无奇黏性赤道模，也不因这里出现一个差 $2$ 就自动成为所有边界模型共同的结论。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　有二阶导数不一定有耗散。** 对实光滑解直接写出包含奇黏性项的局部能量守恒式。解释为什么整平面衰减解和周期解的总能量不随时间变。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　什么时候两个非零波带的整数都是零。** 按 $(\operatorname{sgn}f,\operatorname{sgn}\nu)$ 的四种情形列出 $(C_{-1},C_0,C_{+1})$。若固定 $\nu<0$ 并从 $f<0$ 走向 $f>0$，指出哪一点使带间隙关闭。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　最小频带间隙出现在哪里。** 求 $\min_{r\ge0}\sqrt{r^2+(f-\nu r^2)^2}$，分 $2f\nu\le1$ 和 $2f\nu>1$。在后一情形指出这个极小点是否等于 $b(r)=0$ 的波数。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　多出来的通量不在换号圆上。** 取 $f>0,\nu>0,m=+1$。比较 $R=\sqrt{f/\nu}$ 与 $R=\rho/\nu$，分别求 $\nu\downarrow0$ 的 $\mathscr C_{+1}(R)$。在第二种缩放里，额外通量已经达到总差额一半时的 $\rho$ 是多少？

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　改了中段色散，整数是否一定改变。** 令 $b_\tau(r)=f-\nu r^2+\tau g r^2/(1+r^2)$，其中 $g$ 为任意实数、$0\le\tau\le1$。核对有限波数不闭隙且无穷远方向仍光滑延伸，用 (40.6) 证明整数不变。再说明若沿途让 $\nu$ 穿过零，为何「每个有限波数都不闭隙」不够。

</div>

[查看习题解答](SOLUTIONS.md#第四十章)
