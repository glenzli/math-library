# 第四章　海面隆起为什么不全化成行波

第三章的长直槽只有一个流动方向，水面一斜，流速就沿斜坡加快。换到一片足够宽的海域，水流还能向两旁转弯。在随地球转动的坐标中，一股沿坡启动的水流会受到垂直于流速的偏转。偏转不直接给水流做功，但它能让一部分流速改成沿着等水位线走，恰好抵住坡度带来的加速度。于是一次海面隆起可能留下不动的水位形状，同时还有起落不止的波。要把两部分分开，光看水位还不够；还要知道波动过程中哪一种由水位与旋转合成的量不会改变。

## 4.1 局部旋转平面上的浅水方程

取水平直角坐标 $\mathbf x=(x,y)$，静水深度 $H>0$ 和重力加速度大小 $g>0$ 固定。令 $\eta(\mathbf x,t)$ 是水面高度扰动，$\mathbf U(\mathbf x,t)=(u,v)$ 为深度平均流速。记 $J(u,v)=(-v,u)$，即水平面内逆时针转直角。常数 $f$ 表示带符号的局部科里奥利参数，不是第三章给在海口的函数。将纬度变化忽略、视 $f$ 为常数，是这里的局部旋转平面近似。水平尺度仍须远大于水深，扰动足够小，并且不计耗散与外力。这样的模型写成
$$
\eta_t+H\operatorname{div}\mathbf U=0,\qquad
\mathbf U_t+fJ\mathbf U=-g\nabla\eta.
\tag{4.1}
$$
第二式相当于 $u_t-fv=-g\eta_x$、$v_t+fu=-g\eta_y$。$f$ 的量纲是时间的倒数；符号决定自由旋转方向。令 $c=\sqrt{gH}$，仍是第三章的非旋转长波波速。这里先研究全平面上的规则解或周期矩形上的模态，不由模型直接预报实际海岸的水位。模型的静水压和常 $f$ 处理可并读 [MIT 波动讲义第 12 讲](https://ocw.mit.edu/courses/12-802-wave-motion-in-the-ocean-and-the-atmosphere-spring-2008/b480aaaa3a6dff999df6d5007b5b73f6_MIT12_802S08_lec12.pdf)。

**命题 4.1（科里奥利项不直接改变能量）。** 对任意满足 (4.1) 的实值 $C^1$ 解，记
$$
e=\tfrac12(g\eta^2+H|\mathbf U|^2),\qquad
\mathbf F=gH\eta\mathbf U .
$$
则 $\partial_t e+\operatorname{div}\mathbf F=0$。在周期矩形上积分，或在有光滑边界且 $\mathbf U\cdot\mathbf n=0$ 的有界区域内积分，得到总能量与时间无关；$\mathbf n$ 为外法向量。

**证明。** 将水量方程乘 $g\eta$，将动量方程与 $H\mathbf U$ 作点积，再相加。$J\mathbf U$ 与 $\mathbf U$ 垂直，故旋转项不贡献能量。其余空间项是 $gH(\eta\operatorname{div}\mathbf U+\mathbf U\cdot\nabla\eta)=\operatorname{div}(gH\eta\mathbf U)$。积分时，周期对边上的通量相消；不可穿透边界上的法向通量点点为零。于是两种情形都守恒。$\square$

这里取了除以常数流体密度后的能量，省略了一个整体常数。能量收支解释了为什么加旋转不等于加阻力，却没告诉我们哪些初始起伏会留在静止形状里。那需要第二条守恒式。

## 4.2 水层伸缩和旋转之间的一条守恒式

**定义 4.2（水平散度、相对涡度与线性位涡扰动）。** 对二阶连续可微的解，记
$$
D=\operatorname{div}\mathbf U=u_x+v_y,\qquad
\zeta=v_x-u_y,\qquad Q=\zeta-\frac fH\eta .
\tag{4.2}
$$
$Q$ 是线性位涡扰动的一种归一化，量纲与 $\zeta$ 一样。若用浅水模型中常见的 $(f+\zeta)/(H+\eta)$ 表示整层的位涡，那么在 $\eta,\zeta$ 都为小量时，扣除静止值 $f/H$ 后的一阶项为 $Q/H$。这里后续结论只用线性组合 (4.2)。

**命题 4.3（位涡不变与受迫波方程）。** 在模型 (4.1) 的任意 $C^2$ 解中，
$$
Q_t=0,\qquad
\eta_{tt}+f^2\eta-c^2\Delta\eta=-fH Q.
\tag{4.3}
$$

**证明。** 对 $v_t+fu=-g\eta_y$ 作 $x$ 导数，减去 $u_t-fv=-g\eta_x$ 的 $y$ 导数。混合导数抵消，得到 $\zeta_t=-fD$。而 $\eta_t=-HD$，所以 $Q_t=0$。对两个动量分量分别作 $x,y$ 导数后相加，得到 $D_t=f\zeta-g\Delta\eta$。再对 $\eta_t=-HD$ 作时间微分，并用 $\zeta=Q+(f/H)\eta$，便得到 (4.3)。$\square$

当 $f\ne0$ 时，时间不变的解必须满足 $fJ\mathbf U=-g\nabla\eta$，也就是 $\mathbf U=(g/f)J\nabla\eta$；该速度的散度为零，所以与水量方程一致。这称为**地转平衡**。平衡流沿等水位线运动，不等于流速为零。由相对涡度的定义，平衡流有 $\zeta=(g/f)\Delta\eta$；一个平衡水位能携带的位涡，正是它的拉普拉斯项与高度项的组合。

## 4.3 同一个空间波数的平衡部分与振荡部分

令 $\mathbf k=(k_x,k_y)$ 是非零实波数向量，$K=|\mathbf k|$。取实场为复表达式的实部；时间系数 $E(t),U_\parallel(t),U_\perp(t)$ 分别乘空间因子 $e^{i\mathbf k\cdot\mathbf x}$，表示水位、沿 $\mathbf k/K$ 的速度、沿 $J\mathbf k/K$ 的速度。周期问题只取与矩形周期相容的波数。记该空间模态的位涡系数为 $Q_{\mathbf k}$。

**定理 4.4（地转模态与 Poincaré 模态）。** 设 $f\ne0$、$K>0$，令 $\Omega=\sqrt{f^2+c^2K^2}$。对这个空间模态，守恒的 $Q_{\mathbf k}$ 对应唯一的地转平衡水位系数
$$
E_{\rm bal}=-\frac{fH Q_{\mathbf k}}{f^2+c^2K^2}.
\tag{4.4}
$$
全部时间系数是这一平衡模态与两个零位涡模态的叠加。两个振荡模态的时间因子为 $e^{-i\omega t}$，其中 $\omega=\pm\Omega$。若振荡模态的水位振幅为 $E_0$，两速度振幅为
$$
U_{\parallel,0}=\frac{\omega}{HK}E_0,\qquad
U_{\perp,0}=-i\frac f\omega U_{\parallel,0}.
\tag{4.5}
$$

**证明。** 在空间因子上，散度系数是 $iK U_\parallel$，涡度系数是 $iK U_\perp$。式 (4.3) 因此给出
$$
E''+\Omega^2E=-fH Q_{\mathbf k}.
$$
时间常数的特解只有 (4.4)，二阶齐次方程的解恰为两个所给指数的线性组合。由水量方程与位涡定义，速度系数被唯一恢复为
$$
U_\parallel=\frac{iE'}{HK},\qquad
U_\perp=\frac{Q_{\mathbf k}+(f/H)E}{iK}.
\tag{4.6}
$$
以这些式子定义速度时，$U_\perp'=-fU_\parallel$；并且 $U_\parallel'-fU_\perp=i(E''+f^2E+fH Q_{\mathbf k})/(HK)=-igK E$。这恰是两个方向的动量方程，故从标量方程恢复的系数真的给回原方程。常值解对应沿波数方向的速度为零的地转平衡；齐次振荡部分的位涡取零，代入 (4.6) 得 (4.5)。反过来，(4.6) 也说明，这些模态已覆盖指定空间波数的所有自由度。$\square$

非零频率的旋转浅水重力波称为 Poincaré 波。正频率分支的相速大小 $\Omega/K$ 大于 $c$；频率梯度（群速度）$\nabla_{\mathbf k}\Omega=c^2\mathbf k/\Omega$ 的大小反而小于 $c$。这是同一色散公式的两个不同读法。$\mathbf k=0$ 时不使用 (4.6)：水位空间均匀且不随时间变化，速度独自以角频率 $|f|$ 作惯性转动，见练习 4.1。

**例题 4.5（一个初始隆起留下多少）。** 取 $k>0$，在全平面设 $\eta(x,y,0)=A\cos(kx)$、$\mathbf U(x,y,0)=0$，其中 $A$ 是常数。令 $\Omega^2=f^2+c^2k^2$。求水位和流速。

**解。** 初始位涡为 $-(f/H)A\cos(kx)$，且初始水位时间导数为零。因此平衡高度占初始水位的 $f^2/\Omega^2$；余下部分以角频率 $\Omega$ 振荡，初值用余弦配齐：
$$
\eta(x,y,t)
=A\left(\frac{f^2}{\Omega^2}+
        \frac{c^2k^2}{\Omega^2}\cos(\Omega t)\right)\cos(kx).
$$
用水量方程与 $v_t=-fu$ 从零速度初值恢复（或取定理中的复振幅实部），得到
$$
u=\frac{Agk}{\Omega}\sin(\Omega t)\sin(kx),\qquad
v=\frac{Afgk}{\Omega^2}\bigl(\cos(\Omega t)-1\bigr)\sin(kx).
$$
这些式子只含同一空间模态，所以没有额外的均匀速度；沿波数方向的动量方程可由 (4.6) 的恢复论证核对。尺度长时 $cK$ 小，更多的水位留在平衡部分；尺度短时重力波部分更明显。在没有耗散的这套方程里，所谓“留下”是说有一个常值部分，并不是振荡部分最终消失。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（均匀水位上的惯性转动）。** 令初值不依赖空间，水位为 $\eta_0$，速度分量为 $(u_0,v_0)$，$f\ne0$。求对应的均匀解，给出非零速度的转动周期与方向，并说明位涡和能量密度是否变化。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（两速度分量相差多少相位）。** 在一致的模型单位下取 $H=1,g=4,f=-1,\mathbf k=(3,4)$。水位复振幅为 $1$，选正频率的 Poincaré 模态。求频率、平行与垂直方向的速度振幅，并求相速大小与群速度向量。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（先有涡度，后有水位）。** 设 $f\ne0,k>0$，初始水位和 $u$ 都为零，$v(x,y,0)=V\sin(kx)$。求水位的平衡部分和随时间变化的完整水位，再求两速度分量。核对初始位涡在各时刻不变。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（直接设为零旋转）。** 在 (4.1) 中直接取 $f=0$，考虑非零空间波数 $\mathbf k$。不使用含 $1/f$ 的地转公式，求静止模态的水位与速度条件，求两个非静止模态的频率，并说明取 $\mathbf k=0$ 时有什么不同。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（地转部分与零位涡部分的能量互不交叉）。** 在周期矩形上，取光滑地转场 $(\eta_{\rm b},\mathbf U_{\rm b})$ 和光滑零位涡场 $(\eta_{\rm w},\mathbf U_{\rm w})$，其中 $f\ne0$。证明总能量的交叉项 $\int(g\eta_{\rm b}\eta_{\rm w}+H\mathbf U_{\rm b}\cdot\mathbf U_{\rm w})\,d\mathbf x$ 为零。提示：把地转速度换成水位导数，再分部积分。

</div>
