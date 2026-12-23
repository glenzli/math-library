# 第十六章　行星位涡梯度多大，才能压住层间的增长

前一章把行星位涡梯度 $\beta$ 暂时拿掉，因此只要两层速度不同，总能找到一段长波增长。若把 $\beta$ 放回去，原本同一相速附近的两个传播通道会被分开，耦合未必还足以令相速变成复数。这个两层模型的好处是，门槛、可增长的波段以及增长所需的能量来源，都可以逐一算出来。最后还要区分两个容易混同的事实：没有指数增长根，不一定意味着每个初值的解都保持有界。

## 16.1 临界层速差与真正的波段

沿用[第十五章](15_two_layer_qg_baroclinic_normal_modes.md)的 $F>0$、$U=(U_1-U_2)/2$、$s=k^2+\ell^2>0$ 与相对相速 $C=c-\bar U$，仍考虑 $k>0$。

**定理 16.1（有 $\beta$ 时的精确增长条件）。** 固定一个允许的波矢，有指数增长当且仅当
$$
0<s<2F,\qquad
 U^2>\frac{\beta^2 F^2}{s^2(4F^2-s^2)} .
$$
若允许连续波数，存在某个增长模态当且仅当 $|U|>|\beta|/(2F)$。满足这一条件时，增长带等价于
$$
2F^2-\sqrt{4F^4-\beta^2F^2/U^2}
<s^2<
2F^2+\sqrt{4F^4-\beta^2F^2/U^2}.
$$

**证明。** 色散式两个实因子的常数差是 $\beta/s-\beta/(s+2F)=2\beta F/[s(s+2F)]$，故判别式为
$$
\Delta_C=\left(\frac{2\beta F}{s(s+2F)}\right)^2
-4U^2\frac{2F-s}{s+2F}.
$$
增长当且仅当 $\Delta_C<0$，且确实可取共轭两根中虚部为正的一根。若 $s\ge2F$，上式非负；若 $0<s<2F$，整理就给所列条件。将分母 $s^2(4F^2-s^2)$ 视为 $s^2$ 的二次式，它最大为 $4F^4$，在 $s=\sqrt2 F$ 取得。连续波数下这一个 $s$ 总能实现（例如取 $\ell=0$），所以最小门槛为 $|U|>|\beta|/(2F)$。最后对正的 $U^2$ 整理成 $s^2$ 的严格二次不等式并求根，便得到波段。等号给重根而不是指数增长根；有限周期域若没有落入该开区间的波矢，也不会从这个判据得到增长。

## 16.2 为什么需要两个位涡梯度异号

在[第十四章](14_rayleigh_kuo_mode_equation_and_shear_stability_tests.md)的单层剪切连续改变横向位置，位涡梯度变号是关键必要条件。这里不同梯度不在不同纬度，而在不同层。

**命题 16.2（两层的符号必要条件）。** 任何一个增长模态都满足
$$
\frac{Q_1|\phi_1|^2}{|U_1-c|^2}+
\frac{Q_2|\phi_2|^2}{|U_2-c|^2}=0;
$$
在目前 $F>0$ 的两个等层模型里，增长要求两个梯度严格异号。在连续波数的意义下，这个必要条件正巧也是某个波矢能增长的充分条件。

**证明。** 当 $\operatorname{Im}c>0$，两层可合法用 $U_i-c$ 除方程。令 $\widehat r_i=-(s+F)\phi_i+F\phi_j$，则 $\widehat r_i=-Q_i\phi_i/(U_i-c)$。把每式乘 $\bar\phi_i$、对两层相加。所得左端 $\sum_i\widehat r_i\bar\phi_i$ 为实数，因为位涡反演的矩阵实对称。对右端取虚部，并除去非零的 $\operatorname{Im}c$，得所述身份。非零模态的两个振幅都不能单独为零：若 $\phi_i=0$，由该层方程 $(U_i-c)F\phi_j=0$ 迫使另一层也零。因此两个梯度要么严格异号，要么都为零。后者给 $\beta=U=0$，由色散式排除增长。最后 $Q_1Q_2=\beta^2-4F^2U^2$，严格异号与定理 16.1 的全波数阈值一致；如果只准用离散波矢，这个符号仍是必要的，但不一定足够。

## 16.3 能量来自层间速度差

考虑在两个方向上周期的实光滑扰动，$\langle\cdot\rangle$ 为归一化积分；$\varphi_i,r_i$ 是第十五章的线性扰动。定义正的扰动能量
$$
\mathcal E=\tfrac12\left\langle
|\nabla\varphi_1|^2+|\nabla\varphi_2|^2+F(\varphi_1-\varphi_2)^2
\right\rangle.
$$
空间均匀的共同流函数不影响物理速度；在非零波数，能量正定。

**命题 16.3（线性扰动的能量账）。** 扰动能量满足
$$
\frac{d}{dt}\mathcal E
=F(U_1-U_2)\langle\varphi_1\partial_x\varphi_2\rangle .
$$
因而同一层中的平流和背景行星梯度都不直接产生能量；两层速度之差与跨层相位相关共同决定能量交换。

**证明。** 周期分部积分给 $\mathcal E=-\tfrac12\sum_i\langle\varphi_i r_i\rangle$。位涡算子自伴，故 $\mathcal E'=-\sum_i\langle\varphi_i\partial_t r_i\rangle$。代入线性方程，$Q_i$ 所乘的 $\langle\varphi_i\partial_x\varphi_i\rangle$ 为零。对 $U_i$ 的两项，$\Delta\varphi_i$ 与本层 $-F\varphi_i$ 的贡献也是周期全导数；只剩 $F U_1\langle\varphi_1\partial_x\varphi_2\rangle+F U_2\langle\varphi_2\partial_x\varphi_1\rangle$。再对第二项分部积分得到结果。给定基本流在此被当作固定背景；没有演化它的二阶反馈，也没有从增长公式推出最后会在哪里饱和。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 取 $F=1,\beta=2,U=5/4$。写出不稳定波段对 $s$ 的精确上下界，并判断 $s=1$ 和 $s=2$ 是否增长。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 取 $F>0,\beta>0,|U|=\beta/(2F),s=\sqrt2F$。证明相速重合，并说明存在初态能产生线性于时间的调制幅度，而不是所有模式叠加必然有界。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 在含完整整数个周期的区域上，若某时刻 $\varphi_1=a\cos(kx),\ \varphi_2=b\sin(kx)$（$k>0$、$a,b$ 实常数），计算 $\mathcal E'$。若把第二层相差的四分之一周反转，结果如何？

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 若 $Q_1,Q_2$ 同号且都非零，证明 $\tfrac12\sum_i Q_i^{-1}\langle r_i^2\rangle$ 是一个守恒量；若需要，乘以共同符号令它非负。据此解释为什么扰动位涡的平方平均不能无限增长。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 沿用习题 16.1 的参数，扰动在两个方向均周期。分别取 $L_x=2\pi$ 或 $L_x=\pi$，令 $y$ 方向可取零波数。两种水平周期域是否都允许指数增长？用这个对照解释位涡梯度反号判据的范围。

</div>
