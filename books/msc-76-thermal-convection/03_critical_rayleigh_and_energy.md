# 第三章　最先出现的波长和能量阈值怎样求

把一组候选波长分别送入同一层流体。波长太长时，水平方向的温度差提供的驱动较小；波长太短时，速度和温度的空间梯度都变大。上一章的公式把两种影响放进同一个临界值。本章先找出最容易增长的波长，再验证在这个临界值以下，完整的非线性扰动也有一个递减的能量。

## 3.1 从单一波数到整个周期层

对非零水平波数 $k$ 和正整数竖直模态 $m$，临界值为
$$
\mathcal R(k,m)=\frac{(k^2+m^2\pi^2)^3}{k^2}.
$$
对每个固定的 $k$，它随 $m$ 增大而增大。因此最先可能失稳的竖直模态是 $m=1$。若水平波数允许在所有正实数中选择，置 $q=k^2>0$、$c=m^2\pi^2>0$，则
$$
\frac{\mathrm d}{\mathrm dq}\frac{(q+c)^3}{q}
=\frac{(q+c)^2(2q-c)}{q^2}.
$$
它在 $q<c/2$ 时为负，在 $q>c/2$ 时为正。故固定 $m$ 的最小值为 $27m^4\pi^4/4$，达到时 $k=m\pi/\sqrt2$。放开 $m$ 后，整体最小为 $27\pi^4/4$。

有限周期 $L$ 只允许 $k=2\pi j/L$。记
$$
\mathrm{Ra}_{c,L}=\min_{\substack{j\ne0\\m\ge1}}\mathcal R(2\pi j/L,m).
$$
该最小值存在，因为 $m=1$ 已足以做最小化，且 $\mathcal R(k,1)$ 随 $|k|$ 趋于无穷而趋于无穷。对于 $L=2\sqrt2$，第一个水平波数就是 $\pi/\sqrt2$，有限周期达到连续最小值。对于 $L=2$，第一个水平波数为 $\pi$，其他非零波数只会在同一上升区间往右移，故有限周期的阈值是 $8\pi^4$。

## 3.2 用梯度范数控制浮力反馈

令 $D_u=\|\nabla\mathbf u\|_2^2$、$D_\theta=\|\nabla\theta\|_2^2$。

**引理 3.1（临界值控制的耦合估计）。** 对任意光滑无散、满足本模型壁条件的 $\mathbf u$ 和 $\theta$，有
$$
\left|\int_\Omega w\theta\right|\le
\frac{\sqrt{D_uD_\theta}}{\sqrt{\mathrm{Ra}_{c,L}}}.
$$

**证明。** 对 $w,\theta$ 使用沿 $x$ 的周期 Fourier 正交归一基和沿 $z$ 的正弦正交归一基。记其系数为 $W_{k,m},\Theta_{k,m}$，$a^2=k^2+m^2\pi^2$。因每个高度的水平平均 $w$ 为零，$W$ 只有非零 $k$ 模态。对非零 $k$，无散条件令 $u$ 的余弦系数为 $-(m\pi/(ik))W_{k,m}$。于是该模态对 $D_u$ 的贡献是
$$
a^2\bigl(1+m^2\pi^2/k^2\bigr)|W_{k,m}|^2
=\frac{a^4}{k^2}|W_{k,m}|^2 .
$$
$k=0$ 的速度项只产生额外非负贡献。温度梯度平方的积分等于 $\sum_{k,m}a^2|\Theta_{k,m}|^2$。

耦合积分的绝对值至多为 $\sum_{k\ne0,m}|W_{k,m}\Theta_{k,m}|$。对每项，由 $a^6/k^2\ge\mathrm{Ra}_{c,L}$，有
$$
|W_{k,m}\Theta_{k,m}|
\le\frac{1}{\sqrt{\mathrm{Ra}_{c,L}}}\,
\frac{a^2}{|k|}|W_{k,m}|\,a|\Theta_{k,m}|.
$$
求和后用 Cauchy–Schwarz，得到所需估计。$\square$

## 3.3 非线性扰动能量的阈值

**定理 3.2（阈值以下的能量衰减）。** 对满足本册边界条件的光滑非线性解，令
$$
\mathscr E(t)=\frac{1}{2\mathrm{Pr}}\|\mathbf u(t)\|_2^2+\frac{\mathrm{Ra}}2\|\theta(t)\|_2^2 .
$$
若 $0<\mathrm{Ra}<\mathrm{Ra}_{c,L}$，则
$$
\mathscr E'(t)\le
-\left(1-\sqrt{\frac{\mathrm{Ra}}{\mathrm{Ra}_{c,L}}}\right)(D_u+\mathrm{Ra}D_\theta).
$$
若初始水平速度在全层的平均为零，记 $\lambda=\min\{(2\pi/L)^2,\pi^2\}$，则在光滑解存在期间还有
$$
\mathscr E(t)\le\mathscr E(0)\exp\!\left[
-2\lambda\min(1,\mathrm{Pr})
\left(1-\sqrt{\frac{\mathrm{Ra}}{\mathrm{Ra}_{c,L}}}\right)t
\right].
$$

**证明。** 将命题 1.2 的温度等式乘 $\mathrm{Ra}$，再与速度等式相加，得到 $\mathscr E'=-D_u-\mathrm{Ra}D_\theta+2\mathrm{Ra} I$。由引理 3.1 和 $2ab\le a^2+b^2$，
$$
2\mathrm{Ra}I
\le 2\sqrt{\frac{\mathrm{Ra}}{\mathrm{Ra}_{c,L}}}\sqrt{D_u}\sqrt{\mathrm{Ra}D_\theta}
\le\sqrt{\frac{\mathrm{Ra}}{\mathrm{Ra}_{c,L}}}(D_u+\mathrm{Ra}D_\theta).
$$
这就给出第一式。对水平动量在全层积分，平流与压力的边界项由不可压缩性、不穿透及周期性消失，扩散边界项由自由滑移消失，浮力只有竖直分量。因此全层平均水平速度保持初值，若初始为零，它始终为零。

去掉这个常量模式后，速度的每个周期–竖直 Fourier 模态的梯度平方与其范数平方之比至少为 $\lambda$。温度的竖直波数至少为 $\pi$，也具有相同的下界。所以 $D_u+\mathrm{Ra}D_\theta\ge2\lambda\min(1,\mathrm{Pr})\mathscr E$。将这个估计代入微分不等式并积分即得指数界。$\square$

在临界值上，上述能量估计仍给出非增性，线性模态也出现零增长率。临界值以上则存在增长的线性模态。关于之后是否形成稳定的非线性对流卷，还需要分析非线性方程的分支；这里得到的是传导态的线性阈值和阈值以下的能量控制。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 在连续水平波数模型中固定 $m=2$，求最小临界值、达到该值的水平波数及对应水平波长。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 对周期 $L=2$，从允许波数和函数的单调性求 $\mathrm{Ra}_{c,L}$，并求它与连续波数临界值的比。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 取 $L=4$。比较第一和第二个非零正波数的临界 Rayleigh 数，并解释为何无需检查更大的波数或竖直模态来找全局最小值。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 取 $L=2,\mathrm{Pr}=2,\mathrm{Ra}=\mathrm{Ra}_{c,L}/4$，且初始水平平均速度为零。求定理 3.2 给出的指数衰减速率。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 取达到有限周期阈值的单个实模态，令 $\theta=w/a^2$，速度由无散条件补全。比较 $D_u$ 和 $\mathrm{Ra}_{c,L}D_\theta$，证明此时引理 3.1 的估计取等。此结论是否自动说明该模态是完整非线性系统的静态解？

</div>

[本章习题解答](SOLUTIONS.md#第三章)
