# 第三十二章　面积收缩以后振幅未必收缩，阻尼振子怎样看出界限

一个阻尼离散步压缩了相平面面积，并不表示每个方向都向内走：一个方向可以被压扁得足够多，掩盖另一个方向向外增长。本章把[共形辛分裂](31_damping_splitting_and_conformal_symplectic_forms.md)放到单个线性振子上。此时行列式总是正确的，但中心步的选择会决定是否还有虚假的不衰减方向，甚至会不会在真正有阻尼时产生爆振。

## 32.1 一个实二阶矩阵，只看行列式还不够

考虑 $H=(p^2+\omega^2 q^2)/2$、$\omega>0$、$\gamma>0$，并用缩放变量 $(\omega q,p)$。令 $\theta=\omega h$、$r=e^{-\gamma h/2}$、$d=r^2\in(0,1)$，取正步长 $h$。阻尼半步在这两个变量中为 $D=\operatorname{diag}(1,r)$。任何保守的线性辛中心步 $A$ 的行列式为一，故一步矩阵 $M=DAD$ 的行列式为 $d$。

记 $\tau=\operatorname{tr}M$。其特征多项式为 $z^2-\tau z+d$。若两根共轭非实，模长都为 $\sqrt d<1$；若两根实，它们因积 $d>0$ 而同号。此时 $1-\tau+d>0$ 和 $1+\tau+d>0$ 恰保证不在 $1$ 或 $-1$ 的外侧留一根：两个根若在同一侧同时超过模长一，又与积小于一矛盾。因此
$$
\rho(M)<1\quad\Longleftrightarrow\quad |\tau|<1+d .
\tag{32.1}
$$
取等时至少有一根为 $\pm1$，不能得到所有轨道趋零；超界时至少一根模长大于一。这里讲的是重复使用同一个固定步长的一步矩阵的谱稳定性，不等同于某个能量每步都下降。

## 32.2 精确转动和蛙跳中心步的界限不同

若中心步取精确保守转动
$$
A_{\mathrm{rot}}=\begin{pmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{pmatrix},
$$
则 $\tau=(1+d)\cos\theta$。除 $\theta$ 恰是 $\pi$ 的整数倍时，(32.1) 保证衰减；在这些步长上 $M=\pm\operatorname{diag}(1,d)$，让一条纯位置方向不衰减。这是切分阻尼时的采样巧合：保守大步把动量又送回原零值，两个阻尼半步都看不见它。另一方面，能量仍不会在任一步增加，因为转动保 Euclidean 范数、两个半步各自不增范数。

若中心步换成[蛙跳法](02_verlet_harmonic_oscillator.md)，则三段剪切在缩放坐标中给矩阵
$$
A_{\mathrm V}=\begin{pmatrix}
1-\theta^2/2&\theta\\
-\theta(1-\theta^2/4)&1-\theta^2/2
\end{pmatrix},
\qquad \tau=(1+d)(1-\theta^2/2).
$$
它仍有行列式一，但 (32.1) 现在恰要求 $0<\theta<2$。$\theta=2$ 时两个特征值是 $-1,-d$；$\theta>2$ 时会有一个实的扩大方向。线性阻尼并没有把蛙跳法这个步长稳定界推到外面。即使 $0<\theta<2$，一次更新也可能使原二次能量上涨，因为蛙跳中心步本身不必保这个 Euclidean 范数。

## 32.3 衰减率可精确，振荡的开始与频率仍可有偏差

若 $\tau^2<4d$，可写特征值为 $r e^{\pm i\varphi}$，其中 $0<\varphi<\pi$，且
$$
\cos\varphi=\frac{\tau}{2r}
=\cosh(\gamma h/2)\,(1-\omega^2 h^2/2)
$$
是蛙跳中心步的结果。于是模长给每单位时间恰为 $e^{-\gamma/2}$ 的指数衰减倍率，而实际的离散角频率是 $\varphi/h$，仍由迹决定。小步长展开为
$$
\frac{\tau}{2r}=1-\tfrac12(\omega^2-\gamma^2/4)h^2+O(h^4).
$$
若 $\gamma<2\omega$，小步长有复根，且 $\varphi/h\to\sqrt{\omega^2-\gamma^2/4}$；若 $\gamma>2\omega$，充分小步长时根为实。临界情形 $\gamma=2\omega$ 不能从二阶项下判定，下一项会让蛙跳分裂出现一个很弱的虚拟振荡。这最后一个差别并不违反共形辛性，因为后者从始至终只固定了行列式。

## 习题

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 若实二阶矩阵行列式 $0<d<1$，且迹恰为 $1+d$ 或 $-(1+d)$，分别求两根。说明为什么稳定界中的不等号必须严格。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 在精确转动中心步中，取 $h=\pi/\omega$，求一步矩阵。在纯位置初值上说明离散阻尼为何完全不起作用，而连续阻尼不能保持这个非平衡轨道的初始能量。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 取蛙跳中心步，令 $\theta=1$、$d=9/10$，用缩放变量初值 $(0,1)$。算一步后的原能量与初始能量之比，判断是否和谱稳定条件冲突。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 在物理临界阻尼 $\gamma=2\omega$ 时，把 $\cosh\theta(1-\theta^2/2)$ 展开到四阶，从而求足够小步长时离散虚拟角频率的最低非零阶。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 蛙跳中心步在 $\theta>2$ 时，证明特征多项式在 $z=-1$ 取负值，因此确实存在低于 $-1$ 的根。仅用 $e^{-\gamma h}$ 的面积收缩因子为何看不到这个问题？

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
