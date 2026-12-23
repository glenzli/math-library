# 第十四章　在自然频率附近推一把：直接受迫的慢包络

第十三章靠周期性地改变弹簧刚度，能让某些初始扰动自己放大。这里不改刚度的时间规律，而是用一个很小的周期外力直接推弹簧。如果外力频率离自然频率较远，摆动很难保持同方向积累；把二者之差缩到和阻尼同阶，每圈增加的振幅才会在慢时间上看得见。这个线性模型既能用旋转坐标得到近似包络，也能精确求解。两种结果相互核对之后，就能区分短时增长、最终幅度、相位滞后，以及平均近似什么时候可以一直用下去。

## 14.1 为什么外力和阻尼选同一个尺度

以外力角频率作为时间单位，考虑无量纲弹簧方程
$$
q''+2\epsilon\gamma q'+(1+\epsilon d)q=\epsilon F\cos t,
\qquad 0<\epsilon\ll1,
$$
其中 $\gamma\ge0$ 是缩放后的阻尼，$d\in\mathbb R$ 是平方自然频率相对平方驱动频率的失谐，$F\ge0$ 是缩放后的外力幅值，三个量在取 $\epsilon\to0$ 时固定。对足够小的 $\epsilon$，有 $1+\epsilon d>0$。若起点在机械单位 $m\ddot x+c_{\rm phys}\dot x+k_{\rm phys}x=f_{\rm phys}\cos(\Omega t_{\rm phys})$，选择时间 $t=\Omega t_{\rm phys}$、位移 $q=x/L$ 后，这三个小量分别是 $c_{\rm phys}/(m\Omega)$、$k_{\rm phys}/(m\Omega^2)-1$、$f_{\rm phys}/(mL\Omega^2)$。本章讨论三者共同为 $\epsilon$ 量级的区域，不将结论外推到固定而很大的失谐。

令
$$
\begin{pmatrix}q\\q'\end{pmatrix}
=
\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}
\begin{pmatrix}A\\ B\end{pmatrix}.
$$
这是相空间的精确坐标变换；第二个等式 $q'=-A\sin t+B\cos t$ 并不是把 $A,B$ 先当常数求导的近似。

**命题 14.1（直接受迫的平均方程）。** 用慢时间 $\tau=\epsilon t$，平均包络满足
$$
\frac{d\overline A}{d\tau}=-\gamma\overline A+\tfrac d2\overline B,\qquad
\frac{d\overline B}{d\tau}=-\tfrac d2\overline A-\gamma\overline B+\tfrac F2.
$$
取同一初始坐标，在任意固定的慢时间段 $0\le\tau\le T$ 上，原旋转坐标与平均包络之差一致为 $O(\epsilon)$。

**证明。** 求导时，无扰振子产生的旋转正好由矩阵的导数抵消。若将扰动力除以 $\epsilon$ 后记为 $g=-2\gamma q'-d q+F\cos t$，旋转坐标的精确变化率就是
$$
\frac{d}{dt}(A,B)^\top=\epsilon(-\sin t,\cos t)^\top g.
$$
保持 $A,B$ 固定对一周期平均，用 $\langle \cos^2 t\rangle=\langle\sin^2 t\rangle=1/2$ 和 $\langle\cos t\sin t\rangle=0$，得到所列方程。精确方程对 $(A,B)$ 仿射，系数平滑、周期有界；在固定慢时间段，解由 Grönwall 不等式留在固定有界集。故第十一章的一阶平均误差估计适用。直接外力在平均方程中是一个常向量，而第十三章的参数调制改变的是线性系数本身。

## 14.2 本例的稳态是精确的单频量

**定理 14.2（幅值、相位与衰减）。** 若 $d^2+4\gamma^2>0$，原线性方程有精确单频特解
$$
q_*(t)=A_*\cos t+B_*\sin t,\qquad
A_*=\frac{Fd}{d^2+4\gamma^2},\quad
B_*=\frac{2F\gamma}{d^2+4\gamma^2}.
$$
其振幅 $r_*=F/\sqrt{d^2+4\gamma^2}$。当 $F>0$ 时写为 $r_*\cos(t-\phi_*)$，其中余弦与正弦分量由
$$
\cos\phi_*=\frac{d}{\sqrt{d^2+4\gamma^2}},\qquad
\sin\phi_*=\frac{2\gamma}{\sqrt{d^2+4\gamma^2}}
$$
确定。若 $\gamma>0$，对充分小的正 $\epsilon$，这个解是唯一 $2\pi$ 周期响应，所有解和它的差按 $e^{-\epsilon\gamma t}$ 衰减。若 $\gamma=d=0$ 且 $F>0$，则有持续的共振增长，不存在 $2\pi$ 周期解。

**证明。** 将 $A\cos t+B\sin t$ 代入原方程，$q''+q$ 抵消，余下两条方程是 $dA+2\gamma B=F$、$dB-2\gamma A=0$，这也正好是平均方程的平衡条件。解该线性系统得到各式。对 $\gamma>0$，选 $\epsilon$ 使 $\omega_\epsilon=\sqrt{1+\epsilon d-\epsilon^2\gamma^2}$ 为实正数。任何两个响应的差 $h$ 满足齐次阻尼方程，故
$$
h(t)=e^{-\epsilon\gamma t}\bigg[h(0)\cos(\omega_\epsilon t)
+\frac{h'(0)+\epsilon\gamma h(0)}{\omega_\epsilon}\sin(\omega_\epsilon t)\bigg].
$$
它和导数都以同一指数包络衰减。若两个解周期相同，其差既周期又趋零，所以只能一样。在 $\gamma=d=0$ 时，$(\epsilon F/2)t\sin t$ 为精确特解，任何齐次解只是有界的正余弦叠加，不能取消增长项；故无周期响应。

相位要由两个分量共同确定，不能在 $d<0$ 时只取 $\arctan(2\gamma/d)$ 的主值。当 $d=0$ 且 $\gamma>0$，位移滞后外力四分之一周期；这一刻速度与力同相。小外力能产生有限的 $r_*$，是因为外力、阻尼和失谐一起缩小，分母的量级同时变小了。

## 14.3 本线性问题能比较到无限时间，通常的平均定理不能

**命题 14.3（固定正阻尼下的一致线性误差）。** 设 $\gamma>0$ 固定。对固定有界的初值，用命题 14.1 的平均包络旋回相空间，得到近似相空间轨线。它和原轨线之差在整个 $t\ge0$ 上为 $O(\epsilon)$。

**证明。** 两个系统的稳态是同一 $q_*$，先减去它。设初始差为 $(h_0,h_1)$。平均齐次方程令 $\overline A+i\overline B$ 乘 $e^{(-\gamma-id/2)\epsilon t}$，故旋回后，相空间近似就是以频率 $1+\epsilon d/2$ 旋转初向量，再乘 $e^{-\epsilon\gamma t}$。而定理的精确齐次公式及其导数，可写成同样的衰减因子乘频率 $\omega_\epsilon$ 的旋转，加上统一 $O(\epsilon)(|h_0|+|h_1|)$ 的系数差。两频率的差为 $O(\epsilon^2)$，所以旋转的差至多 $C\epsilon^2 t$。乘以衰减因子后，所有时间上的上界由
$$
\epsilon^2\sup_{t\ge0} t e^{-\epsilon\gamma t}
=\frac{\epsilon}{e\gamma}
$$
给出。加上系数误差即得结论。这个论证借助精确线性解和固定的正阻尼，不是把第十一章的有限慢时间结论机械延到无穷。

**例题 14.4（哪个响应真的吸收能量）。** 定义能量 $E=(q'^2+(1+\epsilon d)q^2)/2$。在稳态一周期，求平均外力做功率并与阻尼耗散核对。

**解。** 原方程乘 $q'$ 得 $E'=-2\epsilon\gamma q'^2+\epsilon F q'\cos t$。稳态下 $\langle q'^2\rangle=r_*^2/2$ 且 $\langle q'\cos t\rangle=B_*/2$。平均输入因此为 $\epsilon F B_*/2=\epsilon\gamma r_*^2$，正好等于平均阻尼耗散。能量平均导数为零，并不是外力始终不做功，而是周期内的能量输送与耗散相等。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 取 $d=3,\gamma=2,F=10$，求精确稳态的两个正交分量、振幅、相位的正余弦以及周期平均输入功率。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 在 $\gamma=d=0$ 时，求零初值的精确响应。把平均方程的解旋回相空间，核对近似位移为何在本例恰好精确，但第二个相空间坐标相差一项 $O(\epsilon)$。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 将外力相位改为 $\epsilon F\cos(t-\theta)$，$\gamma>0$ 固定。给出稳态的幅值和相对外力的相位滞后，说明怎样用时间平移核对结论。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 固定 $\gamma,F>0$，求平均吸收功率降到其峰值一半时 $|d|$ 的值。若要求振幅降到其峰值一半，答案相同吗？

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 令 $\gamma=F=0$、$d\ne0$，初值为 $(1,0)$。比较精确解和平均解的频率，并构造一列随 $\epsilon\downarrow0$ 增长的时刻，使二者的相空间误差不趋于零。指出这和命题 14.3 并不矛盾。

</div>
