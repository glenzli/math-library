# 第十四章　越贴近中间轴的分界，为什么翻一次越久

上一章找到中间主轴旁离开邻域的轨道。若把初态挪到分界线外一点，机体系角动量并不会永远向一个方向跑，而会沿着能量面与角动量球面的交线循环。靠近分界线时，这条闭曲线在两个中间轴定常点旁各停留很久，周期就不再接近任何一个极端主轴的小振动周期。本章把整个周期化成一维积分，算出慢下来的精确阶数；在分界上还能写出一条从一个中间轴过渡到另一个的显式轨道。

## 14.1 两个守恒量压成一个一维方程

沿用[第十三章](13_euler_top_and_principal_axis_stability.md)的 $a_1>a_2>a_3$、$A=a_1-a_2$、$B=a_2-a_3$ 与 $|m|=\ell>0$。记
$$
\eta=2E-a_2\ell^2=A m_1^2-Bm_3^2,\qquad y=m_2 .
$$
$\eta$ 是相对于中间轴的能量偏置，其取值范围为 $[-B\ell^2,A\ell^2]$。

**命题 14.1（单变量的四次曲线）。** 沿任意 Euler 轨道，
$$
m_1^2=\frac{B(\ell^2-y^2)+\eta}{A+B},\qquad
m_3^2=\frac{A(\ell^2-y^2)-\eta}{A+B},\qquad
\dot y^2=[B(\ell^2-y^2)+\eta][A(\ell^2-y^2)-\eta].
$$

**证明。** 已知 $m_1^2+m_3^2=\ell^2-y^2$，同 $\eta=A m_1^2-Bm_3^2$ 联立，即得两项。将它们代入 $\dot y=(A+B)m_1m_3$ 后平方，即得第三式。平方方程只给速率，真正往哪一侧运动还要由原 Euler 方程或已知轨道分支判定。

## 14.2 闭轨道的精确周期

对 $-B\ell^2<\eta<A\ell^2$ 且 $\eta\ne0$，定义
$$
(Y^2,Z^2)=
\begin{cases}
(\ell^2-\eta/A,\ \ell^2+\eta/B),&\eta>0,\\
(\ell^2+\eta/B,\ \ell^2-\eta/A),&\eta<0 .
\end{cases}
$$
所以 $0<Y<Z$，由两个非负平方可知 $|y|\le Y$。记
$$
K(k)=\int_0^{\pi/2}\frac{d\theta}{\sqrt{1-k^2\sin^2\theta}}\qquad(0\le k<1).
$$
这是这里所需的第一类完全椭圆积分。

**定理 14.2（机体系角动量的最小正周期）。** 对上述非临界能量，$m(t)$ 的最小正周期为
$$
T(\eta)=\frac{4}{\sqrt{AB}\,Z}K(Y/Z).
$$

**证明。** 命题 14.1 的四次式是 $AB(Y^2-y^2)(Z^2-y^2)$。它在 $-Y<y<Y$ 为正，故 $y$ 每次在两个转折点之间单调移动。到达 $y=\pm Y$ 的时间有限（端点内侧速度是距离端点的平方根量级），且 Euler 方程给
$$
\ddot y=-(A+B)y(Bm_3^2+A m_1^2),
$$
在这两个端点非零，于是轨道转向。若 $\eta>0$，$m_1$ 从不为零，符号保持；在转折点 $m_3=0$ 且确实换号。若 $\eta<0$，则保持符号的是 $m_3$，转折时 $m_1$ 换号。因而一个完整的往返使 $y$ 与 $\dot y$ 都复原，保持符号的另一坐标也未改变，故整体 $m$ 复原。在完整往返前没有相同的 $(y,\dot y)$ 状态（除转折点处的单次到达），所以不能再缩短周期。四分之一周期由 $0$ 到 $Y$ 的积分给出；代 $y=Y\sin\theta$ 得 $K(Y/Z)/(\sqrt{AB}Z)$，即所列公式。

## 14.3 分界上是异宿轨道，不是无限长的普通周期

**定理 14.3（分界轨道与周期的对数发散）。** 令 $\omega=\ell\sqrt{AB}$。在 $\eta=0$，有从 $-\ell e_2$ 到 $+\ell e_2$ 的轨道
$$
\begin{aligned}
m_1(t)&=\ell\sqrt{\frac{B}{A+B}}\operatorname{sech}(\omega t),\\
m_2(t)&=\ell\tanh(\omega t),\\
m_3(t)&=\ell\sqrt{\frac{A}{A+B}}\operatorname{sech}(\omega t).
\end{aligned}
$$
对 $\eta\ne0$ 且 $\eta\to0$，周期满足
$$
T(\eta)=\frac{2}{\omega}\log\frac{A\ell^2}{|\eta|}+O(1).
$$

**证明。** 若 $\eta=0$ 且 $m_1,m_3>0$，命题 14.1 给 $\dot y=\sqrt{AB}(\ell^2-y^2)$（$|y|<\ell$），取 $y(0)=0$ 得 $y=\ell\tanh(\omega t)$。恢复正号的两个横向坐标即给所列公式；求导可直接检查三个 Euler 分量，且两端时间极限是相应的中间轴定常点，因而是异宿轨道。

再令 $k=Y/Z$、$\delta=1-k^2$。由两侧的定义，
$$
\delta=\frac{(1/A+1/B)|\eta|}{Z^2},\qquad Z\to\ell .
$$
在 $K(k)$ 里以 $u=\pi/2-\theta$ 改写分母，它变成 $\sqrt{\delta+(1-\delta)\sin^2u}$。对 $0\le u\le u_0$（固定小 $u_0>0$），两个平方量 $\delta+(1-\delta)\sin^2 u$ 与 $\delta+u^2$ 同阶，差为 $O(u^4+\delta u^2)$。因此倒数平方根之差为 $O(u^2/\sqrt{\delta+u^2})$，可用 $O(u)$ 一致积分；其余积分区间也一致有界。于是
$$
K(k)=\int_0^{u_0}\frac{du}{\sqrt{\delta+u^2}}+O(1)
=\log(1/\sqrt{\delta})+O(1).
$$
代回定理 14.2 并用 $Z=\ell+O(|\eta|)$，得到对数项的系数 $2/\omega$；其余固定比例可吸收到有界项里。对数中的分子 $A\ell^2$ 与 $|\eta|$ 同量纲。

**例 14.4（动量复原，姿态还可能多转一角）。** 设 $m(t)$ 的周期为 $T$，则 $\Omega(t)=I^{-1}m(t)$ 也周期。姿态的矩阵 ODE 唯一性给
$$
R(t+T)=Q R(t),\qquad Q=R(T)R(0)^\mathsf T .
$$
因为 $L=R(t)m(t)$ 始终不变，$QL=L$，所以 $Q$ 只能是绕空间角动量的旋转，但一般不必是恒等矩阵。周期公式说的是机体系动量，不是完整姿态的周期。这个额外角度的几何公式可参见 [Montgomery 的研究](https://people.ucsc.edu/~rmont/papers/rigid_body.pdf)。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 验证定理 14.3 的异宿轨道满足能量偏置 $\eta=0$ 与角动量长度约束，并求它从 $m_2=-\ell/2$ 到 $m_2=\ell/2$ 需要的时间。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 计算 $\eta\uparrow A\ell^2$ 与 $\eta\downarrow -B\ell^2$ 时周期的极限，分别核对第十三章第一、第三主轴的线性频率。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 取 $A=B=1,\ell=1$，求 $Y,Z$ 与 $\delta=1-(Y/Z)^2$ 用 $\eta$ 的表示，并用本章结论核对 $T(\eta)$ 前面的对数系数。正、负 $\eta$ 的周期是否相同？

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 证明分界轨道不能在有限时刻到达 $\pm\ell e_2$。说明式子 $\dot y^2=[\cdots]$ 为何不能用于随意接续一段定常运动和一段分界轨道。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 设一个非临界轨道的机体系周期为 $T$，其姿态复原矩阵 $Q$ 绕 $L$ 的旋转角为 $\vartheta$。证明在某个正的整数倍 $nT$ 恰好恢复姿态的充要条件是 $\vartheta/(2\pi)$ 为有理数。

</div>
