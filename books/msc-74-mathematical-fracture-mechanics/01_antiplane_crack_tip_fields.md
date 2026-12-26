# 第一章　切开一条缝之后，位移在尖端怎样变化

在一张带缝的截面图上，沿缝从上边靠近和从下边靠近可以得到不同的位移。当观测点越来越靠近缝尖时，这两个读数却可能趋于同一个值。要把这个几何现象和应力联系起来，先让厚度方向的位移成为截面上唯一的未知函数。把观测点绕裂尖转一周，角度就在两个缝面之间变化。随后沿半径移动观测点，便能分别问位移差怎样缩小、应力怎样增大。

## 1.1 剪切模型与两侧边界

写平面坐标为 $x,y$，厚度坐标为 $z$。反平面模型取三维位移 $u(x,y,z)=(0,0,w(x,y))$，设常数剪切模量为 $\mu>0$。长度与位移以米计，$\mu$ 的单位为帕。设材料均匀，各向同性，只采用小应变线性弹性。由小应变的对称梯度公式，厚度方向相关的非零应变分量为
$$
\varepsilon_{xz}=\tfrac12 w_x,\qquad \varepsilon_{yz}=\tfrac12 w_y
$$
及其对称项。应力分量 $\sigma_{xz}=\mu w_x$ 和 $\sigma_{yz}=\mu w_y$ 来自线性剪切律。对截面内单位法向 $n$，厚度向牵引是 $\mu\nabla w\cdot n$。每单位体积弹性能密度为
$$
W(w)=\frac12\sum_{i,j=1}^{3}\sigma_{ij}\varepsilon_{ij}
     =\frac{\mu}{2}|\nabla w|^2.
$$
把 $W$ 在截面内积分得到单位厚度的能量，单位是 $\mathrm{J\,m^{-1}}$。

把裂尖平移到原点，裂缝沿负 $x$ 轴。半径 $R>0$ 内的截面取为
$$
D_R=\{(r\cos\theta,r\sin\theta):0<r<R,\ -\pi<\theta<\pi\}.
$$
到 $\theta=\pi$ 和 $\theta=-\pi$ 的极限分别表示缝的两面。每一面离尖端正距离处采用本侧的光滑迹，两个迹可各自取值。对 $w\in C^2(D_R)$，记 $\partial_n w=\nabla w\cdot n$。

**命题 1.1（光滑场的静态条件）。** 假定 $w$ 在每一条远离尖端的紧致缝面段有 $C^2$ 的单侧延拓，且 $\nabla w\in L^2(D_R;\mathbb R^2)$。取无体力的弹性能 $\int_{D_R}W(w)\,\mathrm dA$。它在所有支撑避开尖端与外圆、可分别接触两面的光滑位移变分下驻定，当且仅当
$$
\Delta w=0\quad\text{于 }D_R,\qquad
\partial_n w=0\quad\text{于两条开缝面}.
$$

**证明。** 对任一允许变分 $v$，在 $w+t v$ 中求 $t=0$ 的导数，得到 $\mu\int_{D_R}\nabla w\cdot\nabla v\,\mathrm dA$。先令变分支撑于内部。分部积分后，若某点 $\Delta w$ 为正或为负，连续性给出同号小圆，用非负且在小圆内非零的变分就会得到非零导数。故 $\Delta w=0$。随后选支撑只接触一面的局部变分，分部积分只剩该面上的 $\mu\int(\partial_n w)v\,\mathrm ds$。缝面内一点附近可用光滑截断赋予任意小开段上的非负迹，同样的同号论证给出 $\partial_n w=0$。两个条件成立时，任何允许变分的内部项与两面边界项都为零。$\square$

上面两面的外法向分别沿 $e_\theta$ 与 $-e_\theta$，因此线性剪切模型中的自由面条件写成 $w_\theta(r,\pi)=w_\theta(r,-\pi)=0$。后面的极坐标计算始终用这两面。

## 1.2 角向边界决定尖端幂次

对 $w=r^\lambda\phi(\theta)$，极坐标公式
$$
\Delta w=w_{rr}+\frac1r w_r+\frac1{r^2}w_{\theta\theta}
$$
把平衡式化成 $\phi''+\lambda^2\phi=0$。这使某个很小的幂次是否真正出现成为两点边值问题。

**定理 1.2（正实幂次的分离场）。** 对实数 $\lambda>0$，有非零角函数 $\phi$ 使 $r^\lambda\phi$ 调和且两面无牵引，当且仅当 $\lambda=k/2$，其中 $k$ 是正整数。若 $k=2m$，角函数是 $\cos(m\theta)$ 的标量倍数。若 $k=2m+1$，角函数是 $\sin((m+1/2)\theta)$ 的标量倍数。

**证明。** 解角方程得到 $A\cos(\lambda\theta)+B\sin(\lambda\theta)$。两端导数为零，分别给出
$$
-A\sin(\pi\lambda)+B\cos(\pi\lambda)=0,\qquad
 A\sin(\pi\lambda)+B\cos(\pi\lambda)=0.
$$
加减两式得到 $A\sin(\pi\lambda)=B\cos(\pi\lambda)=0$。正弦、余弦无法同时为零，故非零场要么要求 $\sin(\pi\lambda)=0$ 且 $B=0$，要么要求 $\cos(\pi\lambda)=0$ 且 $A=0$。这两类代回去均满足边界条件。$\square$

在纯幂字样 $\lambda=0$ 时，角方程为 $\phi''=0$，端点条件使它成为常量。另一个与角无关的调和场 $\log r$ 不在这类纯幂内。它在缝面满足零牵引，径向梯度的模为 $1/r$，因此任一小盘内的能量积分包含 $\int_0^\epsilon r^{-1}\,\mathrm dr$，发散。

**命题 1.3（分离场的尖端能量）。** 对实数 $\lambda\ne0$ 与非零角函数 $\phi\in C^1([-\pi,\pi])$，$r^\lambda\phi(\theta)$ 在任意 $D_\epsilon$ 内有有限能量，当且仅当 $\lambda>0$。

**证明。** 径向与角向梯度分量分别为 $\lambda r^{\lambda-1}\phi$ 和 $r^{\lambda-1}\phi'$。把它们的平方相加并乘面积元中的 $r$，得到
$$
\int_{D_\epsilon} W\,\mathrm dA
=\frac{\mu}{2}\left(\int_{-\pi}^{\pi}(\lambda^2\phi^2+(\phi')^2)\,\mathrm d\theta\right)
\int_0^\epsilon r^{2\lambda-1}\,\mathrm dr.
$$
角因子有限且严格为正。径向积分在且仅在 $\lambda>0$ 时有限，此时等于 $\epsilon^{2\lambda}/(2\lambda)$。$\square$

## 1.3 一条可以直接量算的缝

最小正幂给出场
$$
w=A\sqrt r\sin(\theta/2),\qquad
\nabla w=\frac{A}{2\sqrt r}\bigl(\sin(\theta/2)e_r+\cos(\theta/2)e_\theta\bigr).
$$
上、下缝面的位移各为 $A\sqrt r$ 与 $-A\sqrt r$。当 $r$ 缩小时，两读数差为 $2A\sqrt r$，趋于零。给定 $A\ne0$，梯度模却是 $|A|/(2\sqrt r)$。在正 $x$ 轴上 $e_\theta=e_y$，故 $\sigma_{yz}(r,0)=\mu A/(2\sqrt r)$。任取 $0<\epsilon<R$，整条圆弧内的能量为
$$
\int_{D_\epsilon} W\,\mathrm dA
=\int_0^\epsilon \int_{-\pi}^{\pi}\frac{\mu A^2}{8r}r\,\mathrm d\theta\,\mathrm dr
=\frac{\pi\mu A^2}{4}\epsilon.
$$
在同一半径上，若将角函数换成 $\cos(\theta/2)$，能量计算不变，$\theta=\pi$ 处的 $w_\theta$ 却等于 $-A\sqrt r/2$。局部可积性与自由面的要求需要分别检查。这种可以估算的尖端场给出了下一章比较不同测量路径的出发点。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 对 $w=r^{3/2}\sin(3\theta/2)$ 写出梯度的两个极坐标分量。核对两面牵引，并求 $D_\epsilon$ 内的弹性能。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 设 $w=r^{1/4}[A\cos(\theta/4)+B\sin(\theta/4)]+C$，其中 $A,B,C\in\mathbb R$。求使两面均无牵引的全部取值，并说明加常量对这项条件的影响。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 在例场 $w=A\sqrt r\sin(\theta/2)$ 中取 $\mu=2,A=1$。按当前单位制的数值记法，算出 $r=1/4$ 时两面读数之差、其正前方的 $\sigma_{yz}$ 和半径 $1/4$ 内的能量，设 $R>1/4$。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 对角向常数的调和位移求全部径向解。计算其中对数项在 $D_R\setminus D_\delta$ 的能量，其中 $0<\delta<R$，并判定尖端能量何时有限。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 对 $w=A\sqrt r\sin(\theta/2)+Bx$ 验证自由面条件，并算出其在 $D_\epsilon$ 内的能量。指出积分中交叉项消失的原因。

</div>

[本章习题解答](SOLUTIONS.md#第一章)
