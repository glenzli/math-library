# 第五十三章　三维双曲空间的径向热核

常曲率负一的三维双曲空间具有特殊的径向 Laplace 算子共轭关系，因此热核可以精确表示。本章推导该共轭公式，验证热方程、质量归一化与初始点源条件，并利用全局唯一性确认所得热核。

## 53.1 双曲三维空间的径向算子

令 $\mathbb H^3$ 为截面曲率恒为 $-1$ 的标准完备单连通黎曼空间，Laplace 算子取 $\Delta=\operatorname{div}\nabla$ 的约定。固定点 $o$，距离 $r=d(o,x)$。常曲率的法向 Jacobi 场给出极坐标度量

$$
 g=dr^2+\sinh^2 r\,g_{S^2},\qquad
 d\operatorname{vol}=\sinh^2r\,dr\,d\omega.
 \tag{53.1}
$$

其中 $d\omega$ 是面积为 $4\pi$ 的单位球面测度。对径向函数 $u=u(r)$，

$$
 \Delta_{\mathbb H^3}u
   =(\sinh r)^{-2}\partial_r(\sinh^2r\,\partial_r u)
   =u''+2\coth r\,u'.
 \tag{53.2}
$$

通常维数的径向系数为 $(n-1)\coth r$，但三维的系数二恰好可以用一级乘法共轭消去。

## 53.2 双曲与欧氏径向算子的共轭

设 $a(r)=r/\sinh r$，在 $r=0$ 定义连续值 $a(0)=1$。它是光滑偶函数。令 $\Delta_{\mathbb R^3}^{\rm rad}v=v''+2v'/r$。直接计算

$$
 a'/a=1/r-\coth r,\qquad
 a''/a+2\coth r\,a'/a=-1.
$$

于是对 $r>0$ 有

$$
 \boxed{\Delta_{\mathbb H^3}(av)
   =a(\Delta_{\mathbb R^3}^{\rm rad}v-v).}
 \tag{53.3}
$$

这些恒等式适用于在中心光滑的径向函数，由连续性也成立于原点。另一种理解是令 $U=\sinh r\,u$，则 $\sinh r\,\Delta u=U''-U$；而欧氏径向函数乘 $r$ 后正好变成一维二阶导数的形式。三维的特殊权重把变系数算子变为带常势的算子。

因此，如果 $v(t,r)$ 满足三维欧氏径向热方程，就有

$$
 u(t,r)=e^{-t}\frac r{\sinh r}v(t,r)
$$

满足双曲三维热方程。代入欧氏热核 $v(t,r)=(4\pi t)^{-3/2}e^{-r^2/(4t)}$，得到候选热核

$$
 \boxed{K_t(r)=(4\pi t)^{-3/2}
         e^{-t-r^2/(4t)}\frac r{\sinh r}.}
 \tag{53.4}
$$

它对于 $t>0$ 光滑、正、径向，在原点取连续值。

## 53.3 质量归一化和初始点源

由 (53.1) 和 (53.4)，总质量为

$$
 \begin{aligned}
 \int_{\mathbb H^3}K_t(d(o,x))\,dx
 &=4\pi(4\pi t)^{-3/2}e^{-t}
      \int_0^\infty r\sinh r\,e^{-r^2/(4t)}\,dr .
 \end{aligned}
$$

将 Gaussian 因子的导数写成 $-(r/2t)e^{-r^2/(4t)}$，积分分部并用边界衰减得

$$
 \int_0^\infty r\sinh r\,e^{-r^2/(4t)}\,dr
 =2t\int_0^\infty\cosh r\,e^{-r^2/(4t)}\,dr
 =2\sqrt\pi\,t^{3/2}e^t.
 \tag{53.5}
$$

末式可把偶函数积分延成整实轴，展开 $\cosh r=(e^r+e^{-r})/2$ 并配方。于是总质量恰为一。

还需验证点源初值。任给 $\epsilon>0$，考察 $r\ge\epsilon$ 的质量尾项。由于 $\sinh r\le e^r/2$，对充分小 $t$（例如 $8t\le\epsilon$）且 $r\ge\epsilon$，有

$$
 -r^2/(4t)+r\le-r^2/(8t).
$$

所以外侧积分被 $Ct^{-3/2}\int_\epsilon^\infty r e^{-r^2/(8t)}dr$ 控制，即不超过 $C't^{-1/2}e^{-\epsilon^2/(8t)}$，趋于零。这与质量为一及正性一起说明对任何有界连续初值函数 $\psi$,

$$
 \lim_{t\downarrow0}\int_{\mathbb H^3}K_t(d(o,x))\psi(x)\,dx=\psi(o).
 \tag{53.6}
$$

双曲等距群作用传递，所以任一点都可以作为源点。

## 53.4 全局热核的验证

为说明 (53.4) 不是热方程的某个任意点源解，先对光滑有界、紧支撑初值 $\psi$ 定义

$$
 P_t\psi(y)=\int_{\mathbb H^3}K_t(d(y,x))\psi(x)\,dx.
$$

核的正性与质量一给 $\|P_t\psi\|_\infty\le\|\psi\|_\infty$，初值由 (53.6) 给出；由 (53.3) 可在 $t>0$ 对积分求导，得到 $\partial_tP_t\psi=\Delta P_t\psi$。在有界解类中可证明唯一性：若一个有界解 $w$ 初值零，在固定时间区间取任意小 $\eta>0$，采用屏障

$$
 b(t,x)=\eta e^{Ct}(1+d(o,x)^2).
$$

双曲空间没有割迹，平方距离全局光滑，且由 (53.2)，$\Delta r^2=2+4r\coth r\le C(1+r^2)$ 取足够大的 $C$。故 $(\partial_t-\Delta)b\ge0$。在任意大的时空圆柱上，因 $w$ 有界，$w-b$ 的空间边界为负，初始面亦非正。最大值原理给 $w-b\le0$；令空间半径趋无穷再令 $\eta\downarrow0$，得到 $w\le0$。对 $-w$ 同理得 $w=0$。

因此 (53.4) 给出唯一的有界热演化。调换初值并借唯一性还可验证半群关系 $P_tP_s=P_{t+s}$（此论证亦适用于有界连续初值，因核导数在有限时间区间内可由 Gaussian 衰减支配），所以确是标准保守热核。

## 53.5 曲率校正与短长时间对照

在对角点 $r=0$，

$$
 K_t(0)=(4\pi t)^{-3/2}e^{-t}.
 \tag{53.7}
$$

所以短时括号部分展开为 $1-t+t^2/2+O(t^3)$。三维常曲率负一的标量曲率为 $-3(3-1)=-6$，第一个热核系数恰为 $-1=\operatorname{Scal}/6$，和第五十一章的一般公式相符。

若 $r>0$ 固定，非对角线高斯项仍为 $e^{-r^2/(4t)}$，但局部体积膨胀使额外因子 $r/\sinh r<1$。当 $r\to\infty$，这个因子约为 $2re^{-r}$；它对于下一章在离散等距群轨道上求和很有用。另一个衰减 $e^{-t}$ 在对角线的长时间行为中直接可读。虽然整个空间的热质量始终为一，但固定位置的对角热核随大时间衰减，这与体积无限、热量不断向外扩散相容。

## 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 从 (53.2) 直接证明 $\sinh r\,\Delta u=(\sinh r\,u)''-\sinh r\,u$，再由欧氏同型计算推出 (53.3)。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 不借用已归一化欧氏热核的质量，独立用 Gaussian 积分求 (53.5)，核对双曲核总质量一。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 从 (53.4) 求固定 $r>0$ 时 $\partial_t\log K_t(r)$，并写出对角点的对应表达式。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 求双曲三维热核对角线括号中前三个非平凡系数，核对首个系数与标量曲率的关系。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 证明对任意 $\epsilon>0$，点源热质量在距离至少 $\epsilon$ 的区域趋零，给出一个显式依赖 $\epsilon,t$ 的上界阶。

</div>

[查看本章题解](SOLUTIONS.md#第五十三章)
