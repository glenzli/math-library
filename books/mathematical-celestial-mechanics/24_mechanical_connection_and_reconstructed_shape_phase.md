# 第二十四章　没有总角动量，三角形也能在一次形变循环后转过角度

把三个物体组成的三角形去掉整体转角，相当于只保留形状球上的一点。在运动中，这个点可以绕一圈回到原位，却不一定意味着三个物体在真实平面中的朝向恢复了。即使总角动量始终为零，也会因内部形变累计一个转角。本章在两份 Hopf 局部坐标中直接求这个转角，再将守恒角动量从 Lagrangian 中消去，看看它如何决定形状速度之间的耦合。

## 24.1　形状球的局部角与真实朝向

沿用等质量三体的单位 Jacobi 代表 $(\xi,\eta)$，按 (21.2) 取球面极角 $\theta$ 和方位角 $\phi$：
$$
Z=\cos\theta,\quad X+\mathrm iY=\sin\theta\,e^{\mathrm i\phi}.
$$
这里极轴是 $Z$ 而非先前描述正三角形取向的 $Y$。在不含 $Z=-1$ 的局部图定义北侧代表
$$
(\xi,\eta)=e^{\mathrm i\psi_N}
\left(\cos(\theta/2),\,e^{\mathrm i\phi}\sin(\theta/2)\right).
\tag{24.1}
$$
$\psi_N$ 是这份代表的整体朝向；将它加同一个常数只改变真实转角，不改变形状球点。定义局部一形式 $A_N=\sin^2(\theta/2)\,d\phi$。直接微分可得
$$
\operatorname{Im}(\bar\xi\dot\xi+\bar\eta\dot\eta)
=\dot\psi_N+A_N(\dot\theta,\dot\phi)
=\mathcal J/r^2.
\tag{24.2}
$$
左端就是 $\langle Js,\dot s\rangle_m$，因为 Jacobi 变换保持质量内积。将临时固定的代表随形状变化时所自带的转角扣去，才得到真实的 $\dot\psi_N$。这就是机械联络在当前坐标中的具体读法。

**命题 24.1（局部度量的平方分解）。** 用 (24.1) 的极角与朝向参数，
$$
\|\dot s\|_m^2=
\left(\dot\psi_N+\sin^2(\theta/2)\dot\phi\right)^2
 +\frac14\left(\dot\theta^2+\sin^2\theta\,\dot\phi^2\right).
\tag{24.3}
$$

**证明。** 微分两个 Jacobi 复坐标，取模平方相加；实幅度的两个导数给 $\dot\theta^2/4$，相位给 $\cos^2(\theta/2)\dot\psi_N^2+\sin^2(\theta/2)(\dot\psi_N+\dot\phi)^2$。将后两项配平方，余下系数为 $\sin^2(\theta/2)\cos^2(\theta/2)=\sin^2\theta/4$。由 Jacobi 质量范数保持性得到 (24.3)。第一项为整体角速度分量，第二项是半径 $1/2$ 的形状球度量，吻合第二十一章由最优相位所得的距离。证毕。

## 24.2　闭合形状回路留下半个球面立体角

在不含 $Z=1$ 的南侧图可改用 $(\xi,\eta)=e^{\mathrm i\psi_S}(e^{-\mathrm i\phi}\cos(\theta/2),\sin(\theta/2))$。与北侧在公共范围比较，得 $\psi_S=\psi_N+\phi$ 及
$$
A_S=-\cos^2(\theta/2)\,d\phi,\qquad
A_S=A_N-d\phi .
\tag{24.4}
$$
所以两图的 $\dot\psi+A(\dot s)$ 相同；虽然局部的朝向读数不同，物理的角动量却不会因换图而改变。

**定理 24.1（闭合形状回路的重建相位）。** 给定一条分段光滑闭合形状回路，沿它选取连续的旋转代表，若整体角动量为常数 $\mathcal J$，则末端相对于初端的真实转角 $\Delta\Psi$ 满足
$$
\Delta\Psi\equiv \int_0^T\frac{\mathcal J}{r(t)^2}\,dt
           -\frac12\Omega\pmod{2\pi},
\tag{24.5}
$$
其中 $\Omega$ 是形状回路在单位球面上的有向面积（若有自交，按带重数的铺面定义），差一个整个球面的面积 $4\pi$ 不影响转角模 $2\pi$ 的值。特别地，$\mathcal J=0$ 仍可能有非零净转角。

**证明。** 先设回路与它的有向铺面都在北侧图。积分 (24.2) 得动态的 $\mathcal J/r^2$ 积分减去 $\oint A_N$。由普通 Stokes 定理，
$$
dA_N=\frac12\sin\theta\,d\theta\wedge d\phi
$$
恰是单位球面面积形式的一半（按所用极角、方位角取向）。故第二项等于 $\Omega/2$。一般回路可把铺面分割为落在南、北图中的小片，对每片单独积分并相加。公共边上的 $A_N,A_S$ 差为 $d\phi$，其积分在端点给朝向变换角；与 (24.4) 的 $\psi$ 跳变抵消，若公共圈绕行则只差 $2\pi$ 的整数倍。于是得到全局模 $2\pi$ 的关系。两个不同铺面的差按整数重数覆盖整个球，面积差为整数倍 $4\pi$，同样不影响该模读数。对物理的无碰撞形状回路，可以用完整球面铺面计算这个几何量；铺面本身不要求每点都能作为实际运动轨迹。证毕。

例如沿某个不穿碰撞点的恒极角圆正向走一圈，包围北极的有向面积为 $2\pi(1-\cos\theta)$，零角动量的净转角为 $-\pi(1-\cos\theta)$。这个结论是转动与内部运动的运动学关系，不是说引力三体在任意给定能量下实际会走这条指定回路。

## 24.3　消去整体朝向时，速度耦合不会消失

真实形状还满足 Newton 方程。根据 (24.3)，在一个避开极坐标退化的局部图，Lagrangian 为
$$
\mathcal L=\frac12\dot r^2+
 \frac{r^2}{8}(\dot\theta^2+\sin^2\theta\,\dot\phi^2)
 +\frac{r^2}{2}(\dot\psi+A(\dot\theta,\dot\phi))^2
 +\frac{U}{r}.
$$
$\psi$ 不直接出现，故其共轭动量就是 $\mathcal J$。不能只把守恒速度代进这个原 Lagrangian 就直接对剩余变量求变分；固定的是动量而非这一速度。

**定理 24.2（固定动量的 Routh 函数）。** 令 $\mathcal J$ 固定，将 $\dot\psi=\mathcal J/r^2-A(\dot\theta,\dot\phi)$ 消去后，径向和形状方程可由
$$
\mathcal R=\frac12\dot r^2+
 \frac{r^2}{8}(\dot\theta^2+\sin^2\theta\,\dot\phi^2)
 -V_{\mathcal J}(r,s)+\mathcal J A(\dot\theta,\dot\phi)
\tag{24.6}
$$
求得。其线性速度项改换局部图只差一个全时间导数，不改变运动方程。

**证明。** 对 $\mathcal L-\mathcal J\dot\psi$ 代入 $\dot\psi$ 的解，转动动能给 $\mathcal J^2/(2r^2)$，而减去的项给 $-\mathcal J^2/r^2+\mathcal J A(\dot\theta,\dot\phi)$，所以合并势能后就是 (24.6)。对其他位置或速度量进行偏导时，由替代的 $\dot\psi$ 产生的链式项都乘 $\partial_{\dot\psi}\mathcal L-\mathcal J=0$。所以消元后的 Euler–Lagrange 方程与原方程中剩余变量的方程一致，并可重建满足角动量的朝向。换图使 $A$ 按 (24.4) 加减 $d\phi$，在固定 $\mathcal J$ 下只使 $\mathcal R$ 改一个总导数，对固定端点变分无影响。证毕。

此处的 $-\!V_{\mathcal J}$ 已包含上一章的位置势；额外的 $\mathcal J A$ 项来自联络曲率，它产生与速度成线性的交叉力。故即使修正势的 Hessian 已算清，动力学小扰动仍须带上这一项。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01" data-mb-answer="ch24-ex01-answer">

**练习 24.1（闭合一圈形状却转了朝向）。** 令 $\mathcal J=0$，$\theta=\pi/4$，$\phi$ 正向增加 $2\pi$。求真实净转角并用球面面积公式核对。不要求该回路一定是 Newton 方程的解。

</div>

<div data-mb-exercise="ch24-ex02" data-mb-answer="ch24-ex02-answer">

**练习 24.2（两个图计算同一回路）。** 取 $\theta=5\pi/6$ 的恒极角圆，分别用南、北代表求 $\mathcal J=0$ 时的净转角。两结果有何区别？

</div>

<div data-mb-exercise="ch24-ex03" data-mb-answer="ch24-ex03-answer">

**练习 24.3（动态转动与几何转动）。** 若在给定的闭合形状回路上尺度为常数 $r_0$、总角动量为常数 $\mathcal J$、走完全程耗时 $T$，求净转角。其形状几何项为什么不随走得快慢而改变？

</div>

<div data-mb-exercise="ch24-ex04" data-mb-answer="ch24-ex04-answer">

**练习 24.4（Routh 函数的能量）。** 用 $E_{\mathcal R}=\sum_i\dot x_i\partial_{\dot x_i}\mathcal R-\mathcal R$（$x=(r,\theta,\phi)$）求 (24.6) 的能量。核对转角的线性速度项不会出现在最终能量里。

</div>

<div data-mb-exercise="ch24-ex05" data-mb-answer="ch24-ex05-answer">

**练习 24.5（联络附加力做不做功）。** 在北侧图，用 (24.6) 求 $\mathcal J A_N$ 单独在 $\theta,\phi$ 两方向产生的附加广义力。证明它们合计对瞬时形状速度不做功。

</div>
