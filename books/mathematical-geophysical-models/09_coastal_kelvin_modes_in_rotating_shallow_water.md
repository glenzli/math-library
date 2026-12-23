# 第九章　笔直海岸旁，为什么一种浅水波只向一边走

把第五章的周期海面换成一侧有直岸的海域，水不能穿过岸线，但仍可以沿岸来回。旋转带来的侧偏需要用一道跨岸的水面坡度来平衡。要让波在离岸很远处消失，这道坡度必须朝着正确方向；沿岸速度换向时，所需坡度也会换向，衰减的图样就变成了向海面外增长的图样。这给出一种能沿岸传能、又随离岸距离衰减的 Kelvin 波。

## 9.1 岸上不穿透，与处处无横流，是两件事

令海域为 $y>0$，岸线 $y=0$，$x$ 向沿岸。取常水深 $H>0$、重力参数 $g>0$、常旋转参数 $f\ne0$，沿用第五章的速度符号：
$$
u_t-fv=-g\eta_x,\qquad v_t+fu=-g\eta_y,\qquad
\eta_t+H(u_x+v_y)=0. \tag{9.1}
$$
刚性的直岸只要求 $v(x,0,t)=0$，一般解在海域内不必有 $v=0$。本章先在更窄的模式类里找波：令横岸速度**处处**等于零，然后要求振幅在 $y\to\infty$ 衰减。

**定理 9.1（单层沿岸 Kelvin 模态）。** 设 $k\ne0$ 为实沿岸波数，考虑 $v=0$ 且 $\eta$ 形如 $A(y)e^{i(kx-\omega t)}$ 的解。若解非平凡并在 $y\to\infty$ 衰减，则
$$
\omega=\sigma c k,\quad A(y)=A(0)e^{-y/L},\quad
u=\frac{\sigma c}{H}\eta,\qquad
c=\sqrt{gH},\quad \sigma=\operatorname{sgn}f,\quad L=\frac c{|f|}. \tag{9.2}
$$
反过来，这些式子取实部给线性方程的解。故相速沿这一坐标的符号与 $f$ 相同，和单个 Fourier 波数 $k$ 的选符号不是一回事。

**证明。** 在 $v=0$ 的类中，沿岸动量式与连续式分别给 $\omega u=gk\eta$ 和 $\omega\eta=Hku$（共同相位略去）。$k\ne0,\eta\not\equiv0$ 时 $\omega\ne0$，消去 $u$ 得 $\omega^2=c^2 k^2$。横岸动量式给 $fu=-gA'(y)e^{i(kx-\omega t)}$，所以 $A'=-(fk/\omega)A$。只有 $fk/\omega>0$ 才在外海衰减，故 $\omega/k=\sigma c$，并得到 $L$ 和 $u$ 的表达式。反代即可验证全部方程及岸界。$k=0$ 的地转静态场与这一波形结论不同，不包含在判定里。

## 9.2 包络也沿岸走，且不会自动把能量射向外海

**推论 9.2（任意沿岸形状的传播解）。** 给任意可微实函数 $a$，令
$$
\eta=e^{-y/L}a(x-\sigma ct),\qquad
u=\frac{\sigma c}H\eta,\qquad v=0. \tag{9.3}
$$
它满足（9.1）。若 $a$ 平方可积，沿岸不同位置的能量同样随包络以速度 $\sigma c$ 移动；每个固定 $x$ 上，对 $y\ge0$ 积分的能量为 $gL\,a(x-\sigma ct)^2/2$。

**证明。** 式（9.3）给 $\eta_t=-\sigma c\eta_x,\ \eta_y=-\eta/L$，且 $fu=(|f|c/H)\eta=g\eta/L=-g\eta_y$。因此连续式内两项相消，代入沿岸动量式有 $u_t=-(c^2/H)\eta_x=-g\eta_x$。能量密度 $e=\tfrac12(H(u^2+v^2)+g\eta^2)=g\eta^2$。从（9.1）乘各能量权重直接得局部等式
$$
\partial_t e+\partial_x(gH\eta u)+\partial_y(gH\eta v)=0 .
$$
沿岸通量为 $\sigma c\, e$，横岸通量为零。再积分 $\int_0^\infty e^{-2y/L}\,dy=L/2$ 即得断面能量。半径 $L$ 是振幅的指数长度；能量密度是振幅的平方，衰减长度是 $L/2$。

**例 9.3（沿岸波不携带本模型的线性位涡）。** 第五章定义 $q=v_x-u_y-f\eta/H$。对（9.3），$u_y=-(\sigma c/(HL))\eta=-f\eta/H$，故 $q=0$。横岸地转平衡这一项虽然成立，整条波仍在沿岸传播，不能因此把它等同于静止的地转状态。

### 延伸阅读

[MIT 12.800 讲义第 22.3 节](https://ocw.mit.edu/courses/12-800-fluid-dynamics-of-the-atmosphere-and-ocean-fall-2004/7d3888b50457c8728fb4751569f20770_lecture22.pdf#page=6) 推导直岸 Kelvin 波。本章只处理常系数、平底直岸和线性位移，不推出曲岸、变深、摩擦或赤道的传播方程。

## 习题

<div data-mb-exercise="ch09-ex01">

**9.1** 取一致单位 $gH=16,\ f=0.2$，给出 Kelvin 波的沿岸速度、振幅离岸尺度，以及在离岸距离 $20$ 时振幅和能量密度相对于岸上的比例。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 将海域改为 $y<0$，岸仍为 $y=0$，要求往 $y\to-\infty$ 衰减。重新判定 $\omega/k$ 的符号并写出剖面。不要直接把 $f$ 本身改号。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 在 $y>0$ 且 $f>0$ 时，若强制取 $\omega/k=-c$ 并仍令 $v=0$，求横岸剖面，说明不存在符合外海衰减条件的非零解。为何这不排除某些 $v\ne0$ 的海洋波向 $-x$ 传播？

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 固定 $g,H$ 与一个非零平方可积的沿岸图样，令 $f>0$ 趋零。若岸上振幅不变，求整条波的总能量尺度；若希望总能量恒定，岸上振幅因子必须以什么阶变化？

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 沿岸改取长度为 $\ell$ 的周期，令波形为 $\eta=Ae^{-y/L}\cos(kx-\omega t)$，其中 $k\ell$ 为非零的 $2\pi$ 整数倍。求一个周期上的总能量，以及某个固定截面的平均沿岸能量通量（沿一个时间周期平均）。

</div>
