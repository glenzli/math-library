# 第二十八章　点质量透镜的精确波解：一整圈驻点如何成像

孤立的点质量在源恰好对准时，不是两幅像碰到一起，而是像面上一整圈方向都满足驻点条件。这与上一章的尖点不同，不能只给两个方向套上 Airy 或 Pearcey 修正。点透镜的对称性反而让整张波动图样可以精确计算：先在像面角度上得到 Bessel 函数，再把径向积成 Gamma 函数与合流超几何函数。最后让源偏离量和波长一起缩小，就能直接读出爱因斯坦环的衍射宽度、峰值与环纹。

## 28.1　用高斯 Abel 正则化算全像面积分

沿用 (26.1)，以爱因斯坦角为单位，写 $y=|y_{\rm vec}|\geq0$，点质量的势取 $\psi(x)=\log|x|$。选费马势 $\mathcal T=\tfrac12|x-y_{\rm vec}|^2-\log|x|$，**不**额外把最早图像的势减到零。在像面加入 $e^{-\eta|x|^2}$，$\eta>0$。先对极角积分，用圆平均定义 $J_0(\xi)=(2\pi)^{-1}\int_0^{2\pi}e^{-\mathrm i\xi\cos\theta}\,d\theta$，得到
$$
F_\eta(w,y)=\frac{w}{\mathrm i}e^{\mathrm iwy^2/2}
  \int_0^\infty r^{1-\mathrm i w} e^{-b_\eta r^2}J_0(wyr)\,dr,
\qquad b_\eta=\eta-\mathrm i w/2 .
\tag{28.1}
$$
零半径处的复数幂模为 $r$，因此这里的对数势奇点不阻止积分。当 $\eta\downarrow0$，$b_\eta$ 沿右半平面靠近负虚轴；下面的复数幂一律用这一支主对数。

**定理 28.1（点质量的全轴对称放大因子）。** 设 $w>0$，记 $M(a;1;z)={}_1F_1(a;1;z)$，则 (28.1) 的 Abel 极限为
$$
F(w,y)=
  e^{\pi w/4+(\mathrm i w/2)\log(w/2)}
  \Gamma(1-\mathrm i w/2)\,
  M\!\left(\mathrm i w/2;1;\mathrm iwy^2/2\right).
\tag{28.2}
$$
相同的特殊函数形式也出现在 [Takahashi–Nakamura 的原始分析](https://doi.org/10.1086/377430)，比较复值前须对齐费马势零点。

**证明。** 由 $J_0$ 的幂级数，含 $r^{2n}$ 的第 $n$ 项系数为 $(-w^2y^2/4)^n/(n!)^2$；取绝对值后的项和至多为 $e^{wyr}$，故 $\eta>0$ 时可逐项积分。Gamma 积分给
$$
\int_0^\infty r^{1-\mathrm i w+2n}e^{-b_\eta r^2}\,dr
    =\frac{\Gamma(1-\mathrm i w/2+n)}{2b_\eta^{1-\mathrm i w/2+n}} .
$$
合并便得到径向积分的表达式
$$
\tfrac12 b_\eta^{-1+\mathrm i w/2}\Gamma(1-\mathrm i w/2)
M(1-\mathrm i w/2;1;-w^2y^2/(4b_\eta)).
$$
当 $\eta\downarrow0$，$b_\eta^{-1}w/(2\mathrm i)\to1$，而 $b_\eta^{\mathrm i w/2}\to e^{\pi w/4+(\mathrm i w/2)\log(w/2)}$。Kummer 变换 $M(a;1;z)=e^zM(1-a;1;-z)$（外部输入，见 [NIST DLMF §13.2](https://dlmf.nist.gov/13.2.E39)）把 $z=-\mathrm iwy^2/2$ 的指数与 (28.1) 外面的源相位相消，得到 (28.2)。证毕。

## 28.2　对准时是环上的干涉，不是尖点的幂次

先看精确对准 $y=0$。此时 $M=1$，Euler 反射公式与 $\Gamma(1+z)=z\Gamma(z)$ 给 $|\Gamma(1+\mathrm i x)|^2=\pi x/\sinh(\pi x)$。于是
$$
|F(w,0)|^2=\frac{\pi w}{1-e^{-\pi w}} .
\tag{28.3}
$$
低频极限为一，高频主项为 $\pi w$，不同于折叠的 $w^{1/3}$ 或尖点的 $w^{1/2}$。原因可从驻点集合看出：对齐时费马势仅依赖 $r$，在 $r=1$ 只有径向是非退化二次相位；整圈的角向在主项完全相干，因而不像一个孤立驻点那样再带 $w^{-1/2}$ 的局部横向积分。

**命题 28.1（环衍射的 Bessel 剖面）。** 取 $s=wy$ 固定，则在每个有界 $s$ 区间上一致有
$$
\frac{F(w,s/w)}{F(w,0)}\longrightarrow J_0(s),\qquad
 w^{-1}|F(w,s/w)|^2\longrightarrow \pi J_0(s)^2 .
\tag{28.4}
$$

**证明。** (28.2) 中比值是 $M(\mathrm i w/2;1;\mathrm i s^2/(2w))$。第 $n$ 项分子中的每个因子为 $(\mathrm i w/2+j)\mathrm i s^2/(2w)$，$j=0,\dots,n-1$，对固定 $j$ 趋向 $-s^2/4$。当 $w\geq1$、$|s|\leq S$，该因子模不超过 $(S^2/2)(j+1)$，故整级数的第 $n$ 项模不超过 $(S^2/2)^n/n!$，是可求和的统一支配。逐项取极限得到 $\sum_{n\geq0}(-s^2/4)^n/(n!)^2=J_0(s)$，再用 (28.3) 即得第二式。证毕。

## 28.3　小偏离时何时可以重新分开两个像

第 22 章的点质量两像给出无量纲到达势差 $\Delta\mathcal T(y)>0$，满足 $\Delta\mathcal T(0)=0$ 与 $\partial_y\Delta\mathcal T=\sqrt{y^2+4}$，所以 $\Delta\mathcal T=2y+O(y^3)$。在近中心，几何两路的相位差从 $2wy$ 开始，解释了 (28.4) 为什么选择 $wy$ 而不是折叠坐标 $w^{2/3}\beta$。在极限图样内部再取 $s\gg1$，$J_0(s)$ 的两支角向驻相给 $\sqrt{2/(\pi s)}\cos(s-\pi/4)$ 加 $O(s^{-3/2})$，与两幅像的相对 Morse 相位一致。这里先取有界 $s$ 的高频缩放极限，再分析归一化函数的大 $s$；没有声称 (28.4) 对任意大 $s$ 都统一可靠。

对固定 $y>0$，高频下两幅非退化像可按 (26.2) 逐点分析；若仪器看不见条纹，则亮度常接近两幅绝对几何放大率之和。对准时整圈的局部结构不同，不应把那个分立两像公式直接代进 $y=0$。下一章还要把可分辨的源尺寸与 $1/w$ 对照。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1（调到达势的零点）。** 若把每个固定源的最早到达势 $T_{\min}(y)$ 从 $\mathcal T$ 中减去，(28.2) 的复值怎样变？其对准峰与同一源的两路条纹强度是否改变？

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2（中心强度的 Gamma 恒等式）。** 用反射公式和递推式证明 $|\Gamma(1+\mathrm i x)|^2=\pi x/\sinh(\pi x)$，从而求 (28.3) 的低频线性修正与高频主阶。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3（小频率时固定一个不对准的源）。** 对固定有限 $y$，从级数证明 $M(\mathrm i w/2;1;\mathrm iwy^2/2)=1-w^2y^2/4+O_y(w^3)$。说明 $F\to1$，而不是把 $w\log w$ 直接视为一项发散相位。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4（第一道暗环的位置）。** 设 $j_{0,1}$ 为 $J_0$ 的最小正零点。给出第一道近轴暗环的源角尺度，并说明 (28.4) 的强度收敛实际保证它暗到哪个阶，是否保证有限 $w$ 的同一点恰为零。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5（从两像角度读到同一尺度）。** 由 $\partial_y\Delta\mathcal T=\sqrt{y^2+4}$ 求 $\Delta\mathcal T$ 到 $y^3$，并在 $y=s/w$ 时写出两像相位差的极限。与 Bessel 大 $s$ 强度中的振荡频率比较。

</div>
