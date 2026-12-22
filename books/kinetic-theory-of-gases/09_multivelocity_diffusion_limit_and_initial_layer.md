# 第九章　多速模型怎样走到扩散方程，初始速度又去了哪里

上一章从可逆碰撞得到一个矩阵，说明随机粒子的累积位移沿各个方向如何增长。现在要看的是密度本身：把速度转换加快、把自由输运缩到相应尺度之后，它是否真的按同一个矩阵扩散？刚开始时，各速度上的密度未必已达到同一个相对权重。那一部分初始差异也要入账，才能说清哪些量在零时刻附近就收敛，哪些要等一个很短的初始层过去。

## 9.1 Fourier 模下，碰撞降能而输运只转相位

沿第八章的有限可逆速度链记号，考虑 $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$ 上的模型
$$
\partial_t f_i^\varepsilon+\varepsilon^{-1}v_i\cdot\nabla_x f_i^\varepsilon
=\varepsilon^{-2}(Qf^\varepsilon)_i,\qquad
f^\varepsilon(0)=f_0\in L^2(\mathbb T^d;\mathbb C^N_\pi).
\tag{9.1}
$$
可把 $\pi_i f_i^\varepsilon$ 看成各速度的密度，因此宏观密度是 $\rho^\varepsilon=\sum_i\pi_i f_i^\varepsilon$。碰撞只保留这一份质量，并不声称像完整弹性碰撞一样同时保动量与能量。为陈述线性收敛，用复数空间也无妨；实初值由共轭对称保持为实。

对 $k\in\mathbb Z^d$，令 $V_k=\operatorname{diag}(k\cdot v_i)$、$z^\varepsilon_k=\widehat f^\varepsilon(k)$。它满足 $z'=\mathcal A_\varepsilon z$，其中
$$
\mathcal A_\varepsilon=\varepsilon^{-2}Q-i\varepsilon^{-1}V_k.
\tag{9.2}
$$
因为 $V_k$ 自伴，$-iV_k$ 不改变加权平方范数；而 $Q$ 非正，故每个模的时间演化都是压缩的。这也通过 Fourier 级数定义出 (9.1) 的 $L^2$ 解，并保证总 $L^2$ 范数不增。分解初值 $\widehat f_0(k)=r_0\mathbf1+g_0$，$g_0$ 零均值；局部密度由 $r_0$ 给出，而 $g_0$ 记下各速度间的初始不平衡。

## 9.2 用两个零均值修正凑出慢模，再单独补初层

令 $D_k=k^{\mathsf T}Dk$，选零均值向量 $w_k,c_k$ 满足
$$
-Qw_k=V_k\mathbf1,\qquad
Q c_k=V_k w_k-D_k\mathbf1 .
\tag{9.3}
$$
第一个右端均值为零，因为速度已中心化；由 (8.2)，$\langle\mathbf1,V_k w_k\rangle_\pi=D_k$，故第二个右端也为零。于是两方程在零均值子空间都有唯一解。

取 $r(t)=r_0e^{-D_k t}$，用
$$
z_{\mathrm{app}}(t)=r(t)(\mathbf1-i\varepsilon w_k+\varepsilon^2c_k)+e^{tQ/\varepsilon^2}g_0
\tag{9.4}
$$
逼近真解。首个微观修正负责消掉 $\varepsilon^{-1}$ 量级的输运，第二个负责把剩下的零均值项去掉；最后的指数层不携带密度，只补回起点上各状态的差别。直接代入 (9.2)，慢模部分的残差是
$$
i\varepsilon r(t)(D_k w_k+V_k c_k)-\varepsilon^2r(t)D_k c_k .
$$
这可逐项核对：$\varepsilon^{-1}$ 项由 $Qw_k=-V_k\mathbf1$ 抵消，零次项是 $r(Qc_k-V_kw_k)=-rD_k\mathbf1$。指数层的残差是 $i\varepsilon^{-1} V_k e^{tQ/\varepsilon^2}g_0$。固定 $k$，第一笔残差在任意有限时段的范数积分为 $O(\varepsilon)|r_0|$；第二笔虽然在起初有 $\varepsilon^{-1}$，积分却由谱隙压到
$$
\frac{\|V_k\|}{\varepsilon}\int_0^\infty e^{-\gamma t/\varepsilon^2}\,dt\,\|g_0\|_\pi
=\frac{\varepsilon\|V_k\|}{\gamma}\,\|g_0\|_\pi .
$$
两者初值也只差 $O(\varepsilon)|r_0|$。用 (9.2) 的压缩演化作常数变易，得对固定 $k,T$ 的估计
$$
\sup_{0\le t\le T}
\left\|z^\varepsilon_k(t)-r(t)\mathbf1-e^{tQ/\varepsilon^2}g_0\right\|_\pi
\le C_{k,T}\varepsilon\,\|\widehat f_0(k)\|_\pi ,
\qquad 0<\varepsilon\le1 .
\tag{9.5}
$$
这里最后吸收了 $r(t)(-i\varepsilon w_k+\varepsilon^2c_k)$ 的范数；$C_{k,T}$ 未说可对任意 $k$ 统一取值。

## 9.3 从固定模的估计回到整块密度

**定理 9.1（周域多速度扩散极限）。** 令 $\rho$ 为
$$
\partial_t\rho=\sum_{a,b=1}^d D_{ab}\partial_{x_a}\partial_{x_b}\rho,
\qquad \rho(0,x)=\sum_i\pi_i (f_0)_i(x)
\tag{9.6}
$$
的 Fourier 解。则对每个 $T>0$，$\rho^\varepsilon\to\rho$ 在 $[0,T]$ 上一致按空间 $L^2$ 收敛；若 $0<\delta<T$，则 $f^\varepsilon\to \rho\,\mathbf1$ 在 $[\delta,T]$ 上一致按加权空间 $L^2$ 收敛。更强地，在全段上从 $f^\varepsilon$ 减去速度初层 $e^{tQ/\varepsilon^2}(I-P)f_0$，所得也一致收敛于 $\rho\,\mathbf1$。

**证明。** 第 $k$ 模的 (9.6) 解就是 (9.5) 的 $r(t)$。先只保留有限个 Fourier 模，(9.5) 给出全段上扣初层的误差趋零。去掉频率截断时，真演化、扩散演化和初层演化都是 $L^2$ 压缩的（对扩散，因 $D_k\ge0$），各尾项都由同一个初始尾部范数控制；令频率截断扩大，再令 $\varepsilon\downarrow0$，可使总误差任意小。对密度施加 $P$，初层平均为零；对 $t\ge\delta$，整份初层范数由 $e^{-\gamma\delta/\varepsilon^2}\|f_0\|$ 控制。这分别给出前两条极限。

这个证明和双速模型的结论一致，但多方向的系数一般是矩阵。即使 $D$ 有零方向，Fourier 公式仍能定义退化的扩散，并证明上述同一收敛；只是不能声称在所有方向都有平滑效果。结论依赖周期域、固定有限速度和可逆的有隙碰撞，不直接处理真实边界、碰撞非线性或连续速度。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 对等权的双速 $\pm c$，取 $Q=\lambda(P-I)$。逐项求式 (9.3) 的 $w_k,D_k,c_k$，写出慢模部分的残差，并核对扩散系数。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 对任意有限速度链，$k=0$ 时写出 (9.1) 对应的准确模态演化，说明这一模中的密度与初层各怎样变化。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 若 $f_0$ 只含有限个空间 Fourier 模，证明扣掉初层后的全状态误差在 $[0,T]$ 上是 $O_T(\varepsilon)$，并解释为什么这里可以取一个覆盖全部初始频率的常数，而一般 $L^2$ 初值的证明没有给出这种速率。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 二维模型中若全部速度形如 $(u_i,0)$，求 $D$ 的第二行与第二列。若初始状态只随第二个空间坐标变化，写出其准确的密度变化；与退化扩散方程对照。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 若原速度不中心化，令 $\bar v=\sum_i\pi_i v_i$，并作移动坐标 $g^\varepsilon(t,x)=f^\varepsilon(t,x+\bar v t/\varepsilon)$。推出 $g^\varepsilon$ 的速度集合，解释为什么在旧坐标下可能连一个非零密度 Fourier 模都没有极限。

</div>
