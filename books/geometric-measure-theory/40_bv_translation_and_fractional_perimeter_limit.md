# 第四十章　把集合平移一小步，非局部周长怎样收回到普通周长

把一个集合微微平移，两份图形不重叠的区域给出一个体积。用这个体积除以平移距离，能恢复边界在该方向上的变化量，即使边界并不是一张光滑的曲面。接着把所有方向和所有距离都算进去，再提高短距离的权重，便得到从非局部周长收回普通周长的一条极限公式。球面上的一个绝对方向余弦，决定了最终的归一常数。

## 40.1 一个方向的平移差就是该方向的总变差

取 $u\in BV(\mathbb R^d)$，即 $u\in L^1$ 且其分布梯度 $Du$ 是有限向量测度；沿用[总变差的测试函数定义](14_distributional_variation_and_finite_perimeter.md)。固定单位方向 $\theta$，写 $D_\theta u=\theta\cdot Du$、$\Delta_{r\theta}u(x)=u(x+r\theta)-u(x)$。有
$$
\frac{\|\Delta_{r\theta}u\|_1}{r}\le |D_\theta u|(\mathbb R^d),\qquad
\lim_{r\downarrow0}\frac{\|\Delta_{r\theta}u\|_1}{r}
=|D_\theta u|(\mathbb R^d).
\tag{40.1}
$$

**证明。** 对平滑化 $u_\delta=u*\rho_\delta$，沿线段积分得
$\|\Delta_{r\theta}u_\delta\|_1\le r\|\partial_\theta u_\delta\|_1\le r|D_\theta u|(\mathbb R^d)$。第二个不等式来自以非负的单位质量核卷积有限测度。令 $\delta\to0$，保留上界。反过来，对任意 $\varphi\in C_c^1$、$|\varphi|\le1$，作变量换位得
$$
\int\frac{\Delta_{r\theta}u}{r}\,\varphi
=\int u(x)\frac{\varphi(x-r\theta)-\varphi(x)}r\,dx
\longrightarrow \int\varphi\,dD_\theta u .
$$
左边绝对值不超过对应的 $L^1$ 差商；对测试函数取上确界就是方向变差，得到下极限不等式和 (40.1)。不能把这里的 $L^1$ 差商直接声称收敛到某个 $L^1$ 导数函数；$D_\theta u$ 可能集中在跃迁面上。

## 40.2 对径向尺度加权，再去掉远处尾项

对 $0<s<1$ 定义
$$
[u]_{s,1}=\iint_{\mathbb R^d\times\mathbb R^d}
 \frac{|u(x)-u(y)|}{|x-y|^{d+s}}\,dx\,dy .
$$
令 $y-x=r\theta$，用球面面积测度 $d\theta$，得到
$$
[u]_{s,1}=\int_{S^{d-1}}\int_0^\infty
 \frac{\|\Delta_{r\theta}u\|_1}{r^{1+s}}\,dr\,d\theta .
\tag{40.2}
$$
在 $0<r<1$ 把差商留下，固定 $s$ 后 $(1-s)r^{-s}dr$ 恰是一份概率测度；$s\uparrow1$ 时，其质量集中到零附近，因为 $[\eta,1]$ 的质量 $1-\eta^{1-s}$ 对任意固定 $\eta>0$ 趋于零。由 (40.1) 的上界与极限，得到每个方向的归一化内积分趋于对应的方向变差。对方向再用总变差作控制可以积分。另一方面，$r\ge1$ 时 $\|\Delta_{r\theta}u\|_1\le2\|u\|_1$，乘 $1-s$ 的尾项至多
$$
2|S^{d-1}|\|u\|_1\,\frac{1-s}{s}\longrightarrow0.
$$

将 $Du$ 写成 $\nu\,|Du|$，$|\nu|=1$ 对 $|Du|$ 几乎处处。于是由旋转对称性，
$$
\lim_{s\uparrow1}(1-s)[u]_{s,1}
=\int_{S^{d-1}} |D_\theta u|(\mathbb R^d)\,d\theta
=\kappa_d\,|Du|(\mathbb R^d),\qquad
\kappa_d=\int_{S^{d-1}}|\theta\cdot e_1|\,d\theta=2\omega_{d-1}.
\tag{40.3}
$$
这里 $\omega_{d-1}$ 是 $\mathbb R^{d-1}$ 单位球的体积。对 $d\ge2$，将两个半球分别正交投影到垂直于 $e_1$ 的单位球，投影面积元恰乘 $|\theta\cdot e_1|$，说明最后的常数；在 $d=1$ 时 $S^0$ 的两个端点各贡献一，并约定 $\omega_0=1$。

## 40.3 指示函数为何少一半因子

对有限测度的有限周长集 $E$，定义分数周长
$$
P_s(E)=\int_E\int_{\mathbb R^d\setminus E}\frac{dy\,dx}{|x-y|^{d+s}}.
$$
在 $[\mathbf1_E]_{s,1}$ 中，一个内点、一个外点的位置依次交换会被各数一次，因此 $[\mathbf1_E]_{s,1}=2P_s(E)$。由 (40.3)，
$$
\lim_{s\uparrow1}(1-s)P_s(E)=\omega_{d-1}P(E).
\tag{40.4}
$$
这个因子二来自有序点对；切换到只数一种次序的周长时，不应把原半范数的 $\kappa_d$ 原样搬过来。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 对实线上的区间 $E=(0,L)$ 求 $\|\Delta_h\mathbf1_E\|_1$，直接积分求 $P_s(E)$，再核对 (40.4)。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 对二维矩形 $E=(0,a)\times(0,b)$，求方向变差 $|D_\theta\mathbf1_E|(\mathbb R^2)$。遍历方向后，核对其积分确实是 $\kappa_2P(E)$。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 对固定的 $R>0$，给出 (40.2) 在 $r\ge R$ 的归一化尾项上界，说明把小尺度分界从一改为 $R$ 不会改变极限。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若只对方向 $\theta$ 取权 $w(\theta)\ge0$ 并在 (40.2) 的外层积分乘它，其中 $w\in L^1(S^{d-1})$，写出对应的 $s\uparrow1$ 极限。各向同性常数会变成什么？

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 设 $u\in W^{1,1}$，直接证明 $\Delta_{r\theta}u/r$ 在 $L^1$ 中趋于 $\partial_\theta u$。用一个一维 $BV$ 例子说明这个强收敛不能原样推广到所有 $BV$。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
