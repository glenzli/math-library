# 第二章　沿不同的线量，为什么得到同一能量通量

在离裂尖稍远的地方，移动测量路径通常会改变每个测点的应力。若把应力和位移梯度按特定方式组成通量，再沿路径做积分，有些变化会恰好抵消。这个抵消可以在尖端半径有正下界的环形区域内证明，无需求导尖端处的奇异场。把一条小圆弧和一条大圆弧画出来，就能看见环带还有两条沿裂纹走的边。测量是否随路径变化，取决于这两条边上的通量。

## 2.1 把沿裂纹方向的通量写成一个向量

沿用[第一章的自由面模型](01_antiplane_crack_tip_fields.md)。用 $e_x=(1,0)$ 表示预备延长裂纹的方向，定义平面向量场
$$
\mathcal P(w)=W(w)e_x-\mu w_x\nabla w,\qquad
W(w)=\frac{\mu}{2}|\nabla w|^2 .
$$
对裂尖外的分片光滑曲线 $\Gamma$，约定法向 $n$ 指向含尖端那侧区域的外部，定义
$$
J_\Gamma(w)=\int_{\Gamma}\mathcal P(w)\cdot n\,\mathrm ds .
$$
这里沿从一面跨到另一面的环绕弧积分。正圆弧 $\Gamma_r$ 的法向取 $e_r$，线元为 $r\,\mathrm d\theta$。$\mathcal P$ 的量纲与能量密度相同，因此 $J_\Gamma$ 的单位是 $\mathrm{J\,m^{-2}}$，即单位厚度能量对裂纹长度的变化率的单位。

**引理 2.1（平衡区域内的散度）。** 若 $w$ 为 $C^2$，则
$$
\operatorname{div}\mathcal P(w)=-\mu w_x\Delta w .
$$

**证明。** 用 $x_1=x,x_2=y$，计算
$$
\partial_x W=\mu\sum_{i=1}^2(\partial_i w)(\partial_x\partial_i w),\qquad
\operatorname{div}(\mu w_x\nabla w)
=\mu\sum_{i=1}^2(\partial_i w_x)(\partial_i w)+\mu w_x\Delta w .
$$
前两个和由混合偏导交换相等。$\square$

在自由缝面，$e_x\cdot n=0$ 与 $\partial_n w=0$ 分别使 $\mathcal P$ 的两项法向通量为零。只有在把这两条边界贡献核对之后，体内散度为零才足以比较两条路径。

**定理 2.2（自由面上的路径独立性）。** 设 $w$ 满足命题 1.1 的平衡式、单侧正则性和自由面条件。对两条极径为 $\rho_i(\theta)$ 的正向分片 $C^1$ 弧 $\Gamma_i$，假设 $\rho_1,\rho_2$ 在 $[-\pi,\pi]$ 连续，且 $0<\rho_1(\theta)<\rho_2(\theta)<R$。则 $J_{\Gamma_1}(w)=J_{\Gamma_2}(w)$。

**证明。** 两条弧之间的开区域由 $\rho_1(\theta)<r<\rho_2(\theta)$ 决定，远离尖端和外圆。对其作散度积分时，外弧按自身的正法向贡献 $J_{\Gamma_2}$，内弧法向反向，贡献 $-J_{\Gamma_1}$。相邻的两条缝面各自法向通量为零。由于两条缝面在平面中的坐标可能重叠，可先在 $-\pi+\delta<\theta<\pi-\delta$ 内应用散度定理，再令 $\delta\downarrow0$；各侧的光滑迹与分片 $C^1$ 弧长使边界积分收敛到各自的单侧值。由引理 2.1，区域内的积分为零，故两条路径给出同一个值。$\square$

## 2.2 半幂场的测量值

取 $w_*=A\sqrt r\sin(\theta/2)$，记 $s=\sin(\theta/2)$。用 $e_x=\cos\theta\,e_r-\sin\theta\,e_\theta$ 计算
$$
(w_*)_x=\frac{A}{2\sqrt r}\left(\cos\theta\sin(\theta/2)-\sin\theta\cos(\theta/2)\right)
=-\frac{A}{2\sqrt r}s,\qquad (w_*)_r=\frac{A}{2\sqrt r}s .
$$
于是
$$
\mathcal P(w_*)\cdot e_r=\frac{\mu A^2}{8r}\bigl(\cos\theta+2s^2\bigr)
=\frac{\mu A^2}{8r},\qquad
J_{\Gamma_r}(w_*)=\frac{\pi\mu A^2}{4}.
$$
可以按裂尖正前方剪应力的幅度定义第三型应力强度因子
$$
K_{\mathrm{III}}(w)=\lim_{r\downarrow0}\sqrt{2\pi r}\,\sigma_{yz}(r,0)
$$
（使用这个定义时要求极限存在）。对刚算出的半幂场，该因子为 $\mu A\sqrt{2\pi}/2$，所以 $J=K_{\mathrm{III}}^2/(2\mu)$。

**命题 2.3（有界梯度的修正）。** 设 $w=w_*+v$ 仍满足定理 2.2 的条件，且 $\nabla v$ 在尖端的一侧邻域内有一致有界的模，这个界适用于弧上所有角度。则 $K_{\mathrm{III}}(w)=K_{\mathrm{III}}(w_*)$，且 $J_{\Gamma_r}(w)=K_{\mathrm{III}}(w)^2/(2\mu)$。

**证明。** 应力的修正项乘 $\sqrt r$ 后趋于零，故 $K_{\mathrm{III}}$ 由半幂项决定。展开 $\mathcal P(w)-\mathcal P(w_*)$，每个新增项含一个 $\nabla w_*$ 与一个 $\nabla v$ 的乘积，或含两个 $\nabla v$。当 $r$ 小于固定半径时，模的统一上界为 $C_1r^{-1/2}+C_2$，其中 $C_1,C_2$ 与 $r,\theta$ 无关。乘弧长元并积分得差值模至多 $2\pi(C_1\sqrt r+C_2r)$。两边各自的 $J$ 与 $r$ 无关，再取 $r\downarrow0$ 即得等式。$\square$

## 2.3 一次边界条件失效

对非零常数 $a,b$，考虑仍调和的 $w=ax+b\sqrt r\cos(\theta/2)$。在两条缝面，$w_x=a$，且按各自外法向计算均有 $\partial_n w=-b/(2\sqrt r)$。从内半径 $r_1$ 到外半径 $r_2$，两条面的通量之和为
$$
2\int_{r_1}^{r_2}\frac{\mu ab}{2\sqrt r}\,\mathrm dr
=2\mu ab(\sqrt{r_2}-\sqrt{r_1}).
$$
在该环形区域内散度仍为零。因此 $J_{\Gamma_{r_2}}-J_{\Gamma_{r_1}}$ 是上面这个数的相反数，随半径而变。跨任意两条测量路径时，零牵引的条件排除了这项边界贡献。在自由面上，定理 2.2 留下了一个能用来计算裂纹延长代价的量。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 对 $w=Bx$ 逐项计算 $\mathcal P$ 和圆弧上的 $J$，允许 $B=0$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 对 $w=r^{3/2}\sin(3\theta/2)$，仅用路径独立性和半径缩放求 $J_{\Gamma_r}$。该场在小盘内有非零能量时，二者怎样同时成立？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 对 $w=B\sqrt r\cos(\theta/2)$ 直接求圆弧上的 $J$。检查若 $B\ne0$，哪些自由面假设失败。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 若调和方程被 $\Delta w=f$ 代替，求 $\operatorname{div}\mathcal P(w)$。在 $w=x^2$ 上用 $\mathcal P$ 的显式表达独立核对。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 在命题 2.3 中把修正项条件换为 $|\nabla v|\le C r^{-\beta}$，其中 $0\le\beta<1/2$。证明结论仍成立，并给出 $\beta=1/2$ 处结论失效的例子。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
