# 第四十章　把经过内部的每条测地线改从入射边界计数，体积怎样守恒

给一个有边界的 Finsler 区域，把相空间中每个状态沿轨迹倒追到它进入边界的时刻，就可以将内部积分改写为沿所有入射轨道的积分。这种改写不仅需要测地流的守恒性，还须选择正确的边界协向量测度。本章用余切空间的辛形式推导 Santaló 公式，进而得到平均穿越时间与 Holmes–Thompson 体积的精确关系，即使度量不对称也成立。

## 40.1 单位余切球与接触体积

设 $M$ 为有光滑边界的紧 $n$ 维流形，$n\ge2$，$F$ 是光滑强凸 Finsler 度量，不要求可逆；假定它可光滑延拓到边界外的小邻域（仅用于定义边界穿越）。采用[第 7 章](07_finsler_volume_densities_and_randers_balls.md)的余切单位球定义，记

$$
D^*M=\{(x,p):F_x^*(p)\le1\},\qquad
S^*M=\{(x,p):F_x^*(p)=1\}.
$$

在余切空间上取正则一形式 $\alpha=\sum_i p_i\,dx^i$，辛形式用 $d\alpha=\sum_i dp_i\wedge dx^i$ 的约定。Holmes–Thompson 体积由 (7.1) 等价地写为

$$
\operatorname{Vol}_{HT}(M)=\frac1{n!\omega_n}
\int_{D^*M}|(d\alpha)^n|,
\tag{40.1}
$$

其中 $\omega_n$ 为欧氏单位球体积。取 Hamilton 函数 $H=(F^*)^2/2$、向量场约定 $\iota_{X_H}d\alpha=-dH$。沿 $S^*M$，正二次齐次性给 $\alpha(X_H)=p\cdot H_p=2H=1$，且 $d\alpha(X_H,\cdot)$ 在切空间上为零。故 $R=X_H|_{S^*M}$ 正是接触形式 $\alpha|_{S^*M}$ 的 Reeb 场，其底投影为单位速度 Finsler 测地线（由 Legendre 对偶的 Hamilton 方程）。

径向向量场 $Y=\sum_i p_i\partial_{p_i}$ 满足 $\iota_Yd\alpha=\alpha$，且沿单位余切球边界向外横截，因此 $\alpha\wedge(d\alpha)^{n-1}$ 是 $S^*M$ 上非零的最高次形式。记其正密度为

$$
d\lambda=|\alpha\wedge(d\alpha)^{n-1}|.
$$

由 Stokes 公式以及 $d[\alpha\wedge(d\alpha)^{n-1}]=(d\alpha)^n$，有

$$
\boxed{\lambda(S^*M)=n!\omega_n\operatorname{Vol}_{HT}(M).}
\tag{40.2}
$$

这里在余切空间使用辛定向，径向外边界上该形式正向；$D^*M$ 在底空间边界上还有一面，但 $\alpha\wedge(d\alpha)^{n-1}$ 含全部 $n$ 个底方向微分，限制在底空间边界的余切球上必为零，故这一面没有贡献。余切球的分片光滑边界足够应用 Stokes。

Reeb 流 $\phi_t$ 保持 $\alpha$，因为 $\mathcal L_R\alpha=d(\alpha(R))+\iota_Rd\alpha=0$，因而也保持 $d\lambda$。

## 40.2 从边界启动的流盒与 Santaló 积分

本节明确假设所有位于 $S^*(\operatorname{int}M)$ 的轨道在正向和负向均于有限时间穿过边界，首次出入均横截。也就是说，既无内点陷获轨道，又没有一条从内部开始、首次接触边界却恰切于边界的轨道。以下取每次连续留在 $M$ 内部的轨道段，不考虑离开后在延拓区域再次返回的部分。

令 $\Gamma_-$ 为底点在 $\partial M$、底速度严格向内的单位协向量。对 $\zeta\in\Gamma_-$，记首次出射时间为 $\tau(\zeta)>0$。由假设，全部内点状态都可用

$$
\Psi:\{(\zeta,t):\zeta\in\Gamma_-,\,0<t<\tau(\zeta)\}
\longrightarrow S^*(\operatorname{int}M),\qquad
\Psi(\zeta,t)=\phi_t(\zeta)
$$

唯一表示：沿流逆行便得到最后一次入射和经过时间。横截性和隐函数定理使边界时间光滑，故 $\Psi$ 是微分同胚。

在入口截面定义通量密度

$$
d\eta=|\iota_R(\alpha\wedge(d\alpha)^{n-1})|_{\Gamma_-}
=|(d\alpha)^{n-1}|_{\Gamma_-}.
\tag{40.3}
$$

第二式使用 $\alpha(R)=1$、$\iota_Rd\alpha=0$。因 $\partial_t\Psi=R$，且流保持原体积形式，流盒中的拉回正密度正好为 $dt\,d\eta$。所以对任意非负可测函数 $g$ 有

$$
\boxed{
\int_{S^*M}g\,d\lambda
=\int_{\Gamma_-}
\int_0^{\tau(\zeta)}g(\phi_t(\zeta))\,dt\,d\eta(\zeta).
}
\tag{40.4}
$$

底点位于边界的状态是零 $d\lambda$ 测度，故外层积分可写为整个 $S^*M$。可积有符号函数也可对正、负部各自使用该式。这就是相空间 Santaló 公式；它从沿流的体积不变性和入射流盒得出，而非把边界所有角度等权当作入射线。

取 $g=1$，由 (40.2) 得

$$
\boxed{
\int_{\Gamma_-}\tau(\zeta)\,d\eta(\zeta)
=n!\omega_n\operatorname{Vol}_{HT}(M).
}
\tag{40.5}
$$

在陷获或非横截情况中，流盒可能只覆盖部分相空间；不能不检查剩余集合测度就沿用这一整体体积等式。

## 40.3 入射通量等于切向余切球的辛体积

对 $x\in\partial M$，将 $p\in T_x^*M$ 限制到切超平面 $T_x\partial M$，得到切向协向量 $\xi$。单位余切球投影到 $T_x^*\partial M$ 恰为限制度量 $F|_{T\partial M}$ 的对偶单位球：一边由定义得到；另一边则来自凸对偶，也即子空间上满足 $\xi(v)\le F(v)$ 的线性泛函可用支配函数 $F$ 延拓到全空间（有限维 Hahn–Banach 定理的次线性形式）。这一论证不需要将有向配对改成绝对值。

选局部边界坐标 $(x',r)$，其中 $r\ge0$ 向内。固定切向 $\xi$ 为投影球的内点，纤维线 $p=(\xi,p_r)$ 与全余切球的交恰是一段非退化闭区间。由严格凸性和光滑性，两个端点的法向速度 $\partial_{p_r}H$ 分别严格负和严格正：沿这条线 $H$ 严格凸，且中间有 $H<1/2$。因此正速度端点恰为入口协向量，并光滑依赖 $\xi$（用 $H=1/2$ 和非零偏导的隐函数定理）。出口同理由负速度端点给出。投影边界上的切向状态不属于这两个严格入、出射截面。

所以入口和严格出口各自都通过切向限制与 $D^*(\partial M)$ 的内纤维同胚，而且是光滑微分同胚；这里 $D^*(\partial M)$ 取边界限制 Finsler 度量的单位余切球丛。在边界截面上 $\alpha=\sum_{i<n}\xi_i\,dx'^i$，正是边界余切空间的正则一形式，因而 (40.3) 变为标准辛体积的 $(n-1)!$ 倍。特别地有

$$
\boxed{
\eta(\Gamma_-)=(n-1)!\omega_{n-1}
\operatorname{Vol}_{HT}(\partial M).
}
\tag{40.6}
$$

这里的边界面积正是其诱导 Finsler 度量的 HT 体积，而非任意选定的底空间面积。

由 (40.5)、(40.6)，在入射通量归一化为概率测度后，穿越时间的平均值为

$$
\boxed{
\bar\tau=\frac{n\omega_n}{\omega_{n-1}}\,
\frac{\operatorname{Vol}_{HT}(M)}{\operatorname{Vol}_{HT}(\partial M)}.
}
\tag{40.7}
$$

例如常值 Minkowski 度量下的光滑严格凸有界区域，测地线是直线，任何从内部经过的直线均有限横截穿过两端边界，所以可用上述公式；但每条有向穿越的长度可以依方向不同。下一章将在额外的两端点唯一测地线假设下，进一步把入口协向量参数换成两端边界点，并由边界距离直接计算整体 HT 体积。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 从 $\iota_Yd\alpha=\alpha$ 推出 $\iota_Y(d\alpha)^n=n\alpha\wedge(d\alpha)^{n-1}$。解释为什么单位余切球边界上接触形式的体积定向与 Stokes 边界定向一致，以及为何底空间边界上的另一面贡献为零。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 在局部边界坐标 $(x',r)$ 中选切向协向量 $\xi$ 为单位余切球投影内点，证明上、下两个端点的底速度法向分量异号；再从 $\alpha$ 的限制直接计算截面通量，解释为何无需引入任意欧氏法向速度的附加系数。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 对欧氏 $n$ 维半径 $R$ 球，利用 (40.7) 求平均弦长；特取 $n=2,3$ 核对其值。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 设有界光滑严格凸欧氏域上采用常值 Randers 度量 $F(v)=|v|+b\cdot v$，$|b|<1$。证明每条定向弦的 Finsler 长度与其反向可能不同，但按 (40.3) 的入射通量归一化后的平均穿越时间与原欧氏域相同。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 若只假设从入口横截进入的轨道最终可横截离开，而存在一些不与任何入口相连的内部轨道，(40.4) 应对哪一部分相空间成立？若知道未覆盖部分具有正 $d\lambda$ 测度，取 $g=1$ 时应如何改写 (40.5)？

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
