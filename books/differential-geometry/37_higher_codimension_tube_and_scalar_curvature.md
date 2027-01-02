# 第三十七章　法空间不只一个方向时，管体积的首个弯曲改正仍是内在曲率

本章研究欧氏空间中任意余维的紧嵌入子流形之管状邻域。由法圆盘束的 Jacobian 出发，利用纤维积分的对称性及 Gauss 方程，推导 Weyl 管公式的前两个非零系数，并在低维子流形情形得到精确的管体积公式。不同法方向的形算子不必同时对角化。

## 37.1 法向位移决定切向 Jacobian

设 $N^m\subset\mathbb R^{m+k}$ 是光滑紧嵌入无边界的非空子流形，余维 $k\ge1$，$m\ge1$。它无需法丛整体平凡，不必选一个全局法向。记诱导度量为 $g_N$，欧氏第二基本形式为 $\mathrm{II}(u,v)=(D_uv)^\perp$，其中 $D$ 是欧氏联络；切向投影是诱导的 Levi-Civita 联络（由度量相容与无挠性）。对法向量 $z$ 定义对称的切向形算子 $S_z$，使

$$
\langle S_z u,v\rangle=\langle \mathrm{II}(u,v),z\rangle.
$$

它关于 $z$ 线性。局部取正交法标架 $\nu_1,\ldots,\nu_k$，法位移 $\sum_a z_a\nu_a(p)$ 直接记作 $z$。法圆盘束映射为

$$
E(p,z)=p+z,\qquad \lvert z\rvert<\varepsilon.
$$

零截面的微分为切与法空间的直和同构。与[闭曲线的法圆盘](35_curve_normal_disks_and_exact_tube_centroids.md)同理，零截面紧性及局部逆函数定理保证在一致小半径内微分可逆。若任意小半径内仍非单射，可选两列不同法束点，其法向长度趋零且像相同；紧性与嵌入性给出共同底点极限，从而违反该零截面点的局部单射性。因此存在统一小的 $\varepsilon>0$，法束映射为到其像的微分同胚。每个距 $N$ 小于 $\varepsilon$ 的点由紧性存在最近点，对平方距离作切向一阶变分知位移为法向；反之，法束映射之像中的每点的最近点亦给出该小半径内的法束表示，故由单射性知最近点恰是底点，且距离等于法向长度。由 $S_z$ 在法向量上的线性性及紧性，可进一步缩小半径使 $\|S_z\|<1$，保证 $\det(I-S_z)>0$。

计算沿切向量 $u$ 的微分时，由 $\langle D_u\nu_a,v\rangle=-\langle\nu_a,D_uv\rangle=-\langle S_{\nu_a}u,v\rangle$ 知法向基的导数具有切向分量 $-S_{\nu_a}u$，其余分量位于法空间；关于各法坐标的偏导数为 $\nu_a$。故在计算行列式时可从切列中消去法向分量，体积密度由下列行列式确定

$$
\boxed{J(p,z)=\det(I_m-S_z).}
\tag{37.1}
$$

在局部标架的交叠区域，法坐标的正交变换保持圆盘测度，且 $S_z$ 由实际法向量定义，与标架的选取无关。因此可以作全局的逐纤维积分，无须选取全局法标架。可借助底流形的光滑单位分解将各局部换元积分粘合。全程使用诱导体积密度，因而无须定向。

## 37.2 对称球积分去掉奇次项

记 $\omega_k$ 为 $k$ 维单位球体积。对切向对称算子 $T$ 定义 $\sigma_j(T)$ 为其特征值的第 $j$ 个基本对称多项式。在 (37.1) 中展开：

$$
\det(I_m-S_z)
=\sum_{j=0}^m(-1)^j\sigma_j(S_z).
$$

每一项为法坐标的 $j$ 次齐次多项式，且 $\sigma_0=1$；由对称性，各奇次项在法圆盘上的积分为零。故管体积为有限多项式，其可能的幂次为 $\varepsilon^k,\varepsilon^{k+2},\ldots,\varepsilon^{k+2\lfloor m/2\rfloor}$。

为求第一份曲率改正，记 $S_a=S_{\nu_a}$。由

$$
\sigma_2(S_z)=\frac12\big((\operatorname{tr}S_z)^2-\operatorname{tr}(S_z^2)\big),
$$

其中 $S_z=\sum_a z_aS_a$。对 $m=1$ 约定 $\sigma_2=0$，上述迹恒等式仍给零。展开二次型，混合矩由坐标反射为零，各对角矩相等且总和为 $\int_{|z|<\varepsilon}|z|^2\,dz=k\omega_k\varepsilon^{k+2}/(k+2)$，得到

$$
\int_{\lvert z\rvert<\varepsilon}z_a z_b\,dz
=\frac{\omega_k\,\varepsilon^{k+2}}{k+2}\,\delta_{ab},
$$

得到

$$
\int_{\lvert z\rvert<\varepsilon}\sigma_2(S_z)\,dz
=\frac{\omega_k\,\varepsilon^{k+2}}{2(k+2)}
\sum_{a=1}^k\left((\operatorname{tr}S_a)^2-\operatorname{tr}(S_a^2)\right).
\tag{37.2}
$$

该计算仅利用法圆盘的混合二次矩为零，并不要求各形算子 $S_a$ 可同时对角化。

## 37.3 Gauss 方程把法方向之和变成内在标量

在 $p$ 处取切向正交单位基 $e_1,\ldots,e_m$。由环境导数的切法分解 $D_XY=\nabla_XY+\mathrm{II}(X,Y)$、$(D_X\xi)^\top=-S_\xi X$ 及欧氏环境曲率为零，比较曲率切向分量得 $R^N(X,Y)Z=S_{\mathrm{II}(Y,Z)}X-S_{\mathrm{II}(X,Z)}Y$。因而对于 $i\ne j$，Gauss 方程给

$$
K(e_i,e_j)=
\langle \mathrm{II}(e_i,e_i),\mathrm{II}(e_j,e_j)\rangle
-\langle\mathrm{II}(e_i,e_j),\mathrm{II}(e_i,e_j)\rangle.
$$

将右式对所有 $i\ne j$ 的有序指标求和，即得标量曲率；求和时可补入 $i=j$ 的右侧零项（不将重合方向视为截面）。由 $\mathrm{II}$ 在各法基方向的分量和 $S_a$ 的自伴性得

$$
\mathrm{Scal}
=2\sum_{i<j}K(e_i,e_j)
=\sum_{a=1}^k\left((\operatorname{tr}S_a)^2-\operatorname{tr}(S_a^2)\right).
$$

因此各法方向二次曲率项之和恰为子流形的内在标量曲率。对 (37.2) 积分，得到

$$
\boxed{\operatorname{Vol}(\operatorname{Tube}_\varepsilon N)
=\omega_k\varepsilon^k\operatorname{Vol}_m(N)
+\frac{\omega_k\varepsilon^{k+2}}{2(k+2)}
\int_N\mathrm{Scal}\,dV_N
+O(\varepsilon^{k+4}).}
\tag{37.3}
$$

余项来自次数至少为四的偶次项。由子流形的紧性，相关系数在局部正交单位标架中具有一致界，通过逐纤维变量伸缩得到所述估计：令 $z=\varepsilon w$，每个 $j$ 次齐次项的积分为 $\varepsilon^{k+j}$ 乘以单位球上的有界积分；对于固定 $0<\varepsilon\le1$，所有 $j\ge4$ 的偶次项之和由常数倍 $\varepsilon^{k+4}$ 控制。若 $m\le3$，行列式展开不含四次及更高偶次项，因此 (37.3) 去掉余项后即为精确等式；当 $m=1$ 时，$\mathrm{Scal}=0$，退化为闭曲线的管体积公式。

当 $m=2$ 时 $\mathrm{Scal}=2K$，Gauss–Bonnet 给出

$$
\operatorname{Vol}(\operatorname{Tube}_\varepsilon N)
=\omega_k\varepsilon^k A_N+
\frac{2\pi\omega_k\varepsilon^{k+2}}{k+2}\chi(N).
\tag{37.4}
$$

这里未假设定向。若某个连通分支非定向，对其定向二重覆盖赋拉回度量，则曲率积分乘二（局部等距二重覆盖）且 Euler 示性数乘二（任一有限三角剖分提升后每维单形数均乘二）。由覆盖上的 Gauss–Bonnet 除以二即得该分支的公式，再对各连通分支求和。

例如亏格为一的定向曲面，无论其余维为何，在法向单射半径内，其管体积均精确等于原曲面面积与法球体积的乘积。对于本征维数至少为四的子流形，则一般不能忽略高阶曲率项。

## 37.4 一个余维二、四次项确实存在的模型

考虑 $N=S^2(R_1)\times S^2(R_2)$ 嵌入 $\mathbb R^3\times\mathbb R^3$，取两因子的外径向法向作为法标架。它的两个形算子分别在各自二维切块为 $-I_2/R_1$、$-I_2/R_2$，在另一切块为零。因此

$$
J(p,z)=\left(1+\frac{z_1}{R_1}\right)^2
\left(1+\frac{z_2}{R_2}\right)^2.
$$

对圆盘 $z_1^2+z_2^2<\varepsilon^2$ 作积分。除了常数项、两个平方项，唯一剩余的是 $z_1^2z_2^2/(R_1^2R_2^2)$。极坐标中

$$
\int_{\lvert z\rvert<\varepsilon}z_1^2z_2^2\,dz
=\left(\int_0^\varepsilon r^5\,dr\right)
\left(\int_0^{2\pi}\cos^2\theta\sin^2\theta\,d\theta\right)
=\frac{\pi\varepsilon^6}{24}.
$$

故在 $0<\varepsilon<\min(R_1,R_2)$ 时可使用该法管公式：对环境点 $(x_1,x_2)$，其至乘积的距离平方为 $(|x_1|-R_1)^2+(|x_2|-R_2)^2$，距乘积小于 $\varepsilon$ 时各 $x_i\ne0$，最近点唯一且为 $(R_1x_1/|x_1|,R_2x_2/|x_2|)$，法坐标为各有号径向差。于是，记 $A_4=16\pi^2R_1^2R_2^2$，有

$$
\operatorname{Vol}(\operatorname{Tube}_\varepsilon N)
=\pi\varepsilon^2 A_4+
\frac{\pi\varepsilon^4 A_4}{4}(R_1^{-2}+R_2^{-2})
+\frac{\pi\varepsilon^6 A_4}{24R_1^2R_2^2}.
$$

乘积度量的标量曲率为 $2R_1^{-2}+2R_2^{-2}$，与 (37.3) 的第一个曲率修正项一致；最后一项给出四维子流形中确实可能出现的高阶项。本章不推导一般高阶系数的内在表达式，不能由此一例推断各高阶项均为标量曲率的幂。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 设闭曲线位于 $\mathbb R^4$，长度为 $\ell$。写出精确管体积，并用 $m=1$ 的 Jacobian 奇性说明其无曲率修正。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 考虑曲面 $S^1(R_1)\times S^1(R_2)\subset\mathbb R^4$。从两个法形算子的乘积 Jacobian 直接计算小管体积，并与 (37.4) 核对。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 半径 $R$ 的二球面嵌入 $\mathbb R^5$ 的一个三维线性子空间中。求半径 $\varepsilon<R$ 的小管体积。再对其局部 $J$ 逐法球积分核对 $\chi=2$ 的公式。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 将 37.4 的模型改为 $S^2(R)\times S^1(r)\subset\mathbb R^5$。由法体积因子的多项式求精确管体积，说明其中为什么不会出现 $r^{-2}$ 曲率系数。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 在第 37.4 节中令两半径均为 $R$，求四维子流形管体积的完整表达（按 $\pi^3$ 与 $\varepsilon$、$R$ 的幂整理）。考察整个嵌入按比例 $\lambda>0$ 缩放时各项是否具有正确的环境六维体积缩放律。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
