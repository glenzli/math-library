# 第九章　Lagrange 子流形附近为什么是余切丛

相平面上的圆是一条 Lagrange 子流形。绕圆一周，可以用角度标记圆上的点；稍微偏离圆时，还差一个横向坐标。若直接用半径作横向坐标，面积形式会多出一个半径因子，所以这不是普通的余切坐标。能不能对整个圆周同时调整这个横向坐标，而不只在几个互不相连的小片里调整？这里要用 Lagrange 条件认出法方向，再用相对 Moser 方法把余切丛的模型校准到一整个邻域。

## 9.1 法方向可当成沿子流形的协向量

设 $(M,\omega)$ 是 $2n$ 维光滑无边界辛流形，$L\subset M$ 是紧的、无边界的嵌入 Lagrange 子流形。在 $L$ 上的每一点，$TL$ 为半维且 $\omega|_{TL\times TL}=0$。效仿第五章，记 $T^*L$ 上的典范一形式为 $\theta_L$，辛形式为 $\omega_{\rm can}=-d\theta_L$。

**引理 9.1（Lagrange 补丛）。** 沿 $L$ 有光滑向量丛同构
$$
J:T^*L\longrightarrow E,\qquad
E\subset TM|_L,\quad TM|_L=TL\oplus E,
$$
其中每个 $E_x$ 为 Lagrange 子空间，且对 $u\in T_xL,\ \eta\in T_x^*L$，
$$
\omega_x(u,J\eta)=\eta(u).
\tag{9.1}
$$

**证明。** 用辅助黎曼度量先取任意光滑补丛 $E_0$，例如 $TL$ 的正交补。辛正交 $(T_xL)^{\perp_\omega}$ 的维数是 $n$（同命题 1.6 的秩计算），并包含 $T_xL$，所以二者相同。于是 $E_{0,x}\to T_x^*L,\ v\mapsto (u\mapsto\omega_x(u,v))$ 是线性同构。记其逆为 $\eta\mapsto v_\eta$；局部矩阵求逆说明它光滑。对同一底点的两个协向量定义 $B(\eta,\zeta)=\omega(v_\eta,v_\zeta)$，再唯一地定义 $A\eta\in TL$ 使
$$
\zeta(A\eta)=-\tfrac12 B(\eta,\zeta)\qquad(\zeta\in T_x^*L).
$$
令 $J\eta=v_\eta+A\eta$。加上切向项不改变式 (9.1)，也不改变横截于 $TL$ 的性质。因为
$$
\omega(J\eta,J\zeta)=B(\eta,\zeta)+\zeta(A\eta)-\eta(A\zeta)=0,
$$
其像就是所需的 Lagrange 补丛。这里用 $E$ 而不是一般法丛的正交补，是因为一般正交补未必为 Lagrange。

## 9.2 相对 Moser 变换固定零截面

**定理 9.2（Weinstein 的 Lagrange 邻域定理，紧情形）。** 在上述假设下，存在 $T^*L$ 的零截面邻域 $U$、$M$ 中 $L$ 的邻域 $V$，以及辛微分同胚 $\chi:U\to V$，满足 $\chi(x,0)=x$。

**证明。** 先用引理 9.1 和一个辅助黎曼度量，定义
$$
\Psi(x,\eta)=\exp_x(J\eta)
$$
在零截面的小邻域上。零截面上的切空间有自然分解 $T_{(x,0)}(T^*L)=T_xL\oplus T_x^*L$，$\Psi$ 在这里的微分为 $(u,\eta)\mapsto u+J\eta$，故局部可逆。固定一个丛度量。由紧性，可以选统一半径，使小圆盘丛上 $\Psi$ 处处有定义且为局部微分同胚。它在某个更小的圆盘丛上还单射：否则存在趋于零长度的两列丛向量 $(x_j,\eta_j)\ne(y_j,\zeta_j)$ 有同一像。取子列使 $x_j\to x,y_j\to y$；像的极限分别为 $x,y$，故 $x=y$。于是两列最终落在同一个局部单射邻域中，矛盾。缩小以后，$\Psi$ 是到其开像的微分同胚。

令 $\omega_0=\omega_{\rm can}$、$\omega_1=\Psi^*\omega$。在零截面任一点，对 $(u,\eta),(v,\zeta)$，由 $TL$ 与 $E$ 都是 Lagrange 以及式 (9.1)，有
$$
\omega_1((u,\eta),(v,\zeta))
 =\zeta(u)-\eta(v)
 =\omega_0((u,\eta),(v,\zeta)).
\tag{9.2}
$$
这里是**整个环境切空间上**的等式，不只是两形式拉回到 $L$ 都为零。令 $\Delta=\omega_1-\omega_0$。对 $t\in[0,1]$，$\omega_t=\omega_0+t\Delta$ 闭，且在零截面上由式 (9.2) 非退化。由 $[0,1]\times L$ 的紧性与非退化的开性，可另缩圆盘丛，使所有 $\omega_t$ 都非退化。

构造一个在零截面消失的原始一形式。在这个圆盘丛内令 $\rho_s(x,\eta)=(x,s\eta)$，$0\le s\le1$。对丛中一点 $z$ 及切向量 $\xi$，定义
$$
\beta_z(\xi)=\int_0^1
  \Delta_{\rho_s(z)}\bigl(\partial_s\rho_s(z),D_z\rho_s\,\xi\bigr)\,ds .
\tag{9.3}
$$
被积函数在包括 $s=0$ 的整个区间光滑。为验证 $d\beta=\Delta$，将 $(s,z)\mapsto\rho_s(z)$ 的拉回写作 $ds\wedge\beta_s+\gamma_s$，其中 $\beta_s$ 是被积的一形式，$\gamma_s=\rho_s^*\Delta$。$d\Delta=0$ 使含 $ds$ 项满足 $\partial_s\gamma_s=d\beta_s$。积分给 $d\beta=\rho_1^*\Delta-\rho_0^*\Delta=\Delta$。在零截面上，$\partial_s\rho_s(z)=0$，故 $\beta$ 在那里作为环境协向量也为零。

取含时向量场 $Y_t$ 满足 $\iota_{Y_t}\omega_t=-\beta$。它在零截面上为零。为保证流走到 $t=1$，可先把 $Y_t$ 乘以一个丛上的光滑截断函数，它在半径更小的圆盘丛上等于 $1$，支集紧含于原圆盘丛，再延为全空间上的零。由有统一紧支集，流存在于 $[0,1]$：离开支集即停止移动，留在支集内可用紧性延拓。零截面上的轨线始终不动。流在 $[0,1]$ 上对初值连续，且 $L$ 紧，故对一个足够小的统一半径，所有起始于该小圆盘的轨线都在截断函数为 $1$ 的区域内：否则可取初始点趋于零截面一点而逃离该区域，再取逃离时间的收敛子列，违背连续性。

记这样限制后的流为 $\Phi_t$。沿这些轨线可用未截断的方程，因此由 Cartan 公式，
$$
\frac{d}{dt}\Phi_t^*\omega_t
 =\Phi_t^*(\Delta+d\,\iota_{Y_t}\omega_t)=0 .
$$
所以 $\Phi_1^*\omega_1=\omega_0$。取 $\chi=\Psi\circ\Phi_1$ 于足够小的零截面邻域，所求等式成立，且两步都保持零截面上的点不动。其像是包含 $L$ 的开邻域。

## 9.3 在邻域内，改变一形式就是改变子流形

在定理 9.2 的余切模型内，若一形式 $\alpha$ 的图像落在 $U$，它的图像是一个光滑嵌入。由典范形式定义 $s_\alpha^*\theta_L=\alpha$，所以
$$
s_\alpha^*\omega_{\rm can}=-d\alpha.
\tag{9.4}
$$
因此图像是 Lagrange 的，当且仅当 $\alpha$ 闭。

**推论 9.3（小变形的截面描述）。** 若 $i_t:L\to M$ 是一族光滑嵌入，$i_0$ 为包含映射，且 $i_t(L)$ 均为 Lagrange 子流形，则对充分小的 $t$，在 $\chi^{-1}$ 中它们恰为一族闭一形式的图像。

**证明。** $L$ 紧且 $V$ 开，故在 $t$ 足够小时 $i_t(L)\subset V$。设 $g_t=\operatorname{pr}_L\circ\chi^{-1}\circ i_t:L\to L$，有 $g_0=\mathrm{id}$。由紧性和导数连续，$g_t$ 在足够小时处处局部可逆。若有 $t_j\to0$ 时 $g_{t_j}(x_j)=g_{t_j}(y_j)$ 而 $x_j\ne y_j$，取子列后由 $g_0=\mathrm{id}$ 知两列趋于同一点。映射 $(t,x)\mapsto(t,g_t(x))$ 在该点局部可逆，矛盾。故 $g_t$ 单射，其像因局部可逆而开，因紧致而闭。又对任意 $x\in L$，$s\mapsto g_s(x)$ 从 $x$ 出发留在同一个连通分支，因此每个分支都有像点。故 $g_t$ 也是满射。把 $\chi^{-1}\circ i_t$ 与 $g_t^{-1}$ 复合，即得一个截面；式 (9.4) 保证它闭。

**命题 9.4（闭性与哈密顿运动之间还有一个条件）。** 设 $\alpha$ 为 $L$ 上的光滑闭一形式，并设全部 $\Gamma_{t\alpha}$ 在 $U$ 内，$0\le t\le1$。在这个邻域中，图像族 $\Gamma_{t\alpha}$ 可以由从恒等开始的一族哈密顿流携带零截面得到，当且仅当 $\alpha$ 正合。这里沿用 $\iota_{X_H}\omega_{\rm can}=dH$。

**证明。** 若 $\alpha=df$，在所有图像附近令 $H=-f\circ\operatorname{pr}_L$。则其哈密顿向量场是竖直平移的速度 $(0,df)$。全部图像的并是 $U$ 内的紧集，可先取截断使 $H$ 在其邻域内保持上述形式，且紧支于 $U$；所产生的流仍沿着这些图像走。由 $\chi$ 也可把它送回 $M$ 的 $V$，并延零。

反之，设一个含时哈密顿流把零截面送到所给图像族。对图像参数化 $s_t(x)=(x,t\alpha_x)$，实际流的速度与 $\partial_t s_t$ 之差切于当时的图像：这是因为实际参数化与 $s_t$ 只差一个随 $t$ 变化的底点重参数化（投影到 $L$ 即给出该重参数化）。图像是 Lagrange 的，差向量与图像切向量的辛配对为零。所以对任意 $u\in T_xL$，
$$
-\alpha_x(u)=\omega_{\rm can}(\partial_t s_t, D_xs_t\,u)
 = dH_t(D_xs_t\,u)=d(H_t\circ s_t)_x(u).
$$
故 $\alpha$ 正合。区分的是**整条给定图像路径**是否由哈密顿流实现，不是两个图像仅凭形状是否相近。

**例题 9.5（圆周上的周期阻碍）。** $T^*S^1$ 用周期角度 $\vartheta$ 和对应协向系数 $p$。$d\vartheta$ 是全局闭一形式，但并非某个全局实值角度函数的微分，因为它在一圈上的积分是 $2\pi$。问 $p=ta$ 能否由哈密顿流从零截面得到？

**解。** $p=ta$ 是一族 Lagrange 图像；若 $a\ne0$，它不能按这条图像路径由哈密顿流产生。与此相对，$p=-t\sin\vartheta$ 沿的是 $d(\cos\vartheta)$，可在图区内由 $H=-\cos\vartheta$ 实现。

关于 Lagrange 邻域定理，可对照 Alan Weinstein 的原始论文 [Symplectic manifolds and their Lagrangian submanifolds](https://doi.org/10.1016/0001-8708(71)90020-X) 与 Ana Cannas da Silva 的 [Lectures on Symplectic Geometry](https://people.math.ethz.ch/~acannas/Papers/lsg.pdf) 中的相对 Moser 与邻域定理两节。本节保留紧性假设，用它明确统一邻域和流的存在区间。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在标准辛向量空间 $\mathbb R^n_q\times(\mathbb R^n)^*_p$ 中，取 $L=\{p=0\}$ 和补空间 $E_0=\{(A\eta,\eta)\}$。计算引理 9.1 所构造的补空间，并说明原补空间何时已经是 Lagrange。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 在 $T^*S^1$ 的零截面邻域上，设 $\Delta=f(\vartheta,p)\,d\vartheta\wedge dp$，其中 $f(\vartheta,0)=0$。直接算式 (9.3) 的 $\beta$，再取外微分核对符号，并说明其系数对 $p$ 至少二阶消失。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对标准辛平面中的单位圆，设极坐标为 $(r,\vartheta)$。找一个只依赖 $r$ 的余切坐标 $p(r)$，使单位圆为 $p=0$ 且 $dx\wedge dy=d\vartheta\wedge dp$；给出显式的邻域微分同胚以及 $p=a$ 对应的圆半径。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 证明 $df,dg$ 的图像相交于 $f-g$ 的临界点上方；相交在该点横截，当且仅当 $f-g$ 的 Hessian 非退化。以 $T^*S^1$ 中 $f(\vartheta)=\cos\vartheta,\ g=0$ 为例求交点。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 在二环面 $L=S^1\times S^1$ 上令 $\alpha=a_1d\vartheta_1+a_2d\vartheta_2+df$，两角周期均为 $2\pi$。证明其图像族 $t\alpha$ 都是 Lagrange，并判断它何时可以由哈密顿流沿给定路径实现；在可行情形写出一个哈密顿量。

</div>
