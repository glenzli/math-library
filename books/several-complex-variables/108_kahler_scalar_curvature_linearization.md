# 第一百零八章　Kähler 标量曲率的线性化与椭圆性

常标量曲率 Kähler 方程对势是四阶非线性方程。要研究某个已知度量附近的微小扰动，第一步是精确算出方程的一阶线性化。体积的变化由复 Laplace 算子给出，Ricci 形式再从体积取两次混合导数；而标量曲率还要把 Ricci 张量与变化中的度量逆矩阵收缩。组合起来会出现一个四阶椭圆主部和一个取决于 Ricci 张量的二阶项。本章先在一般势处推导，再解释非正 Einstein 常数下线性化的核为何只有常数。

## 108.1　体积形式与 Ricci 形式的微分

继续在第一百零四章的紧连通 Kähler 流形上工作，记 $\omega_\varphi=(i/2\pi)\sum g_{j\bar k}dz_j\wedge d\bar z_k$。取 $G=(g_{j\bar k})$ 为局部 Hermitian 系数矩阵，$H_h=(\partial_j\partial_{\bar k}h)$ 为实光滑函数 $h$ 的混合导数矩阵。记
$$
     \Delta_\varphi h=\operatorname{tr}(G^{-1}H_h).
\tag{108.1}
$$
它等于 $n\mathcal D h\wedge\omega_\varphi^{n-1}/\omega_\varphi^n$，可在任一点令 $G=I$ 计算迹来验证。这个定义的 Laplace 算子在函数最大点非正，在最小点非负。

对光滑势路径 $\varphi+th$，在 $t=0$ 处用行列式微分恒等式，
$$
        \delta_h\log\frac{\omega_\varphi^n}{\omega^n}
                          =\operatorname{tr}(G^{-1}H_h)
                          =\Delta_\varphi h.
\tag{108.2}
$$
因为顶部体积形式与 $\det G$ 成正比，固定参考体积不影响微分。等价地，
$$
                       \delta_h\omega_\varphi^n
                                   =(\Delta_\varphi h)\omega_\varphi^n .
$$
对 $\rho_\varphi=-\mathcal D\log\det G$ 取导，得到
$$
                        \delta_h\rho_\varphi
                                   =-\mathcal D(\Delta_\varphi h).
\tag{108.3}
$$
即 Ricci 形式的变化是一个四阶算子产生的精确形式。这与它的 de Rham 类在势变化中保持不变吻合。

## 108.2　标量曲率微分的两项

在相同归一化下写 $\rho_\varphi=(i/2\pi)\sum R_{j\bar k}dz_j\wedge d\bar z_k$，令 $R=(R_{j\bar k})$，则 $S_\varphi=\operatorname{tr}(G^{-1}R)$。为简记二阶项，定义两个实 $(1,1)$ 形式系数矩阵 $R,H$ 的度量收缩为 $\langle R,H\rangle_G=\operatorname{tr}(G^{-1}RG^{-1}H)$。由共同的坐标变换规则与迹的循环性，该量与所选坐标无关。

微分逆矩阵恒等式 $G^{-1}G=I$ 得 $\delta_h G^{-1}=-G^{-1}H_hG^{-1}$。再利用 (108.3) 的 Ricci 变化，就有
$$
 \begin{aligned}
       \delta_h S_\varphi
        &= \operatorname{tr}\big((\delta_h G^{-1})R+
                                             G^{-1}\delta_h R\big)\\
        &=-\operatorname{tr}(G^{-1}H_hG^{-1}R)
                              -\operatorname{tr}\big(G^{-1}H_{\Delta_\varphi h}\big)\\
        &=-\Delta_\varphi^2 h-\langle R,H_h\rangle_G .
 \end{aligned}
\tag{108.4}
$$
第一部分 $\Delta_\varphi^2$ 表示两次连续作用的复 Laplace 算子，包含了度量系数的空间变化。第二部分不是由对数体积的二阶导直接产生，而是由标量曲率中的逆矩阵变化产生。若仅将 Ricci 形式的线性化取迹而忘记该项，会得到错误的标量曲率算子。

主部为 $-\Delta_\varphi^2$，所以 (108.4) 是四阶椭圆线性算子。具体地，在一点选择复线性坐标把 $G$ 标为 $I$，则 $\Delta_\varphi$ 的二阶主部为 $\frac14\Delta_{\mathbb R^{2n}}$；在符号约定 $\partial_{x_j}\mapsto i\xi_j$ 下，四阶主符号为 $-|\xi|^4/16$，对任何非零实余切向量都非零。低阶曲率项不影响椭圆性。

对总标量曲率积分微分，因 (107.2) 的积分固定，有
$$
      0=\int_X(\delta_h S_\varphi)\omega_\varphi^n
                      +\int_X S_\varphi(\Delta_\varphi h)\omega_\varphi^n .
\tag{108.5}
$$
这给出线性化的一个全局一致性检查，必须同时对积分中的标量曲率和体积两方面求导。

## 108.3　Einstein 情形的核

若当前度量满足 $\rho_\varphi=\lambda\omega_\varphi$，则 $R=\lambda G$，所以 $\langle R,H_h\rangle_G=\lambda\Delta_\varphi h$。此时线性化为
$$
                        L_\varphi h
                              =-\Delta_\varphi^2h-\lambda\Delta_\varphi h.
\tag{108.6}
$$
在紧无边界的 $X$ 上，由空间分部积分获得
$$
 \begin{aligned}
 \int_X h\,\Delta_\varphi h\,\omega_\varphi^n
                           &=-\int_X|\partial h|_{g_\varphi}^2\omega_\varphi^n,\\
 \int_X h\,\Delta_\varphi^2 h\,\omega_\varphi^n
                           &=\int_X(\Delta_\varphi h)^2\omega_\varphi^n .
 \end{aligned}
$$
第一式由 $n\int h\mathcal D h\wedge\omega_\varphi^{n-1}$ 和 (106.3) 得；第二式来自 $\Delta_\varphi$ 对此体积的自伴性，对任意两个光滑实函数，类似两次分部积分都成立。所以
$$
       \int_X h L_\varphi h\,\omega_\varphi^n
               =-\int_X(\Delta_\varphi h)^2\omega_\varphi^n
                         +\lambda\int_X|\partial h|_{g_\varphi}^2\omega_\varphi^n.
\tag{108.7}
$$
当 $\lambda\le0$ 时，若 $L_\varphi h=0$，(108.7) 的非正项和为零，必有 $\Delta_\varphi h=0$。再用第一式给 $\partial h=0$，由于 $h$ 实且流形连通，故 $h$ 常数。反之常数显然在核中。于是非正 Einstein 常数下标量曲率在正势方向的线性化，除去加常数自由度后有平凡核。对于 $\lambda>0$，两项在 (108.7) 中可能抵消，所以这条证明不能推出同样结论。

## 习题

<div data-mb-exercise="ch108-ex01">

**练习 108.1。** 在复维 $n=1$ 的局部坐标中，记度量系数为 $g$, Ricci 系数为 $R=-\partial_z\partial_{\bar z}\log g$。直接微分 $S=R/g$，核对 (108.4) 的两个项。

</div>

<div data-mb-exercise="ch108-ex02">

**练习 108.2。** 证明 $\int_X\Delta_\varphi h\,\omega_\varphi^n=0$，并由此核对 (108.2) 与固定类总质量不变的一致性。

</div>

<div data-mb-exercise="ch108-ex03">

**练习 108.3。** 在 Ricci 平坦情形，证明标量曲率的光滑线性化在实势上的二次型非正，且等号恰在常数势时成立。

</div>

<div data-mb-exercise="ch108-ex04">

**练习 108.4。** 在 $\mathbb P^1$ 的仿射图中取 $t=|z|^2$、Fubini–Study 系数 $g=(1+t)^{-2}$。计算 Ricci 的 Einstein 常数，并证明全局实函数 $h=(t-1)/(t+1)$ 满足 $\Delta h=-2h$，从而属于 (108.6) 的核。说明它非常数。

</div>

<div data-mb-exercise="ch108-ex05">

**练习 108.5。** 证明若 $h$ 是实 Laplace 特征函数、$\Delta_\varphi h=-\mu h$，$\mu>0$，则在 Kähler–Einstein 背景下 $L_\varphi h=\mu(\lambda-\mu)h$。由此说明正 Einstein 常数时何种特征值可能贡献非平凡核。

</div>

[本章习题解答](SOLUTIONS.md#第一百零八章)
