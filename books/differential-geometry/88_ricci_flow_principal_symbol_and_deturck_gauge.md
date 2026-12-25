# 第八十八章　为什么 Ricci 流看起来像热方程，却必须先处理坐标自由度

上两章已经用标量最大原理研究了给定的光滑 Ricci 流。然而，直接把度量的所有坐标分量当未知函数求解，比标量方程困难得多，因为不同坐标描述可能对应同一个几何对象。在最高阶导数中，坐标重新分配产生的变化恰好有退化方向。本章从第一变分的主符号把这些方向精确找出来，再通过一个由两套联络的差组成的向量场消除退化。

## 88.1 先确定何谓最高阶部分

令 $g$ 为 $n$ 维光滑流形上的正定度量，记 Ricci 流的右端为 $\mathscr P(g)=-2\operatorname{Ric}_g$，取任意对称协变二阶张量 $h$ 作为度量的微小变分。第四十六章给联络变分
$$
 C^k{}_{ij}=\tfrac12g^{k\ell}
       (\nabla_i h_{j\ell}+\nabla_j h_{i\ell}-\nabla_\ell h_{ij}),
 \qquad
 D\operatorname{Ric}_g(h)_{ij}
       =\nabla_k C^k{}_{ij}-\nabla_j C^k{}_{ik}.
$$
此处的 $C$ 是关于 $h$ 的一阶微分算子。代回后把协变导数顺序交换产生的曲率乘 $h$ 归入低阶项；也可在当前点的法坐标，把系数冻结并只保留 $h$ 的二阶普通导数。无论使用哪种方式，主部为
$$
 (D\mathscr P_g h)_{ij}
 \ \equiv\ \Delta h_{ij}
       +\nabla_i\nabla_j\operatorname{tr}_g h
       -\nabla_i(\nabla^k h_{kj})-\nabla_j(\nabla^k h_{ki}).
 \tag{88.1}
$$
这里 $\equiv$ 表示二阶主部相等，不是全张量等式。对于固定非零协向量 $\xi$，约定 Fourier 主符号以 $\partial_j\mapsto i\xi_j$ 替换最高阶普通导数。由 (88.1)，
$$
 \sigma_\xi(D\mathscr P_g)h_{ij}
    =-|\xi|_g^2 h_{ij}-\xi_i\xi_j\operatorname{tr}_gh
                     +\xi_i\xi^k h_{kj}+\xi_j\xi^k h_{ki}.
 \tag{88.2}
$$
对于普通热方程，主符号应为 $-|\xi|^2$ 乘未知量本身；这里的后三项可能消除这个负的主符号。

## 88.2 退化方向正好来自微分同胚

取任意协向量 $\eta$，令 $h_{ij}=\xi_i\eta_j+\xi_j\eta_i$。则 $\operatorname{tr}h=2\langle\xi,\eta\rangle$，$\xi^k h_{kj}=|\xi|^2\eta_j+\langle\xi,\eta\rangle\xi_j$。代入 (88.2) 得零。这样的退化张量不是偶然例子：向量场 $Y$ 生成的度量变分为
$$
 (\mathcal L_Yg)_{ij}=\nabla_iY_j+\nabla_jY_i,
$$
其主符号正是 $i(\xi_iY_j+\xi_jY_i)$。也就是说，最高阶的纯坐标运动不被 Ricci 流的主符号识别。

甚至可以精确描述整个核。选单位正交标架使 $\xi=|\xi| e^1$，把 (88.2) 除以 $|\xi|^2$，可见 $i,j>1$ 时输出为 $-h_{ij}$，$i=1,j>1$ 时输出为零，$i=j=1$ 时输出为 $-\sum_{a>1}h_{aa}$。故主符号核恰是 $h_{ab}=0$（$a,b>1$）的张量，即
$$
 \ker\sigma_\xi(D\mathscr P_g)
    =\{\xi\otimes\eta+\eta\otimes\xi:\eta\in T^*_xM\}.
 \tag{88.3}
$$
它有维数 $n$，这说明我们不能直接把 Ricci 流的度量方程当作每个分量独立的严格热方程。

更本质的原因是同时拉回度量与几何张量后方程形式不变。若 $\psi$ 是任意**不随时间变化**的微分同胚，则 $\psi^*g(t)$ 满足同样的 Ricci 流方程，因为 $\operatorname{Ric}_{\psi^*g}=\psi^*\operatorname{Ric}_g$。若 $\psi_t$ 随时间变化，拉回的导数还会出现 Lie 导数，所以不能把任意时间变化的重参数化都说成原方程的解。

## 88.3 选一套参考联络，把退化方向补上

取固定背景度量 $\bar g$，记两套 Levi-Civita 联络为 $\nabla^g$、$\bar\nabla$。其差 $D(X,Y)=\nabla^g_XY-\bar\nabla_XY$ 对两个输入都是张量性的，因为联络作用在函数上的额外导数项相消。故可全局定义向量场
$$
 W(g)^k=g^{ij}(\Gamma(g)^k_{ij}-\Gamma(\bar g)^k_{ij}).
 \tag{88.4}
$$
虽然单独的 Christoffel 系数并非张量，二者相减再缩并确是向量场。采用带正 Lie 项的 Ricci–DeTurck 方程
$$
 \partial_t\widetilde g=-2\operatorname{Ric}_{\widetilde g}
                                  +\mathcal L_{W(\widetilde g)}\widetilde g.
 \tag{88.5}
$$
计算其在 $g$ 处的线性化。对 (88.4) 求变分，逆度量的变分乘联络差不含 $h$ 的导数；联络的变分则含一阶项。故
$$
 DW_g(h)^k\equiv\nabla_i h^{ik}-\tfrac12\nabla^k\operatorname{tr}_g h.
$$
给 Lie 导数再求变分时，$\mathcal L_W h$ 只含 $h$ 的一阶导数，而 $\mathcal L_{DW(h)}g$ 给主要的二阶贡献：
$$
 D(\mathcal L_Wg)(h)_{ij}
 \equiv\nabla_i\nabla^k h_{kj}+\nabla_j\nabla^k h_{ki}
                          -\nabla_i\nabla_j\operatorname{tr}_g h .
$$
恰好把 (88.1) 中的后三项取消，只余 $\Delta h_{ij}$。因此修正方程对对称张量的主符号为
$$
 \boxed{\sigma_\xi(D(\mathscr P+\mathcal L_Wg))h=-|\xi|_g^2 h.}
 \tag{88.6}
$$
背景度量并未介入该主符号；它只给了一套固定的联络参考。

也可直接检查非线性坐标式。由 Christoffel 公式与曲率缩并，在给定坐标中
$$
 -2\operatorname{Ric}_{ij}
   \equiv g^{ab}(\partial_{ab}g_{ij}
                +\partial_{ij}g_{ab}-\partial_{ai}g_{jb}
                                    -\partial_{aj}g_{ib}).
$$
这里 $\equiv$ 表示被省下的项只含未知度量与其一阶导数，以及固定背景数据。再由
$$
 W_j=g^{ab}(\partial_a g_{bj}-\tfrac12\partial_jg_{ab})
                        -g_{jk}g^{ab}\Gamma(\bar g)^k_{ab}
$$
及 Lie 导数在坐标中的乘积公式，$\mathcal L_Wg$ 的二阶部分为
$g^{ab}(\partial_{ai}g_{bj}+\partial_{aj}g_{bi}-\partial_{ij}g_{ab})$。相加得到
$$
 \partial_t\widetilde g_{ij}
     =\widetilde g^{ab}\partial_{ab}\widetilde g_{ij}
          +\text{只含未知度量及其一阶导数的光滑低阶项（含固定背景数据）}.
 \tag{88.7}
$$
这才是各分量共享同一正定主矩阵的拟线性抛物系统。在正定度量与逆度量拥有统一界的局部时间和空间范围内，主部一致椭圆。这里建立的是最高阶结构，而不是拟线性系统短时间存在定理本身。

## 88.4 修正方程如何严格返回几何方程

设 $M$ 紧闭，给定光滑正定的 Ricci–DeTurck 解 $\widetilde g_t$，时间区间为 $[0,T)$。固定任意紧子区间，$W(\widetilde g_t)$ 是光滑时间依赖向量场，其负向流 $\psi_t$ 满足
$$
 \frac d{dt}\psi_t(x)=-W(\widetilde g_t)(\psi_t(x)),\qquad \psi_0=\mathrm{id}.
$$
常微分方程的光滑流理论及紧性给出这一微分同胚族。令 $g_t=\psi_t^*\widetilde g_t$。按照第四十四章的拉回导数关系，
$$
 \begin{aligned}
 \partial_tg_t
   &=\psi_t^*(\partial_t\widetilde g_t-\mathcal L_{W(\widetilde g_t)}
                                                    \widetilde g_t)\\
   &=-2\psi_t^*\operatorname{Ric}_{\widetilde g_t}
    =-2\operatorname{Ric}_{g_t}.
 \end{aligned}
 \tag{88.8}
$$
所以修正项恰由随时间移动的坐标吸收。这说明：一旦为正定度量的修正系统建立了适当的短时存在，便可以拉回得到原几何流的短时存在。若要进一步证明任意两个 Ricci 流给同一初值时相等，还需要将任意原流放入同一规范并证明相应的唯一性；仅靠单向拉回公式还不能完成那个论证。

## 习题

<div data-mb-exercise="ch88-ex01">

**练习 88.1。** 取点的正交标架令 $\xi=|\xi|e^1$。详细求 (88.2) 在各张量分量上的作用；证明主符号的像与核之直和为全部对称张量空间，并给出全部特征值及重数。

</div>

<div data-mb-exercise="ch88-ex02">

**练习 88.2。** 若 $h=f g$ 是共形方向的变分，计算 (88.1) 的二阶主部。特别解释二维时为何在共形方向上自然出现标量 Laplace，但高维全度量方程并不因此严格抛物。

</div>

<div data-mb-exercise="ch88-ex03">

**练习 88.3。** 对任意光滑时间依赖微分同胚 $\phi_t$，记生成向量场 $Y_t=(\partial_t\phi_t)\circ\phi_t^{-1}$。如果 $g_t$ 本身是 Ricci 流，计算 $\partial_t(\phi_t^*g_t)$，指出仍满足无修正 Ricci 流的充要条件。

</div>

<div data-mb-exercise="ch88-ex04">

**练习 88.4。** 为什么 (88.5) 的 Lie 项不能任意改成负号而仍具有 (88.6)？在给定非零 $\xi$ 的纯坐标方向 $h=\xi\otimes\eta+\eta\otimes\xi\ne0$ 上，计算改用负 Lie 项后的主符号特征值。

</div>

<div data-mb-exercise="ch88-ex05">

**练习 88.5。** 在周期坐标 $x_1,\ldots,x_n$ 的平坦环面上，取 $\bar g$ 为标准平坦度量，$\varphi(x_1)=x_1+\epsilon\sin x_1$（$0<\epsilon<1$），令
$$
 g=(\varphi'(x_1))^2 dx_1^2+\sum_{j=2}^n dx_j^2.
$$
证明 $g$ 为平坦度量、Ricci 流可取静止解；计算 (88.4) 的 $W$ 并验证修正方程右端在 $x_1=0$ 处并不为零。这说明坐标修正不是原度量逐分量保持不变的要求。

</div>

[查看本章题解](SOLUTIONS.md#第八十八章)
