# 第五十章　共形缩放保持光锥，为什么却会改变仿射参数和曲率

前几章的 de Sitter、FLRW 时空都能在某些坐标域中写成一个度量乘正函数平方。这样的缩放在每点保留了零方向，但固有时、测地线参数和曲率不一定保持。我们从 Levi–Civita 联络的差张量开始，严格求出零测地线的重新参数化、Ricci 张量及标量曲率的变换。这样便能区别保持因果结构的几何信息与依赖度量绝对尺度的几何信息。

## 50.1 共形联络的差

设 $M$ 是维数 $d\ge2$ 的光滑 Lorentz 流形，号型为 $(-,+,\ldots,+)$，$g$ 是光滑度量，$u$ 是实光滑函数。定义新的度量 $\tilde g=e^{2u}g$。由于比例因子严格正，任意非零切向量的类时、类空、零三类不变；如使用同一时间定向，未来因果切向也不变。记 $\nabla,\tilde\nabla$ 为对应 Levi–Civita 联络，$\nabla u$ 在下文作为梯度向量时满足 $g(\nabla u,X)=du(X)$。

**命题 50.1（联络差）。** 对任意光滑向量场 $X,Y$，
$$
 \tilde\nabla_XY=\nabla_XY+du(X)Y+du(Y)X-g(X,Y)\nabla u.
 \tag{50.1}
$$

**证明。** 定义右侧为 $D_XY$。新增项关于 $X,Y$ 对称，故继承 $\nabla$ 的无挠性。再令差张量 $C(X,Y)=du(X)Y+du(Y)X-g(X,Y)\nabla u$，直接计算
$$
 g(C(X,Y),Z)+g(Y,C(X,Z))=2du(X)g(Y,Z).
$$
于是
$\tilde g(D_XY,Z)+\tilde g(Y,D_XZ)=e^{2u}(X[g(Y,Z)]+2du(X)g(Y,Z))=X[\tilde g(Y,Z)]$，
即 $D$ 与 $\tilde g$ 相容。由无挠、度量相容联络的唯一性，$D=\tilde\nabla$。证毕。

以坐标写差张量为
$$
 C^k{}_{ij}=\delta^k_i u_j+\delta^k_j u_i-g_{ij}u^k
 \tag{50.2}
$$
（$u_i=\partial_i u,u^k=g^{ki}u_i$）。这种写法在任意坐标成立，是下面计算曲率的起点。

## 50.2 保持零测地线的形状，不保持原仿射参数

**定理 50.2（零测地线的共形重参数化）。** 若 $\gamma(\lambda)$ 为 $g$ 的仿射零测地线，切向 $k=d\gamma/d\lambda$，则它的无参数轨迹也是 $\tilde g$ 的零测地线。新的仿射参数 $\tilde\lambda$ 可取使
$$
 \frac{d\tilde\lambda}{d\lambda}=e^{2u(\gamma(\lambda))}.
 \tag{50.3}
$$
更一般地可再乘任意固定正常数、加常数。

**证明。** 因 $g(k,k)=0,\nabla_kk=0$，由 (50.1) 有 $\tilde\nabla_kk=2du(k)k$。这不是原参数下的仿射测地线方程，但额外加速度纯沿切向。取 $\tilde k=e^{-2u}k$，通过 Leibniz 规则，
$$
 \tilde\nabla_{\tilde k}\tilde k
 =e^{-4u}(\tilde\nabla_k k-2du(k)k)=0.
$$
而 $\tilde k=d\gamma/d\tilde\lambda$ 正是 (50.3) 的新切向。因此同一轨迹可以重新赋予仿射参数，且仍为零向量方向。证毕。

不能从光锥相同直接推出仿射完备性相同：原参数趋于无限时，(50.3) 的积分可能有限。共形因子若沿全轨迹统一上下有正界，两个仿射长度的有限或无限性才在**该轨迹上**保持。

对一个单位类时 $g$-测地线切向 $U$，同样计算却给 $\tilde\nabla_U U=2du(U)U+\nabla u$。新固有时满足 $d\tilde\tau=e^u d\tau$，所以
$$
 \tilde\nabla_{e^{-u}U}(e^{-u}U)=
 e^{-2u}(\nabla u+du(U)U).
$$
右侧是 $\nabla u$ 在 $U^\perp$ 的分量，一般不为零。故共形缩放并不一般保持类时测地线的无参数轨迹。若 $\nabla u$ 沿该轨迹平行于 $U$，才在这种情形下保持。

## 50.3 Ricci 与标量曲率的变换

沿用第48章曲率号型
$\mathsf R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$，
$\operatorname{Ric}(Y,Z)=\operatorname{tr}[X\mapsto\mathsf R(X,Y)Z]$。记
$$
 \Box_g u=g^{ij}\nabla_i\nabla_j u,\qquad
 |du|_g^2=g^{ij}u_i u_j,
$$
第二个量对 Lorentz 度量不必非负。标量曲率为 $\operatorname{Scal}_g=g^{ij}\operatorname{Ric}_{ij}$。

**定理 50.3（共形 Ricci 与标量曲率）。** 按此号型，
$$
 \begin{aligned}
 \widetilde{\operatorname{Ric}}_{ij}
 &=\operatorname{Ric}_{ij}
   -(d-2)(\nabla_i\nabla_j u-u_i u_j)
   -g_{ij}\big(\Box_g u+(d-2)|du|_g^2\big),\\
 \operatorname{Scal}_{\tilde g}
 &=e^{-2u}\left[
     \operatorname{Scal}_g-2(d-1)\Box_g u
        -(d-1)(d-2)|du|_g^2\right].
 \end{aligned}
 \tag{50.4}
$$

**证明。** 将 $\tilde\nabla=\nabla+C$ 代入曲率的定义，线性导数项和二次项相减得到 Ricci 差的坐标公式
$$
 \widetilde{\operatorname{Ric}}_{ij}-\operatorname{Ric}_{ij}
 =\nabla_k C^k{}_{ij}-\nabla_j C^k{}_{ik}
    +C^k{}_{k\ell}C^\ell{}_{ij}
    -C^k{}_{j\ell}C^\ell{}_{ik}.
$$
对 (50.2) 逐项缩并：$C^k{}_{ik}=d u_i$，而两个导数项之差为
$-(d-2)\nabla_i\nabla_j u-g_{ij}\Box_gu$，因为 $\nabla g=0$ 且 Hessian 对称。记 $q=|du|_g^2$；二次项中第一项为 $d(2u_i u_j-g_{ij}q)$，第二项为 $(d+2)u_i u_j-2g_{ij}q$，它们相减得 $(d-2)(u_i u_j-g_{ij}q)$。相加得到第一式。最后用 $\tilde g^{ij}=e^{-2u}g^{ij}$ 缩并，Hessian 系数为 $-(d-2)-d=-2(d-1)$，平方梯度系数为 $(d-2)-d(d-2)=-(d-1)(d-2)$，即第二式。证毕。

**例题 50.4（共形时间下的平直空间切片）。** 设 $d=4$，$g_0=-d\eta^2+\sum_i(dx^i)^2$ 是平直度量，令 $\tilde g=a(\eta)^2g_0$，$a>0$。取 $u=\log a$，$|du|^2_{g_0}=-(u')^2,\ \Box_{g_0}u=-u''$，且 $g_0$ 标量曲率零。由 (50.4)，
$$
 \operatorname{Scal}_{\tilde g}
 =6a^{-2}(u''+(u')^2)=6a''/a^3 .
$$
只要 $a''\ne0$ 就已有非零标量曲率，尽管两度量的零方向完全相同。下一章将用这个关系研究共形变换下标量二阶算子的协变结构。

## 习题

<div data-mb-exercise="ch50-ex01">

**练习 50.1。** 若 $u$ 是常数 $u_0$，用 (50.1) 和 (50.4) 比较两度量的联络、Ricci 张量及标量曲率。类时固有时如何变化？

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2。** 设一条在 $g$ 下仿射参数为 $\lambda\in(0,\infty)$ 的零测地线，沿线的共形因子为 $\exp(u)=1/(1+\lambda)$。求 $\tilde g$ 下从 $\lambda=1$ 到 $\lambda=L$ 的仿射长度，并考察 $L\to\infty$ 的极限。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3。** 在二维 Lorentz 流形上把 $d=2$ 代入 (50.4)，求标量曲率变换。如果 $g$ 平直且 $\Box_g u=0$，可否只由该式推出新度量局部平直（使用二维曲率张量由标量曲率决定的事实）？

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4。** 在四维平直时空 $g_0$ 上令 $u=\kappa\eta$，$\kappa$ 常数。计算新度量的标量曲率与 $\widetilde{\operatorname{Ric}}_{00}$、$\widetilde{\operatorname{Ric}}_{ii}$（无求和）。核对标量曲率是否一致。

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5。** 对例题 50.4 的 $\tilde g$，取 $a(\eta)=\eta^p$（$\eta>0$，$p$ 实数）。求标量曲率，并讨论 $\eta\to+\infty$ 时零测地线的仿射长度何时无限（参考平直仿射参数选择 $\lambda=\eta$）。

</div>
