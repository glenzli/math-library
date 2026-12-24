# 第五十二章　当通量不再正比于梯度，Dirichlet 问题怎样保持唯一

在线性扩散里，两组数据的解可以直接相减，差值仍满足同一种方程。若通量的强弱取决于梯度的大小，这个做法不再成立；但仍可比较两份解的通量差与梯度差是否同向。一个点态单调不等式就能接住这里的非线性：既能把变分极小点读成弱解，也能控制边界比较和数据扰动。值得注意的是，幂指数位于二的两侧时，同一个不等式给出的误差刻度不同。

## 52.1 通量差与梯度差的乘积

令 $1<p<\infty$，写
$$
                 A_p(\xi)=|\xi|^{p-2}\xi,\qquad A_p(0)=0 .
$$
它是凸函数 $\xi\mapsto|\xi|^p/p$ 的梯度。记 $\delta=\xi-\eta$、$S=|\xi|+|\eta|$。

**引理 52.1（两种单调性）。** 若 $\delta\ne0$，有
$$
 \begin{aligned}
 (A_p(\xi)-A_p(\eta))\cdot\delta
        &\ge c_p|\delta|^p,\qquad c_p=\frac{2^{2-p}}{p-1},&& p\ge2,\\
 (A_p(\xi)-A_p(\eta))\cdot\delta
        &\ge(p-1)S^{p-2}|\delta|^2,&&1<p<2 .
 \end{aligned}
 \tag{52.1}
$$
当 $\delta=0$，下界取零。尤其通量严格单调。

**证明。** 在 $z\ne0$，线性化 $DA_p(z)$ 的垂直和径向特征值分别为 $|z|^{p-2}$ 与 $(p-1)|z|^{p-2}$。沿 $z=\eta+t\delta$ 积分即可估计二次型；若线段过零，$|t-t_0|^{p-2}$ 仍局部可积，所以同一积分表示成立。对 $p<2$，$|z|\le S$ 且幂为负，因而最低特征值至少为 $(p-1)S^{p-2}$。对 $p\ge2$，将原点向线段所在直线作投影，得 $|\eta+t\delta|\ge|\delta|\,|t-t_0|$。在 $t_0=1/2$ 时 $\int_0^1 |t-t_0|^{p-2}\,dt$ 取到最小值 $2^{2-p}/(p-1)$（$p=2$ 时处处同值），由最低特征值下界即得第一式。$\square$

$p>2$ 时即使双方梯度都很小，也有一个只依赖差值的 $p$ 次下界。$p<2$ 时则是加权的二次下界，权重由双方梯度的总规模决定。

## 52.2 最小能量、弱方程与比较

令 $\Omega\subset\mathbb R^n$ 为有界开集，$w\in W^{1,p}(\Omega)$，以 $u-w\in W_0^{1,p}(\Omega)$ 表示 Dirichlet 条件，避免反复假定边界逐点光滑。令 $F$ 为 $W_0^{1,p}(\Omega)$ 的连续线性泛函，以梯度范数作其定义域范数。弱方程
$$
          \int_\Omega A_p(\nabla u)\cdot\nabla\varphi\,dx
                      =\langle F,\varphi\rangle\qquad(\varphi\in W_0^{1,p})
 \tag{52.2}
$$
写作 $-\Delta_p u=F$。

**定理 52.2（存在、唯一与序比较）。** 对每组上述数据，(52.2) 有唯一弱解。若 $u_1,u_2$ 解的右端满足 $\langle F_1-F_2,\varphi\rangle\le0$ 对非负 $\varphi\in W_0^{1,p}$ 成立，且 $(u_1-u_2)_+\in W_0^{1,p}$，则 $u_1\le u_2$ 几乎处处。

**证明。** 在 $v\in W_0^{1,p}$ 上最小化
$$
                  J(v)=\frac1p\int_\Omega|\nabla(w+v)|^p\,dx-\langle F,v\rangle .
$$
Poincaré 不等式使梯度范数与标准范数等价；由
$\|\nabla(w+v)\|_p\ge \|\nabla v\|_p-\|\nabla w\|_p$ 和 $p>1$，得到强制性。极小序列有界，在自反空间中取弱收敛子列；梯度 $L^p$ 范数的弱下半连续性与线性项的弱连续性给极小点。沿 $v+t\varphi$ 微分，积分导数由
$C_p(|\nabla(w+v)|+|\nabla\varphi|)^{p-1}|\nabla\varphi|$ 支配且可积，故一阶条件恰为 (52.2)。反之凸性使该条件充分。若两个弱解的边值相同，用差值测试两式之差，由严格单调性与 Poincaré 得解相同。

对比较，用 $\varphi=(u_1-u_2)_+$ 测试两式相减。梯度链式法则使左边化成在 $\{u_1>u_2\}$ 上的通量差乘梯度差；右边不正，左边由 (52.1) 非负且只在梯度差为零时才可能为零。于是 $\nabla\varphi=0$，再由零边值与 Poincaré 得 $\varphi=0$。$\square$

这里的比较只要求正部属于零边值空间。对具有 Sobolev 迹的区域，通常可由两侧边界迹的不等式验证这一条件。

## 52.3 数据扰动和局部能量各给怎样的量级

**命题 52.3（同边值的数据稳定）。** 设 $u,v$ 边值相同，右端分别为 $F,G$。置
$D=\|\nabla(u-v)\|_p$、$Q=\|F-G\|_{(W_0^{1,p})^*}$、$M=\|\nabla u\|_p+\|\nabla v\|_p$。则
$$
 \begin{aligned}
  D^{p-1}&\le c_p^{-1}Q &&(p\ge2),\\
  D&\le (p-1)^{-1}M^{2-p}Q &&(1<p<2).
 \end{aligned}
 \tag{52.3}
$$

**证明。** 用 $u-v$ 测试方程差，得到通量乘积的积分至多 $QD$。当 $p\ge2$，(52.1) 直接给 $c_p D^p\le QD$。当 $p<2$，令 $S=|\nabla u|+|\nabla v|$、$d=|\nabla(u-v)|$，在 $S=0$ 处相关乘积补零。由 Hölder，
$$
              D^2\le\left(\int_\Omega S^{p-2}d^2\right)
                                      \|S\|_p^{2-p}.
$$
这是将 $d^p$ 写成 $(S^{p-2}d^2)^{p/2}S^{p(2-p)/2}$ 后得到的。再乘 $p-1$、用 (52.1) 并除去 $D$，得到第二式。$D=0$ 时无须除法。$\square$

**命题 52.4（齐次方程的截断能量估计）。** 若 $u$ 在某开集上弱满足 $\Delta_p u=0$，$\eta$ 为其中非负的光滑紧支截断，$k$ 为实常数，则
$$
                     \int \eta^p|\nabla u|^p
                            \le p^p\int |u-k|^p|\nabla\eta|^p .
 \tag{52.4}
$$

**证明。** 在弱式中测试 $\eta^p(u-k)$。对乘积求导，将含 $\nabla\eta$ 的项移到另一边，并取绝对值，左边被 $p\int (\eta|\nabla u|)^{p-1}|u-k||\nabla\eta|$ 上界。Hölder 给左边的 $(p-1)/p$ 次方乘右边积分的 $1/p$ 次方；约掉公共因子并取 $p$ 次方，得到结果。$\square$

## 习题

<div data-mb-exercise="ch52-ex01">

**52.1** 取 $p=2$，直接算出单调乘积，核对 (52.1) 与 (52.3)。在这个情形，通量大小是否还依赖参考梯度？

</div>

<div data-mb-exercise="ch52-ex02">

**52.2** 对零 Dirichlet 边值，已知右端 $F$ 对应解 $u$。求右端 $\lambda F$ 对应的解，$\lambda\in\mathbb R$。用此说明 $p>2$ 时零数据附近不能普遍期待 Lipschitz 依赖。

</div>

<div data-mb-exercise="ch52-ex03">

**52.3** 若 $F$ 对所有非负测试函数取非负值，证明零边值弱解 $u\ge0$，并写出使用负部测试时的符号。

</div>

<div data-mb-exercise="ch52-ex04">

**52.4** 在 $(-1,1)$ 上解 $-(|u'|^{p-2}u')'=1$、$u(\pm1)=0$。直接给出 $u$ 及通量，并利用定理 52.2 说明它为什么就是唯一弱解。

</div>

<div data-mb-exercise="ch52-ex05">

**52.5** 若 $u$ 在包含闭球 $\overline B_R$ 的邻域内 $p$-调和，对 $0<r<R$ 用 (52.4) 给出 $\int_{B_r}|\nabla u|^p$ 的上界，其中右边只用 $\int_{B_R}|u-k|^p$ 和 $R-r$。

</div>

[本章习题解答](SOLUTIONS.md#第五十二章)
