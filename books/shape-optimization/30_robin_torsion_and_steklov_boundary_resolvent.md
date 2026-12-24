# 第三十章　边界从固定变成有弹性，扭转刚度怎样分出一串谱项

把 Dirichlet 问题的边界值固定为零，相当于把整条边钉死。换成 Robin 条件后，边界能动，但需要支付一个正的二次代价。域内的载荷没有变，因此把新、旧解相减后，真正需要计算的只有一张调和补片：边界通量在各 Steklov 模态上有多少投影，就决定这个模态能为扭转刚度补回多少。

## 30.1 减去 Dirichlet 解，只剩边界数据

设 $\Omega\subset\mathbb R^n$ 为光滑有界连通域，$A=|\Omega|,P=|\partial\Omega|$，外法向为 $\nu$。令 $\beta>0$，取 Robin 扭转解
$$
-\Delta u_\beta=1,\qquad \partial_\nu u_\beta+\beta u_\beta=0,\qquad
T_\beta=\int_\Omega u_\beta.
$$
其变分形式用双线性型
$$
a_\beta(v,w)=\int_\Omega\nabla v\cdot\nabla w+\beta\int_{\partial\Omega}vw .
$$
梯度与边界迹同时控制 $H^1$ 范数：若不然，可取一列范数归一而两项趋零的函数；Rellich 紧性以及梯度消失给出常数极限，迹紧性再使其边界值为零，故整个 $H^1$ 范数趋零，矛盾。因此 $a_\beta$ 对固定 $\beta$ 强制，线性变分方程有唯一解。配方还给出 $T_\beta=\max_{v\in H^1(\Omega)}(2\int_\Omega v-a_\beta(v,v))$。边界代价何以能改变域内正则解，已写在这个不同于 $H^1_0$ 的试验空间里。

令 $u_D$ 为[零边值扭转解](08_torsional_rigidity_and_saint_venant.md)，$T_D=\int_\Omega u_D$，$q=-\partial_\nu u_D$，则 $\int_{\partial\Omega}q=A$。差 $w=u_\beta-u_D$ 调和，其迹 $g=w|_{\partial\Omega}$ 满足 $\partial_\nu w+\beta g=q$。由调和性及 $u_D$ 的零迹，有 $\int_\Omega\nabla u_D\cdot\nabla w=0$，因此 Green 公式给
$$
T_\beta-T_D=\int_\Omega w=\int_{\partial\Omega}qg.
\tag{30.1}
$$
于是可以先从旧解的通量出发，而不用重新把整个 Poisson 方程按模态求解。

## 30.2 每个边界频率分母只多了一个 $\beta$

取一组按边界 $L^2$ 归一的 Steklov 迹 $\psi_j$，其调和延拓 $w_j$ 满足 $\partial_\nu w_j=\sigma_j\psi_j$。这里需要整组完备性，不能只用首个特征值的变分式。可以令 $K$ 将边界右侧 $f$ 送到 $a_1(W_f,v)=\int_{\partial\Omega}fv$ 的解的迹。此算子在边界 $L^2$ 上紧、自伴、非负：紧性来自 $H^1$ 迹到边界 $L^2$ 的紧性，对称性及非负性来自 $a_1$。若 $Kf=0$，取 $v=W_f$ 得 $W_f=0$，再用光滑边界迹的稠密性得 $f=0$。所以紧自伴谱定理给一组完备基，特征值 $\kappa_j>0$。将 $K\psi_j=\kappa_j\psi_j$ 代回变分式，把 $W_{\psi_j}$ 除以 $\kappa_j$，便得到所需调和延拓，且 $\sigma_j=\kappa_j^{-1}-1\ge0$。零特征值只有常数迹，因为对应的能量为零且域连通，取 $\psi_0=P^{-1/2}$。

将 $q$ 在这组基上的系数记为 $q_j=\int_{\partial\Omega}q\psi_j$。用 Robin 方程和 $w_j$ 的 Steklov 方程分别作测试，可得 $g_j=q_j/(\beta+\sigma_j)$。由 (30.1)，
$$
T_\beta=T_D+\sum_{j\ge0}\frac{|q_j|^2}{\beta+\sigma_j}
=T_D+\frac{A^2}{\beta P}+\sum_{j\ge1}\frac{|q_j|^2}{\beta+\sigma_j}.
\tag{30.2}
$$
每项非负，且常数项不为零。因此加大边界约束使 $T_\beta$ 严格降低；不过决定它怎样逼近 $T_D$ 的不是单一的第一频率，而是原通量在所有频率上的权重。

## 30.3 两端极限分别看整个通量和常数通量

当 $\beta\to\infty$，逐项乘以 $\beta$ 后可以用 $\sum |q_j|^2=\|q\|_{L^2(\partial\Omega)}^2$ 控制，故
$$
\lim_{\beta\to\infty}\beta(T_\beta-T_D)
=\int_{\partial\Omega}q^2.
$$
若 $q$ 光滑，调和延拓的外法导数在 $L^2$ 中，其谱系数是 $\sigma_j q_j$，故 $\sum \sigma_j|q_j|^2<\infty$。在此情形，近似 $T_D+\|q\|^2/\beta$ 比真实值多出的量非负，且不超过 $\beta^{-2}\sum \sigma_j|q_j|^2$。

当 $\beta\downarrow0$，常数模必须先减掉；剩下的各项以 $\sigma_1>0$ 作统一下界。因此
$$
T_\beta=\frac{A^2}{\beta P}+T_D+\sum_{j\ge1}\frac{|q_j|^2}{\sigma_j}+O(\beta).
\tag{30.3}
$$
有限项也可用有通量的 Neumann 问题算。$u_\beta-A/(\beta P)$ 的迹均值为零，由对 Poisson 方程积分即可检验这个常数；其极限 $w_0$ 满足 $-\Delta w_0=1$、$\partial_\nu w_0=-A/P$、$\int_{\partial\Omega}w_0=0$。例如在迹均值零的子空间使用梯度强制性，可先构造 $w_0$，再将两个变分式相减，从边界的 $O(\beta)$ 扰动得到 $H^1$ 收敛。故 (30.3) 的有限项还等于 $\int_\Omega w_0=\int_\Omega|\nabla w_0|^2$。直接设 $\beta=0$ 且令外法通量为零会与总载荷 $A$ 冲突，不能代替这个极限。

## 习题

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 从 (30.2) 出发，证明固定域上的 $T_\beta$ 关于 $\beta>0$ 严格递减且严格凸，写出一、二阶导数。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 将域放大为 $s\Omega$，其中 $s>0$。求 $T_\beta(s\Omega)$ 与原域某个 Robin 扭转刚度的精确关系，并核对常数谱项的尺度。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 在半径 $R$ 的 $n$ 维球上写出 $u_\beta$ 与 $T_\beta$。其通量为何只有常数模？

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 用第一正 Steklov 值 $\sigma_1$ 给出除去常数项之后的尾项上界。这个上界在什么谱条件下成为等号？

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 设 $A,P$ 固定，证明从 $\beta$ 降到零时，$T_\beta-A^2/(\beta P)$ 从下方趋于有限项，计算两者之差的一个显式线性上界。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
