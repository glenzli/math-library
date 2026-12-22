# 第八章　模向量场与 Hamilton 流的不变密度

第三章的两个开半平面都有辛面积，但那一面积在接近零维叶时发散。能不能换一份处处光滑且正的密度，让**所有** Hamilton 流都保持它？这不是某一条流的守恒问题，而是整个 Poisson 括号共同满足的条件。

全章仍用 $X_f(g)=\{f,g\}$。$M$ 为无边界光滑 Poisson 流形，$\mu$ 为光滑正密度；在定向流形上也可取与定向一致的正体积形式。约定 $\mathcal L_V\mu=(\operatorname{div}_\mu V)\mu$，其中 $\mathcal L$ 表示沿向量场的 Lie 导数。密度无须先选全局定向。

## 8.1　散度对 Hamilton 函数只剩一阶信息

记 $Z_\mu(f)=\operatorname{div}_\mu X_f$。虽然 $X_f$ 已含 $f$ 的一阶导数，再取散度本该出现二阶项，但这些项恰好成对抵消。

**命题 8.1（模向量场）。** 上式定义一个光滑向量场 $Z_\mu$。它是 Poisson 向量场，即对所有光滑 $f,g$，
$$
Z_\mu\{f,g\}=\{Z_\mu f,g\}+\{f,Z_\mu g\}.
$$
若局部坐标为 $x^1,\ldots,x^n$，记 $\pi^{ij}=\{x^i,x^j\}$、$\mu=\rho\,|dx^1\cdots dx^n|$，则
$$
Z_\mu=\sum_i\left(\frac1\rho\sum_j\partial_j(\rho\pi^{ij})\right)\partial_i .
\tag{8.1}
$$

**证明。** 从括号的乘积法则得到 $X_{fg}=fX_g+gX_f$。取散度时多出的两项为 $X_g(f)+X_f(g)=0$，所以 $Z_\mu(fg)=fZ_\mu(g)+gZ_\mu(f)$。具体地，$X_f$ 的第 $j$ 个分量是 $\sum_i\pi^{ij}\partial_i f$；在密度坐标中取散度是 $\rho^{-1}\sum_j\partial_j$ 作用在相应的 $\rho X_f^j$ 上。二阶项相加为 $\sum_{i,j}\pi^{ij}\partial_j\partial_i f=0$，因为前因子反对称而后因子对称。留下的正是 (8.1)，各局部表达式都给出同一算子。

Jacobi 恒等式给 $[X_f,X_g]=X_{\{f,g\}}$。对任意向量场 $V,W$ 有
$$
\operatorname{div}_\mu[V,W]=V(\operatorname{div}_\mu W)-W(\operatorname{div}_\mu V),
$$
因为把 $\mathcal L_V\mathcal L_W-\mathcal L_W\mathcal L_V$ 作用于 $\mu$，两个散度之积抵消。取 $V=X_f,W=X_g$，右边就变成 $\{f,Z_\mu g\}+\{Z_\mu f,g\}$。$\square$

## 8.2　换密度只加减一个 Hamilton 向量场

**定理 8.2（不变密度的障碍）。** 若 $h$ 是实光滑函数，则
$$
Z_{e^h\mu}=Z_\mu-X_h .
\tag{8.2}
$$
因此 $Z_\mu$ 在「Poisson 向量场模 Hamilton 向量场」中的类与密度选择无关，称为 Poisson 结构的**模类**。以下三项等价：

1. 模类为零。
2. 存在一份光滑正密度 $\nu$，由每个 Hamilton 局部流保持。
3. 存在一份光滑正密度 $\nu$，使 $f,g$ 紧支撑时总有 $\int_M\{f,g\}\nu=0$。

**证明。** 将 $\mathcal L_{X_f}$ 作用于 $e^h\mu$，得到 $Z_{e^h\mu}(f)=Z_\mu(f)+X_f(h)=Z_\mu(f)-X_h(f)$。Jacobi 恒等式也说明所有 $X_h$ 都是 Poisson 向量场，所以相应的商有意义。任意两份正密度的比是正光滑函数，故均可以写成指数比。于是类为零等价于可使 $Z_\nu=0$，而这正是逐条流的 Lie 导数为零；沿局部流对拉回密度求时间导数，等价于流保持密度。

对紧支撑场 $gX_f$，散度积分为零。这一积分恒等式可由分割统一把场拆到有限个坐标邻域，再对各个坐标中的总偏导积分得到。展开该散度就得
$$
\int_M\{f,g\}\nu=-\int_M g\, Z_\nu(f)\nu .
\tag{8.3}
$$
若 $Z_\nu=0$，右边为零。反过来，等式左侧总为零时，对任意紧支撑 $f$，改变紧支撑测试函数 $g$ 可知 $Z_\nu(f)=0$：若它在某点非零，就在不变号的小邻域取非负、非零的 $g$。再取局部坐标乘截断函数，所有切向分量都被检验到，因此 $Z_\nu=0$。$\square$

**例 8.3（辛体积和零秩点）。** 辛流形上 $\iota_{X_f}\omega=-df$，故由 Cartan 公式 $\mathcal L_{X_f}\omega=0$，从而 $\omega$ 的最高次幂给出不变密度。另一方面，在任一零秩点 $p$，所有 $X_h(p)$ 都为零。若在某份密度下 $Z_\mu(p)\ne0$，由 (8.2)，任何光滑正密度都不能在包含 $p$ 的邻域内使全部 Hamilton 流守恒。这个判据是充分的障碍，不是必要条件；下面的二阶退化说明其局限。

## 8.3　两种可以直接算出的障碍

**命题 8.4（平面密度判据）。** 在连通开集 $U\subseteq\mathbb R^2$ 上，设 $\{x,y\}=a(x,y)$。对 $\nu=\rho\,|dx\,dy|$，其中 $\rho>0$，有
$$
Z_\nu=\frac{\partial_y(\rho a)}{\rho}\partial_x-
       \frac{\partial_x(\rho a)}{\rho}\partial_y.
\tag{8.4}
$$
因而 $\nu$ 不变当且仅当 $\rho a$ 为常数。若 $a$ 处处非零，全部不变正密度是 $C|a|^{-1}|dx\,dy|$，$C>0$；若 $a$ 恒为零，每份密度都不变；若 $a$ 既取零又不恒为零，则无此密度。

**证明。** 在 (8.1) 只保留 $\pi^{xy}=a$ 与 $\pi^{yx}=-a$ 即得 (8.4)。两项为零等价于乘积两偏导为零，连通性给常数。无零点时 $a$ 为固定符号，正性确定常数的符号；有零点时常数必须为零，且 $\rho>0$ 会推出 $a$ 恒零。$\square$

例如 $a=x^2$ 时，均匀密度的模向量场是 $-2x\partial_y$，在整条零秩线上也为零。但在两个非退化半平面，不变密度分别正比于 $1/x^2$，并没有光滑正延拓。这是「看零秩点上的值」无法识别的障碍。

**命题 8.5（线性 Poisson 结构的迹判据）。** 在有限维实 Lie 代数 $\mathfrak g$ 的对偶 $\mathfrak g^*$ 上，取 Lebesgue 密度。线性 Poisson 结构的 $Z$ 是常向量，其作为 $\mathfrak g^*$ 中元素的值为
$$
a\longmapsto \operatorname{tr}(\operatorname{ad}_a).
$$
于是，包含原点的任一邻域上存在不变正密度，当且仅当每个 $\operatorname{ad}_a$ 的迹为零。

**证明。** 对基 $e_1,\ldots,e_n$ 写 $[e_i,e_j]=\sum_l c_{ij}^l e_l$，坐标 $x^i$ 为 $\xi(e_i)$。由定理 3.1，$\pi^{ij}=\sum_l c_{ij}^l x^l$；式 (8.1) 于是给第 $i$ 个分量 $\sum_j c_{ij}^j$，即 $\operatorname{ad}_{e_i}$ 的迹。若所有迹为零，Lebesgue 密度自身不变；否则 $Z$ 在原点非零，那里所有 Hamilton 场却为零，故障碍不能由换密度消去。$\square$

拿第三章正仿射群的例子核对符号：$[A,B]=B$，故 $\operatorname{tr}(\operatorname{ad}_A)=1$。而 $\{x,y\}=y$ 代入 (8.4)，均匀密度确有 $Z=\partial_x$。两个非退化半平面可以各自用辛面积；原点附近则不能。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在 $\mathbb R^2$ 上令 $\{x,y\}=1+x^2$。算均匀密度的模向量场，找出全部不变光滑正密度，并用一个显式 Hamilton 函数验证 (8.2) 的符号。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在 $\{x,y\}=x^2$ 的平面上，证明模向量场虽在每个零秩点为零，但不是定义在跨越 $x=0$ 的开圆盘上的 Hamilton 向量场。直接从 Hamilton 函数需要满足的偏导式证明。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** Lie 代数有基 $H,E,F$，方括号 $[H,E]=aE,[H,F]=bF,[E,F]=0$，其中 $a,b\in\mathbb R$。在其对偶坐标 $(h,e,f)$ 中计算模向量场，并给出原点附近存在光滑正不变密度的充要条件。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 设 $(M,\pi_M)$、$(N,\pi_N)$ 是非空 Poisson 流形，给乘积配 $\pi_M+\pi_N$。证明乘积上有光滑正不变密度，当且仅当两个因子上各有此密度。不假设乘积上的不变密度可以分离变量。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 在 $\mathbb R\times(\mathbb R/2\pi\mathbb Z)$ 上令 $\pi=x\,\partial_x\wedge\partial_\theta$。取非零实函数 $\chi\in C_c^\infty(\mathbb R)$，用 $f=\chi(x)\sin\theta$、$g=\chi(x)\cos\theta$ 表明，均匀密度的括号积分并不总为零。算出积分的精确值。

</div>
