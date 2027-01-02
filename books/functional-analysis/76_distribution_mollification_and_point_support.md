# 第七十六章　把分布磨成光滑函数，以及一个点究竟能装下几阶奇性

一般分布可通过与光滑紧支撑函数卷积而正则化，所得光滑函数在分布意义下可逼近原分布。本章证明卷积正则化及其导数交换公式，并刻画支撑包含于单点的分布，说明它们均为 Dirac 分布及其有限阶导数的线性组合。

## 76.1 卷积时先让分布读移动的测试窗口

设 $T$ 是 [上一章](75_distributions_test_functions_and_jump_derivatives.md) 定义的一个分布，$\rho\in C_c^\infty(\mathbb R)$。定义
$$
                       (T*\rho)(x)=T_y\bigl(\rho(x-y)\bigr).
 \tag{76.1}
$$
下标 $y$ 表示分布作用于以 $y$ 为变量的测试函数，$x$ 为平移参数。

**命题 76.1（平滑性与导数交换）。** $T*\rho$ 为光滑函数，且
$$
          (T*\rho)^{(k)}(x)=T_y\bigl(\rho^{(k)}(x-y)\bigr),
          \qquad (DT)*\rho=(T*\rho)' .
 \tag{76.2}
$$
若 $\varphi$ 为测试函数，记 $\check\rho(t)=\rho(-t)$，则
$$
            \int_{\mathbb R}(T*\rho)(x)\varphi(x)\,dx
                           =T(\check\rho*\varphi).
 \tag{76.3}
$$

**证明。** 当 $x$ 在一个紧段内移动时，所有窗口的 $y$ 支撑都躺在同一个紧区间中。对至少一阶的差商，$\rho$ 的各阶导数在此范围内一致收敛到相应的导数；利用式（75.1）即可将求导传过 $T$，重复得全部阶。另有 $(DT)_y(\rho(x-y))=-T_y(\partial_y\rho(x-y))=T_y(\rho'(x-y))$，给交换公式。

对于式（76.3），$x$ 也只在 $\varphi$ 的紧支撑上积分。以 Riemann 和近似 $\int \varphi(x)\rho(x-y)dx$，得到有限个测试函数的线性组合；各 Riemann 和的支撑包含于统一紧集，对任一固定阶的 $y$ 导数，Riemann 和均一致收敛到相应积分。因此可在极限中交换 $T$ 与积分。最后将积分写为 $\check\rho*\varphi$ 即得。

若 $\rho\ge0$、$\int\rho=1$，令 $\rho_\varepsilon(t)=\varepsilon^{-1}\rho(t/\varepsilon)$。对任一测试函数，$\check\rho_\varepsilon*\varphi$ 的所有固定阶导数一致趋于 $\varphi$ 的相应阶导数，因为可把导数交给 $\varphi$，再用它在短平移下的一致连续性；所有这些测试函数的支撑也在一个固定紧集内。因此式（76.3）和有限阶界给
$$
                                T*\rho_\varepsilon\longrightarrow T
                          \quad\text{按测试函数读数}.
 \tag{76.4}
$$
此处的分布收敛一般不蕴涵逐点收敛或一致收敛。例如对 $T=\delta_0$，正则化函数即为尺度趋零的 $\rho_\varepsilon$。

## 76.2 支撑在一点：测试函数只有有限多个 Taylor 数据有用

分布在开集 $O$ 上为零，是指它在所有支撑在 $O$ 中的测试函数上均取值为零。分布的支撑是分布为零的最大开集的补集；利用紧集上的有限光滑单位分解，可由局部消失性质得到整体消失性质。本节中“支撑包含于 $\{0\}$”意味着任一在零点邻域内恒为零的测试函数均被映为零。

**定理 76.2（点支撑结构）。** 若 $T$ 的支撑包含于 $\{a\}$，则存在非负整数 $m\ge0$ 和唯一的一组系数（忽略尾部的零系数）使
$$
                               T=\sum_{j=0}^m c_j\delta_a^{(j)}.
 \tag{76.5}
$$

**证明。** 平移后只需考虑 $a=0$。选取 $\chi\in C_c^\infty$，使它在零附近等于一，令 $\chi_\varepsilon(x)=\chi(x/\varepsilon)$。固定一个紧区间包含参数充分小时所有 $\chi_\varepsilon$ 的支撑，并选取式（75.1）对该区间适用的阶数 $m$。因 $\varphi-\chi_\varepsilon\varphi$ 在零附近为零，有 $T(\varphi)=T(\chi_\varepsilon\varphi)$。

若 $\varphi^{(j)}(0)=0$ 对 $0\le j\le m$ 成立，则在零附近
$$
                 \varphi^{(j)}(x)=o(|x|^{m-j})\qquad (j\le m)
$$
（在 $j=m$ 时由连续性得到，较低阶可由迭代积分得到）。在 $|x|\le C_0\varepsilon$，应用 Leibniz 公式对 $\chi_\varepsilon\varphi$ 求第 $j$ 阶导数；其中 $\chi_\varepsilon$ 的 $r$ 阶导数为 $O(\varepsilon^{-r})$，$\varphi$ 的 $j-r$ 阶导数为 $o(\varepsilon^{m-j+r})$。其乘积为 $o(\varepsilon^{m-j})$。各项在支撑外均为零，故从零阶至 $m$ 阶的最大范数都趋零。由式（75.1）得到 $T(\varphi)=0$。

对任意 $\varphi$，减去
$$
          \chi(x)\sum_{j=0}^m\varphi^{(j)}(0)\frac{x^j}{j!}
$$
所得函数在原点的零至 $m$ 阶导数均为零。所以 $T(\varphi)$ 是这有限个导数值的线性组合，也就是式（76.5）（符号由 $\delta_0^{(j)}(\varphi)=(-1)^j\varphi^{(j)}(0)$ 决定）。依次取测试函数 $\chi(x)x^j/j!$，其零点导数向量是标准单位向量，故系数唯一。上述论证仅需分布 $T$ 在包含支撑的某个紧区间上具有有限阶控制，而无需全局阶数估计。

## 习题

<div data-mb-exercise="ch76-ex01">

**76.1** 证明 $\delta_0^{(m)}$ 在以零为内点的固定区间上的最小控制阶恰为 $m$。除写出 $m$ 阶上界外，并构造支撑尺度趋零的测试函数证明控制至 $m-1$ 阶不够（$m\ge1$）。

</div>

<div data-mb-exercise="ch76-ex02">

**76.2** 若 $T$ 的支撑包含于 $\{-1,1\}$，证明可以写成两处点质量导数的有限和。利用使两点邻域分离的截断函数将问题归结为定理 76.2。

</div>

<div data-mb-exercise="ch76-ex03">

**76.3** 对 $\rho_\varepsilon$，计算 $\delta_0^{(m)}*\rho_\varepsilon$。分别说明计算中两个 $(-1)^m$ 因子的来源。

</div>

<div data-mb-exercise="ch76-ex04">

**76.4** 令 $H=\mathbf1_{(0,\infty)}$，且平滑核 $\rho$ 偶、非负、质量为一。证明 $H*\rho_\varepsilon$ 是光滑非减函数，指出在原点的函数值和导数。讨论它能否在包含原点的任一邻域上一致收敛于阶跃函数。

</div>

<div data-mb-exercise="ch76-ex05">

**76.5** 若 $T$ 支撑于零点且 $xT=0$，由定理 76.2 证明 $T$ 必为 $\delta_0$ 的倍数。需要先计算 $x\delta_0^{(k)}$。

</div>

[本章习题解答](SOLUTIONS.md#第七十六章)
