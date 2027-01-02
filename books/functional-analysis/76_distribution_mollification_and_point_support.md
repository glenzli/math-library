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

**证明。** 当 $x$ 在一个紧段内移动时，所有窗口的 $y$ 支撑都躺在同一个紧区间中。固定 $x$，差商 $[\rho(x+h-y)-\rho(x-y)]/h$ 与 $\rho'(x-y)$ 之差的各阶 $y$ 导数在共同紧支撑上一致趋零，由光滑性和积分形式的差商公式可见。利用式（75.1）的有限阶控制即可将求导传过 $T$；再对 $\rho^{(k)}$ 重复得全部阶。另有 $(DT)_y(\rho(x-y))=-T_y(\partial_y\rho(x-y))=T_y(\rho'(x-y))$，给交换公式。

对于式（76.3），取紧区间 $I$ 包含 $\varphi$ 的支撑，并取紧区间 $K$ 包含所有 $\rho(x-\cdot)$ 的支撑（$x\in I$）。对每个固定非负整数 $j$，函数 $(x,y)\mapsto\varphi(x)\partial_y^j\rho(x-y)$ 在 $I\times K$ 上一致连续，故关于 $x$ 的 Riemann 和在 $y\in K$ 上一致收敛到积分。Riemann 和与积分均为支撑包含于 $K$ 的光滑测试函数，同一论证适用于式（75.1）所需的有限多个导数；因此可交换 $T$ 与该积分。又 $\int\varphi(x)\rho(x-y)\,dx=(\check\rho*\varphi)(y)$，即得式（76.3）。

若 $\rho\ge0$、$\int\rho=1$，令 $\rho_\varepsilon(t)=\varepsilon^{-1}\rho(t/\varepsilon)$（$\varepsilon>0$）。对任一测试函数，$\check\rho_\varepsilon*\varphi$ 的所有固定阶导数一致趋于 $\varphi$ 的相应阶导数，因为可把导数交给 $\varphi$，再用它在短平移下的一致连续性；所有这些测试函数的支撑也在一个固定紧集内。因此式（76.3）和有限阶界给
$$
                                T*\rho_\varepsilon\longrightarrow T
                          \quad\text{于分布意义下，}\quad\varepsilon\downarrow0.
 \tag{76.4}
$$
此处的分布收敛一般不蕴涵逐点收敛或一致收敛。例如对 $T=\delta_0$，正则化函数即为尺度趋零的 $\rho_\varepsilon$。

## 76.2 支撑在一点：测试函数只有有限多个 Taylor 数据有用

分布 $T$ 在开集 $O$ 上为零，是指对所有 $\operatorname{supp}\varphi\subset O$ 的测试函数均有 $T(\varphi)=0$。定义 $\operatorname{supp}T$ 为所有这类开集之并的补集。若 $\operatorname{supp}\varphi$ 包含于上述开集之并，可取覆盖该紧集的有限子覆盖及从属于该覆盖、在支撑邻域内和为一的光滑单位分解，将 $\varphi$ 写成有限个分别支撑于各开集的测试函数之和，故 $T(\varphi)=0$。特别地，$\operatorname{supp}T\subset\{0\}$ 当且仅当任一在零点邻域内恒等于零的测试函数均被 $T$ 映为零。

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
（当 $j=m$ 时由连续性得到，较低阶由从零点出发的迭代积分估计得到。）取 $C_0>0$ 使 $\operatorname{supp}\chi\subset[-C_0,C_0]$。由上式的小量估计，对于每个 $j\le m$，$\sup_{|x|\le C_0\varepsilon}|\varphi^{(j)}(x)|=o(\varepsilon^{m-j})$。在 Leibniz 公式中，给 $\chi_\varepsilon$ 的 $r$ 阶导数的上界为 $O(\varepsilon^{-r})$，相应 $\varphi$ 的 $j-r$ 阶导数上界为 $o(\varepsilon^{m-j+r})$，乘积为 $o(\varepsilon^{m-j})$。各乘积在 $\operatorname{supp}\chi_\varepsilon$ 外为零，故所有直到 $m$ 阶的导数上确界均趋于零。由式（75.1）和前面的截断等式知 $T(\varphi)=0$。

对任意 $\varphi$，减去
$$
          \chi(x)\sum_{j=0}^m\varphi^{(j)}(0)\frac{x^j}{j!}
$$
所得函数在原点的零至 $m$ 阶导数均为零。因此 $T(\varphi)=\sum_{j=0}^m b_j\varphi^{(j)}(0)$，其中 $b_j=T(\chi(x)x^j/j!)$。由 $\delta_0^{(j)}(\varphi)=(-1)^j\varphi^{(j)}(0)$ 知式（76.5）的系数为 $c_j=(-1)^j b_j$。为验证唯一性，对任意有限阶表示，依次取 $\chi(x)x^j/j!$ 作为测试函数；其各阶原点导数除第 $j$ 阶为一外均为零，因而确定每个系数（尾部零系数不影响表示）。平移回 $a$ 即得一般结论。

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
