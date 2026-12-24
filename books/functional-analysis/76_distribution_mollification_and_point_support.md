# 第七十六章　把分布磨成光滑函数，以及一个点究竟能装下几阶奇性

分布不是普通函数，却能通过一个窄的光滑窗口变成函数。窗口越窄，结果在测试函数意义下越接近原分布，但峰值不一定有界。与此互补的问题是：若奇性只待在一个点，测试函数究竟有多少局部信息能被它读到？本章分别证明卷积正则化与点支撑结构，说明狄拉克质量及其导数为什么不是随意挑出的几个例子。

## 76.1 卷积时先让分布读移动的测试窗口

设 $T$ 是 [上一章](75_distributions_test_functions_and_jump_derivatives.md) 定义的一个分布，$\rho\in C_c^\infty(\mathbb R)$。定义
$$
                       (T*\rho)(x)=T_y\bigl(\rho(x-y)\bigr).
 \tag{76.1}
$$
下标 $y$ 表示分布作用于关于 $y$ 的测试函数，$x$ 只负责平移窗口。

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

对于式（76.3），$x$ 也只在 $\varphi$ 的紧支撑上积分。用 Riemann 和先把 $\int \varphi(x)\rho(x-y)dx$ 看作一族有限的测试函数线性组合；它们的支撑一致有界，每个 $y$ 导数都一致收敛到相应积分。因此可在极限中把 $T$ 移入积分。最后把积分识别成 $\check\rho*\varphi$ 即得。

若 $\rho\ge0$、$\int\rho=1$，令 $\rho_\varepsilon(t)=\varepsilon^{-1}\rho(t/\varepsilon)$。对任一测试函数，$\check\rho_\varepsilon*\varphi$ 的所有固定阶导数一致趋于 $\varphi$ 的相应阶导数，因为可把导数交给 $\varphi$，再用它在短平移下的一致连续性；所有这些测试函数的支撑也在一个固定紧集内。因此式（76.3）和有限阶界给
$$
                                T*\rho_\varepsilon\longrightarrow T
                          \quad\text{按测试函数读数}.
 \tag{76.4}
$$
这里的收敛不等于逐点收敛或一致收敛。例如对 $T=\delta_0$，光滑结果就是逐渐压窄并升高的 $\rho_\varepsilon$。

## 76.2 支撑在一点：测试函数只有有限多个 Taylor 数据有用

分布在开集 $O$ 上为零，是指它在所有支撑在 $O$ 中的测试函数上都给零读数。分布的支撑是不能这样消除的点组成的闭集；一般可用紧支撑上的有限光滑分割把局部零读数拼成整体零读数。本节中「支撑包含于 $\{0\}$」就是说，任何在零点附近恒零的测试函数都被送到零。

**定理 76.2（点支撑结构）。** 若 $T$ 的支撑包含于 $\{a\}$，则存在有限整数 $m\ge0$ 和唯一系数（忽略尾部的零系数）使
$$
                               T=\sum_{j=0}^m c_j\delta_a^{(j)}.
 \tag{76.5}
$$

**证明。** 平移后只需考虑 $a=0$。取 $\chi\in C_c^\infty$，使它在零附近等于一，令 $\chi_\varepsilon(x)=\chi(x/\varepsilon)$。固定一个紧区间包含充分小的全部 $\chi_\varepsilon$ 的支撑，并取这一区间的式（75.1）阶数 $m$。因 $\varphi-\chi_\varepsilon\varphi$ 在零附近为零，有 $T(\varphi)=T(\chi_\varepsilon\varphi)$。

若 $\varphi^{(j)}(0)=0$ 对 $0\le j\le m$ 成立，则在零附近
$$
                 \varphi^{(j)}(x)=o(|x|^{m-j})\qquad (j\le m)
$$
（在 $j=m$ 时只是连续性，较低阶由连续积分得到）。在 $|x|\le C_0\varepsilon$，逐项对 $\chi_\varepsilon\varphi$ 求到第 $j$ 阶；给 $\chi_\varepsilon$ 的 $r$ 次导数带因子 $O(\varepsilon^{-r})$，给 $\varphi$ 的 $j-r$ 次导数带 $o(\varepsilon^{m-j+r})$。其乘积为 $o(\varepsilon^{m-j})$。支撑外这些乘积为零，故所有直到 $m$ 阶的最大范数都趋零。由式（75.1）得到 $T(\varphi)=0$。

对任意 $\varphi$，减去
$$
          \chi(x)\sum_{j=0}^m\varphi^{(j)}(0)\frac{x^j}{j!}
$$
可把到 $m$ 阶的零点导数全部消掉。所以 $T(\varphi)$ 是这有限个导数值的线性组合，也就是式（76.5）（符号由 $\delta_0^{(j)}(\varphi)=(-1)^j\varphi^{(j)}(0)$ 决定）。依次给测试函数 $\chi(x)x^j/j!$，其零点导数向量是标准单位向量，故系数唯一。整个证明只需要 $T$ 在支撑附近的一个紧集上有有限阶，不必先证明它在远处的阶数也统一。

## 习题

<div data-mb-exercise="ch76-ex01">

**76.1** 证明 $\delta_0^{(m)}$ 在包含零为内点的固定区间上的最小控制阶恰为 $m$。除写出 $m$ 阶上界外，还要用太窄的测试函数说明只控制到 $m-1$ 阶不够（$m\ge1$）。

</div>

<div data-mb-exercise="ch76-ex02">

**76.2** 若 $T$ 的支撑包含于 $\{-1,1\}$，证明可以写成两处点质量导数的有限和。应怎样用保持两处邻域分离的截断函数把问题变成定理 76.2？

</div>

<div data-mb-exercise="ch76-ex03">

**76.3** 对 $\rho_\varepsilon$，计算 $\delta_0^{(m)}*\rho_\varepsilon$。求值时出现的两个 $(-1)^m$ 分别来自哪里？

</div>

<div data-mb-exercise="ch76-ex04">

**76.4** 令 $H=\mathbf1_{(0,\infty)}$，且平滑核 $\rho$ 偶、非负、质量为一。证明 $H*\rho_\varepsilon$ 是光滑非减函数，指出零点读数和导数。它能否在任何包含零点的邻域上一致趋于阶跃函数？

</div>

<div data-mb-exercise="ch76-ex05">

**76.5** 若 $T$ 支撑于零点且 $xT=0$，由定理 76.2 证明 $T$ 只能是 $\delta_0$ 的倍数。需要先计算 $x\delta_0^{(k)}$。

</div>

[本章习题解答](SOLUTIONS.md#第七十六章)
