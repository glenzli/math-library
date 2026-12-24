# 第六十六章　从一个域的内部看边界：共形半径、Green 函数和局部尺度

前面通过 Riemann 映射将任意真单连通平面域化为单位圆盘，并利用单叶函数的增长与畸变估计控制变换后的距离。现在不再只问两个域能否共形等价，而问一个指定点在域内究竟拥有多大的共形空间。欧氏最近边界距离只能反映一个方向上的限制；共形半径同时读入整个域的形状。它还恰好等于正 Green 函数对数奇性的常数项所编码的尺度。这使几何尺度、调和函数及负曲率的内在度量联系起来，也为下一章处理不断变化的域做好准备。

## 66.1 标准化坐标与共形半径

以下设 $\Omega\subsetneq\mathbb C$ 是非空单连通域，$a\in\Omega$。由 Riemann 映射定理，存在唯一双全纯映射
$$
 f_a:\mathbb D\longrightarrow\Omega,\quad
 f_a(0)=a,\quad f_a'(0)>0.
$$
第一条归一化固定中心，第二条固定旋转自由度。定义
$$
 r_\Omega(a)=f_a'(0)=\frac1{|\phi_a'(a)|},
 \qquad \phi_a=f_a^{-1},
$$
称为在 $a$ 点的共形半径。若使用任意将 $0$ 映到 $a$ 的双全纯映射，其导数模仍等于这个值，因为任何固定原点的圆盘自同构都是旋转。

**命题 66.1（共形协变性）。** 若 $T:\Omega\to\Omega'$ 双全纯，则
$$
 r_{\Omega'}(T(a))=|T'(a)|r_\Omega(a).
$$

**证明。** $T\circ f_a$ 将圆盘双全纯映到 $\Omega'$ 并把原点送往 $T(a)$。将其与一个原点旋转预复合就可使导数为正实数，导数模不变。链式法则给出所求。证毕。

对于圆盘 $\Omega=\{z:|z-c|<R\}$，记 $w=(a-c)/R$。圆盘自同构
$$
 \zeta\longmapsto \frac{w+\zeta}{1+\overline w\zeta}
$$
在零点的导数为 $1-|w|^2$，所以
$$
 r_\Omega(a)=R(1-|w|^2)=\frac{R^2-|a-c|^2}{R}.
$$
当点从圆心趋近边界时，这个尺度逐渐减小。若 $\Omega$ 是上半平面 $\mathbb H$，将圆盘送入 $\mathbb H$ 且把原点送到 $a=x+iy$ 的映射可取 $x+iy(1+\zeta)/(1-\zeta)$，导数模为 $2y$，所以 $r_{\mathbb H}(a)=2\operatorname{Im}a$。

## 66.2 单调性与最近边界距离

**定理 66.2（单调性和等号）。** 若两个真单连通域满足 $\Omega_1\subset\Omega_2$ 且 $a\in\Omega_1$，则 $r_{\Omega_1}(a)\le r_{\Omega_2}(a)$；等号成立当且仅当两域相同。

**证明。** 取相应标准化映射 $f_1,f_2$。将包含映射用两个圆盘坐标表示为
$$
 h=f_2^{-1}\circ f_1:\mathbb D\to\mathbb D,\quad h(0)=0,
 \quad h'(0)=\frac{r_{\Omega_1}(a)}{r_{\Omega_2}(a)}.
$$
Schwarz 引理给出 $|h'(0)|\le1$。等号时 $h$ 是旋转，特别是满射；因此 $f_1(\mathbb D)=f_2(\mathbb D)$。反向显然。证毕。

定义 $\delta_\Omega(a)=\operatorname{dist}(a,\mathbb C\setminus\Omega)>0$。由于 $\Omega$ 是真域，此距离有限，且以 $a$ 为圆心、$\delta_\Omega(a)$ 为半径的开圆盘包含于 $\Omega$。

**推论 66.3（几何距离的双边比较）。**
$$
 \delta_\Omega(a)\le r_\Omega(a)\le 4\delta_\Omega(a). \tag{66.1}
$$

**证明。** 下界由圆盘包含关系和定理 66.2 得到。上界应用第三十六章的 Koebe 四分之一定理：单叶函数 $(f_a(\zeta)-a)/r_\Omega(a)$ 在零点归一化，其像包含半径 $1/4$ 的圆盘，所以原域包含以 $a$ 为中心、半径 $r_\Omega(a)/4$ 的圆盘。由距离定义得到上界。证毕。

两个常数均不可普遍改进。圆盘中心使下界达到等号；Koebe 函数 $k(\zeta)=\zeta/(1-\zeta)^2$ 的像是 $\mathbb C\setminus(-\infty,-1/4]$，它在零点的共形半径为一、到补集距离为 $1/4$。为核对像域，可将 $k$ 写作 $\frac14[((1+\zeta)/(1-\zeta))^2-1]$，其中内层映到右半平面，平方映到沿非正实半轴切开的平面。

## 66.3 正 Green 函数的常数项

令
$$
 G_\Omega(z,a)=-\log|\phi_a(z)|,\qquad z\in\Omega\setminus\{a\}.
$$
本章使用正 Green 函数约定，即在奇点附近表现为 $-\log|z-a|$，而不除以 $2\pi$。

**定理 66.4（Green 函数及共形半径）。** 上述函数正、在 $z\ne a$ 调和；当 $z$ 走向任意有限边界点或无穷远时趋于零，其奇点的正规部满足
$$
 \lim_{z\to a}\big(G_\Omega(z,a)+\log|z-a|\big)=\log r_\Omega(a).
 \tag{66.2}
$$
它在两变量间对称，且是具有这些边界行为和对数奇性的唯一调和函数。

**证明。** $\phi_a$ 的模在域内严格小于一，且仅在 $a$ 有简单零点，所以正性与调和性成立。若 $z_n$ 趋向边界或无穷远而 $|\phi_a(z_n)|$ 未趋于一，则存在 $s<1$ 与子列使 $\phi_a(z_n)$ 都在闭圆盘 $\{|\zeta|\le s\}$ 内；但 $f_a$ 将此紧集映为域内紧集，矛盾。故 Green 函数趋于零。Taylor 展开给
$$
 \phi_a(z)=\phi_a'(a)(z-a)+O(|z-a|^2),
$$
代入对数立得 (66.2)。若固定任意双全纯坐标 $\phi:\Omega\to\mathbb D$，设 $w=\phi(a),\eta=\phi(z)$，则
$$
 G_\Omega(z,a)=
 -\log\left|\frac{\eta-w}{1-\overline w\eta}\right|.
$$
交换 $\eta,w$ 不改变模，所以对称。唯一性方面，若两个候选的对数奇性具有有界正规部，则其差在 $a$ 有界且调和可去，并延拓为全域调和函数 $H$。通过 $f_a$ 拉回圆盘得调和函数 $H\circ f_a$；当 $\zeta$ 趋向圆周，其像必离开域内每个紧集。若拉回值未趋于零，取一列点使函数值绝对值远离零。其像或有无界子列，或有趋于有限边界点的子列，均与边界条件矛盾。于是拉回函数连续延到圆周且边界值为零，由最大最小原理恒为零。证毕。

此条件不需要 $\Omega$ 的边界是一条 Jordan 曲线。原因是正 Green 函数趋零只涉及映射像逃出紧集，不要求原域的不同边界点都对应唯一的圆周参数。

**推论 66.5（Green 单调性）。** 若 $\Omega_1\subset\Omega_2$ 皆如上，对于不同的 $z,a\in\Omega_1$，
$$
 G_{\Omega_1}(z,a)\le G_{\Omega_2}(z,a).
$$

**证明。** 对于 $\phi_i=f_i^{-1}$，Schwarz 引理应用于 $\phi_2\circ f_1$ 给 $|\phi_2(z)|\le|\phi_1(z)|$，取负对数即可。正规部的相应不等式正是共形半径单调性。证毕。

## 66.4 共形半径与负曲率的内在度量

固定双全纯坐标 $\phi:\Omega\to\mathbb D$，由命题 66.1 得
$$
 r_\Omega(z)=\frac{1-|\phi(z)|^2}{|\phi'(z)|}.
$$
因此 $r_\Omega$ 是正光滑实函数。定义长度元 $ds_\Omega=|dz|/r_\Omega(z)$。协变公式表明它在任意双全纯变换下不变。

**命题 66.6（曲率方程）。** 在实 Laplace 算子约定 $\Delta=\partial_x^2+\partial_y^2$ 下，
$$
 \Delta\log r_\Omega(z)=-\frac4{r_\Omega(z)^2}.
$$
若将度量写为 $e^{2u}|dz|^2$，其中 $u=-\log r_\Omega$，则其 Gaussian 曲率为 $-e^{-2u}\Delta u=-4$。

**证明。** 由于 $\phi'$ 处处非零，$\log|\phi'|$ 调和；另一方面直接求导得到 $\Delta_w\log(1-|w|^2)=-4/(1-|w|^2)^2$。对实光滑函数 $H$，复解析坐标变换给 $\Delta_z(H\circ\phi)=|\phi'(z)|^2(\Delta_wH)(\phi(z))$，由 Cauchy–Riemann 条件或两次链式法则得到。结合共形半径公式即推出方程。最后代入共形度量的曲率公式。证毕。

另一常用归一化采用长度元 $2|dz|/r_\Omega(z)$，其曲率为负一。两者只差整体尺度，不代表两个不同的共形不变量。

## 习题

<div data-mb-exercise="ch66-ex01">

**66.1** 对半径三、圆心为零的圆盘，在 $a=1$ 处计算共形半径、最近边界距离及其比值。

</div>

<div data-mb-exercise="ch66-ex02">

**66.2** 对上半平面，利用将 $a$ 送到零的分式线性映射写出 $G_{\mathbb H}(z,a)$，并独立求它的正规部极限。

</div>

<div data-mb-exercise="ch66-ex03">

**66.3** 若 $\Omega_1\subsetneq\Omega_2$ 均为真单连通域，证明对于不同的 $z,a\in\Omega_1$，Green 函数的单调不等式也是严格的。

</div>

<div data-mb-exercise="ch66-ex04">

**66.4** 在 $\Omega=\mathbb C\setminus(-\infty,-c]$，$c>0$，计算原点的共形半径及边界距离。说明 (66.1) 的常数四在任意尺度上均为锐的。

</div>

<div data-mb-exercise="ch66-ex05">

**66.5** 在上半平面中直接计算 $\Delta\log r_{\mathbb H}$，验证曲率方程。沿虚轴从 $iy_1$ 到 $iy_2$（$0<y_1<y_2$）的长度是多少？

</div>

[本章习题解答](SOLUTIONS.md#第六十六章)
