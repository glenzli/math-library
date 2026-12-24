# 第三十八章　圆周的平均值大一些，中心藏着什么

调和函数在一个圆的中心，恰好等于圆周上的平均。若只保留一边的不等式，中心比周围平均更低，画面可能像一口宽谷，也可能是两张平面拼成的折痕。宽谷可以用二阶导数测出来；折痕上连一阶导数都可能跳，逐点计算二阶导数会把重要的变化漏掉。把 Laplace 算子放到测试函数上，便能让这两种现象共享同一种记录方式：一个非负的局部测度。

## 38.1 先用圆周平均定义连续次调和

将 $\mathbb C$ 识别为 $\mathbb R^2$，记 $dA$ 为普通面积、$\Delta=\partial_x^2+\partial_y^2$。对区域 $\Omega$ 中的连续实函数 $u$，若每个闭圆盘 $\overline{D(z,r)}\subset\Omega$ 都满足
$$
 u(z)\le M_u(z,r),\qquad
 M_u(z,r)=\frac1{2\pi}\int_0^{2\pi}u(z+re^{i\theta})\,d\theta,
 \tag{38.1}
$$
便称 $u$ **次调和**。本章只处理连续函数；标准的更一般定义允许上半连续函数在某些点取 $-\infty$，不能把会出现这种值的函数未经说明套入本章结论。

对 $C^2$ 函数，边界法向导数积分和散度定理给
$$
 \frac{\partial M_u}{\partial r}(z,r)
   =\frac1{2\pi r}\int_{D(z,r)}\Delta u\,dA.
 \tag{38.2}
$$
因此 $\Delta u\ge0$ 蕴涵 $M_u$ 随半径不减，从 $M_u(z,0)=u(z)$ 得 (38.1)。反过来，用二阶 Taylor 展开并平均各方向，线性项相消、二次项只剩迹的一半，得到
$$
 M_u(z,r)=u(z)+\tfrac{r^2}{4}\Delta u(z)+o(r^2).
$$
若 (38.1) 成立，就有 $\Delta u(z)\ge0$。故在光滑情形里，圆平均与二阶导数符号说的是同一件事。

## 38.2 删除光滑假设，用测试函数读 Laplace 算子

**定理 38.1（分布判据）。** 对连续实函数 $u$，式 (38.1) 与
$$
 \int_\Omega u\,\Delta\varphi\,dA\ \ge0
 \quad\text{对任意 }0\le\varphi\in C_c^\infty(\Omega)
 \tag{38.3}
$$
等价。它们也蕴涵对固定中心，$M_u(z,r)$ 在全部允许的半径上非减。记这个非负分布为 $\Delta u$。

**证明。** 取非负径向光滑近似恒等核 $\rho_\epsilon$，支撑于半径 $\epsilon$ 的圆盘、积分为一。在离边界超过 $\epsilon$ 的区域置 $u_\epsilon=u*\rho_\epsilon$。对每个内紧集，连续性保证它局部一致趋向 $u$。

若 $u$ 满足 (38.1)，将该不等式平移、对平移量按 $\rho_\epsilon$ 积分，就得到 $u_\epsilon$ 对所有稍留边界余量的圆盘也满足 (38.1)。因 $u_\epsilon$ 光滑，上一节的 Taylor 检验给 $\Delta u_\epsilon\ge0$；分部积分再令 $\epsilon\downarrow0$，得到 (38.3)。

若 $u$ 满足 (38.3)，对固定内点 $x$，用 $\varphi(y)=\rho_\epsilon(x-y)$ 检验，因此 $\Delta u_\epsilon(x)\ge0$。用 (38.2) 可知 $u_\epsilon$ 满足圆周平均不等式及径向单调。对于任意两个圆盘半径，只要最大闭圆盘紧含于区域内，便可取足够小的 $\epsilon$ 保留它们，令 $\epsilon\downarrow0$ 把平均不等式和单调性同时传回 $u$。$\square$

例如 $u(x+iy)=\max\{0,x\}$ 在半平面里各自调和，但它的分布 Laplace 是虚轴上的长度测度。确实，对测试函数先沿 $y$ 积分，$\partial_y^2$ 项积分为零；沿 $x$ 对 $\int_0^\infty x\partial_x^2\varphi(x,y)\,dx$ 分部积分，恰为 $\varphi(0,y)$。一次折痕可以承载整份二阶变化，即使几乎处处的普通二阶导数为零。

## 38.3 正分布不会比测度更奇异

**推论 38.2（连续次调和函数的 Riesz 测度）。** 存在唯一的局部有限正 Radon 测度 $\mu$ 使
$$
 \int_\Omega \varphi\,d\mu=\int_\Omega u\,\Delta\varphi\,dA
     \quad(\varphi\in C_c^\infty(\Omega)).
 \tag{38.4}
$$
本书的归一化是 $\mu=\Delta u$，未另除 $2\pi$。

**证明。** 将右边记为正线性泛函 $T$。对固定的紧支撑范围 $K\Subset\Omega$，选非负光滑截断 $\chi$，在 $K$ 上等于一。对实测试函数 $\varphi$ 支撑于 $K$，有 $-\|\varphi\|_\infty\chi\le\varphi\le\|\varphi\|_\infty\chi$，故 $|T\varphi|\le T(\chi)\|\varphi\|_\infty$。用光滑化在同一个稍大的紧支撑范围内一致逼近，可以将 $T$ 唯一延拓到连续紧支撑函数；若被逼近函数非负，可用非负核保持非负，故延拓仍正。于是 Riesz–Markov 表示给所求测度；光滑测试函数的同样稠密性也给唯一性。$\square$

从 (38.1) 还可读出比较原理。若 $u$ 连续到有界区域的边界且在内部取到全局最大值 $M$，平均不等式以及 $u\le M$ 迫使最大值点附近所有小圆周上的值都为 $M$；连续性于是使等值集开闭。在连通区域内 $u$ 必为常数。若 $h$ 调和，$u-h$ 仍次调和，所以边界上 $u\le h$ 可以传到内部。这个结论不要求折痕能够被逐点微分。

早期来源见 [Riesz 关于次调和函数的论文第一部分](https://doi.org/10.1007/BF02565338)。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　先核对常数。** 对 $u(z)=|z|^2$ 算任意中心的圆周平均、$\Delta u$ 和 $\Delta u$ 在圆盘上的质量，核对 (38.2) 中的 $2\pi$。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　折痕上的密度。** 设 $a,b\ge0$，求 $u(x+iy)=a\max\{x,0\}+b\max\{-x,0\}$ 的 Riesz 测度，并说明它为什么能在两个开半平面内同时调和。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　两个次调和函数取较大值。** 若 $u,v$ 连续且次调和，直接用定义证明 $\max\{u,v\}$ 仍次调和。若附加一个连续调和函数 $h$，为什么 Riesz 测度不变？

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　用较大圆上的值控制内层。** 设 $u$ 连续次调和于单位盘某个邻域，且 $u(e^{i\theta})\le2+\cos\theta$。给出一个在整个盘内有效的调和上界，并说明边界条件为何足够。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　让零点暂时不那么尖。** 设 $f$ 全纯，$\epsilon>0$，令 $u_\epsilon=\tfrac12\log(|f|^2+\epsilon^2)$。用 $\Delta=4\partial_z\partial_{\bar z}$ 计算 $\Delta u_\epsilon$，说明它在零点处也没有奇异分布。

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
