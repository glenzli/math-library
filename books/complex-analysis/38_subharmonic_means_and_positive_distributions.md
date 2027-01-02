# 第三十八章　圆周的平均值大一些，中心藏着什么

调和函数满足圆周平均值等式，若将该等式放宽为中心值不超过相应的圆周平均值，则得到次调和函数。光滑函数的次调和性可以用 Laplace 算子的非负性刻画。对于一阶导数在某条曲线上不连续的函数，逐点的二阶导数不足以描述其变化。利用分布导数可以同时处理光滑与非光滑情形，并将相应的非负 Laplace 分布表示为局部有限正测度。

## 38.1 先用圆周平均定义连续次调和

将 $\mathbb C$ 识别为 $\mathbb R^2$，记 $dA$ 为普通面积、$\Delta=\partial_x^2+\partial_y^2$。对区域 $\Omega$ 中的连续实函数 $u$，若每个闭圆盘 $\overline{D(z,r)}\subset\Omega$ 都满足
$$
 u(z)\le M_u(z,r),\qquad
 M_u(z,r)=\frac1{2\pi}\int_0^{2\pi}u(z+re^{i\theta})\,d\theta,
 \tag{38.1}
$$
便称 $u$ 为**次调和函数**。本章限于连续函数；更一般的定义允许上半连续函数在部分点取 $-\infty$，不能在不检查假设的情况下将本章结论直接应用于这类函数。

对 $C^2$ 函数，边界法向导数积分和散度定理给
$$
 \frac{\partial M_u}{\partial r}(z,r)
   =\frac1{2\pi r}\int_{D(z,r)}\Delta u\,dA.
 \tag{38.2}
$$
因此，若 $\Delta u\ge0$，则 $M_u$ 随半径不减，并由 $M_u(z,0)=u(z)$ 得到 (38.1)。反之，作二阶 Taylor 展开并对各方向取平均，线性项相消，二次项可用 Hessian 的迹表示，得到
$$
 M_u(z,r)=u(z)+\tfrac{r^2}{4}\Delta u(z)+o(r^2).
$$
若 (38.1) 成立，则有 $\Delta u(z)\ge0$。因此对于二阶连续可微函数，圆周平均值条件等价于 Laplace 算子的非负性。

## 38.2 删除光滑假设，用测试函数读 Laplace 算子

**定理 38.1（分布判据）。** 对连续实函数 $u$，式 (38.1) 与
$$
 \int_\Omega u\,\Delta\varphi\,dA\ \ge0
 \quad\text{对任意 }0\le\varphi\in C_c^\infty(\Omega)
 \tag{38.3}
$$
等价。它们也蕴涵对固定中心，$M_u(z,r)$ 在全部允许的半径上非减。记这个非负分布为 $\Delta u$。

**证明。** 取非负的径向光滑近似恒等核 $\rho_\epsilon$，其支撑包含于半径为 $\epsilon$ 的圆盘内，积分为一。在距边界超过 $\epsilon$ 的区域令 $u_\epsilon=u*\rho_\epsilon$。由原函数的连续性，卷积在每个内紧集上一致收敛于 $u$。

若 $u$ 满足 (38.1)，对该不等式作平移，再以 $\rho_\epsilon$ 为权对平移变量积分，即得 $u_\epsilon$ 在具有相应边界余量的圆盘上也满足 (38.1)。由于 $u_\epsilon$ 光滑，由上一节的 Taylor 展开知 $\Delta u_\epsilon\ge0$；分部积分后令 $\epsilon\downarrow0$，即得 (38.3)。

若 $u$ 满足 (38.3)，则对固定内点 $x$，取测试函数 $\varphi(y)=\rho_\epsilon(x-y)$，可知 $\Delta u_\epsilon(x)\ge0$。由 (38.2) 得出 $u_\epsilon$ 满足圆周平均值不等式，且圆周平均值随半径单调不减。对于给定的两个圆盘半径，只要较大的闭圆盘紧含于区域内，便可取充分小的 $\epsilon$ 使二者均有足够的边界余量。令 $\epsilon\downarrow0$，即得 $u$ 的两个相应性质。$\square$

例如，函数 $u(x+iy)=\max\{0,x\}$ 在两个开半平面中分别调和，但其分布 Laplace 算子为虚轴上的长度测度。事实上，对测试函数先沿 $y$ 积分，含 $\partial_y^2$ 的项积分为零；沿 $x$ 对 $\int_0^\infty x\partial_x^2\varphi(x,y)\,dx$ 作分部积分，恰得 $\varphi(0,y)$。在本例中，普通二阶导数几乎处处为零，而分布导数在界面上具有非零测度。

## 38.3 正分布不会比测度更奇异

**推论 38.2（连续次调和函数的 Riesz 测度）。** 存在唯一的局部有限正 Radon 测度 $\mu$ 使
$$
 \int_\Omega \varphi\,d\mu=\int_\Omega u\,\Delta\varphi\,dA
     \quad(\varphi\in C_c^\infty(\Omega)).
 \tag{38.4}
$$
本书的归一化是 $\mu=\Delta u$，未另除 $2\pi$。

**证明。** 将右端记为正线性泛函 $T$。对固定的紧支撑范围 $K\Subset\Omega$，取非负光滑截断函数 $\chi$，其在 $K$ 上等于一。对实测试函数 $\varphi$ 若其支撑于 $K$，有 $-\|\varphi\|_\infty\chi\le\varphi\le\|\varphi\|_\infty\chi$，故 $|T\varphi|\le T(\chi)\|\varphi\|_\infty$。利用光滑化在同一个稍大的紧支撑范围内作一致逼近，可以将 $T$ 唯一延拓至连续紧支撑函数。对于非负函数，可用非负核保持逼近函数非负，故延拓仍为正泛函。由 Riesz–Markov 表示定理得所求测度，其唯一性也由光滑测试函数的稠密性得到。$\square$

由 (38.1) 可得强最大值原理。若有界连通区域上的连续次调和函数 $u$ 连续延拓至闭包，并在内部取得全局最大值 $M$，则平均值不等式和 $u\le M$ 迫使最大值点附近所有充分小的圆周上的值均等于 $M$。因此最大值点集在区域内既开又闭，由连通性知 $u$ 必为常数。进而，若 $h$ 在该区域上调和且也连续延拓至闭包，则 $u-h$ 仍次调和；若边界上 $u\le h$，由最大值原理可知该不等式在整个区域上成立。此比较原理不要求 $u$ 在区域内二阶可微。

早期来源见 [Riesz 关于次调和函数的论文第一部分](https://doi.org/10.1007/BF02565338)。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　径向平均及归一化常数。** 对 $u(z)=|z|^2$，求任意中心处的圆周平均、$\Delta u$ 及 $\Delta u$ 在对应圆盘上的质量，并验证 (38.2) 中的常数 $2\pi$。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　分片仿射函数的 Riesz 测度。** 设 $a,b\ge0$，求 $u(x+iy)=a\max\{x,0\}+b\max\{-x,0\}$ 的 Riesz 测度，并解释该函数为何在两个开半平面内均调和。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　次调和函数的最大值。** 若 $u,v$ 连续且次调和，直接由定义证明 $\max\{u,v\}$ 仍为次调和函数。若再加上连续调和函数 $h$，说明其 Riesz 测度为何不变。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　用较大圆上的值控制内层。** 设 $u$ 连续次调和于闭单位盘 $\overline{\mathbb D}$ 的某个开邻域，且 $u(e^{i\theta})\le2+\cos\theta$。给出一个在整个盘内有效的调和上界，并说明边界条件为何足够。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　对数模的光滑化。** 设 $f$ 为全纯函数、$\epsilon>0$，令 $u_\epsilon=\tfrac12\log(|f|^2+\epsilon^2)$。利用 $\Delta=4\partial_z\partial_{\bar z}$ 计算 $\Delta u_\epsilon$，并说明在零点处不会产生奇异分布。

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
