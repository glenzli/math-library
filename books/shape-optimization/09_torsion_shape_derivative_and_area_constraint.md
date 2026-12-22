# 第九章　把边界挪一点，扭转刚度会怎样变

只说圆盘在同面积下最好，还不能回答一张不规则图形应该把哪里往外挪、哪里往内收。如果要一边保持面积一边提高总响应，就要把两段边界移动的效用放在同一把尺子上。上一章说每个点受相同载荷；这并不意味着每段边界也应当同样移动，因为零边界把不同位置的梯度压成了不同的陡峭程度。本章将两个区域上的解比较在同一个固定域中，证明一阶效用恰是法向导数的平方。最后只挑面积允许的移动，给出能确实提高一个非圆椭圆的变形方向。

## 9.1 固定域上比较两个最大值

保留第八章的光滑域和弱扭转解 $u$。令 $\Phi_t$ 为第七章同样的变形，$\Phi_t=\mathrm{id}+tX+O(t^2)$ 在闭区域的 $C^1$ 意义下，$\Omega_t=\Phi_t(\Omega)$。设 $J_t=\det D\Phi_t>0$，定义固定域上的型
$$
a_t(w,z)=\int_\Omega J_t(D\Phi_t^{-\mathsf T}\nabla w)\cdot(D\Phi_t^{-\mathsf T}\nabla z),\qquad
b_t(w)=\int_\Omega J_t w .
$$
将 $\Omega_t$ 上的扭转解拉回记为 $w_t$。由换元，它满足 $a_t(w_t,z)=b_t(z)$ 对每个 $z\in H_0^1(\Omega)$ 成立，并且 $\mathcal T(\Omega_t)=2b_t(w_t)-a_t(w_t,w_t)$。

**命题 9.1（比较固定试探函数足以求一阶项）。** 对小正、负 $t$，有 $\|\nabla(w_t-u)\|_2=O(|t|)$，且
$$
\mathcal T(\Omega_t)=2b_t(u)-a_t(u,u)+O(t^2).
\tag{9.1}
$$

**证明。** 由变形的 $C^1$ 展开，$a_t(w,w)\ge c\|\nabla w\|_2^2$ 对足够小的 $|t|$ 及某个 $c>0$ 一致成立。又有
$$
|(a_t-a_0)(u,z)|\le C|t|\|\nabla u\|_2\|\nabla z\|_2,\qquad
|(b_t-b_0)(z)|\le C|t|\|\nabla z\|_2,
$$
第二个估计使用 Poincaré 不等式。从 $w_t$ 的弱方程减去 $u$ 的弱方程后，
$$
a_t(w_t-u,z)=(b_t-b_0)(z)+(a_0-a_t)(u,z).
$$
取 $z=w_t-u$，由统一强制性可得所给范数界。再按式 (8.2) 的同样配方，$2b_t(w_t)-a_t(w_t,w_t)$ 与 $2b_t(u)-a_t(u,u)$ 的差恰等于 $a_t(w_t-u,w_t-u)$。系数一致有界，所以这是 $O(t^2)$。这里没有先假设 $w_t$ 随参数可微。

## 9.2 边界的局部效用

**定理 9.2（扭转刚度的 Hadamard 公式）。** 令 $n$ 为外单位法向、$V_n=X\cdot n$ 为初始法向速度。则
$$
\left.\frac{d}{dt}\mathcal T(\Omega_t)\right|_{t=0}
=\int_{\partial\Omega}(\partial_n u)^2 V_n\,ds .
\tag{9.2}
$$
向外的局部移动贡献非负；与第七章第一特征值的公式相比，这里的符号是正号。

**证明。** 用式 (9.1) 及第七章相同的矩阵展开求导，得
$$
\int_\Omega\bigl[(2u-|\nabla u|^2)\operatorname{div}X
+2\nabla u\cdot(DX)^{\mathsf T}\nabla u\bigr]\,dx.
\tag{9.3}
$$
取向量场
$$
Y=(2u-|\nabla u|^2)X+2(X\cdot\nabla u)\nabla u .
$$
展开散度时，$-X\cdot\nabla|\nabla u|^2$ 与 $2(D^2u\,X)\cdot\nabla u$ 抵消，而 $2X\cdot\nabla u$ 与 $2(X\cdot\nabla u)\Delta u$ 因 $\Delta u=-1$ 抵消。因此式 (9.3) 是 $\int_\Omega\operatorname{div}Y$。边界上 $u=0$，梯度只有法向部分，代入后 $Y\cdot n=(\partial_n u)^2 V_n$，由散度定理得到结论。

整体伸缩 $X(x)=x$ 由第八章给导数 $4\mathcal T(\Omega)$，于是有
$$
\int_{\partial\Omega}(\partial_n u)^2(x\cdot n)\,ds=4\mathcal T(\Omega).
\tag{9.4}
$$
这核对了正号和四次方缩放；同时说明在一般的域上，伸缩方向的结果远不只是看一处边界的斜率大小。

## 9.3 把面积固定，允许哪些一阶移动

面积导数为 $\left.\frac d{dt}|\Omega_t|\right|_0=\int_{\partial\Omega} V_n\,ds$，由 Jacobian 展开和散度定理得到。若一个光滑法向速度 $v$ 满足 $\int_{\partial\Omega}v\,ds=0$，可在边界邻域沿法向作平滑延拓，成为某个 $X$ 的法向分量。先按这个场作变形得到 $\widetilde\Omega_t$，再把全域按
$$
\sigma(t)=\sqrt{|\Omega|/|\widetilde\Omega_t|}
$$
缩放，即可让每一时刻的面积都精确不变。原变形的一阶面积变化为零，因此 $\sigma(0)=1$、$\sigma'(0)=0$，新的变形与原来有同一个初始速度。不必把「一阶不变」误认成「已经严格保持」。

**推论 9.3（等面积驻点条件）。** 对光滑域，$\mathcal T$ 在所有等面积平滑变形下的一阶导数都为零，当且仅当 $(\partial_nu)^2$ 在整个边界上恒定。

**证明。** 若该平方为常数，式 (9.2) 对任何零均值速度给零。反过来，记 $g=(\partial_n u)^2$、$\overline g=|\partial\Omega|^{-1}\int_{\partial\Omega}g\,ds$，取 $v=g-\overline g$，它光滑且均值为零。按上面的办法作一个实际等面积变形，式 (9.2) 给
$$
\mathcal T'(0)=\int_{\partial\Omega}g(g-\overline g)\,ds
=\int_{\partial\Omega}(g-\overline g)^2\,ds .
$$
若所有这些导数都为零，则只可能 $g$ 恒定；若不恒定，这个方向给出严格增大的等面积变形。

圆盘的 $\partial_nu=-R/2$，故它是一阶驻点；其在等面积类中全局最优是第八章的更强结论。对非圆椭圆，可从式 (8.6) 的显式解看出两个轴端的梯度大小不同，从而上述推论给出至少一种改善方向。这个步骤只能读取初始改动的效用，并不保证对同一场作很大的变形还会一直改善。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 圆盘半径为 $R$，令整个圆周以同一常数法向速度 $v$ 向外移。由式 (9.2) 求刚度导数，再对半径变成 $R+tv$ 的显式刚度直接求导核对。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 用域的平移不变性与式 (9.2)，证明向量恒等式 $\int_{\partial\Omega}(\partial_nu)^2 n\,ds=0$。又若 $X$ 在边界处处切向，求对应的一阶刚度及面积变化，并区分它与保持整条边界不动的要求。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 取 $a(t)=Re^t,b(t)=Re^{-t}$ 的椭圆族。由式 (8.6) 求 $t=0$ 的一、二阶刚度导数。为什么这个族的一阶导数为零并不能说明非圆椭圆也满足推论 9.3？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 用第八章的椭圆显式解，算出两类轴端上 $|\partial_n u|$ 的值。若 $a\ne b$，构造一个等面积的初始边界速度，使刚度一阶严格增加，并说明怎样修正变形以严格保持面积。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 定义尺度不变量 $I(\Omega)=\mathcal T(\Omega)/|\Omega|^2$。求其边界导数；对圆盘检查导数密度处处为零，再用任意域的整体伸缩核对导数等于零。

</div>
