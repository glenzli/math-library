# 第二章　一条整数剪切怎样排除所有非正半定频率

把一个 Fourier 项放在虚部为单位矩阵的环面上，其振幅是原系数乘以 $e^{-2\pi\operatorname{tr}T}$。只要有一种对称变换能保持原系数，同时让这条频率的迹一直向负方向走，这个项就会给同一个紧环面带来越来越大的 Fourier 系数。连续函数的环面 Fourier 系数却都受同一个积分上界控制。第二章要找的，就是能沿负方向反复施加的整数剪切。

## 在频率上做整数剪切

仍以 $\mathfrak H_g$ 表示 Siegel 上半空间。设 $f$ 全纯，既满足上一章的对称整数平移周期，又满足
$$
f(UZU^T)=f(Z)\qquad(U\in\mathrm{SL}_g(\mathbb Z)).
$$
这些条件由上一章的全辛群标量变换律推出；下面不使用其他群元素。

**命题 2.1（频率系数在合同下不变）。** 对半整数对称指标 $T$ 和 $U\in\mathrm{SL}_g(\mathbb Z)$，有 $a(U^T T U)=a(T)$。

**证明。** 指标条件等价于 $x^TTx\in\mathbb Z$ 对所有整向量 $x$ 成立。一个方向由展开二次型可见，另一个方向可用 $x=e_i$、$x=e_i+e_j$ 分别读出 $T_{ii}$ 与 $2T_{ij}$。$U$ 和 $U^{-1}$ 都把整向量变成整向量，故 $T\mapsto U^TTU$ 是指标集合的双射。由于 $\operatorname{tr}(T UZU^T)=\operatorname{tr}(U^T T U Z)$，将上一章的收敛 Fourier 展开代入 $f(UZU^T)=f(Z)$，按该双射重排，再用 Fourier 系数唯一性，便得结论。$\square$

**定理 2.2（Koecher 支撑原理）。** 若 $g\ge2$，则任何 $a(T)\ne0$ 的指标 $T$ 都是正半定矩阵。

**证明。** 若 $T$ 不是正半定，存在实向量 $v_0$ 使 $v_0^TTv_0<0$。这个严格不等式在邻域内保持，故可换成有理向量，再乘共同分母得到非零整向量 $v$，仍有 $v^TTv<0$。$g\ge2$ 使方程 $w^Tv=0$ 有非零有理解，再乘共分母得到非零整向量 $w$。对每个整数 $m$ 取
$$
U_m=I_g+m v w^T.
$$
因 $(v w^T)^2=0$，$U_m$ 的逆为 $I_g-m v w^T$，且其全部特征值为一，从而 $U_m\in\mathrm{SL}_g(\mathbb Z)$。记 $T_m=U_m^T T U_m$。展开并取迹，
$$
\operatorname{tr}(T_m)
=\operatorname{tr}(T)+2m\,w^TTv+m^2(v^TTv)\|w\|^2\longrightarrow-\infty
$$
当 $|m|\to\infty$，因为二次项系数严格为负。

在固定的 $Y=I_g$ 上，$|b_{I_g}(S)|\le\int_{\mathcal B}|f(X+iI_g)|\,dX$ 对每个半整数指标 $S$ 都成立，右侧是与频率无关的有限数。另一方面，命题 2.1 及定理 1.2 给出 $b_{I_g}(T_m)=e^{-2\pi\operatorname{tr}(T_m)}a(T)$。若 $a(T)\ne0$，这些系数的模长趋于无穷，矛盾。故所有非正半定指标的原系数都为零。$\square$

注意这里的「非正半定」是「并非正半定」，不只指负定矩阵。一个矩阵的所有对角线项可以都为正，却仍能有负方向。剪切可以沿这样的方向放大负值，不必先在坐标轴上找到一个负项。

## 升高虚部以后，留下的只有常数项

定义 $Y\succeq RI_g$ 为 $Y-RI_g$ 正半定。正半定 $T\ne0$ 的对角项都是非负整数，且 $\operatorname{tr} T>0$，故 $\operatorname{tr} T\ge1$。又若 $S_0$ 正半定，将 $T$ 按正交特征向量分解，$\operatorname{tr}(TS_0)$ 就是 $S_0$ 在这些向量上的二次型，以非负特征值加权后的和，因而非负。

**推论 2.3（向统一虚部方向的极限）。** 设 $g\ge2$ 且 $f$ 满足定理 2.2 的假设。有常数 $C_f<\infty$ 使对 $R\ge1$、
$$
Y\succeq RI_g\quad\Longrightarrow\quad
\sup_{X=X^T\text{ 实}}\big|f(X+iY)-a(0)\big|
\le C_f e^{-2\pi(R-1)}.
$$

**证明。** 取 $C_f=\sum_{T\succeq0,\,T\ne0}|a(T)|e^{-2\pi\operatorname{tr}T}$，由定理 1.2 在 $Y=I_g$ 的绝对收敛，该常数有限。对每个非零保留指标，因为 $\operatorname{tr}(TY)\ge R\operatorname{tr}T$，
$$
e^{-2\pi\operatorname{tr}(TY)}
\le e^{-2\pi\operatorname{tr}T} e^{-2\pi(R-1)\operatorname{tr}T}
\le e^{-2\pi\operatorname{tr}T} e^{-2\pi(R-1)} .
$$
实部 $X$ 只改变复相位，逐项估计后求和便得所需结论。$\square$

这给出一个无需另设的生长约束：只要整个虚部矩阵的最小特征值趋于无穷，函数就一致趋近常数项。它不声称在 $Y$ 只有部分方向变大而其余方向接近零时也有这个估计。$g=1$ 中，两个相互正交的非零整向量不存在，且 $\mathrm{SL}_1(\mathbb Z)$ 是平凡的；仅有本章所用的周期与行列对称，不能排除负频率。

## 习题

<div data-mb-exercise="siegel-koecher-diagonal-shear">

**2.1** 取 $g=2$，$T=\operatorname{diag}(-1,2)$，$v=e_1,w=e_2$。求 $U_m$、$U_m^TTU_m$ 及其迹，并解释这些频率为何不能带有非零 Fourier 系数。

</div>

<div data-mb-exercise="siegel-koecher-offdiagonal-negative-direction">

**2.2** 取 $T=\begin{pmatrix}1&3/2\\3/2&1\end{pmatrix}$。在两个对角项都正的情况下，仍找出一个负整方向和相应的正交整向量，并算出剪切后的迹。

</div>

<div data-mb-exercise="siegel-koecher-semidefinite-zero-diagonal">

**2.3** 证明正半定实对称矩阵满足 $|T_{ij}|^2\le T_{ii}T_{jj}$。若它还是半整数指标，证明只要某个 $T_{ii}$ 为零，该行和该列就全零；若迹为零，整个 $T$ 都为零。

</div>

<div data-mb-exercise="siegel-koecher-derivative-uniform-cusp">

**2.4** 对任一独立实坐标 $x_\ell$，证明在推论 2.3 的区域上，$\partial_{x_\ell} f$ 的模长也被某个常数乘 $e^{-2\pi(R-1)}$ 控制。需说明允许逐项微分。

</div>

<div data-mb-exercise="siegel-koecher-genus-one-missing-shear">

**2.5** 在 $g=1$ 时，给出一个满足整数平移周期和 $\mathrm{SL}_1(\mathbb Z)$ 不变、但具有负 Fourier 频率的上半平面全纯函数。说明这个例子并没有宣称满足全辛群的模变换律。

</div>
