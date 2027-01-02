# 第二十八章　吸引型 Robin 边界层与区间的双峰分裂

把 Robin 形式中的边界项反向，就不再是罚边界位移，而是用边界位移降低能量。对于很强的吸引，最低的振型从区域内部转移到一层很薄的边界带，最低频谱也下降到负的平方量级。区间把这种机制展示得格外清楚：两端都能各自容纳局域模态，但两端仍能穿过内部微弱耦合，偶、奇两支的差只剩指数小量。

## 28.1　光滑边界上的强吸引 Robin 谱首项

沿用[第二十七章](27_robin_boundary_penalty_and_dirichlet_limit.md)的外法向约定。吸引强度 $\alpha>0$ 对应 $\beta=-\alpha$，所以
$$
q_{-\alpha}[u]=\|\nabla u\|_2^2-\alpha\|\gamma u\|_{L^2(\partial\Omega)}^2,
\qquad \partial_\nu u=\alpha u .
$$
设 $\Omega$ 是有界 $C^2$ 区域，且 $d\ge2$。沿光滑边界的短法向领延拓 $\nu$，再用截断将其在内区变为零，得到 $N\in C^1(\overline{\Omega};\mathbb R^d)$，满足 $|N|\le1$、$N|_{\partial\Omega}=\nu$。散度恒等式给
$$
\|\gamma u\|_{L^2(\partial\Omega)}^2
=\int_\Omega(\operatorname{div}N)|u|^2
+2\operatorname{Re}\int_\Omega\overline u\,N\cdot\nabla u .
$$
先对光滑函数验证，再以 $H^1$ 稠密性和迹连续性延拓。由 Cauchy–Schwarz 与 Young 不等式，此边界项相对于梯度项具有任意小的相对界；固定 $\alpha$ 后，给 $q_{-\alpha}$ 加够大的质量项，得与 $H^1$ 等价的平方范数。故形式仍闭且下有界，仍可使用紧预解与极小极大式。

**定理 28.1（固定编号的边界层主项）。** 对每个固定 $k\ge1$，
$$
\lambda_k(-\alpha)=-\alpha^2+O_k(\alpha)\qquad(\alpha\to+\infty).
\tag{28.1}
$$

**证明。** 对下界，直接将梯度与法向场配平方：
$$
q_{-\alpha}[u]
=\|\nabla u-\alpha N u\|_2^2
-\alpha^2\int_\Omega |N|^2|u|^2
-\alpha\int_\Omega(\operatorname{div}N)|u|^2 .
$$
因此对一切 $u$ 同时有 $q_{-\alpha}[u]\ge(-\alpha^2-\alpha\|\operatorname{div}N\|_\infty)\|u\|_2^2$。

为构造上界，在边界上选 $k$ 个闭支持互不相交的坐标小片；$d\ge2$ 保证可以选任意有限多个。每片取一个非零光滑切向截断 $\varphi(y)$。用内向距离 $t$ 写领内坐标 $(y,t)$，体积为 $J(y,t)\,dS(y)\,dt$，其中 $J(y,t)=1+O(t)$，切向度量在短领内统一可比于 $t=0$ 的度量。令
$$
u(y,t)=\varphi(y)\chi(t)e^{-\alpha t},
$$
其中 $\chi=1$ 在 $t=0$ 附近，且在领末端之前光滑截为零。若 $A=\int_{\partial\Omega}|\varphi|^2>0$，则 $\|\gamma u\|^2=A$，$\|u\|^2=A/(2\alpha)+O(\alpha^{-2})$。法向能量为 $\alpha^2\|u\|^2$ 加上指数小的截断项；这是因为导数中含 $\chi'$ 的项所在处 $t$ 与零保持正距离。切向能量为 $O(\alpha^{-1})$。因此 Rayleigh 商是
$$
\alpha^2-\frac{\alpha A}{A/(2\alpha)+O(\alpha^{-2})}+O(1)
=-\alpha^2+O(\alpha).
$$
不同小片上的函数、梯度和迹均不相交，任何线性组合的 Rayleigh 商不超过各试探函数的最大值。用这个 $k$ 维空间做极小极大，就与下界合成（28.1）。

这个论证写出了厚度约为 $1/\alpha$ 的试探层和平方主项，但不把剩余的线性项算成零。光滑区域的曲率修正与更精细的误差见 [Pankrashkin–Popoff](https://arxiv.org/abs/1407.3087)。带角区域不能直接套用这里的法向场和短领，习题会给出前导常数也改变的例子。

## 28.2　区间负谱的存在与双峰分裂

令区间为 $(-a,a)$，两端采用相同吸引强度 $\alpha$。若负特征值为 $-\kappa^2$（$\kappa>0$），偶、奇函数分别与 $\cosh(\kappa x)$、$\sinh(\kappa x)$ 成比例。两端条件经反射只需检验 $a$ 端，给
$$
\kappa_{\mathrm e}\tanh(a\kappa_{\mathrm e})=\alpha,\qquad
\kappa_{\mathrm o}\coth(a\kappa_{\mathrm o})=\alpha .
\tag{28.2}
$$

**命题 28.2（阈值与指数分裂）。** 偶负模态恰有一个，对所有 $\alpha>0$ 存在；奇负模态恰在 $\alpha>1/a$ 存在，且此时也只有一个。固定 $a$，当 $\alpha\to+\infty$ 时，两者的能量差为
$$
(-\kappa_{\mathrm o}^2)-(-\kappa_{\mathrm e}^2)
=8\alpha^2 e^{-2a\alpha}+O(\alpha^3 e^{-4a\alpha}).
\tag{28.3}
$$

**证明。** 偶方程左端严格递增，从零到无穷。奇方程左端从 $1/a$ 到无穷，严格递增，因为对 $z>0$，$(z\coth z)'=(\sinh z\cosh z-z)/\sinh^2 z>0$；分子在零处为零，导数是 $\cosh(2z)-1>0$。边界条件反射不变，负本征函数的奇、偶部分本身仍满足同一方程，故这两种求根已列全。

记 $b=e^{-2a\alpha}$。偶根大于 $\alpha$，奇根小于 $\alpha$。从（28.2）变形，得到
$$
\kappa_{\mathrm e}-\alpha=(\kappa_{\mathrm e}+\alpha)e^{-2a\kappa_{\mathrm e}},
\qquad
\alpha-\kappa_{\mathrm o}=(\kappa_{\mathrm o}+\alpha)e^{-2a\kappa_{\mathrm o}}.
$$
第一式中指数不超过 $b$，所以 $\kappa_{\mathrm e}-\alpha=O(\alpha b)$。对第二式，$z\coth z=z+2z/(e^{2z}-1)\le z+1$ 给 $\kappa_{\mathrm o}\ge\alpha-1/a$，于是指数至多 $e^2 b$，得到 $\alpha-\kappa_{\mathrm o}=O(\alpha b)$。将这两个初始估计各代回对应式的右端，便有
$$
\kappa_{\mathrm e}=\alpha+2\alpha b+O(\alpha^2 b^2),\qquad
\kappa_{\mathrm o}=\alpha-2\alpha b+O(\alpha^2 b^2),
$$
其中常数可以依赖固定区间。将两根的差乘两根之和即得（28.3）。因此不能把区间上的两个端点当成完全独立；主项相同并不等于精确重根。

## 习题

<div data-mb-exercise="ch28-ex01">

在半直线 $[0,\infty)$ 的零端采用吸引强度 $\alpha>0$。证明形式 $\int_0^\infty |u'|^2-\alpha|u(0)|^2$ 的最低 Rayleigh 商为 $-\alpha^2$，写出达到它的归一函数。

</div>

<div data-mb-exercise="ch28-ex02">

在对称区间 $(-a,a)$ 两端施加吸引。判断 $\alpha a=1/2,1,2$ 时分别有多少负特征值，并在临界情形找出零模态及其重数。

</div>

<div data-mb-exercise="ch28-ex03">

在 $(0,L)$ 左端为吸引 Robin、右端为 Dirichlet。求负特征值的存在阈值和方程，并给出 $\alpha\to\infty$ 时该负特征值相对 $-\alpha^2$ 的首个指数修正。

</div>

<div data-mb-exercise="ch28-ex04">

在长方体 $\prod_{j=1}^d(0,L_j)$ 的所有面上用相同强度的吸引 Robin 条件。用逐坐标的 Rayleigh 下界和一个乘积试探函数证明最低能量是各区间最低能量之和，进而求其前导常数。

</div>

<div data-mb-exercise="ch28-ex05">

对区间中已存在的偶、奇负模态，各自用其对应的 $\kappa$。固定 $0<\delta<a$，证明归一化模态在 $[-a+\delta,a-\delta]$ 的平方质量是 $O(e^{-2\kappa\delta})$（$\alpha\to\infty$）。

</div>
