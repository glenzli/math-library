# 第二十二章　把 Morse 函数放进微分算子的系数，怎样从谱里读出临界点指标

前面从二次正规形、临界带、梯度流线理解 Morse 函数怎样记录流形的拓扑。这一章换一个入口：把函数乘一个实参数后，利用指数乘法去变形外微分，再以变形后的外微分和其形式伴随构造非负 Laplace 算子。上同调在这个变换下不变，但能量会越来越集中到临界点。对于精确的 Euclidean 非退化二次型，这个局部模型完全可算：每个方向对应一个一维 Hermite 谱，而外积方向是否出现，恰由 Hessian 特征值的符号决定。我们将独立证明这个局部结论，并且明确它和一般紧流形上的全局谱渐近之间的区别。

## 22.1 变形的外微分与上同调

设 $M$ 是光滑 Riemann 流形、$f:M\to\mathbb R$ 为光滑函数，参数 $t\ge0$。对光滑微分形式定义
$$
d_t\alpha=e^{-tf}d(e^{tf}\alpha)=d\alpha+t\,df\wedge\alpha .
\tag{22.1}
$$
这是一次运算：将 $k$ 次形式送到 $k+1$ 次形式。由 $d^2=0$，直接按指数乘法共轭知 $d_t^2=0$。而乘 $e^{tf}$ 的映射可逆并满足 $d(e^{tf}\alpha)=e^{tf}d_t\alpha$，故光滑 de Rham 复形与变形复形同构，它们的上同调自然同构。

内积来自 Riemann 度量与体积元。写 $\delta$ 为普通外微分 $d$ 的形式伴随，$\iota_{\nabla f}$ 为沿梯度向量的内插。楔乘 $df$ 的逐点伴随恰为 $\iota_{\nabla f}$：在任意正交余标架下，楔乘增加一个方向，内插删去同一方向，符号对应。因此
$$
d_t^\ast=\delta+t\iota_{\nabla f}
=e^{tf}\delta e^{-tf}.
\tag{22.2}
$$
最后一个表达式也可直接由（22.1）的形式伴随核对（指数乘法自伴）。在没有边界或对紧支撑光滑形式计算时，分部积分没有边界贡献。

定义变形 Laplace 算子
$$
\Delta_t=d_t d_t^\ast+d_t^\ast d_t.
$$
它保持形式次数，对无边界光滑测试形式有
$$
\langle\Delta_t\alpha,\alpha\rangle
=\|d_t\alpha\|^2+\|d_t^\ast\alpha\|^2\ge0 .
\tag{22.3}
$$
这条能量恒等式说明要寻找低谱形式，必须同时控制两种微分。尽管 $d_t$ 的上同调不变，$e^{tf}$ 并不是一般的等距映射，故不能断言 $\Delta_t$ 与普通 Laplace 算子具有同一个谱。

## 22.2 Euclidean 二次模型的算子展开

在 $\mathbb R^n$ 的 Euclidean 度量上，设
$$
f(x)=\frac12\sum_{i=1}^n\lambda_i x_i^2,\qquad \lambda_i\ne0 .
$$
这是真正的对角二次函数，不含高阶项；其 Morse 指标是负 $\lambda_i$ 的数目 $r$。记 $E_i$ 为左楔乘 $dx_i$，$I_i$ 为内插 $\partial/\partial x_i$，它们满足
$$
E_i I_j+I_j E_i=\delta_{ij}\operatorname{id},
\qquad E_i E_j+E_j E_i=I_i I_j+I_j I_i=0 .
\tag{22.4}
$$
这些恒等式可沿正交外积基直接验证：内插要么删去该方向，要么给零；先增加与后删除同一方向相加为恒等，其他方向换序带负号。

定义标量一阶算子
$$
A_i=\partial_i+t\lambda_i x_i,\qquad
B_i=-\partial_i+t\lambda_i x_i.
$$
由（22.1）、（22.2），此时 $d_t=\sum_i E_i A_i$，$d_t^\ast=\sum_i I_i B_i$，起初在 Schwartz 形式上计算。这类形式的系数及任意导数都快速衰减。

**定理 22.1（二次模型的对角形式）。** 定义 $P_i=E_iI_i$ 为外积基中含有 $dx_i$ 的投影。那么
$$
\Delta_t=\sum_{i=1}^n
\bigl(-\partial_i^2+t^2\lambda_i^2 x_i^2+t\lambda_i(2P_i-1)\bigr).
\tag{22.5}
$$

**证明。** 将 $d_t d_t^\ast+d_t^\ast d_t$ 展开。对于 $i\ne j$，$A_i,B_j$ 作用在独立实变量，互相交换，故对应的和由 $E_iI_j+I_jE_i=0$ 消掉。对于同一方向 $i$，有
$$
A_i B_i=-\partial_i^2+t^2\lambda_i^2x_i^2+t\lambda_i,\qquad
B_i A_i=-\partial_i^2+t^2\lambda_i^2x_i^2-t\lambda_i.
$$
这是展开乘积后使用 $\partial_i x_i-x_i\partial_i=1$ 得到的。余下的贡献为 $E_iI_i A_iB_i+I_iE_i B_iA_i$。将 $E_iI_i=P_i$ 和 $I_iE_i=1-P_i$ 代入，就得到（22.5）。$P_i$ 是所述投影也可直接核对：含 $dx_i$ 的有序外积，先内插再楔回所得符号相消，给原形式；不含该方向则内插为零。

因此在 $dx_J=dx_{j_1}\wedge\cdots\wedge dx_{j_k}$（$j_1<\cdots<j_k$）的一条外积基分量上，设 $\eta_i=\mathbf 1_{i\in J}$，算子仅为各方向标量谐振子的和，再加上常数 $t\sum_i\lambda_i(2\eta_i-1)$。这里的谐振子只是一个明确的二阶微分算子模型。

## 22.3 一维 Hermite 算子的完整谱

先在一维令 $a>0$，取
$$
H_a=-\frac{d^2}{dx^2}+a^2x^2,\qquad
C=\frac{d}{dx}+ax,\quad C^\ast=-\frac{d}{dx}+ax .
$$
在快速衰减函数上，$H_a=C^\ast C+a$、$CC^\ast-C^\ast C=2a$。归一化高斯 $\phi_0=(a/\pi)^{1/4}e^{-ax^2/2}$ 满足 $C\phi_0=0$ 且 $\|\phi_0\|_2=1$。

**引理 22.2（Hermite 基与谱）。** 定义
$$
\phi_m=\frac{(C^\ast)^m\phi_0}{\sqrt{(2a)^m m!}},\qquad m=0,1,2,\ldots .
$$
则 $H_a\phi_m=a(2m+1)\phi_m$；它们构成 $L^2(\mathbb R)$ 的正交归一基。

**证明。** 由换位式 $[C,C^\ast]=2a$，归纳得 $C(C^\ast)^m\phi_0=2am(C^\ast)^{m-1}\phi_0$，因为最后作用在基态上的 $C$ 给零。又 $[H_a,C^\ast]=2aC^\ast$，于是每升一级，特征值增加 $2a$。基态特征值是 $a$，得到所称特征值。范数递推由伴随计算：
$$
\|(C^\ast)^m\phi_0\|^2
=2am\|(C^\ast)^{m-1}\phi_0\|^2 .
$$
从 $\|\phi_0\|=1$ 得 $\|(C^\ast)^m\phi_0\|^2=(2a)^m m!$。不同 $m$ 的特征值不同，且 $H_a$ 在 Schwartz 函数上对称，所以这些向量互相正交。

再证明完备。每次施加 $C^\ast$ 到 $p(x)e^{-ax^2/2}$，所得为 $(2axp-p')e^{-ax^2/2}$；故 $\phi_m$ 是次数恰为 $m$ 且首项非零的多项式乘高斯。它们的线性张成与所有多项式乘高斯的张成相同。若 $g\in L^2$ 与全部这些函数正交，定义
$$
F(z)=\int_{\mathbb R}\overline{g(x)}e^{-ax^2/2}e^{zx}\,dx,\qquad z\in\mathbb C.
$$
Cauchy–Schwarz 及 Gaussian 衰减保证在每个紧 $z$ 区间可积分任意次数的导数，从而 $F$ 整；原来的正交性使 $F$ 在零点所有导数为零，故 $F\equiv0$。令 $z$ 为纯虚数，得到可积函数 $\bar g(x)e^{-ax^2/2}$ 的 Fourier 变换恒零。使用通常的 $L^1$ Fourier 唯一性定理，它几乎处处为零，于是 $g=0$。所以正交补为零，所构造序列为完全正交归一基。

## 22.4 二次临界点的零模和谱隙

对 $t>0$，在每个方向取 $a_i=t|\lambda_i|$，使用上一节的各一维 Hermite 基 $\phi_{m_i}^{(i)}$。张量积函数乘以常量外积基形成整个形式 $L^2$ 空间的正交归一基；完备性来自各坐标 Hilbert 空间的张量积基（也可由 Fubini 逐次使用一维完备性）。基向量记为
$$
\Phi_{\mathbf m,J}(x)=
\left(\prod_{i=1}^n\phi^{(i)}_{m_i}(x_i)\right)dx_J .
$$

**定理 22.3（二次 Witten 模型的谱）。** 在上述完整模型中，$\Delta_t$ 对 $\Phi_{\mathbf m,J}$ 的特征值为
$$
\begin{aligned}
\mu(\mathbf m,J)
&=t\sum_i\bigl(|\lambda_i|(2m_i+1)+\lambda_i(2\eta_i-1)\bigr)\\
&=2t\sum_i|\lambda_i|\bigl(m_i+\mathbf 1_{\eta_i\ne\mathbf 1_{\lambda_i<0}}\bigr),
\end{aligned}
\tag{22.6}
$$
其中 $m_i\ge0$，$\eta_i=\mathbf1_{i\in J}$。零特征空间只有一维，发生在形式次数 $r$，其单位范数生成元为
$$
\Phi_0(x)=\left(\prod_i(t|\lambda_i|/\pi)^{1/4}\right)
\exp\left(-\frac t2\sum_i|\lambda_i|x_i^2\right)
\bigwedge_{\lambda_i<0}dx_i .
\tag{22.7}
$$
全部正特征值至少为 $2t\min_i|\lambda_i|$。

**证明。** 将每个方向的 Hermite 特征值 $a_i(2m_i+1)$ 及 $P_i$ 在外积基上的本征值 $\eta_i$ 代入（22.5），得第一行。若 $\lambda_i>0$，该项化成 $2t\lambda_i(m_i+\eta_i)$；若 $\lambda_i<0$，则为 $2t|\lambda_i|(m_i+1-\eta_i)$，合成第二行。所有项皆非负，零值恰要求每个 $m_i=0$ 且 $\eta_i=\mathbf1_{\lambda_i<0}$，因此仅有（22.7），其次数是负特征值数。一个非零和至少含一份 $2t|\lambda_i|$，所以正特征值有上述下界；在最小 $|\lambda_i|$ 的方向把 $m_i$ 增一、其他条件不变即可取到这个谱隙。

上述算子的谱解释可具体采用这份正交完备基的对角自伴算子：定义域为满足 $\sum_{\mathbf m,J}|\mu(\mathbf m,J)c_{\mathbf m,J}|^2<\infty$ 的系数序列。它与 Schwartz 形式上原来的微分算子相符：对 Schwartz 输入分部积分，与每个 Schwartz 特征向量配对后给出相应乘子，输出仍平方可积。反过来有限特征向量和在该对角定义域的图范数下稠密，故此自伴实现也是这些有限和上算子的闭包。因此谱公式并非只列出若干候选局部解。由于特征值随 $\sum_i m_i$ 增长而趋向无穷，每个有限谱范围只有有限重数。

例如 $\lambda=(1,-2)$ 时，临界点指标一，零形式的外积因子为 $dx_2$。先不激发任何 Hermite 次数，若改用零次形式，第二方向的符号不匹配，最低可能能量是 $4t$；若改用二次形式，则第一方向不匹配，最低可能能量是 $2t$。这说明整个局部谱除了 Hessian 的符号外，还保留各特征值绝对大小。

此处只处理整个 Euclidean 空间上的精确二次模型，而不是在任意流形上直接用正交坐标去掉度量和高阶项。Witten 的原文 [Supersymmetry and Morse theory](https://people.maths.ox.ac.uk/beem/papers/morse_theory_witten.pdf) 进一步建立整体低谱与 Morse 复形的关系；下一章先在圆周上证明能够无近似地核查的整体变分结论。

## 习题

<div data-mb-exercise="ch22-ex01">

在一维取 $f(x)=-x^2/2$、$t>0$，分别写出零次和一次形式的 Witten 算子，求两者最低特征值以及唯一零模。

</div>

<div data-mb-exercise="ch22-ex02">

取三维二次模型 $\lambda=(2,-3,-1)$，$t>0$。确定零模的形式次数；当各 Hermite 次数为零时，分别求 $dx_1$、$dx_2$、$dx_1\wedge dx_3$、体积形式的特征值。

</div>

<div data-mb-exercise="ch22-ex03">

一维取 $a>0$，用 $C^\ast=-d/dx+ax$ 将基态升至第一、第二 Hermite 级，写出归一化函数并核对其特征值。

</div>

<div data-mb-exercise="ch22-ex04">

对一般二次模型，固定形式次数 $k>r$。证明此次数中最低特征值等于 $2t$ 乘所有正 $\lambda_i$ 中最小的 $k-r$ 个值之和；写出 $k<r$ 的对应公式。

</div>

<div data-mb-exercise="ch22-ex05">

证明对任一与（22.7）正交的平方可积形式，若其在 $\Delta_t$ 的定义域中，则能量满足 $\langle\Delta_t\alpha,\alpha\rangle\ge2t\min_i|\lambda_i|\|\alpha\|^2$；说明常数何时可达到。

</div>
