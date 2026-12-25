# 第三十四章　一维量子谐振子为什么有一列完整的离散能级

在前面的有限维量子模型中，一个自伴矩阵可以直接对角化。现在考察一维位置连续的粒子，Hamilton 量是二阶微分表达式而非有限矩阵。即使列出了一批形式本征函数，也还要回答两件事：这些本征函数是否张成整个状态空间？微分表达式的哪个自伴实现对应这些能级？下面对最基本的量子谐振子完整解决这两个问题。它也是理解连续变量量子态和振子场模的标准起点。

## 34.1　从位置与动量构造升降算子

考虑质量 $m>0$、角频率 $\omega>0$ 的一维谐振子。用 $\hbar>0$ 表示约化 Planck 常数，令无量纲位置 $q=\sqrt{m\omega/\hbar}\,x$，将位置波函数通过相应的幺正尺度变换移至 $\mathcal H=L^2(\mathbb R,dq)$。内积约定为第一变量共轭线性。形式 Hamilton 量为
$$
 H_{\mathrm{form}}=\frac{\hbar\omega}{2}
 \left(-\frac{d^2}{dq^2}+q^2\right).
 \tag{34.1}
$$
首先只在 Schwartz 空间 $\mathcal S(\mathbb R)$ 上进行微分与积分分部，避开定义域问题。在此定义 $Q\psi=q\psi$、$P\psi=-i\psi'$，并置
$$
 a=\frac{Q+iP}{\sqrt2}=\frac{q+d/dq}{\sqrt2},\qquad
 a^\dagger=\frac{Q-iP}{\sqrt2}=\frac{q-d/dq}{\sqrt2}.
 \tag{34.2}
$$
符号 $a^\dagger$ 此处先表示由积分分部得到的形式伴随表达式；它们在 Schwartz 空间保持该空间。直接由乘积法则得
$$
 [a,a^\dagger]=I,\qquad
 N=a^\dagger a=\tfrac12(Q^2+P^2-I),\qquad
 H_{\mathrm{form}}=\hbar\omega(N+\tfrac12 I).
 \tag{34.3}
$$
$N$ 的二次型是 $\langle \psi,N\psi\rangle=\|a\psi\|_2^2\ge0$，故最低可能形式能量为 $\hbar\omega/2$。这一下界不是事先假定的能量公式，而是乘法因子与微分因子不交换所带来的常数。谐振子的常规升降算子推导可对照 [MIT 量子物理课程第 8 讲](https://www.ocw.mit.edu/courses/8-04-quantum-physics-i-spring-2013/resources/lecture-8/)。

## 34.2　构造出所有本征函数还要证明它们完备

从 $a\phi_0=0$ 解得归一化基态
$$
 \phi_0(q)=\pi^{-1/4}e^{-q^2/2}
$$
（允许再乘任意模长为 $1$ 的相位）。递归定义
$$
 \phi_n=\frac{(a^\dagger)^n}{\sqrt{n!}}\phi_0,\quad n=0,1,\ldots.
$$

**定理 34.1（Hermite 正交完备系）。** 上述函数构成 $L^2(\mathbb R)$ 的一组正交归一基，且
$$
 \begin{aligned}
 a\phi_n&=\sqrt n\,\phi_{n-1},&
 a^\dagger\phi_n&=\sqrt{n+1}\,\phi_{n+1},\\
 H_{\mathrm{form}}\phi_n&=\hbar\omega(n+\tfrac12)\phi_n .
 \end{aligned}
 \tag{34.4}
$$
第一式在 $n=0$ 时为零。

**证明。** 由交换关系与归纳法 $a(a^\dagger)^n=(a^\dagger)^n a+n(a^\dagger)^{n-1}$，而 $a\phi_0=0$，因此得第一条升降关系，第二条来自定义。于是 $N\phi_n=n\phi_n$。在 Schwartz 空间 $N$ 对称，不同实本征值对应正交向量。而
$$
 \|a^\dagger\phi_n\|^2=\langle\phi_n,aa^\dagger\phi_n\rangle
 =(n+1)\|\phi_n\|^2 .
$$
结合已归一化的 $\phi_0$ 及第二个升降式，所有 $\phi_n$ 也都归一化。本征能量随 (34.3) 得到。

现在独立证明完备性。若 $p$ 是多项式，
$$
 a^\dagger[p(q)e^{-q^2/2}]=\tfrac1{\sqrt2}[2qp(q)-p'(q)]e^{-q^2/2}.
$$
所以 $\phi_n$ 为次数恰为 $n$、首项系数非零的实多项式乘同一高斯。前 $n+1$ 个多项式张成所有次数不超过 $n$ 的多项式。设 $f\in L^2$ 与全部 $\phi_n$ 正交，便知
$$
 \int_{\mathbb R}q^n e^{-q^2/2} f(q)\,dq=0\qquad(n=0,1,\ldots).
$$
定义复变量函数
$$
 F(z)=\int_{\mathbb R}e^{-q^2/2}f(q)e^{zq}\,dq,\qquad z\in\mathbb C.
$$
在任何紧 $z$ 集上，被积函数及任意阶 $z$ 导数，都由 $|f(q)|\,|q|^k e^{-q^2/2+M|q|}$ 这类可积函数支配（用 Cauchy–Schwarz 即得可积），故 $F$ 是整函数，且 $F$ 在零点的所有导数为零。整函数的 Taylor 展开给 $F\equiv0$，特别 $F(it)=0$ 对所有实 $t$ 成立。这正是 $e^{-q^2/2}f(q)\in L^1$ 的 Fourier 变换取相反符号的结果。由 $L^1$ Fourier 变换的唯一性，该函数几乎处处为零，因为高斯处处正，便有 $f=0$ 几乎处处。零正交补证明该正交系完备。证毕。

由此也得到经典 Hermite 多项式的表示 $\phi_n(q)=\pi^{-1/4}(2^n n!)^{-1/2}H_n(q)e^{-q^2/2}$，其中 $H_0=1$、$H_{n+1}=2qH_n-H_n'$。在完整状态空间中，任意平方可积状态都有唯一的平方可和 Hermite 系数序列；仅列出式 (34.4) 而不证完备，尚不足以排除其他谱成分。

## 34.3　用这组基建立自伴的 Hamilton 量

**定理 34.2（实数对角实现及自然核心）。** 写 $E_n=\hbar\omega(n+1/2)$，对 $\psi=\sum_{n\ge0}c_n\phi_n$ 定义
$$
 D(H)=\left\{\psi:\sum_{n\ge0}E_n^2|c_n|^2<\infty\right\},\qquad
 H\psi=\sum_{n\ge0}E_n c_n\phi_n.
 \tag{34.5}
$$
则 $H$ 自伴、非负，谱恰为离散的 $\{E_n:n\ge0\}$。$H$ 在 Schwartz 空间与形式表达式 (34.1) 一致；有限 Hermite 线性组合是图范数核心。而且将 $H_{\mathrm{form}}$ 初始定义在 $C_c^\infty(\mathbb R)$ 上时，它的闭包正是 $H$，即该初始算子本质自伴。

**证明。** 完备基提供幺正系数变换至 $\ell^2$，(34.5) 对应最大定义域上的实数乘子算子。它对称；若 $y$ 属于伴随定义域，逐个测试标准基向量便知伴随作用只能是 $E_n y_n$，这个序列必须属于 $\ell^2$，故伴随具有同一个定义域，证明自伴。非负性来自 $E_n>0$。对任意 $\lambda\in\mathbb C$ 不在那列能量中，由于 $E_n\to+\infty$，距离 $\inf_n|E_n-\lambda|$ 为正；逆乘子 $(E_n-\lambda)^{-1}$ 有界，并且 $E_n(E_n-\lambda)^{-1}$ 也有界，故 $H-\lambda I$ 双射到 $\mathcal H$ 且有界逆。每个 $E_n$ 都有本征态，因此没有其它谱点。

对 $\psi\in\mathcal S$，$H_{\mathrm{form}}\psi\in L^2$，与 $\phi_n$ 积分分部得到其系数恰为 $E_n c_n$。Parseval 说明 $\sum E_n^2|c_n|^2<\infty$，故 $H\psi=H_{\mathrm{form}}\psi$。对 (34.5) 定义域内的 $\psi$，截断其 Hermite 级数时，函数与其 $H$ 像都在 $L^2$ 中收敛，故有限组合是核心。

最后选光滑紧支撑的截断函数 $\chi$，在 $|q|\le1$ 为 $1$，置 $\chi_R(q)=\chi(q/R)$。每个 $\chi_R\phi_n\in C_c^\infty$，且在 $L^2$ 中趋于 $\phi_n$。其形式 Hamilton 量与 $\chi_R H\phi_n$ 相差
$$
 -\frac{\hbar\omega}{2}(2\chi_R'\phi_n'+\chi_R''\phi_n),
$$
范数趋于零，因为截断导数有界且大小分别为 $O(R^{-1}),O(R^{-2})$，而 $\phi_n,\phi_n'$ 均在 $L^2$。所以初始 $C_c^\infty$ 算子的图闭包含有每个 $\phi_n$ 连同其 $H$ 像；它含有整个有限组合的图，而这些已是核心。另一方面，初始算子是闭算子 $H$ 的限制，故其闭包不能超出 $H$。二者相等，证毕。

这说明从微分表达式出发并未任意选取一个不同的边界条件来制造离散谱。在这里整个实轴和谐势确定了唯一的自伴闭包。对于其他奇异势或有限区间上的问题，定义域和边界条件可能需要另行分析。

## 34.4　量子运动由每个能级独立转相位给出

对任意平方可积初态 $\psi_0=\sum c_n\phi_n$，由自伴性获得连续幺正演化
$$
 \psi(t)=\sum_{n\ge0}c_n e^{-i\omega(n+1/2)t}\phi_n .
 \tag{34.6}
$$
级数在 $L^2$ 中收敛，范数保持不变。如果初态在 $D(H)$ 内，则可以在 $L^2$ 中对时间求导，得到 $i\hbar\dot\psi=H\psi$；一般初态不必有强时间导数。所有能量概率 $|c_n|^2$ 保持不变。在一个经典振动周期 $2\pi/\omega$ 后，所有态都乘同一个相位 $-1$；因此所有可观测概率回到原样，而波函数作为向量并不是严格复原，直到 $4\pi/\omega$ 才是全体状态的共同严格周期。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　前两个激发态。** 从 (34.2) 依次计算 $\phi_1,\phi_2$ 的显式表达式，核对它们与 $\phi_0$ 正交，并写出三个对应的本征能量。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　能级态的平均位置与动量。** 用升降算子表示 $Q,P$ 并求 $\langle \phi_n,Q\phi_n\rangle$、$\langle \phi_n,P\phi_n\rangle$、$\|Q\phi_n\|^2$ 与 $\|P\phi_n\|^2$。说明两个二次矩的单位换回物理位置与动量时如何变化。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　为什么逆算子是紧的。** 设 $\lambda$ 不属于定理 34.2 的谱。证明 $(H-\lambda I)^{-1}$ 是紧算子，并求截断到前 $N+1$ 个 Hermite 模态的逆算子与完整逆算子的算子范数之差。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　归一化状态不一定有强时间导数。** 取 $c_n=C(n+1)^{-p}$，$p>1/2$，$C>0$ 使 $\sum|c_n|^2=1$。分别判定平均能量 $\sum E_n|c_n|^2$ 是否有限，以及何时 $\psi$ 属于 $D(H)$。给出平均能量有限但不属于 $D(H)$ 的一个例子。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　单振子热统计的几何级数。** 对逆温度 $\beta>0$，利用 (34.5) 计算配分函数 $Z(\beta)=\operatorname{Tr}(e^{-\beta H})$、平均能量和能量方差。分别给出 $\beta\hbar\omega\to\infty$ 与 $\beta\hbar\omega\downarrow0$ 的平均能量主项。

</div>

[查看习题解答](SOLUTIONS.md#第三十四章)
