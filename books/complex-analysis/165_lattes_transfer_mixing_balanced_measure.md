# 第一百六十五章 Lattès 转移算子、Fourier 模式混合与平衡概率唯一性

上一章由格网求积获得逆像测度的一致等分布。本章将规范化逆像平均视为转移算子，证明其与正向迭代算子关于不变测度的对偶关系；进而建立相关衰减估计，并计算环面 Fourier 字符在转移算子下的像。最后证明计重逆像平衡概率的唯一性，区分该性质与通常的正向不变性。

## 165.1 环面逆像平均和球面转移算子

沿用第164章的复环面 $E=\mathbb C/\Lambda$、自同源 $\varphi_c$、$N=|c|^2>1$，归一面积 $\lambda_E$。对连续复函数 $f:E\to\mathbb C$ 定义

$$
(\mathcal L_E f)(z)=\frac1N\sum_{\varphi_c(w)=z}f(w).
$$

同源无分歧，故任一目标点的充分小邻域上存在 $N$ 张全纯逆支。局部平均为连续函数，故 $\mathcal L_E f$ 连续，且与逆支编号无关。由定义，$\mathcal L_E 1=1$，若 $f\ge0$ 则 $\mathcal L_E f\ge0$，并有 $\|\mathcal L_E f\|_\infty\le\|f\|_\infty$。

对应球面有理映射 $R=R_c$、双覆盖 $\pi=\wp_\Lambda$，定义按局部度数计重的转移算子

$$
(\mathcal L f)(y)=\frac1N\sum_{R(x)=y}e_R(x)f(x).
$$

第164章的提升计数已证明精确关系

$$
\boxed{(\mathcal L f)\circ\pi=\mathcal L_E(f\circ\pi).}
$$

因此即使 $y$ 是分歧值，$\mathcal L f$ 仍连续：右端连续，且关于 $z\mapsto-z$ 为偶，因 $\varphi_c$ 与取负交换；通过紧空间到 Hausdorff 球面空间的连续商映射 $\pi$，它唯一下降为球面连续函数。这里也可直接用该等式说明定义在分歧点的连续性，而无需选择会在分歧附近交换的球面逆支。正性、常数保持及统一范数收缩由环面性质或总度数为 $N$ 得到。

两种转移算子的迭代均表示高阶逆像平均。环面上每次求逆像有 $N$ 个点，迭代 $k$ 次得到 $N^k$ 个不同逆像，每个逆像确定唯一的长度为该次数的路径；利用提升关系或局部度数的复合乘法公式，得到

$$
\mathcal L^k f(y)=\frac1{N^k}\sum_{R^{\circ k}(x)=y}
e_{R^{\circ k}}(x)f(x)=\int f\,d\mu_{k,y}.
$$

记 $\mu=\pi_*\lambda_E$，第164章给

$$
\|\mathcal L^k f-\textstyle\int f\,d\mu\|_\infty\le
\omega_{f\circ\pi}(D/|c|^k).
$$

故对每个连续函数，$\mathcal L^k f$ 一致收敛到其积分均值。

## 165.2 不变测度下的前向—后向对偶

在环面上，对于连续函数 $f,g$，用同源的局部逆支分割积分，同源的面积 Jacobian 恰为 $N$，得到

$$
\int_E f(w)g(\varphi_c w)\,d\lambda_E(w)
=\int_E(\mathcal L_E f)(z)g(z)\,d\lambda_E(z).
$$

在各局部逆支对应的源区域换元，每一项贡献面积因子 $1/N$；对目标点的所有逆像求和即得 $\mathcal L_E f$。此式对复值 $f,g$ 成立，且为双线性配对。采用 Hilbert 空间内积时，应将其中一个函数取共轭。

由 $f=g=1$ 的特殊情形以及取 $f=1$ 或 $g=1$，可分别得到正向面积不变性及 $\int\mathcal L_E f=\int f$。对球面测试函数通过 $\pi$ 提升后应用上述关系，给

$$
\boxed{\int_{\mathbb P^1} f(x)g(Rx)\,d\mu(x)
=\int_{\mathbb P^1}(\mathcal L f)(y)g(y)\,d\mu(y).}
$$

以及 $\int\mathcal L f\,d\mu=\int f\,d\mu$、$\int g\circ R\,d\mu=\int g\,d\mu$。用 Jensen 不等式于每个逆像的有限加权平均（总权重为一），有 $|\mathcal L f|^2\le\mathcal L(|f|^2)$。因此积分在不变测度下给 $\|\mathcal L f\|_{L^2(\mu)}\le\|f\|_{L^2(\mu)}$。连续函数在这个紧度量空间的有限 Borel 测度下稠密于 $L^2(\mu)$，故 $\mathcal L$ 唯一连续延拓为 $L^2(\mu)$ 收缩算子。正向 Koopman 算子 $Uf=f\circ R$ 由不变性是 $L^2$ 等距算子；上述对偶恒等式由密度传递后表明 $\mathcal L=U^*$。

在上述延拓中，$U$ 与 $\mathcal L$ 保持常数与积分，因而均保持均值零闭子空间。由 $\mathcal L U=I$ 在连续函数上成立且两者均有界，此恒等式在整个 $L^2(\mu)$ 上成立。

## 165.3 环面 Fourier 字符上的精确作用

将 $\mathbb C$ 视为实二维欧氏空间，定义对偶格

$$
\Lambda^*=\{\xi\in\mathbb C:\operatorname{Re}(\bar\xi\lambda)\in\mathbb Z
\quad\forall\lambda\in\Lambda\}.
$$

对 $\xi\in\Lambda^*$，字符 $\chi_\xi(z)=e^{2\pi i\operatorname{Re}(\bar\xi z)}$ 为环面周期函数。它们组成 $L^2(E,\lambda_E)$ 的正交归一基：选 $\Lambda$ 的实基把环面坐标化为 $(\mathbb R/\mathbb Z)^2$，对偶格正好对应整数二维频率，由普通 Fourier 级数完备性得结论。

对该自同源，正向作用 $U_E f=f\circ\varphi_c$ 满足

$$
U_E\chi_\xi=\chi_{\bar c\,\xi}.
$$

因为 $\operatorname{Re}(\bar\xi c z)=\operatorname{Re}(\overline{\bar c\xi}z)$，且 $\bar c\xi$ 属于对偶格（$c\Lambda\subset\Lambda$）。所以非零频率在 $k$ 步后模长被放大 $|c|^k$。

反向作用则为

$$
\boxed{
\mathcal L_E\chi_\xi=
\begin{cases}
\chi_{\xi/\bar c},&\xi\in\bar c\Lambda^*,\\
0,&\xi\notin\bar c\Lambda^*.
\end{cases}}
$$

证明：取目标 $z$ 的一个原像 $w_0$，则核陪集表示给 $\mathcal L_E\chi_\xi(z)=\chi_\xi(w_0)N^{-1}\sum_{h\in K_c}\chi_\xi(h)$。若字符在核 $K_c$ 上非平凡，选一个 $h_0$ 使 $\chi_\xi(h_0)\ne1$，平移重排核使其和等于 $\chi_\xi(h_0)$ 乘原和，从而原和为零。若在核上平凡，则归一化和为一。由于 $K_c=c^{-1}\Lambda/\Lambda$，平凡条件恰是对任意 $\lambda\in\Lambda$ 有 $\operatorname{Re}(\bar\xi c^{-1}\lambda)\in\mathbb Z$，即 $\xi/\bar c\in\Lambda^*$。此时 $\chi_\xi(w_0)=\chi_{\xi/\bar c}(z)$，得到表达式。

因此，转移算子将不可被 $\bar c$ 整除的 Fourier 模式映为零，将可整除的模式映为低频模式。对每个固定非零 $\xi$，当 $k$ 充分大时，$\xi/\bar c^{\,k}$ 的模长小于对偶格最短非零向量的长度，故不再属于 $\Lambda^*$，从而 $\mathcal L_E^k\chi_\xi=0$。任意有限三角多项式经充分多次转移后即等于其常数均值。

球面的函数经 $\pi$ 提升恰为环面上关于取负偶的连续函数。因此球面上对应的是 $\chi_\xi+\chi_{-\xi}$ 等偶频率组合，而非任意单个字符。上述降频或消失公式与取负交换，和球面转移的定义相容。

## 165.4 混合性及定量相关衰减

对球面的连续测试 $f,g$，重复第2节对偶公式，

$$
\int f(x)g(R^{\circ k}x)\,d\mu(x)
-\left(\int f\,d\mu\right)\left(\int g\,d\mu\right)
=\int\left(\mathcal L^k f-\int f\,d\mu\right)g\,d\mu .
$$

应用第1节的一致收敛估计，得

$$
\boxed{\left|\int f(g\circ R^{\circ k})\,d\mu-\int f\,d\mu\int g\,d\mu\right|
\le \|g\|_{L^1(\mu)}\,\omega_{f\circ\pi}(D/|c|^k).}
$$

所以相关趋零，系统相对于 $\mu$ 为混合。更具体地，若 $f$ 为球面 Lipschitz 函数，则上界不超过 $C_\pi D\,\operatorname{Lip}(f)\|g\|_1|c|^{-k}$。这给出指数相关衰减，且第二个测试函数只需 $L^1$（对连续 $f$ 固定，使用 $L^1$ 近似与正向测度不变性传递对偶关系即可）。对两个 $L^2$ 函数的普通混合性，由连续函数稠密及 $f\mapsto f\circ R^k$ 的等距性推广：先用连续测试近似两函数，Cauchy–Schwarz 控制近似误差，而且界与 $k$ 无关，再让 $k\to\infty$ 及近似误差趋零。由此也可得测度论遍历性：若可测集 $A$ 在 $R^{-1}$ 下模零不变，则其指示函数在正向作用下不变，混合性取两个指示函数时给 $\mu(A)=\mu(A)^2$，故 $\mu(A)\in\{0,1\}$。

应注意上述指数率要求额外正则性，不能宣称在整个均值零 $L^2$ 子空间上 $\mathcal L^k$ 的算子范数指数下降。事实上对任一均值零且非零的 $g\in L^2(\mu)$，令 $f_k=g\circ R^{\circ k}$，则 $\|f_k\|_2=\|g\|_2$，且 $\mathcal L^k f_k=g$（对连续函数由逆像定义即见，再经密度推广）。所以在均值零空间上的算子范数实际恰为一。这与每个固定 $L^2$ 函数 $\mathcal L^k f$ 向其均值收敛不矛盾：后者可由连续逼近及收缩性证明，只是不对所有单位范数函数统一给出速度。

具体地，若 $f\in L^2(\mu)$，任取连续函数 $f_0$，则

$$
\|\mathcal L^k f-\mu(f)\|_2\le 2\|f-f_0\|_2+\|\mathcal L^k f_0-\mu(f_0)\|_2.
$$

先固定 $f_0$ 令 $k\to\infty$，再利用连续函数的稠密性，即得强收敛。这里的近似函数可以依赖于原函数，但在上述极限中不依赖于 $k$。

## 165.5 等权逆像平衡概率的唯一性

称球面 Borel 概率 $\nu$ 为平衡（针对这里计重的逆像平均），若对每个连续测试 $f$，

$$
\int\mathcal L f\,d\nu=\int f\,d\nu.
$$

这等价于转移算子的对偶固定概率。由第2节，$\mu$ 显然平衡。若任意概率 $\nu$ 平衡，则归纳有 $\int f\,d\nu=\int\mathcal L^k f\,d\nu$；由第1节 $\mathcal L^k f$ 一致趋向 $\int f\,d\mu$，在概率测度下取极限，得到

$$
\int f\,d\nu=\int f\,d\mu\quad\text{对所有连续 }f.
$$

由紧空间有限 Borel 测度的唯一性（Riesz 表示定理），可知 $\nu=\mu$。因此逆像平衡概率唯一。

平衡必然推出一般正向不变性，因为 $\mathcal L(f\circ R)=f$ 直接由逆像定义和所有映射度数之和为 $N$ 得到；代入平衡条件即 $\int f\circ R\,d\nu=\int f\,d\nu$。但反向不成立。例如无平移 Lattès 映射有固定点 $\infty=\pi(0)$，其 Dirac 概率 $\delta_\infty$ 为正向不变。然而第163章证明 $R$ 在所有二挠点的球面像处局部度数为一，故 $\infty$ 作为自身逆像只贡献一个单位重数；因 $N>1$，还有其他逆像。取连续测试函数 $f$，在 $\infty$ 取一而在其所有其他逆像取零（有限点集上可构造这样的连续函数），则 $\mathcal L f(\infty)=1/N\ne f(\infty)=1$，故 $\delta_\infty$ 不平衡。

正向不变概率不唯一，而计重逆像平衡概率唯一，即归一化环面面积的推前 $\mu$。由第164章，该概率亦为计重逆像测度与周期点等权测度的共同极限。

## 习题

<div data-mb-exercise="ch165-ex01">

证明环面与球面计重转移算子的提升关系及连续性、正性、统一范数收缩，并说明迭代的计重含义。

</div>

<div data-mb-exercise="ch165-ex02">

通过同源逆支换元证明前向—后向对偶关系，以及球面转移算子在不变测度的 $L^2$ 空间上为 Koopman 伴随。

</div>

<div data-mb-exercise="ch165-ex03">

推导环面 Fourier 字符的正向作用与反向转移公式，证明非零固定频率及有限三角多项式的均值零部分会被充分多次转移消去。

</div>

<div data-mb-exercise="ch165-ex04">

用逆像一致估计证明混合、Lipschitz 相关衰减及遍历性；同时证明均值零 $L^2$ 空间上的转移迭代算子范数恰为一。

</div>

<div data-mb-exercise="ch165-ex05">

证明逆像平衡概率唯一、必正向不变，使用无穷远固定点的 Dirac 概率说明普通正向不变性不能反推平衡性。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十五章)
