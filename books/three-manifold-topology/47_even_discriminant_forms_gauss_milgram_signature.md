# 第四十七章　偶整数交矩阵的正负指数，怎样由有限二次函数的 Gauss 相位恢复

三维有理同调球的链环配对可以由四维围填的整数交矩阵给出，上一章说明当对角细化存在时，有限群上还可计算一个复相位。本章证明这两类数据之间有一条精确的桥梁：对于任意非奇异偶整数对称矩阵，判别群的规范 Gauss 和等于其签名所决定的八次单位根。这就是 Gauss–Milgram 公式。证明直接使用带 Gaussian 阻尼的 Poisson 求和，因此正定、负定和不定矩阵可以统一处理。

## 47.1 偶交矩阵给出的判别二次型

令 $B$ 为非奇异对称整数 $n\times n$ 矩阵。称它为偶矩阵，如果任意 $z\in\mathbb Z^n$ 有 $z^{\mathsf T}Bz$ 为偶数，等价于每个对角元素为偶数，因为交叉项在二次表达式中都配有系数二。定义有限判别群

$$
D_B=\mathbb Z^n/B\mathbb Z^n,\qquad |D_B|=|\det B|.
$$

其判别双线性配对及二次细化为

$$
b_B([x],[y])=x^{\mathsf T}B^{-1}y\bmod\mathbb Z,\qquad
q_B([x])=\frac12 x^{\mathsf T}B^{-1}x\bmod\mathbb Z .
\tag{47.1}
$$

第一式与代表无关；若 $b_B([x],[y])=0$ 对一切 $[y]$ 成立，则取 $y$ 为各标准基向量，即 $B^{-1}x$ 的全部坐标为整数，故 $x\in B\mathbb Z^n$，配对非退化。第二式在 $x\mapsto x+Bz$ 后增加

$$
z^{\mathsf T}x+\tfrac12 z^{\mathsf T}Bz .
$$

第一项是整数，第二项因偶性也为整数，故 $q_B$ 良定义。展开平方验证它的极化为 $b_B$ 且满足齐次性。

沿用第 9 章和第 42 章的边界取向与链环约定：若 $B$ 是有理同调三球边界的四维围填交矩阵，边界生成元上的链环配对为 $-B^{-1}\bmod1$（在前章所述相应围填和同调呈示条件下）。所以此交矩阵为偶矩阵时，$q_{\partial,B}=-q_B$ 是该边界配对的一种齐次二次细化。这里仅由矩阵定义这一细化；未证明它不依赖额外的围填数据或自旋结构选取，双线性配对本身也不唯一决定它。

## 47.2 复 Gaussian 的 Poisson 求和

记 $\sigma(B)$ 为 $B$ 的正特征值数减负特征值数，按重数计算。我们要求的未规范化有限和为

$$
S_B=\sum_{[x]\in D_B}\exp(\pi i x^{\mathsf T}B^{-1}x).
\tag{47.2}
$$

从无限和中隔离有限陪集，定义对 $\varepsilon>0$

$$
F(\varepsilon)=
\sum_{x\in\mathbb Z^n}
\exp\bigl(-\pi\varepsilon |x|^2+\pi i x^{\mathsf T}B^{-1}x\bigr).
\tag{47.3}
$$

它绝对收敛。相位函数对格 $B\mathbb Z^n$ 周期，因为替换 $x\mapsto x+Bz$ 使相位指数改变 $\pi i(2z^{\mathsf T}x+z^{\mathsf T}Bz)$，其指数为一。对有限个陪集分别使用 Gaussian Riemann 和：对任意固定代表 $r$

$$
\lim_{\varepsilon\downarrow0}\varepsilon^{n/2}
\sum_{z\in\mathbb Z^n}e^{-\pi\varepsilon|r+Bz|^2}
=\int_{\mathbb R^n} e^{-\pi|By|^2}\,dy=\frac1{|\det B|}.
$$

这里把式左写成步长 $\sqrt\varepsilon$ 的 Riemann 和；平移量缩放后趋零，且因 $B$ 非奇异，尾部由统一可积 Gaussian 控制。于是

$$
\lim_{\varepsilon\downarrow0}\varepsilon^{n/2}F(\varepsilon)
=\frac{S_B}{|\det B|}.
\tag{47.4}
$$

另一方面，设 $C_\varepsilon=\varepsilon I-i B^{-1}$，其 Hermitian 实部正定。取 Fourier 变换约定 $\widehat f(k)=\int f(x)e^{-2\pi i k\cdot x}\,dx$。复 Gaussian 公式给

$$
\widehat{\exp(-\pi x^{\mathsf T}C_\varepsilon x)}(k)
=(\det C_\varepsilon)^{-1/2}
\exp(-\pi k^{\mathsf T}C_\varepsilon^{-1}k).
$$

根号此处按实正定参数连续延拓，具体可将 $B$ 正交对角化，然后对每个实特征值 $\lambda$ 取 $\varepsilon-i/\lambda$ 的主值平方根，再取这些平方根之积的倒数。不能把整个复行列式先求主值根，否则乘过分支切线时可能损失符号。上述公式可通过实正参数的一维 Gaussian Fourier 公式按参数解析延拓到右半平面，再乘过正交对角分量得到。函数和其 Fourier 变换均是 Schwartz 函数（指数实部为负定），故 Poisson 求和公式适用：

$$
F(\varepsilon)=(\det C_\varepsilon)^{-1/2}
\sum_{k\in\mathbb Z^n} e^{-\pi k^{\mathsf T}C_\varepsilon^{-1}k}.
\tag{47.5}
$$

这里及以下行列式半幂始终指上述逐特征值的连续分支。

## 47.3 小阻尼极限揭示签名

从每个实特征值 $\lambda$ 的贡献得到

$$
(\varepsilon-i/\lambda)^{-1/2}
\longrightarrow \sqrt{|\lambda|}\,e^{\pi i\,\operatorname{sgn}(\lambda)/4}.
$$

所有因子相乘，有

$$
\lim_{\varepsilon\downarrow0}(\det C_\varepsilon)^{-1/2}
=|\det B|^{1/2}e^{\pi i\sigma(B)/4}.
\tag{47.6}
$$

再算逆矩阵：

$$
C_\varepsilon^{-1}
=\varepsilon B^2(I+\varepsilon^2B^2)^{-1}
+iB(I+\varepsilon^2B^2)^{-1}.
$$

由于 $B$ 偶，$e^{-\pi i k^{\mathsf T}Bk}=1$ 对所有整数 $k$ 成立。所以 (47.5) 中的和可改写为

$$
\sum_{k\in\mathbb Z^n}
e^{-\pi(\sqrt\varepsilon k)^{\mathsf T}M_\varepsilon(\sqrt\varepsilon k)},
\qquad
M_\varepsilon=B^2(I+\varepsilon^2B^2)^{-1}
-i\varepsilon B^3(I+\varepsilon^2B^2)^{-1}.
\tag{47.7}
$$

当 $\varepsilon\downarrow0$，$M_\varepsilon\to B^2$，其 Hermitian 实部对于充分小的正 $\varepsilon$ 一致正定，因为 $B$ 非奇异。故指数函数在紧集上一致趋于 $e^{-\pi y^{\mathsf T}B^2y}$，绝对值由 $e^{-c|y|^2}$ 统一控制。步长 $\sqrt\varepsilon$ 的 Riemann 和因此趋于该函数的积分：严格地说，先固定大立方体在内部用一致收敛与普通 Riemann 和收敛，外部用 Gaussian 格点尾和比较积分得到统一趋零的界，再让立方体扩大。于是

$$
\lim_{\varepsilon\downarrow0}\varepsilon^{n/2}
\sum_{k\in\mathbb Z^n}e^{-\pi k^{\mathsf T}C_\varepsilon^{-1}k}
=\int_{\mathbb R^n}e^{-\pi y^{\mathsf T}B^2 y}\,dy
=\frac1{|\det B|}.
\tag{47.8}
$$

**定理 47.1（Gauss–Milgram 公式）。** 对任意非奇异偶整数对称矩阵 $B$，

$$
\boxed{
\frac1{\sqrt{|\det B|}}\sum_{[x]\in D_B}e^{2\pi i q_B([x])}
=e^{\pi i\sigma(B)/4}.}
\tag{47.9}
$$

**证明。** 比较 (47.4)、(47.5)、(47.6) 与 (47.8)，共同极限等于 $S_B/|\det B|$，也等于 $e^{\pi i\sigma(B)/4}/\sqrt{|\det B|}$。两式相等即得 (47.9)。$\square$

注意证明的阻尼项始终正定，与原 $B$ 的签名无关；它使对不定矩阵的变换也绝对收敛，因此没有把正定格的公式形式化地外推到不定格。

## 47.4 边界配对的符号与代数约束

若取上一节定义的边界细化 $q_{\partial,B}=-q_B$，公式 (47.9) 的左侧变为复共轭，故

$$
G(q_{\partial,B})=e^{-\pi i\sigma(B)/4}.
\tag{47.10}
$$

在二主判别群上，该式成为 $\beta(q_{\partial,B})=-\sigma(B)\bmod8$。例如单顶点负交矩阵 $B=[-4]$ 给判别群 $\mathbb Z/4$，边界配对 $xy/4$，细化 $q_{\partial,B}(x)=x^2/8$。由第 46 章其 Gauss 和为 $\zeta_8$，而签名负一给 (47.10) 同一结果。

另一个例子是整数对称矩阵 $B=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，正定且行列式三，判别群循环阶三，标准第一坐标类为生成元（逆矩阵第一列为 $(2,-1)^{\mathsf T}/3$，精确阶三）。其 $q_B(k)=k^2/3$，因此

$$
G(q_B)=\frac{1+2e^{2\pi i/3}}{\sqrt3}=i,
$$

而签名二给 $e^{\pi i/2}=i$，一致。取 $-B$ 则两个相位同时共轭。在此例群是奇主的，也验证 (47.9) 并不依赖二主块计算。

**推论 47.2。** 若两个非奇异偶整数矩阵的判别二次型同构，则它们的签名同余模八。特别偶幺模矩阵的签名必须是八的倍数。

**证明。** 判别二次型同构使 Gauss 和完全一致，由 (47.9) 得两签名同余。幺模矩阵的判别群平凡，唯一 Gauss 和为一，所以签名模八为零。$\square$

若 $q_B$ 或其负型具有二次代谢子群，由第 46 章的字符相消得 Gauss 和为一，因此 $\sigma(B)\equiv0\bmod8$。这是偶交矩阵与指定二次细化之间的必要相容性，明显比只检查判别群阶是否平方更细。然而，仅从给定三球上的双线性配对，若未确定使用哪一个二次细化，就不能直接给某指定填充的签名作这一断言。对于要求特定自旋结构延拓或实际四维填充存在性的拓扑问题，还需要额外的拓扑条件与证明；这里已经完整证明的是判别二次型和矩阵签名之间的代数公式。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 对 $B=\operatorname{diag}(2,-2)$，求判别群、二次细化、规范 Gauss 和与签名，并验证公式 (47.9)。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 对单顶点矩阵 $B=[-8]$，求 $q_{\partial,B}$ 并用循环块公式核对边界 Gauss 相位，判断其是否与签名吻合。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 给出非奇异奇对角整数矩阵 $B$ 的例子，使 (47.1) 的二次细化在改变代表后不再良定义，指出证明的哪一步失效。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 令 $B=\begin{pmatrix}0&2\\2&0\end{pmatrix}$。求判别群、$q_B$ 的公式及一个二次代谢子群，验证签名同余。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 若某非奇异偶整数矩阵 $B$ 的判别二次型为 $\mathbb Z/4$ 上 $q(x)=3x^2/8$，证明 $\sigma(B)\equiv3\bmod8$。若给定的二次细化实际是边界细化 $q_{\partial,B}$，结论如何改变？

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
