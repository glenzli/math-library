# 第一百三十一章　强 Szegő 极限：从有限三角多项式延伸到平方可和的半阶边界

上一章通过 Schur 基得到三角多项式线性统计的统一指数矩上界。第一百二十五章则证明了更广的 $H^{1/2}$ 圆周函数的中心极限定理。二者可以结合，解决弱分布收敛不能直接控制指数矩的障碍，导出 Toeplitz 行列式的强 Szegő 极限。最后以单位圆特征多项式的对数奇性为例，说明当这个正则性条件不再成立时，归一化行列式会以不同的幂阶增长。

## 131.1　从三角多项式到一般实函数的统一指数界

令 $f\in L^2(d\lambda)$ 为实值函数，$\widehat f(k)$ 是其 Fourier 系数，定义 $f_0=\widehat f(0)$、中心化线性统计 $X_N(f)=L_N(f)-Nf_0$。假定
$$
\sigma_f^2=\sum_{k\in\mathbb Z}|k||\widehat f(k)|^2
=2\sum_{k\ge1} k|\widehat f(k)|^2<\infty .
\tag{131.1}
$$
这一条件只限制 Fourier 半阶加权平方和，不要求 $f$ 在单位圆逐点有界或连续。

**定理 131.1（统一实参数指数界）。** 对所有正整数 $N$ 与任意实 $t$，
$$
1\le\mathbb E e^{tX_N(f)}\le
\exp\left(\frac{t^2\sigma_f^2}2\right).
\tag{131.2}
$$

**证明。** 令 $f_K$ 为 $f$ 截断到 $|k|\le K$ 的 Fourier 多项式，实值且具有同一常数项。对每个固定 $N$，引理 124.4 的证明给 $\mathbb E|L_N(f_K)-L_N(f)|^2\le N^2\|f_K-f\|_{L^2(d\lambda)}^2\to0$，所以中心化的统计也在 $L^2$ 收敛。选取一个子列几乎必然收敛。由定理 130.3 对 $t f_K$ 应用指数矩上界，
$$
\mathbb E e^{tX_N(f_K)}
\le\exp\left(t^2\sum_{k=1}^K k|\widehat f(k)|^2\right)
\le\exp(t^2\sigma_f^2/2).
$$
指数是非负连续函数，Fatou 引理沿该子列给 $\mathbb E e^{tX_N(f)}\le\exp(t^2\sigma_f^2/2)$。另一方面由 $f\in L^2$ 与一阶相关函数，$X_N(f)$ 可积且均值零。Jensen 不等式给 $\mathbb E e^{tX_N(f)}\ge e^{t\mathbb E X_N(f)}=1$。上界对所有 $N$ 的常数相同，故得结论。证毕。

特别在 $N=1$ 取 Haar 单点，(131.2) 给圆周函数 $e^{t f}$ 可积：
$$
\int e^{t f(\theta)}d\lambda(\theta)=e^{t f_0}\mathbb E e^{t X_1(f)}
\le e^{t f_0+t^2\sigma_f^2/2}.
$$
因此以下讨论 $D_N(e^f)$ 时无需另设 $e^f$ 可积的假设，尽管原函数可以无界。

## 131.2　指数矩极限与强 Szegő 公式

**定理 131.2（强 Szegő 极限定理的实 $H^{1/2}$ 情形）。** 若实函数 $f\in L^2$ 满足 (131.1)，则对每个实 $t$，
$$
\lim_{N\to\infty}\mathbb E e^{t X_N(f)}
=\exp(t^2\sigma_f^2/2).
\tag{131.3}
$$
特别地 Toeplitz 行列式满足
$$
D_N(e^f)=
\exp\left(N f_0+\sum_{k=1}^{\infty}k|\widehat f(k)|^2+o(1)\right).
\tag{131.4}
$$

**证明。** 由推论 125.5，$X_N(f)$ 弱收敛至 $Z\sim\mathcal N(0,\sigma_f^2)$。所以对截断指数测试函数，如 $\min(e^{t x},M)$（固定 $M>0$），其期望随分布收敛而收敛。还需控制余项，这时 (131.2) 对参数 $2t$ 给
$$
\sup_N\mathbb E(e^{tX_N(f)})^2\le e^{2t^2\sigma_f^2}<\infty.
$$
因此 $e^{t X_N(f)}$ 一致可积；具体地，
$$
\mathbb E[e^{tX_N(f)}\mathbf1_{\{e^{tX_N(f)}>M\}}]
\le M^{-1}\mathbb E e^{2tX_N(f)}\le M^{-1}e^{2t^2\sigma_f^2}.
$$
这一误差一致趋零，对高斯极限同样成立。先用弱收敛对有界连续截断函数取极限，再令 $M\to\infty$，得到 $\mathbb E e^{tX_N(f)}\to\mathbb E e^{t Z}=\exp(t^2\sigma_f^2/2)$，其中高斯指数矩由完成平方直接求得；退化零方差情形同样成立。最后由 (130.1)，
$$
e^{-Nf_0}D_N(e^f)=\mathbb E e^{X_N(f)}
\longrightarrow\exp(\sigma_f^2/2)>0.
$$
对正数取对数并代入 $\sigma_f^2/2=\sum_{k\ge1}k|\widehat f(k)|^2$，即得 (131.4)。证毕。

此处我们严格证明的是上述实 $H^{1/2}$ 条件下的强 Szegő 公式，并非声明对任意复符号、带绕数的符号或非可积奇性均成立。关键是不能仅凭中心极限定理就断言指数矩收敛；有限维指数矩上界为未有界测试函数提供了统一可积性。

## 131.3　一个额外的有限维结论：统计的统一尾界

**推论 131.3（次高斯集中）。** 若 $\sigma_f^2>0$，对任意 $x\ge0$ 和任意维数 $N$，
$$
\mathbb P\big(|X_N(f)|\ge x\big)\le 2\exp\left(-\frac{x^2}{2\sigma_f^2}\right).
\tag{131.5}
$$
当 $\sigma_f^2=0$ 时，$X_N(f)=0$ 几乎必然。

**证明。** 对正尾部使用 Markov 不等式，$\Pr(X_N\ge x)\le e^{-tx}\mathbb E e^{t X_N}$，任取 $t>0$。由 (131.2)，进一步不超过 $\exp(-tx+t^2\sigma_f^2/2)$。取 $t=x/\sigma_f^2$（$x=0$ 的情况直接成立），得到 $\exp(-x^2/(2\sigma_f^2))$。负尾部应用同一结果于 $-f$，其半阶范数相同；两尾相加即 (131.5)。当 $\sigma_f^2=0$，Fourier 非零系数全为零，所以 $f$ 在圆周几乎处处为常数；每个谱角有绝对连续边缘分布，故该线性统计的中心化值几乎必然为零。证毕。

该集中界中的方差代理量与实际有限维方差可能不同，因为实际方差根据 (124.4) 使用 $\min(|k|,N)$。但这个代理量精确等于高维极限方差。

## 131.4　趋向边界的特征多项式符号：正则和奇异的区别

考虑固定 $a\in\mathbb R$、$0\le r<1$ 的正符号
$$
g_r(\theta)=|1-r e^{i\theta}|^{2a},\qquad f_r=\log g_r.
$$
由 (126.4) 得
$$
f_r(\theta)=-2a\sum_{k\ge1}\frac{r^k}{k}\cos(k\theta),\quad
\hat f_r(0)=0,\quad\widehat f_r(\pm k)=-a r^k/k .
$$
因此 $f_r\in H^{1/2}$，而
$$
\sum_{k\ge1}k|\widehat f_r(k)|^2
=a^2\sum_{k\ge1}\frac{r^{2k}}k
=-a^2\log(1-r^2).
$$

**命题 131.4（正则特征多项式矩与边界例）。** 对任意固定 $0\le r<1,a\in\mathbb R$，
$$
\lim_{N\to\infty}\mathbb E|\det(I-rU_N)|^{2a}
=(1-r^2)^{-a^2}.
\tag{131.6}
$$
若取边界 $r=1$ 且 $a>-1/2$，则
$$
D_N(|1-e^{i\theta}|^{2a})=M_N(a)\sim C(a)N^{a^2}
\tag{131.7}
$$
其中 $C(a)$ 是第一百二十七章给出的严格正常数。

**证明。** Heine–Szegő 恒等式给 $D_N(g_r)=\mathbb E|\det(I-rU_N)|^{2a}$，因 $r<1$ 时符号正且有界，所有实 $a$ 均可取。对上式 $f_r$ 直接应用 (131.4) 得 (131.6)。若 $r=1$，当 $a>-1/2$，符号在零角附近表现为角度的 $2a$ 次幂，仍可积，因此 (130.1) 依然合法。由定理 127.2、127.3，得到 (131.7)。$a\le-1/2$ 时边界符号不再可积，普通 Toeplitz 矩阵 Fourier 系数不能按相同定义求取。证毕。

在非零 $a$ 的边界情形，$f_1$ 的每个非零 Fourier 系数绝对值为 $|a|/k$，故半阶平方和 $a^2\sum 1/k$ 发散；无法把 $r=1$ 直接代入强 Szegő 公式。式 (131.7) 是带单一幂奇性符号的 Fisher–Hartwig 型增长例子，可以完全用本书的独立球面因子方法证明。它只处理这一特定单点奇异符号，并未声明任意多个奇点的 Toeplitz 渐近都已得到。

## 习题

[查看本章题解](SOLUTIONS.md#第一百三十一章)

<div data-mb-exercise="ch131-ex01">

**习题 131.1。** 对任意实常数 $c$ 与满足 (131.1) 的实函数 $h$，若 $\widehat h(0)=0$ 且 $\sigma_h^2=3$，求 $D_N(e^{c+h})$ 的归一化极限，并给出它的有限维上下界。

</div>

<div data-mb-exercise="ch131-ex02">

**习题 131.2。** 设 $f(\theta)=\sum_{k\ge1}k^{-2}\cos(k\theta)$。验证 (131.1)，并给出 $\lim_N D_N(e^f)$ 与中心化线性统计超过正阈值 $x$ 的统一单侧尾界。

</div>

<div data-mb-exercise="ch131-ex03">

**习题 131.3。** 对固定 $r\in(0,1)$，取 $a=1$。不使用强 Szegő 公式，直接从 $\det(I-rU)$ 的基本对称多项式展开和 Schur 正交性计算 $\mathbb E|\det(I-rU_N)|^2$，然后核对 (131.6)。

</div>

<div data-mb-exercise="ch131-ex04">

**习题 131.4。** 对上一题的 $a=1$，改取 $r_N=e^{-c/N}$，$c>0$ 固定。利用有限维精确公式计算 $N^{-1}\mathbb E|\det(I-r_NU_N)|^2$ 的极限，并说明为什么不能简单将 $r_N$ 代入固定半径公式 (131.6)。

</div>

<div data-mb-exercise="ch131-ex05">

**习题 131.5。** 比较边界两个符号 $g_+(\theta)=|1-e^{i\theta}|^2$、$g_-(\theta)=|1-e^{i\theta}|^{-1/2}$。分别说明是否可积、是否满足强 Szegő 半阶条件、对应 Toeplitz 行列式的增长指数，并指出它们的指数矩可用哪条精确公式计算。

</div>
