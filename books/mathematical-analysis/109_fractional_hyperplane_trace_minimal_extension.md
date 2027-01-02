# 第一百零九章　超平面的分数阶 Sobolev 迹与最小能量延拓

本章研究全空间 Fourier Sobolev 空间在超平面上的迹。由于超平面为零测集，不能以任意几乎处处代表元的点态限制定义迹。法向频率的一维积分确定迹的正则性损失及其成立阈值。我们将证明最佳迹不等式，并在具有指定迹的函数类中构造唯一的最小能量延拓。

## 109.1　全空间 Fourier Sobolev 空间

设 $d\ge2$，写 $\mathbb R^d=\mathbb R^{d-1}\times\mathbb R$，空间变量 $(x,y)$、频率 $(\xi,\eta)$。对任意 $s\ge0$，定义 $H^s(\mathbb R^d)$ 为下列范数有限的 $L^2(\mathbb R^d)$ 函数（按几乎处处相等取等价类）：
$$
\|U\|_{H^s(\mathbb R^d)}^2=\int_{\mathbb R^{d-1}}\int_{\mathbb R}
(1+|\xi|^2+\eta^2)^s|\widehat U(\xi,\eta)|^2d\eta\,d\xi .
$$
采用上一章的酉 Fourier 规范。同上一章可证该空间完备且 Schwartz 函数稠密（任意固定 $s\ge0$ 的权在紧集有正的有限上下界）。对 Schwartz 函数，迹 $g(x)=U(x,0)$ 仍为 Schwartz，并由 Fourier 反演与 Fubini 得
$$
\widehat g(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}\widehat U(\xi,\eta)d\eta .
$$
对一般 $H^s$ 元素，不能直接在零测集取点值；先在稠密的 Schwartz 函数类上建立范数估计，再以连续延拓定义迹算子。

## 109.2　最佳迹不等式

令 $s>1/2$，$A(\xi)=1+|\xi|^2>0$。法向可积性为
$$
\int_{\mathbb R}(A+\eta^2)^{-s}d\eta=A^{1/2-s}I_s,\qquad
I_s=\int_{\mathbb R}(1+t^2)^{-s}dt .
$$
该积分有限当且仅当 $2s>1$；先在正半轴令 $r=t^2$，再作 Beta 积分，得
$$
I_s=\int_0^\infty r^{-1/2}(1+r)^{-s}dr
=\frac{\sqrt\pi\,\Gamma(s-1/2)}{\Gamma(s)}.
$$
对固定 $\xi$，用带权 Cauchy–Schwarz 控制 $\int\widehat U d\eta$：
$$
|\widehat g(\xi)|^2\le
\frac{I_s A^{1/2-s}}{2\pi}
\int (A+\eta^2)^s|\widehat U(\xi,\eta)|^2d\eta .
$$
乘 $A^{s-1/2}$ 并在 $\xi$ 上积分，得到
$$
\boxed{\|g\|_{H^{s-1/2}(\mathbb R^{d-1})}^2\le
\frac{I_s}{2\pi}\|U\|_{H^s(\mathbb R^d)}^2.}
$$
由该估计、Schwartz 函数的稠密性与目标空间的完备性，迹算子可唯一连续延拓为 $\operatorname{Tr}:H^s(\mathbb R^d)\to H^{s-1/2}(\mathbb R^{d-1})$，其在 Schwartz 函数类上的值即为通常的超平面限制。对一般 $U$，由 Fubini 定理，法向加权平方积分对几乎所有 $\xi$ 有限；再由 Cauchy–Schwarz 不等式知 $\widehat U(\xi,\cdot)$ 几乎处处绝对可积。由同一估计，映射 $U\mapsto\mathcal F_{x}^{-1}[(2\pi)^{-1/2}\int \widehat U(\xi,\eta)d\eta]$ 为从 $H^s$ 到 $H^{s-1/2}$ 的有界线性算子，且在 Schwartz 函数类上与通常的迹一致，故它给出了所有 $H^s$ 元素的迹 Fourier 表示。

## 109.3　给定迹的最小能量延拓

继续假设 $s>1/2$。对于任意 $g\in H^{s-1/2}(\mathbb R^{d-1})$，定义 Fourier 延拓
$$
\boxed{
\widehat{E_sg}(\xi,\eta)=
\frac{\sqrt{2\pi}}{I_s} A(\xi)^{s-1/2}(A(\xi)+\eta^2)^{-s}\widehat g(\xi).
}
$$
由法向积分公式，$\int\widehat{E_sg}(\xi,\eta)d\eta=\sqrt{2\pi}\widehat g(\xi)$，同时直接平方积分为
$$
\int (A+\eta^2)^s|\widehat{E_sg}|^2d\eta
=\frac{2\pi}{I_s}A^{s-1/2}|\widehat g(\xi)|^2 .
$$
故延拓属于 $H^s$、迹恰为 $g$，并且
$$
\|E_sg\|_{H^s}^2=\frac{2\pi}{I_s}\|g\|_{H^{s-1/2}}^2 .
$$
因此迹算子满射，前节估计中的常数为最佳常数。下面证明最小能量延拓的唯一性：若 $U$ 是另一指定迹延拓，令 $V=U-E_sg$，则 $\int\widehat V(\xi,\eta)d\eta=0$ 几乎处处。Hilbert 内积中的交叉项 $\langle E_sg,V\rangle_{H^s}$ 应用 Fubini 定理后化为 $\xi$ 积分中 $\widehat g(\xi)$ 乘 $\overline{\int\widehat V d\eta}=0$ 的积分（由 Cauchy–Schwarz 不等式知内积的被积函数绝对可积），故
$$
\|U\|_{H^s}^2=\|E_sg\|_{H^s}^2+\|V\|_{H^s}^2 .
$$
于是只有 $V=0$ 时达到最小值。延拓公式并不要求边界函数具有额外的点态光滑性。

当 $s=1$，$I_1=\pi$，频域延拓相对法向变量为 $\sqrt{2/\pi}\sqrt A\,\widehat g/(A+\eta^2)$。由一维 Fourier 变换 $\int_{\mathbb R}e^{-a|y|}e^{-iy\eta}dy=2a/(a^2+\eta^2)$（分两半轴积分，$a>0$），可知以切向 $L^2$ 函数表示的各法向切片（选取关于 $y$ 连续的 $L^2_x$ 代表元）为
$$
\mathcal F_x(E_1g)(\xi,y)=e^{-\sqrt{1+|\xi|^2}|y|}\widehat g(\xi).
$$
各切向频率的延拓因子随法向距离指数衰减，且全空间能量恰 $2\|g\|_{H^{1/2}}^2$。该表达式同时显示半阶迹正则性损失所对应的能量，以及两个半空间的能量贡献。

## 109.4　临界及低阶迹估计的反例

**命题。** 若 $0\le s\le1/2$，不存在从 $H^s(\mathbb R^d)$ 到 $L^2(\mathbb R^{d-1})$ 的有界线性算子，在 Schwartz 函数上与超平面限制一致。

取非零 $\phi\in C_c^\infty(\mathbb R^{d-1})$，支撑在 $|\xi|\le1$。取 $0\le\chi\le1$ 的光滑函数，在 $|t|\le1$ 等于一、在 $|t|\ge2$ 等于零。对 $N\ge1$ 令
$$
k_N(\eta)=(1+\eta^2)^{-s}\chi(\eta/N),\qquad
\widehat U_N(\xi,\eta)=\phi(\xi)k_N(\eta).
$$
其 Fourier 变换为紧支撑光滑函数，因此 $U_N$ 为 Schwartz。在 $\phi$ 的支撑处 $1+|\xi|^2+\eta^2\le2(1+\eta^2)$，
$$
\|U_N\|_{H^s}^2\le 2^s\|\phi\|_2^2
\int(1+\eta^2)^{-s}\chi(\eta/N)^2d\eta
\le 2^s\|\phi\|_2^2 K_N ,
\quad
K_N=\int k_N(\eta)d\eta .
$$
最后使用 $\chi^2\le\chi$。而迹频域正是 $(2\pi)^{-1/2}K_N\phi(\xi)$，故迹的 $L^2$ 范数平方与原函数 $H^s$ 范数平方之比不小于 $K_N/(2\pi 2^s)$。$K_N\ge\int_{-N}^N(1+\eta^2)^{-s}d\eta\to\infty$（临界 $s=1/2$ 为对数发散）。因此该序列的范数比无界，命题得证。因此条件 $s>1/2$ 对上述全空间 Sobolev 范数下的有界 $L^2$ 迹算子不可省略。

## 109.5　习题

<div data-mb-exercise="ch109-ex01">

**习题 109.1（法向积分与 Beta 积分）。** 从 Schwartz 函数的 Fourier 反演推出迹的法向积分公式，并计算法向权的 Beta 积分。

</div>
<div data-mb-exercise="ch109-ex02">

**习题 109.2（迹算子的连续延拓）。** 证明 $s>1/2$ 时迹算子连续扩展到 $H^s$，并解释为何一般元素不必先定义点态限制。

</div>
<div data-mb-exercise="ch109-ex03">

**习题 109.3（最小能量延拓及唯一性）。** 构造具有给定 $H^{s-1/2}$ 迹的最小能量延拓，证明其唯一性并确定最佳迹常数。

</div>
<div data-mb-exercise="ch109-ex04">

**习题 109.4（一阶最小延拓的指数形式）。** 当 $s=1$ 时求切向 Fourier 延拓的指数形式，并验证原能量与边界 $H^{1/2}$ 能量相差因子二。

</div>
<div data-mb-exercise="ch109-ex05">

**习题 109.5（临界及低阶迹反例）。** 构造临界及低阶下的 Schwartz 序列，证明 $0\le s\le1/2$ 时不存在有界的 $L^2$ 迹算子。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
