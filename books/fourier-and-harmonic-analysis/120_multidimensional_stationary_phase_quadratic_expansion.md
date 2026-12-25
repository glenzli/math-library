# 第一百二十章 多维非退化驻相法的精确二次公式与渐近展开

第36、37章给出了振荡积分的导数估计，后面的色散章节借助曲率获得核衰减。仅知道衰减次数时，往往仍不清楚主项的相位与系数，也不能得到高阶误差。本章从加阻尼的 Gaussian 积分出发，证明二次相位的任意阶驻相展开，再通过局部光滑变量变换得到一般非退化临界点的标准主项。

## 120.1 无驻点区域的积分分部

设实相位 $\phi\in C^\infty$ 定义在振幅 $a\in C_c^\infty(\mathbb R^d)$ 的支撑邻域，$\lambda\ge1$，记

$$
I(\lambda)=\int_{\mathbb R^d} e^{i\lambda\phi(x)}a(x)\,dx .
$$

若 $\nabla\phi$ 在支撑上无零，由紧性和连续性，它在支撑的一个邻域有一致正下界。令 $V(x)=\nabla\phi(x)/|\nabla\phi(x)|^2$，则

$$
V\cdot\nabla e^{i\lambda\phi}=i\lambda e^{i\lambda\phi}.
$$

利用该邻域上的定义，并在需要时用等于一于振幅支撑的光滑截断延拓 $V$，一次积分分部给

$$
I(\lambda)=-(i\lambda)^{-1}\int e^{i\lambda\phi}\operatorname{div}(Va)\,dx .
$$

反复施行同一公式，振幅仍紧支撑在原支撑内，且各阶导数有界。因此对每个整数 $N\ge1$，

$$
|I(\lambda)|\le C_N\lambda^{-N}.
$$

常数依赖相位导数及其梯度下界、振幅的有限阶导数和支撑。这说明高频主项只能由驻点或驻点附近产生；下面计算非退化驻点的准确贡献。

## 120.2 二次模型的精确 Fourier 恒等式

令 $H$ 为实对称可逆 $d\times d$ 矩阵，$\sigma(H)=n_+(H)-n_-(H)$ 为正负特征值数之差，令 $Q(x)=x^\mathsf THx/2$。本章采用

$$
\widehat a(\xi)=\int e^{-ix\cdot\xi}a(x)\,dx,\qquad
a(x)=(2\pi)^{-d}\int e^{ix\cdot\xi}\widehat a(\xi)\,d\xi .
$$

对于 Schwartz 振幅（特别是光滑紧支撑），有精确式

$$
\boxed{
\int e^{i\lambda Q(x)}a(x)\,dx
=\frac{(2\pi/\lambda)^{d/2}e^{i\pi\sigma(H)/4}}{|\det H|^{1/2}}
(2\pi)^{-d}\int e^{-i\xi^\mathsf T H^{-1}\xi/(2\lambda)}\widehat a(\xi)\,d\xi .
}
$$

**证明。** 加入正阻尼 $e^{-\varepsilon|x|^2/2}$，先写振幅的 Fourier 反演式；由于 $\widehat a$ 可积且 Gaussian 阻尼可积，Fubini 合法。正交对角化 $H$，每个特征值 $h\ne0$ 对应的一维积分为

$$
\int_\mathbb R e^{-(\varepsilon-i\lambda h)x^2/2+i\xi x}\,dx
=\frac{\sqrt{2\pi}}{(\varepsilon-i\lambda h)^{1/2}}
\exp\left(-\frac{\xi^2}{2(\varepsilon-i\lambda h)}\right).
$$

复平方根选择在右半平面与正实平方根连续的分支；此 Gaussian 公式由正实参数的标准 Fourier Gaussian 公式沿 $\operatorname{Re}w>0$ 解析延拓得到。乘遍所有方向，$\varepsilon\downarrow0$ 时分母贡献 $(\lambda|h|)^{-1/2}e^{i\pi\operatorname{sgn}(h)/4}$，指数贡献 $e^{-i\xi^2/(2\lambda h)}$。左边由 $a$ 可积和支配收敛去阻尼；右边因每个 $\operatorname{Re}(\varepsilon-i\lambda h)^{-1}>0$，指数模长不超过一，且分母模长受 $\prod (\lambda|h|)^{-1/2}$ 控制，可用 $\widehat a\in L^1$ 作支配。因此负特征值也无歧义地给相反的四分之一相位，合成上述恒等式。证毕。

## 120.3 二次相位的任意阶展开及误差

定义二阶常系数微分算子

$$
\mathcal L_H=\sum_{j,k=1}^d (H^{-1})_{jk}\partial_j\partial_k .
$$

其 Fourier 乘子为 $-\xi^\mathsf TH^{-1}\xi$。对任意整数 $N\ge1$、任意实 $v$，指数 Taylor 公式的积分余项给

$$
\left|e^{-iv}-\sum_{k=0}^{N-1}\frac{(-iv)^k}{k!}\right|\le\frac{|v|^N}{N!}.
$$

将 $v=\xi^\mathsf TH^{-1}\xi/(2\lambda)$ 代入精确式，并由 Fourier 反演的微分形式识别每项，得到

$$
\begin{aligned}
\int e^{i\lambda Q(x)}a(x)\,dx
&=\frac{(2\pi/\lambda)^{d/2}e^{i\pi\sigma(H)/4}}{|\det H|^{1/2}}
\sum_{k=0}^{N-1}\frac{(i/(2\lambda))^k}{k!}(\mathcal L_H^ka)(0)
+\mathcal R_N(\lambda),\\
|\mathcal R_N(\lambda)|
&\le C_{d,H,N}\lambda^{-d/2-N}
\int_{\mathbb R^d}|\xi|^{2N}|\widehat a(\xi)|\,d\xi .
\end{aligned}
$$

这里余项积分有限，因为 $a$ 为 Schwartz；如果关注振幅族参数一致性，只需例如支撑固定、充分高阶导数一致有界。分项相位的正号 $i^k$ 来自常系数二阶微分算子的负 Fourier 乘子，而不是另一个 Gaussian 相位。

特别 $N=1$ 给二次模型主项 $e^{i\pi\sigma(H)/4}(2\pi/\lambda)^{d/2}a(0)/\sqrt{|\det H|}$，误差 $O(\lambda^{-d/2-1})$；若 $a(0)=0$，该主项可以消失，需要继续使用高阶展开决定非零领先项。

## 120.4 一般相位的局部非退化变化

设 $x_0$ 是 $\phi$ 的临界点，Hessian $H_0=D^2\phi(x_0)$ 非退化。平移取 $x_0=0$，由二次 Taylor 积分公式，

$$
\phi(x)-\phi(0)=\tfrac12 x^\mathsf TB(x)x,\qquad
B(x)=2\int_0^1(1-t)D^2\phi(tx)\,dt,\qquad B(0)=H_0 .
$$

$B(x)$ 光滑且实对称。先作固定正交坐标变换使 $H_0$ 对角化；在足够小邻域，$B(x)$ 的所有左上主子式保持非零，因为在 $x=0$ 它们是非零对角元素的乘积。逐次行列同时消元给光滑的 $LDL^\mathsf T$ 分解 $B(x)=L(x)D(x)L(x)^\mathsf T$（这里 $L(x)$ 是单位下三角矩阵，为避免混淆与前面微分算子无关）。各对角枢轴符号在邻域保持不变。令 $J$ 是这些符号组成的对角矩阵，用对角绝对值平方根和 $L^\mathsf T$ 得到光滑可逆矩阵 $S(x)$，满足 $B(x)=S(x)^\mathsf T J S(x)$，且 $|\det S(0)|=\sqrt{|\det H_0|}$。

因此局部变换 $y=S(x)x$ 在零点的雅可比为 $S(0)$，由逆函数定理为光滑局部微分同胚，并满足 $\phi(x)=\phi(0)+y^\mathsf T Jy/2$。这是非退化 Morse 局部标准形的一种直接构造。若振幅支撑在此坐标邻域且紧包含其中，换元后 $b(y)=a(x(y))|\det D x(y)|$ 是光滑紧支撑振幅（在像外以零延拓），且 $b(0)=a(0)/\sqrt{|\det H_0|}$。对 $J$ 应用第3节得到渐近展开，签名 $\sigma(J)=\sigma(H_0)$ 不变。

## 120.5 有限个非退化临界点的主项

**驻相定理。** 假设 $\phi$ 在振幅支撑的邻域中只有有限个临界点 $x_1,\ldots,x_\ell$ 与支撑有关，且每个 $H_j=D^2\phi(x_j)$ 非退化。则

$$
I(\lambda)=\left(\frac{2\pi}{\lambda}\right)^{d/2}
\sum_{j=1}^\ell
e^{i\lambda\phi(x_j)+i\pi\sigma(H_j)/4}
\frac{a(x_j)}{\sqrt{|\det H_j|}}
+O(\lambda^{-d/2-1}).
$$

**证明。** 取互不相交的局部临界点邻域，分解振幅为这些邻域中的光滑截断项及其余无临界点项。局部截断在临界点等于一，因而不改变 $a(x_j)$。无临界点项由第1节衰减任意阶，局部项用上一节得到主项和 $O(\lambda^{-d/2-1})$ 误差。有限求和即得结论。若没有临界点，第一节给更快的任意阶衰减。多个驻点的主项可以因相位干涉而抵消，所以不应无条件宣称这一形式给非零的下界。

## 习题

<div data-mb-exercise="ch120-ex01">

用向量场 $V$ 证明无驻点的积分分部，并通过重复应用给任意整数阶衰减。

</div>

<div data-mb-exercise="ch120-ex02">

在一维中利用正 Gaussian 阻尼推导二次相位的精确 Fourier 公式，明示 $h$ 正负时的不同相位，再解释如何推广到多维。

</div>

<div data-mb-exercise="ch120-ex03">

由二次精确式证明任意阶 Taylor 展开，核对 $\mathcal L_H$ 的系数符号和余项的 Fourier 加权积分界。

</div>

<div data-mb-exercise="ch120-ex04">

对一般实光滑相位的非退化驻点，详细说明 $B(x)$ 的光滑对称分解如何产生二次形的局部变量，并求主项的雅可比因子。

</div>

<div data-mb-exercise="ch120-ex05">

设 $\phi(x,y)=\tfrac12(x^2-y^2)$，$a(x,y)=e^{-(x^2+y^2)/2}$，直接用 Gaussian 积分求 $I(\lambda)$，并与二次驻相主项及首个误差量级比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十章)
