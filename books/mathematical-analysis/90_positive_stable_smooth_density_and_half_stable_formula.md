# 第九十章 正稳定分布的光滑密度与半稳定显式公式

前两章通过 Laplace 变换建立了正稳定分布的尺度极限、分数阶矩与大值尾。这些结果并不需要知道随机变量是否有密度，更不用说密度是否光滑。本章利用 Laplace 变换在右半平面的解析性，确定特征函数在虚轴上的精确边界值，从其伸缩指数衰减推导全阶光滑的概率密度。对于指数二分之一的特殊情形，我们将完全不依赖一般数值反演而直接构造显式密度，并求出两端的渐近。它也为下一章的一般指数小偏差反演提供一个可核对的精确模型。

## 90.1 特征函数和解析延拓

设 $0<\alpha<1$，$S_\alpha$ 为正稳定随机变量，满足 $\mathbb Ee^{-tS_\alpha}=e^{-t^\alpha}$，$t\ge0$。对复变量 $\operatorname{Re}z>0$ 定义

$$
L(z)=\mathbb Ee^{-zS_\alpha}.
$$

它在右半平面全纯：任意紧子区域存在统一 $\varepsilon>0$ 使实部至少 $\varepsilon$，各次微分中的 $S_\alpha^m e^{-\varepsilon S_\alpha}$ 有界，故可以在期望下逐次微分。取右半平面上的主支幂 $z^\alpha$，则 $e^{-z^\alpha}$ 也全纯，并在正实轴与 $L$ 相等。由恒等定理，

$$
L(z)=e^{-z^\alpha}\quad(\operatorname{Re}z>0).
$$

令 $z=\varepsilon-i\xi$、$\varepsilon\downarrow0$，在期望中由绝对值至多一的有界收敛，得到特征函数（采用 $\varphi(\xi)=\mathbb Ee^{i\xi S_\alpha}$ 的约定）

$$
\varphi_\alpha(\xi)
=\exp\left[-|\xi|^\alpha e^{-i\,\operatorname{sign}(\xi)\pi\alpha/2}\right]
$$

（零点处取一）。尤其

$$
|\varphi_\alpha(\xi)|=\exp[-c_\alpha|\xi|^\alpha],\qquad c_\alpha=\cos(\pi\alpha/2)>0.
$$

这说明在所有正稳定指数中，特征函数均比任意逆多项式衰减更快。指数接近一时该余弦常数趋零，与稳定分布在 $\alpha=1$ 时退化成点质量的现象相对应。

## 90.2 光滑密度与导数上界

因为 $\varphi_\alpha\in L^1(\mathbb R)$，由 Fourier 反演定义

$$
g_\alpha(x)=\frac1{2\pi}\int_\mathbb R
e^{-i\xi x}\varphi_\alpha(\xi)d\xi.
$$

它是连续有界的概率密度。可将概率测度与方差 $\epsilon$ 的高斯测度卷积：卷积密度的 Fourier 反演式中多出因子 $e^{-\epsilon\xi^2/2}$，由 $\varphi_\alpha$ 可积而一致收敛至上式；另一方面卷积测度弱收敛到原测度。因此对任意紧支撑连续测试函数，积分收敛到 $g_\alpha$ 所定义的积分，从而原测度确由该密度给出。特别 $g_\alpha\ge0$，且因原测度支撑于非负半轴，连续性说明 $g_\alpha(x)=0$ 对每个 $x<0$ 成立。

任意整数 $m\ge0$，因为 $|\xi|^m\varphi_\alpha(\xi)$ 可积，可在反演式下微分，得到全阶连续且有界的导数。利用 Gamma 换元，

$$
\|g_\alpha^{(m)}\|_\infty
\le\frac1\pi\int_0^\infty \xi^m e^{-c_\alpha\xi^\alpha}d\xi
=\frac{\Gamma((m+1)/\alpha)}{\pi\alpha c_\alpha^{(m+1)/\alpha}}.
$$

这条上界给出 Gevrey 型的导数控制，但不声称是每阶最优常数。因为负半轴上密度恒为零且所有导数连续，$g_\alpha^{(m)}(0)=0$ 对所有 $m$ 成立，即在端点无限阶平坦。因此对每个固定非负整数 $m$，Taylor 定理给 $g_\alpha(x)=o(x^m)$ 当 $x\downarrow0$。密度全阶光滑不等价于实解析；事实上，如果在零点实解析，则它因所有导数为零而在零点邻域恒为零，这与其支撑延伸到任意小正点的事实矛盾（下一章给出一般的精确小概率渐近）。

## 90.3 半稳定分布的显式密度

取 $\alpha=1/2$。定义

$$
g(x)=\frac1{2\sqrt\pi}x^{-3/2}e^{-1/(4x)}\mathbf1_{\{x>0\}}.
$$

作换元 $u=1/(2\sqrt x)$，得到 $\int_0^\infty g(x)dx=(2/\sqrt\pi)\int_0^\infty e^{-u^2}du=1$。对 Laplace 变换，使用同一换元，

$$
\int_0^\infty e^{-tx}g(x)dx=\frac2{\sqrt\pi}\int_0^\infty e^{-u^2-t/(4u^2)}du.
$$

计算辅助积分 $H(a)=\int_0^\infty e^{-u^2-a^2/u^2}du$。对 $a>0$ 可在积分下微分（远离 $a=0$ 的参数紧区间上，指数因子控制 $u=0$ 奇性），得到

$$
H'(a)=-2a\int_0^\infty u^{-2}e^{-u^2-a^2/u^2}du=-2H(a),
$$

末式由 $v=a/u$ 换元。又 $H(a)\to\sqrt\pi/2$ 随 $a\downarrow0$，由支配收敛得到。故 $H(a)=\frac{\sqrt\pi}{2}e^{-2a}$。取 $a=\sqrt t/2$，即得上面的 Laplace 变换为 $e^{-\sqrt t}$。由唯一性，

$$
\boxed{g_{1/2}(x)=\frac1{2\sqrt\pi}x^{-3/2}e^{-1/(4x)}\quad(x>0).}
$$

相应累计概率为 $F_{1/2}(x)=\frac2{\sqrt\pi}\int_{1/(2\sqrt x)}^\infty e^{-u^2}du=\operatorname{erfc}(1/(2\sqrt x))$。

## 90.4 两端精确渐近

当 $x\to\infty$，密度直接给 $g_{1/2}(x)\sim (2\sqrt\pi)^{-1}x^{-3/2}$，积分得到 $\mathbb P(S_{1/2}>x)\sim x^{-1/2}/\sqrt\pi$，恰与第89章的通用尾常数吻合。

当 $x\downarrow0$，使用 Gaussian 尾积分 $\int_v^\infty e^{-u^2}du\sim e^{-v^2}/(2v)$（可通过 L'Hôpital 或分部积分证明），得到

$$
\mathbb P(S_{1/2}\le x)\sim\frac{2\sqrt x}{\sqrt\pi}e^{-1/(4x)}.
$$

特别

$$
-\log\mathbb P(S_{1/2}\le x)\sim\frac1{4x}.
$$

此前 Laplace 方法只给出了这个指数形式的概率上界；显式密度现在验证了其对数尺度常数是精确的，并给出更细的多项式前因子。下一章将证明一般 $\alpha$ 下的同类精确对数渐近，但不凭此声称一般情形的前因子。

## 90.5 习题

<div data-mb-exercise="ch90-ex01">

证明正稳定特征函数的边界表达，说明为何在 $\alpha=1$ 时不能再由上式的模得到可积反演。

</div>

<div data-mb-exercise="ch90-ex02">

核对全阶密度导数的 Gamma 界，指出为何密度在零点的全部导数都为零。

</div>

<div data-mb-exercise="ch90-ex03">

对半稳定显式密度，利用 $u=1/(2\sqrt x)$ 的变量替换重新计算归一化常数及 $\mathbb E S_{1/2}^{-p}$。

</div>

<div data-mb-exercise="ch90-ex04">

证明 $H'(a)=-2H(a)$ 中的积分下微分与变量替换，核对半稳定密度的 Laplace 变换。

</div>

<div data-mb-exercise="ch90-ex05">

利用分部积分证明 Gaussian 尾的首项，再推导半稳定分布小偏差的多项式前因子及对数等价。

</div>

[本章习题解答](SOLUTIONS.md#第九十章)
