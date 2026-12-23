# 第十一章　当二维图案只看半径时，角度去了哪里

一幅圆对称的图像可以用一条从圆心往外的曲线记录，可二维 Fourier 积分仍然要处理整个平面。如果直接把半径当作一维坐标做普通 Fourier 变换，就忘了同一半径上还有整圈的点。这里把这圈的相位先平均，得到零阶 Bessel 函数；再从二维反演与 Plancherel 把圆对称变换的逆、权重以及全部常数推出来。

## 11.1　一圈相位平均产生零阶 Bessel 函数

二维采用
$$
\widehat F(\xi)=\int_{\mathbb R^2}F(x)e^{-i x\cdot\xi}\,dx .
$$
若 $F(x)=u(|x|)$ 为径向函数，令 $\rho=|\xi|$。定义
$$
J_0(z)=\frac1{2\pi}\int_0^{2\pi} e^{-iz\cos\theta}\,d\theta,\qquad
\mathcal H_0u(\rho)=\int_0^\infty u(r)J_0(r\rho)r\,dr .
\tag{11.1}
$$

**命题 11.1（径向公式及局部展开）。** 对 $F\in L^1(\mathbb R^2)$ 且径向，
$$
\widehat F(\xi)=2\pi \mathcal H_0u(|\xi|),\qquad
J_0(z)=\sum_{m=0}^\infty\frac{(-1)^m(z^2/4)^m}{(m!)^2}.
\tag{11.2}
$$

**证明。** 若 $\xi\ne0$，旋转坐标使 $\xi$ 在第一轴上。极坐标给相位 $r\rho\cos\theta$，面积元为 $r\,dr\,d\theta$，先对角度积分即得径向公式；$\xi=0$ 时同式也成立。将定义中的指数按 $\theta$ 一致展开为幂级数，奇次余弦的积分为零。偶次平均为 $\binom{2m}{m}/4^m$，这是把 $\cos\theta=(e^{i\theta}+e^{-i\theta})/2$ 展开后取常数项。按指数系数合并得到级数。证毕。

权 $r\,dr$ 记的是半径增大时环带面积也增大。即使低频时 $J_0(0)=1$，变换零点读的也是径向加权积分，而不是直接对半径曲线平均。

## 11.2　反演：两个 $2\pi$ 正好配对

**定理 11.2（径向反演与等距延拓）。** 对径向 Schwartz 函数的剖面 $u$，
$$
u(r)=\int_0^\infty \mathcal H_0u(\rho)J_0(r\rho)\rho\,d\rho,\qquad
\int_0^\infty |u(r)|^2r\,dr
=\int_0^\infty|\mathcal H_0u(\rho)|^2\rho\,d\rho.
\tag{11.3}
$$
因此 $\mathcal H_0$ 在带权平方可积空间上延拓为等距且自逆的算子。

**证明。** 把二维反演式 $(2\pi)^{-2}\int_{\mathbb R^2}\widehat F(\xi)e^{ix\cdot\xi}\,d\xi$ 改成极坐标。角度积分为 $2\pi J_0(r\rho)$（正负号由 $\theta$ 平移半圈等价），而 $\widehat F$ 本身也带一个 $2\pi$，刚好抵消反演系数。二维 Plancherel 给 $\|F\|_2^2=(2\pi)^{-2}\|\widehat F\|_2^2$。将两边转回径向积分，左边带 $2\pi$，右边净系数也为 $(2\pi)^{-2}\cdot2\pi\cdot(2\pi)^2=2\pi$，约去便是第二式。径向 Schwartz 函数在径向 $L^2$ 子空间稠密，例如对平滑紧支撑逼近作旋转平均；等距关系延拓到剖面的带权 $L^2$。在 Schwartz 剖面上已证明 $\mathcal H_0^2=I$，再按稠密性延拓，所得算子也自逆。证毕。

其他书可能把 $\sqrt{r\rho}$ 放进核内，从而改用无权 $dr$、$d\rho$；这是等价的重新归一化，不能未经换算把本章的公式与另一种常数搭配。[NIST DLMF 的 Bessel 积分章](https://dlmf.nist.gov/10.22) 给出更多阶次的写法。

**例 11.3（用高斯核校准常数）。** 对 $u(r)=e^{-ar^2}$，$a>0$，相应二维函数是两个一维高斯的乘积。由一维 Fourier 高斯公式，两维的变换是 $(\pi/a)e^{-|\xi|^2/(4a)}$，因此
$$
\mathcal H_0u(\rho)=\frac1{2a}e^{-\rho^2/(4a)}.
\tag{11.4}
$$
在 $\rho=0$，右边与直接求 $\int_0^\infty e^{-ar^2}r\,dr$ 一致，可作为快速检查。

## 11.3　盘形轮廓和径向扩散

**命题 11.4（均匀圆盘的变换）。** 记 $J_1(z)=-J_0'(z)$，则半径 $R$ 的单位圆盘剖面满足
$$
\mathcal H_0[\mathbf 1_{[0,R]}](\rho)
=\frac{R J_1(R\rho)}{\rho}\quad(\rho>0),
\tag{11.5}
$$
在 $\rho=0$ 连续取 $R^2/2$。

**证明。** 由 (11.2) 的级数逐项求导并对齐系数，得 $(zJ_1(z))'=zJ_0(z)$。代 $z=r\rho$，对 $\int_0^R J_0(r\rho)r\,dr$ 取原函数；由于 $zJ_1(z)$ 在零处为零，得到 (11.5)。在 $\rho=0$ 核直接取 $J_0(0)=1$，积分为 $R^2/2$，也与级数极限一致。证毕。

对于两个适当可积的平面径向函数，卷积仍径向，因为转动坐标不改变积分。若其剖面分别是 $u,v$，而平面卷积剖面为 $w$，则二维 Fourier 卷积公式和 (11.2) 给 $\mathcal H_0w=2\pi\,(\mathcal H_0u)(\mathcal H_0v)$。这个 $2\pi$ 不应与前一章的尺度卷积乘法混同；它来自角度截面的归一化。

## 习题

<div data-mb-exercise="ch11-ex01">

**11.1** 用角平均公式求 $J_0(0),J_0'(0),J_0''(0)$，并与级数的前两项对照。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 将 (11.4) 应用两次，计算高斯剖面上 $\mathcal H_0^2$ 的常数，验证没有多出 $2\pi$。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 用 $J_0$ 的级数直接给均匀圆盘的变换在 $\rho=0$ 附近的常数项及二次项，不用先引入 $J_1$。

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 用径向卷积公式求平面高斯 $e^{-a|x|^2}$ 与 $e^{-b|x|^2}$ 的卷积，$a,b>0$。

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 取 $\kappa,t>0$，二维热核剖面 $g_t(r)=(4\pi\kappa t)^{-1}e^{-r^2/(4\kappa t)}$。求其径向变换及总质量，说明与平面径向函数卷积时的乘子。

</div>

[习题解答](SOLUTIONS.md#第十一章)
