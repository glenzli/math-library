# 第三十五章　环面上的高温对偶，要把四种边界条件一起换过去

高温展开把所有绕行扇区加在一起，低温域壁却只落在边界条件指定的那一类。随冷暖变换，哪几种配分函数该相加，符号和归一化又该怎样定？本章把这个问题化成一个四阶矩阵。保留全部四个边界条件后，有限系统可以得到无近似的对偶公式；再看哪些差别除以体积会消失，哪些性质仍不能由对偶单独推出。

## 35.1　先使两种展开的边权相同

沿用[上一章](34_torus_ising_winding_sectors_and_twisted_wall_expansions.md)的 $M$ 乘 $N$ 方格环面、$V=MN$、$E=2V$。对 $K>0$，定义 $K^*>0$ 为
$$
 e^{-2K^*}=\tanh K .
$$
由双曲函数的指数表达式，$\tanh K^*=e^{-2K}$，所以对偶两次回到原参数，且 $\sinh(2K)\sinh(2K^*)=1$。把对偶格点平移半格，它在两个方向上的长度和接缝规则与原格相同，故它的配分函数可用同一符号 $Z_\nu$。

**定理 35.1（环面四扇区对偶）。** 对任意扭曲 $\varepsilon=(\varepsilon_x,\varepsilon_y)$，
$$
 Z_\varepsilon(K)=\frac{(\sinh 2K)^V}{2}
   \sum_{\nu\in\mathbb F_2^2}
   (-1)^{\varepsilon_x\nu_y+\varepsilon_y\nu_x} Z_\nu(K^*).
 \tag{35.1}
$$

**证明。** 高温式 (34.1) 用到原格的多项式 $W_h(\tanh K)$。它与对偶格的 $W_h^{\rm dual}$ 相同，因为两图只相差半格平移，绕行奇偶仍按两方向定义。对 $K^*$ 用 (34.2)，有
$$
 W_{P\nu}(\tanh K)=\frac{Z_\nu(K^*)}{2 e^{K^*E}},\qquad
 P(\nu_x,\nu_y)=(\nu_y,\nu_x).
$$
将 $h=P\nu$ 代入 (34.1)，便得到符号 $(-1)^{\varepsilon_x\nu_y+\varepsilon_y\nu_x}$。公共系数是 $2^{V-1}(\cosh K\,e^{-K^*})^E$。利用 $E=2V$ 和 $(\cosh K\,e^{-K^*})^2=(\cosh K)^2\tanh K=\sinh(2K)/2$，即为 (35.1) 的系数。$\square$

这就是有限环面上必须同时携带四个扭曲的原因。普通平面对偶的历史来源见 [Kramers 与 Wannier](https://doi.org/10.1103/PhysRev.60.252)，更一般的非均匀有限环面公式见 [Bugrij 与 Shadura](https://doi.org/10.1103/PhysRevB.55.11045)。

## 35.2　对偶矩阵平方为一，有限自对偶点有一条确切关系

用 $(00,10,01,11)$ 排列扭曲标签，并令 $\widehat Z_\varepsilon(K)=Z_\varepsilon(K)/(\sinh 2K)^{V/2}$，则 (35.1) 成为
$$
 \widehat Z(K)=H\,\widehat Z(K^*),\qquad
 H=\frac12
 \begin{pmatrix}
  1&1&1&1\\
  1&1&-1&-1\\
  1&-1&1&-1\\
  1&-1&-1&1
 \end{pmatrix}.
 \tag{35.2}
$$
因为 $\sinh(2K^*)=1/\sinh(2K)$，两侧归一的系数恰好对消；而矩阵各行两两正交、长度一，并且 $H$ 对称，所以 $H^2=I$。这也回查了交换两坐标的约定和 $1/2$ 系数。

参数的固定点 $K_{\rm sd}$ 由 $\sinh(2K_{\rm sd})=1$ 确定，即 $K_{\rm sd}=\frac12\log(1+\sqrt2)$。在有限环面上，把 $K=K^*=K_{\rm sd}$ 代入第一行，得到
$$
 Z_{00}(K_{\rm sd})=Z_{10}(K_{\rm sd})+Z_{01}(K_{\rm sd})+Z_{11}(K_{\rm sd}).
 \tag{35.3}
$$
这是一条关于有限配分函数的精确等式；每个配分函数对实 $K$ 都是有限个指数函数之和，固定点本身不会给有限系统制造奇点。

## 35.3　体积平均看不见接缝，却还能看见对偶的系数

设 $p_{M,N}(K)=V^{-1}\log Z_{00}(K)$。对于任意扭曲，(34.1) 给 $Z_\varepsilon(K)\le Z_{00}(K)$，因为 $W_h(\tanh K)\ge0$。另一方面，改变接缝符号只涉及 $\varepsilon_xN+\varepsilon_yM$ 条边，每条边的 Boltzmann 指数最多减少 $2K$，所以
$$
 e^{-2K(\varepsilon_xN+\varepsilon_yM)}
 \ \le\ \frac{Z_\varepsilon(K)}{Z_{00}(K)}\ \le\ 1 .
$$
当 $M,N$ 都趋向无穷，四个扭曲的每格对数配分函数因此有相同极限，只要周期的极限存在。

在 (35.1) 的周期一行，和号内各项都为正，且周期项最大。故括号中的和除以 $2Z_{00}(K^*)$ 介于 $1/2$ 与 $2$ 之间，得到有限尺寸的精确误差界
$$
 \left|p_{M,N}(K)-p_{M,N}(K^*)-\log\sinh(2K)\right|
 \le \frac{\log 2}{V}.
 \tag{35.4}
$$
取热力学极限可得 $p(K)-p(K^*)=\log\sinh(2K)$。对偶关系指出了自然的自对偶候选点，却不独自证明那里发生相变、也不独自证明奇点唯一；要做那一步，仍需要额外的分析或模型解。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　冷热映射确实可逆吗。** 从 $e^{-2K^*}=\tanh K$ 出发推导 $\tanh K^*=e^{-2K}$、$\sinh(2K)\sinh(2K^*)=1$ 及其唯一正固定点。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　矩阵的哪一行对应水平反周期。** 在 $(00,10,01,11)$ 顺序下，手算 $\varepsilon=(1,0)$ 的四项符号。随后不展开四阶矩阵的乘法，直接用 $\mathbb F_2^2$ 上的字符和证明 $H^2=I$。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　固定点等式有几条独立限制。** 推出 (35.3)。再用 $H^2=I$ 和 $\operatorname{tr}H$ 说明四个矩阵行给出的固定点条件只有几个线性独立约束。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　接缝项只跟边长有关。** 对 $\varepsilon=(1,0)$，直接证明 $e^{-2KN}\le Z_{10}/Z_{00}\le1$。然后从周期对偶行重做 (35.4)，说明为什么这里不必先得到三个扭曲配分函数的精细渐近。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　压强对偶式给条件结论，不给奇点定理。** 构造一个在所有 $K>0$ 解析、却满足 $p(K)-p(K^*)=\log\sinh(2K)$ 的函数，说明方程本身不强迫奇点。若真实压强在 $K_{\rm sd}$ 可微，计算该点导数的必然值。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
