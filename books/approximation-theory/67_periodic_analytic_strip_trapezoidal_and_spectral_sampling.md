# 第六十七章　周期解析带的指数梯形公式与双边频谱采样

圆盘中的解析函数拥有从零开始的 Taylor 频谱，而周期实轴上的解析函数通常有正、负两侧的 Fourier 频谱。对于后者，复变量的解析带宽度控制 Fourier 系数的衰减，从而控制均匀网格上的数值积分与重构误差。本章把解析带的 Cauchy 位移与离散频率混叠结合，给出指数精度的周期梯形公式，并指出为何偶数网格的最高频率不能任意区分。

## 67.1 解析水平线与系数衰减

固定 $a>0$，设 $f$ 是复带 $\{z\in\mathbb C:|\operatorname{Im}z|<a\}$ 中的解析函数，具有连续的闭带延拓且满足 $f(z+2\pi)=f(z)$；设闭带内 $|f(z)|\le M$。记其 Fourier 系数

$$
c_k=\frac1{2\pi}\int_0^{2\pi}f(x)e^{-ikx}\,dx,\qquad k\in\mathbb Z.
$$

对 $|y|<a$，沿矩形顶点 $0,2\pi,2\pi+iy,iy$ 的边界积分解析函数 $f(z)e^{-ikz}$。两条竖边的积分因 $k$ 为整数及 $f$ 的周期性精确抵消，故

$$
c_k=\frac1{2\pi}\int_0^{2\pi}f(x+iy)e^{-ik(x+iy)}dx.
$$

当 $k>0$ 选择 $y<0$ 并令 $y\downarrow-a$；当 $k<0$ 选择 $y>0$ 并令 $y\uparrow a$；$k=0$ 用原始积分，即得

$$
|c_k|\le Me^{-a|k|}.
$$

对任意 $0\le b<a$，级数 $\sum_{k\in\mathbb Z}c_ke^{ikz}$ 在 $|\operatorname{Im}z|\le b$ 一致绝对收敛，因为 $|e^{ikz}|\le e^{b|k|}$。它在实轴上的 Fourier 系数与 $f$ 相同；由连续周期函数的 Fourier 唯一性（例如对差使用 Fejér 平均），它们在实轴相等。级数在开带内局部一致收敛为解析函数，由恒等定理在全开带等于 $f$。因此截断在次数 $K$ 的误差满足

$$
\left\|f-\sum_{|k|\le K}c_ke^{ikz}\right\|_b
\le\frac{2M e^{-(a-b)(K+1)}}{1-e^{-(a-b)}},
$$

其中 $\|g\|_b$ 表示在 $0\le\operatorname{Re}z\le2\pi,|\operatorname{Im}z|\le b$ 的一致范数。常数包含两个频率方向，而指数衰减率由距离解析边界的剩余带宽 $a-b$ 决定。

## 67.2 周期梯形公式的指数收敛

取均匀网格 $x_j=2\pi j/N$，$0\le j<N$，并令

$$
Q_N(f)=\frac1N\sum_{j=0}^{N-1} f(x_j),\qquad
I(f)=\frac1{2\pi}\int_0^{2\pi}f(x)dx=c_0.
$$

对周期函数而言，普通复合梯形公式的首尾两点合并成这一均匀平均。由 Fourier 级数绝对收敛，可以将它代入离散平均。单位根正交关系为

$$
\frac1N\sum_{j=0}^{N-1}e^{ikx_j}
=\begin{cases}1,&N\mid k,\\0,&N\nmid k.\end{cases}
$$

故有精确混叠公式 $Q_N(f)=\sum_{\ell\in\mathbb Z}c_{\ell N}$，积分误差为非零倍数频率的和。这立即给出

$$
|Q_N(f)-I(f)|
\le2M\sum_{\ell=1}^\infty e^{-a\ell N}
=\frac{2M e^{-aN}}{1-e^{-aN}}.
$$

对这一类函数，误差关于点数 $N$ 具有指数衰减，而不仅是普通光滑性估计导致的固定代数阶。该指数不能统一提高：取 $f_N(z)=M e^{-aN}e^{iNz}$，闭带范数正好为 $M$，其积分均值为零，而 $Q_N(f_N)=M e^{-aN}$。若要求实轴值为实数，也可使用 $M\cos(Nz)/\cosh(aN)$，得到相同的指数级。

## 67.3 双边频率的离散估计

对任意整数 $k$，定义采样系数

$$
\widetilde c_k=\frac1N\sum_{j=0}^{N-1}f(x_j)e^{-ikx_j}.
$$

同样使用单位根正交性，有

$$
\widetilde c_k=\sum_{\ell\in\mathbb Z}c_{k+\ell N}.
$$

当 $|k|<N$，利用 $|k+\ell N|\ge|\ell|N-|k|$，得到

$$
|\widetilde c_k-c_k|\le\frac{2M e^{-a(N-|k|)}}{1-e^{-aN}}.
$$

对 $N=2m+1$ 的奇数网格，频率 $-m,\ldots,m$ 代表所有不同的模 $N$ 剩余类；若原函数就是这些频率的三角多项式，则所有系数被精确恢复，反向离散变换也满足每个网格点的插值条件。一般函数仍然存在高频混叠，但上述界控制其大小。

对于 $N=2m$ 的偶数网格，两个频率 $+m$ 与 $-m$ 在点上完全相同，因为它们相差 $N$。若要对双边解析延拓进行对称截断，方便的选择是 $|k|\le m-1$，避免将无法区分的最高频率作为两个独立的未知量。此时点数与保留系数数目相差一个，故截断式一般不满足每一点的精确插值；这是为了稳定地恢复可区分频率。

## 67.4 解析带内部的重构与噪声

设观测数据 $y_j=f(x_j)+\eta_j$，且 $|\eta_j|\le\delta$。令

$$
d_k=\frac1N\sum_{j=0}^{N-1}y_je^{-ikx_j},\qquad
P_K(z)=\sum_{|k|\le K}d_k e^{ikz},\quad 2K<N.
$$

归一化离散平均给 $|d_k-\widetilde c_k|\le\delta$。将截断缺失项、混叠项和噪声项分开，利用前面的界及正负频率的模界，

$$
\|f-P_K\|_b
\le
\frac{2M e^{-(a-b)(K+1)}}{1-e^{-(a-b)}}
+\frac{2M e^{-aN}}{1-e^{-aN}}\sum_{|k|\le K}e^{(a+b)|k|}
+\delta\sum_{|k|\le K}e^{b|k|}.
$$

在实轴 $b=0$ 时，最后一项恰为上界 $(2K+1)\delta$；在 $b>0$ 时是一个指数增长的有限几何和。对给定 $N$，提高截断次数会减少真系数的遗漏，但会增大混叠与噪声经延拓的放大。这个矛盾将在下一章用最坏误差的上下界定量解决。

## 67.5 习题

<div data-mb-exercise="ch67-ex01">

利用周期矩形的 Cauchy 积分证明 $|c_k|\le Me^{-a|k|}$，并证明相应的截断误差在较窄闭带上的一致上界。

</div>

<div data-mb-exercise="ch67-ex02">

推导周期均匀网格梯形公式的精确混叠关系及其指数误差界，并构造一个函数说明 $e^{-aN}$ 的指数级不能统一提高。

</div>

<div data-mb-exercise="ch67-ex03">

推导任意整数频率的离散混叠公式，并对 $|k|<N$ 证明其误差估计。说明奇数点网格的频率 $-m,\ldots,m$ 为何能精确恢复对应三角多项式。

</div>

<div data-mb-exercise="ch67-ex04">

在偶数网格 $N=2m$ 上比较频率 $+m$ 与 $-m$。构造一个非零解析周期函数，其全部采样值为零，并解释其对最高频率辨识的影响。

</div>

<div data-mb-exercise="ch67-ex05">

在误差 $|\eta_j|\le\delta$ 的单点有界噪声模型下，证明本章双边截断重构的三项误差界，分别解释解析截断、混叠和噪声来源。

</div>

[本章习题解答](SOLUTIONS.md#第六十七章)
