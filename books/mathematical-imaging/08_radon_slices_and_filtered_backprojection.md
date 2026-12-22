# 第八章　从一张张投影，怎样拼回平面的频谱

把一片半透明材料放在平行光束下，每个位置读到的是一整条直线上累积的量。仅凭一张投影，沿光线方向把亮度挪一挪，读数可能没变。如果转动材料并记录不同角度，问题就变成：每个方向的读数究竟交出了原图的哪一部分信息？把投影作一维 Fourier 变换，回答恰好是一条径向频率直线。

## 8.1 直线积分的 Fourier 切片

对 $\alpha\in[0,\pi)$，记 $n_\alpha=(\cos\alpha,\sin\alpha)$ 为单位法向，$n_\alpha^\perp=(-\sin\alpha,\cos\alpha)$。令 $f$ 是 $\mathbb R^2$ 上的 Schwartz 函数，即光滑且各阶导数快速衰减；光滑紧支撑是其中一类。定义 Radon 投影
$$
(Rf)(\alpha,s)=\int_{\mathbb R} f(s n_\alpha+t n_\alpha^\perp)\,dt. \tag{8.1}
$$
$s$ 是有符号距离。反过来选法向会同时反转 $s$，所以 $Rf(\alpha+\pi,s)=Rf(\alpha,-s)$；只需半周角度。以下用角频率约定：在任意维数 $d$ 中取 $\widehat F(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}F(x)\,dx$，逆变换前的因子为 $(2\pi)^{-d}$。

**定理 8.1（Fourier 切片定理）。** 对这样的 $f$，在投影变量 $s$ 上作一维 Fourier 变换，有
$$
\widehat{Rf}(\alpha,\sigma)=\widehat f(\sigma n_\alpha). \tag{8.2}
$$
式子对 $f\in L^1(\mathbb R^2)$ 也成立：每个固定角度的线积分对几乎处处的 $s$ 有定义，并作为 $L^1(\mathbb R_s)$ 函数作变换。

**证明。** 固定 $\alpha$ 后，$(s,t)\mapsto s n_\alpha+t n_\alpha^\perp$ 是正交变换，$\int\int|f(s n_\alpha+t n_\alpha^\perp)|\,dt\,ds=\|f\|_1<\infty$。所以投影的 $L^1$ 断言成立，也可在 $\widehat{Rf}$ 中用 Fubini 定理换序。正交换元后，指数 $e^{-i\sigma s}$ 变成 $e^{-i(\sigma n_\alpha)\cdot x}$，故所得积分正是 $\widehat f(\sigma n_\alpha)$。

这条定理说的是频域里的直线切片，不是说原图在空间中沿某一直线直接取样。所有法向加上正、负频率才能覆盖整张频率平面。

## 8.2 径向频率为什么要乘一个权

**定理 8.2（半周角度的滤波反投影）。** 若 $f$ 是 Schwartz 函数，令
$$
g_\alpha(s)=\frac1{2\pi}\int_{\mathbb R}
    e^{i\sigma s}|\sigma|\,\widehat{Rf}(\alpha,\sigma)\,d\sigma.
$$
则
$$
f(x)=\frac1{2\pi}\int_0^\pi g_\alpha(x\cdot n_\alpha)\,d\alpha. \tag{8.3}
$$
若改成积分 $0\le\alpha<2\pi$、仍保留正和负的 $\sigma$，外部系数应改成 $1/(4\pi)$。

**证明。** 二维 Fourier 逆变换的积分全然绝对收敛。用 $\xi=\sigma n_\alpha$、$0\le\alpha<\pi,\ \sigma\in\mathbb R$ 代换：除了零点和无关积分的边界，频率平面每点表示一次，Jacobian 的绝对值是 $|\sigma|$。再用定理 8.1，
$$
f(x)=\frac1{(2\pi)^2}\int_0^\pi\int_{\mathbb R}
 e^{i\sigma x\cdot n_\alpha}|\sigma|\widehat{Rf}(\alpha,\sigma)\,d\sigma\,d\alpha.
$$
快速衰减使滤波后频率积分也绝对收敛，故按一维逆变换的因子把内层识别为 $2\pi g_\alpha$，即得（8.3）。若用整周角度和同样的有符号半径，映射覆盖频率平面两次，因而除以二。

“反投影”是给每条法向取 $s=x\cdot n_\alpha$ 处的值，再对角度相加。前面的乘子 $|\sigma|$ 是从二维频率面积元来的。它给高频更大的权，因此带噪数据不能简单地把所有频率一股脑放进公式。

## 8.3 截到哪个频带，决定哪些误差被保留

**命题 8.3（带限误差分解）。** 设数据为 $Rf+e$，且
$$
\|e\|_{\mathrm{data}}^2=\int_0^\pi\int_{\mathbb R}|e(\alpha,s)|^2\,ds\,d\alpha<\infty .
$$
对 $B>0$，将重建公式截到 $|\sigma|\le B$，所得重建 $f_B^e$ 可以用 $L^2$ Fourier 逆变换定义。设 $f_B$ 为 $f$ 截到 $|\xi|\le B$ 的频率投影，则
$$
\|f_B^e-f_B\|_2\le\sqrt{\frac B{2\pi}}\,\|e\|_{\mathrm{data}}. \tag{8.4}
$$
若 $s_0>0$，写
$$
\||D|^{s_0}f\|_2^2=(2\pi)^{-2}\int_{\mathbb R^2}|\xi|^{2s_0}|\widehat f(\xi)|^2\,d\xi,
$$
则截断偏差满足 $\|f-f_B\|_2\le B^{-s_0}\||D|^{s_0}f\|_2$。于是总误差不超过这两项之和。

**证明。** 对几乎处处的 $\xi=\sigma n_\alpha$，终端频谱定义为
$$
\widehat{f_B^e}(\xi)=\mathbf1_{\{|\xi|\le B\}}\big(\widehat f(\xi)+\widehat e(\alpha,\sigma)\big).
$$
这里 $\widehat e$ 用一维 Plancherel 在 $s$ 变量中定义。按同样的有符号径向变换，噪声部分的重建 $L^2$ 范数平方就是
$$
(2\pi)^{-2}\int_0^\pi\int_{|\sigma|\le B}|\widehat e(\alpha,\sigma)|^2|\sigma|\,d\sigma\,d\alpha
\le \frac B{2\pi}\,\|e\|_{\mathrm{data}}^2 .
$$
最后一步再用一维 Plancherel。这也证明了逆变换在 $L^2$ 中有意义，不要求噪声有逐点定义。偏差部分的范数平方由二维 Plancherel 给出，只在 $|\xi|>B$ 积分；在那里插入 $1\le(|\xi|/B)^{2s_0}$ 即得所述偏差。最后用三角不等式即可。

这不是同时消灭两类误差：$B$ 越大，一般保留越多真实细节，同时也会允许更大的噪声放大。选择 $B$ 时要关心数据精度，不只关心能够画多细的频谱图。

## 延伸阅读

直线积分反演的原始表述可读 [Radon 1917 年论文英译](https://people.csail.mit.edu/bkph/other/Radon_English_1917.pdf)。算法与低通截断可对照 [F. Natterer 的 The Mathematics of Computerized Tomography：Reconstruction Algorithms](https://doi.org/10.1137/1.9780898719284.ch5)。本章只处理连续的理想平行直线数据，没有引入离散采样误差或器件模型。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**8.1** 设 $f(x)=e^{-a|x|^2}$、$a>0$。算其每一个 Radon 投影，利用一维高斯 Fourier 变换核对（8.2）的常数。

</div>

<div data-mb-exercise="ch08-ex02">

**8.2** 若 $f_z(x)=f(x-z)$，求 $Rf_z$ 相对于 $Rf$ 的变化。再证明当有关绝对积分有限时，$\int Rf(\alpha,s)ds$ 与角度无关，而 $\int s\,Rf(\alpha,s)ds$ 是同一个向量在 $n_\alpha$ 上的投影。

</div>

<div data-mb-exercise="ch08-ex03">

**8.3** 利用 $Rf(\alpha+\pi,s)=Rf(\alpha,-s)$，证明滤波后的 $g_{\alpha+\pi}(s)=g_\alpha(-s)$。于是从（8.3）直接核对整周积分公式的前因子。

</div>

<div data-mb-exercise="ch08-ex04">

**8.4** 设 $\||D|f\|_2\le M$、$\|e\|_{\mathrm{data}}\le\delta$，其中 $M,\delta>0$。用命题 8.3 选一个在 $M,\delta$ 两个量上合理的截断 $B$，使总误差上界是常数乘 $M^{1/3}\delta^{2/3}$。

</div>

<div data-mb-exercise="ch08-ex05">

**8.5** 令 $B_0f(x)=\int_0^\pi Rf(\alpha,x\cdot n_\alpha)\,d\alpha$，也就是不先滤波就反投影。用带符号的极坐标证明
$$
B_0f(x)=\int_{\mathbb R^2}\frac{f(y)}{|x-y|}\,dy.
$$
对练习 8.1 的高斯在 $x=0$ 处计算 $B_0f$，说明任意固定乘法常数为何不能把这个不滤波的结果改成精确反演。

</div>
