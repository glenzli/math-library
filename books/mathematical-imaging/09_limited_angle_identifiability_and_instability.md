# 第九章　少照一段角度，还能知道图像是什么吗

上章说每个投影给一条频率直线。如果只能从桌面的一侧取投影，频率平面就会留下一片没直接看到的区域。这是不是说有些图像完全看不出来？答案取决于是否事先知道图像边界：紧支撑可以让精确数据唯一决定图像，但并不能给出一个对微小误差也可靠的逆。这两件事需要分开证明。

## 9.1 已经看到的频域和没看到的频域

继续使用定义（8.1）的平行直线投影与第八章的 Fourier 约定。取一个非空开角区间 $I\subset(0,\pi)$，长度严格小于 $\pi$。定义其可见频率域
$$
\mathcal C_I=\{\sigma n_\alpha:\sigma\ne0,\ \alpha\in I\}\subset\mathbb R^2 .
$$
它包含两个互相对着的开扇区。切片定理使已知的 $Rf|_I$ 正好给 $\widehat f$ 在 $\mathcal C_I$ 内的读数；零点与扇区边缘不影响下面的 $L^2$ 积分。

**定理 9.1（紧支撑给出唯一性）。** 若 $f_1,f_2\in L^1(\mathbb R^2)$ 均有紧支撑，且 $Rf_1(\alpha,s)=Rf_2(\alpha,s)$ 对几乎处处的 $(\alpha,s)\in I\times\mathbb R$ 成立，则 $f_1=f_2$ 几乎处处。

**证明。** 令 $f=f_1-f_2$。由切片定理和 Fubini 定理，$\widehat f(\sigma n_\alpha)=0$ 对几乎每个 $\alpha\in I$ 及每个 $\sigma$ 成立。按第八章的有符号极坐标换元，$\widehat f=0$ 在 $\mathcal C_I$ 内几乎处处；因为 $L^1$ 函数的 Fourier 变换连续，所以它在这个开域处处为零。

固定 $\xi_0\in\mathcal C_I$。对任意 $\xi\in\mathbb R^2$，沿连接它们的频率直线考察
$$
G(z)=\int_{\mathbb R^2} f(x)e^{-ix\cdot\xi_0}e^{-iz\,x\cdot(\xi-\xi_0)}\,dx.
$$
由于 $f$ 的支撑紧，$x\cdot(\xi-\xi_0)$ 在被积区域有界；展开最后一个指数，并用指数级数的绝对和支配，就知 $G$ 有一个绕 $z=0$ 且收敛半径无穷的幂级数。对足够小的实 $z$，$\xi_0+z(\xi-\xi_0)$ 仍在 $\mathcal C_I$，故 $G(z)=0$。所以零点处的每个导数都为零，所有幂级数系数都为零。取 $z=1$ 得 $\widehat f(\xi)=0$。最后由 Fourier 变换在 $L^1$ 上的唯一性，$f=0$ 几乎处处。这里是从无误差的读数推导唯一性，尚未说如何稳定求值。

**例题 9.2（不要求紧支撑时，确有完全看不见的图）。** 在 $\mathcal C_I$ 闭包外取一个小开球，再取其中非零的光滑紧支撑函数 $\psi$。可让球不与其负球相交。置 $\widehat f(\xi)=\psi(\xi)+\overline{\psi(-\xi)}$，其 Fourier 逆变换是实 Schwartz 函数且不为零。由于 $\widehat f$ 在可见域及原点都为零，切片定理和一维逆变换给 $Rf|_I=0$。此 $f$ 必不紧支撑，否则与定理 9.1 矛盾。因此“缺的频率完全没有信息”在无支撑限制的类里可以真成立，但不是紧支撑情形的答案。

## 9.2 唯一不等于能扛住噪声

仍取上述 $I$，并选一个单位向量 $\nu$ 使其所在直线与可见域的闭包方向有正的夹角。等价地，可选 $\gamma<1$ 满足 $|n_\alpha\cdot\nu|\le\gamma$ 对 $\alpha\in I$ 成立。这是因为所取角区间的长度严格小于半周。

**定理 9.3（固定紧支撑下的快速隐身序列）。** 取任一非零实函数 $\varphi\in C_c^\infty(\mathbb R^2)$，置
$$
f_N(x)=\varphi(x)\cos(N\nu\cdot x),\qquad N=1,2,\ldots .
$$
所有 $f_N$ 都有同一个紧支撑约束，且
$$
\|f_N\|_2\longrightarrow\frac{\|\varphi\|_2}{\sqrt2}>0,\qquad
\|Rf_N\|_{L^2(I\times\mathbb R_s)}=O(N^{-k})\quad\text{对每个整数 } k\ge1. \tag{9.1}
$$
因而从可见数据的 $L^2$ 范数到图像的 $L^2$ 范数，不存在连续的紧支撑逆，即使这些图都光滑且支撑落在同一个固定有界区域。

**证明。** 由 $\cos^2 u=(1+\cos(2u))/2$，
$$
\|f_N\|_2^2=\tfrac12\|\varphi\|_2^2+
 \tfrac12\int \varphi(x)^2\cos(2N\nu\cdot x)\,dx.
$$
末项对 $\nu$ 方向积分分部一次后至多为 $C/N$，因为 $\varphi^2$ 有紧支撑，且方向导数可积。于是第一条成立。

余弦的两个频率因子平移原频谱，切片定理给出
$$
\widehat{Rf_N}(\alpha,\sigma)=
 \tfrac12\left(\widehat\varphi(\sigma n_\alpha-N\nu)
              +\widehat\varphi(\sigma n_\alpha+N\nu)\right).
$$
对于可见角，有
$$
|\sigma n_\alpha\pm N\nu|^2
\ge\sigma^2+N^2-2\gamma|\sigma|N
\ge(1-\gamma)(\sigma^2+N^2).
$$
因 $\widehat\varphi$ 快速衰减，对任意整数 $K\ge1$，上式使两项的模均不超过 $C_K(1+|\sigma|+N)^{-K}$，常数独立于 $\alpha,\sigma,N$。例如将 $1-\Delta$ 反复转移到 $\varphi$ 上，即得所需频域衰减。由一维 Plancherel，数据范数的平方至多为常数乘
$$
\int_{\mathbb R}(1+N+|\sigma|)^{-2K}d\sigma
=\frac{2}{2K-1}(1+N)^{1-2K}.
$$
对任意 $k$ 取 $K=k+1$，得到第二条。数据趋于零但对应图像不趋于零，证明逆在零数据处不连续。

这里扰动的波纹方向始终躲在缺角频率域里，但其空间包络仍小到能装进固定区域。紧支撑带来的解析延拓，使一丁点信息确实泄到可见带里；不稳定性恰在于这点泄漏可以小到任意代数阶。

## 9.3 把缺角频率置零，得到的是哪个图像

**命题 9.4（可见分量的正交投影）。** 对 $f\in L^2(\mathbb R^2)$，定义可见分量
$$
\widehat{f_{\rm vis}}(\xi)=\mathbf1_{\mathcal C_I}(\xi)\widehat f(\xi).
$$
它是 $f$ 向“频谱在 $\mathcal C_I$ 外几乎处处为零”这一闭子空间的 $L^2$ 正交投影，误差满足
$$
\|f-f_{\rm vis}\|_2^2=(2\pi)^{-2}\int_{\mathbb R^2\setminus\mathcal C_I}|\widehat f(\xi)|^2d\xi.
$$
对第八章的 Schwartz 图像，从可见投影切片填回频域、把未观测部分填零，恰给这个 $f_{\rm vis}$。

**证明。** $L^2$ Fourier 变换（乘固定归一化因子后）是等距映射。在频域乘以指标函数是自伴随、幂等的有界算子，像正是相应频谱子空间；它的像与补集中的余量逐点内积为零，故是正交投影。计算余量的平方范数即得误差式。最后一句由切片定理对可见部分逐条读取频谱直接得出。

这个填零结果没有假装替我们算了解析延拓。在实际有噪的数据问题里，显示可见分量和把缺失细节交给先验补全，是两个不同的目标。本章的不稳定性说明，不能只凭图像紧支撑就保证补全可靠。

## 延伸阅读

有限角数据与紧支撑的解析性，可和 [F. Natterer 的 The Mathematics of Computerized Tomography](https://doi.org/10.1137/1.9780898719284) 中的 Fourier 分析与不完全数据讨论对照。本章的反例针对理想连续线积分和所写的 $L^2$ 范数，不评估任何具体成像设备的性能。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**9.1** 若只在有限个法向 $n_{\alpha_1},\ldots,n_{\alpha_m}$ 测量全部直线，证明即使图像光滑紧支撑也可以有非零图完全看不见。可从 $\varphi\in C_c^\infty$、$\int\varphi\ne0$ 出发，对每个方向作一次沿其直线方向的导数。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 取 $I=(0,\pi/6)$。说明怎样用位于 $\pm(0,1)$ 邻近的小球内的光滑频谱构造一个实 Schwartz 图像，使数据全为零。说明为何逆 Fourier 得到的函数不可能紧支撑。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 用定理 9.3 的序列构造两组都非负、落在同一个固定紧支撑中的光滑图像，使数据差趋于零但图像差不趋于零。说明非负约束单独使用时为什么不能去掉这条不稳定性。

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 对定理 9.3 的 $f_N$，证明把未观测频率填零所得 $(f_N)_{\rm vis}$ 在 $L^2$ 中趋于零，而原图像不趋于零。不要只从无权的数据范数直接推出该结论；算出极坐标积分中的权。

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 固定整数 $j\ge1$。取 $u_N=N^{-j}f_N$ 并证明 $\{u_N\}$ 的 $H^j$ 范数有界（$H^j$ 范数可用各阶至 $j$ 的普通导数的 $L^2$ 范数之和定义）。说明即使加这条统一的正则性界，也没有形如 $\|u\|_2\le C\|Ru\|_{L^2(I\times\mathbb R)}^\eta$ 的统一估计可用于这组图像，其中 $C,\eta>0$ 固定。

</div>
