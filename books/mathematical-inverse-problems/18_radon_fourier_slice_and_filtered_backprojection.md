# 第十八章　直线积分怎样拼回平面上的图像

给一张透明的平面图，把穿过它的每条直线上的亮度加起来。只看固定方向，会沿着一维压缩掉另一维。若从半圈的方向都做一次，结果为什么足够重建原图？可以先把每张一维投影翻译为傅里叶频谱上的一条直线，再数一数不同半径处，拼回整张频谱需要多少权重。这个几何权重也会让高频噪声传入结果。本章最后把两种误差直接分开：舍掉的图像细节，以及留下的噪声。

## 18.1 一维投影提供二维频谱上的一条径向直线

约定 $n_\theta=(\cos\theta,\sin\theta)$、$t_\theta=(-\sin\theta,\cos\theta)$，其中 $n_\theta$ 是积分直线的法向。对平面上的实或复 Schwartz 函数 $f$，定义 Radon 变换
$$
p(\theta,s)=Rf(\theta,s)=\int_{\mathbb R}f(sn_\theta+u t_\theta)\,du,
\qquad 0\le\theta<\pi .
$$
负的 $s$ 也要保留；这样半圈法向已经枚举各条无向直线。不特别标注时，傅里叶变换用 $\widehat h(\xi)=\int e^{-ix\cdot\xi}h(x)\,dx$，逆变换因子在 $d$ 维是 $(2\pi)^{-d}$。

**命题 18.1（切片公式）。** 只在变量 $s$ 上取傅里叶变换有
$$
\widehat p(\theta,\sigma)=\widehat f(\sigma n_\theta).
\tag{18.1}
$$

**证明。** 将 $p$ 的定义代入 $\int_{\mathbb R}e^{-is\sigma}p(\theta,s)\,ds$；绝对可积允许交换两个积分。坐标 $x=sn_\theta+ut_\theta$ 的 Jacobi 行列式绝对值为一，且 $x\cdot n_\theta=s$，双重积分正是 $\widehat f(\sigma n_\theta)$。对一般 $L^1$ 函数，这一计算也成立，投影只需在 $s$ 几乎处处定义。

## 18.2 先滤波，再回投

令 $\Lambda$ 表示一维傅里叶乘子 $|\sigma|$，即 $(\Lambda h)^{\wedge}(\sigma)=|\sigma|\widehat h(\sigma)$。将一份投影 $h(\theta,\cdot)$ 沿所有平行于 $t_\theta$ 的线拉回平面，再对不同角度相加，称为**回投**。直接回投原始投影并不能消掉不同频率的权重差。

**定理 18.2（滤波回投）。** 对上述 $f$，
$$
f(x)=\frac{1}{2\pi}\int_0^\pi
  (\Lambda p)(\theta,x\cdot n_\theta)\,d\theta .
\tag{18.2}
$$

**证明。** 用二维傅里叶反演，将频率坐标写成 $\xi=\sigma n_\theta$，其中 $\theta\in[0,\pi)$、$\sigma\in\mathbb R$。除了零点和角度切缝，频率平面被覆盖一次，面积元是 $|\sigma|\,d\sigma\,d\theta$。因此
$$
f(x)=\frac1{(2\pi)^2}\int_0^\pi\int_{\mathbb R}
e^{i\sigma x\cdot n_\theta}\widehat p(\theta,\sigma)|\sigma|\,d\sigma\,d\theta .
$$
内层积分是 $2\pi$ 倍的一维滤波结果，得（18.2）。这是斜坡滤波因子 $|\sigma|$ 的来源：不是经验上刻意锐化图像，而是每个半径对应的平面频率面积不同。

用同一个坐标变换计算能量，得到
$$
\|f\|_{L^2(\mathbb R^2)}^2
=\frac1{2\pi}\int_0^\pi
    \|\Lambda^{1/2}p(\theta,\cdot)\|_{L^2(\mathbb R)}^2\,d\theta .
\tag{18.3}
$$
其中一维的 $\Lambda^{1/2}$ 乘子为 $|\sigma|^{1/2}$。证明是二维 Plancherel 的频域积分乘上 $|\sigma|$ 面积元，再利用一维 Plancherel。滤波回投需要完整的一阶乘子，但衡量数据能量只需要半阶，两种式子的常数也要分别核对。

## 18.3 有噪声时先只拼到半径 $T$

观测 $p+e$，设 $\|e\|_{L^2([0,\pi)\times\mathbb R)}\le\delta$。用滤波回投，但把傅里叶乘子截为 $|\sigma|\mathbf 1_{\{|\sigma|\le T\}}$，重建记作 $f_T^{\rm obs}$。这对一般 $L^2$ 数据也有定义：在频率平面上令
$$
\widehat{f_T^{\rm obs}}(\sigma n_\theta)
=\mathbf 1_{\{|\sigma|\le T\}}\,[\widehat p(\theta,\sigma)+\widehat e(\theta,\sigma)] .
$$
右边乘面积权后平方可积；此定义与光滑数据时的截断积分一致。分别记无噪截断结果为 $f_T$，以及平面傅里叶乘子 $|\xi|^\alpha$ 为 $|D|^\alpha$。则对 $\alpha>0$，
$$
\|f_T^{\rm obs}-f_T\|_2\le \sqrt{\frac{T}{2\pi}}\,\delta,
\qquad
\|f_T-f\|_2\le T^{-\alpha}\||D|^\alpha f\|_2 .
\tag{18.4}
$$
第一个不等式在频率积分中用 $|\sigma|\le T$，再用一维 Plancherel；第二个在被丢弃的区域 $|\xi|>T$ 中用 $1\le |\xi|^{2\alpha}/T^{2\alpha}$，然后取平方根。$T$ 大可留下更多真实高频，却也使数据噪声传入更大；这一截断和前面奇异值滤波的章节是同一种取舍。

## 习题

<div data-mb-exercise="ch18-ex01">

**1.** 令 $f(x)=e^{-|x|^2/2}$，求其一维投影 $p$，再用（18.2）在 $x=0$ 处直接核对全部归一化常数。可用一维标准高斯积分及其傅里叶变换。

</div>

<div data-mb-exercise="ch18-ex02">

**2.** 令 $f_a(x)=f(x-a)$，求 $Rf_a$ 与 $Rf$ 的关系。将你的式子代入一维傅里叶变换，验证与二维平移公式相容。

</div>

<div data-mb-exercise="ch18-ex03">

**3.** 对圆盘的示性函数 $f=\mathbf 1_{\{|x|\le R\}}$、$R>0$，直接算 $Rf$，并将其对 $s$ 积分求圆盘面积。这里是否需要假定示性函数是 Schwartz 函数？

</div>

<div data-mb-exercise="ch18-ex04">

**4.** 取 $\beta\ge0$。把（18.3）推广为从投影读出平面上的 $\||D|^\beta f\|_2$，给出乘子的阶数和常数。

</div>

<div data-mb-exercise="ch18-ex05">

**5.** 已知 $\||D|^\alpha f\|_2\le A$，且 $A,\alpha,\delta>0$。用（18.4）两项平衡的办法选择 $T$，给出重建误差随 $\delta$ 下降的幂次及常数。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
