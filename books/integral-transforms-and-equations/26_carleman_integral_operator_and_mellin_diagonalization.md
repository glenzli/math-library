# 第二十六章　半轴上的齐次积分核，怎样被 Mellin 变换完全对角化

第十章把半轴上的乘法尺度换成实轴上的加法变量，得到 Mellin 变换及相应的卷积公式；第二十四、二十五章则讨论紧区间内的连续正核及其离散谱展开。然而一个积分核即便处处平滑，若定义域是无界的，所得算子也可能完全没有平方可积的本征向量。Carleman 积分算子给出了极为具体的例子：它的核仅为两个正变量之和的倒数，具有严格的尺度对称性。利用对数坐标的酉变换，可以显式计算其乘子、全部谱与最佳积分不等式，并理解为什么无核不等于逆算子有界。

## 26.1 从正半轴转到对数坐标

在复 Hilbert 空间 $L^2(0,\infty;dx)$ 上，考虑
$$
 (Cf)(x)=\int_0^\infty\frac{f(y)}{x+y}\,dy,\qquad x>0 .
$$
对固定 $x>0$，因
$$
 \int_0^\infty(x+y)^{-2}\,dy=\frac1x,
$$
Cauchy–Schwarz 使该积分对每个 $f\in L^2$ 绝对收敛（使用任意平方可积代表）。这里 $C$ 名为 Carleman 算子；为证明它确实将 $L^2$ 映入自身以及精确范数，需要进一步利用核结构。

定义 $U:L^2(0,\infty)\to L^2(\mathbb R)$，
$$
 (Uf)(t)=e^{t/2}f(e^t).
$$
换元 $x=e^t$ 给
$$
 \int_{\mathbb R}|Uf(t)|^2dt
 =\int_0^\infty |f(x)|^2dx,
$$
逆变换为 $(U^{-1}g)(x)=x^{-1/2}g(\log x)$，所以 $U$ 是酉映射。

**命题 26.1（对数卷积化）。** 取
$$
 k(t)=\frac1{2\cosh(t/2)}.
$$
则
$$
 UCU^{-1}g=k*g .
$$
特别地 $C$ 有界，且 $\|C\|\le\|k\|_{L^1(\mathbb R)}$。

**证明。** 首先对紧支撑光滑 $g$ 直接换元 $y=e^s$，
$$
 \begin{aligned}
 (UCU^{-1}g)(t)
 &=e^{t/2}\int_{\mathbb R}
          \frac{e^{-s/2}g(s)e^s}{e^t+e^s}\,ds\\
 &=\int_{\mathbb R}
        \frac{e^{(t+s)/2}}{e^t+e^s}g(s)\,ds\\
 &=\int_{\mathbb R}\frac{g(s)}{2\cosh((t-s)/2)}\,ds .
 \end{aligned}
$$
因 $k(t)$ 按指数衰减，$k\in L^1$，由 Young 卷积不等式右侧给有界 $L^2$ 算子。对一般 $f$，在 $L^2$ 中用相应稠密子类的序列近似；核在每个固定 $x>0$ 对 $f$ 的作用是连续线性泛函，上述酉等式由 $L^2$ 收敛及几乎处处收敛子列传给一般情形。范数界由酉等价和 Young 不等式得到。证毕。

值得注意的是，原变量的核不依赖 $x-y$，而对数变量上所得核仅依赖 $t-s$。这一步使原问题的尺度对称转化为普通平移不变性。

## 26.2 精确的 Fourier 乘子

在实轴采用酉 Fourier 变换
$$
 (\mathcal Fg)(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}e^{-i\xi t}g(t)\,dt .
$$
对卷积核使用未额外归一化的乘子
$$
 m(\xi)=\int_{\mathbb R}e^{-i\xi t}k(t)\,dt .
$$
这样 $\mathcal F(k*g)=m\mathcal Fg$，不应再在乘子前多乘或少乘一个 $\sqrt{2\pi}$。

**定理 26.2（Carleman 乘子）。** 对全部实 $\xi$，
$$
 m(\xi)=\frac{\pi}{\cosh(\pi\xi)}.
$$

**证明。** 固定实数 $\xi$，取复函数
$$
 F(z)=\frac{e^{-i\xi z}}{2\cosh(z/2)}.
$$
在矩形顶点 $-R,R,R+2\pi i,-R+2\pi i$ 内部，它只有一个简单极点 $z=i\pi$。分母的导数恰是 $\sinh(z/2)$，在极点取值 $i$，因此留数为
$$
 \operatorname{Res}_{z=i\pi}F(z)=e^{\pi\xi}/i .
$$
水平上移 $2\pi i$ 时，分母改变符号而分子乘以 $e^{2\pi\xi}$，故 $F(t+2\pi i)=-e^{2\pi\xi}F(t)$。两条竖边的指数因子在有限高度上有界，分母模长随 $R$ 指数增长，故竖边积分趋零。按矩形正向积分，顶边从右到左，于是留数定理在 $R\to\infty$ 时给
$$
 (1+e^{2\pi\xi})m(\xi)
 =2\pi i\cdot e^{\pi\xi}/i=2\pi e^{\pi\xi}.
$$
化简就是所需式。该计算还给出 $m(0)=\int k=\pi$。证毕。

因此酉 Mellin 变换 $\mathcal M=\mathcal F U$ 可写为
$$
 (\mathcal Mf)(\xi)=(2\pi)^{-1/2}
       \int_0^\infty x^{-1/2-i\xi}f(x)\,dx,
$$
积分式先在适当稠密子空间上定义，再延拓至整个 $L^2$。由命题 26.1 和定理 26.2 得到精确对角化
$$
 \mathcal M C\mathcal M^{-1}=M_m ,
$$
其中 $M_m$ 表示按函数 $m$ 逐点相乘的算子。

## 26.3 范数、连续谱与精确的两重坐标

**定理 26.3（Carleman 算子的谱）。** $C$ 是有界自伴正算子，算子范数为 $\pi$，谱等于闭区间 $[0,\pi]$，没有点谱。它不是紧算子；对于 $\zeta\notin[0,\pi]$，
$$
 \|(C-\zeta I)^{-1}\|=\frac1{\operatorname{dist}(\zeta,[0,\pi])}.
$$

**证明。** 在 Mellin 表示中，$m$ 实、正且有界，所以 $M_m$ 自伴非负，$m(0)=\pi$，任意邻域内都有一片正测度区域使 $m$ 接近 $\pi$，从而其本质上确界为 $\pi$。乘法算子的范数等于该本质上确界：上界直接积分，反向取支持在乘子接近上确界区域的单位函数。因此 $C$ 的范数为 $\pi$。

若 $\zeta\notin[0,\pi]$，乘法算子 $1/(m-\zeta)$ 有界，直接提供逆及所列逆范数。若 $\zeta\in[0,\pi]$，则对于每个 $\eta>0$，都有正测度集合使 $|m-\zeta|<\eta$（当 $\zeta=0$ 时取足够大的频率区间，当 $\zeta=\pi$ 时取零点附近）。选取在该集合内支持的单位向量，得到 $(M_m-\zeta I)$ 作用后的范数不超过 $\eta$，于是它没有有界逆，属于谱。另一方面，本征关系 $(m-\zeta)g=0$ 要求 $g$ 支持在等值集合上；对 $\zeta\in(0,\pi)$ 只有两个点，$\zeta=\pi$ 只有零点，$\zeta=0$ 则没有点。它们都是零测集，任何平方可积的本征向量只能为零。

最后取某个有界频率区间 $E$，在其上 $m$ 有确定的正下界 $c>0$。将 $E$ 分为无穷多个互不相交而正测度的子区间，取对应的归一化指标函数 $g_j$。各 $M_mg_j$ 支撑不交且范数至少 $c$，所以任意两个之距至少 $\sqrt2c$，没有收敛子列，排除了紧性。酉等价将各结论传回 $C$。证毕。

还能进一步看出谱是绝对连续的。令
$$
 r(\lambda)=\frac1\pi\operatorname{arcosh}(\pi/\lambda),
 \qquad 0<\lambda<\pi .
$$
它是正频率上乘子 $m$ 的反函数，在两条频率分支的导数大小满足
$$
 |m'(\pm r(\lambda))|
 =\pi\lambda\sqrt{1-(\lambda/\pi)^2}.
$$
于是对任意 $g\in L^2(\mathbb R)$，其谱测度（在乘法表示下即 $|g(\xi)|^2d\xi$ 由 $m$ 推前）在 $(0,\pi)$ 上有密度
$$
 \frac{|g(r(\lambda))|^2+|g(-r(\lambda))|^2}
      {\pi\lambda\sqrt{1-(\lambda/\pi)^2}}.
$$
这是在正负两半轴分别使用一维变量换元得到的，两个端点均无原子。两条分支的 Jacobian 开平方后可把 $L^2(\mathbb R)$ 酉地换元为 $L^2((0,\pi);\mathbb C^2)$，在该空间上算子仅按 $\lambda$ 相乘，解释谱为何几乎处处有两个独立频率分支。

## 26.4 积分不等式的锐常数为什么不取到

**推论 26.4（半轴 Hilbert 积分不等式）。** 对任意 $f,g\in L^2(0,\infty)$，
$$
 \int_0^\infty\int_0^\infty
       \frac{|f(x)||g(y)|}{x+y}\,dx\,dy
 \le\pi\|f\|_2\|g\|_2 .
$$
常数 $\pi$ 是最小可能的普适常数；若两函数均非零，等号不能成立。

**证明。** 对非负紧支撑截断，双重积分等于对应算子配对，由有界性及 Cauchy–Schwarz 得所列界。一般函数取非负绝对值的递增截断并用 Tonelli 及单调收敛传递，右侧范数也收敛。

为核验锐性，令 $G_L=L^{-1/2}\mathbf1_{(-L/2,L/2)}$，其 $L^2$ 范数为一，逆变换为非负半轴函数 $f_L(x)=L^{-1/2}x^{-1/2}\mathbf1_{(e^{-L/2},e^{L/2})}(x)$。由卷积换元，
$$
 \langle Cf_L,f_L\rangle
 =\frac1L\int_{-L/2}^{L/2}\int_{-L/2}^{L/2} k(t-s)\,dt\,ds
 =\int_{\mathbb R}(1-|u|/L)_+ k(u)\,du .
$$
主导收敛给极限 $\int_{\mathbb R}k=\pi$，所以任何更小常数都会被这样的点对推翻。若 $g$ 非零，由 $m(\xi)<\pi$ 几乎处处，Mellin 表示给
$$
 \|C|g|\|_2^2=\int_{\mathbb R}m(\xi)^2|\mathcal M|g|(\xi)|^2d\xi
 <\pi^2\|g\|_2^2 .
$$
对非零 $f$ 使用 Cauchy–Schwarz 得严格不等式，故没有非零等号点对。证毕。

## 26.5 无核算子也可能没有稳定逆

**推论 26.5（值域与逆的定义域）。** $C$ 单射且值域稠密，但不满射，逆算子在其值域上无界。对给定 $g\in L^2(0,\infty)$，
$$
 g\in\operatorname{ran}C
 \quad\Longleftrightarrow\quad
 \cosh(\pi\xi)(\mathcal Mg)(\xi)\in L^2(\mathbb R).
$$
若条件成立，唯一解 $Cf=g$ 满足 $\mathcal Mf=(\mathcal Mg)/m$。

**证明。** 因 $m>0$ 几乎处处，单射及上述值域判据从乘法表示直接得出。若某个 $g$ 正交于 $\operatorname{ran}C$，则由自伴性 $Cg=0$，从单射性得 $g=0$，所以值域稠密。选 $\mathcal Mg=(1+|\xi|)^{-1}$，它平方可积，但乘 $\cosh(\pi\xi)$ 后不平方可积，从而值域不是全空间。取 $\mathcal Mf_R=\mathbf1_{[R,R+1]}$，单位范数，而
$$
 \|Cf_R\|_2\le m(R)\longrightarrow0\qquad(R\to\infty).
$$
若值域上的逆有界，应用至 $Cf_R$ 会推出 $\|f_R\|_2\to0$，矛盾。证毕。

这里从乘子的精确高频衰减可以直接看出恢复原函数时的放大机制；这个算子不同于紧算子，但小谱值仍使反演不稳定。下一章将把核限制在有限对数区间上，观察连续谱怎样通过一列有限区间紧算子的迹和谱分布恢复。

延伸阅读：D. R. Yafaev, [Quasi-Carleman operators and their spectral properties](https://arxiv.org/abs/1404.6742)，讨论 Carleman 及更一般 Hankel 型积分算子。本章仅用原齐次核与 Mellin 变换建立自足的经典结论。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1** 使用直接的对数换元，说明卷积核关于同时平移两变量及交换两变量的对称性；计算 $m(0)$ 和 $m((\log2)/\pi)$，解释常数归一化。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2** 设 $0<\lambda_0<\pi$，求乘子满足 $m(\xi)>\lambda_0$ 的频率区间及其长度。对于 $\lambda_0=\pi/2$ 给出具体表达。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3** 对 $f$ 的 Mellin 变换取 $\mathcal Mf=\mathbf1_{[R,R+1]}$（$R>0$），求 $\|f\|_2$，给出 $\|Cf\|_2^2$ 的精确表达及其随 $R\to\infty$ 的上界。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4** 求解 $Cf=g$，其中 $\mathcal Mg(\xi)=e^{-a|\xi|}$、$a>0$。证明平方可积解存在当且仅当 $a>\pi$；在存在时写出解的 Mellin 变换。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5** 验证推论 26.4 中的 $f_L$ 为单位向量。利用 $k$ 的正性证明 $\langle Cf_L,f_L\rangle$ 随 $L$ 严格增加，且始终小于 $\pi$，说明为何能证明锐性却没有达到等号。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
