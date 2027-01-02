# 第六十一章　同一个椭圆函数怎样在格点和 Fourier 表示之间切换

Weierstrass 函数由二维格点上的级数或乘积定义，极点位置及主部具有明确的格结构。Jacobi theta 函数由单个整数指标的高斯型 Fourier 级数构造。前两章分别建立了它们的零点、准周期和解析性质。本章利用零点与准周期乘子确定归一化的奇 theta 函数的乘积表示，再通过对数导数建立其与 Weierstrass zeta、$\wp$ 函数的关系，进而推导一维 Fourier 级数表示及其水平带内的收敛性。

## 61.1 用准周期证明归一化的 theta 乘积

沿用 $\tau\in\mathbb H$、$\Lambda_\tau=\mathbb Z+\tau\mathbb Z$，令
$$
 Q=e^{2\pi i\tau},\qquad |Q|<1 .
$$
本章 $Q$ 是全周期指数（前章级数通常写 $q=e^{\pi i\tau}$，所以 $Q=q^2$）。定义函数
$$
 P(z)=\sin(\pi z)\prod_{n=1}^\infty
            (1-Q^ne^{2\pi iz})(1-Q^ne^{-2\pi iz}).
$$

**命题 61.1（乘积的零点和准周期）。** $P$ 是整函数，零点恰为格 $\Lambda_\tau$ 的格点且每个零点简单。并且有
$$
 P(z+1)=-P(z),\qquad
 P(z+\tau)=-e^{-\pi i\tau-2\pi iz}P(z).
$$

**证明。** 在任意紧集上，$|e^{\pm2\pi iz}|$ 均有有限上界，故两类乘积因子与一的差均按几何级数衰减。由尾部解析对数的正规收敛，乘积定义整函数，且不产生单因子零点之外的零点。正弦因子的零点为整数；其余因子的零点由 $e^{2\pi iz}=Q^{-n}$ 或 $e^{-2\pi iz}=Q^{-n}$ 确定，分别为整数与 $-n\tau$ 或 $n\tau$ 之和。因 $\operatorname{Im}\tau>0$，不同的 $n$ 及不同符号所对应的零点互不重合；各单因子的零点均为简单零点，故乘积的零点恰为全部格点，且均为简单零点。

将 $z$ 平移一个单位，两个指数函数不变，正弦函数变号，因此第一条准周期关系成立。为证第二条，记 $u=e^{2\pi iz}$，将正弦函数表示为 $(u-1)/(2i e^{\pi iz})$。设
$$
 A(u)=(u-1)\prod_{n=1}^\infty(1-Q^n u)(1-Q^n/u),
 \qquad P(z)=\frac{A(u)}{2i e^{\pi iz}}.
$$
平移 $\tau$ 对应变量变换 $u\mapsto Qu$。对两个几何收敛的乘积分别变换求积指标，得
$$
 \begin{aligned}
 A(Qu)
  &=(Qu-1)\prod_{n\ge1}(1-Q^{n+1}u)
              \prod_{n\ge1}(1-Q^{n-1}/u)\\
  &=-(1-1/u)\prod_{n\ge1}(1-Q^nu)
              \prod_{n\ge1}(1-Q^n/u)
   =-A(u)/u .
 \end{aligned}
$$
上述重编号在 $u\in\mathbb C\setminus\{0\}$ 上的正规收敛乘积中成立，推导不必除以可能为零的因子。因此所得关于 $A$ 的恒等式在整个去心复平面上成立。代回 $u=e^{2\pi iz}$ 后，相应的 $P$ 恒等式在整个复平面上成立。因为分母 $e^{\pi iz}$ 在平移 $\tau$ 时多出 $e^{\pi i\tau}$，得到第二条准周期。

**定理 61.2（奇 theta 的归一化 Jacobi 乘积）。** 在第六十章的奇 theta 记法下，
$$
 \frac{\vartheta(z,\tau)}{\vartheta_z(0,\tau)}
 =\frac{\sin(\pi z)}{\pi}
   \prod_{n=1}^\infty
    \frac{1-2Q^n\cos(2\pi z)+Q^{2n}}{(1-Q^n)^2}.
$$

**证明。** 由定理 60.3 与命题 61.1，$\vartheta$ 和 $P$ 具有相同的简单零点及两个准周期乘子。故商 $\vartheta/P$ 可去除全部奇点，延拓为以 $1,\tau$ 为周期的整函数，因而为非零常数。比较原点处导数得 $\vartheta/\vartheta_z(0,\tau)=P(z)/P'(0)$。根据正弦因子的导数及其余乘积因子在原点的值，得到
$$
 P'(0)=\pi\prod_{n\ge1}(1-Q^n)^2\ne0.
$$
将 $P$ 的乘积内两因子相乘并代入比例恒等式，即得归一化乘积公式。

定理给出除以 $\vartheta_z(0,\tau)$ 后的归一化乘积，并未求出该导数本身的完整乘积公式。所得结论足以导出对数导数及 sigma 函数的归一化公式。若要求完整 Jacobi 三重积的常数因子，还须另行利用 Fourier 系数或无穷乘积恒等式加以确定。

## 61.2 sigma 与 theta 的同零点表示

固定归一格 $\Lambda_\tau$ 的 Weierstrass zeta、sigma 和 $\wp$，并按第五十九章定义其完整周期的增量 $\eta_1,\eta_2$，所以
$$
 \eta_1\tau-\eta_2=2\pi i.
$$
对奇 theta 的对数导数记
$$
 h(z)=\frac{\vartheta_z(z,\tau)}{\vartheta(z,\tau)}.
$$
由于其零点恰为格点且简单，$h$ 在各格点具有留数一的简单极点，与 $\zeta$ 的主部相同。其准周期关系由第六十章得
$$
 h(z+1)=h(z),\qquad h(z+\tau)=h(z)-2\pi i.
$$

**定理 61.3（归一格上的 Weierstrass 与 theta 关系）。** 有
$$
 \zeta(z)=\eta_1z+h(z),\qquad
 \wp(z)=-\eta_1-h'(z),\qquad
 \sigma(z)=e^{\eta_1z^2/2}
              \frac{\vartheta(z,\tau)}{\vartheta_z(0,\tau)}.
$$

**证明。** 考察 $\zeta(z)-h(z)-\eta_1 z$。前两项在每个格点的主部相消，故该差延拓为整函数。平移一时其增量为 $\eta_1-0-\eta_1=0$，平移 $\tau$ 时增量由 Legendre 关系知为 $\eta_2+2\pi i-\eta_1\tau=0$。所以该差为双周期整函数，必为常数。此外 $\zeta$ 与 $h$ 均为奇函数（奇 theta 函数的导数为偶函数），$\eta_1z$ 也为奇函数，故该常数为零，得到第一式。求导后利用 $\zeta'=-\wp$ 即得第二式。

最后令
$$
 F(z)=e^{\eta_1z^2/2}\frac{\vartheta(z,\tau)}{\vartheta_z(0,\tau)}.
$$
该函数与 $\sigma$ 具有相同的简单零点，并满足 $F'/F=\eta_1z+h(z)=\zeta(z)=\sigma'/\sigma$。故二者之商在非零点处的导数为零，而且在零点处均可去除奇点，延拓为非零常函数。由 $F'(0)=\sigma'(0)=1$，此常数等于一，故所求恒等式成立。

由此 sigma 函数既可表示为二维格点上的正规乘积，也可表示为一维高斯型 Fourier 级数与非周期指数因子的乘积。两种表示由相同的零点、准周期增量及原点处的归一化确定。

## 61.3 水平带内的 Fourier 级数

对定理 61.2 的归一化乘积作对数微分。常数因子与归一化不影响导数，正弦的对数导数为 $\pi\cot(\pi z)$。对两个乘积因子求导分别给
$$
 \frac{-2\pi i Q^n e^{2\pi iz}}{1-Q^ne^{2\pi iz}},
 \qquad
 \frac{2\pi i Q^n e^{-2\pi iz}}{1-Q^ne^{-2\pi iz}}.
$$

**定理 61.4（zeta 与 $\wp$ 的带内 Fourier 表示）。** 当 $|\operatorname{Im}z|<\operatorname{Im}\tau$ 且 $z\notin\mathbb Z$ 时，
$$
 \begin{aligned}
 \zeta(z)&=\eta_1 z+\pi\cot(\pi z)
              +4\pi\sum_{n\ge1}\frac{Q^n}{1-Q^n}\sin(2\pi nz),\\
 \wp(z)&=-\eta_1+\pi^2\csc^2(\pi z)
              -8\pi^2\sum_{n\ge1}
                    \frac{nQ^n}{1-Q^n}\cos(2\pi nz).
 \end{aligned}
$$
并且准周期常数可以由绝对收敛级数给出
$$
 \eta_1=\frac{\pi^2}{3}-8\pi^2\sum_{n\ge1}
                                \frac{nQ^n}{1-Q^n}.
$$

**证明。** 在所给开水平带内，每个 $Q^n e^{\pm2\pi iz}$ 的模均小于一。对于其中任一较窄的闭带 $|\operatorname{Im}z|\le B<\operatorname{Im}\tau$，各项的模至多为 $e^{-2\pi(n\,\operatorname{Im}\tau-B)}$，从而保证相应的几何双重级数在该闭带上一致绝对收敛。展开两个乘积因子的对数导数并合并，得到
$$
 \begin{aligned}
 h(z)-\pi\cot(\pi z)
 &=2\pi i\sum_{n,m\ge1}Q^{nm}
         (e^{-2\pi im z}-e^{2\pi im z})\\
 &=4\pi\sum_{m\ge1}\left(\sum_{n\ge1}Q^{nm}\right)\sin(2\pi mz)\\
 &=4\pi\sum_{m\ge1}\frac{Q^m}{1-Q^m}\sin(2\pi mz).
 \end{aligned}
$$
由定理 61.3 的 $\zeta=\eta_1z+h(z)$ 得第一式。逐项微分后的级数仍在较窄闭带上绝对一致收敛，因为新增多项式因子 $n$ 不影响指数衰减的可和性。故求负导数即得 $\wp$ 的第二个公式。

最后由第五十九章的定义，$\zeta(z)$ 在原点的 Laurent 展开为 $z^{-1}+O(z^3)$，没有 $z$ 次项。另一方面
$$
 \pi\cot(\pi z)=z^{-1}-\frac{\pi^2}3 z+O(z^3).
$$
带内正弦级数的 $z$ 次项系数为 $8\pi^2\sum_{n\ge1} nQ^n/(1-Q^n)$。根据第一式左端的 $z$ 次项系数为零，即得 $\eta_1$ 的级数表达式。

上述两个 Fourier 展开的绝对收敛性仅在指定的开水平带内得到保证。其中显式余切项和余割平方项具有格点处的极点。若计算点位于收敛带之外，可先利用周期或准周期关系将其移入给定水平带。

## 61.4 当虚周期变大：从二维格退化到三角函数

考察归一格族 $\Lambda_{\tau}$，令 $\operatorname{Im}\tau\to\infty$，同时允许实部变化。此时 $|Q|\to0$，可由上一节的 Fourier 表示导出 Weierstrass 函数向三角函数的退化极限。

**命题 61.5（三角退化极限）。** 在任意不碰到整数点的固定复平面紧集上一致地，
$$
 \zeta(z)\longrightarrow\frac{\pi^2}3z+\pi\cot(\pi z),\qquad
 \wp(z)\longrightarrow-\frac{\pi^2}3+\pi^2\csc^2(\pi z).
$$

**证明。** 记 $q_0=|Q|<1$，则 $\sum_{n\ge1}n|Q|^n/(1-|Q|^n)$ 至多为
$$
 \frac1{1-q_0}\sum_{n\ge1}n q_0^n=\frac{q_0}{(1-q_0)^3},
$$
所以 $\eta_1\to\pi^2/3$。在固定紧集上 $|\operatorname{Im}z|\le B$，正弦和余弦项的绝对值至多为 $e^{2\pi nB}$，故两类 Fourier 和的绝对值分别被常数乘以 $\sum_{n\ge1}(q_0e^{2\pi B})^n$ 和 $\sum_{n\ge1}n(q_0e^{2\pi B})^n$ 控制（另外有因子 $1/(1-q_0)$）。当虚周期越来越大时，$q_0e^{2\pi B}\to0$，两级数都一致趋零。任何固定紧集最终都处于前节开带内，避开整数点又确保余切和余割平方有限，于是得到所需极限。

极限函数中的极点仍分布在第一周期方向的整数格点，而第二周期方向的非整数格点逐渐远离固定紧集。极限分别由三角函数与相应的线性或常数修正项组成。

参考：NIST [DLMF 第 20.5 节](https://dlmf.nist.gov/20.5) 的 theta 乘积与[第 23.6 节](https://dlmf.nist.gov/23.6) 的 Weierstrass–theta 关系。本章的角变量为 $\pi z$ 的归一化版本，格基元采用 $1,\tau$，计算时要相应区分导数尺度。

## 习题

<div data-mb-exercise="ch61-ex01">

**61.1　乘积变换的一个移位。** 对 $u\in\mathbb C\setminus\{0\}$，设 $A(u)=(u-1)\prod_{n\ge1}(1-Q^nu)(1-Q^n/u)$，利用重排直接证明 $A(Qu)=-A(u)/u$；然后从 $P(z)=A(e^{2\pi iz})/(2i e^{\pi iz})$ 推出 $P$ 的第二个准周期增量。

</div>

<div data-mb-exercise="ch61-ex02">

**61.2　sigma 函数的准周期乘子。** 已知 $\sigma=e^{\eta_1z^2/2}\vartheta/\vartheta_z(0,\tau)$，分别由 theta 函数的准周期关系验证 $\sigma(z+1)$ 与 $\sigma(z+\tau)$ 相对 $\sigma(z)$ 的乘子。利用 Legendre 关系将第二个乘子化为第 59.2 节中的形式。

</div>

<div data-mb-exercise="ch61-ex03">

**61.3　方格准周期的级数恒等式。** 对 $\tau=i$，结合第 59 章中 $\eta_1=\pi$ 与本章的 Fourier 公式，求正实数级数
$$
 \sum_{n\ge1}\frac{n e^{-2\pi n}}{1-e^{-2\pi n}}.
$$
无需借助数值求和。

</div>

<div data-mb-exercise="ch61-ex04">

**61.4　带内 Fourier 级数的余项估计。** 取 $\tau=it$，$t>0$；在 $|\operatorname{Im}z|\le t/2$ 上，利用不依赖 $z$ 的几何衰减序列估计 $\zeta$ 的 Fourier 级数余项，并说明 $\wp$ 的余项估计还需考虑的附加因子。

</div>

<div data-mb-exercise="ch61-ex05">

**61.5　三角退化的半周期值。** 取 $\tau=it$ 并令 $t\to\infty$。对沿实方向的半周期 $h_1=1/2$，求 $\wp_{\Lambda_\tau}(1/2)$ 与 $\zeta_{\Lambda_\tau}(1/2)$ 的极限。说明命题 61.5 为什么不能不加论证地直接用于随 $t$ 移动的半周期 $\tau/2$。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
