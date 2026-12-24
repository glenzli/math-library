# 第六十一章　同一个椭圆函数怎样在格点和 Fourier 表示之间切换

Weierstrass 函数按二维格点求和或求积定义，具有清楚的极点结构。Jacobi theta 函数则通过单个整数指标的高斯级数构造，具有快速衰减的 Fourier 系数，因而在某些参数范围中更便于精确计算。前两节已经建立了它们各自的零点、准周期与解析性质。现在我们把这些性质联系起来，先通过一个具有同样零点和准周期乘子的无穷乘积恢复归一化的奇 theta 函数，再以对数导数将其和 Weierstrass zeta、$\wp$ 重新连接。最后在收敛的水平带内，推导椭圆函数的一维傅里叶展开，并明确为什么这类表示在接近格点极点的地方需要更谨慎地使用。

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

**证明。** 对任意紧集，$|e^{\pm2\pi iz}|$ 具有有限上界，因此两类乘积项与一的差以几何级数衰减。可用尾部对数正规收敛的方法知乘积整且不会在单因子零点以外产生新的零点。正弦项的零点是整数；其余每个因子的零点由 $e^{2\pi iz}=Q^{-n}$ 或 $e^{-2\pi iz}=Q^{-n}$ 决定，分别给整数加 $-n\tau$ 或 $n\tau$ 的点。因为 $\operatorname{Im}\tau>0$，这些零点类在不同的 $n$ 与不同符号之间不会重合，每个单因子零点均简单，故总零点恰为格且简单。

将 $z$ 平移一，两个指数函数不变而正弦变号，给第一条准周期。为证第二条，记 $u=e^{2\pi iz}$，并把正弦写成 $(u-1)/(2i e^{\pi iz})$。令
$$
 A(u)=(u-1)\prod_{n=1}^\infty(1-Q^n u)(1-Q^n/u),
 \qquad P(z)=\frac{A(u)}{2i e^{\pi iz}}.
$$
平移 $\tau$ 对应 $u\mapsto Qu$。重新编号两个几何收敛的乘积，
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
先在因子均不为零的点执行这些运算，再由整函数恒等式延拓。因为分母 $e^{\pi iz}$ 在平移 $\tau$ 时多出 $e^{\pi i\tau}$，得到第二条准周期。

**定理 61.2（奇 theta 的归一化 Jacobi 乘积）。** 在第六十章的奇 theta 记法下，
$$
 \frac{\vartheta(z,\tau)}{\vartheta_z(0,\tau)}
 =\frac{\sin(\pi z)}{\pi}
   \prod_{n=1}^\infty
    \frac{1-2Q^n\cos(2\pi z)+Q^{2n}}{(1-Q^n)^2}.
$$

**证明。** 由定理 60.3 与命题 61.1，$\vartheta$ 和 $P$ 有相同的简单零点格与两个准周期乘子。因而比函数 $\vartheta/P$ 可延拓为整函数，并且确实关于 $1,\tau$ 双周期，所以它是非零常数。比较在零点的导数，得到 $\vartheta/\vartheta_z(0,\tau)=P(z)/P'(0)$。直接由正弦项的导数和乘积在零点的值读出
$$
 P'(0)=\pi\prod_{n\ge1}(1-Q^n)^2\ne0.
$$
将 $P$ 的乘积内两因子相乘并代入比例恒等式，即得归一化乘积公式。

这里证明的是除以 $\vartheta_z(0,\tau)$ 的精确归一化版本，并没有独立计算这个导数的绝对乘积表达。这个层次已足够用于对数导数以及 sigma 的标准化公式；若需要完整 Jacobi 三重积中的常数因子，还需额外核对 Fourier 系数或无穷乘积恒等式。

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

**证明。** 先看 $\zeta(z)-h(z)-\eta_1 z$。因为前两项在每个格点的主部相消，这个差为整函数。平移一时净增量为 $\eta_1-0-\eta_1=0$；平移 $\tau$ 时净增量为 $\eta_2+2\pi i-\eta_1\tau=0$，使用了 Legendre 关系。因而这个差是整的双周期函数，只能为常数。此外 $\zeta$ 与 $h$ 均奇（奇 theta 的导数是偶函数），$\eta_1z$ 也奇，因此该常数为零，得到第一式。求导并用 $\zeta'=-\wp$ 即得第二式。

最后令
$$
 F(z)=e^{\eta_1z^2/2}\frac{\vartheta(z,\tau)}{\vartheta_z(0,\tau)}.
$$
它与 $\sigma$ 具有相同的简单零点，并满足 $F'/F=\eta_1z+h(z)=\zeta(z)=\sigma'/\sigma$。于是在非零点处二者比值导数为零；该比在零点均可去除奇点，延拓为非零常函数。又由 $F'(0)=\sigma'(0)=1$，这个常数为一，故所需公式成立。

因此 sigma 函数既可通过二维格点的正规乘积定义，也可用一维高斯 Fourier 级数乘一个非周期指数因子表示。两种表示的等价性不是偶然凑出的恒等式，而是由同一零点格、准周期增量及原点的归一化固定的。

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

**证明。** 在指定的开水平带内，每个 $Q^n e^{\pm2\pi iz}$ 的模均小于一。更确切地，在其任意较窄的闭带 $|\operatorname{Im}z|\le B<\operatorname{Im}\tau$，模长被 $e^{-2\pi(n\,\operatorname{Im}\tau-B)}$ 控制；这保证以下两个几何双重级数各自在闭带上一致绝对收敛。展开两个乘积分式并相减相加，得到
$$
 \begin{aligned}
 h(z)-\pi\cot(\pi z)
 &=2\pi i\sum_{n,m\ge1}Q^{nm}
         (e^{-2\pi im z}-e^{2\pi im z})\\
 &=4\pi\sum_{m\ge1}\left(\sum_{n\ge1}Q^{nm}\right)\sin(2\pi mz)\\
 &=4\pi\sum_{m\ge1}\frac{Q^m}{1-Q^m}\sin(2\pi mz).
 \end{aligned}
$$
因此第一式从定理 61.3 的 $\zeta=\eta_1z+h(z)$ 得到。逐项微分级数仍在较窄闭带绝对一致收敛，因为多项式因子 $n$ 不影响指数衰减，所以求负导数便给 $\wp$ 的第二式。

最后由第五十九章的定义，$\zeta(z)$ 在原点的 Laurent 展开为 $z^{-1}+O(z^3)$，没有 $z$ 次项。另一方面
$$
 \pi\cot(\pi z)=z^{-1}-\frac{\pi^2}3 z+O(z^3).
$$
带内正弦级数的 $z$ 次项为 $8\pi^2\sum_{n\ge1} nQ^n/(1-Q^n)$。要求第一式中 $z$ 的系数为零，恰得 $\eta_1$ 的级数公式。

第一条和第二条 Fourier 表示并不声明在水平带的边界及外部绝对收敛。特别靠近格点时，显式余切或余割平方项本身包含奇性。可在其周期或准周期关系中适当平移参数，将计算点移回使用的带内，而不是在超出收敛范围的参数上直接求和。

## 61.4 当虚周期变大：从二维格退化到三角函数

取一族归一格 $\Lambda_{\tau}$，令 $\operatorname{Im}\tau\to\infty$（其实部允许同时变化）。此时 $|Q|\to0$，上一节的表达立即说明部分特殊函数向单周期的三角模型退化。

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

可以从这里理解为什么第一个方向的周期留下来，而另一个方向的格点逐渐远离：极点仍按第一周期分布在整数点，函数退化为周期三角函数加上原来准周期结构留下的线性或常数修正。

参考：NIST [DLMF 第 20.5 节](https://dlmf.nist.gov/20.5) 的 theta 乘积与[第 23.6 节](https://dlmf.nist.gov/23.6) 的 Weierstrass–theta 关系。本章的角变量为 $\pi z$ 的归一化版本，格基元采用 $1,\tau$，计算时要相应区分导数尺度。

## 习题

<div data-mb-exercise="ch61-ex01">

**61.1　乘积变换的一个移位。** 设 $A(u)=(u-1)\prod_{n\ge1}(1-Q^nu)(1-Q^n/u)$，利用重排直接证明 $A(Qu)=-A(u)/u$；然后从 $P(z)=A(e^{2\pi iz})/(2i e^{\pi iz})$ 推出 $P$ 的第二个准周期增量。

</div>

<div data-mb-exercise="ch61-ex02">

**61.2　为何 sigma 需要指数因子。** 已知 $\sigma=e^{\eta_1z^2/2}\vartheta/\vartheta_z(0,\tau)$，分别用 theta 的准周期检查 $\sigma(z+1)$ 与 $\sigma(z+\tau)$ 相对 $\sigma(z)$ 的乘子。利用 Legendre 关系把第二个乘子写成第 59.2 节所要求的形式。

</div>

<div data-mb-exercise="ch61-ex03">

**61.3　方格准周期的级数恒等式。** 对 $\tau=i$，结合第 59 章中 $\eta_1=\pi$ 与本章的 Fourier 公式，求正实数级数
$$
 \sum_{n\ge1}\frac{n e^{-2\pi n}}{1-e^{-2\pi n}}.
$$
无需借助数值求和。

</div>

<div data-mb-exercise="ch61-ex04">

**61.4　带内级数需要怎样的收敛参数。** 取 $\tau=it$，$t>0$；若只在 $|\operatorname{Im}z|\le t/2$ 上估计正弦与余弦项，用一个不含 $z$ 的几何衰减序列控制 $\zeta$ Fourier 尾和。说明相应的 $\wp$ 尾和还需额外的哪个因子。

</div>

<div data-mb-exercise="ch61-ex05">

**61.5　三角退化的半周期值。** 取 $\tau=it$ 并令 $t\to\infty$。对沿实方向的半周期 $h_1=1/2$，求 $\wp_{\Lambda_\tau}(1/2)$ 与 $\zeta_{\Lambda_\tau}(1/2)$ 的极限。说明命题 61.5 为什么不能不加论证地直接用于随 $t$ 移动的半周期 $\tau/2$。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
