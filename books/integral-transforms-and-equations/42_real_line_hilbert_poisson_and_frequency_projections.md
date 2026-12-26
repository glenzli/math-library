# 第四十二章　Poisson 核的共轭核怎样在实直线上分离正负频率

第十八章在圆周上通过 Cauchy 核讨论正负 Fourier 模式的分解。本章回到实直线，这时 Fourier 频率从整数变成连续实数，奇异的 $1/x$ 核也需要明确的主值解释。从两个真正可计算的正规核出发，我们建立 $L^2$ Hilbert 变换的乘子表达、范数恒等式和正交频率投影，并区分平方范数收敛与逐点奇异积分收敛。这将为下一章的半平面 Cauchy 边界值提供统一工具。

## 42.1　两个从指数积分得到的核

采用 Fourier 归一化

$$
 \widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)dx,\quad
 f(x)=\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}\widehat f(\xi)d\xi,
 \quad
 \|f\|_2^2=\frac1{2\pi}\|\widehat f\|_2^2 ,
$$

其中先对 Schwartz 函数使用普通积分，随后按 Plancherel 扩展到 $L^2$。对 $a>0$，定义 Poisson 核及共轭 Poisson 核

$$
 P_a(x)=\frac{a}{\pi(a^2+x^2)},\qquad
 Q_a(x)=\frac{x}{\pi(a^2+x^2)} .
 \tag{42.1}
$$

前者偶、非负、积分一（换元 $x/a$ 后计算反正切），且属于 $L^1\cap L^2$。后者奇、属于 $L^2$ 却不属于 $L^1$，因为在无穷远的绝对值像 $1/(\pi|x|)$。但它们都有收敛的指数频率积分。对于 $a>0$，

$$
 \int_0^\infty e^{-a\xi}e^{ix\xi}d\xi
   =\frac1{a-ix}=\frac{a+ix}{a^2+x^2}.
$$

取实部和虚部，整理为

$$
 \begin{aligned}
 P_a(x)&=\frac1{2\pi}\int_{\mathbb R}
                    e^{ix\xi}e^{-a|\xi|}d\xi,\\
 Q_a(x)&=\frac1{2\pi}\int_{\mathbb R}
                  e^{ix\xi}(-i\operatorname{sgn}\xi)e^{-a|\xi|}d\xi.
 \end{aligned}
 \tag{42.2}
$$

两式积分均绝对收敛。特别第二式中正负频率的相反符号使最终结果为实奇函数。$\xi=0$ 这一单点可将 $\operatorname{sgn}0$ 定义为零，不改变积分与 $L^2$ 乘子。

## 42.2　正规核的卷积与 Fourier 乘子

对 $f\in L^2(\mathbb R)$，定义

$$
 \mathcal P_a f(x)=\int_{\mathbb R}P_a(x-y)f(y)dy,\quad
 \mathcal Q_a f(x)=\int_{\mathbb R}Q_a(x-y)f(y)dy.
 \tag{42.3}
$$

因 $P_a,Q_a$ 都在 $L^2$，逐个 $x$ 的积分由 Cauchy–Schwarz 绝对收敛。即使 $Q_a$ 不属于 $L^1$，也无碍在本节 $L^2$ 输入下的定义。

**命题 42.1（正规核的乘子）。** (42.3) 属于 $L^2$，且

$$
 \widehat{\mathcal P_a f}(\xi)=e^{-a|\xi|}\widehat f(\xi),
 \qquad
 \widehat{\mathcal Q_a f}(\xi)=
         -i\operatorname{sgn}(\xi)e^{-a|\xi|}\widehat f(\xi).
 \tag{42.4}
$$

**证明。** 当 $f$ 为 Schwartz 函数时，将 (42.2) 代入卷积积分，先交换 $y$ 和 $\xi$：被积绝对值由 $|f(y)|e^{-a|\xi|}$ 支配，积可积。于是 (42.3) 是相应 Fourier 乘积的逆变换，给出 (42.4)。两乘子模不超过一，因此 Plancherel 给 $\|\mathcal P_a f\|_2\le\|f\|_2$、$\|\mathcal Q_a f\|_2\le\|f\|_2$。

对任意 $L^2$ 输入取 Schwartz 近似 $f_j\to f$ 于 $L^2$。由乘子上界，其正规卷积在 $L^2$ 中收敛到 (42.4) 定义的乘子结果。另一方面，Cauchy–Schwarz 给所有 $x$ 的点态比较

$$
 |\mathcal Q_a(f_j-f)(x)|\le\|Q_a\|_2\|f_j-f\|_2
$$

且 $\mathcal P_a$ 同理。这说明近似卷积甚至一致趋于 (42.3) 的积分值；而 $L^2$ 收敛序列有几乎处处收敛子列，故两种结果几乎处处相同。证毕。

由第一式立即得到 Poisson 半群性质 $\mathcal P_a\mathcal P_b=\mathcal P_{a+b}$。它在 $L^2$ 上强收敛到恒等算子当 $a\downarrow0$，因为乘子逐点趋一，并由 Plancherel 和支配收敛得到范数极限。

## 42.3　Hilbert 变换的 \(L^2\) 定义

**定义 42.2（实直线的 Hilbert 变换）。** 对复值或实值 $f\in L^2$，定义 $Hf$ 为 $L^2$ Fourier 乘子

$$
 \widehat{Hf}(\xi)=-i\operatorname{sgn}(\xi)\widehat f(\xi).
 \tag{42.5}
$$

由 (42.4) 和 Plancherel，

$$
 \|\mathcal Q_a f-Hf\|_2^2
 =\frac1{2\pi}\int_{\mathbb R}
           |e^{-a|\xi|}-1|^2|\widehat f(\xi)|^2d\xi\longrightarrow0 .
 \tag{42.6}
$$

所以 Hilbert 变换是共轭 Poisson 正规核的 $L^2$ 极限。

**定理 42.3（反自伴等距算子）。** 在复 Hilbert 空间 $L^2(\mathbb R)$ 上，

$$
 \|Hf\|_2=\|f\|_2,\qquad H^*=-H,\qquad H^2=-I .
 \tag{42.7}
$$

若 $f$ 为实值，$Hf$ 亦为实值（几乎处处）。

**证明。** 乘子 $m(\xi)=-i\operatorname{sgn}\xi$ 在除零点外的所有频率模为一、平方为负一、共轭为 $-m$；在 $L^2$ 积分中零点可忽略。由 Plancherel 分别得到三条恒等式。若 $f$ 实值，$\widehat f(-\xi)=\overline{\widehat f(\xi)}$；且 $m(-\xi)=\overline{m(\xi)}$，所以乘积仍具有同样的共轭对称性，逆变换为实函数。证毕。

注意本空间中的非零常函数不属于 $L^2(\mathbb R)$，因此 $H^2=-I$ 不需要另行扣除常数项。圆周上的零 Fourier 模式具有非零测度的离散权重，故圆周变换通常要把常数模式单独处理；不能将两种情形的零频率规则混淆。

## 42.4　与奇异积分主值的严格联系（在 Schwartz 类上）

**定理 42.4（Schwartz 函数上的主值公式）。** 对 Schwartz 函数 $f$，

$$
 Hf(x)=\frac1\pi\operatorname{pv}\int_{\mathbb R}
                          \frac{f(x-y)}{y}dy
 =\frac1\pi\lim_{\epsilon\downarrow0}
              \int_{|y|>\epsilon}\frac{f(x-y)}{y}dy
 \quad\text{几乎处处}.
 \tag{42.8}
$$

主值积分本身对每个 $x$ 都存在。

**证明。** 由变量换元，$\mathcal Q_a f(x)=\pi^{-1}\int y f(x-y)/(a^2+y^2)\,dy$。先固定 $x$，将积分分为 $|y|<1$ 和 $|y|\ge1$。在近零区域，因核 $y/(a^2+y^2)$ 奇，在对称区间上的积分为零，可将 $f(x-y)$ 替换为 $f(x-y)-f(x)$，不改积分。由中值估计，对 $|y|<1$ 有 $|f(x-y)-f(x)|\le C_x|y|$，故被积绝对值满足

$$
 \left|\frac{y(f(x-y)-f(x))}{a^2+y^2}\right|
 \le C_x\frac{y^2}{a^2+y^2}\le C_x .
$$

当 $a\downarrow0$，逐点除零外趋为 $(f(x-y)-f(x))/y$，支配收敛给局部积分的极限。在远零区域，绝对值不超过 $|f(x-y)|/|y|$，对于固定 $x$ 可积，同样使用支配收敛。因此 $\mathcal Q_a f(x)$ 对每个 $x$ 趋于如下绝对收敛的表达：

$$
 \frac1\pi\left(\int_{|y|<1}\frac{f(x-y)-f(x)}y\,dy
        +\int_{|y|\ge1}\frac{f(x-y)}y\,dy\right).
$$

在主值定义中的 $\epsilon<|y|<1$ 也可减去 $f(x)$，因为 $1/y$ 的积分在该对称区域恰为零。因此同样的表达等于主值积分，主值存在。最后 (42.6) 给 $L^2$ 收敛，沿 $a\downarrow0$ 的序列可取几乎处处收敛子列，故点态主值与 $Hf$ 几乎处处相同。证毕。

这里没有声称一般 $L^2$ 输入的截断主值对几乎所有点收敛；那是另一个关于奇异积分最大算子的结果。本节需要的 $L^2$ 算子及 Schwartz 类主值一致性已全部独立建立。

## 42.5　正负频率的正交投影

在复 $L^2$ 上定义

$$
 \Pi_+=\frac{I+iH}{2},\qquad
 \Pi_-=\frac{I-iH}{2}.
 \tag{42.9}
$$

由 (42.5)，两者的 Fourier 乘子分别为 $\mathbf1_{(0,\infty)}$ 和 $\mathbf1_{(-\infty,0)}$（零点值无关）。因此它们是互补正交投影，具体有

$$
 \Pi_\pm^2=\Pi_\pm,\quad \Pi_\pm^*=\Pi_\pm,\quad
 \Pi_+\Pi_-=0,\quad \Pi_++\Pi_-=I,
 \quad
 \|f\|_2^2=\|\Pi_+f\|_2^2+\|\Pi_-f\|_2^2 .
$$

在实值输入时，由共轭频谱对称，$\Pi_- f=\overline{\Pi_+ f}$，两部分的范数平方相等。因此 $f+iHf=2\Pi_+f$ 具有仅正频率谱，其实际实部为 $f$、虚部为 $Hf$。这不是把实函数的一个 Fourier 值任意丢弃，而是由正交投影精确定义的复函数。

由 (42.4)、(42.9) 还得

$$
 \frac{\mathcal P_a+i\mathcal Q_a}{2}f
       =\mathcal P_a\Pi_+f .
 \tag{42.10}
$$

右边既去掉负频率，又用 $e^{-a|\xi|}$ 对其余频率做平滑，这正是下一章上半平面解析延拓的横线值。

## 习题

<div data-mb-exercise="ch42-ex01">

**42.1　Poisson 和共轭 Poisson 互相转换。** 利用 (42.2) 和 Hilbert 乘子证明 $HP_a=Q_a$、$HQ_a=-P_a$（在 $L^2$ 中）。

</div>

<div data-mb-exercise="ch42-ex02">

**42.2　核的二范数。** 对 $a>0$，用 (42.2) 与 Plancherel 求 $\|P_a\|_2^2,\|Q_a\|_2^2$。

</div>

<div data-mb-exercise="ch42-ex03">

**42.3　正频率的 Hilbert 作用。** 若 $\widehat f$ 支持于 $[1,2]$，求 $Hf,\Pi_+f,\Pi_-f$；说明 \(H^2f=-f\) 是否与 $f$ 可能为复值有关。

</div>

<div data-mb-exercise="ch42-ex04">

**42.4　Poisson 半群及共轭核复合。** 证明 $\mathcal Q_a\mathcal Q_b=-\mathcal P_{a+b}$、$\mathcal P_a\mathcal Q_b=\mathcal Q_{a+b}$。

</div>

<div data-mb-exercise="ch42-ex05">

**42.5　实函数的正频率能量。** 对任意非零实 $L^2$ 函数 $f$，计算 $\|\Pi_+f\|_2^2$ 与 $\|f+iHf\|_2^2$ 关于 $\|f\|_2^2$ 的比例。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
