# 第四十三章　上半平面解析函数的平方可积边界：Cauchy 跳跃关系与 Hardy 空间的完整频率刻画

上一章证明了 Hilbert 变换分离正负频率的 $L^2$ 乘子结构。现在用实直线的 Cauchy 积分将这两个频率投影解释为上下半平面的解析值，并证明边界跳跃关系。在此基础上，还将证明完整的反向结论：若一个上半平面解析函数在所有水平线上的二范数一致有界，则它必来自某个仅具有正频率的 $L^2$ 边界函数。正向构造和反向表征都从 Fourier 变换与 Cauchy–Riemann 方程建立。

## 43.1　实直线上的 Cauchy 积分

对 $f\in L^2(\mathbb R;\mathbb C)$ 和 $z\in\mathbb C\setminus\mathbb R$，定义

$$
 \mathcal C f(z)=\frac1{2\pi i}\int_{\mathbb R}
                               \frac{f(t)}{t-z}\,dt .
 \tag{43.1}
$$

若 $z=x+iy$ 且 $y\ne0$，则

$$
 \int_{\mathbb R}|t-z|^{-2}dt
   =\int_{\mathbb R}\frac{dt}{(t-x)^2+y^2}=\frac\pi{|y|}.
$$

所以 (43.1) 由 Cauchy–Schwarz 绝对收敛，并满足
$|\mathcal C f(z)|\le\|f\|_2/(2\sqrt{\pi|y|})$。它在每个半平面上解析：在该半平面内取任意紧小邻域，距离实轴有正下界；当 $t$ 有界时分母均不为零，当 $|t|$ 足够大时 $|t-z|\ge|t|/2$。因此核及其关于 $z$ 的导数 $1/(t-z)^2$ 的绝对值可分别用统一的平方可积函数支配；乘 $|f(t)|$ 后可积。对差商在积分号内应用支配收敛，得到复导数并证明解析性。

## 43.2　上下半平面的横线值与跳跃

对 $a>0$，直接把 (43.1) 的分母乘共轭并整理，得到

$$
 \begin{aligned}
 \mathcal C f(x+ia)
    &=\tfrac12\bigl(\mathcal P_a f(x)+i\mathcal Q_a f(x)\bigr)
      =\mathcal P_a\Pi_+f(x),\\
 \mathcal C f(x-ia)
    &=\tfrac12\bigl(-\mathcal P_a f(x)+i\mathcal Q_a f(x)\bigr)
      =-\mathcal P_a\Pi_-f(x).
 \end{aligned}
 \tag{43.2}
$$

符号可直接核对：令 $r=x-t$，则 $1/(t-x-ia)=(-r+ia)/(r^2+a^2)$，乘 $1/(2\pi i)$ 得 $(a+ir)/(2\pi(r^2+a^2))$；下半平面同理得到 $(-a+ir)/(2\pi(r^2+a^2))$。最后的算子等式来自上一章的两个频率投影，先理解为 $L^2$ 相等；对于正规核积分的连续代表亦成立。

**定理 43.1（实轴的 \(L^2\) Cauchy 跳跃）。** 对任意 $f\in L^2$，有

$$
 \begin{aligned}
 \mathcal C_+ f&:=\lim_{a\downarrow0}\mathcal C f(\,\cdot+ia)
      =\Pi_+f=\tfrac12(f+iHf),\\
 \mathcal C_- f&:=\lim_{a\downarrow0}\mathcal C f(\,\cdot-ia)
      =-\Pi_-f=\tfrac12(-f+iHf),
 \end{aligned}
 \tag{43.3}
$$

两个极限均为 $L^2$ 范数意义，且

$$
 \mathcal C_+f-\mathcal C_-f=f.
 \tag{43.4}
$$

**证明。** 由 (43.2) 和上一章 Poisson 半群趋向恒等的 $L^2$ 强收敛，直接得到对两个投影的极限；再用 $\Pi_++\Pi_-=I$ 得跳跃关系。证毕。

这里的跳跃是从上半平面边界值减下半平面边界值。两个极限的平均为 $iHf/2$。对 Schwartz 函数可用 (42.8) 将它解释为奇异核主值，但对一般 $L^2$ 函数本章只使用明确的范数意义边界值，不宣称已证明所有非切向逐点极限。

## 43.3　半平面 Hardy 空间的正向构造

定义

$$
 L^2_+=\{g\in L^2(\mathbb R):
                 \widehat g(\xi)=0\text{ 于 }\xi<0\text{ 几乎处处}\}.
$$

如上一章所证，$\Pi_+$ 的像正是 $L^2_+$。定义上半平面的 Hardy 空间 $\mathcal H^2(\mathbb C_+)$ 为满足

$$
 F\text{ 在 }\mathbb C_+\text{ 解析},\qquad
 \|F\|_{\mathcal H^2}
   :=\sup_{a>0}\|F(\,\cdot+ia)\|_{L^2(\mathbb R)}<\infty
 \tag{43.5}
$$

的全部函数。范数不含额外的常数因子，因为我们使用了水平线对实坐标 Lebesgue 测度的二范数。

若 $g\in L^2_+$，定义

$$
 F_g(x+ia)=\frac1{2\pi}\int_0^\infty
                        e^{ix\xi-a\xi}\widehat g(\xi)d\xi .
 \tag{43.6}
$$

固定 $a>0$，由 Cauchy–Schwarz 和 $e^{-a\xi}$ 平方可积，该积分绝对收敛。在上半平面的任意紧小邻域，$(1+\xi)e^{-a_0\xi}|\widehat g(\xi)|$ 对某个 $a_0>0$ 可积，故可对 $z=x+ia$ 逐项求复导数，验证 $F_g$ 解析。对固定 $a$，Fourier 变换给

$$
 \|F_g(\,\cdot+ia)\|_2^2
      =\frac1{2\pi}\int_0^\infty e^{-2a\xi}|\widehat g(\xi)|^2d\xi
      \le\|g\|_2^2.
$$

而当 $a\downarrow0$，由支配收敛等号趋向成立，横线函数 $F_g(\cdot+ia)$ 也于 $L^2$ 趋向 $g$。因此

$$
 F_g\in\mathcal H^2(\mathbb C_+),\qquad
 \|F_g\|_{\mathcal H^2}=\|g\|_2.
 \tag{43.7}
$$

这就是从正频率二范数边界到半平面解析函数的正向构造，且为等距映射。

## 43.4　反向表征：解析性迫使负频率消失

**定理 43.2（半平面 Hardy–Fourier 表征）。** 若 $F\in\mathcal H^2(\mathbb C_+)$，则存在唯一 $g\in L^2_+$ 使 $F=F_g$（如 (43.6)），并满足 (43.7) 及 $L^2$ 边界收敛。因此 $L^2_+$ 与 $\mathcal H^2(\mathbb C_+)$ 等距对应。

**证明。** 令 $F_a(x)=F(x+ia)$，设 $M=\sup_{a>0}\|F_a\|_2$。首先 $a\mapsto F_a$ 在 $L^2$ 弱拓扑下连续：对紧支持连续测试函数，$F$ 在相应内部紧集上一致连续，故积分随 $a$ 连续；再由这些测试函数在 $L^2$ 的稠密性和统一范数界推广到任意 $L^2$ 测试。经 Fourier 变换后同样有 $\widehat F_a$ 的弱连续性。

解析性给 Cauchy–Riemann 等式 $\partial_a F_a=i\partial_x F_a$。取 $x$ 方向 Fourier 变换，得到分布意义的方程

$$
 \partial_a\widehat F_a(\xi)=-\xi\widehat F_a(\xi).
 \tag{43.8}
$$

这里可以严格按测试函数解释：在 $a$ 的任意紧内部区间，各横线函数的 $L^2$ 范数统一有界，因而 $F$ 对 $x$ 方向 Schwartz 测试、$a$ 方向紧支持光滑测试给出分布；由经典 Cauchy–Riemann 等式先对紧支持 $x$ 测试作分部积分，再用光滑截断逼近 Schwartz 测试，截断误差由统一 $L^2$ 界与测试函数（及其导数）的平方可积性趋零。这允许对分布使用 Fourier 微分规则，得到 (43.8)。

固定任意紧支持光滑频率测试 $\psi(\xi)$，把 (43.8) 乘试验函数 $e^{a\xi}\psi(\xi)$。其频率支持紧，故乘法在 $a$ 的任意紧内部区间合法；乘积法则给

$$
 \frac{d}{da}\int_{\mathbb R}
                 \widehat F_a(\xi)e^{a\xi}\psi(\xi)d\xi=0
$$

为分布等式。括号内函数连续（由前述弱连续性和测试函数在 $L^2$ 中连续依赖 $a$），所以导数为零意味着它对所有 $a>0$ 为常数。固定 $a_0>0$，因任意紧支持频率测试均成立，得

$$
 \widehat F_a(\xi)=e^{-(a-a_0)\xi}\widehat F_{a_0}(\xi)
 \quad\text{几乎处处（对每个固定 }a>0\text{）}.
 \tag{43.9}
$$

等式先在紧频带上以分布成立；两侧在各紧带内局部平方可积，因而也在几乎处处意义成立，取可数个紧带即可得到全轴结论。

对 $\xi\in[-R,-\delta]$（$R>\delta>0$），当 $a\to+\infty$，(43.9) 给

$$
 \int_{-R}^{-\delta}|\widehat F_a|^2d\xi
 \ge e^{2(a-a_0)\delta}
               \int_{-R}^{-\delta}|\widehat F_{a_0}|^2d\xi.
$$

左侧始终不超过 $2\pi M^2$，故后一个积分只能为零。令紧频带穷尽负半轴，得到 $\widehat F_{a_0}=0$ 于负频率。

在正半轴定义 $G(\xi)=e^{a_0\xi}\widehat F_{a_0}(\xi)$，在负半轴取零。由 (43.9) 对每个 $a>0$ 有 $\widehat F_a=e^{-a\xi}G(\xi)$ 于正半轴。令 $a\downarrow0$ 沿递减序列，由非负单调收敛，

$$
 \int_0^\infty|G|^2
     =\lim_{a\downarrow0}\int_0^\infty e^{-2a\xi}|G|^2
     \le2\pi M^2 .
$$

所以 $G\in L^2$，由 Plancherel 存在唯一 $g$ 使 $\widehat g=G$，且 $g\in L^2_+$。由 (43.9)，对于每个 $a$，$F_a$ 与 (43.6) 的相应横线函数在 $L^2$ 中相同；两者沿实坐标都是连续函数，因此逐点相同。故 $F=F_g$ 在整个半平面成立。其边界收敛与范数恒等由第43.3节；唯一性也由 $L^2$ 边界极限唯一得到。证毕。

该反向证明中最关键的是统一横线 $L^2$ 界：单独知道每条水平线各自平方可积并不排除负频率模式；它们在高度 $a$ 增大时指数增长，正是统一界排除了它们。

## 43.5　Cauchy 延拓、解析边界与实部

由 (43.2)，任意 $f\in L^2$ 的上半平面 Cauchy 延拓为正频率边界 $g=\Pi_+f$ 的解析扩展 $F_g$。从而

$$
 \|\mathcal C f|_{\mathbb C_+}\|_{\mathcal H^2}
 =\|\Pi_+f\|_2\le\|f\|_2 .
$$

类似地，定义下半平面 Hardy 空间（对 $F(\cdot-ia)$ 取 $a>0$ 的统一二范数），由变量反射或将上一节的频率增长方向反过来，得到恰好是负频率边界函数的解析延拓。对上下半平面 Cauchy 积分分别取 (43.3) 的边界极限，正负部分按跳跃关系恢复原来任意 $L^2$ 数据。

特别地对实 $f\in L^2$，$g=f+iHf$ 仅正频率，由上一章结论是 $2\Pi_+f$。其解析延拓的横线函数为 $\mathcal P_a f+i\mathcal Q_a f$，实部与虚部分别为 Poisson 及共轭 Poisson 积分。它提供了 Hilbert 变换作为实边界函数之共轭边界的精确解释：没有额外常数自由度，因为非零常数不属于实直线的 $L^2$。如果已经给出一个具有统一横线 $L^2$ 界的解析函数，它边界的实部与虚部也由这一正频率限制联系起来，而不是任意两个互不相关的实函数。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1　实输入的上下边界能量。** 对非零实 $f\in L^2$，计算 $\|\mathcal C_+f\|_2^2$、$\|\mathcal C_-f\|_2^2$ 及 $\|\mathcal C_+f-\mathcal C_-f\|_2^2$。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2　一个显式正频率解析函数。** 对 $z=x+ia$、$a>0$，令 $F(z)=1/(z+i)$。求 $\|F(\cdot+ia)\|_2^2$、$\mathcal H^2$ 范数平方及其边界函数。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3　一个有横线有限范数但无统一界的例子。** 取非零 $\widehat g=\mathbf1_{[-2,-1]}$，定义 $F(x+ia)=(2\pi)^{-1}\int_{-2}^{-1}e^{ix\xi-a\xi}d\xi$。证明 $F$ 解析且各横线 $L^2$，但不属于 (43.5) 的 Hardy 空间。

</div>

<div data-mb-exercise="ch43-ex04">

**43.4　正频率有限带的边界逼近。** 设 $g\in L^2_+$ 的 Fourier 谱支持于 $[0,R]$，用 $|1-e^{-t}|\le t$ 给出 $\|F_g(\cdot+ia)-g\|_2$ 关于 $a,R,\|g\|_2$ 的明确上界。

</div>

<div data-mb-exercise="ch43-ex05">

**43.5　实轴数据的唯一解析边界。** 若 $F$、$G$ 均在上半平面的 $\mathcal H^2$ 中，且其 $L^2$ 边界的实部相同，证明 $F=G$。（提示：正频率与实函数的共轭对称性。）

</div>

[查看本章题解](SOLUTIONS.md#第四十三章)
