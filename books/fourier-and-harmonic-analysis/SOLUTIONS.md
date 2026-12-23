# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由二倍角公式，
$$
\cos^2 x=\frac{1+\cos 2x}{2},\qquad 2\sin x\cos x=\sin 2x.
$$
因此
$$
f(x)=\frac52+\sin x+\frac12\cos 2x+\sin 2x.
$$
由命题 1.7，$a_0(f)=5$，$a_2(f)=1/2$，$b_1(f)=b_2(f)=1$；其余正频率系数均为零。由定义 1.6，$S_1 f=5/2+\sin x$。余差只含第二频率的两项，由命题 1.4，它们正交，平方范数都按其系数的平方乘 $1/2$ 计算。因此
$$
E_1(f)=\left\|\frac12\cos 2x+\sin 2x\right\|_2^2
=\frac12\left(\frac14+1\right)=\frac58.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** $r_t$ 在一周期内有界且分段常值，属于 $\mathcal R$。它是偶函数，由定义 1.6，有 $b_n(r_t)=0$（$n\ge1$）。在 $0<t<\pi$ 时，只有 $[-t,t]$ 对余弦积分有贡献，故
$$
a_0(r_t)=\frac{2t}{\pi},\qquad
a_n(r_t)=\frac2\pi\int_0^t\cos nx\,dx
=\frac{2\sin(nt)}{\pi n}\quad(n\ge1).
$$
这两式在两个端点情形也成立：$t=0$ 时，函数仅在每周期的一个点为 $1$，积分均为零；$t=\pi$ 时，函数恒为 $1$，只有 $a_0=2$ 非零。

由命题 1.8 在 $N=0$ 的情形，最佳常数为 $t/\pi$。又因 $r_t^2=r_t$，有 $\|r_t\|_2^2=t/\pi$，所以式（1-1）给出的最小平均平方误差为
$$
E_0(r_t)=\frac t\pi\left(1-\frac t\pi\right).
$$
在 $t=0$ 和 $t=\pi$ 时，最佳常数分别为 $0$ 和 $1$，误差均为零。

现在设 $0<t<\pi$，记 $d=\sup_{x\in[-\pi,\pi]}|r_t(x)-p(x)|$。在 $t$ 的左侧充分靠近 $t$ 时，$r_t=1$；从右侧靠近时，$r_t=0$。由于 $p$ 连续，分别取单侧极限得 $|1-p(t)|\le d$ 和 $|p(t)|\le d$。两式相加给出 $1\le2d$。这个下界与 $p$ 的频率上限无关。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由定义 1.6 和命题 1.7，$S_N f$ 与 $f$ 有相同的常数系数和频率 $1$ 到 $N$ 的系数。由于 $M\le N$，对两者取第 $M$ 个部分和，保留的是同一批系数，故 $S_M(S_N f)=S_M f$。

再把 $p=S_M f\in\mathcal T_N$ 代入命题 1.8 的误差恒等式，得
$$
E_M(f)=E_N(f)+\|S_N f-S_M f\|_2^2.
$$
由定义 1.6，两个部分和相减后只留下频率 $M+1$ 到 $N$ 的项。命题 1.4 给出
$$
\|S_N f-S_M f\|_2^2
=\frac12\sum_{n=M+1}^N\bigl(a_n(f)^2+b_n(f)^2\bigr).
$$
因此严格下降的充要条件是：存在整数 $n$ 满足 $M<n\le N$，且 $a_n(f),b_n(f)$ 至少一个非零。若 $M=N$，空和为零，当然不会严格下降。对任意给定的 $M<N$，取 $f(x)=\cos((N+1)x)$，则由命题 1.7，两个部分和都为零；由命题 1.4，两个误差都为 $1/2$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 先说明积分区间的问题。对于连续的 $2\pi$ 周期函数 $H$，在任意一个长度为 $2\pi$ 的区间上积分，结果都与在 $[-\pi,\pi]$ 上积分相同。事实上，先把区间平移整数个周期，使它写成 $[-\pi+r,\pi+r]$，其中 $0\le r<2\pi$。第一次平移不改变积分，因为平移后的被积函数取值相同。再在 $\pi$ 处分开，利用周期性，
$$
\int_{-\pi+r}^{\pi+r} H(u)\,du
=\int_{-\pi+r}^{\pi} H(u)\,du+\int_{-\pi}^{-\pi+r}H(u)\,du
=\int_{-\pi}^{\pi}H(u)\,du.
$$

在定义 1.6 的各个积分中作换元 $u=x-\theta$。区间变为 $[-\pi-\theta,\pi-\theta]$。被积函数是 $f(u)$ 或它与 $\cos(n(u+\theta))$、$\sin(n(u+\theta))$ 的乘积；因为 $n$ 是整数，这些函数都是连续的 $2\pi$ 周期函数，所以可以按上面的等式把区间移回 $[-\pi,\pi]$。对三角函数使用加法公式，得到
$$
\begin{aligned}
a_0(g)&=a_0(f),\\
a_n(g)&=a_n(f)\cos n\theta-b_n(f)\sin n\theta,\\
b_n(g)&=a_n(f)\sin n\theta+b_n(f)\cos n\theta
\qquad(n\ge1).
\end{aligned}
$$
把后两式代入 $a_n(g)\cos nx+b_n(g)\sin nx$，余弦和正弦的差角公式将其化为
$$
a_n(f)\cos(n(x-\theta))+b_n(f)\sin(n(x-\theta)).
$$
常数项不变，故由定义 1.6，对所有 $N\ge0$ 都有 $(S_N g)(x)=(S_N f)(x-\theta)$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** $h_m$ 在两端都为零，故周期延拓连续。函数只在 $|x|<1/m$ 时非零。按定义 1.1 计算，
$$
\|h_m\|_2^2=\frac1\pi\int_0^{1/m}(1-mx)^2\,dx
=\frac{1}{3\pi m}.
$$
因为零函数属于 $\mathcal T_N$，命题 1.8 的最小性给出
$$
0\le\|h_m-S_N h_m\|_2^2\le\|h_m\|_2^2.
$$
所以平方误差和它的平方根都趋于零。

另一方面，$\int_{-\pi}^{\pi}h_m(x)\,dx=2\int_0^{1/m}(1-mx)\,dx=1/m$。由 $h_m\ge0$ 和定义 1.6，对每个 $n\ge0$ 都有 $|a_n(h_m)|\le 1/(\pi m)$。在 $0$ 处正弦项全为零，因而
$$
|(S_N h_m)(0)|\le\frac{N+1/2}{\pi m}\longrightarrow0
$$
（这里 $N$ 固定）。由于 $h_m(0)=1$，该点的绝对误差趋于 $1$。这个例子改变的是目标函数 $h_m$，不是让同一个函数的部分和阶数趋于无穷；它说明即使目标函数连续，平均平方误差很小，也不能单凭这一点断定谷底或峰顶附近的某个点拟合得好。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1。** 由定义 2.1 和第一节的整周期正交式，对任意整数 $m,k$，
$$
\widehat{f_m}(k)=\int_{-\pi}^{\pi}e^{i(m-k)t}\,dm(t)
=\begin{cases}1,&k=m,\\0,&k\ne m.\end{cases}
$$
如果 $n<|m|$，命题 2.6 的频率公式中没有 $k=m$，所以 $\sigma_n f_m=0$。如果 $n\ge |m|$，唯一可能非零的项就是 $k=m$，因此
$$
\sigma_n f_m(x)=\left(1-\frac{|m|}{n+1}\right)e^{imx}.
$$
因为 $|e^{imx}|=1$，所求的上确界为
$$
\begin{cases}
1,&n<|m|,\\[2pt]
|m|/(n+1),&n\ge |m|.
\end{cases}
$$
当 $m=0$ 时，$f_0$ 恒为 $1$，每个平均也恒为 $1$，误差为零。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2。** 可积周期函数有界，故题中的上确界有限。由命题 2.6 的卷积表示、非负性和归一化，对任意 $x$，
$$
\begin{aligned}
|\sigma_n f(x)-\sigma_n g(x)|
&\le\int_{-\pi}^{\pi}|f(x-t)-g(x-t)|F_n(t)\,dm(t)\\
&\le \|f-g\|_\infty\int_{-\pi}^{\pi}F_n(t)\,dm(t)
=\|f-g\|_\infty.
\end{aligned}
$$
对 $x$ 取上确界即得第一个结论。若 $a\le f\le b$，则逐点有 $aF_n(t)\le f(x-t)F_n(t)\le bF_n(t)$，积分后用同一个归一化式，得到 $a\le\sigma_n f(x)\le b$。

原部分和没有这种保持取值范围的性质。取 $f(x)=(1-\cos x)^2/4$，由于 $0\le1-\cos x\le2$，它是取值在 $[0,1]$ 内的连续周期函数。展开为
$$
f(x)=\frac38-\frac12\cos x+\frac18\cos(2x).
$$
第一节的整周期正交式表明，这个有限三角和的系数正是其 Fourier 系数；按定义 2.1，$S_1$ 保留常数项和频率为 $1$ 的余弦项，删掉频率为 $2$ 的项。因此 $S_1 f(0)=3/8-1/2=-1/8<0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3。** 令 $\lambda=n+\tfrac12$，并在 $[\delta,\pi]$ 上令 $g(t)=1/\sin(t/2)$。由命题 2.3 的偶性和正弦商公式，
$$
\int_{\delta\le |t|\le\pi}D_n(t)\,dm(t)
=\frac1\pi\int_\delta^\pi g(t)\sin(\lambda t)\,dt .
$$
分部积分给出
$$
\int_\delta^\pi g(t)\sin(\lambda t)\,dt
=\left[-\frac{g(t)\cos(\lambda t)}{\lambda}\right]_\delta^\pi
+\frac1{\lambda}\int_\delta^\pi g'(t)\cos(\lambda t)\,dt.
$$
由于 $g'(t)=-\cos(t/2)/(2\sin^2(t/2))\le0$，有 $\int_\delta^\pi |g'(t)|\,dt=g(\delta)-g(\pi)$。所以右端的绝对值至多是
$$
\frac{g(\delta)+g(\pi)+g(\delta)-g(\pi)}{\lambda}
=\frac{2}{\lambda\sin(\delta/2)}.
$$
乘以 $1/\pi$ 就得到所求的界。这里先积分再取绝对值，积分中正、负部分可以抵消；反例 2.4 是先对 $D_n(t)$ 逐点取绝对值再积分，不存在这种抵消。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4。** 由命题 2.6，$F_n$ 为偶函数且整周期积分为 $1$，所以 $\int_0^\pi F_n(t)\,dm(t)=1/2$。把卷积积分中的负半区间反射到正半区间，并用这个半区间积分式，得到
$$
\sigma_n f(x_0)-\frac{L_-+L_+}{2}
=\int_0^\pi \bigl(f(x_0-t)-L_-+f(x_0+t)-L_+\bigr)F_n(t)\,dm(t).
$$
给定 $\varepsilon>0$，由两个单侧极限，可取 $0<\delta<\pi$，使 $0<t<\delta$ 时括号内的两个差各自小于 $\varepsilon/2$（指绝对值）。因此这段积分的绝对值至多为 $\varepsilon/2$。$t=0$ 的取值不影响积分。

令 $M=\sup_{x\in\mathbb R}|f(x)|$，它有限，且 $|L_-|,|L_+|\le M$。在余下的 $[\delta,\pi]$ 上，括号的绝对值至多为 $4M$，而命题 2.6 的尾界把这段积分的绝对值控制在 $4M/((n+1)\sin^2(\delta/2))$ 以内。对充分大的 $n$，后一项小于 $\varepsilon/2$。于是误差趋于零，且极限不依赖于 $f(x_0)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5。** 题设的不等式保证 $f$ 连续。由命题 2.6 的卷积表示、归一化、非负性和偶性，
$$
|\sigma_n f(x)-f(x)|
\le L\int_{-\pi}^{\pi}|t|F_n(t)\,dm(t)
=\frac L\pi\int_0^\pi tF_n(t)\,dt.
$$
记 $A=n+1$。命题 2.6 的平方公式和三角不等式给出 $F_n(t)\le A$。在 $0<t\le\pi$ 上，$\sin(t/2)\ge t/\pi$：这是因为正弦在 $[0,\pi/2]$ 上是凹函数，图像不低于连接两端点的弦。再用命题 2.6 证明中的正弦商公式，得到 $F_n(t)\le\pi^2/(At^2)$。

在 $t=\pi/A$ 处拆开积分，近处用第一个界，远处用第二个界，于是
$$
\begin{aligned}
|\sigma_n f(x)-f(x)|
&\le \frac L\pi\left(
\int_0^{\pi/A}At\,dt+\int_{\pi/A}^\pi\frac{\pi^2}{At}\,dt
\right)\\
&=\frac L\pi\left(\frac{\pi^2}{2A}+\frac{\pi^2}{A}\log A\right)
=\frac{\pi L}{n+1}\left(\frac12+\log(n+1)\right).
\end{aligned}
$$
$n=0$ 时分点就是 $\pi$，第二段积分为零，公式仍成立。右端不依赖于 $x$，取上确界即得结论。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 用复指数写成
$$
f=e_0-ie_1+ie_{-1}-\frac32e_2-\frac32e_{-2}.
$$
由第 3.1 节的正交式和定义 3.2，这些就是相应频率的 Fourier 系数。命题 3.3 说明，最佳逼近是保留相应频率的部分和。因此三个空间中的最佳逼近依次是
$$
S_0 f=1,\qquad S_1 f=1+2\sin x,\qquad S_2 f=f.
$$
各自的平均平方误差等于被去掉的系数的模平方之和。对 $N=0$，误差为 $2\cdot1+2\cdot(3/2)^2=13/2$；对 $N=1$，误差为 $2\cdot(3/2)^2=9/2$；对 $N=2$，误差为 $0$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 命题 3.4 对连续周期函数给出
$$
\|f-S_N f\|_2^2=\|f\|_2^2-\sum_{|n|\le N}|\widehat f(n)|^2.
$$
由定理 3.7，右端的 $\|f\|_2^2$ 等于全部系数的平方和。减去有限和，留下的就是 $\sum_{|n|>N}|\widehat f(n)|^2$。

若这部分系数全为零，则 $\|f-S_N f\|_2=0$。差 $f-S_N f$ 连续，由第 3.1 节的零长度判别，它恒为零。去掉连续性后，逐点结论不成立。反例 3.9 的 $h$ 的全部系数都为零，因而对任意 $N$ 都满足题设中的系数条件，但 $h(0)=1$，而 $S_Nh(0)=0$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 写 $P=\sum_{|n|\le N}c_ne_n$。因为每个 $e_n(0)=1$，有限和的 Cauchy–Schwarz 不等式与命题 3.3 证明中的正交计算给出
$$
|P(0)|^2=\left|\sum_{|n|\le N}c_n\right|^2
\le(2N+1)\sum_{|n|\le N}|c_n|^2
=(2N+1)\|P\|_2^2.
$$
取
$$
Q_N(x)=\frac1{2N+1}\sum_{|n|\le N}e_n(x).
$$
它在 $0$ 处取值 $1$，而 $\|Q_N\|_2^2=(2N+1)/(2N+1)^2=1/(2N+1)$，所以恰好达到等号，常数不能减小。让 $N\to\infty$，则 $\|Q_N\|_2\to0$，但 $Q_N(0)$ 始终为 $1$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 对每个整数 $n$，
$$
2\big|\widehat f(n)\overline{\widehat g(n)}\big|
\le|\widehat f(n)|^2+|\widehat g(n)|^2.
$$
命题 3.4 保证右边对 $n$ 求和为有限值，因此所求级数绝对收敛。

由定义 3.2 和配对的共轭对称性，$\langle e_n,g\rangle=\overline{\widehat g(n)}$，故
$$
\langle S_N f,g\rangle
=\sum_{|n|\le N}\widehat f(n)\overline{\widehat g(n)}.
$$
由于 $f$ 连续且周期，定理 3.7 给出 $\|f-S_N f\|_2\to0$。第 3.1 节的积分 Cauchy–Schwarz 不等式于是给出
$$
|\langle f,g\rangle-\langle S_N f,g\rangle|
\le\|f-S_N f\|_2\|g\|_2\longrightarrow0.
$$
在有限和的等式中取极限，即得所求恒等式。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** $f$ 有界且 Riemann 可积，端点值不影响积分。奇性给出 $\widehat f(0)=0$；对非零整数 $n$，分部积分给出
$$
\widehat f(n)=\frac{1}{2\pi}\int_{-\pi}^{\pi}x e^{-inx}\,dx
=\frac{i(-1)^n}{n}.
$$
由于 $\|f\|_2^2=(2\pi)^{-1}\int_{-\pi}^{\pi}x^2\,dx=\pi^2/3$，Bessel 不等式给出 $2\sum_{n\ge1}1/n^2\le\pi^2/3$。

令 $g_\delta$ 在中间区间上等于 $x$；在左端从 $(-\pi,0)$ 线性接到 $(-\pi+\delta,-\pi+\delta)$，在右端从 $(\pi-\delta,\pi-\delta)$ 线性接到 $(\pi,0)$，再周期延拓。两条窄带上的差值绝对值至多为 $\pi$（端点值不影响积分），总长为 $2\delta$，故 $\|f-g_\delta\|_2^2\le \pi\delta$。由命题 3.3 的最优性，
$$
\|f-S_Nf\|_2\le\|f-S_Ng_\delta\|_2
\le\sqrt{\pi\delta}+\|g_\delta-S_Ng_\delta\|_2.
$$
对每个固定的 $\delta$，定理 3.7 令第二项随 $N$ 趋于零；再令 $\delta\downarrow0$ 即得 $\|f-S_N f\|_2\to0$。现在取有限投影的勾股式 $\|f\|_2^2=\|f-S_Nf\|_2^2+\sum_{|n|\le N}|\widehat f(n)|^2$ 的极限，得到 $\sum_{n\ge1}1/n^2=\pi^2/6$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 配合短弧平均公式，先看原点附近。写 $x=s\bmod 2\pi$，其中 $-r<s<r$。由于 $2r\le\pi$，对 $-r<t<r$，$s-t$ 落在 $(-\pi,\pi)$ 内。除边界点外，$f(s-t)=1$ 恰在 $t<s$ 时成立。因此
$$
(f*A_r)(s)=\frac{s+r}{2r}.
$$
在另一个跳点附近写 $x=\pi+s$，仍取 $-r<s<r$。由于 $f(y+\pi)=1-f(y)$ 几乎处处成立，短弧平均给出
$$
(f*A_r)(\pi+s)=1-(f*A_r)(s)=\frac{r-s}{2r}.
$$

在这两段弧之外，平均所用的短弧不跨过跳点，故 $f*A_r=f$，端点不影响积分。两段弧的内部不重叠；即使 $r=\pi/2$，也只有边界点相接。在每一段内，误差的绝对值几乎处处为 $(r-|s|)/(2r)$。于是
$$
\|f*A_r-f\|_2^2
=\frac{2}{2\pi}\int_{-r}^r\left(\frac{r-|s|}{2r}\right)^2 ds
=\frac{1}{2\pi r^2}\int_0^r(r-s)^2\,ds
=\frac{r}{6\pi}.
$$
误差绝对值不超过 $1/2$，而对每个 $0<\eta<1/2$，它在跳点旁一段正长度的弧上大于 $1/2-\eta$。所以本质上确界恰为 $1/2$。平方积分误差趋于零，但这个上确界并不随 $r$ 缩小。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 由命题 4.5，$f*K\in L^2(\mathbb T)$，因而 $f*K\in L^1(\mathbb T)$，其 Fourier 系数有定义。又因 $|e^{-ikx}|=1$，对绝对值用 Tonelli 定理和平移不变性可得
$$
\int_{\mathbb T}\int_{\mathbb T}|f(x-t)K(t)e^{-ikx}|\,dm(x)\,dm(t)
=\int_{\mathbb T}|K(t)|\,\|f\|_1\,dm(t)
=\|f\|_1\|K\|_1<\infty.
$$
现在用 Fubini 定理换序，并在内层令 $y=x-t$：
$$
\begin{aligned}
\widehat{f*K}(k)
&=\int_{\mathbb T}K(t)
  \left(\int_{\mathbb T}f(x-t)e^{-ikx}\,dm(x)\right)dm(t)\\
&=\int_{\mathbb T}K(t)e^{-ikt}\,dm(t)
  \int_{\mathbb T}f(y)e^{-iky}\,dm(y)\\
&=\widehat K(k)\widehat f(k).
\end{aligned}
$$

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 若质量集中成立，三个核条件都满足，由定理 4.7 对 $g\in L^2(\mathbb T)$ 应用即可。

反之，从卷积定义直接得到 $g*K_n(x)=e^{ix}\widehat K_n(1)$。因为 $\|e^{ix}\|_2=1$，假设等价于 $|\widehat K_n(1)-1|\to0$。利用归一化和 $K_n$ 为实值，
$$
\int_{\mathbb T}(1-\cos t)K_n(t)\,dm(t)
=1-\operatorname{Re}\widehat K_n(1)\longrightarrow0.
$$
固定 $0<\delta<\pi$。在 $|t|_{\mathbb T}\ge\delta$ 上，$1-\cos t\ge 1-\cos\delta>0$。由 $K_n\ge0$，
$$
0\le \int_{\{|t|_{\mathbb T}\ge\delta\}}K_n(t)\,dm(t)
\le \frac{1-\operatorname{Re}\widehat K_n(1)}{1-\cos\delta}
\longrightarrow0.
$$
这对每个这样的 $\delta$ 成立，故质量集中。单个频率之所以足够，是因为 $1-\cos t$ 在任何离开原点的小弧之外都有正的下界。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 由命题 4.5，卷积存在于 $L^2$ 中。归一化仍给出
$$
(f*K_n)(x)-f(x)=\int_{\mathbb T}K_n(t)(f(x-t)-f(x))\,dm(t)
$$
对几乎处处的 $x$ 成立。先取绝对值，再用 Cauchy–Schwarz 不等式，得到
$$
|(f*K_n)(x)-f(x)|^2
\le \|K_n\|_1\int_{\mathbb T}|K_n(t)|\,|f(x-t)-f(x)|^2\,dm(t).
$$
右边的积分核非负。先对 $x$ 积分，由式 (4.1) 和三角不等式，$\|\tau_t f-f\|_2^2\le4\|f\|_2^2$，所以这个二重积分有限。用 Tonelli 定理换序，并按 $|t|_{\mathbb T}<\delta$ 与否分开，得到
$$
\begin{aligned}
\|f*K_n-f\|_2^2
&\le \|K_n\|_1\int_{\mathbb T}|K_n(t)|\,\|\tau_t f-f\|_2^2\,dm(t)\\
&\le M^2\sup_{|t|_{\mathbb T}<\delta}\|\tau_t f-f\|_2^2
 +4M\|f\|_2^2\int_{\{|t|_{\mathbb T}\ge\delta\}}|K_n(t)|\,dm(t).
\end{aligned}
$$
对固定的 $\delta$ 令 $n\to\infty$，第二项趋于零；再由命题 4.2 令 $\delta\downarrow0$，第一项也趋于零。于是误差平方的上极限为零。

对定理 4.7 的核，非负性和归一化共同给出 $\|K_n\|_1=\int K_n\,dm=1$；此时绝对值的集中条件也就是原来的质量集中条件。例题 4.11 虽满足绝对值的集中条件，却没有统一的 $L^1$ 范数上界。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由例题 4.9 的有限展开和第一章的三角正交，
$$
\widehat F_n(k)=\max\{1-|k|/(n+1),0\},\qquad k\in\mathbb Z.
$$
特别地，$0\le\widehat F_n(k)\le1$。由练习 4.2，
$$
\widehat{f*F_n-f}(k)=(\widehat F_n(k)-1)\widehat f(k).
$$
命题 4.5 保证 $f*F_n-f\in L^2$。第三章 §3.4 的 $L^2$ Parseval 恒等式在归一化测度下适用于任意 $g\in L^2(\mathbb T)$，即 $\|g\|_2^2=\sum_{k\in\mathbb Z}|\widehat g(k)|^2$。因此
$$
\|f*F_n-f\|_2^2
=\sum_{k\in\mathbb Z}|\widehat F_n(k)-1|^2|\widehat f(k)|^2
\le\sum_{k\in\mathbb Z}|\widehat f(k)|^2=\|f\|_2^2.
$$
这证明了上界。取 $f_n(x)=e^{i(n+1)x}$，则 $\|f_n\|_2=1$，且 $f_n*F_n=e^{i(n+1)x}\widehat F_n(n+1)=0$，故上界恰好达到。

定理 4.7 是先固定 $f$，再令 $n\to\infty$。本题取上确界时允许每次更换函数；这里正是用随 $n$ 改变的频率 $n+1$ 达到了最大误差。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 由第一章的指数正交关系，$p$ 只有频率 $0,\pm1,\pm3$。命题 5.2 表明，平均保留常数项，把频率 $|k|<N$ 的系数乘以 $1-|k|/N$，并删去 $|k|\ge N$ 的项。因此
$$
\sigma_0p(x)=2,\qquad \sigma_2p(x)=2+\frac23\cos x.
$$
当 $N\ge4$ 时，
$$
\sigma_{N-1} p(x)=2+\left(1-\frac1N\right)\cos x
+2\left(1-\frac3N\right)\cos(3x).
$$
所以误差为 $-[\cos x+6\cos(3x)]/N$。它的绝对值至多为 $7/N$，且在 $x=0$ 处达到这个值，故 $\|\sigma_{N-1} p-p\|_\infty=7/N$。另一方面，$N-1\ge3$ 时普通部分和已经保留全部频率，所以 $S_{N-1}p=p$。平均保证的是最终收敛，不是每一步都比最后一次截断更准。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 为证明 $L^1$ 收敛，任取可积的 $u$ 和 $M>0$，置 $u_M=u\,\mathbf1_{\{|u|\le M\}}$。它有界，故属于 $L^2$；$\|u-u_M\|_1\to0$，因为 $|u-u_M|=|u|\mathbf1_{\{|u|>M\}}$ 趋于零且由可积的 $|u|$ 控制。命题 5.2 和 5.3 的卷积表示、非负性及归一化给出
$$
\|\sigma_{N-1}(u-u_M)\|_1
\le \int_{-\pi}^{\pi}\int_{-\pi}^{\pi}
|u(x-t)-u_M(x-t)|F_{N-1}(t)\,dm(t)\,dm(x)
=\|u-u_M\|_1 .
$$
等号用 Tonelli 定理交换非负积分，再用整周期积分的平移不变性。固定 $M$，第四章例题 4.9 给出 $\|\sigma_{N-1}u_M-u_M\|_2\to0$，故由归一化测度上的柯西–施瓦茨不等式，同一差在 $L^1$ 中也趋于零。因此
$$
\limsup_{N\to\infty}\|\sigma_{N-1}u-u\|_1\le 2\|u-u_M\|_1 .
$$
令 $M\to\infty$ 即得 $L^1$ 收敛。

现在取 $u=f-g$。非零频率全消失，所以所有 $\sigma_{N-1}u$ 等于同一个常数 $\widehat u(0)=\widehat f(0)-\widehat g(0)$；由 $L^1$ 收敛，$u$ 几乎处处等于这个常数。若 $f,g$ 都连续，零测集上的例外也不可能存在。只要求可积时，可以取 $g\equiv0$，而令 $f$ 在 $2\pi\mathbb Z$ 上取 $1$、其余处取 $0$；这样所有 Fourier 系数仍是零，但 $f-g$ 并不处处为零。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 由命题 5.2 的模平方公式及三角不等式，$F_{N-1}(t)\le N$。又因正弦函数在 $[0,\pi/2]$ 上凹，$\sin(|t|/2)\ge |t|/\pi$ 对 $|t|\le \pi$ 成立。由命题 5.3 的正弦商公式，对 $0<|t|\le\pi$ 有 $F_{N-1}(t)\le\pi^2/(Nt^2)$。

用卷积公式、单位质量、核的偶性和题设的 Hölder 条件，逐点误差不超过
$$
\begin{aligned}
\frac L\pi\int_0^\pi t^\alpha F_{N-1}(t)\,dt
&\le \frac L\pi\left(N\int_0^{\pi/N}t^\alpha\,dt+
\frac{\pi^2}N\int_{\pi/N}^{\pi}t^{\alpha-2}\,dt\right)\\
&=\frac{L\pi^\alpha}{N^\alpha}
\left[\frac1{1+\alpha}+\frac{1-N^{\alpha-1}}{1-\alpha}\right].
\end{aligned}
$$
界与 $x$ 无关。若 $N=1$，后一段为空，第二项为零。对固定的 $N$，写 $N^{\alpha-1}=e^{-(1-\alpha)\log N}$，得到 $(1-N^{\alpha-1})/(1-\alpha)\to \log N$；第一项趋于 $1/2$。这正是指数为 $1$ 时直接积分 $t^{-1}$ 得到的对数。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 由 $K$ 的紧性与 $U$ 的开性，可取 $0<\eta<\pi$，使 $K+[-\eta,\eta]\subset U$。具体地，若 $U$ 的补集非空，到该闭集的距离函数连续且在 $K$ 上处处为正，故在 $K$ 上的最小值为正，取 $\eta$ 小于这个最小值即可。若补集为空，任取 $0<\eta<\pi$。集合 $K+[-\eta,\eta]$ 是紧集，$f$ 在其上一致连续。

给定 $\varepsilon>0$，取 $0<\delta\le\eta$，使对所有 $x\in K$ 和 $|t|<\delta$，都有 $|f(x-t)-f(x)|<\varepsilon/2$。由命题 5.2 和 5.3，误差可用 $|f(x-t)-f(x)|$ 对 $F_{N-1}(t)\,dm(t)$ 的积分来控制。近处部分由单位质量控制在 $\varepsilon/2$ 以内。令 $M=\sup_{x\in K}|f(x)|<\infty$，则用命题 5.3 的逐点尾界，远处部分至多为
$$
\frac{1}{N\sin^2(\delta/2)}
\int_{-\pi}^{\pi}\bigl(|f(x-t)|+|f(x)|\bigr)\,dm(t)
\le \frac{\|f\|_1+M}{N\sin^2(\delta/2)}.
$$
最后一步用了 $|f|$ 的整周期积分不随区间平移而改变。取 $N$ 足够大，远处部分也小于 $\varepsilon/2$，而这个选择与 $x\in K$ 无关。因此收敛在 $K$ 上一致。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** $q(x)$ 等于 $x$ 到集合 $2\pi\mathbb Z$ 的距离。对任意 $z\in2\pi\mathbb Z$，有 $|x-z|\le|x-y|+|y-z|$。对 $z$ 取下确界，得到 $q(x)\le |x-y|+q(y)$；交换 $x,y$，就有 $|q(x)-q(y)|\le|x-y|$。

命题 5.2 的积分公式以及命题 5.3 的偶性和正弦商公式给出
$$
\sigma_{N-1} q(0)=\frac1{\pi N}\int_0^\pi
\frac{t\sin^2(Nt/2)}{\sin^2(t/2)}\,dt
\ge \frac4{\pi N}\int_0^{N\pi/2}\frac{\sin^2 u}{u}\,du.
$$
此处先用 $\sin(t/2)\le t/2$，再令 $u=Nt/2$。记 $m=\lfloor N/2\rfloor$。对 $1\le r\le m$，区间 $((r-1)\pi,r\pi]$ 包含在积分区间内。在这段上，$1/u\ge1/(r\pi)$，而 $\sin^2 u$ 的积分为 $\pi/2$，所以每段对最后一个积分的贡献至少为 $1/(2r)$。相加即得
$$
\sigma_{N-1} q(0)\ge\frac2{\pi N}\sum_{r=1}^{m}\frac1r.
$$
由于 $q(0)=0$，$N\|\sigma_{N-1} q-q\|_\infty$ 至少为右端乘以 $N$。调和和 $\sum_{r=1}^m1/r\ge\log(m+1)$ 随 $m$ 增大而无界，故所说的常数 $C$ 不存在。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** 当 $\xi\ne0$，直接积分给出
$$
\widehat f(\xi)=\int_{-a}^a e^{-2\pi i x\xi}\,dx=\frac{\sin(2\pi a\xi)}{\pi\xi}.
$$
在 $\xi=0$ 处，$\widehat f(0)=2a$，也等于上式的连续延拓值。非零频率处 $|\widehat f(\xi)|\le 1/(\pi|\xi|)$，所以它在无穷远趋零。

但令 $u=2\pi a\xi$，有 $\int_{\xi>0}|\widehat f(\xi)|\,d\xi=\pi^{-1}\int_0^\infty|\sin u|/u\,du$。对于每个整数 $j\ge1$，在 $[j\pi+\pi/6,j\pi+5\pi/6]$ 上，$|\sin u|\ge1/2$、$u\le(j+1)\pi$，所以该段积分至少为 $1/[3(j+1)]$。这些区间互不相交，相加由调和级数发散得总积分无穷，故 $\widehat f\notin L^1$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 卷积在 $x$ 的值，是 $y$ 同时属于 $[-1/2,1/2]$ 与 $[x-1/2,x+1/2]$ 的集合的长度。两个区间各长 $1$，中心距离为 $|x|$，因此
$$
(f*f)(x)=\max\{1-|x|,0\}.
$$
由练习 6.1 中 $a=1/2$ 的情形，$\widehat f(\xi)=\sin(\pi\xi)/(\pi\xi)$ 当 $\xi\ne0$，而 $\widehat f(0)=1$。于是由卷积定理 $\widehat{f*f}=\widehat f^{\,2}$，在非零频率的值为 $\bigl(\sin(\pi\xi)/(\pi\xi)\bigr)^2$，在 $0$ 的值为 $1$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 先令 $g(x)=\varphi(x/s)=e^{-\pi (x/s)^2}$。由高斯变换和缩放律，$\widehat g(\xi)=s e^{-\pi s^2\xi^2}$。令 $g_a(x)=g(x-a)$，则平移律给出 $\widehat{g_a}(\xi)=e^{-2\pi i a\xi}s e^{-\pi s^2\xi^2}$。题中的 $f$ 是 $e^{2\pi i b x}g_a(x)$，乘复指数将整个频率函数的自变量改为 $\xi-b$。故
$$
\widehat f(\xi)=s e^{-2\pi i a(\xi-b)}e^{-\pi s^2(\xi-b)^2}.
$$
相位因子中的自变量同样是 $\xi-b$，因为这一步平移的是整个 $\widehat{g_a}$，不是只移动其中的高斯项。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 令 $\sigma=\sqrt{s^2+t^2}$。对卷积积分中的指数配方，
$$
\frac{(x-y)^2}{s^2}+\frac{y^2}{t^2}
=\frac{\sigma^2}{s^2t^2}\left(y-\frac{t^2}{\sigma^2}x\right)^2+\frac{x^2}{\sigma^2}.
$$
因此在
$$
(\varphi_s*\varphi_t)(x)
=\frac1{st}\int_{\mathbb R}
\exp\!\left(-\pi\left[\frac{(x-y)^2}{s^2}+\frac{y^2}{t^2}\right]\right)dy
$$
中作换元 $u=\sigma(y-t^2x/\sigma^2)/(st)$，由 $\int e^{-\pi u^2}\,du=1$（积分遍及实线）得到 $\sigma^{-1}e^{-\pi x^2/\sigma^2}=\varphi_\sigma(x)$。两侧取 Fourier 变换：左端为 $e^{-\pi s^2\xi^2}e^{-\pi t^2\xi^2}$，右端为 $e^{-\pi\sigma^2\xi^2}$；由 $\sigma^2=s^2+t^2$ 两式相等。原来的函数等式已由配方得到，不需要反演。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** 对有界区间上的绝对连续函数，$f(x)=f(0)+\int_0^x f'(y)\,dy$。由于 $f'$ 绝对可积，这个公式保证 $x\to\pm\infty$ 时分别有有限极限。若任一极限非零，则相应半轴上充分远处的 $|f|$ 有严格为正的下界，与 $f\in L^1$ 矛盾，故两个极限均为零。

在 $[-R,R]$ 上分部积分，
$$
\int_{-R}^R f'(x)e^{-2\pi i x\xi}\,dx
=[f(x)e^{-2\pi i x\xi}]_{-R}^R
 +2\pi i\xi\int_{-R}^R f(x)e^{-2\pi i x\xi}\,dx .
$$
取 $R\to\infty$，端点差趋零，而两积分分别绝对收敛，故 $\widehat{f'}(\xi)=2\pi i\xi\widehat f(\xi)$。对 $\xi\ne0$，利用 $\|\widehat{f'}\|_\infty\le\|f'\|_1$ 得
$$
|\widehat f(\xi)|\le \frac{\|f'\|_1}{2\pi|\xi|}.
$$
此外，因 $f'\in L^1$，Riemann–Lebesgue 引理进一步给出 $|\xi|\,|\widehat f(\xi)|\to0$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 在正半轴，积分为 $1/[2\pi(a+i\xi)]$。负半轴用 $u=-x$ 换元，积分为 $1/[2\pi(a-i\xi)]$。所以
$$
\widehat f(\xi)=\frac{1}{2\pi(a+i\xi)}+\frac{1}{2\pi(a-i\xi)}
=\frac{a}{\pi(a^2+\xi^2)}.
$$
$f$ 可积，所得变换在有界区间上连续，在无穷远由常数倍的 $1/\xi^2$ 约束，所以也可积。定理 7.3 给出题中的积分等于 $e^{-2\pi a|x|}$；因为 $f$ 的这一个代表处处连续，定理的点态结论适用于每一个 $x$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** $f$ 属于 $L^1\cap L^2$，且 $\|f\|_2^2=2a$，故由 Plancherel，$\|\widehat f\|_2^2=2a$。由练习 6.1，若 $u=2\pi a\xi$，则 $\widehat f(\xi)=2a\sin u/u$，包含 $\xi=0$ 的连续延拓值。于是
$$
2a=\int_{\mathbb R}|\widehat f(\xi)|^2\,d\xi
=\frac{2a}{\pi}\int_{\mathbb R}\left(\frac{\sin u}{u}\right)^2du .
$$
约去正因子 $2a/\pi$，得所求积分为 $\pi$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 对卷积作换元 $u=(x-y)/t$，
$$
(f*\varphi_t)(x)=\int_a^b \frac1t e^{-\pi((x-y)/t)^2}\,dy
=\int_{(x-b)/t}^{(x-a)/t}e^{-\pi u^2}\,du .
$$
若 $a<x<b$，两个积分限分别趋于 $-\infty$ 与 $+\infty$，极限为 $1$。若 $x<a$，它们都趋于 $-\infty$；若 $x>b$，它们都趋于 $+\infty$。这两种情形的积分都由趋于零的高斯尾积分控制，极限为 $0$。在 $a$ 处，上限恒为 $0$，下限趋于 $-\infty$；在 $b$ 处，下限恒为 $0$，上限趋于 $+\infty$。由高斯核为偶且总积分为 $1$，这两点的极限都是 $1/2$。改变端点处的函数值只改变零测集上的数据，不改变任何一个卷积积分。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 取 $f_n\in L^1\cap L^2$ 使 $f_n\to f$ 于 $L^2$。由 Young 不等式，$f_n*k\to f*k$ 于 $L^2$，且 $f_n*k$ 既可积又平方可积。对这些函数用 $L^1$ 卷积定理，
$$
\mathcal F(f_n*k)=\widehat k\,\mathcal Ff_n .
$$
等式左边由 $\mathcal F$ 的等距性趋于 $\mathcal F(f*k)$；右边因 $|\widehat k|\le\|k\|_1$ 而趋于 $\widehat k\,\mathcal Ff$，均在 $L^2$ 中取极限。故所求乘法关系成立。

令 $M=\sup_{\xi\in\mathbb R}|\widehat k(\xi)|$。对任意 $f$，$\|T_kf\|_2=\|\widehat k\,\mathcal Ff\|_2\le M\|f\|_2$。若 $M=0$，算子范数为零。若 $M>0$，任取 $0<\varepsilon<M$。由上确界和 $\widehat k$ 的连续性，存在长度有限且严格为正的开区间 $J$，其上 $|\widehat k|>M-\varepsilon$。用满射等距映射的逆取 $f=\mathcal F^{-1}(\mathbf 1_J/\sqrt{|J|})$，则 $\|f\|_2=1$ 且 $\|T_kf\|_2\ge M-\varepsilon$。令 $\varepsilon\downarrow0$ 得 $\|T_k\|=M$，且上述 $f$ 给出逼近方式。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 在频率变量上，乘以 $\mathbf 1_{[-R,R]}$ 的算子 $M_R$ 给出分解 $h=M_R h+(I-M_R)h$，两项的支撑不相交，故正交。第一项属于在区间外几乎处处为零的子空间，第二项和该子空间中的每个元素都正交。因此 $M_R$ 是到此子空间的正交投影。线性满射等距映射 $\mathcal F$ 由极化等式保持内积，故 $P_R=\mathcal F^{-1}M_R\mathcal F$ 是到题给子空间的正交投影。

对每个固定的 $f\in L^2$，
$$
\|f-P_R f\|_2^2=\int_{|\xi|>R}|(\mathcal Ff)(\xi)|^2\,d\xi\longrightarrow0
$$
是可积函数的尾积分趋零。由同一等式，$\|I-P_R\|\le1$。但对每个固定 $R$，可以取 $f=\mathcal F^{-1}\mathbf 1_{[R+1,R+2]}$，此时 $\|f\|_2=1$ 且 $P_Rf=0$，所以 $\|(I-P_R)f\|_2=1$。故算子范数恰等于 $1$，尽管对每个固定的 $f$ 截断误差最终趋零。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 中心区间也被 $M_*$ 允许，故 $M\le M_*$。若 $x\in[a,b]$，置 $\ell=b-a>0$，则 $[a,b]\subseteq[x-\ell,x+\ell]$，后者长度为 $2\ell$。非负函数的积分在大区间上不少于在小区间上的积分，所以 $[a,b]$ 上的平均至多是该中心平均的两倍。取上确界得 $M_*\le2M$。

若 $M_*f(x)>\lambda\ge0$，存在含 $x$ 的某个闭区间，其平均大于 $\lambda$。把两端各稍向外挪，即可使 $x$ 成为区间内点，且平均仍大于 $\lambda$：因为有严格余量，稍增加长度而沿用原积分值作为下界即可。新区间 的所有内点都由同一个区间见证大于 $\lambda$。故严格超水平集为开集；负阈值下超水平集是全实线，同样开。若 $f\in L^1$，对于 $\lambda>0$，
$$
|\{M_*f>\lambda\}|
\le |\{Mf>\lambda/2\}|
\le\frac6\lambda\|f\|_1 .
$$
取 $f=\mathbf1_{[0,1]}$、$x=0$。不居中的区间 $[0,1]$ 给出 $M_*f(0)=1$；中心为零的区间交到支撑的长度至多为其半长，且半长不超过 $1$ 时恰取等，故 $Mf(0)=1/2$。因此比较式中的 $2$ 不能减小。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 固定 $R>0$，令 $m_R=\int_{-R}^R|f|$。中心为 $x$、半径为 $|x|+R+1$ 的区间包含 $[-R,R]$，所以
$$
Mf(x)\ge\frac{m_R}{2(|x|+R+1)}.
$$
选 $R$ 使 $m_R>0$，右端在实线上不可积，故 $\int Mf=\infty$。对同一个 $R$，当 $\lambda>0$ 足够小时，所有满足 $|x|<m_R/(2\lambda)-R-1$ 的点都在 $\{Mf>\lambda\}$ 中。因此
$$
\lambda|\{Mf>\lambda\}|\ge m_R-2\lambda(R+1).
$$
令 $\lambda\downarrow0$，得所需下极限至少为 $m_R$。再令 $R\to\infty$，由单调收敛 $m_R\to\|f\|_1$，即得结论。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 定义 $f_>=f\mathbf1_{\{|f|>\theta\lambda\}}$、$f_\le=f-f_>$。前者可积，后者的 $L^\infty$ 范数至多为 $\theta\lambda$，所以 $Mf>\lambda$ 处有 $Mf_> >(1-\theta)\lambda$。由弱型界，
$$
|\{Mf>\lambda\}|\le\frac3{(1-\theta)\lambda}
\int_{\{|f|>\theta\lambda\}} |f(x)|\,dx .
$$
代入定理 8.5 所用的超水平集积分式。对固定 $x$，内层积分范围变成 $0<\lambda<|f(x)|/\theta$，由 Tonelli 得到
$$
\|Mf\|_p^p\le
\frac{3p}{(1-\theta)(p-1)\theta^{p-1}}\|f\|_p^p .
$$
要让系数最小，等价于让 $(1-\theta)\theta^{p-1}$ 最大。其导数为 $\theta^{p-2}[(p-1)-p\theta]$，在 $\theta=(p-1)/p$ 两侧依次为正、负，故最大值在该点取得。代入给出这套估计能得到的最小系数 $3p\bigl(p/(p-1)\bigr)^p$，并未证明此系数是极大算子的最佳常数。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 置 $\ell_n=|I_n|$。因为 $I_n$ 含 $x$，它落在 $[x-\ell_n,x+\ell_n]$ 内。于是
$$
\frac{1}{\ell_n}\int_{I_n}|f(y)-f(x)|\,dy
\le 2\,\frac1{2\ell_n}\int_{x-\ell_n}^{x+\ell_n}|f(y)-f(x)|\,dy .
$$
右端在 Lebesgue 点趋于零，且这个估计对任意足够小的正长度有效。对 $h\ne0$，$(F(x+h)-F(x))/h$ 可写成端点为 $x,x+h$ 的区间上 $f$ 的平均，即便 $h<0$ 也是如此，因为积分方向与分母的符号同时反转。故差商与 $f(x)$ 之差的模不超过那个区间上的平均绝对偏差，随 $h\to0$ 在 Lebesgue 点趋零。由定理 8.7，结论几乎处处成立。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 对 $0<s<1$，令 $a(s)=\sqrt{-\log s/\pi}>0$。则 $e^{-\pi(y/t)^2}=\int_0^1\mathbf1_{\{|y|<t a(s)\}}\,ds$，因为指示条件等价于 $s<e^{-\pi(y/t)^2}$。对任意非负可测函数 $u$，应用 Tonelli 得
$$
\int_{\mathbb R}u(x-y)\varphi_t(y)\,dy
=\int_0^1 2a(s)\left(\frac1{2t a(s)}
      \int_{|y|<t a(s)}u(x-y)\,dy\right)ds .
$$
两边先允许无限值。用 $u\equiv1$ 比较可知 $\int_0^1 2a(s)\,ds=1$。取 $u=|f|$，括号内至多为 $Mf(x)$，故当 $Mf(x)$ 有限时卷积绝对收敛，且所需上界成立。

再在同一点取 $u(y)=|f(y)-f(x)|$。若 $x$ 是 Lebesgue 点，对每个固定的 $0<s<1$，括号内的平均随 $t\downarrow0$ 趋零，而它始终不超过 $Mf(x)+|f(x)|$。因为 $2a(s)$ 可积，支配收敛给出 $\int |f(x-y)-f(x)|\varphi_t(y)\,dy\to0$。利用 $\int\varphi_t=1$，这就控制了 $|(f*\varphi_t)(x)-f(x)|$。若 $f\in L^p$，$1\le p<\infty$，则 $f$ 局部可积（$p>1$ 时在有界区间上用 Hölder）。定理 8.7 保证 Lebesgue 点几乎处处，而 $Mf$ 几乎处处有限：$p=1$ 时用定理 8.3 的高阈值估计，$p>1$ 时用定理 8.5。两条件因而在同一个全测集上成立。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 任何与 $[0,1)$ 有正长度交集的二进区间，或包含于 $[0,1)$，或包含它。前一类的平均是 $3$，但都能上升到 $[0,1)$。后一类的区间是 $[0,2^k)$（$k\ge0$），平均为 $3/2^k$，只有 $k=0,1$ 时大于 $1$。与 $[0,1)$ 不相交的区间平均为零。因此唯一极大区间是 $[0,2)$，其平均为 $3/2$。故
$$
g=\tfrac32\mathbf1_{[0,2)},\qquad
b=\tfrac32\mathbf1_{[0,1)}-\tfrac32\mathbf1_{[1,2)}.
$$
积分给出 $\|g\|_1=3$、$\|g\|_2^2=2(3/2)^2=9/2$、$\|b\|_1=3$；$b$ 的两部分积分之和是零。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 写 $d=x-c$、$u=y-c$。当 $|d|\ge3\ell/2$ 且 $y\in I$ 时，$|u|\le\ell/2$ 且 $|d-u|\ge|d|/2$。恒等式
$$
\frac1{d-u}=\frac1d+\frac{u}{d^2}+\frac{u^2}{d^2(d-u)}
$$
的前两项在与 $b(y)$ 相乘后积分为零，分别由题给两个抵消条件。剩下的核之模至多为 $2|u|^2/|d|^3\le\ell^2/(2|d|^3)$。乘 $1/\pi$ 并积分得到所需点态界。再对 $|d|\ge R\ell$ 积分，由 $\int_{|d|\ge R\ell}|d|^{-3}dd=(R\ell)^{-2}$，所求上界为
$$
\frac{\|b\|_1}{2\pi R^2}.
$$
若只减去常数项，余核一般只有二次衰减，对应的尾积分界随 $R$ 下降一阶，而不是这里的二阶。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 记 $m(\xi)=-i\,\operatorname{sgn}(\xi)$。因为 $m^2=-1$ 几乎处处，$\mathcal F(H^2 f)=m^2\mathcal Ff=-\mathcal Ff$，由 $L^2$ 反演得到 $H^2=-I$。由 Plancherel，线性满射等距映射 $\mathcal F$ 保持内积（用极化恒等式），所以
$$
\langle Hf,g\rangle
=\langle m\,\mathcal Ff,\mathcal Fg\rangle
=\langle\mathcal Ff,\overline m\,\mathcal Fg\rangle
=\langle f,-Hg\rangle,
$$
最后一步使用 $\overline m=-m$。因此 $H$ 斜自伴。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 固定 $x\ne0,1$。在截断卷积中用 $u=x-y$ 换元，并令 $R$ 大于固定的 $|x|$、$|x-1|$，则
$$
(f*k_{\varepsilon,R})(x)=\frac1\pi\int_{[x-1,x]\cap\{|u|>\varepsilon\}}\frac{du}{u}.
$$
若 $x<0$ 或 $x>1$，当 $\varepsilon$ 足够小时整个区间不受内截断影响，积分为 $\pi^{-1}(\log|x|-\log|x-1|)$。若 $0<x<1$，当 $\varepsilon<\min\{x,1-x\}$ 时两段分别为 $[x-1,-\varepsilon]$ 和 $[\varepsilon,x]$，计算所得两个 $\log\varepsilon$ 恰好抵消，同样得到该式。取 $\varepsilon=1/n$、$R=n$ 的序列，例 9.4 给出 $L^2$ 收敛，所以有一个几乎处处收敛到 $Hf$ 的子列；与这个计算出的逐点极限比较，得到所求代表。

在 $x>2$ 时，该函数可直接写为 $(1/\pi)\int_0^1 (x-y)^{-1}\,dy\ge1/(\pi x)>0$，因此其在正半轴尾部的绝对值积分发散。定理 9.3 只控制超水平集的测度，不保证这些测度关于阈值的积分有限，故并无矛盾。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 截去 $[-N,N]$ 外部分及 $|f|>N$ 的部分，就可用 $L^1\cap L^2$ 函数在 $L^1$ 中逼近任意 $f\in L^1$：每个截断既有界又具有有限测度的支撑，且被舍去部分的绝对值积分趋零。给定逼近列 $f_n$，选子列 $f_{n_j}$，使
$$
\|f_{n_{j+1}}-f_{n_j}\|_1\le2^{-3j}.
$$
由线性和弱估计，
$$
|\{|Tf_{n_{j+1}}-Tf_{n_j}|>2^{-j}\}|\le C\,2^{-2j}.
$$
这些集合的尾部之并的测度趋零，所以几乎每个点只落入其中有限多个集合。对这样的点，相邻差从某项起绝对可求和；各输出在一块共同的全测集上都有限。因此 $Tf_{n_j}$ 几乎处处有有限极限 $v$。

对任意 $h\in L^1\cap L^2$、$\lambda>0$，若 $|v(x)-Th(x)|>\lambda$，则对充分大的 $j$ 已有 $|Tf_{n_j}(x)-Th(x)|>\lambda$。由 Fatou 与弱型估计，
$$
|\{|v-Th|>\lambda\}|
\le \liminf_j |\{|Tf_{n_j}-Th|>\lambda\}|
\le \frac C\lambda\|f-h\|_1.
$$
取 $h=0$ 得同一弱型估计，取 $h=f_n$ 得整个原输出列在测度中趋于 $v$。这条式子对任意逼近列中的 $h$ 都成立，所以任何另一逼近列也在测度中趋于同一个 $v$。测度收敛的极限按几乎处处相等唯一：若有两个极限，其彼此差的超水平集可用到共同序列的两个半阈值超水平集覆盖，测度趋零。

定义延拓后 $Tf=v$。它与原算子在 $L^1\cap L^2$ 上一致（可以用常值逼近列）；对两个输入的逼近列取线性组合，且利用在测度中的加法与数乘连续，得到线性。由线性和已证的弱型界，
$$
|\{|Tf-Tg|>\lambda\}|\le\frac C\lambda\|f-g\|_1,
$$
故任意 $L^1$ 收敛输入列的输出都在测度中收敛。若有另一满足要求的延拓，它也必须使任一 $L^1\cap L^2$ 逼近列的输出在测度中趋于它所给出的结果；由唯一性，两者相同。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $1/q=2/3-1/3=1/3$，所以 $q=3$。从 $I_1 f_s(x)=s^{-1}I_1 f(sx)$ 得 $\|I_1 f_s\|_3=s^{-1-3/3}\|I_1 f\|_3=s^{-2}\|I_1 f\|_3$。另一方面 $\|f_s\|_{3/2}=s^{-3/(3/2)}\|f\|_{3/2}=s^{-2}\|f\|_{3/2}$。两边尺度完全一致。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 球面面积记为 $\sigma_{d-1}=d\omega_d$，则极坐标给
$$
I_\alpha f(0)=\sigma_{d-1}\int_0^R r^{\alpha-1}\,dr
=\frac{d\omega_d}{\alpha}R^\alpha.
$$
若 $|x|\ge2R$ 而 $|y|<R$，由三角不等式有 $|x|/2\le|x-y|\le3|x|/2$。由于核随距离减小而变大，积分给出
$$
(3/2)^{\alpha-d}\omega_d R^d |x|^{\alpha-d}
\le I_\alpha f(x)
\le 2^{d-\alpha}\omega_d R^d |x|^{\alpha-d}.
$$

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 在 $|x|\ge2$，$I_\alpha f(x)\ge c_{d,\alpha}|x|^{\alpha-d}$。因此 $q$ 次方的全空间积分，至少是正常数乘 $\int_2^\infty r^{d-1-q(d-\alpha)}\,dr$。若 $q=d/(d-\alpha)$，指数恰为 $-1$，积分对数发散；若 $q<d/(d-\alpha)$，指数大于 $-1$，积分按正幂发散。加入内部区域不可能抵消非负的外部积分。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 因 $\alpha p=d$，极坐标给 $\|f_R\|_p^p=d\omega_d\log R$。若 $|x|\le1/2$ 且 $1<|y|<R$，则 $|x-y|\le(3/2)|y|$。故
$$
I_\alpha f_R(x)\ge (3/2)^{\alpha-d}\int_{1<|y|<R}|y|^{-d}\,dy
=(3/2)^{\alpha-d}d\omega_d\log R.
$$
下界在有正测度的整个小球上成立，因此 $L^\infty$ 本性上确界与 $L^p$ 输入范数之比至少以 $(\log R)^{1-1/p}$ 发散。这与所设强临界估计矛盾。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 对任意 $x$ 和单位方向 $\theta$，紧支撑使 $f(x+r\theta)$ 在足够远处为零。微积分基本定理给 $f(x)=-\int_0^\infty \nabla f(x+r\theta)\cdot\theta\,dr$。先取绝对值再积分球面方向，得到
$$
|f(x)|\le\frac1{d\omega_d}\int_{\mathbb S^{d-1}}\int_0^\infty|\nabla f(x+r\theta)|\,dr\,d\theta
=\frac1{d\omega_d}I_1(|\nabla f|)(x).
$$
右端相等用的是 $dy=r^{d-1}dr\,d\theta$。现按定理 10.3 取 $\alpha=1$，则 $q=dp/(d-p)$，对上式取 $L^q$ 范数即得要求。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** Plancherel 给
$$
\sum_j\|R_j f\|_2^2
=\int_{\mathbb R^d}\sum_j\frac{\xi_j^2}{|\xi|^2}|\widehat f(\xi)|^2\,d\xi
=\|f\|_2^2.
$$
同样，$R_j^2$ 的乘子是 $-\xi_j^2/|\xi|^2$，求和在零频之外恒等于 $-1$。当 $d\ge2$ 时，每个单独乘子的模至多为一，只有频率完全沿该坐标轴时才取一；例如把 Fourier 支撑放到远离该轴的一个小球，就能使单个分量的范数严格变小。总等距是所有分量合起来的事实。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 从 $x=Oy$、$|\det O|=1$ 可得 $\widehat{f_O}(\xi)=\widehat f(O^{-1}\xi)$；先对 Schwartz 函数换元，再以 $L^2$ 稠密性推广。对右端逐分量变换，其乘子表达向量为
$$
O\left(-i\,\frac{O^{-1}\xi}{|O^{-1}\xi|}\widehat f(O^{-1}\xi)\right)
=-i\,\frac{\xi}{|\xi|}\widehat f(O^{-1}\xi).
$$
这正是 $Rf_O$ 的变换，故由 Plancherel 得结论。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 对 $j\ne1$，被积核的分子是 $-y_j$，在关于第 $j$ 坐标反射时变号，其余因子与单位球不变，故积分为零。第 $1$ 分量分子 $r-y_1>0$，故积分严格为正。将分子和分母都除以相应的 $r$ 次数，
$$
r^d R_1 f(r e_1)=c_d\int_{|y|<1}
     \frac{1-y_1/r}{|e_1-y/r|^{d+1}}\,dy
\longrightarrow c_d\omega_d,
$$
因为有界 $y$ 上的收敛可在 $r\ge2$ 用统一有界的被积函数控制。$d=3$ 时 $c_3=1/\pi^2$、$\omega_3=4\pi/3$，乘积是 $4/(3\pi)$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 在所给锥中对 $|y|<1$，$x_1-y_1\ge |x|/2-1\ge |x|/4$，以及 $|x-y|\le |x|+1\le 5|x|/4$。故支撑外积分公式给
$$
R_1 f(x)\ge c_d\,\omega_d\,\frac{1}{4}(5/4)^{-(d+1)}|x|^{-d}.
$$
该锥占一块正球面测度，积分下界是正常数乘 $\int_4^\infty r^{-1}\,dr=\infty$。因此可积的 $f$ 也可能给出不可积的 $R_1f$，这没有超出定理所给弱型保护。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 两次 Riesz 乘子相乘得 $-\xi_i\xi_j/|\xi|^2$，而 $-\Delta u$ 的乘子是 $4\pi^2|\xi|^2$。复合后乘子为 $-4\pi^2\xi_i\xi_j$，与 $\partial_i\partial_j u$ 相同，所以在 $L^2$ 中两者相等。这里 $-\Delta u\in L^p\cap L^2$，且两个 $R$ 都在两个空间中有界并相容；先对 $R_j$ 再对 $R_i$ 用定理 11.2，即得 $\|\partial_i\partial_j u\|_p\le C_{d,p}\|\Delta u\|_p$。在所用 Fourier 归一化下没有遗留 $2\pi$ 因子。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解 12.1。** 记 $K_j(z)=2^{jd}\check\psi(2^jz)$，其中 $\int K_j=0$。故
$$
\Delta_jf(x)=\int K_j(z)\bigl(f(x-z)-f(x)\bigr)\,\mathrm dz .
$$
被积函数的绝对积分不超过 $A\int |K_j(z)||z|^\alpha\,\mathrm dz$，按 $w=2^jz$ 换元得 $A2^{-j\alpha}\int|\check\psi(w)||w|^\alpha\,\mathrm dw$。后一个常数有限，因为 $\check\psi$ 为 Schwartz 函数。这在所有 $x$ 上有效，关键是零均值允许减去常量值 $f(x)$；若直接用 $A$ 估 $f(x-z)$，就读不出任何变小的频率权重。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解 12.2。** 缩放给出 $\widehat u_j(\xi)=2^{-j(d/2+s)}\widehat a(2^{-j}\xi)$，故换元后
$$
\|u_j\|_{H^s}^2
=\int (2^{-2j}+|\zeta|^2)^s|\widehat a(\zeta)|^2\,\mathrm d\zeta .
$$
在 $\widehat a$ 的环带支撑上，括号内的数在固定正区间内，所以不管 $s$ 正负，都得一致有界。另一方面 $\|u_j\|_\infty=2^{j(d/2-s)}\|a\|_\infty$，当 $s<d/2$ 时趋于无穷。若 $s=d/2$，这一组例子的最大范数恰好保持常数，不能用它判定临界阶是否有嵌入。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解 12.3。** 用 Plancherel，
$$
\|\nabla\Delta_j f\|_2^2
=4\pi^2\int |\xi|^2|b_j(\xi)\widehat f(\xi)|^2\,\mathrm d\xi .
$$
当 $j\ge1$，被积函数的非零部分满足 $|\xi|\ge2^{j-1}$，立即得到下界。低频块允许频率无限接近零：取 $f$ 的 $L^2$ 范数为一、Fourier 支撑在半径 $\varepsilon<1$ 的球内，此时 $\Delta_0 f=f$，而 $\|\nabla f\|_2\le2\pi\varepsilon$。让 $\varepsilon$ 任意小，就排除了固定的正反向常数。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解 12.4。** $f-S_Jf$ 的乘子为 $1-\chi(2^{-J}\xi)$，绝对值至多一，且在 $|\xi|\le2^J$ 时为零。其余区域有 $(1+|\xi|^2)^{r-s}\le2^{-2J(s-r)}$，乘回 Sobolev 权并积分即得所述界。再取固定小频率包 $\widehat a$（支撑在半径 $1/4$ 的球内）平移到 $4\cdot2^J e_1$ 附近，得到 $f_J$。为这一频包 $S_Jf_J=0$，而 $\|f_J\|_{H^r}/\|f_J\|_{H^s}\asymp 2^{-J(s-r)}$。任何附加正指数的幂衰减都比这个比率更小，不能对全部输入保持相同的常数。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解 12.5。** 由 (12.3) 对零阶导数的界及 Cauchy–Schwarz，
$$
\sum_{j\ge0}\|\Delta_j f\|_\infty
\le C_d\left(\sum_{j\ge0}2^{-2j(s-d/2)}\right)^{1/2}
       \left(\sum_{j\ge0}2^{2js}\|\Delta_jf\|_2^2\right)^{1/2}
\le C_{d,s}\|f\|_{H^s}.
$$
第一组级数因 $s>d/2$ 有限，第二组由 (12.2) 控制。每个频带的连续代表来自绝对可积的 Fourier 逆积分，所以这些代表的和在全空间上一致收敛到一个连续有界函数。部分和又在 $L^2$ 中趋于 $f$，取一个几乎处处收敛的子列可知一致极限确为 $f$ 的代表。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解 13.1。** 低频因子频率半径为 $2^{k-3}$，高频块的内缘为 $2^{k-1}$，相加后每个和向量的大小至少为 $(3/8)2^k$。$k\ge4$ 时这至少是 $6>2$，所以与 $\Delta_0$ 的支撑完全不交。对 $\ell\ge1$，若 $\ell\le k-3$，输出环带的上缘 $2^{\ell+1}\le 2^{k-2}<(3/8)2^k$，没有重叠；若 $\ell\ge k+3$，输出环带的下缘 $2^{\ell-1}\ge4\cdot2^k>(17/8)2^k$，同样没有重叠。故可能发生的范围可缩到 $k-2\le\ell\le k+2$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解 13.2。** $f_N$、$g_N$ 的 Fourier 支撑分别在以 $Ne_1$、$-Ne_1$ 为中心的半径 $1/8$ 球内，都是很高的同阶频率（令 $N$ 增大）。相乘时两个调制因子相消，$f_Ng_N=a^2$。其 Fourier 支撑是两个低频包相加后的子集，包含在半径 $1/4$ 的球内；因此 $\Delta_0(f_Ng_N)=a^2$，而所有高频块为零。输入频率再大也不会改变输出这一低频位置，故同阶组没有像低乘高那样的环带内缘。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解 13.3。** 在 $1\le\ell\le N$ 中，$b_\ell=(N-\ell+1)/\sqrt N$，所以
$$
\sum_{\ell=1}^N |b_\ell|^2
=\frac1N\sum_{i=1}^N i^2=\frac{(N+1)(2N+1)}6 .
$$
而 $\|a\|_{\ell^2}^2=1$。可见不带衰减的单侧求和在上述有限段上的算子范数也随 $N$ 增大，不能把 (13.3) 的几何权直接改成全为一。取 $s=0$ 时，真实乘积仍可从逐点 $|fg|\le\|f\|_\infty |g|$ 推出 $\|fg\|_2\le\|f\|_\infty\|g\|_2$；这个例子否定的是特定的频带求和方法，不是乘积结论。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解 13.4。** 记代数乘积界为 $\|uv\|_{H^s}\le C\|u\|_{H^s}\|v\|_{H^s}$，取 $C\ge1$。若 $\|f\|_{H^s},\|g\|_{H^s}\le R$，用分解
$$
f^m-g^m=(f-g)\sum_{j=0}^{m-1} f^{m-1-j}g^j .
$$
每一项都含 $m$ 个因子，其中一个为 $f-g$，其余至多为 $R$，不出现的因子直接省略（不必将常数函数 $1$ 作为 $H^s$ 因子）。对每项逐次应用 $m-1$ 次代数界，得
$$
\|f^m-g^m\|_{H^s}\le m C^{m-1} R^{m-1}\|f-g\|_{H^s}.
$$
$m=1$ 时该式即恒等，故也覆盖最低次数。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解 13.5。** 写 $k_j(z)=2^{jd}k(2^jz)$。两个卷积相减得
$$
S_j(au)(x)-a(x)S_j u(x)
=\int k_j(z)\bigl(a(x-z)-a(x)\bigr)u(x-z)\,\mathrm dz .
$$
差值绝对值至多 $\operatorname{Lip}(a)|z|$，而平移不改变 $u$ 的 $L^2$ 范数。用积分形式的三角不等式，左端范数至多 $\operatorname{Lip}(a)\|u\|_2 \int |z||k_j(z)|\,\mathrm dz$。缩放将最后的积分化为 $2^{-j}\int|w||k(w)|\,\mathrm dw$，有限性来自固定的 Schwartz 核。发生一次相减后只付出一个距离因子，所以需要第一绝对矩，不需要更高的核矩。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** $p=2$ 时 $\sigma=w^{-1}$，所以 $\langle w\rangle_I=(1+9)/2=5$、$\langle\sigma\rangle_I=(1+1/9)/2=5/9$，局部特征为 $25/9$。输入 $f=\sigma\mathbf1_I$ 满足 $\|f\|_{L^2(w)}^2=\int_I \sigma^2w=5/9$。在 $I$ 上 $Mf\ge\langle\sigma\rangle_I=5/9$，故 $\|Mf\|_{L^2(w)}^2\ge (5/9)^2w(I)=125/81$。输出范数与输入范数之比至少是 $\sqrt{(125/81)/(5/9)}=5/3$，即区间特征的平方根。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 若 $A_p$ 特征无穷，不等式自动成立；否则令 $\theta=(p-1)/(q-1)\in(0,1)$。$w^{-1/(q-1)}=\sigma^\theta$，由凹函数的 Jensen 不等式，$\langle\sigma^\theta\rangle_I\le\langle\sigma\rangle_I^\theta$。取 $q-1$ 次幂并乘 $\langle w\rangle_I$，右侧恰是 $p$ 时的区间特征上界，取上确界即得结论。反向包含不成立：取指数 $\beta=(p+q-2)/2$，则 $p-1<\beta<q-1$，且 $\beta>-1$。命题 14.4 给 $|x|^\beta\in A_q$，而其倒数幂在零附近不能满足 $A_p$ 的局部可积要求。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 对 $p=3,w=|x|$，在 $(-r,r)$ 的两个平均分别为 $r/2$ 与 $2/\sqrt r$，因为 $\sigma=|x|^{-1/2}$。乘上倒数平均的平方得到 $2$，不依赖 $r$。换成 $|x|^2$ 后，$\sigma=|x|^{-1}$，任一个含零的对称区间上都不可积；原权平均大于零，因而特征为无穷，不能靠一个更大的有限常数补救。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 在 $E$ 上把 $1$ 分解成 $w^{1/p}\sigma^{1/p'}$，Hölder 给 $|E|^p\le w(E)\sigma(E)^{p-1}\le w(E)\sigma(I)^{p-1}$。由 $A_p$ 条件，$\sigma(I)^{p-1}\le K|I|^p/w(I)$。合并便得到 $w(E)/w(I)\ge K^{-1}(|E|/|I|)^p$。将大区间换成 $2I$，小集合取原区间 $I$，可得 $w(I)/w(2I)\ge K^{-1}2^{-p}$，或等价地 $w(2I)\le2^pK\,w(I)$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 在标准网格的每一层，零都是边界，所以每个二进区间要么只碰到负半轴，要么只碰到正半轴（零点的赋值无关）。负半轴项恒为一；正半轴的各区间继承整条实线幂权 $|x|^{1/2}\in A_2$ 的统一上界。故二进特征有限。跨零的 $(-r,r)$ 却有 $\langle w\rangle_{(-r,r)}=1/2+\sqrt r/3$、$\langle w^{-1}\rangle_{(-r,r)}=1/2+1/\sqrt r$，乘积至少 $1/(2\sqrt r)$，随 $r\downarrow0$ 无界。单一标准网格没有检验到横跨零的这类区间。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** 全区间平均为 $(1\cdot0+1\cdot6+2\cdot1+4\cdot2)/8=2$。左、右两半的平均分别为 $3$ 与 $5/3$。每格取自己的常数、所在半区平均与全区平均的最大值，得 $(3,6,2,2)$。在 $\lambda=2$ 时，严格超阈值的只有前两格，质量合计 $2$，其 $h$ 积分为 $6$；因此 $\lambda\mu(E_\lambda)=4\le6$。后两格的极大值恰等于阈值，不计入严格超水平集。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** $p=3$ 时 $\sigma=s^{-1}$，令 $H=M^\mathcal D_\sigma(f/\sigma)$，则 $G=H^2/s^2$。于是
$$
\|G\|_{L^{3/2}(w)}^{3/2}
=\int (H^2/s^2)^{3/2}s^2\,dx
=\int H^3s^{-1}\,dx
$$
给出 $\|G\|_{L^{3/2}(w)}=\|H\|_{L^3(\sigma)}^2$。同样，$\|f/\sigma\|_{L^3(\sigma)}^3=\int |fs|^3s^{-1}\,dx=\|f\|_{L^3(w)}^3$。从 $(M_{\mathcal D}f)^2\le K M^\mathcal D_wG$ 出发，先用 $r=3/2$ 得常数 $3$，消去平方后是 $\sqrt3$；再用 $r=3$ 得常数 $3/2$。二者相乘，得到 (15.2) 中 $K^{1/2}$ 之前的 $3\sqrt3/2$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** 标准网格每一层都在零处分开，不能容纳跨零的 $I$。因为 $3|I|=3/4$，满足 $2^k>3|I|$ 的最小尺度是 $2^0=1$。在 $\tau=1/3$ 的网格取 $j=-1$，区间为 $[-2/3,1/3)$；在 $\tau=2/3$ 的网格同取 $j=-1$，区间为 $[-1/3,2/3)$。它们都包含 $I$，长度均为 $1$，与 $I$ 的长度之比为 $4$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 在 $(0,1)$，两个平均分别为 $1/(2-\varepsilon)$ 和 $1/\varepsilon$，所以局部特征为 $1/[(2-\varepsilon)\varepsilon]$。又 $\|f_\varepsilon\|_{L^2(w_\varepsilon)}^2=\int_0^1x^{-1+\varepsilon}\,dx=1/\varepsilon$。前章的全局上界给 $[w_\varepsilon]_{A_2}\le C/\varepsilon$，而由从零到 $x$ 的平均，输出范数与输入范数之比至少为 $1/\varepsilon$。若指数改成 $1/2$，右侧至多为固定常数乘 $\varepsilon^{-1/2}$，比准确的比值下界增长得慢，故对充分小的 $\varepsilon$ 失败。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 居中区间都是含 $x$ 的区间，所以 $M_cf\le Mf$。反过来，给定任意含 $x$ 的区间 $I$，以 $x$ 为中心取一个覆盖它的区间 $J$，半径取 $x$ 到两端较大的距离。则 $|J|\le2|I|$，并且 $\langle|f|\rangle_I\le (|J|/|I|)\langle|f|\rangle_J\le2M_c f(x)$；端点禁入时可把 $J$ 放大后取极限。取上确界得到 $Mf\le2M_cf$。这个比较常数不依赖 $w$，故强型有界的充要条件在两版本之间相同；若居中算子能用严格更小的权指数，则普通算子也能，和反例矛盾。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解答 16.1。** 取 $H(z)=\exp((1-z)\log A+z\log B)$，它在闭带的模为 $A^{1-\operatorname{Re}z}B^{\operatorname{Re}z}$，有界，且同时在两边和每个内点取等。若 $A\ne B$ 则非恒定；若 $A=B$，也可取常数。若左边恒为零，右边由闭带有界性可取某个正上界 $B$。三线引理给 $|H(\theta)|\le\delta^{1-\theta}B^\theta$ 对每个 $\delta>0$ 成立，所以 $H$ 在 $0<\theta<1$ 为零，恒等定理延伸到整条开带，再由连续性延伸到闭带。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解答 16.2。** 高斯的变换仍为该高斯，两边待用的范数都有正的有限值。若 $\|\widehat g\|_q\le A\|g\|_p$ 对所有高斯缩放成立，以 $g=f_\lambda$ 代入后得到
$$
\lambda^{-1+1/q+1/p}\le A\|f\|_p/\|\widehat f\|_q.
$$
若左端指数为正就令 $\lambda\to\infty$，若为负就令 $\lambda\to0$，都会矛盾。取 $1/\infty=0$，无穷范数的缩放也正好满足相同公式。反之指数和为 $1$ 只避免了一个尺度矛盾；命题 16.4 的分离频带仍在共轭指数下产生无界比值，$p=\infty$ 的反例见练习 16.5。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解答 16.3。** 直接积分得 $\widehat f(\xi)=\sin(2\pi a\xi)/(\pi\xi)$，在零点连续取值 $2a$。它在原点附近有界，远端模至多为 $1/(\pi|\xi|)$，故对每个 $q>1$ 可积到 $q$ 次方，并是有界函数。对 $q=1$，置 $u=2\pi a\xi$；在每个 $[n\pi+\pi/6,n\pi+5\pi/6]$ 上，$|\sin u|\ge1/2$ 且 $u\le(n+1)\pi$，积分从下由固定常数乘 $1/(n+1)$ 控制，和发散。若 $2\le q\le\infty$，取 $p=q'$，于是 $\|\widehat f\|_q\le(2a)^{1-1/q}$。在 $q=2$ 与 $q=\infty$ 处由 Plancherel 与零点取值得等号。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解答 16.4。** 对圆周上的单函数 $f$ 和有限支撑测试序列 $g$，假定两者的 $p$ 范数为 $1$。用原证明的 $p(1-z/2)$ 同时定义 $f_z,g_z$，但把 $H$ 改为有限和 $\sum_n \widehat{f_z}(n)g_z(n)$。依旧全纯且闭带有界。左边用 $|\widehat{f_z}(n)|\le\|f_z\|_1$ 和 $\|g_z\|_{\ell^1}=1$，右边用[第三章](03_l2_parseval_and_projections.md)的 Parseval 恒等式与 $\|g_z\|_{\ell^2}=1$。第三章若用角坐标，代入角度 $2\pi x$ 即得这里的归一化。三线引理后，对任意有限集合上的单位 $\ell^p$ 测试取上确界即给该集合上的 $\ell^{p'}$ 范数界，扩张有限集合得到整个序列的界。圆周测度为 $1$，在 $L^p$ 逼近也在 $L^1$ 逼近，所以每项系数收敛到原积分，界可推广到所有 $f\in L^p$。取 $f(x)=e^{2\pi i n_0x}$，其 $p$ 范数为 $1$ 且系数是单点的 $1$，说明常数不能变小。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解答 16.5。** 归纳中 $P_r,Q_r$ 的幂为 $0,\ldots,2^r-1$，而乘上 $z^{2^r}$ 后的幂位于 $2^r,\ldots,2^{r+1}-1$，没有重叠，因此得到完整的 $\pm1$ 系数。由 $|A+B|^2+|A-B|^2=2(|A|^2+|B|^2)$，在单位圆上 $|P_r|^2+|Q_r|^2=2^{r+1}$，所以 $|P_r|\le2^{(r+1)/2}$。各调制对应整数平移的互不相交频带，故 $\|\widehat f_r\|_1=2^r\|\psi\|_1$；原函数则有 $\|f_r\|_\infty\le2^{(r+1)/2}\|h\|_\infty$。范数之比从下至少为 $2^{(r-1)/2}\|\psi\|_1/\|h\|_\infty$，趋于无穷。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解答 17.1。** 置 $y=\lambda(x-\alpha)$，位置密度是原密度在 $y\mapsto\alpha+y/\lambda$ 下的推前，中心和方差为 $\alpha+a/\lambda$、$\sigma_x^2/\lambda^2$。Fourier 变换为 $\widehat g(\xi)=\lambda^{-1/2}e^{-2\pi i(\xi-\beta)\alpha}\widehat f((\xi-\beta)/\lambda)$，先在光滑类换元，再按 Plancherel 逼近。因此频率中心、方差为 $\beta+\lambda b$、$\lambda^2\sigma_\xi^2$。记 $Sf(x)=\lambda^{1/2}e^{2\pi i\beta x} f(\lambda(x-\alpha))$；这是等距映射。中心化后 $U_g=\lambda^{-1}SU$、$V_g=\lambda SV$（对后者用弱导数或 Fourier 公式），所以 $C_g=C$。位置和频率的标准差乘积、带协方差的行列式均不变。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解答 17.2。** 取 $t=1/(4\pi s^2)$，并在定理的 Gaussian 中置中心为 $a_0,b_0$。由 Gaussian 二阶矩，$\sigma_x^2=1/(4\pi t)=s^2$；由 $(D-b_0)f=(c+it)(x-a_0)f$，$\sigma_\xi^2=(c^2+t^2)s^2$。于是选
$$
c=\pm\sqrt{r^2/s^2-t^2}.
$$
根号下非负恰是 $sr\ge1/(4\pi)$。严格大于时有两个符号不同的相位参数，等于时只可取零；整体常相位仍自由。构造由定理取等，且已核对两个中心。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解答 17.3。** 归一化因子在方差中抵消。令 $I_k=\int_{\mathbb R}x^{2k}e^{-2\pi x^2}\,dx$。对 $x^{2k-1}$ 和 Gaussian 分部积分得 $I_k=(2k-1)I_{k-1}/(4\pi)$，故 $\sigma_x^2=I_2/I_1=3/(4\pi)$，中心为零。微分高斯的变换给 $\mathcal F(xe^{-\pi x^2})(\xi)=-i\xi e^{-\pi\xi^2}$，所以频率中心为零，方差相同。$f$ 可取实值，$Df=-if'/(2\pi)$ 为纯虚，故 $\operatorname{Re}\langle xf,Df\rangle=0$。标准差乘积为 $3/(4\pi)$，是下界三倍。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解答 17.4。** 位置中心为零，方差为 $(2a)^{-1}\int_{-a}^a x^2dx=a^2/3$。上一章的方波变换给
$$
|\widehat f(\xi)|^2=\frac{\sin^2(2\pi a\xi)}{2a\,\pi^2\xi^2}.
$$
乘 $\xi^2$ 后的积分是常数乘 $\int\sin^2(2\pi a\xi)d\xi$，每个周期有同样正积分，所以无穷。乘 $|\xi|$ 后，令 $u=2\pi a\xi$，在正半轴的每段 $[n\pi+\pi/6,n\pi+5\pi/6]$ 上 $\sin^2u\ge1/4$，从下累加一条发散的调和级数，一阶绝对矩也无穷。频率密度虽为偶函数，但不能据此声称其通常意义下的均值为零：两边的一阶正负矩分别发散。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解答 17.5。** 配方后
$$
\sigma_\xi^2(c)=\sigma_\xi^2-C^2/\sigma_x^2+\sigma_x^2(c-C/\sigma_x^2)^2.
$$
故最优参数是 $C/\sigma_x^2$ 到闭区间 $[-L,L]$ 的最近点，即 $\min(L,\max(-L,C/\sigma_x^2))$，包括 $L=0$ 的唯一可选值。最小方差比无限制时多
$$
\sigma_x^2\bigl(\max(0,|C|/\sigma_x^2-L)\bigr)^2 ,
$$
只有无限制参数本来在区间内才没有损失；该公式也解释了到达限制后为何是平方代价而不是线性代价。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 在 $|z|=1$ 时，$|2-z|^2=5-2(z+\overline z)=5-4\cos\theta$。$P(z)=2-z$ 的根在 $2$，常数项为正，是归一外因子。$|1-2z|^2$ 在圆上同样等于 $5-4\cos\theta$，而此因子的根为 $1/2$。由（18.3），所求圆周平均 $(2\pi)^{-1}\int\log T$ 为 $2\log P(0)=2\log2$；不能将另一因子的常数项代进这个公式。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** $2-2\cos\theta=|1-z|^2$，$5+4\cos\theta=|2+z|^2$，故 $P(z)=(1-z)^2(2+z)$。其常数项二，两个根 $1,-2$ 都不在开单位圆盘中，故这个因子满足唯一的归一条件。在 $z=1$ 的根重数为二；模平方中的 $(2-2\cos\theta)^2$ 在 $\theta=0$ 首项为 $\theta^4$，另一因子在那里为九，故 $T$ 的零阶为四。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** 圆上 $\operatorname{Re}(c_1z)$ 的最小值是 $-|c_1|$，故条件为 $c_0\ge2|c_1|$。若 $c_1=0$，取 $P=\sqrt{c_0}$，包括全零情形。若 $c_1\ne0$，置
$$
A=\sqrt{\frac{c_0+\sqrt{c_0^2-4|c_1|^2}}2},\qquad P(z)=A+\frac{c_1}{A}z.
$$
$A^2$ 是 $x^2-c_0x+|c_1|^2=0$ 的较大实根，故 $A^2+|c_1|^2/A^2=c_0$，正频率系数恰是 $c_1$。因 $A^2\ge |c_1|$，其根模 $A^2/|c_1|$ 至少为一。临界 $c_0=2|c_1|$ 时恰落在圆上，仍是允许的归一外因子。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 展开为 $3/2+2\cos\theta+\frac12\cos(2\theta)$。零次部分和是 $3/2$，一次部分和是 $3/2+2\cos\theta$，在 $\theta=\pi$ 为 $-1/2$，不再非负。两者平均为 $3/2+\cos\theta$，最小值 $1/2>0$。第一种做法直接丢掉高频，第二种还把一次频率减半；后一种在一般情形对应以非负 Fejér 核平均，而非直接截断。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 在单位圆上 $|z-\alpha|=|1-\overline\alpha z|$。将圆内根 $1/2$ 的因子换成 $1-z/2$；另外两个因子可写为 $z-3=-3(1-z/3)$、$z-i=-i(1+iz)$。取总常数的模，得到
$$
P(z)=3(1-z/2)(1-z/3)(1+iz).
$$
其根为 $2,3,i$，都不在开圆盘内，圆上模平方仍为 $T$，常数项为三，确为归一外因子。原 $|Q(0)|=(1/2)\cdot3\cdot1=3/2$。圆内根被反射出去而圆上模长保留，常数项绝对值随之增倍。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** $G=\left(\begin{smallmatrix}1&u\\\overline u&1\end{smallmatrix}\right)$ 半正定恰在 $|u|\le1$ 时。写 $u=r\xi$、$0\le r\le1$、$|\xi|=1$（若 $u=0$ 可任取 $\xi$）。测度
$$
\frac{1+r}{2}\delta_\xi+\frac{1-r}{2}\delta_{-\xi}
$$
总质量一，第一矩为 $r\xi=u$。当 $r=1$，矩阵奇异且表示唯一，即单点 $\delta_\xi$；当 $r<1$，矩阵正定，命题 19.2 给出不同表示。仅展示两点构造不意味着所有表示都必须是这种对径两点形式。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** $G=\left(\begin{smallmatrix}1&0&s\\0&1&0\\s&0&1\end{smallmatrix}\right)$，特征值为 $1,1+s,1-s$。所以 $|s|<1$ 的最少原子数为三，$s=\pm1$ 时为二。设 $|s|<1$，选 $\cos\theta=x=-(1+s)/2\in(-1,0)$，在 $1$ 给权 $-x/(1-x)$，在 $e^{i\theta},e^{-i\theta}$ 各给权 $1/[2(1-x)]$。三权严格正，总和一，第一矩为零。第二矩为
$$
\frac{-x+2x^2-1}{1-x}=-2x-1=s.
$$
若 $s=1$，取 $\pm1$ 上各半权；若 $s=-1$，取 $\pm i$ 上各半权。两个端点均奇异，由命题 19.2 表示唯一。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** $G=I$，最少原子数 $n+1$。任一恰有这么多原子的表示，在其 $L^2(\mu)$ 中使 $1,z,\ldots,z^n$ 成为正交规范基。乘 $z$ 是酉算子，将前 $n$ 个基向量送到后 $n$ 个，所以最后一个 $z^n$ 的像 $z^{n+1}$ 必是常函数的模一倍数，即 $z^{n+1}=\xi$ 在全部原子上成立。正好有 $n+1$ 个不同原子，因此用尽了这个方程的全部根。等权测度在这些根上的 $k$ 次矩为零（$1\le k\le n$，由单位根求和），且总重一。给定这些点时，前 $n+1$ 个矩由 Vandermonde 可逆性唯一确定权重，因此所有最少原子表示都只能是等权。反过来这类旋转等权测度确实满足全部读数，包括 $n=0$ 的单点情形。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 此时 $G=\left(\begin{smallmatrix}1&1&0\\1&1&1\\0&1&1\end{smallmatrix}\right)$。对 $a=(1,-2,1)$，计算 $a^*Ga=1+4+1-4-4=-2$，故不半正定。另一个核对是，若有表示，$\int|1-z|^2\,d\mu=2-2\operatorname{Re}m_1=0$，故质量全在 $z=1$，此时必有 $m_2=1$，与所给零矛盾。各矩单独模长受控，没有检查这些矩彼此是否兼容。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 将 $a=(i,-1-i,1)$ 代入 $G$ 可逐行得 $Ga=0$。它对应 $p(z)=z^2-(1+i)z+i=(z-1)(z-i)$，因此任一表示都只能在 $1,i$ 两点上。写权重 $w_1,w_i$，由 $w_1+w_i=1$ 和 $w_1+iw_i=(2+i)/3$ 得 $w_1=2/3,w_i=1/3$。第二矩为 $2/3-1/3=1/3$，故这两点和权重确为正表示。由不同两点各有正权重，相关 Gram 矩阵秩为二，所以不能再压为单点。

</div>
