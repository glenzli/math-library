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


## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解。** $I=J$ 时 $h_J$ 的均值为零，平均绝对值为 $|J|^{-1/2}$。若 $I$ 真包含 $J$，均值仍为零，平均绝对值为 $|J|^{1/2}/|I|\le|J|^{-1/2}$。若 $I$ 是 $J$ 的严格子区间，则完全落在一侧半区间内，$h_J$ 为常数；若 $I$ 与 $J$ 不交则恒为零。由于二进区间只有这些相对位置，半范数恰为 $|J|^{-1/2}$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解。** 因 $\Pr(b=j)=2^{-j-1}$，对几何级数求一、二次导得到 $\mathbb E b=1$、$\mathbb E b^2=3$，故 $\mathbb E(b-1)^2=2$。因 $b$ 取非负整数，$(1-b)_+$ 只在 $b=0$ 时等于一，故其均值为 $1/2$。又 $b-1$ 的均值为零，正负部均值相等，得到 $\mathbb E|b-1|=1$。每个左端点为零的二进区间上，缩放后的分布只加一个常数，平均振荡仍为一；其它二进区间上函数恒定。因此半范数恰为一。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解。** 逐层求和给
$$
\int_{I_0}e^{\alpha b}=\tfrac12\sum_{j=0}^\infty(e^\alpha/2)^j
=\frac1{2-e^\alpha}
$$
当且仅当 $\alpha<\log2$ 时有限；达到阈值时各项不趋零，超过后更发散。因 $b\ge0$ 且平均值为一，有 $b-1\le|b-1|\le b+1$。当 $\alpha>0$，$e^{\alpha|b-1|}$ 与 $e^{\alpha b}$ 只差上下两个常数倍，故也恰在 $0<\alpha<\log2$ 有限。可用的指数区间非空，但并不覆盖任意指数。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解。** 设 $\kappa=\log2/(4M)$；若 $M=0$ 结论直接成立，否则
$$
\frac1{|I|}\int_I|b-b_I|^2
\le4\int_0^\infty t\,e^{-\kappa t}\,dt
=\frac4{\kappa^2}=\frac{64M^2}{(\log2)^2}.
$$
若 $m_I\ge b_I$，在 $\{b\ge m_I\}$ 上偏差至少为 $m_I-b_I$，而这一区域至少占半个区间。故 $M\ge(m_I-b_I)/2$。若 $m_I\le b_I$，在 $\{b\le m_I\}$ 上作同样的估计，得到 $|m_I-b_I|\le2M$。中位数和平均值可不同，但差由同一个振荡尺度控制。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解。** 极大区间总长度至多 $|I|/\rho$，而父区间比较说新旧基准相差至多 $2\rho M$。在停止后的好区上偏差至多 $\rho M$。因此第 $k$ 代外，偏差严格小于 $2\rho k M$；第 $k$ 代总长度至多 $\rho^{-k}|I|$。取 $k=\lfloor t/(2\rho M)\rfloor$ 可得
$$
|\{|b-b_I|>t\}|
\le \rho \exp\!\left(-\frac{\log\rho}{2\rho}\frac tM\right)|I|.
$$
函数 $(\log\rho)/(2\rho)$ 的导数为 $(1-\log\rho)/(2\rho^2)$，故本构造中衰减率在 $\rho=e$ 最大，为 $1/(2e)$。同时前面的系数也变成 $e$，而且这种优化只针对所用的停止策略。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解。** 对深度不超过 $n$ 的 $J$，其中深度 $n$ 的子区间恰分割 $J$，总 $a$ 权为 $|J|$；对更深的 $J$ 则没有非零项。因此 Carleson 常数是一。对每个深度 $n$ 的区间，Cauchy–Schwarz 给 $|I||f_I|^2\le\int_I|f|^2$；相加得最佳常数至多一。取 $f=1_{I_0}$ 时相等，故不能再减小。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解。** 若 $J$ 不在这条左侧嵌套链上，它不可能包含任何 $I_k$：若包含 0，就必须是某个 $I_k$。对 $J=I_m$，权的和为 $\sum_{k\ge m}2^{-k}=2|I_m|$，故 $A=2$。取 $f=1_{I_0}$，左边为 $\sum_{k\ge0}2^{-k}=2$，右侧的 $\|f\|_2^2=1$。所以最佳嵌入常数至少为二，这里并未断言它恰好等于二。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解。** Haar 正交性使 $b_I^{\mathrm H}$ 仅在 $I=J$ 处非零，且等于一，所以 $\Pi_b f=f_J h_J$，是秩一算子。平均泛函范数为 $|J|^{-1/2}$，由 Cauchy–Schwarz 给上界并在 $|J|^{-1/2}1_J$ 处取等；输出的 $h_J$ 是单位向量，因此算子范数恰为这个值。由 (21.3)，$J$ 的每个祖先 $K$ 的平均平方振荡为 $1/|K|$，其余区间为零。上确界在 $K=J$ 取得，故 $M_2=|J|^{-1/2}$，正好达到命题 21.2 的下界。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解。** 非零项只能在 $I_k=[0,2^{-k})$，其它二进区间上 $b$ 恒定。$I_k$ 的右半上 $b=k$，左半上平均为 $k+2$；归一 Haar 系数为 $\tfrac12|I_k|^{1/2}((k+2)-k)=|I_k|^{1/2}$。故平方系数就是第 21.2 题的 Carleson 序列，常数为二，$M_2=\sqrt2$。命题 21.2 给 $\sqrt2\le\|\Pi_b\|_{2\to2}\le2\sqrt2$。这个例子中作为符号的函数点态无界，却拥有有界的二进副乘积。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解。** 取 $f=1_{I_0}$，所有 $f_I$ 都等于一，$\|f\|_2^2=1$。于是 Haar 正交性给
$$
\|\Pi_{b^{(N)}}f\|_2^2=\sum_{k=0}^N\sum_{I\text{ 深度 }k}|I|=N+1 .
$$
所以 $\|\Pi_{b^{(N)}}\|_{2\to2}\ge\sqrt{N+1}$。归一化后逐个系数均不超过一，只检查了每个顶点；实际在根 $I_0$ 下的每层贡献一份能量，Carleson 量恰可累到 $N+1$。这正是不能用逐项界替换子树界的原因。

</div>


## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** $a$ 支撑在 $I$，均值为零，且 $\|a\|_2=|I|^{-1/2}$，故是原子。因 Haar 系统正交，唯一非零系数为 $c_I(a)=|I|^{-1/2}$。因此 $Sa=|I|^{-1}1_I$，积分为一。原子范数至多一，而 (22.3) 的下界给至少一，所以它正好为一。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 两个 Haar 项都在 $I$ 内且均值为零。正交性给 $\|a\|_2^2=2/(2|I|)=|I|^{-1}$。于是
$$
 (Sa)^2=\frac{1}{2|I|^2}1_I+\frac{1}{2|I||J|}1_J
       =\frac{1}{2|I|^2}(1_I+2\,1_J).
$$
在 $J$ 上 $Sa=\sqrt{3/2}/|I|$，在 $I\setminus J$ 上 $Sa=1/(\sqrt2|I|)$。两部分长度相同，积分为 $(\sqrt3+1)/(2\sqrt2)<1$。一个平方原子不保证平方函数积分恰好达到其上界。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** 对 $j<N$，区间 $I_j=[0,2^{-j})$ 的 Haar 函数在 $I_N$ 上恒为 $2^{j/2}$，故 $c_{I_j}(f_N)=2^{j/2}$；其他 Haar 系数为零，因为对应区间要么不交、要么被包含在 $I_N$ 内而平均抵消。在 $I_k\setminus I_{k+1}$（$0\le k<N$）上，
$$
 Sf_N=\left(\sum_{j=0}^k4^j\right)^{1/2}
      =\sqrt{(4^{k+1}-1)/3},
$$
在 $I_N$ 上取 $k=N-1$ 的值。每个环段的长度为 $2^{-k-1}$，该段的积分介于 $1/2$ 和 $1/\sqrt3$；最内区间再贡献一个有界正量，故总积分正比于 $N$。原来的 $L^1$ 范数却是 $2^N|I_N|=1$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** $Sf=3$ 在 $J$ 上，$Sf=1$ 在右半区间。故 $\Omega_{-1}=I_0$、$\Omega_0=\Omega_1=J$、$\Omega_2=\varnothing$。根区间 $I_0$ 在 $\Omega_{-1}$ 的密度为一、在 $\Omega_0$ 的密度恰好一半，故 $I_0\in\mathcal B_{-1}$，其极大区间为自己。$J$ 在 $\Omega_1$ 密度为一、在 $\Omega_2$ 为零，故 $J\in\mathcal B_1$；由于其父区间在 $\Omega_1$ 恰好一半，$J$ 自己是极大区间。$\mathcal B_0$ 没有这两个系数中的任一个。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** 对支撑在 $I$ 的原子，若平均窗口比 $I$ 大，则含有它的窗口上积分为零，其余窗口与 $I$ 不交，所以 $E_N a=0$。若平均窗口不大于 $I$，所有非零平均仍支撑在 $I$，总积分保持为零，且条件平均的 $L^2$ 收缩保证平方范数不超过原值。常量原子保持不变。因此 $E_N$ 将每个原子送到零或一个原子；对任一表示保持系数不变再取下确界，就得所需结论。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 全区间平均是 $c$。若 $I$ 包含 $J$，该区间内的平方振荡平均为 $|\alpha|^2/|I|$，因为 Haar 项平均为零且平方范数为一。若 $I$ 严格包含于 $J$，它落在某半区间内，函数为常量；若 $I$ 与 $J$ 不交也为常量。最大振荡在 $I=J$ 取到，所以对偶范数精确为 $\max\{|c|,|\alpha|/\sqrt{|J|}\}$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 在 $I_k$ 中，祖先层 $j<k$ 为常值，不贡献振荡；$j\ge k$ 的 Haar 函数均值为零且正交。故平方振荡为 $\sum_{j=k}^{N-1}2^{-j}/2^{-k}=2(1-2^{-(N-k)})$（$k\ge N$ 时为零）。不在链上的区间振荡也为零。因此最大在根，$[g_N]_{2,d}=\sqrt{2(1-2^{-N})}$。积分 $\int u_n g_N$ 是 $g_N$ 在 $I_n$ 上的平均；祖先层各加一，其余层各加零，得到 $\min(n,N)$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 正交性给 $\sum_j\||I_j|^{1/2}h_{I_j}\|_2^2=\sum_j2^{-j}=2$，故存在 $L^2$ 极限。平均为零；对每个固定二进区间，局部均值与振荡平方范数可随 $L^2$ 极限传递，所以上题的统一上界给 $[g]_{2,d}\le\sqrt2$。在 $I_k\setminus I_{k+1}$ 上，$j<k$ 各项为一，第 $k$ 项为负一，以后各项为零，故 $g=k-1$ 几乎处处。每一环段有正测度且 $k$ 可任意大，所以本性无界。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 上一章已求得 $u_N$ 在 $I_j$ 的 Haar 系数为 $2^{j/2}$（$j<N$）。在环段 $I_k\setminus I_{k+1}$ 上，$j<k$ 的乘积 $c_{I_j}(u_N)h_{I_j}$ 为 $2^j$，第 $k$ 项为 $-2^k$，剩下为零。翻转后相加得
$$
 Tu_N=\sum_{j<k}(-2)^j-(-2)^k=\frac{1-4(-2)^k}{3}.
$$
其绝对值至少为 $2^k$，乘环段长度 $2^{-k-1}$ 即得每段至少 $1/2$，所以 $\|Tu_N\|_1\ge N/2$。输入的 $L^1$ 范数始终为一，故无统一 $L^1$ 界；而其 Hardy 范数不是一，平方函数前后受同一尺度量控制，故不与 Hardy 有界性矛盾。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 对 $|x|>2$，对 $t$ 直接积分：
$$
 \begin{aligned}
 H(1_{[0,1)})(x)&=\frac1\pi\log\left|\frac{x}{x-1}\right|
                   =\frac{1}{\pi x}+O(|x|^{-2}),\\
 H(1_{[0,1/2)}-1_{[1/2,1)})(x)
                &=\frac1\pi\log\left|\frac{x(x-1)}{(x-1/2)^2}\right|
                   =-\frac{1}{4\pi x^2}+O(|x|^{-3}).
 \end{aligned}
$$
第二个式子中分子正好是分母减 $1/4$，故没有 $1/x$ 项。第二个输入的两半区间质量相消、平方范数为一，是支撑在 $I_0$ 的零均值平方原子；第一个输入则是常量原子，未提供这种抵消。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 若 $I\subset J$，则 $E_I\subset I\subset J$。由于这些 $E_I$ 两两不交，
$$
 \sum_{\substack{I\in\mathcal S\\I\subset J}} |I|
   \le \eta^{-1}\sum_{\substack{I\in\mathcal S\\I\subset J}} |E_I|
   \le \eta^{-1}|J|.
$$
区间本身的重叠不参与第二个不等式；使用不交的是它们留下来的集合。如果族无限，可先对有限子族计算，再令有限子族递增。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** $\langle f,h_Q\rangle=|Q_l|/\sqrt{|Q|}=\sqrt{|Q|}/2$，故配对 $\Lambda_Q=|Q|/4$；而 $\langle|f|\rangle_Q=\langle|g|\rangle_Q=1/2$，所以仅有顶区间的形式也是 $|Q|/4$。每个真子区间的两个平均至多为一，但阈值四倍于顶区间平均，即二，因此没有任何坏区间。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 两类停止区间的总长度各至多 $|Q|/A_f$ 和 $|Q|/A_g$，故可取 $\eta=1-A_f^{-1}-A_g^{-1}$。由父区间未超阈值，改均值后的函数分别有上确界界 $2A_f\langle|f|\rangle_Q$ 和 $2A_g\langle|g|\rangle_Q$，它们的 $L^1$ 范数又都不增加。因此局部 $L^2$ 范数的乘积上界为 $2\sqrt{A_fA_g}|Q|\langle|f|\rangle_Q\langle|g|\rangle_Q$。固定 $\eta$ 时，两个倒阈值的和为 $1-\eta$，由算术—几何平均，其乘积在二者相等时最大，故 $A_fA_g$ 在 $A_f=A_g=2/(1-\eta)$ 时最小。对应常数为 $4/(1-\eta)$，例如 $\eta=1/2$ 给八。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 若 $I$ 不包含于 $P$，二进性使它们或不交，或满足 $P\subsetneq I$。不交时改值不进入 Haar 系数积分；严格包含时 $P$ 完全落在 $I$ 的某个半边，所以 $h_I$ 在 $P$ 上常值。改均值保持 $\int_P f$，故不改变这一 Haar 系数。$I=P$ 时 $h_P$ 在 $P$ 上由正负两半组成，不为常数；例如取 $f=h_P$，其平均为零、原系数为一，而在 $P$ 上改成平均后，该系数变为零。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 不能。对任意固定有限族，取 $J$ 的长度小于族中每个区间，且 $J\subset Q_0$，并可使 $|J|$ 任意小。取 $f=g=h_J$、只让 $J$ 的乘子为一。配对为 $1$。族中每个 $I$ 要么不交，要么包含 $J$；在后一种情形，$\int_I |h_J|=\sqrt{|J|}$。于是
$$
   \mathcal A_{\mathcal S}(h_J,h_J)
       = |J|\sum_{\substack{I\in\mathcal S\\J\subset I}} |I|^{-1}
       \le |J|\sum_{I\in\mathcal S}|I|^{-1}\longrightarrow0 .
$$
所以任何事先固定的有限族配合固定常数均无法给出所有这些配对的界。这并不排除对每一对输入及变换重新选出一份稀疏族。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 由无权积分作配对的 Cauchy–Schwarz，
$$
 |\langle f,h_I\rangle|\le\|f\|_{L^2(w)}\|h_I\|_{L^2(\sigma)}.
$$
取 $f=\sigma h_I$ 可达，此时系数为 $\|h_I\|_{L^2(\sigma)}^2$，输入范数为 $\|h_I\|_{L^2(\sigma)}$。又输出是系数乘 $h_I$，故算子范数恰为 $\|h_I\|_{L^2(w)}\|h_I\|_{L^2(\sigma)}=\sqrt{w(I)\sigma(I)}/|I|$；等式来自 $|h_I|^2=\mathbf1_I/|I|$。所有这些范数一致有界于 $C$，等价于 $[w]_{A_2}\le C^2$，但是单区间范数的下界本身还不是线性阶。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 在有限层，仍有 $\ell\,\nu\{M_\nu F>\ell\}\le\int_{\{M_\nu F>\ell\}}|F|\,d\nu$。两边乘 $p\ell^{p-2}$，对 $\ell>0$ 积分；左边按层积分是 $\|M_\nu F\|_p^p$。右边交换积分得
$$
 \int |F|\!\left(\int_0^{M_\nu F}p\ell^{p-2}\,d\ell\right)d\nu
     =\frac p{p-1}\int |F|(M_\nu F)^{p-1}\,d\nu .
$$
Hölder 给 $\frac p{p-1}\|F\|_p \|M_\nu F\|_p^{p-1}$。非零时约掉相应次幂，零时不等式自动成立。对层数作单调极限，保留相同常数。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 必须先有 $\int_0^1 x^\gamma dx$ 与 $\int_0^1 x^{-\gamma}dx$ 都有限，正好要求 $-1<\gamma<1$。在这一范围左端区间 $(0,r)$ 的平均乘积为
$$
    \frac{r^\gamma}{1+\gamma}\frac{r^{-\gamma}}{1-\gamma}
          =\frac1{1-\gamma^2}.
$$
其他 dyadic 区间 $(j2^{-k},(j+1)2^{-k})$ 的 $j\ge1$，最大和最小的 $x$ 至多相差因子二，故该区间 $w$ 的最大值与最小值之比至多 $2^{|\gamma|}$。两平均乘积不大于这一比值，因为逆权平均至多是 $1/\inf_I w$。因此此范围确实满足 $A_2$，越界时左端就失败。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 仍记 $q=2^{1-\beta}$、$D=(q-1)/\beta$。对 $m\le N$，去掉乘子的交替符号后，正的祖先项与第 $m$ 层的负项给
$$
      D\left(\sum_{k=0}^{m-1}q^k-q^m\right)
             =\frac{(2-q)q^m-1}{\beta}.
$$
而在 $m>N$ 的环上，各活跃 Haar 项全为正，值是 $(q^{N+1}-1)/\beta$。由于 $(2-q)/\beta=2(1-2^{-\beta})/\beta\le2\log 2$，在 $m\le N$ 的环上，随 $q^m$ 增长的系数已无 $\beta^{-1}$ 放大；那里 $q^m\le f(x)$，剩下的常数项只用 $\|\mathbf1\|_{L^2(w)}\le1$ 控制。遗漏的近零尾上，平方积分至多
$$
   \beta^{-2}q^{2(N+1)}\,\frac{2^{-(N+1)(1+\alpha)}}{1+\alpha}
                   \le \beta^{-2}.
$$
因此用 $\|f\|_{L^2(w)}=\beta^{-1/2}$ 归一后，这个同号版本在所测函数上只有 $O(\beta^{-1/2})$ 上界，而正文交替版本有 $\beta^{-1}$ 下界。交替符号避免了最后一层的负 Haar 半面与祖先和之间原来的抵消。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 二进阶梯函数（取常数与有限 Haar 和）在 $L^2(w)$ 中稠密：有限测度 $w\,dx$ 上的连续函数可在范数中逼近一般平方可积函数；连续函数再由细二进分割上的阶梯函数一致逼近。连续函数的范数稠密性也可由测度的内外正则性先逼近集合指示函数、再逼近简单函数得到。对每个有限 Haar 和，$T_N$ 当 $N$ 覆盖全部非零系数后不再变化。对一般 $f$，取近似阶梯函数 $s$，由 (25.2) 对所有 $M,N$ 有
$$
 \|T_N f-T_M f\|_{L^2(w)}
 \le 128[w]_{A_2}\|f-s\|_{L^2(w)}+\|T_N s-T_M s\|_{L^2(w)} .
$$
先使第一项小，再让 $M,N$ 覆盖 $s$ 的深度，第二项为零，故构成 Cauchy 列。完备性给极限，而单个 $T_N$ 的统一界 $64[w]_{A_2}$ 在范数极限中保持。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 改为 $(bK)^{-j}$ 后，第 $j$ 项范数至多 $b^{-j}\|h\|$，故总体不超过 $b/(b-1)\|h\|$。次可加性仍给 $M(Rh)\le bK(Rh-h)\le bK Rh$，所以特征不超过 $bK$。让 $b\downarrow1$ 确实使极大控制更紧，却使几何和的范数损失发散；两个目标不能这样同时改善。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** $\alpha\le-1$ 时零点附近不可积，首先就不属于权重。$\alpha>0$ 时在跨零区间上的平均为正，而本质下界为零，故不在 $A_1$。当 $-1<\alpha\le0$，对 $x\ne0$ 与包含它的区间 $I$，记长度 $\ell$。若 $\ell\le |x|/2$，区间上 $|y|\ge|x|/2$，故平均不超过 $2^{-\alpha}|x|^\alpha$。若 $\ell>|x|/2$，则 $I\subset[-3\ell,3\ell]$，平均不超过 $2\cdot3^{1+\alpha}\ell^\alpha/(1+\alpha)\le C_\alpha|x|^\alpha$。所以 $M u\le C_\alpha u$ 几乎处处。若 $-1<\alpha\le0$，取 $u=w,v=1$；若 $0<\alpha<p-1$，取 $u=1,v(x)=|x|^{-\alpha/(p-1)}$。两例都满足 $w=u v^{1-p}$，且各因子为 $A_1$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 对偶权是 $\sigma=w^{-1/(p-1)}=v u^{1-p'}$，即把两个 $A_1$ 因子的角色交换。又 $\sigma^{-1/(p'-1)}=w$，故对每个区间
$$
 \langle\sigma\rangle_I\langle w\rangle_I^{p'-1}
       =\left(\langle w\rangle_I
                    \langle\sigma\rangle_I^{p-1}\right)^{1/(p-1)} .
$$
正指数幂与取上确界交换，得到所求精确特征关系。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 端点 $\theta=0,1$ 直接成立。中间情形用 Hölder 给
$$
  \langle u^\theta v^{1-\theta}\rangle_I
      \le \langle u\rangle_I^\theta\langle v\rangle_I^{1-\theta}
      \le [u]_{A_1}^{\theta}[v]_{A_1}^{1-\theta}
                     u(x)^\theta v(x)^{1-\theta}
$$
在区间内几乎处处成立。改用本质下界，即验证 (26.1)。局部可积性也由第一步得到，故是可用的权重。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** $p=2$ 时 $\sigma=w^{-1}$，$u=w^{1/2}F$、$v=w^{-1/2}F$。此时
$$
               S F=w^{1/2}M v+w^{-1/2}M u;
$$
第一项的无权 $L^2$ 范数由 $K_w$ 控制，第二项由 $K_\sigma$ 控制，所以可取 $K=K_w+K_\sigma$（两项范数上界均至少一；若只给任意已知正上界可取与一的最大值）。单调迭代令 $SF\le2KF$，分别比较两项即得 $Mv\le2Kv$、$Mu\le2Ku$，两份特征用同一个 $2(K_w+K_\sigma)$ 控制。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** $q'=4/(4-2)=2$，$w=u v^{-3}$，于是 $a=u v^{-2}$、$\mu=v u^{-1}$。用 $U=R(ah)$ 时，$W=U v^{-1}$ 是 $A_2$ 权，因为 $U,v$ 是两份 $A_1$ 权。范数核对为
$$
                 \int |ah|^2\mu
                    =\int (u^2v^{-4})|h|^2(v u^{-1})
                    =\int |h|^2 u v^{-3}.
$$
这也解释了为什么要给极大包络换用不同的 $L^2$ 权。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** $\alpha=\beta=1/2$、$r=(3/2)/(1/2)=3$，$w=u v^{-1/2}$。辅助权 $\mu=u v^{-2}$，输入 $G=v^{1/2}g^{1/2}$ 属于 $L^3(\mu)$，因为 $G^3\mu=g^{3/2}w$。若 $V=RG\ge G$，则 $\Phi=V^2/v$，最后 $W=\Phi^{-1/2}w=u/V$。$u,V$ 都是 $A_1$ 权，故这个商正是 $A_2$ 的 Jones 表示，且 $\Phi\ge g$ 如所需。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 右边函数 $\sum_j|h_j|$ 在 $[1,N+1)$ 为一，故分母为 $N^{1/p}$。对 $x\in[N/4,N/2]$，取从 $x$ 到 $j+1$ 的区间，$j\ge\lceil x\rceil+1$，就有 $Mh_j(x)\ge1/(j+1-x)$；若要求 $x$ 在区间内部，可把端点往左微移再取极限。加总右方至少常数倍 $N$ 个相继区间，得 $\sum_j Mh_j(x)\ge c\log N$。所以分子至少 $c_p N^{1/p}\log N$，比值随项数无界，证明 $q=1$ 不可能保留与项数无关的常数。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 第二十五章对每个 $W\in A_2$ 给 $\|T_\epsilon h\|_{L^2(W)}\le64[W]_{A_2}\|h\|_{L^2(W)}$，常数与有限 Haar 项数及允许的系数无关。取函数对 $(|T_\epsilon h|,|h|)$，以 $p_0=2$ 用外推就得对任意 $w\in A_p$ 的强型界。这里虽是二进变换，外推过程中仍用普通 $M$ 和对每个区间同时成立的 $A_r$ 有界性。因此只知道 $w$ 满足某个网格上的 $A_p$，不足以直接套用本文的普通 $M$ 论证；若改做网格版，就须把极大算子、权重类和包络的构造一起换成同一网格下的版本。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 令 $f_N=\min(f,N)\mathbf1_{[-N,N]}$。因 $w$ 局部可积，每个 $f_N^{p_0}$ 都属于 $L^{p/p_0}(w)$，可合法使用对偶范数读数。虽未假设 $(f_N,g)$ 被列在原来那族函数对中，但对本次选出的任意 $W\in A_{p_0}$，有
$$
       \int f_N^{p_0}W\le\int f^{p_0}W
                \le C_0([W]_{A_{p_0}})\int g^{p_0}W .
$$
所以原假设仍控制所有截断，而且常数不随 $N$ 变化。外推后以单调收敛返回 $f$，这样既证明它的所属空间，也证明范数估计，不是在起步就假定结论有限。

</div>

## 第二十八章

[返回本章](28_hilbert_commutators_bmo_and_analytic_conjugation.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**1.** 换元 $x=a_0+\lambda u$ 给出 $\|U_{a_0,\lambda}f\|_2=\|f\|_2$，反换元提供逆算子。对 Hilbert 截断积分换 $y=a_0+\lambda v$ 后，$dy$ 与分母提供的两个 $\lambda$ 抵消，截断半径变成原半径除以 $\lambda$；主值极限给出 $H U_{a_0,\lambda}=U_{a_0,\lambda}H$。另一方面，
$$
U_{a_0,\lambda}^{-1}M_bU_{a_0,\lambda}=M_{\widetilde b},
\qquad \widetilde b(u)=b(a_0+\lambda u).
$$
因此 $U_{a_0,\lambda}^{-1}T_b U_{a_0,\lambda}=T_{\widetilde b}$，对一般 $b$ 可先在分布形式内换元。对每个 $I$，换元还给出 $\operatorname{osc}_I(\widetilde b)=\operatorname{osc}_{a_0+\lambda I}(b)$；映射 $I\mapsto a_0+\lambda I$ 遍历所有区间，故半范数相等。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**2.** 若 $I$ 在正半轴上的比例是 $\theta$，则 $b_I=\theta$，而
$$
\operatorname{osc}_I(b)=\theta(1-\theta)+(1-\theta)\theta=2\theta(1-\theta).
$$
最大值 $1/2$ 可在任意关于原点对称的区间取得。题给 $v$ 的 $L^2$ 范数为一，且 $bv=0$。在 $1<x<2$，
$$
 T_bv(x)=\frac1\pi\int_{-2}^{-1}\frac{dy}{x-y}
 =\frac1\pi\log\frac{x+2}{x+1}\ge\frac{\log(4/3)}{\pi}.
$$
在长为一的 $I$ 上取 $L^2$ 范数，即 $\|T_b\|_{2\to2}\ge\log(4/3)/\pi$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**3.** 两个局部可积条件分别是 $\alpha>-1$ 和 $-\alpha>-1$，否则在经过原点的区间上所需积分无限大。若 $-1<\alpha<1$，对 $I=(0,r)$，
$$
 \langle |x|^\alpha\rangle_I=\frac{r^\alpha}{1+\alpha},
 \quad
 \langle |x|^{-\alpha}\rangle_I=\frac{r^{-\alpha}}{1-\alpha},
 \quad
 \langle w\rangle_I\langle w^{-1}\rangle_I=\frac{1}{1-\alpha^2}.
$$
对一般 $I$，写 $\ell=|I|$。若到原点距离 $d\ge\ell$，则比值 $\max_{I}|x|/\inf_I|x|\le2$，所以乘积至多 $2^{|\alpha|}$（端点值可用上确界）。若 $d<\ell$，则 $I\subset[-2\ell,2\ell]$。两个积分分别在这个放大区间上估计而仍除以 $\ell$，乘积至多 $16/(1-\alpha^2)$。这给出在所有区间上的一致界。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**4.** 由两次求导，
$$
 S''(0)=M_b^2H-2M_b H M_b+H M_b^2=[M_b,[M_b,H]] .
$$
若 BMO 半范数 $B>0$，圆 $|z|=a/(2B)$ 上的 $S(z)$ 范数已有一致上界。因此 Cauchy 的二阶导数公式给出 $\|S''(0)\|\le 2 C_H C_0^2(2B/a)^2$。若 $B=0$，各交换均为零。在分离的输入输出窗口上，三项对应分子的 $b(x)^2$、$-2b(x)b(y)$ 和 $b(y)^2$；合起来的核为 $(b(x)-b(y))^2/(\pi(x-y))$，不涉及主值。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**5.** 若 $I$ 到原点的距离至少等于 $\ell=|I|$，$\log|x|$ 在 $I$ 上的值域宽度至多 $\log2$，故振荡至多 $\log2$。否则 $I\subset[-2\ell,2\ell]$；减去常数 $\log\ell$ 再缩放，得到
$$
\operatorname{osc}_I(b)
\le 2\langle|\log|x|-\log\ell|\rangle_I
\le 2\int_{-2}^{2}|\log|u||\,du<\infty .
$$
这两个界与 $I$ 无关。对 $(0,r)$，均值是 $\log r-1$，于是平均偏差为 $\int_0^1|\log u+1|\,du$。被积函数绝对值内部在 $u=e^{-1}$ 换号，且不带绝对值的积分等于零。利用原函数 $u\log u$，负部积分的模为 $e^{-1}$，结果是 $2/e$。

</div>

## 第二十九章

[返回本章](29_cmo_closure_and_compact_hilbert_commutators.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**1.** 这个函数由 $0$ 到 $1$，是 Lipschitz 常数为 $1$ 的紧支函数。核非零时 $x,y$ 中至少一个在 $[-1,1]$。在 $|x-y|\le1$ 内有 $|k(x,y)|\le1/\pi$，满足支集条件的区域面积至多 $2\cdot2\cdot2=8$。在 $|x-y|>1$ 内有 $|k(x,y)|\le 1/(\pi|x-y|)$；对一个固定的 $x$，$\int_{|x-y|>1}|x-y|^{-2}\,dy=2$，然后对 $[-1,1]$ 内的 $x$ 积分并交换两个变量，就得到另一个 $8/\pi^2$ 的上界。所以 $\iint|k(x,y)|^2\,dx\,dy\le16/\pi^2$。平方可积核可由有限秩逼近；整条论证只用差商有界，不需要折角处可微。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**2.** 对每个 $I$，若它与 $(0,1)$ 的重叠比例为 $\theta$，偏差是 $2\theta(1-\theta)\le1/2$。长度任意小的原点对称区间可令比例为 $1/2$，故 $\omega_s=1/2$。又有 $\operatorname{osc}_I(b)\le2/|I|$，所以 $\omega_\ell=0$；离 $[-1,1]$ 足够远的区间恒为零，所以 $\omega_f=0$。于是 $\|T_b\|_{\mathrm{ess}}\ge c/2>0$，任何紧算子都不能把范数误差降到这个下界以下。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**3.** 平移后各个支集不相交，和在局部有限，故 $\|b'\|_\infty\le\|\phi'\|_\infty$，小区间缺陷为零。长度为 $L$ 的 $I$ 若碰到一个支集，则该中心在把 $I$ 两侧各加 $1$ 的区间内。若这样的区间含 $m\ge1$ 个中心，其最小可能跨度不小于首 $m$ 个中心的跨度 $2^{m+2}-2^3$，因为相邻间隙随序号单调增大。故 $m\le C\log(L+3)$。由
$$
 \operatorname{osc}_I(b)\le \frac2{L}\int_I|b|
 \le \frac{2 C\|\phi\|_1\log(L+3)}{L}
$$
可见 $\omega_\ell=0$。而平移区间 $(2^{k+2}-1,2^{k+2}+1)$ 在任意远处仍有同一个正偏差 $\operatorname{osc}_{(-1,1)}(\phi)$：非零紧支光滑函数不可能几乎处处是常数。故远处缺陷严格为正。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**4.** 导数界 $|b'|\le1$ 给出小尺度消失。对位于 $[-R,R]$ 外的区间，$b$ 在该半轴与对应常数 $\pm\pi/2$ 的差一致趋零，故远处缺陷为零。在对称区间 $(-L,L)$ 上 $b_I=0$，平均偏差是 $L^{-1}\int_0^L\arctan x\,dx$，由 $\arctan x\to\pi/2$ 得极限 $\pi/2$。为排除在其他长区间得到更大的值，把 $I$ 上的均匀点视作随机点，记 $X=b(x)$，则 Cauchy–Schwarz 不等式给出
$$
 \mathbb E|X-\mathbb EX|\le \sqrt{\mathbb E X^2-(\mathbb EX)^2}\le\pi/2
$$
对所有 $I$ 成立。故所求大尺度缺陷恰为 $\pi/2$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**5.** 加常数既不改变任何区间偏差，也不改变交换子。对光滑紧支 $h$，有 $|\operatorname{osc}_I(b+h)-\operatorname{osc}_I(b)|\le\operatorname{osc}_I(h)$。右边在三类极限里一致趋零，故各缺陷不变。闭包是线性空间，且包含 $h$；在距离的下确界中用 $v-h$ 替换任意 $v\in\mathrm{CMO}$ 后，得到 $d(b+h,\mathrm{CMO})=d(b,\mathrm{CMO})$。最后 $T_{b+h}=T_b+T_h$ 且 $T_h$ 紧，在本性范数的下确界里用 $K-T_h$ 替换 $K$ 就得等号。对常数，半范数本身不变，故距闭包也不变。

</div>

## 第三十章

[返回本章](30_mikhlin_multipliers_and_annular_kernel_bounds.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 对任意 $\lambda>0$，有 $m(\lambda\xi)=m(\xi)$，且 $m$ 在去掉原点后光滑。以 $\xi$ 为变量微分并运用链式法则，
$$
 \partial^\alpha m(\lambda\xi)=\lambda^{-|\alpha|}\partial^\alpha m(\xi).
$$
于是 $|\xi|^{|\alpha|}|\partial^\alpha m(\xi)|$ 等于单位球面上相应方向的导数的模。球面紧，导数连续，故任意固定有限阶都受控。Mikhlin 判据给出所有 $1<p<\infty$ 的界。原点是频率空间的零测集，改变那里不改变 $L^2$ Fourier 乘法，也不改变由稠密类延拓的 $L^p$ 算子。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 记 $m_1(\xi)=e^{-|\xi|^2}$。从 $m_t(\xi)=m_1(\sqrt t\,\xi)$ 得
$$
 |\xi|^{|\alpha|}|\partial^\alpha m_t(\xi)|
 =|\sqrt t\,\xi|^{|\alpha|}|\partial^\alpha m_1(\sqrt t\,\xi)|.
$$
每个 $\partial^\alpha m_1$ 是多项式乘高斯，右侧对所有 $\xi$ 有统一上界，与 $t$ 无关。用归一化高斯 Fourier 公式直接求核，得到 $(4\pi t)^{-d/2}e^{-|x|^2/(4t)}$；它非负且积分恰为一，故 Young 卷积不等式给 $L^p$ 算子范数不超过一。这一计算比导数条件带来的未定常数更精确，还覆盖两个强端点。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 在固定 $\xi\ne0$，只有满足 $2^{j-1}\le|\xi|\le2^{j+1}$ 的有限个 $j$ 能使符号或其导数非零，个数有绝对上界。在这些指标上
$$
 |\xi|^{|\alpha|}|\partial^\alpha\eta(2^{-j}\xi)|
 =|2^{-j}\xi|^{|\alpha|}|\partial^\alpha\eta(2^{-j}\xi)|\le C_\alpha .
$$
逐项乘 $|\varepsilon_j|$ 并相加即得 $M_N(m)\le C_d\sup_j|\varepsilon_j|$。局部有限也给出原点外的光滑性；没有从取遍所有 $j$ 的总和借用绝对可和性。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 令 $u=2^{j_0}r$，则 $1/2<u\le1$。低频部分的和是 $\sum_{j\le j_0}2^j r =2u\le2$。高频部分
$$
 \sum_{j\ge j_0+1}(2^j r)^{-\sigma}
 =(2u)^{-\sigma}\sum_{k=0}^{\infty}2^{-k\sigma}
 \le\frac{1}{1-2^{-\sigma}} .
$$
若 $\sigma=0$，第二个级数的每项上界只剩一个常数，无法把有限频带估计统一到项数无限；这说明该证明需要正的尾指数，不意味着所有临界指数下的乘子都反而无界。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 直接对区间积分（内部作主值）得到
$$
 H 1_{(0,1)}(x)=\frac1\pi\log\left|\frac{x}{x-1}\right|,
 \qquad x\notin\{0,1\}.
$$
靠近 $0$ 或 $1$ 时出现对数无界，故输入虽为有界函数，输出不是 $L^\infty$。对 $x>2$，有 $x/(x-1)=1+1/(x-1)$，并且 $\log(1+s)\ge s/(1+s)$ 对 $s>0$ 成立，故输出至少为 $1/(\pi x)$。其积分在无穷处发散，故输入虽在 $L^1$，输出不在 $L^1$。这不与弱一型界冲突。

</div>

## 第三十一章

[返回本章](31_marcinkiewicz_multipliers_and_interval_projections.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 在 $1<p<\infty$ 中令 $D_\lambda f(x)=\lambda^{1/p}f(\lambda x)$，它在 $L^p$ 是满射等距。Fourier 换元说明 $D_\lambda Q_{(0,1)}D_\lambda^{-1}=Q_{(0,\lambda)}$；再用 $M_a$ 作共轭，把 $(0,\lambda)$ 移成 $(a,a+\lambda)$，而 $M_a$ 同样是满射等距。因此所有非空有界区间投影的算子范数相同。对 $p=2$，其符号是非零的指标函数，Plancherel 给范数至多一，取 Fourier 支集完全在区间内的非零函数得到等号。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 在每个开变差带上 $m$ 都是常函数（负侧为零），所以 $V=0$，且 $\|m\|_\infty=1$。但是相邻正带之间的跳跃模为 $2$。用跨越任意多条相邻频率带的有序点列检验，总变差可以大于任意常数。实轴乘子定理只需各条带内变差一致有限，给出 $\|T_m\|_{p\to p}\le C_p$ 对 $1<p<\infty$ 成立。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 不同的 $I_j$ 落在互不相交的频率带内，故 $\|m\|_\infty\le\sup_j|c_j|$。在每个正带内部，符号至多有两处跃迁，其跃迁的模都是 $|c_j|$；在负带是零。故 $V\le 2\sup_j|c_j|$，从定理读出 $\|T_m\|_{p\to p}\le C_p\sup_j|c_j|$。这一界不包含带宽，也不包含窄带离该二进带端点的距离。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** $m_t$ 是复平面单位圆上的参数曲线，导数的模恒为 $|t|$，因此在 $(2^j,2^{j+1})$ 上的总变差恰为 $|t|2^j$。也可用分段细割时的弧长极限直接得到等号。故 $V=\infty$。另一方面，采用本册这一节的 Fourier 约定，$T_{m_t} f(x)=f(x+t)$，是每个 $L^p$ 上的等距平移，范数为一。乘子条件是充分的，不是必要的，且频率符号越多旋转并不总意味着空间算子越大。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 用有界变差代表。在一条变差带 $J$ 的任一有序分割上，逐项拆差
$$
 m(x_{k+1})n(x_{k+1})-m(x_k)n(x_k)
 =[m(x_{k+1})-m(x_k)]n(x_{k+1})
  +m(x_k)[n(x_{k+1})-n(x_k)] .
$$
取模、相加并求上确界，得到
$$
 \operatorname{Var}_J(mn)\le \|n\|_\infty\operatorname{Var}_J(m)
              +\|m\|_\infty\operatorname{Var}_J(n).
$$
再用 $\|mn\|_\infty\le\|m\|_\infty\|n\|_\infty$ 即证满足定理条件。从组合算子看，$T_{mn}=T_mT_n$ 先在 $L^2$ 成立，再由共用的稠密类延拓；其范数可直接由两个已知 $L^p$ 算子范数相乘。若两个范数都只用变差判据上估计，乘积会出现 $V(m)V(n)$ 项；直接看新符号的变差不需要支付这个二次项。这是比较两个上界，并不陈述哪一个实际算子范数恰好达到。

</div>

<div data-mb-solution="ch31-ex06-answer" data-mb-for="ch31-ex06">

**31.6 题解。** 令 $v_j=a_jP_j f$。逐点有 $\left(\sum_j|v_j|^2\right)^{1/2}\le(\sup_j|a_j|)\left(\sum_j|P_j f|^2\right)^{1/2}$，故由定理 31.4，$v\in L^p(\ell^2)$，且范数被 $C(\sup_j|a_j|)\|f\|_p$ 控制。由于 $\widetilde P_jv_j=v_j$，同一定理的合成界给出 $\sum_j v_j$ 在 $L^p$ 中收敛及所求算子范数上界。

当 $p=2$ 时，由 Plancherel 和支配收敛，这个和就是符号 $m(\xi)=\sum_j a_j\eta(2^{-j}\xi)$ 的 $L^2$ 乘子。对 $\xi\ne0$，非负权重 $\eta(2^{-j}\xi)$ 相加为 $1$，所以 $|m(\xi)|\le\sup_j|a_j|$。在 $|\xi|=2^j$ 时，第 $j$ 项的权重是 $\chi(1)-\chi(2)=1$（这里以半径记径向函数值），其余权重都是零，故 $m(\xi)=a_j$。球面为零测集，单凭这个值无法给本质上确界下界。由于和在远离原点处局部有限，$m$ 在每个这样的频点附近连续，因此对任意 $\delta>0$，有正测度的邻域上 $|m|\ge |a_j|-\delta$。在该邻域内取正有限测度的球 $E$，再由 Plancherel 取 $\widehat f=\mathbf1_E$，便有 $\|T_m f\|_2\ge (|a_j|-\delta)\|f\|_2$。令 $\delta\downarrow0$ 后再取 $j$ 的上确界，得到与上界相同的乘子范数。

</div>

## 第三十二章

[返回本章](32_besov_frequency_bands_and_first_difference_norms.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 对 $|\xi|\le2^{j-1}$，两个截断函数都为一；对 $|\xi|\ge2^{j+1}$，两个都为零。故乘子支撑位于两球之间的闭环带。卷积核的积分等于乘子的零频值，因此
$$
 \int_{\mathbb R^d}k_j(y)\,dy=\chi(0)-\chi(0)=0.
$$
低频块的乘子为 $\chi(\xi)$，其积分为 $\chi(0)=1$，没有零平均。这正是证明高频控制时可减去常数项、而低频项需另用 $\|f\|_p$ 的原因。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 由假设 $h^{-s}\omega_p(f,h)\le Ah^{\beta-s}$。对有限 $q$，
$$
 \left(\int_0^1[h^{-s}\omega_p(f,h)]^q\frac{dh}{h}\right)^{1/q}
 \le A\left(\int_0^1h^{q(\beta-s)-1}\,dh\right)^{1/q}
 =\frac{A}{[q(\beta-s)]^{1/q}}.
$$
因 $\beta>s$ 积分收敛。对 $q=\infty$，$Ah^{\beta-s}\le A$，所以上确界至多 $A$。等价范数还需加 $\|f\|_p$ 控制非齐次低频项。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 使用线段积分公式 $f(x-y)-f(x)=-\int_0^1y\cdot\nabla f(x-\theta y)\,d\theta$，由 Minkowski 与平移等距性得 $\omega_p(f,h)\le h\|\nabla f\|_p$。对于弱导数，先用光滑逼近得到相同界；$p=\infty$ 时可使用光滑卷积和弱星极限，或采用 $W^{1,\infty}$ 的 Lipschitz 代表。于是有限 $q$ 时，
$$
 \|f\|_{B^s_{p,q}}\le C_{d,p,q,s}\left(
 \|f\|_p+[q(1-s)]^{-1/q}\|\nabla f\|_p\right).
$$
当 $q=\infty$，尺度项上界为 $\|\nabla f\|_p$，因此同样有限。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 前段核的索引 $k-j\ge0$，后段核的索引 $j-k\ge1$。当 $s=1/3$ 时，分别有
$$
 \sum_{\ell=0}^\infty2^{-2\ell/3}=\frac1{1-2^{-2/3}},
 \qquad
 \sum_{\ell=1}^\infty2^{-\ell/3}=\frac{2^{-1/3}}{1-2^{-1/3}}.
$$
两者有限，故离散卷积在所有 $\ell^q$ 上有界。当 $s$ 分别趋于一或零时，前者或后者会失去统一可和性，这解释了当前一阶差分证明的指数范围。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 对 $|y|\le1$，原区间与平移区间的对称差长度为 $2|y|$，所以平移差的 $L^p$ 范数为 $(2|y|)^{1/p}$，从而 $\omega_p(f,h)=(2h)^{1/p}$。尺度函数是 $2^{1/p}h^{1/p-s}$。若有限 $q$，其积分有限当且仅当 $s<1/p$；若 $q=\infty$，上确界有限当且仅当 $s\le1/p$。结合 $\|f\|_p=1$ 和定理 32.2 即得分类。临界处是否可积取决于跨尺度指数，而不是单个差分的大小是否有界。

</div>

## 第三十三章

[返回本章](33_besov_critical_embeddings_and_product_bounds.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 临界光滑度为 $d/p=2/4=1/2$。$B^{3/4}_{4,\infty}$ 超过临界值，故嵌入有界连续函数；$B^{1/2}_{4,1}$ 正好临界而第二指标为一，仍成立。$B^{1/2}_{4,2}$ 虽有相同第一和光滑度指数，跨尺度只平方可和，定理 33.3 给其不能统一嵌入 $L^\infty$。因此前两种满足有界连续嵌入，第三种不具该统一界。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 权重的平方和为
$$
 \|(2^{-j/2})_{j\ge0}\|_{\ell^2}
 =\left(\sum_{j=0}^\infty2^{-j}\right)^{1/2}=\sqrt2.
$$
在 Bernstein 界之后的跨尺度求和用 Cauchy–Schwarz 得
$$
 \sum_{j\ge0}2^{-j/2}a_j\le\sqrt2\|(a_j)\|_{\ell^2}.
$$
所以 (33.1) 中由跨尺度累加本身产生的常数为 $\sqrt2$，此外仍有 Bernstein 核对应的常数。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 按构造每个频带至多与固定数量的相邻分解块相交，且临界指数抵消放缩，故
$$
 \|f_M\|_{B^s_{p,2}}\le C\left(\sum_{j=1}^M M^{-1}\right)^{1/2}=C.
$$
但所有选定频带在原点取同一个基函数正值，故
$$
 f_M(0)=\varphi(0)\sum_{j=1}^MM^{-1/2}=\varphi(0)\sqrt M\longrightarrow\infty.
$$
范数统一有界但函数本质上确界无界，因此任何常数 $C$ 都无法建立所假设的临界嵌入。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 在一维，$p=2$ 的临界值为 $1/2$，而 $s=3/4$ 超过临界值且小于一。因此嵌入给 $L^\infty$ 控制，乘积差分估计进一步得到
$$
 \|fg\|_{B^{3/4}_{2,\infty}}\le C\|f\|_{B^{3/4}_{2,\infty}}\|g\|_{B^{3/4}_{2,\infty}}.
$$
若 $s=1/2,q=2$，临界有界性统一控制失败，所以不能直接由本章的两步证明得到乘积代数结论。倘若另外已知两个函数都有界，定理 33.4 的带额外有界范数的乘积估计仍然成立。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** $\Psi(0)=0$ 使 $|\Psi(f(x))|\le L|f(x)|$，故 $\|\Psi\circ f\|_p\le L\|f\|_p$。又
$$
 |\Psi(f(x-y))-\Psi(f(x))|\le L|f(x-y)-f(x)|,
$$
所以 $\omega_p(\Psi\circ f,h)\le L\omega_p(f,h)$。应用差分等价范数得
$$
 \|\Psi\circ f\|_{B^s_{p,q}}\le C_{s,p,q}L\|f\|_{B^s_{p,q}}.
$$
取 $\Psi(t)=\log(1+t)$，它在非负轴的导数为 $1/(1+t)\le1$ 且 $\Psi(0)=0$，所以 $L$ 可取一。这个结论利用了 $0<s<1$ 的差分表征，而不是对高阶导数链式法则做无条件推广。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 两个半区间的长度均为 $1/2$，故积分为零，$L^1$ 范数为一，平方积分也为一，$L^2$ 范数为一。它支撑于长为一的区间，正好满足二次原子界。单原子表示说明 $\|a\|_{\mathrm{at}}\le1$，而一般的 $\|a\|_1\le\|a\|_{\mathrm{at}}$ 给出反向界，故原子范数恰为一。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 若半范数为零，则对每个立方体 $Q$，
$$
 \int_Q|b-b_Q|^2=0,
$$
故 $b=b_Q$ 几乎处处于 $Q$。取嵌套立方体 $Q_j=[-j,j]^d$，相邻立方体交叠于正体积区域，所以两个几乎处处常数必须相等。因为这些立方体覆盖全空间，且可数个零测例外的并还是零测集，得到全空间上同一个几乎处处常数。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 任取区间 $I$，设 $p=|I\cap[0,\infty)|/|I|$。则 $b_I=p$，其平方振荡为
$$
 p(1-p)^2+(1-p)p^2=p(1-p)\le1/4.
$$
任一关于零对称的区间使 $p=1/2$，故半范数恰为 $1/2$。如取 $Q=(-1,1)$，
$$
 a=(b-\tfrac12)\mathbf1_{(-1,1)}
$$
的积分为零，二次范数为 $1/\sqrt2=|Q|^{-1/2}$，且 $\int ba=1/2$，因此配对恰达到半范数。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 令 $I$ 长度为 $L>0$，中心为 $c$。若 $|c|\ge L$，则对 $x\in I$ 有 $1/2\le|x|/|c|\le3/2$。选择常数 $\log|c|$，平方振荡至多 $(\log2)^2$，因真正平均值使平方偏差最小。若 $|c|<L$，则 $I\subset[-3L/2,3L/2]$。选择常数 $\log L$，换元 $x=L v$ 得
$$
 \frac1L\int_I|\log|x|-\log L|^2\,dx
 \le \int_{-3/2}^{3/2}|\log|v||^2\,dv<\infty.
$$
右侧为绝对常数，有限性来自零点附近 $\log^2|v|$ 可积。两类区间的平均偏差都得到统一有界，故 $\log|x|\in\mathrm{BMO}_2$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 换元 $v=\log x$ 得 $\int_e^\infty dx/[x(\log x)^2]=\int_1^\infty v^{-2}dv=1$，故正负部分均有质量一，总积分为零且 $L^1$ 范数为二。

由上一题及引理 34.2，$b_M=\operatorname{clip}_M(\log|x|)$ 有统一的 BMO 半范数。对 $M>1$，在 $e<x<e^M$ 上 $b_M(x)=\log x$，且正尾上 $b_M\ge0$，在 $(0,1)$ 上 $b_M\le0$。所以
$$
 \int b_M f\ge
 \int_e^{e^M}\frac{dx}{x\log x}
 =\log M\longrightarrow\infty.
$$
若 $f\in H^1_{\mathrm{at}}$，定理 34.1 会给出全部积分的统一界 $\|f\|_{\mathrm{at}}\|\log|x|\|_{\mathrm{BMO}_2}$，因为 $b_M$ 有界，原子配对等于普通 $L^1$ 积分。这与发散矛盾。因此零总积分虽必要，却不充分。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 在 $|x-c|\ge2|y-c|$ 时，$|x-y|\ge|x-c|-|y-c|\ge|x-c|/2$，故
$$
 |K(x,y)-K(x,c)|=\frac{|y-c|}{\pi|x-y||x-c|}
 \le\frac{2|y-c|}{\pi|x-c|^2}.
$$
这就是 $d=1,\delta=1,C_1=2/\pi$。类似地若 $|x_0-y|\ge2|x-x_0|$，则 $|x-y|\ge|x_0-y|/2$，所以
$$
 |K(x,y)-K(x_0,y)|
 \le\frac{2|x-x_0|}{\pi|x_0-y|^2}.
$$
两侧适用相同 Hölder 常数。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 因 $|y-c|\le\ell/2$ 且 $\|a\|_1\le1$，定理 35.1 的直接计算给出
$$
 |Ha(x)|\le \frac{\ell}{\pi|x-c|^2}
 \qquad(|x-c|\ge2\ell).
$$
对两侧远区积分，
$$
 \int_{|x-c|\ge2\ell}|Ha(x)|\,dx
 \le\frac{2\ell}{\pi}\int_{2\ell}^\infty r^{-2}\,dr
 =\frac1\pi.
$$
这个界不依赖于区间的长度，正是原子缩放归一化的结果。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 对 $x>1$，
$$
 H\mathbf1_{(0,1)}(x)
 =\frac1\pi\int_0^1\frac{dy}{x-y}
 =-\frac1\pi\log(1-1/x).
$$
由 $\log(1-u)=-u+O(u^2)$，得到 $H\mathbf1_{(0,1)}(x)=1/(\pi x)+O(x^{-2})$。因此在充分大的正实点，其绝对值至少为 $1/(2\pi x)$。这个下界在正无穷远的积分发散，故输出不属于 $L^1$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 两个半区间的积分分别给出 $\log|x|-\log|x-1/2|$ 与 $\log|x-1/2|-\log|x-1|$，相减并除 $\pi$。对 $x>1$ 可写成
$$
 Ha(x)=\frac1\pi\log\left(1-\frac{1}{4(x-1/2)^2}\right)
       \sim-\frac1{4\pi x^2}.
$$
当 $x$ 落在某个开半区间内部时，按主值积分定义在 $y=x$ 两侧等距离截去，两个 $\log\varepsilon$ 项相消，得到同一个对数表达式。因此在 $0,1/2,1$ 附近只出现有限个 $\log|x-a_0|$ 型奇性，而 $\int_0^\varepsilon|\log t|\,dt<\infty$；这些局部奇点也是可积的。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 对 $f\in L^\infty\cap L^2$ 与任意原子 $a$，由伴随性质，
$$
 \left|\int (Tf)a\right|
 =\left|\int f\,T^*a\right|
 \le3\|f\|_\infty.
$$
由定理 34.1 中选取局部最优原子的计算，$Tf$ 的 BMO 半范数恰等于全部原子配对绝对值上确界。因此有 $\|Tf\|_{\mathrm{BMO}_2}\le3\|f\|_\infty$。一般有界 $f$ 不一定平方可积，但有限原子和上的积分泛函 $g\mapsto\int fT^*g$ 由题给原子界连续延拓到 $H^1_{\mathrm{at}}$，其范数同样至多 $3\|f\|_\infty$。然后用定理 34.1 得到唯一的模常数 BMO 代表作为输出。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 精确积分为
$$
 \int_0^L e^{i\lambda x}\,dx=\frac{e^{i\lambda L}-1}{i\lambda},
$$
其模长为 $2|\sin(\lambda L/2)|/\lambda$。相位斜率恒为 $1$，式（36.1）给 $2/\lambda$。令 $\lambda_j=(2j+1)\pi/L$、$j=0,1,2,\ldots$，则正弦模长为 $1$，所以每个这样的频率都取到上界。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 因 $\phi''(x)=1$，直接取 $\sigma=1$，式（36.3）给
$$
 \left|\int_{-1}^{2}e^{i\lambda(x-c)^2/2}\,dx\right|
 \le\min\{3,4\sqrt2/\sqrt{\lambda}\}.
$$
一阶低斜率区间是 $[c-\delta,c+\delta]\cap[-1,2]$。$c$ 在区间内时它包含驻点且可能有两侧补区间；$c$ 移到区间外以后它可能被截短、甚至为空。无论怎样，低斜率区间长度不超过 $2\delta$，其补集至多两段，且曲率下界始终是 $1$，所以统一上界无须改变。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** $\psi_\lambda'(y)=a+b\cos(\lambda y)$，介于 $a-|b|$ 和 $a+|b|$ 之间，故严格递增。由于整周期的正弦在两端为零，$\psi_\lambda([0,2\pi])=[0,2\pi a]$，逆相位的斜率至少为 $1/(a+|b|)$。换元给
$$
 \int_0^{2\pi a} e^{i\lambda\phi_\lambda(x)}dx
 =\int_0^{2\pi}(a+b\cos(\lambda y))e^{i\lambda y}dy
 =b\pi.
$$
最后等式利用 $\cos(\lambda y)e^{i\lambda y}=(1+e^{2i\lambda y})/2$，非零整频模式积分为零。只要 $b\ne0$，得到一个不随 $\lambda$ 衰减的读数。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 分部积分得到
$$
 \int_0^1(1-x)e^{i\lambda x}\,dx
 =-\frac1{i\lambda}+\frac{e^{i\lambda}-1}{(i\lambda)^2},
$$
故模长至多为 $\lambda^{-1}+2\lambda^{-2}$。另一方面，式（36.2）用 $\sigma=1$、$A(1)=0$、$\int_0^1|A'|=1$，给 $2/\lambda$ 的界。两个上界都合法；而在 $\lambda$ 很小时还可直接用无振荡的界 $\int_0^1(1-x)\,dx=1/2$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 令 $F(t)=\int_a^t e^{i\lambda\phi(x)}dx$，则 $F(a)=0$ 且 $|F(t)|\le B$。在每段取常振幅后，积分为
$$
 \sum_{j=1}^n A_j\bigl(F(x_j)-F(x_{j-1})\bigr)
 =A_nF(b)+\sum_{j=1}^{n-1}(A_j-A_{j+1})F(x_j).
$$
逐项取绝对值便给所需的界。这里使用的是分段和的相消，不需要将跳跃函数当成具有可积普通导数的函数。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 在两种奇偶情形都满足 $|g(x)|=|x|^m$。$|g(x)|\le\delta$ 恰等于 $|x|\le\delta^{1/m}$，所以长度精确为 $2\delta^{1/m}$。而 $|g^{(m)}|=m!$ 是固定的正下界，故若把式（37.1）中的 $\delta^{1/m}$ 换成任意更高的幂，即使允许常数依赖于 $m$，令 $\delta\downarrow0$ 也会失败。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** $\phi_c'''=2$ 对所有 $c$ 和 $x$ 恒定，取 $k=3,\sigma=2$，则积分模长至多为 $12(2\lambda)^{-1/3}$，也可和直接上界 $b-a$ 取最小。由于 $\phi_c'=x^2-c$，当 $c<0$ 时实线上没有驻点；$c=0$ 时为一个退化驻点 $0$；$c>0$ 时为两个驻点 $\pm\sqrt c$。这些点是否落入固定积分区间并不改变三阶导数下界及子水平估计，所以同一常数在三种情形都成立。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** 相位的四阶导数为 $24$，与 $u,v$ 无关。振幅从 $-M$ 到 $0$ 上升，从 $0$ 到 $M$ 下降，所以 $\int_{-M}^M|A'|=2(1-e^{-M^2})$，$|A(M)|=e^{-M^2}$。式（37.2）给
$$
 \left|\int_{-M}^M e^{i\lambda(x^4+u x^2+v x)}e^{-x^2}\,dx\right|
 \le18(24\lambda)^{-1/4}(2-e^{-M^2})\le36(24\lambda)^{-1/4}.
$$
由于被积函数绝对值为 $e^{-x^2}$、在实线上可积，令 $M\to\infty$，便得到全实线积分的同一个上界。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 在 $[0,1]$ 上取 $A_\lambda(x)=e^{-i\lambda x^k}$，它光滑且 $\|A_\lambda\|_\infty=1$，但积分中的两个指数恰好相消，所得积分等于 $1$。相位的 $k$ 阶导数仍恒为 $k!$，因此任何只依赖振幅上确界范数的 $C(\lambda k!)^{-1/k}$ 界都会随 $\lambda$ 趋零，矛盾。现有公式没有这个问题，因为 $\int_0^1|A_\lambda'(x)|\,dx=\lambda$，它感知到了振幅中随 $\lambda$ 增长的变化。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 换元 $v=\lambda x^k$，令 $\alpha=(m+1)/k$，得到
$$
 I_m(\lambda)=\frac{\lambda^{-\alpha}}k
        \int_0^\lambda e^{iv}v^{\alpha-1}\,dv.
$$
若 $m<k-1$，则 $0<\alpha<1$。命题 37.3 的尾积分界与逐个整周期的正虚部论证，都只用到这一条件，故
$$
 I_m(\lambda)=\frac{\lambda^{-(m+1)/k}}{k}
              \int_0^\infty e^{iv}v^{(m+1)/k-1}\,dv
              +O(\lambda^{-1}),
$$
其中积分系数非零。若 $m=k-1$，则 $\alpha=1$，直接积分给 $I_m(\lambda)=(e^{i\lambda}-1)/(ik\lambda)$，所以模长是 $O(\lambda^{-1})$，且在 $\lambda$ 为奇数倍的 $\pi$ 时正好为 $2/(k\lambda)$。增大 $m$ 抑制了驻点附近的振幅，幂次从常振幅的 $1/k$ 升至 $(m+1)/k$，在这里最后到达 $1$。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 第一种情形 $\epsilon=0,\eta\le3/5$，故式（38.2）的左边至少为 $\sqrt{1-(3/5)^2}=4/5$。由严格的右侧不等式得到 $|E||F|>16/25$。若 $\epsilon,\eta\le1/4$，那么 $\sqrt{(1-\epsilon^2)(1-\eta^2)}\ge15/16$、$\epsilon\eta\le1/16$，左边至少为 $7/8$，故 $|E||F|>49/64$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 对 $\xi\ne0$，直接积分给
$$
 \widehat f(\xi)=\sqrt{2a}\,\frac{\sin(2\pi a\xi)}{2\pi a\xi},
$$
在 $\xi=0$ 处由连续性取 $\sqrt{2a}$。所以当 $b\downarrow0$，在 $[-b,b]$ 内连续函数 $|\widehat f|^2/(2a)$ 一致趋于 $1$；其区间平均恰为所求的 $\int_F|\widehat f|^2/(4ab)$。这只是对一族区间取极限。每个固定 $b>0$ 时，式（38.1）仍然严格，并不意味着各个 $b$ 的相对差距有统一正下界。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** $f$ 到两条单位轴向的夹角都是 $\theta/2$，故漏出范数均为 $\sin(\theta/2)$。而 $QP$ 先取第一条直线上的分量，再投向第二条，长度最多乘 $\cos\theta$；输入第一条直线上的单位向量达到这个界，故 $\|QP\|=\cos\theta$。投影几何界左边为 $\cos^2(\theta/2)-\sin^2(\theta/2)=\cos\theta$，所以取等。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 若输入支撑于 $[-R,R]$，它由 Cauchy–Schwarz 属于 $L^1$，且
$$
 H(z)=\int_{-R}^R f(x)e^{-2\pi ixz}\,dx
$$
对复数 $z$ 为整函数：在每个紧集上，各阶 $z$ 导数的被积函数都由 $|f(x)|$ 乘一个有限常数控制。$H$ 在实轴上给出 $\widehat f$ 的连续代表。因频率限制集合 $F$ 的测度有限，可取一个有限区间，使它在 $F$ 外的部分有正长度。$H$ 在那一部分几乎处处为零，所以实轴零点在有限区间中有聚点。由恒等定理 $H\equiv0$，再用 Plancherel 得 $f=0$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 由式（38.1），$\|Q_FP_E\|^2\le|E||F|=1/4$。对 $P_Ef=f$ 用式（38.3），有
$$
 \|\mathbf1_{\mathbb R\setminus F}\widehat f\|_2^2
 \ge\tfrac34\|f\|_2^2,\qquad
 \|f\|_2\le\frac{2}{\sqrt3}\|\mathbf1_{\mathbb R\setminus F}\widehat f\|_2.
$$
这是只依赖长度积的证书；已知具体集合形状时可以比这个界更强。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 平移 $U_a g(x)=g(x-a)$ 把 $E$ 上的函数移到 $E+a$，Fourier 变换只多乘模为 $1$ 的因子 $e^{-2\pi i a\xi}$。因此位置平移对应输入、输出空间上的酉变换，而 $T^*T$ 在输入空间上酉等价。调制 $V_b g(x)=e^{2\pi ibx}g(x)$ 不改位置支撑，频率整体从 $F$ 平移到 $F+b$，同样保持酉等价。最后 $D_\kappa g(x)=\sqrt\kappa\,g(\kappa x)$ 是 $L^2$ 等距变换，位置支撑变为 $E/\kappa$；由
$$
 \widehat{D_\kappa g}(\xi)=\kappa^{-1/2}\widehat g(\xi/\kappa)
$$
知频率区间变为 $\kappa F$，并且频率限制后的范数不变。由内积的极化恒等式，频域配对也不变，故集中算子的谱在三种情形都保留。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 落在 $[1/4,3/4]$ 的每个特征值对 $D$ 的贡献至少为 $3/16$，所以数目至多为 $(3/2)/(3/16)=8$。对阈值 $\theta=3/4$，式（39.5）中的最大乘数是 $4$，故 $|N_{3/4}-40|\le6$，也就是 $34\le N_{3/4}\le46$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 取 $g=L^{-1/2}\mathbf1_E$，中心平移不影响频率能量，故可设 $E$ 以零为中心。此时 $\widehat g(\xi)=\sqrt L\,\sin(\pi L\xi)/(\pi L\xi)$。因为 $\lambda_1$ 是最大 Rayleigh 商，
$$
 \lambda_1\ge \int_F|\widehat g(\xi)|^2\,d\xi
   =\int_{-d/2}^{d/2}
       \left(\frac{\sin(\pi u)}{\pi u}\right)^2du .
$$
在这个区间 $|\pi u|\le\pi/2$，由提示得 $\sin(\pi u)/(\pi u)\ge1-\pi^2u^2/6\ge0$，故其平方不小于 $1-\pi^2u^2/3$。直接积分给 $\lambda_1\ge d-\pi^2 d^3/36$。再用 $\sum_j\lambda_j=d$ 得 $\sum_{j\ge2}\lambda_j=d-\lambda_1\le\pi^2 d^3/36$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 展开在正紧算子的标准正交特征向量中，排除前 $m$ 个后，剩余每个特征值都不超过 $\lambda_{m+1}$，零空间的贡献也为零。所以单位输入的带内能量 $\langle Cg,g\rangle$ 至多为 $\lambda_{m+1}$；第 $m+1$ 个特征向量达到它，若 $\lambda_{m+1}=0$ 则所有剩余方向的能量均为零。

反过来，任意给出 $m$ 个要排除的方向，当 $\lambda_{m+1}>0$ 时，前 $m+1$ 个特征向量张成的空间中仍有非零向量同时与这 $m$ 个方向正交（至多 $m$ 条独立线性约束）。将它单位化，带内能量至少为 $\lambda_{m+1}$。所以任意其他排除方案的最大剩余能量不可能更小。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 由 Plancherel，
$$
 \|Rg\|_2^2=\|g\|_2^2-\langle Cg,g\rangle\ge(1-\lambda_1)\|g\|_2^2.
$$
因为 $\lambda_1<1$，故 $R$ 单射，且在它的值域上求逆有界，逆的范数至多为 $(1-\lambda_1)^{-1/2}$。取 $g$ 为顶特征值的单位特征向量，二次型界取等，输出 $Rg$ 非零，且 $\|g\|_2/\|Rg\|_2=(1-\lambda_1)^{-1/2}$，所以这就是精确的逆范数。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

局部奇性是可积的，因为 $\int_0^\delta t^{-\alpha}dt=\delta^{1-\alpha}/(1-\alpha)$。在足够小的正 $t$ 上，$f(t)+f(-t)=0$ 几乎处处成立。于是取 $L=0$ 的式（40.2）积分为零，定理 40.2 给 $S_N f(0)\to0$。左右各自发散不妨碍对称差抵消，而且改变单独一个点的值不会影响 Fourier 系数。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

取 $L=(L_++L_-)/2$。分子绝对值不超过 $C_+t^\alpha+C_-t^\beta$，故 Dini 积分不超过
$$
 \frac{C_+\delta^\alpha}{\alpha}+\frac{C_-\delta^\beta}{\beta}.
$$
两个指数均为正，所以定理适用，部分和极限就是 $L$。两边不必有同一个 Hölder 指数。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

函数在零附近是偶的，Dini 积分为
$$
 2\int_0^\delta\frac{dt}{t(\log(e/t))^\gamma}
 =2\int_{\log(e/\delta)}^\infty u^{-\gamma}\,du .
$$
它恰在 $\gamma>1$ 时有限。当 $\gamma\le1$ 时，结论只是这一条充分判据不能使用，不表示 Fourier 部分和发散。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

在零点右边，$t\mapsto1/\log(e/t)$ 单调递增并趋向零；在左边按 $|t|$ 反射，函数也在那一侧单调，好端点极限仍为零。两段分别有界变差，定理 40.3 给极限 $0$。远离零的部分在式（40.1）中可以除以 $\sin(t/2)$ 得到可积函数，再由振荡使贡献趋零，所以不要求那里有界变差。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

两侧局部常值的平均为 $(2-1)/2=1/2$，式（40.2）对 $L=1/2$ 在足够近处的积分为零。单点值的改变不影响任何 Fourier 系数，所以连有限部分和也不变。远处可积数据的改变则只保证其**贡献趋零**；例如改变平均值，就可能使第零阶部分和改变。

</div>

<div data-mb-solution="ch40-ex06-answer" data-mb-for="ch40-ex06">

**40.6 题解。** 定义
$$
E_c f(x)=\frac1q\sum_{r=0}^{q-1}e^{-2\pi i c r/q}f(x+2\pi r/q).
$$
各次平移等距，系数模为一，故 $\|E_c f\|_p\le\|f\|_p$。在模式 $e^{ikx}$ 上，它乘以 $q^{-1}\sum_{r=0}^{q-1}e^{2\pi i(k-c)r/q}$。由几何级数，这个因子在 $k\equiv c\pmod q$ 时为一，在其余频率上为零。于是所求投影在三角多项式上等于 $E_c(R_{\ge a}-R_{\ge b+1})$，由稠密性在 $L^p$ 上仍成立。第40.4节给出其范数至多 $2C_p$。若没有频率同时满足两个条件，该投影为零。若至少有一个，由 Parseval 它在 $L^2$ 上是范数不超过一的正交投影，在任一保留模式上取等，所以范数为一。

</div>

<div data-mb-solution="ch40-ex07-answer" data-mb-for="ch40-ex07">

**40.7 题解。** 对模式 $e^{ikx}$，$R_+$ 在 $k\ge0$ 时系数为一，在 $k<0$ 时为零，而 $P_0$ 只保留 $k=0$。因此 $H_{\mathbb T}$ 的系数在 $k>0$ 时为 $-i$，在 $k<0$ 时为 $i$，在 $k=0$ 时为零。将正、负模式按余弦与正弦各自的系数组合，得到 $H_{\mathbb T}\cos(nx)=\sin(nx)$、$H_{\mathbb T}\sin(nx)=-\cos(nx)$。两个非零频率系数的平方均为 $-1$，所以对三角多项式有 $H_{\mathbb T}^2 f=-(f-P_0f)$。由引理 40.4 和 $\|P_0f\|_p\le\|f\|_p$，两侧在 $L^p$ 上都是有界算子，命题 3.11 的稠密性遂将等式推广到整个 $L^p$。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$s$ 为奇函数，所以 $a_0$ 与每个余弦系数都为零。正弦系数为
$$
 b_k=\frac1\pi\int_{-\pi}^\pi s(x)\sin(kx)\,dx
     =\frac2\pi\int_0^\pi\sin(kx)\,dx
     =\frac2{\pi k}(1-(-1)^k).
$$
偶数项消失，奇数项恰为 $4/(\pi k)$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

将 $\sin t/t$ 在 $[0,\pi]$ 展开并逐项积分，得到
$$
 \int_0^\pi\frac{\sin t}{t}\,dt
 =\sum_{j=0}^\infty \frac{(-1)^j\pi^{2j+1}}{(2j+1)(2j+1)!}.
$$
首两项绝对值之比为 $\pi^2/18<1$；从 $j\ge1$ 起，比值至多 $\pi^2/((2j+2)(2j+3))<1$。所以保留 $j=0,\ldots,7$ 的余项幅度不超过 $\pi^{17}/(17\cdot17!)$，小于 $5\times10^{-8}$。将部分和除以 $\pi$ 再减 $1/2$，得 $\mathcal G\approx0.0895$（四位小数）。它是相对于跳幅 $2$ 的比例；相对于平台高度 $1$，额外高度约为 $0.1790$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

跳幅 $J=7$，两侧中值为 $3/2$。因 $G(\pi)=1+2\mathcal G$ 且 $G$ 为奇函数，式（41.4）分别给
$$
 \frac32+\frac72(1+2\mathcal G)=5+7\mathcal G,\qquad
 \frac32-\frac72(1+2\mathcal G)=-2-7\mathcal G .
$$
第一个超过右平台约 $0.6264$；第二个低于左平台相同的距离。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

把积分里的 $1-u$ 分开，第一项就是 $G(y)$，而 $\int_0^1\sin(yu)\,du=(1-\cos y)/y$。后一项在正负无穷都趋零，$G(y)$ 由狄利克雷正弦积分及奇性分别趋于 $1$ 与 $-1$。因此 $H(y)$ 有同样的两个极限。用式（41.5）在零点求导，得
$$
 H'(0)=\frac2\pi\int_0^1(1-u)\,du=\frac1\pi .
$$
未平均的剖面在零点斜率为 $G'(0)=2/\pi$；平均后仍有过渡，但中心没那么陡。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

若 $Nx_N\to0$，在包含零的紧区间使用式（41.2），便得 $S_Ns(x_N)\to G(0)=0$。对于第二种尺度，先固定 $x$ 且 $0<|x|<\pi$。任意一段连续奇数频率的指数和写成有限几何和，绝对值至多 $2/|1-e^{2ix}|=1/|\sin x|$。由 Abel 求和，从第一个超过 $N$ 的奇数 $k_0$ 起，尾和
$$
 \left|\sum_{\substack{k>N\\k\ {\rm odd}}}\frac{\sin(kx)}k\right|
 \le\frac{1}{k_0|\sin x|}.
$$
这里有限尾段先用单调权重 $1/k$ 作分部求和，最后令上端趋于无穷。对每个固定的这样 $x$，定理 40.2 告诉我们完整 Fourier 和为 $\operatorname{sgn}(x)$。所以估计可逐个用于 $x_N$，得到部分和与该平台的距离至多 $4/(\pi k_0|\sin x_N|)$。当 $x_N\to0$ 且 $N|x_N|\to\infty$，分母趋向无穷，所求差值趋零。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

在式（42.2）中代入 $a(n)=e^{in\theta_0}$，二次型等于 $|\sum_jc_je^{in_j\theta_0}|^2$，故非负。单位点质量 $\delta_{\theta_0}$ 的矩恰是 $a(n)$，由唯一性它就是所求测度。同时
$$
        h_N(t)=\frac1{N+1}\left|\sum_{j=0}^N e^{ij(\theta_0-t)}\right|^2 ,
$$
这是以 $\theta_0$ 为中心的 Fejér 核，且其归一质量为一。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

对 $r<1$ 两侧几何级数绝对一致收敛，于是
$$
 1+\sum_{n=1}^\infty r^n(e^{int}+e^{-int})
 =1+\frac{re^{it}}{1-re^{it}}+\frac{re^{-it}}{1-re^{-it}}
 =\frac{1-r^2}{1-2r\cos t+r^2}.
$$
归一积分只保留常数项 $1$。对每个固定 $n$，矩 $r^{|n|}\to1$，故弱极限为 $\delta_0$。实际上密度在 $t\ne0$ 的每个固定点趋于零，但在零角度处变得很大；弱极限不要求趋向另一份可积密度，甚至此处的极限是原子测度。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

令 $c=a(1)$。表示测度质量为一，于是
$$
       \int|e^{it}-c|^2\,d\mu(t)
       =1+|c|^2-2\operatorname{Re}(\overline c\,a(1))=0.
$$
被积函数非负，所以 $e^{it}=c$ 几乎处处。由 $|c|=1$，这个集合在圆周上只有唯一角度 $\theta_0$（模 $2\pi$），因此 $\mu=\delta_{\theta_0}$，且 $a(n)=c^n$，对负整数 $n$ 也一样。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

若 $|r|\le1/2$，$1+2r\cos t$ 非负，且相对于 $dt/(2\pi)$ 的全体矩恰好是所给数，所以序列正定。若 $|r|>1/2$，式（42.3）化为
$$
                  h_N(t)=1+2r\frac{N}{N+1}\cos t .
$$
选 $\cos t=-\operatorname{sgn}(r)$ 并取充分大的整数 $N$，则 $h_N(t)<0$。它本身就是有限 Toeplitz 二次型除以 $N+1$，于是直接得到一个失败证据。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

把积测度 $\mu\times\nu$ 经圆周加法 $(s,t)\mapsto s+t$ 推前，得到非负的卷积测度 $\mu*\nu$。其第 $n$ 个矩为
$$
 \int\!\!\int e^{in(s+t)}\,d\mu(s)d\nu(t)
   =\left(\int e^{ins}\,d\mu(s)\right)\left(\int e^{int}\,d\nu(t)\right)
   =a(n)b(n).
$$
由非负测度表示的必要性，乘积序列正定；再由唯一性，卷积就是其表示测度。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$\cos(ax)=(e^{iax}+e^{-iax})/2$，所以表示测度为 $\tfrac12(\delta_a+\delta_{-a})$（若 $a=0$，这就是 $\delta_0$）。乘 $e^{-\varepsilon x^2/2}$ 相当于与方差 $\varepsilon$ 的中心高斯卷积，故频谱密度为
$$
 \frac{1}{2\sqrt{2\pi\varepsilon}}
 \left(e^{-(\xi-a)^2/(2\varepsilon)}+
       e^{-(\xi+a)^2/(2\varepsilon)}\right).
$$
每个高斯团在去掉平滑时弱收敛到相应的中心原子，两团等权，恢复原测度。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

两个长度为一的区间位移 $x$ 后的重叠长度是 $\phi(x)=(1-|x|)_+$。把式（43.1）展开为 $\int|\sum_j c_j h(t-x_j)|^2dt$，可见非负。又
$$
 \widehat\phi(\xi)
    =2\int_0^1(1-x)\cos(x\xi)\,dx
    =\frac{2(1-\cos\xi)}{\xi^2},\qquad \xi\ne0 .
$$
所以密度为 $(1-\cos\xi)/(\pi \xi^2)$，在零点连续补为 $1/(2\pi)$。密度总质量为一也可由引理 43.1 读出。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$\phi(x_j-x_k)$ 仅在 $x_j=x_k$ 时为一。将编号按同一点分组，二次型等于每组系数先相加、再取模平方的总和，所以非负，重复点不会破坏正性。它却在零点不连续，而任何有限测度的特征函数都由有界支配收敛推出连续。故这个正定函数没有所要求的测度表示。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

对任何足够小的非零 $x$，
$$
            \int\frac{1-\cos(x\xi)}{x^2}\,d\mu(\xi)
            =\frac{1-\operatorname{Re}\phi(x)}{x^2}\le C .
$$
被积函数非负，并逐点趋于 $\xi^2/2$。沿任意非零 $x\to0$ 的数列用 Fatou 引理，得到 $\tfrac12\int\xi^2d\mu\le C$。这个论证不需要预先假设二阶矩存在。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

表示测度为 $\mu_n=\tfrac12(\delta_n+\delta_{-n})$。给定任何 $R$，若 $n>R$，全部质量都在 $[-R,R]$ 外，所以测度族不一致紧。虽然每个 $\phi_n$ 自己连续，但在 $x_n=\pi/n\to0$ 有 $\phi_n(x_n)=-1$、$\phi_n(0)=1$，故没有零点的一致连续性控制。不能像式（43.4）的紧性证明那样找到统一的短区间，使所有 $1-\operatorname{Re}\phi_n$ 同时很小。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

系数为 $a+b e^{-in\pi}=a+(-1)^n b$。偶数和奇数各占极限的一半，平方平均趋向

$$
\frac{|a+b|^2+|a-b|^2}{2}=|a|^2+|b|^2 .
$$

如果两个质量都在零点，测度是 $(a+b)\delta_0$，系数恒为 $a+b$，平均变成 $|a+b|^2$；此时相位交叉项不会因频率增大而消失。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

利用 $\cos t=(e^{it}+e^{-it})/2$，密度的系数为 $\mathbf1_{\{n=0\}}+\tfrac12\mathbf1_{\{|n|=1\}}$。于是

$$
\widehat\mu(n)=\mathbf1_{\{n=0\}}+\tfrac12\mathbf1_{\{|n|=1\}}+c e^{-inu}.
$$

除去三个频率后，模恒为 $|c|$，有限个修正不会改变长平均，极限为 $|c|^2$。这也是唯一原子的质量绝对值平方。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

展开模平方得到常数项 $|a|^2+|b|^2$ 和 $2\operatorname{Re}(a\overline b\,e^{-i\xi(x-y)})$。在 $[-R,R]$ 积分并除以 $2R$，得到

$$
|a|^2+|b|^2+2\operatorname{Re}(a\overline b)\frac{\sin(R(x-y))}{R(x-y)}.
$$

正弦项的包络至多为 $1/(R|x-y|)$。原子间距越小，要到较大的 $R$ 上才有可能把交叉项均匀压小；两原子合并时不能再用该包络。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

不够。取 $\mu=\delta_0/2$，所有系数模为 $1/2$，阈值为一的集合为空，却有原子。若每个 $\epsilon>0$ 的超阈值集合都具有零对称密度，令 $M=|\mu|(\mathbb T)$，则平方平均不超过 $\epsilon^2+M^2 d_N$，其中 $d_N$ 是超阈值集合在 $[-N,N]$ 中的比例。取上极限得到至多 $\epsilon^2$；再让 $\epsilon\downarrow0$，平均极限为零。由 Wiener 判据无原子。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

把有限和移入积分，被积函数变成 $K_N(t-u)=(2N+1)^{-1}\sum_{|n|\le N}e^{-in(t-u)}$。它模至多一，点态趋向 $\mathbf1_{\{u\}}(t)$。对有限测度 $|\mu|$ 用支配收敛，极限为 $\int\mathbf1_{\{u\}}\,d\mu=\mu(\{u\})$。这里积分和平均都是线性的，没有在任何一步取系数的模，因此保留了复质量的相位。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

写 $3X=2 B_1+\sum_{k\ge2}2B_k/3^{k-1}=2B_1+X'$。由于数字同分布且独立，$X'$ 与 $X$ 同分布。$n$ 为整数保证 $e^{-2\pi i n\,2B_1}=1$，所以

$$
\widehat\mu(3n)=\mathbb E e^{-2\pi i n\,3X}=\mathbb E e^{-2\pi i n X'}=\widehat\mu(n).
$$

对一般实频率，首位提供的相位不一定恒为一，因而不能照搬最后的等式。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

两个频率的第一项余弦都是 $-1/2$。对 $n=1,2$，余下的角 $2\pi n/3^k$（$k\ge2$）都在 $(0,\pi/2)$ 中，故因子为正。又 $1-\cos u\le u^2/2$，这些因子的不足量可求和；对足够大的 $k$，用 $|\log(1-v)|\le 2v$（$0\le v\le1/2$），所以尾部余弦的对数收敛到有限实数，乘积非零。带回相位 $e^{-\pi in}$，得到 $\widehat\mu(1)>0$、$\widehat\mu(2)<0$。一般而言，乘积每项非零并不能排除乘积趋零，例如重复乘 $1/2$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

取全部 $2^K$ 个长度 $K$ 的零、二数字前缀；对每个前缀 $v$，把相应部分和 $s_v$ 加上可能的尾部区间 $[0,3^{-K}]$。这些区间的并恰好覆盖所有 $X$ 的值，总长度至多 $(2/3)^K$。乘上 $2\pi$ 后仍趋零。固定 $x$ 若能由数字列产生，其列唯一（最先不同的数字造成的差超过余尾可能抵消的量），故 $P(X=x)\le2^{-K}$ 对所有 $K$ 成立，极限为零。圆周合并两端也只并上两个零质量点。于是平方平均趋零，但沿 $3^j$ 的系数恒等于正的 $\widehat\mu(1)$，并不逐点衰减。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

取 $h=\mathbf1_E$ 在正文的换权结论中代入，$\lambda|_E=h\lambda$ 即是 Rajchman。在总变差极限下，给任意 $\epsilon>0$，先选 $j$ 使 $|\nu_j-\nu|(\mathbb T)<\epsilon$，于是对所有整数 $n$，$|\widehat\nu(n)-\widehat{\nu_j}(n)|<\epsilon$。再让 $|n|\to\infty$，上极限不超过 $\epsilon$，最后令 $\epsilon\downarrow0$。关键是变差误差给出的上界对频率一致，而不只是逐频点态的误差。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

平移 $\pi$ 把第 $n$ 个系数乘上 $e^{-in\pi}=(-1)^n$，故 $\widehat\rho(n)=(1+(-1)^n)\widehat\mu(n)/2$。奇数频率全部抵消，特别是所有 $3^j$；但偶数频率 $2\cdot3^j$ 不受影响，并且由自相似关系，读数恒为非零的 $\widehat\mu(2)$。因此这个混合仍不逐频衰减。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

利用对称性，在 $0<y<x<1$ 的三角形上积分再乘二，得

$$
I_s(\mu)=2\int_0^1\int_0^x (x-y)^{-s}\,dy\,dx
=\frac{2}{(1-s)(2-s)}.
$$

当 $s=1$，对每个 $x>0$ 的内积分就在 $y=x$ 处对数发散。因此不只是上式分母变成零，原积分也确实为无穷。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

在空间端，推前将两点距离变成 $a|x-y|$，所以积分整体乘 $a^{-s}$。在 Fourier 端，$\widehat{\mu_a}(\xi)=\widehat\mu(a\xi)$。作 $\eta=a\xi$，权乘 $a^{d-s}$，而 $d\xi=a^{-d}d\eta$，合起来乘 $a^{-s}$。两种证明都允许无穷能量，乘法因子为有限正数。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

$\widehat\mu(\xi)=e^{-\sigma^2|\xi|^2/2}$，故平方模为 $e^{-\sigma^2|\xi|^2}$。用极坐标，

$$
\int_{\mathbb R^d}|\widehat\mu(\xi)|^2|\xi|^{s-d}\,d\xi
=\frac{2\pi^{d/2}}{\Gamma(d/2)}
  \int_0^\infty e^{-\sigma^2r^2}r^{s-1}\,dr
=\frac{\pi^{d/2}\Gamma(s/2)}{\Gamma(d/2)}\,\sigma^{-s}.
$$

乘上 $c_{d,s}$，得到 $I_s(\mu)=2^{-s}\sigma^{-s}\Gamma((d-s)/2)/\Gamma(d/2)$。球面面积贡献的 $\pi^{d/2}$ 和径向积分产生的 $\Gamma(s/2)$ 正好抵消 Fourier 常数的对应因子。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

若 $\mu(\{x_0\})=a>0$，则乘积测度对点 $(x_0,x_0)$ 赋质量 $a^2$，而能量核在那里为无穷，因此总能量无穷。从小球公式看，$\mu(B(x_0,r))\ge a$ 对每个 $r>0$ 成立，故 $\int \mu(B(x,r))\,d\mu(x)\ge a^2$。半径积分在零点发散，其他位置上的质量只会加上非负贡献，不能抵消。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

因 $\int U\,d\mu=I_s(\mu)$，Markov 不等式给 $\mu(U>M)\le I_s(\mu)/M=m/2$，故 $\mu(E_M)\ge m/2$。相交的任意球可用中心在 $E_M$ 的两倍半径球包住，所以

$$
\sum_j r_j^s
\ge \frac{\mu(E_M)}{2^s M}
\ge\frac{m^2}{2^{s+2} I_s(\mu)} .
$$

这是按球半径写的下界；若用直径计量覆盖，则对应的常数需乘 $2^s$。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

水平线段的投影是长度 $|\cos\theta|$ 的均匀区间（方向为负时反转端点）。因此只要 $\cos\theta\ne0$，

$$
I_s(\mu_\theta)=|\cos\theta|^{-s}\frac{2}{(1-s)(2-s)}.
$$

当 $\theta=\pi/2$，整个线段落到一个点，测度为一个单位原子，故能量无穷。角积分仍在 $s<1$ 时收敛，因为 $\cos\theta$ 在该方向附近只有一个简单零点。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

在 $\theta=0$，投影是 $X\sim U[0,1]$，密度在 $[0,1]$ 上为一，范数平方为一。在 $\theta=\pi/4$，投影为 $(X+Y)/\sqrt2$。卷积给 $X+Y$ 在 $[0,1]$ 的密度 $u$、在 $[1,2]$ 的密度 $2-u$，于是投影密度在 $[0,1/\sqrt2]$ 为 $2t$，在 $[1/\sqrt2,\sqrt2]$ 为 $2\sqrt2-2t$，其余为零。两半对称，因而范数平方为

$$
2\int_0^{1/\sqrt2}(2t)^2\,dt=\frac{2\sqrt2}{3}.
$$

投影支撑长度从一变为 $\sqrt2$，密度却不只是把均匀密度的高度除以 $\sqrt2$，而变成了三角形。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

除去不能得到平方可积密度的零测方向，$|\pi_\theta(E)|<\lambda$ 蕴含 $\|f_\theta\|_2^2>m^2/\lambda$。平方范数是可测量量，因为可用 Fourier 切片平方积分表示。Markov 不等式给这个超阈值集合的长度至多为 $\lambda m^{-2}\int_0^\pi\|f_\theta\|_2^2\,d\theta=\lambda I_1(\mu)/m^2$。再加回零测方向，不改变所得的外测度上界。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

对每个 $j$，用支撑于 $E$ 的那份测度与 47.1，得到一个零测例外集合，外面的所有方向满足 $\dim_{\rm H}\pi_\theta(E)\ge s_j$。可数个例外集的并仍零测；其余方向同时满足全部这些不等式。取上确界，即得 $\dim_{\rm H}\pi_\theta(E)\ge s_*$。这一步没有要求所有指数共用同一份测度，也没有把 $s=1$ 直接代入角积分。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

设 $\alpha=\log2/\log3$。任一半径 $r$ 的平面球包含在两个坐标宽度各为 $2r$ 的矩形内。Cantor 坐标的质量不超过 $C r^\alpha$，均匀线段坐标的质量至多 $2r$，所以乘积测度的球质量不超过 $2C r^{1+\alpha}$。因为 $1+\alpha>1$，小球积分推出 $I_1<\infty$。然而在 $\theta=0$ 的水平方向只看到 Cantor 集的支撑，它的 Lebesgue 长度为零。这是一个具体的例外方向，并不违反几乎处处结论。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

在频率 $k\ne0$ 时，变换后的平均为 $e(k\beta)A_N(kr)$，而整数 $kr\ne0$，所以趋于零。Weyl 判别给出结论。若 $r=0$，则无论 $t_n$ 如何选，结果总是常数 $\beta$，非零频率的平均绝对值都是 $1$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

固定 $q,r$ 时，子序列是从 $t_0+r\alpha$ 出发的旋转，步长 $q\alpha$ 仍无理，故等分布。可选一个实际的严格递增下标子序列，把所有点都选在 $[0,1/4)$ 内：原等分布保证该弧内有无限多项。此时子序列在该弧的访问比例为 $1$，不等分布。这种选法不是固定步长。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

把 $z_{-1},z_N$ 补成零，则 $\sum_{m=-1}^{N-1}(z_m+z_{m+1})=2\sum_{n=0}^{N-1}z_n$。Cauchy–Schwarz 后有

$$
4\left|\sum_nz_n\right|^2
\le (N+1)\left(2\sum_n|z_n|^2+2N\operatorname{Re} C_N(1)\right)
\le2N(N+1)(1+|C_N(1)|).
$$

除以 $4N^2$ 即得所求。恒等于 $1$ 时，相关平均是 $(N-1)/N$，左侧为 $1$，右侧为 $(N+1)(2N-1)/(2N^2)=1+(N-1)/(2N^2)$，差为 $(N-1)/(2N^2)$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

在 $n=2m+r$ 且 $r=0,1$ 时，$\frac12(2m+r)^3=4m^3+6rm^2+3r^2m+r^3/2$，前三项对整数 $m$ 均为整数。略去这些项以后，两支二次相位的首项系数都是 $4\sqrt2$，所以两支都等分布，第一序列也等分布。第二序列在频率 $6$ 上有 $6P(n)=3n^3+2n+6\pi$；其指数测试恒为 $e(6\pi)$、绝对值一，故不等分布。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

交错后头 $N$ 项中，两类数量相差至多一；总的圆弧访问比例是两类比例的加权平均，两者都趋于弧长，于是结论成立。反例取一个等分布的 $u_n\in[0,1)$，令 $v_{2n}=u_n/2$、$v_{2n+1}=1/2+u_n/2$。任意弧在两半圆的交分别拉回，长度变为原来两倍，故每两项的平均最终仍给全圆长度。但偶数项全落在前半圆，不等分布；这里交错的原序列并不各自等分布，因此不违反充分条件。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

非零频率时，$\tau^{-1}\int_{-\tau/2}^{\tau/2} e(-kt)\,dt=\sin(\pi k\tau)/(\pi k\tau)$，零频为 $1$。卷积两个指示区间得到交集长度 $(\tau-|t|)_+$，再乘 $\tau^{-2}$。当 $0<\tau\le1/2$，这些交区没有内点跨到相邻周期，所以代表元 $t\in[-1/2,1/2]$ 下

$$
\rho_\tau(t)=\frac{(\tau-|t|)_+}{\tau^2}.
$$

当 $\tau=1/2$ 时恰到接缝 $t=\pm1/2$，三角核的函数值在两端都为零，既无重叠面积也没有点质量。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

$2k^2-m^2$ 是非零整数，因为 $\sqrt2$ 无理；且 $m>0$、$m\le k\sqrt2+1/2$，故 $k\sqrt2+m\le2\sqrt2 k+1/2\le4k$。于是

$$
\|k\sqrt2\|_{\mathbb T}=
|k\sqrt2-m|=\frac{|2k^2-m^2|}{k\sqrt2+m}\ge \frac1{4k}.
$$

取 $c=1/4$，49.2 得 $D_N=O(N^{-1/2})$，常数与起点无关。此处只得到了该上界，不等于断言实际偏差恰为这个阶。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

既约网格的偏差上界为 $1/q$，见 49.3 的整数计数，也可令 $\mu=0$。在任意有限点列中，固定某一个实际落点 $t_*$。取包含它的半开弧，长度任意小，并避开其他不同的落点；若其重数为 $m$，误差至少趋于 $m/N$。故 $D_N\ge1/N$；网格代入得等号。小弧不能长度为零且还包含点，这正是使用上确界的原因。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

在 49.4 取 $\tau=H^{-2/3}$。由于 $\sum_{k=1}^H1/k\le 1+\log H$，有

$$
D_N\le(2+\pi^{-3})H^{-2/3}+\frac{2\delta}{\pi}(1+\log H).
$$

第一项向下走，第二项在固定 $\delta>0$ 时向上走；它们的和不必随 $H$ 单调下降。若上式超过一，还可按定义截断为一。增大频带只有在新频率的实际误差得到相应控制时才更有用。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

对每个完整块，起点可不同，但 49.3 与起点无关，故其样本偏差至多 $(1+2\mu)/q$。余下 $r$ 项对任意弧的比例与弧长之差至多一；在全样本中它的权重是 $r/N$。因此

$$
D_N\le \frac{bq}{N}\min(1,(1+2\mu)/q)+\frac rN.
$$

当 $r=0$ 时没有最后一项。若 $r$ 很小，将它当成完整网格会无根据地把一个点所占的质量按 $q$ 点估计；以上只用其实际权重，且没有虚构未观察到的 $q-r$ 个点。适当的分割要有算术或几何依据，并不是任何长度的连续块都同样均匀。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

频率比为三，满足四次的配对条件。$\|P\|_2^2=J$，且 $\|P\|_4^4=2J^2-J$。由 $\|P\|_1\ge\|P\|_2^3/\|P\|_4^2$，得到

$$
\|P\|_1\ge\frac{J^{3/2}}{(2J^2-J)^{1/2}}
=\frac{\sqrt J}{\sqrt{2-1/J}}.
$$

由 Cauchy–Schwarz 也有 $\|P\|_1\le\sqrt J$，从而这组例子的数量级确为 $\sqrt J$。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

$P^2=e^{2it}+2e^{3it}+3e^{4it}+2e^{5it}+e^{6it}$。对平方用 Parseval，得到 $\|P\|_4^4=1+4+9+4+1=19$。若错误地套用唯一无序配对，将得到 $2\cdot3^2-3=15$。额外的交叉项来自 $1+3=2+2$：两边多重集合不同，却在同一频率叠加。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

三次和的多重集合由间隙唯一确定。全相同有 $J$ 组，系数为一；恰两个相同有 $J(J-1)$ 组，还需区分哪个下标重复，组系数是 $3$；三个不同有 $\binom J3$ 组，组系数是 $3!=6$。因此

$$
\|P\|_6^6=J+9J(J-1)+36\binom J3.
$$

平方的是每组中可排列的次数，而不是直接把所有有序三元组数 $J^3$ 当成六次矩。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

组间分别取奇数与偶数下标，组内相邻频率至少相差四倍，严格大于三。设两组的和为 $P_1,P_2$，则 50.3 给 $\|P_j\|_6\le6^{1/6}\|P_j\|_2$。于是

$$
\|P\|_6\le6^{1/6}(\|P_1\|_2+\|P_2\|_2)
\le\sqrt2\,6^{1/6}\|P\|_2.
$$

末式利用两组频率不相交，故其二范数平方可加。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

若系数平方可和，则任意尾和的二范数趋零；按四次矩恒等式，尾和的四范数不超过 $2^{1/4}$ 倍二范数，也趋零。$L^4$ 完备，所以部分和在 $L^4$ 收敛。在归一化圆周上 $\|g\|_1\le\|g\|_2\le\|g\|_4$，同一收敛也发生在二范数和一范数。反过来，若部分和在 $L^4$ 收敛，则在 $L^2$ Cauchy，由二范数的正交恒等式可知系数平方可和。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

由积化和差，

$$
R_2(t)=1+\cos t+\cos3t+\tfrac12\cos2t+\tfrac12\cos4t.
$$

因此 $\widehat R_2(0)=1$，在 $\pm1,\pm3$ 上系数是 $1/2$，在 $\pm2,\pm4$ 上是 $1/4$，其它频率系数是零。全部平方和为 $1+4/4+4/16=9/4=(3/2)^2$。注意余弦项的实系数与两个指数 Fourier 系数彼此有二倍关系。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

仍令 $\omega_j=a_j/|a_j|$ 对非零 $a_j$，其余任选。由前述系数计算，$\int(\sum_j a_j e^{in_jt})R_Jd\lambda=(1/2)\sum|a_j|$ 是实数。对它取两倍实部，得到 $\int PR_J d\lambda=\sum|a_j|$。非负密度 $R_J$ 总质量为一，故这个测试积分不超过 $\|P\|_\infty$。常数一对应这里输入已含正负两侧频率的写法，不与单侧的常数二矛盾。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

因 $|b|\le1$，每个因子仍非负，常数项仍唯一，有限质量一。表示唯一性给 $\widehat\mu_b(k)=(b/2)^{d(k)}$ 对可表示的频率，其它为零。因此固定频率终稳定，弱概率极限如 51.3 存在。对它 $\int X_j\,d\mu_b=b/2$、不同下标的乘积矩为 $b^2/4$，所以中心化后不相关。原来的均方估计给 $S_{l^2}\to b/2$ 在 $\mu_b$ 下几乎处处，而在 $\lambda$ 下仍趋零，由 $b\ne0$ 两者奇异。每个有效位置贡献的平方系数和为 $1+b^2/2\le3/2$，故整个频率平方平均仍趋零；Wiener 判据给没有原子。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

固定 $\tau>0$，记 $E_\tau=\{k:|\widehat\mu(k)|\ge\tau\}$。由于平方项非负，

$$
\frac{\#(E_\tau\cap[-T,T])}{2T+1}
\le\frac{1}{\tau^2(2T+1)}
\sum_{|k|\le T}|\widehat\mu(k)|^2\longrightarrow0
$$

对整数 $T\to\infty$ 成立。出现无穷多大系数并不迫使这组频率占正比例；例如 $n_j$ 随 $j$ 指数增长，在长频率区间里只占对数数量。平均消失与峰值仍出现可以同时成立。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

两者均值都为零，$\int XY\,d\lambda=0$ 由正交性给出，所以协方差为零。但 $\cos^3t=(3\cos t+\cos3t)/4$，故

$$
\int X^3Y\,d\lambda=\tfrac14\int\cos^2(3t)\,d\lambda=\tfrac18.
$$

若独立，因为 $\int Y\,d\lambda=0$，该积分应该等于 $(\int X^3d\lambda)(\int Yd\lambda)=0$。因此它们不独立。51.3 中只求中心化和的平方积分，交叉项由协方差为零消失，不需要更高阶乘积也分解。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

分正负半轴计算并用换元，

$$
\widehat f(\xi)
=\frac12\left(\frac1{1+2\pi i\xi}+\frac1{1-2\pi i\xi}\right)
=\frac1{1+4\pi^2\xi^2}.
$$

它对每个实频率都严格为正，因此 52.3 可在任意给定频率附近构造一个局部逆。它在无穷远趋零，所以不能由此获得一个共同全局逆。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

换元 $s=\varepsilon x$ 给 $\widehat{\phi_\varepsilon}(\xi)=\chi(\xi/\varepsilon)$。故在 $[-\varepsilon,\varepsilon]$ 恒等于一，在 $[-2\varepsilon,2\varepsilon]$ 之外为零。再次换元得

$$
\|\tau_y\phi_\varepsilon-\phi_\varepsilon\|_1
=\|\tau_{\varepsilon y}\phi-\phi\|_1\to0
$$

对每个固定 $y$ 成立，因为 $\varepsilon y\to0$ 且平移在 $L^1$ 中连续。这个极限并没有声称对所有任意大的 $y$ 一致；证明中由 $|f(y)|$ 的可积性处理这种区别。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

令 $\theta=\|g\|_1/|a|\le1/2$。由卷积范数的次可乘性，逆的范数不超过 $|a|^{-1}\sum_{k\ge0}\theta^k=|a|^{-1}/(1-\theta)\le2/|a|$。只保留 $k=0,\ldots,N$ 时，与完整逆的差范数不超过

$$
\frac{\theta^{N+1}}{|a|(1-\theta)}\le\frac{2^{-N}}{|a|}.
$$

若将截断逆直接与原元素相乘，根据有限几何因子消去，结果与单位元的残差范数至多 $\theta^{N+1}$。前者是逆本身的误差，后者是乘积残差，两个界的尺度不同。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

由定义，$f_0(x)=e^{-2\pi i\xi_0 x}f(x)$ 给 $\widehat f_0(\eta)=\widehat f(\eta+\xi_0)$，从而原来的 $\xi_0$ 被移到新频谱的零点。得到 $\widehat h_0(\eta)\widehat f_0(\eta)=1$ 当 $\eta$ 在零点附近后，令 $h(x)=e^{2\pi i\xi_0 x}h_0(x)$，有 $\widehat h(\xi)=\widehat h_0(\xi-\xi_0)$，所以

$$
\widehat h(\xi)\widehat f(\xi)
=\widehat h_0(\xi-\xi_0)\widehat f_0(\xi-\xi_0)=1
$$

当 $\xi$ 在 $\xi_0$ 附近成立。两次调制方向相反才能完成移去再移回；两次都用负号会将第二个频谱再次往同一方向平移。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

若 $\widehat f(\xi_0)=0$，则对任何 $L^1$ 的 $h$，有限数 $\widehat h(\xi_0)$ 乘零仍为零，不可能等于一。即使 $f$ 无零点，若要求全局 $\widehat h\widehat f=1$，由 Riemann–Lebesgue 定理 $\widehat f,\widehat h$ 均在无穷远趋零，乘积也趋零，与恒为一矛盾。局部与全局在这里必须分开。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

先让 $g_R=g\mathbf1_{[-R,R]}$；Young 不等式给 $\|f*g-f*g_R\|_1\le\|f\|_1\int_{|y|>R}|g(y)|dy$，随 $R$ 增大趋零。将 $[-R,R]$ 分成长度至多 $\delta$ 的小段 $I_j$，取 $y_j\in I_j$，设 $F_\delta=\sum_j(\int_{I_j}g)\tau_{y_j}f$，则

$$
\|f*g_R-F_\delta\|_1
\le\|g_R\|_1\sup_{|t|\le\delta}\|\tau_t f-f\|_1.
$$

这是对分段内的平移差用 Fubini 与三角不等式。固定 $R$ 后让 $\delta\downarrow0$，平移连续性使误差趋零。再增加 $R$，得 $f*g$ 是有限平移组合的范数极限。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

$\widehat f(\xi)=\sin(2\pi\xi)/(2\pi\xi)$，在零点连续定义为一。取 $\xi_0=1/2$，该频率是零点。令 $b(x)=e^{i\pi x}$，则

$$
(f*b)(x)=e^{i\pi x}\widehat f(1/2)=0.
$$

虽然平均极限为零，$b$ 并不趋零；且并非所有目标核平均趋零。例如取 $g=\frac12e^{-|x|}$，就有 $(g*b)(x)=e^{i\pi x}/(1+\pi^2)$，不收敛。缺少无零点条件正好让原核看不到这个振荡频率。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

选择目标核 $g(t)=h^{-1}\mathbf1_{[a,a+h]}(t)$，它可积且积分一。于是

$$
(g*b)(x)=\frac1h\int_a^{a+h} b(x-t)\,dt
=\frac1h\int_{x-a-h}^{x-a}b(u)\,du.
$$

由 53.3 极限为 $L\int g=L$。这包含任意固定宽度与固定平移量上的滑动窗口平均。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

给定 $\varepsilon>0$，一致连续性提供 $\delta>0$，使 $|t|<\delta$ 时 $|b(x-t)-b(x)|<\varepsilon$ 对所有 $x$ 成立。选择一个非负、积分一且支撑在 $(-\delta,\delta)$ 的 $L^1$ 函数 $g$。于是 $|(g*b)(x)-b(x)|\le\varepsilon$ 一致成立。平均转移定理给这个固定 $g$ 的卷积趋 $L$，所以 $\limsup_{x\to\infty}|b(x)-L|\le\varepsilon$，令 $\varepsilon\downarrow0$ 即得。核的支撑可以先固定，因为同一个连续性尺度对所有 $x$ 一起适用。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

沿 $x_n=\sqrt{2\pi n}$，$e^{ix_n^2}=1$；沿 $y_n=\sqrt{(2n+1)\pi}$，值为 $-1$。二者趋无穷，故原函数没有极限。对任意 $g\in L^1$，展开 $(x-t)^2=x^2-2xt+t^2$ 后，

$$
(g*b)(x)=e^{ix^2}\widehat{g(\cdot)e^{i(\cdot)^2}}(x/\pi).
$$

被变换函数可积，且外面因子的模为一，所以卷积依 Riemann–Lebesgue 定理趋零。即使所有固定核的平均都消失，原函数仍可能因振荡尺度越来越短而没有极限；返回逐点极限需要额外的控制。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**解答。** 固定 $h>0$、阶数 $r\ge0$，Schwartz 条件给 $|f^{(r)}(y)|\le C_r(1+|y|)^{-2}$。当 $x\in[0,h]$、$|n|\ge2$ 时，$|x+nh|\ge h(|n|-1)\ge h|n|/2$，故 $|f^{(r)}(x+nh)|\le C'_r |n|^{-2}$。尾部绝对一致收敛，有限多个其余项连续有界。对每个阶数均有这样的估计，所以周期化可以逐项求导。在 Fourier 系数的积分中，被积的指数因子模为一，统一绝对收敛允许交换和与积分；每一段以 $u=x+nh$ 换元后相位因子 $e^{2\pi i kn}$ 等于一，所有格点段的积分汇成 $\widehat f(k/h)$，再乘周期归一化 $1/h$ 即为系数。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**解答。** 设 $g(y)=e^{-2\pi i a y}f(y)$，则 $\widehat g(\xi)=\widehat f(\xi+a)$。于是

$$
\sum_n e^{-2\pi i a(x+nh)}f(x+nh)
=\frac1h\sum_k\widehat f(k/h+a)e^{2\pi i kx/h}.
$$

乘以 $e^{2\pi i ax}$，即得 54.2 的移位调制形式。若 $a=1/(2h)$，则 $e^{-2\pi i an h}=e^{-\pi in}=(-1)^n$，频率位置 $k/h+a=(k+1/2)/h$，恰比整数频率格偏移半格。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**解答。** 用 $a=1/16$ 的倒数关系，

$$
\sum_ne^{-\pi n^2/16}=4\sum_ke^{-16\pi k^2}.
$$

零频格点项为四。其余项全非负，由 $k^2\ge |k|$ 对整数 $k\ne0$ 成立，

$$
0\le\sum_ne^{-\pi n^2/16}-4
=8\sum_{k=1}^\infty e^{-16\pi k^2}
\le\frac{8e^{-16\pi}}{1-e^{-16\pi}}.
$$

这比直接对缓慢衰减的一侧求和更便于控制误差。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**解答。** 对任意 $k\ne0$，有 $(1+|k|/h)^{-4}\le h^4|k|^{-4}$，所以误差不超过 $2Ch^4\sum_{k=1}^\infty k^{-4}$。由于 $t^{-4}$ 正且单调递减，

$$
\sum_{k=1}^\infty k^{-4}\le1+\int_1^\infty t^{-4}\,dt=\frac43.
$$

得到明确的 $8Ch^4/3$ 上界，与格点位移无关。它仍然只控制无穷梯形公式与真实积分的差；若截断格点，必须另加空间尾和估计。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**解答。** Gaussian 满足 $\widehat f(\xi)=e^{-\pi\xi^2}$，积分为一。取零位移格点，由 Poisson 求和误差是

$$
h\sum_ne^{-\pi n^2h^2}-1=2\sum_{k=1}^\infty e^{-\pi k^2/h^2}
\le \frac{2e^{-\pi/h^2}}{1-e^{-\pi/h^2}}.
$$

改用 $h/2$ 后相应上界为 $2e^{-4\pi/h^2}/(1-e^{-4\pi/h^2})$。这说明无穷公式的误差上界下降很快，但格点变密后，固定的格点个数只覆盖更短的空间范围。若截在 $|n|\le N$，还要控制 $2h\sum_{n>N}e^{-\pi h^2 n^2}$，例如从 $N$ 起积分比较，二者相加才是整个计算的证书。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**解答。** 因 $U$ 紧支撑，在基本频带上只有统一有限多个非零移项，故

$$
\begin{aligned}
c_n&=h\int_{I_h}P_hU(\xi)e^{2\pi i n h\xi}\,d\xi\\
&=h\sum_k\int_{I_h+k/h}U(\eta)e^{2\pi i n h\eta}e^{-2\pi ink}\,d\eta\\
&=h\int_\mathbb R U(\eta)e^{2\pi i n h\eta}\,d\eta=h f(nh).
\end{aligned}
$$

区间平移只在端点相交，端点对积分无影响。周期的长度为 $1/h$，所以使用归一化测度 $h\,d\xi$ 的 Parseval 给 $\sum_n |c_n|^2=h\int_{I_h}|P_hU|^2\,d\xi$。代入系数并消去一项 $h$，得 $h\sum_n|f(nh)|^2=\int_{I_h}|P_hU|^2\,d\xi$，并未假设频带不重合。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**解答。** 采样因子 $e^{2\pi i n h\xi}$ 在 $\xi$ 增加 $1/h$ 后乘 $e^{2\pi in}=1$，故共同基本周期为 $1/h$。周期 Fourier 基 $e^{-2\pi in h\xi}$ 在 $I_h$ 上归一化测度 $h\,d\xi$ 下正交归一，其系数为 $h f(nh)$。无混叠时在基本区间内就等于真实频谱。逆变换第 $n$ 项为

$$
h f(nh)\int_{-1/(2h)}^{1/(2h)}
e^{2\pi i(x-nh)\xi}\,d\xi
=f(nh)\frac{\sin(\pi(x-nh)/h)}{\pi(x-nh)/h}.
$$

这就是 sinc 核，分母为零时按连续极限赋值一。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**解答。** 此处 $1/h=3$。可取 $J=(-7/4,-5/4)$，则 $J+3=(5/4,7/4)$，两者都严格在 $[-2,2]$ 内且不相交。取非零 $V\in C_c^\infty(J)$，令 $g(x)=\int V(\xi)e^{2\pi ix\xi}\,d\xi$。构造 $f(x)=g(x)(1-e^{6\pi ix})$，则 $U(\xi)=V(\xi)-V(\xi-3)$，支撑合适且因两支撑不交而非零。格点 $x=n/3$ 上 $e^{6\pi i n/3}=1$，故所有样本为零。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**解答。** 若 $K(x)=\int\chi(\xi)e^{2\pi ix\xi}\,d\xi$，则 $x\ne0$ 时反复分部积分 $r$ 次给

$$
K(x)=(-1)^r(2\pi ix)^{-r}\int\chi^{(r)}(\xi)e^{2\pi ix\xi}\,d\xi.
$$

各次边界项均因紧支撑消失，所以 $|K(x)|\le(2\pi|x|)^{-r}\|\chi^{(r)}\|_1$。结合全局 $|K|\le\|\chi\|_1$，得到对每个指定整数 $r$ 存在 $C_r$ 使 $|K(x)|\le C_r(1+|x|)^{-r}$。严格过采样有 $B<1/(2h)$，可选择在所需频带为一而在基本频带边缘之前降为零的光滑函数。临界时 $B=1/(2h)$，连续的紧支撑于 $I_h^\circ$ 的函数在边缘附近必为零，不能同时在整个带内为一；即使只要求几乎处处为一，也由连续性得到同样矛盾。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**解答。** 对任意 $x$，选一个最近整数 $n_0$ 使 $|x-n_0h|\le h/2$。若 $j\ge1$，则两个格点 $n_0\pm j$ 与 $x$ 的距离至少为 $(j-1/2)h\ge jh/2$。故

$$
\sum_n |K(x-nh)|\le C\left(1+2\sum_{j\ge1}(1+jh/2)^{-2}\right)
\le C(1+4/h),
$$

最后用正单调函数的积分比较 $\sum_{j\ge1}(1+jh/2)^{-2}\le\int_0^\infty(1+th/2)^{-2}\,dt=2/h$。因而对每个 $x$ 误差级数都绝对收敛，且

$$
|h\sum_n e_n K(x-nh)|\le C\eta(h+4)
$$

在全实轴一致成立。这里没有假定误差序列属于 $\ell^2$；也没有声称把该无穷序列截成有限对称部分和之后，在整个无穷实轴都一致收敛。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**解答。** 换元 $u=t+\delta$ 并利用周期性，得 $(f(\cdot+\delta))^{\wedge}(n)=e^{in\delta}\widehat f(n)$。故平移差系数为 $(e^{in\delta}-1)\widehat f(n)$。Parseval 给

$$
\sum_n|e^{in\delta}-1|^2|\widehat f(n)|^2=\|f(\cdot+\delta)-f\|_2^2.
$$

由于测度归一化，右端不超过 $\omega_f(|\delta|)^2$。取 $\delta_j=\pi/2^{j+1}$，若 $n\in B_j$，则 $\pi/2\le|n\delta_j|<\pi$；而 $|e^{in\delta_j}-1|=2|\sin(n\delta_j/2)|\ge2\sin(\pi/4)=\sqrt2$，正负频率完全对称。因此区块平方和至多为 $\omega_f(\delta_j)^2/2$。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**解答。** 若 Hölder 常数为 $L$，每个区块的绝对和至多 $L(\pi/2)^{3/4}2^{-j/4}$。因此

$$
\sum_{|n|\ge2^J}|\widehat f(n)|
\le\frac{L(\pi/2)^{3/4}}{1-2^{-1/4}}\,2^{-J/4}.
$$

对整数截止频率 $N\ge1$，取 $J=\lfloor\log_2N\rfloor$，则 $2^J\le N<2^{J+1}$，故 $\{|n|\ge N\}\subset\{|n|\ge2^J\}$ 且 $2^{-J/4}\le 2^{1/4}N^{-1/4}$。于是截止频率 $N$ 的系数尾和至多 $C L N^{-1/4}$，其中可取 $C=2^{1/4}(\pi/2)^{3/4}/(1-2^{-1/4})$；同一界由三角不等式控制部分和的一致误差。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**解答。** 对足够大的 $j$，令 $\delta_j=\pi/2^{j+1}$，则区块界为

$$
2^{j/2}\omega_f(\delta_j)\le L(\pi/2)^{1/2}
\left(\log(e/\delta_j)\right)^{-2}.
$$

因 $\log(e/\delta_j)=(j+1)\log2+1-\log\pi$，存在绝对常数 $c>0$ 使它在充分大的 $j$ 时至少为 $cj$。故区块绝对和被 $C L/j^2$ 控制，全部区块的和有限。对足够大 $J\ge2$，尾和由 $\sum_{j\ge J}j^{-2}\le1/(J-1)$ 得 $O(L/J)$，亦控制部分和的最大误差。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**解答。** 对 $n\ne0$，令 $\delta=\pi/|n|$，则系数前的 $e^{in\delta}-1$ 的模恰为二。任何可积函数的单个 Fourier 系数的模不超过其 $L^1(\mu)$ 范数，因此

$$
2|\widehat f(n)|\le\|f(\cdot+\delta)-f\|_1\le\omega_f(\delta),
$$

最后一步用归一化测度。若 $f$ 为 Hölder-$3/4$，得到 $|\widehat f(n)|\le L\pi^{3/4}|n|^{-3/4}/2$。但正数级数 $\sum_{n\ge1}n^{-3/4}$ 发散，因此不能通过逐项和比较得绝对可和。这并不反驳该类函数的实际绝对可和性；平方和区块的估计可以更有效地利用多频率共同的能量限制。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**解答。** 由 $\sum_n|\widehat f(n)|<\infty$，Weierstrass 判别法保证级数 $g(t)=\sum_n\widehat f(n)e^{int}$ 绝对一致收敛，所以 $g$ 连续且可逐项积分。正交性给 $\widehat g(k)=\widehat f(k)$ 对所有整数 $k$。于是 $f-g$ 为连续函数且 Fourier 系数全零，其 Fejér 平均全为零。由连续函数的 Fejér 一致收敛定理，平均趋于 $f-g$，因此 $f=g$。故原 Fourier 级数一致收敛到 $f$。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**解答。** 由递推，

$$
P_1=1+z,\quad Q_1=1-z,\qquad
P_2=1+z+z^2-z^3,\quad Q_2=1+z-z^2+z^3.
$$

写 $A=1+z,\ B=z^2(1-z)$，则 $P_2=A+B,Q_2=A-B$。在 $|z|=1$，平方和为 $2(|A|^2+|B|^2)=2(|1+z|^2+|1-z|^2)=8$，因为后一括号展开为 $2+2|z|^2=4$。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**解答。** 起始 $P_0,Q_0$ 均为常数一，次数 $2^0-1=0$。若第 $j$ 层两者在 $0,\ldots,2^j-1$ 均有符号系数，移位后的 $z^{2^j}Q_j$ 恰在次数 $2^j,\ldots,2^{j+1}-1$ 取符号系数，两频段没有交叠。因此相加或相减后得到完整的符号块，次数恰为 $2^{j+1}-1$。由和差恒等式，在单位圆上

$$
|P_{j+1}|^2+|Q_{j+1}|^2=2|P_j|^2+2|z^{2^j}Q_j|^2=2(|P_j|^2+|Q_j|^2).
$$

初始平方和为二，故第 $j$ 层为 $2^{j+1}$，从而每个多项式的最大模不超过 $2^{(j+1)/2}$。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**解答。** 因 $\|G_j\|_\infty\le\sqrt2\,2^{-j/2}$，一致范数之和有限，所以 $f$ 的级数一致收敛，可以在 Fourier 系数表达的积分中交换和与积分。在每个正频率区间 $2^j,\ldots,2^{j+1}-1$，只有 $G_j$ 产生非零系数，它们的模均为 $2^{-j}$；其他块没有重叠。于是每块系数绝对和为一。对于 $F=\operatorname{Re}f=(f+\bar f)/2$，由于 $f$ 只有正频率，$F$ 的正频率系数恰为原系数的一半，而负频率系数是对应原系数的共轭的一半。故该对称频段的绝对和也为一，累加仍发散。又 $|\operatorname{Re}(f(t+h)-f(t))|\le|f(t+h)-f(t)|$，正则性不降低。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**解答。** 设 $P$ 次数至多 $N\ge1$，单位圆最大模为 $M$。圆内由最大模原理有 $|P|\le M$。令 $R(z)=z^N P(1/z)$，它为多项式且单位圆最大模同为 $M$，所以在 $|w|\ge1$ 时 $|P(w)|=|w|^N |R(1/w)|\le|w|^NM$。对任意 $|z_0|=1$，半径 $1/N$ 的圆周上 $|P(w)|\le(1+1/N)^N M\le eM$，Cauchy 公式给 $|P'(z_0)|\le eNM$。对 $G_j$ 的普通多项式表达 $2^{-j}z^{2^j}P_j(z)$，$N<2^{j+1}$ 且 $M\le\sqrt2\,2^{-j/2}$；由链式法则 $\|G_j'\|_\infty\le e 2^{j+1}\sqrt2\,2^{-j/2}=2e\sqrt2\,2^{j/2}$。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**解答。** 选 $J$ 使 $2^{-J-1}<|h|\le2^{-J}$。低频部分至多

$$
2e\sqrt2|h|\sum_{j=1}^J2^{j/2}
\le\frac{2e\sqrt2}{1-2^{-1/2}}|h|2^{J/2}
\le\frac{2e\sqrt2}{1-2^{-1/2}}\sqrt{|h|}.
$$

高频部分至多

$$
2\sqrt2\sum_{j>J}2^{-j/2}
=\frac{2\sqrt2}{1-2^{-1/2}}\,2^{-(J+1)/2}
<\frac{2\sqrt2}{1-2^{-1/2}}\sqrt{|h|}.
$$

两者相加即给显式 Hölder 常数（在 $0<|h|\le1/2$）。若 $0<\alpha<1/2$，当 $0<|h|\le1$ 时 $|h|^{1/2}\le|h|^\alpha$，所以同一临界反例也是 Hölder-$\alpha$ 函数，却有不绝对可和的系数。因此更低的 Hölder 指数也不能普遍保证绝对可和性。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**解答。** 若 $f$ 的 Lipschitz 常数为 $L$，则 $|f(x+h)-f(x)|,|f(x-h)-f(x)|\le L|h|$，三角不等式给 $\|D_h^2 f\|_\infty\le2L|h|$。函数 $f(x)=|\sin(x/2)|$ 是 $2\pi$ 周期的；由反三角不等式及正弦导数的界，Lipschitz 常数不超过 $1/2$，沿 $x=0$ 的正向差商趋于 $1/2$，故最小 Lipschitz 常数恰为 $1/2$。而

$$
\frac{D_h^2 f(0)}{|h|}
=\frac{2|\sin(h/2)|}{|h|}\longrightarrow1\qquad(h\to0).
$$

因此它的 Zygmund 半范数至少为一，又由普遍上界至多为一，恰好等于 $2L$。因子二是锐的。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**解答。** 直接展开有 $D_h^2 f(x+h)=f(x+2h)+f(x)-2f(x+h)$，故

$$
\Delta_h f(x)=\tfrac12\Delta_{2h}f(x)-\tfrac12D_h^2f(x+h).
$$

对右侧第一差分再用同一恒等式，归纳得

$$
\Delta_h f(x)=2^{-m}\Delta_{2^m h}f(x)-\sum_{j=0}^{m-1}2^{-j-1}D_{2^j h}^2 f(x+2^j h).
$$

若 $0<|h|\le1/2$，令 $m$ 为最小使 $2^m|h|\ge1/2$ 的非负整数，则 $2^m|h|<1$，所以 $2^{-m}\le2|h|$ 且 $m\le\log_2(1/|h|)$。差分范数至多 $2^ {1-m}\|f\|_\infty+(A/2)m|h|$，由前面两界即得 58.2。$m=0$ 时和为空，恒等式也成立。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**解答。** 由一致收敛，可逐项取平移差分。对 $0<|h|\le1$，取 $J=\lfloor\log_2(1/|h|)\rfloor$，因此 $2^J|h|\le1<2^{J+1}|h|$。每个三角项的二阶差分模至多 $\min\{4,2^{2j}|h|^2\}$。乘上振幅后求和得

$$
\sum_{j=0}^J2^j|h|^2=(2^{J+1}-1)|h|^2\le 2|h|,\qquad
4\sum_{j>J}2^{-j}=4\cdot2^{-J}<8|h|.
$$

若 $1<|h|\le\pi$，总一致范数 $\|f\|_\infty\le\sum_{j\ge0}2^{-j}=2$，所以 $\|D_h^2 f\|_\infty\le8<8|h|$。综上 $[f]_{\Lambda_1}\le10$。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**解答。** $h_m=2^{-m}$，在前 $m+1$ 项中，正弦自变量在 $[0,1]$，所以各项 $2^{-j}\sin(2^jh_m)\ge h_m\sin1$。后续项的绝对和至多 $h_m$，故

$$
\frac{f(h_m)-f(0)}{h_m}\ge(m+1)\sin1-1.
$$

由前题 $\|f\|_\infty\le2$、$A\le10$，58.2 给

$$
\frac{|f(h_m)-f(0)|}{h_m}\le8+5m.
$$

因此当 $m\to\infty$，斜率无界且其量级为 $m$；$m=\log_2(1/h_m)$，所以额外对数的尺度确实出现了。对任何 $0<\alpha<1$，上界 $|h|(8+5\log_2(1/|h|))$ 除以 $|h|^\alpha$ 仍有界（大步长用有界性控制），所以该函数属于全部这类 Hölder 空间，但不属于 Lipschitz 类。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**解答。** 通过周期换元，$\widehat{f(\cdot+h)}(n)=e^{inh}\widehat f(n)$，而负平移为相反相位，故乘子为 $e^{inh}+e^{-inh}-2=-4\sin^2(nh/2)$。对 $n\ne0$ 选 $h=\pi/|n|$，则乘子的模为四，所以

$$
|\widehat f(n)|\le\tfrac14\|D_h^2 f\|_\infty\le \frac{\pi A}{4|n|}.
$$

对于显式例子，$\sin(2^j x)=(e^{i2^jx}-e^{-i2^jx})/(2i)$；不同 $j$ 的正频率互异，按一致收敛可逐项积分，因此 $\widehat f(2^j)=2^{-j}/(2i)$，其模正好为 $1/(2\cdot2^j)$。故该非零频率子列上的衰减为 $|n|^{-1}$ 的确切阶。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**解答。** 令 $s=2^j(t+2\pi\ell)$，则 $dt=2^{-j}ds$，且整数 $n$ 保证 $e^{-int}=e^{-in2^{-j}s}$。因此

$$
\frac1{2\pi}\int_{-\pi}^{\pi}2\pi\,2^j\sum_{\ell}k(2^j(t+2\pi\ell))e^{-int}\,dt
=\int_{\mathbb R}k(s)e^{-i(2^{-j}n)s}\,ds
=\psi(2^{-j}n).
$$

第一等号的各积分区间恰拼成整条实线；绝对快速衰减保证可交换求和、积分。第二等号用实线 Fourier 反演，其中 $k$ 的定义已含逆变换的 $1/(2\pi)$ 因子。对第一矩使用 $|t|\le |t+2\pi\ell|=2^{-j}|s|$，同样换元并用三角不等式，

$$
\int_{-\pi}^{\pi}|t||K_j(t)|\frac{dt}{2\pi}
\le2^{-j}\int_{\mathbb R}|s||k(s)|\,ds.
$$

右端有限，因为可任意多次分部积分估计 $k(s)$ 的尾部。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**解答。** $K_j$ 为偶函数，所以对 $t$ 作反号换元并取两表达式的平均，得到

$$
P_j f(x)=\frac12\int_{-\pi}^{\pi}K_j(t)(f(x+t)+f(x-t))\frac{dt}{2\pi}.
$$

又平均值等于第零个 Fourier 系数 $\psi(0)=0$，所以夹在括号中的 $-2f(x)$ 积分贡献为零，得到所需二阶差分表达式。若 $A=[f]_{\Lambda_1}$，则

$$
2^j\|P_j f\|_\infty\le\frac A2\,2^j\int_{-\pi}^{\pi}|t||K_j(t)|\frac{dt}{2\pi}
\le\frac A2\int_{\mathbb R}|s||k(s)|\,ds.
$$

对 $j\ge1$ 取上确界就是所需常数界。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**解答。** 当 $h>0$，基本定理给

$$
D_h^2g(x)=\int_0^h[g'(x+s)-g'(x-s)]\,ds
=\int_0^h\int_{-s}^s g''(x+t)\,dt\,ds.
$$

于是 $\|D_h^2g\|_\infty\le\int_0^h2s\,ds\,\|g''\|_\infty=h^2\|g''\|_\infty$。负步长情形中心差分不变，故界中用 $|h|$。又有 $\|D_h^2 g\|_\infty\le4\|g\|_\infty$，所以可取两项中较小者。若 $g=P_j f$，由 Bernstein 型导数上界与块范数，得

$$
\|D_h^2 P_jf\|_\infty\le B\min\{4\cdot2^{-j},C|h|^2 2^j\}.
$$

前者适于高频、后者适于低频，二者交接的尺度由 $2^j|h|$ 决定。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**解答。** 因为 $\sum_{j\ge1}\|P_j f\|_\infty\le B\sum_{j\ge1}2^{-j}=B$，故一致重建级数的极限是某个连续函数 $u$。由望远镜乘子式，对于任意固定整数 $n$，$\widehat u(n)=\lim_{J\to\infty}\chi(2^{-J}n)\widehat f(n)=\widehat f(n)$。连续函数 $u-f$ 的全部系数为零，所以其 Fejér 和全为零，再由 Fejér 一致收敛定理得 $u=f$。

当 $0<|h|\le1/2$，取 $J=\lfloor\log_2(1/|h|)\rfloor$。由 $2^J|h|\le1$ 及 $2^{J+1}|h|>1$，

$$
C B |h|^2\sum_{j=1}^J2^j=C B |h|^2(2^{J+1}-2)\le2CB|h|,
$$

以及

$$
4B\sum_{j=J+1}^\infty2^{-j}=4B\,2^{-J}<8B|h|.
$$

低频零号块另由其导数界控制，不应误把它计入由 $B$ 定义的正编号块上确界。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**解答。** 在频率 $\pm2^k$ 上，$P_j$ 的乘子为 $\psi(\pm2^{k-j})$。由 $\psi$ 偶、$\psi(1)=1$ 以及在 $|\xi|\le1/2$ 和 $|\xi|\ge2$ 均为零，此乘子仅在 $k=j$ 时非零且等于一。$P_0$ 只保留 $k=0$ 项。因此上一章的例子确有 $P_j f=2^{-j}\sin(2^j x)$、$j\ge1$，零号块为 $\sin x$。对新例子，

$$
P_j f_\alpha=2^{-(1+\alpha)j}\sin(2^j x)
\quad(j\ge0),\qquad
\sum_{j\ge1}2^j\|P_j f_\alpha\|_\infty
=\sum_{j\ge1}2^{-\alpha j}
=\frac{2^{-\alpha}}{1-2^{-\alpha}}.
$$

因为 $\alpha>0$，此和有限。如果直接逐项求导，同样得到 $\sum_{j\ge0}2^{-\alpha j}\cos(2^j x)$，一致收敛。原级数也一致收敛；将有限和的积分恒等式从固定基点取极限，便证明 $f_\alpha$ 连续可微，导数为该余弦级数，而不只是形式上的求导关系。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**解答。** 若 $x-y$ 在模 $N$ 意义下为零，则所有指数项均为一，和为 $N$；否则公比 $\omega=e^{2\pi i(x-y)/N}\ne1$ 而 $\omega^N=1$，故几何和为 $(1-\omega^N)/(1-\omega)=0$。因此代入变换的定义有

$$
N^{-1/2}\sum_\xi\widehat f(\xi)e^{2\pi i\xi x/N}
=N^{-1}\sum_y f(y)\sum_\xi e^{2\pi i\xi(x-y)/N}=f(x).
$$

同理展开平方和，

$$
\sum_\xi|\widehat f(\xi)|^2=N^{-1}\sum_{x,y}f(x)\overline{f(y)}
\sum_\xi e^{-2\pi i\xi(x-y)/N}=\sum_x|f(x)|^2.
$$

两个因子 $N^{-1/2}$ 的乘积正好是 $1/N$，抵消字符正交和中的因子 $N$，所以这组归一化使变换成为酉变换。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**解答。** 若位置支撑为 $A$，则

$$
|\widehat f(\xi)|\le N^{-1/2}\sum_{x\in A}|f(x)|
\le N^{-1/2}|A|^{1/2}\|f\|_2.
$$

对频率支撑 $B$ 的各项取平方再求和，以 Parseval 得 $\|f\|_2^2\le |B||A|\|f\|_2^2/N$，非零函数可除以其平方范数，故 $|A||B|\ge N$。若 $f=a\mathbf{1}_{\{x_0\}}$、$a\ne0$，则 $\widehat f(\xi)=aN^{-1/2}e^{-2\pi i\xi x_0/N}$ 对每个频率非零，所以 $|A|=1,|B|=N$。若 $f(x)=a$ 恒定，则 $\widehat f(0)=a\sqrt N$、其余为零，故 $|A|=N,|B|=1$。两者都取等。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**解答。** 由 $H$ 的生成元为三，频率 $\xi$ 消去 $H$ 当且仅当 $e^{2\pi i\xi\cdot3/12}=1$，即 $\xi$ 为四的倍数。因此 $H^\perp=\{0,4,8\}$。取 $f(x)=e^{2\pi i2x/12}\mathbf{1}_{1+H}(x)$，则位置支撑 $A=\{1,4,7,10\}$，频率支撑 $B=2+H^\perp=\{2,6,10\}$。按照字符和公式，

$$
\widehat f(\xi)=\frac4{\sqrt{12}}e^{-2\pi i(\xi-2)/12}\qquad(\xi\in B),
$$

其余为零。因此非零频率幅度为 $4/\sqrt{12}=2/\sqrt3$，能量和为 $3\cdot(4/3)=4$，与位置四个单位模的点能量相同。若要求单位二范数，只需将 $f$ 乘 $1/2$；支撑不变、变换非零幅度为 $1/\sqrt3$。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**解答。** 若支撑乘积等于 $N$，则在每个 $\xi\in B$ 的逐频率三角及 Cauchy–Schwarz 界都必须取等，否则能量总和严格小于 Parseval 值。故对每个 $\xi$ 有非零常数 $c_\xi$ 使 $f(x)=c_\xi e^{2\pi i\xi x/N}$ 对 $x\in A$ 成立。固定 $x_0\in A,\xi_0\in B$，比较在 $x,x_0$ 及 $\xi,\xi_0$ 的值，得 $(\xi-\xi_0)(x-x_0)=0$ 于模 $N$ 意义下。$H$ 若为 $A-x_0$ 生成的子群，则 $A\subset x_0+H$ 且 $B\subset\xi_0+H^\perp$。由于两个所包含集合的基数乘积为 $|H||H^\perp|=N$，而原集合乘积也为 $N$，两处包含均为相等。若 $N$ 为素数，子群阶只能是一或 $N$，所以等号支撑大小仅为 $(1,N)$ 或 $(N,1)$；对应函数是非零的单点函数或全群上的字符的非零倍数。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**解答。** 对 $|A|\le10$，支撑乘积下界要求频率支撑至少十个，所以十二个频率在基数上不被排除（事实上选择大小十的子群并取其指标函数，就有十个频率，包含于某个十二点集合）。然而若只考察五个频率组成的 $B_0$，能量估计为

$$
\sum_{\xi\in B_0}|\widehat f(\xi)|^2\le |A||B_0|/N\le 10\cdot5/100=1/2.
$$

因此不可能达到总能量的百分之九十。这里总能量为一由 $\|f\|_2=1$ 以及 Parseval 给出，故比较的是能量比例而非非零频率的个数。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**解答。** 端点由三角不等式给 $\|\widehat f\|_\infty\le N^{-1/2}\|f\|_1$，由 Parseval 给 $\|\widehat f\|_2=\|f\|_2$。插值参数 $0\le\theta\le1$ 对应 $1/p=(1-\theta)\cdot1+\theta/2=1-\theta/2$ 和 $1/q=(1-\theta)\cdot0+\theta/2=\theta/2$，故 $q=p/(p-1)$，且端点常数几何平均为 $N^{-(1-\theta)/2}=N^{1/2-1/p}$。由 Riesz–Thorin 得结论。若 $f=\mathbf{1}_{\{x_0\}}$，$\|f\|_p=1$ 对所有 $p$ 成立，而 $\widehat f$ 每个幅度为 $1/\sqrt N$，故 $\|\widehat f\|_q=N^{1/q-1/2}=N^{1/2-1/p}$，包括 $q=\infty$ 时按 $1/q=0$ 理解。因此常数对整个指数范围锐利。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**解答。** 令 $S(p)=\sum_j |v_j|^p$，则 $\log\|v\|_p=p^{-1}\log S(p)$。在 $p=2$ 有 $S(2)=1$，故

$$
\left.\frac d{dp}\log\|v\|_p\right|_{2}=\frac{S'(2)}2
=\frac12\sum_{j:v_j\ne0}|v_j|^2\log|v_j|=-\frac14H(|v|^2).
$$

零坐标各项恒为零，故按 $0\log0=0$ 完全合法。对单位 $f$，Hausdorff–Young 给 $L(p)\le0$、$L(2)=0$。由于 $p-2<0$，$(L(p)-L(2))/(p-2)\ge0$，取左极限得到 $L'(2)\ge0$。使用 $q'(2)=-1$，得

$$
L'(2)=\frac14H(Q)+\frac14H(P)-\frac14\log N,
$$

即 $H(P)+H(Q)\ge\log N$。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**解答。** 令 $A$ 为正概率支撑、$a=|A|$。由 $\log$ 严格凹且权重 $P_x>0$，

$$
H(P)=\sum_{x\in A}P_x\log(1/P_x)\le\log\sum_{x\in A}P_x/P_x=\log a.
$$

等号当且仅当 $1/P_x$ 在支撑上恒定，故 $P_x=1/a$。对题中归一化字符，位置概率均匀于四点，由有限群等号分类得 Fourier 概率均匀于大小 $12/4=3$ 的消去群陪集。因此 $H(P)=\log4$，$H(Q)=\log3$，两者和为 $\log12$，确实取到 Shannon 下界。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**解答。** 对 $\alpha\in(1/2,1)$，取 $p=2\alpha$。由 $q=p/(p-1)=2\alpha/(2\alpha-1)$ 得 $\beta=q/2=\alpha/(2\alpha-1)>1$。又有 $\ell^p$ 范数的对数 $\log\|f\|_{2\alpha}=(1-\alpha)H_\alpha(P)/(2\alpha)$，频率范数对应 $\log\|\widehat f\|_{2\beta}=(1-\beta)H_\beta(Q)/(2\beta)$。令 $a=(1-\alpha)/(2\alpha)>0$，则 $(\beta-1)/(2\beta)=a$、$1/2-1/p=-a$。Hausdorff–Young 的对数式变为

$$
-aH_\beta(Q)\le-a\log N+aH_\alpha(P),
$$

即 $H_\alpha(P)+H_\beta(Q)\ge\log N$。在端点，$\|f\|_1=\sum_x\sqrt{P_x}$、$\|\widehat f\|_\infty=\sqrt{\max_\xi Q_\xi}$，由 $\|\widehat f\|_\infty\le N^{-1/2}\|f\|_1$ 取对数并乘二，

$$
\log\max Q\le-\log N+2\log\sum_x\sqrt{P_x}.
$$

重排即 $H_\infty(Q)+H_{1/2}(P)\ge\log N$。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**解答。** 两点酉变换给 $\widehat f=((\sqrt3+1)/(2\sqrt2),(\sqrt3-1)/(2\sqrt2))$，故

$$
P=(3/4,1/4),\qquad Q=((2+\sqrt3)/4,(2-\sqrt3)/4).
$$

位置熵为 $-(3/4)\log(3/4)-(1/4)\log(1/4)$，频率熵为对应 $Q$ 两分量的 $-q\log q$ 之和。为证明严格不等式，定义二元熵函数

$$
h(t)=-\frac{1+t}{2}\log\frac{1+t}{2}
-\frac{1-t}{2}\log\frac{1-t}{2},\quad 0\le t\le1.
$$

对 $0\le t<1$，$h'(t)=-\tfrac12\log((1+t)/(1-t))=-\sum_{k\ge1}t^{2k-1}/(2k-1)$，由几何级数积分得此展开。再在 $[0,t]$ 逐项积分，$h(0)=\log2$，得到

$$
\log2-h(t)=\sum_{k\ge1}\frac{t^{2k}}{2k(2k-1)}.
$$

令 $t\uparrow1$，连续性给 $h(1)=0$，非负级数中的单调收敛给 $\sum_{k\ge1}(2k(2k-1))^{-1}=\log2$。对 $0<t<1$，在 $k\ge2$ 时 $t^{2k}<t^2$，因此 $\log2-h(t)<t^2\log2$，即 $h(t)>(1-t^2)\log2$。本题 $H(P)=h(1/2)$、$H(Q)=h(\sqrt3/2)$，两处的 $t$ 都在开区间内，且平方和为一，所以

$$
H(P)+H(Q)>\left(2-\tfrac14-\tfrac34\right)\log2=\log2.
$$

这与一般熵不确定性相符，而且通过解析估计证明了严格性。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**解答。** 四个字符为 $\chi_\varnothing=1,\chi_{\{1\}}=x_1,\chi_{\{2\}}=x_2,\chi_{\{1,2\}}=x_1x_2$，所以四个 Fourier 系数依次是 $2,1,-3,4$。噪声算子在次数 $j$ 的分量上乘 $2^{-j}$，得

$$
T_{1/2} f=2+\tfrac12x_1-\tfrac32x_2+x_1x_2.
$$

由 Parseval，$\|f\|_2^2=4+1+9+16=30$，$\|T_{1/2}f\|_2^2=4+1/4+9/4+1=15/2$。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**解答。** 设 $0\le\rho\le1/\sqrt3$。单坐标上 $f=a+bx$，由 $x$ 的奇数阶矩为零、偶数阶矩为一，

$$
\|T_\rho f\|_4^4=a^4+6\rho^2a^2b^2+\rho^4b^4
\le(a^2+b^2)^2=\|f\|_2^4.
$$

对 $n$ 维令 $f=a(x')+x_nb(x')$，$g=T_\rho a$、$h=T_\rho b$，其中后两次算子作用在 $n-1$ 维上，因而 $T_\rho f=g+\rho x_nh$。以归纳假设和 Cauchy–Schwarz 有 $\mathbb E g^4\le\|a\|_2^4$、$\mathbb Eh^4\le\|b\|_2^4$、$\mathbb E g^2h^2\le\|a\|_2^2\|b\|_2^2$。对末坐标的四次展开后代入三界，得到

$$
\|T_\rho f\|_4^4\le(\|a\|_2^2+\|b\|_2^2)^2=\|f\|_2^4.
$$

必要性：若 $\rho>1/\sqrt3$，单坐标例 $f(x)=1+\varepsilon x$ 给出两范数四次幂的差为 $(6\rho^2-2)\varepsilon^2+(\rho^4-1)\varepsilon^4>0$ 对足够小非零 $\varepsilon$ 成立。由此门槛不能提高。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**解答。** 展开 $f^4$ 后只有每个出现坐标的次数皆为偶数的项期望非零，分别对应一个坐标出现四次，或两个不同坐标各出现两次。后者在四次展开中有 $\binom42=6$ 种次序，故

$$
\mathbb E f^4=\sum_i a_i^4+6\sum_{i<j}a_i^2a_j^2
=3\left(\sum_i a_i^2\right)^2-2\sum_i a_i^4.
$$

又 $\|f\|_2^2=\sum_i a_i^2$，于是 $\mathbb E f^4\le3\|f\|_2^4$。取 $a_i=1/\sqrt n$，此时 $\|f\|_2^2=1$、$\mathbb E f^4=3-2/n$，当 $n\to\infty$ 趋近三，所以不可能以与维数无关的更小常数替换 $3^{1/4}$。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**解答。** 令 $Y=f^2$、$\mu=\mathbb EY>0$。把期望分两段，得到

$$
\mu\le\mu/2+\mathbb E[Y\mathbf1_{\{Y>\mu/2\}}]
\le\mu/2+(\mathbb E Y^2)^{1/2}\mathbb P(Y>\mu/2)^{1/2}.
$$

因此 $\mathbb P(Y>\mu/2)\ge\mu^2/(4\mathbb E Y^2)$。对次数不超过 $k$ 的 $f$ 取逆噪声函数 $g=\sum_{|S|\le k}3^{|S|/2}\widehat f(S)\chi_S$，有 $T_{1/\sqrt3}g=f$，所以 $\|f\|_4\le\|g\|_2\le3^{k/2}\|f\|_2$。于是 $\mathbb E Y^2\le9^k\mu^2$，代入得 $\mathbb P(|f|>\|f\|_2/\sqrt2)\ge1/(4\cdot9^k)$。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**解答。** 令 $I=\{1,\ldots,r\}$。由 $\mathbf1_{\{x_i=1\}}=(1+x_i)/2$，

$$
\mathbf1_A=2^{-r}\prod_{i\in I}(1+x_i)=2^{-r}\sum_{S\subseteq I}\chi_S.
$$

故所有 $S\subseteq I$ 的系数为 $2^{-r}$，其余系数为零，且 $\alpha=2^{-r}$。乘以噪声因子并用 Parseval 得

$$
\|T_\rho\mathbf1_A\|_2^2=4^{-r}\sum_{S\subseteq I}\rho^{2|S|}
=4^{-r}(1+\rho^2)^r.
$$

当 $\rho=1/\sqrt3$，结果为 $3^{-r}\le2^{-3r/2}=\alpha^{3/2}$，因为 $3\ge2^{3/2}$。对 $r=0$，指标函数为常数一，二者相等。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**解答。** 翻转 $i$ 坐标改变字符 $\chi_S$ 的符号恰当 $i\in S$。因此 $D_i f=\sum_{S\ni i}\widehat f(S)\chi_S$，由 Parseval，

$$
\mathbb E(D_i f)^2=\sum_{S\ni i}|\widehat f(S)|^2.
$$

对所有 $i$ 相加，每个 $S$ 被统计 $|S|$ 次，得所述能量公式。又均值是 $\widehat f(\varnothing)$，所以 $\operatorname{Var}(f)=\sum_{S\ne\varnothing}|\widehat f(S)|^2\le\mathcal E(f)$，因为非空 $S$ 均满足 $|S|\ge1$。任何非恒定且次数至多一的函数都取等，例如 $f=x_1$，此时方差与能量均为一。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**解答。** 设两点取值 $a,b$，右侧为 $(a-b)^2/2$。替换为 $|a|,|b|$ 不改变左侧且不增加右侧，故可只证非负情形。排除全零后由齐次性归一化并交换，使 $a=\sqrt{1+t}$、$b=\sqrt{1-t}$，$0\le t\le1$。左侧

$$
H(t)=\tfrac12((1+t)\log(1+t)+(1-t)\log(1-t))
$$

与右侧 $G(t)=1-\sqrt{1-t^2}$ 在零点的一阶值（函数值和导数）均为零，而 $G''(t)=(1-t^2)^{-3/2}\ge(1-t^2)^{-1}=H''(t)$ 对 $0\le t<1$ 成立。故积分两次得到 $H(t)\le G(t)$，由连续性延至 $t=1$。当 $t\downarrow0$，$H(t)/G(t)\to1$，因为两者的二阶导数在零都为一。因此任何小于二的能量系数都会使对应的小非零 $t$ 违反不等式，常数二是锐的。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**解答。** 设有限概率空间上 $u>0$，实方向 $v$，直接对 $\operatorname{Ent}(u+sv)$ 在 $s=0$ 求二阶导数，得 $\mathbb E(v^2/u)-(\mathbb Ev)^2/\mathbb Eu\ge0$，由 Cauchy–Schwarz。因此熵在严格正的锥上凸；给任意非负函数同时加 $\varepsilon>0$ 并令其趋零，用 $t\log t$ 在零的连续延拓，证明整个非负锥上的凸性。对两个独立坐标组 $X,Y$，展开定义得到

$$
\operatorname{Ent}(u)=\mathbb E_Y\operatorname{Ent}_X(u)+
\operatorname{Ent}_Y(\mathbb E_X u).
$$

由凸性第二项不超过 $\mathbb E_X\operatorname{Ent}_Y(u)$。取 $X=(x_1,x_2)$、$Y=x_3$，第一项再在固定 $x_3$ 时对 $x_1,x_2$ 分解并用凸性。最终

$$
\operatorname{Ent}(u)\le
\mathbb E_{2,3}\operatorname{Ent}_1(u)+
\mathbb E_{1,3}\operatorname{Ent}_2(u)+
\mathbb E_{1,2}\operatorname{Ent}_3(u).
$$

每个局部熵均固定另外两坐标取熵，外面的期望才平均另外两坐标。这正是三坐标形式。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**解答。** $\mathbb EF=0$。翻转坐标 $i$ 的改变量为 $2a_ix_i$，故可取 $c_i=2|a_i|$、$C=4\sum_i a_i^2$。若至少有一项系数非零，63.4 给出

$$
\mathbb P(|F|\ge t)\le2\exp\left(-\frac{t^2}{2\sum_i a_i^2}\right)\quad(t>0).
$$

直接利用独立性，

$$
\mathbb E e^{\lambda F}=\prod_i\frac{e^{\lambda a_i}+e^{-\lambda a_i}}2
=\prod_i\cosh(\lambda a_i).
$$

$\log\cosh s$ 是偶函数，关于非负 $s$ 的导数 $\tanh s\le s$，因为 $s-\tanh s$ 在零为零且导数为 $\tanh^2s\ge0$。积分便得 $\log\cosh s\le s^2/2$。故 $\log\mathbb E e^{\lambda F}\le\lambda^2\sum_i a_i^2/2=\lambda^2 C/8$，验证了同一指数矩界。若所有 $a_i=0$，则 $F=0$ 恒成立且任何正阈值的尾概率均为零，不使用含零分母的表达式。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**解答。** 记 $d_H(x,y)$ 为二点不同坐标数。$F(x)=\min_{y\in A}d_H(x,y)$，因 $A$ 非空有限，最小值必达到。对任意 $y\in A$，翻转单个坐标最多使 $d_H(x,y)$ 改变一，所以 $d_H(x^{(i)},y)\le d_H(x,y)+1$。对右边取到最小值的 $y$ 得 $F(x^{(i)})\le F(x)+1$；交换 $x,x^{(i)}$ 得反向，故 $|F(x)-F(x^{(i)})|\le1$。取每个 $c_i=1$，当 $n\ge1$ 时 $C=n$，所以

$$
\mathbb P(|F-\mathbb EF|\ge t)\le2e^{-2t^2/n},\qquad t>0.
$$

若 $n=0$，整个立方体只有一点，非空 $A$ 就是该点，故 $F=0$ 恒成立。这个推导不需 $A$ 具有连通性或任何特定形状。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**解答。** 在 $\{-1,1\}$ 值函数的情形，$D_i f=(f(x)-f(x^{(i)}))/2$ 的绝对值是坐标 $i$ 翻转改变函数值这一事件的指标，故 $I_i=\mathbb E(D_i f)^2$。因为 $\chi_S(x^{(i)})$ 当 $i\in S$ 时等于 $-\chi_S(x)$，否则不变，$D_i f=\sum_{S\ni i}\widehat f(S)\chi_S$。由正交归一性得到 $I_i=\sum_{S\ni i}|\widehat f(S)|^2$。对 $i$ 求和，每个 $S$ 被统计 $|S|$ 次，故

$$
I(f)=\sum_S|S|\,|\widehat f(S)|^2.
$$

均值为 $\widehat f(\varnothing)$，由 Parseval 和 $|S|\ge1$ 对非空 $S$ 成立，得到 $\operatorname{Var}(f)=\sum_{S\ne\varnothing}|\widehat f(S)|^2\le I(f)$。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**解答。** 条件于 $x$，相关点 $y$ 的第 $i$ 坐标是 $x_i\eta_i$，其中 $\mathbb E\eta_i=\rho$ 且独立，所以 $\mathbb E[\chi_S(y)\mid x]=\rho^{|S|}\chi_S(x)$。展开 $f$ 并用正交性，得

$$
\operatorname{Stab}_\rho(f)
=\mathbb E[f(x)\mathbb E(f(y)\mid x)]
=\sum_S\rho^{|S|}|\widehat f(S)|^2.
$$

由于 $f$ 取 $\pm1$，$\mathbf1_{\{f(x)\ne f(y)\}}=(1-f(x)f(y))/2$，故 $\operatorname{NS}_\rho=\tfrac12\sum_{S\ne\varnothing}(1-\rho^{|S|})|\widehat f(S)|^2$。关于 $\rho$ 求导并令 $\rho\uparrow1$，有限能量和给出稳定性的左导数 $I(f)=\sum_S |S||\widehat f(S)|^2$，敏感性的左导数为 $-I(f)/2$。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**解答。** 对非空集合 $S$ 且 $|S|=k\ge1$，字符 $\chi_S$ 的唯一非零 Fourier 系数为 $\widehat f(S)=1$。因 $S$ 非空，均值零、方差一。每个 $i\in S$ 的影响度为一，其他坐标影响度为零，所以总影响度 $k$。噪声相关参数 $\rho$ 下稳定性为 $\rho^k$，敏感性为 $(1-\rho^k)/2$。故

$$
\lim_{\rho\uparrow1}\frac{\operatorname{NS}_\rho}{1-\rho}
=\frac12\lim_{\rho\uparrow1}\sum_{j=0}^{k-1}\rho^j
=\frac k2.
$$

若以翻转概率 $(1-\rho)/2$ 作分母，则极限正好为 $I(f)=k$。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**解答。** 三变量多数函数满足

$$
f(x)=\frac{x_1+x_2+x_3-x_1x_2x_3}{2}.
$$

直接按正号坐标数 $0,1,2,3$ 核对，右边依次为 $-1,-1,1,1$，故表达式正确。四个非零 Fourier 系数是三个一次系数 $1/2$ 与三次系数 $-1/2$。每个坐标出现在一个一次项和三次项中，故 $I_i=1/4+1/4=1/2$，总影响度 $3/2$。稳定性为 $3\rho/4+\rho^3/4$，从而其在 $\rho=1$ 处的导数为 $3/4+3/4=3/2$，核对了总影响度公式。又平方系数和恰等于一且常数项零，因此方差一。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**解答。** 单块全部正号的概率为 $a=2^{-k}$；由于块间独立，全部没有成功块的概率为 $v=(1-a)^m$。因此 $\mathbb E f=1-2v$，$\operatorname{Var}(f)=1-(1-2v)^2=4v(1-v)$。翻转某坐标改变函数值，恰当其所在块剩余的 $k-1$ 坐标全部为一，且其他所有块都不是全一。两个事件独立，概率分别 $2^{1-k}$ 与 $(1-2^{-k})^{m-1}$，故 $I_i=2^{1-k}(1-2^{-k})^{m-1}$，所有坐标相同。当 $m=2^k$ 时 $v=(1-2^{-k})^{2^k}\to e^{-1}$，故方差趋 $4e^{-1}(1-e^{-1})>0$。同时 $(1-2^{-k})^{m-1}\to e^{-1}$，所以 $I_i\sim (2/e)2^{-k}=(2/e)k/n$，$n=k2^k$。由 $\log n=k\log2+\log k$，有 $k/n\sim(\log n)/(n\log2)$。因此最大影响度的确是 $(\log n)/n$ 的量级。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**解答。** 因 $|D_i f|=\mathbf1_{\{f(x)\ne f(x^{(i)})\}}$，故 $\|D_i f\|_{4/3}^2=(\mathbb E|D_i f|^{4/3})^{3/2}=I_i^{3/2}$。对偶超收缩界与 Parseval 结合，

$$
\sum_{S\ni i}3^{-|S|}|\widehat f(S)|^2=\|T_{1/\sqrt3}D_i f\|_2^2
\le I_i^{3/2}.
$$

对 $i$ 相加得 $\sum_{S\ne\varnothing}|S|3^{-|S|}|\widehat f(S)|^2\le\sum_i I_i^{3/2}$。在 $1\le |S|\le k$ 时 $|S|3^{-|S|}\ge3^{-k}$，所以

$$
\sum_{1\le|S|\le k}|\widehat f(S)|^2
\le 3^k\sum_iI_i^{3/2}\le 3^k\sqrt\delta\, I.
$$

对 $k=0$ 左边为空和，仍成立。高频 $|S|>k$ 时 $|S|\ge k+1$，于是 $\sum_{|S|>k}|\widehat f(S)|^2\le I/(k+1)$。两界相加就是方差估计。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**解答。** 对非恒定 $f$，$I_i$ 不全零（否则由 Fourier 公式所有非空频率系数均零），故 $\delta>0$。若 $\delta<1$，令 $L=\log(1/\delta)>0$、$k=\lfloor L/(4\log3)\rfloor$。此时 $3^k\sqrt\delta\le e^{-L/4}$、$(k+1)^{-1}<4\log3/L$。将题一方差估计乘 $L$，得

$$
L\operatorname{Var}(f)\le I(Le^{-L/4}+4\log3)\le C_*I
$$

（$Le^{-L/4}$ 的最大值在 $L=4$ 为 $4/e$）。当 $\delta=1$ 时，欲证的总影响下界右边为零，也成立。对于 $n\ge2$，若 $\delta\ge n^{-1/2}$，因为 $\log n\le\sqrt n$、方差不超过一，得到 $\delta\ge\operatorname{Var}(f)\log n/n$。若 $\delta<n^{-1/2}$，则 $L>(\log n)/2$，从 $I\le n\delta$ 得 $n\delta\ge I\ge \operatorname{Var}(f)(\log n)/(2C_*)$。综合两种情形，得到 $\delta\ge\operatorname{Var}(f)\log n/(2C_*n)$，对恒定函数则右侧为零，自然成立。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**解答。** 由噪声稳定性，中心化协方差为 $\sum_{S\ne\varnothing}\rho^{|S|}|\widehat f_n(S)|^2$。对任意固定 $k$，低频部分的权重至多一，题一给出其和至多 $3^k A(f_n)$；高频部分的权重至多 $\rho^{k+1}$，总 Fourier 能量为一，故

$$
0\le\operatorname{Cov}_\rho(f_n)\le3^k A(f_n)+\rho^{k+1}.
$$

对固定 $k$ 令 $n\to\infty$，假设 $A(f_n)\to0$ 给 $\limsup_n\operatorname{Cov}_\rho(f_n)\le\rho^{k+1}$。因为 $0\le\rho<1$，再令 $k\to\infty$ 得上极限不超过零，而协方差非负，所以趋零。稳定性为协方差加 $(\mathbb E f_n)^2$；若均值没有趋零，则该零频贡献仍可能保留。因此仅有中心化协方差消失不能断言未中心化稳定性也消失。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**解答。** Tribes 的影响度公式为 $I_i=2^{1-k}(1-2^{-k})^{2^k-1}\le2^{1-k}$。维数为 $k2^k$，故

$$
A(f)=\sum_{i=1}^{k2^k}I_i^{3/2}\le k2^k\,2^{3(1-k)/2}
=2^{3/2}k2^{-k/2}\to0.
$$

由上一题，对任何固定 $0\le\rho<1$，中心化协方差趋零。又 $\mathbb E f=1-2(1-2^{-k})^{2^k}\to1-2/e$，因此稳定性趋于 $(1-2/e)^2$。噪声敏感性由稳定性转换，趋于 $(1-(1-2/e)^2)/2=(2/e)(1-1/e)$。方差极限为 $4e^{-1}(1-e^{-1})$，所以这个敏感性极限为方差极限的一半，正好等于两次独立且同极限分布的布尔取值不同的概率。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**解答。** 奇偶函数 $f_n$ 的唯一非零 Fourier 系数对应全部坐标，所以均值为零且每个 $I_i=1$。因此最大影响度为一、总影响度为 $n$，$A(f_n)=\sum_i1^{3/2}=n$，不趋零。但固定 $\rho<1$ 时其中心化协方差就是稳定性 $\rho^n\to0$。这给出不满足上一题充分条件而仍具有噪声协方差消失的函数列，故条件 $A(f_n)\to0$ 不是必要条件。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

立方体每个顶点有 $n$ 条关联边。对 $A$ 中的 $m$ 个点数关联边，得到 $nm$，其中内部边均被两个端点各数一次，边界边仅被内部端点数一次。因此 $nm=2e(A)+|\partial_E A|$。另一方面，对固定方向 $i$，布尔函数 $f=2\mathbf1_A-1$ 在翻转时改变正好对应这个方向的边界；每条边从两个端点出发各数一次，点的均匀概率为 $2^{-n}$。故 $I_i(f)=2^{1-n}|\partial_i A|$，对 $i$ 相加得到 $I(f)=2^{1-n}|\partial_E A|$。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

令 $u=\mathbf1_A,\alpha=|A|/2^n$。因为 $u\log u$ 总是零，

$$
\operatorname{Ent}(u)=-\alpha\log\alpha.
$$

固定除第 $i$ 坐标外的所有坐标，若两个 $u$ 值相同，局部熵为零；不同则均值为 $1/2$、局部熵为 $(\log2)/2$，发生概率是 $I_i(f)$。熵乘积不等式于是给出

$$
\alpha\log(1/\alpha)\le\frac{\log2}{2}\sum_i I_i(f)=\frac{\log2}{2^n}|\partial_E A|.
$$

乘以 $2^n/\log2$ 得 $|\partial_E A|\ge m\log_2(2^n/m)$。空集的边界为零，且 $m\log_2(2^n/m)$ 在 $m\downarrow0$ 时趋零，因此按连续延拓成立。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

二元熵 $h_2$ 满足 $h_2(0)=h_2(1)=0,h_2(1/2)=1$，且在 $0<t<1$，

$$
h_2''(t)=-\frac1{(\log2)t(1-t)}<0.
$$

故在两段 $[0,1/2]$ 和 $[1/2,1]$ 上不低于连接端点的弦，且除弦端点外严格大于弦。两条弦分别为 $2t$ 与 $2(1-t)$，所以所求不等式成立且等号恰为 $t=0,1/2,1$。

对末坐标切片，设两片体积为 $a,b$，$m=a+b>0,t=a/m$。内部边界加上跨片的 $|A_+\triangle A_-|$ 恰为总边界。两片分别满足边界下界，跨片数至少 $|a-b|$，因此总边界与目标下界之差至少 $m[h_2(t)-1+|2t-1|]\ge0$。若总边界取等，则两个内部不等式、跨片不等式和二元熵不等式均取等。若 $t=0$ 或 $1$，只有一片非空，由归纳它是子立方体，再固定末坐标即得结论。若 $t=1/2$，跨片数必须为零，所以两片相同，且非空片为子立方体；此时末坐标自由。维数零时非空集合只有一个点，归纳起点成立。反方向由固定 $r$ 个坐标的子立方体体积 $m=2^{n-r}$、边界 $rm$ 直接验证。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

记固定坐标集合为 $R,|R|=r$。若 $i\notin R$，翻转不改变集合归属，$I_i=0$。若 $i\in R$，当且仅当另外 $r-1$ 个固定坐标全部取指定符号时，翻转第 $i$ 坐标会改变归属；该事件概率是 $2^{-(r-1)}$。所以

$$
I(f)=r2^{1-r},\qquad
\mathbb E f=2^{1-r}-1,\qquad
\operatorname{Var}(f)=4\cdot2^{-r}(1-2^{-r}).
$$

边等周下界在这里等于总影响度，而方差下界为上述方差。它们之比为 $r/[2(1-2^{-r})]$，随 $r\to\infty$ 与 $r/2$ 渐近等价（维数同时至少为 $r$）。这展示了小集合上的对数因子增益。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

在 $n=3,m=3$ 时，边等周下界为 $3\log_2(8/3)>4$，因为 $(8/3)^3>2^4$。边界只能是整数，故不少于五。取 $A=\{(1,1,1),(-1,1,1),(1,-1,1)\}$；只有前一个点分别和另两个相邻，共有两条内部边，因此 $|\partial_E A|=3\cdot3-2\cdot2=5$。若 $m=5$，取补集得到体积三且边界完全相同，所以最小值也为五，由刚构造集合的补集达到。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

对 Fourier 字符 $\chi_S$，固定 $X_J$ 后对未固定坐标均匀求平均。若 $S\subseteq J$，其值恒为 $\chi_S(X_J)$；否则未固定的至少一个符号平均为零，整个字符平均为零。故 $g_J=\sum_{S\subseteq J}\widehat f(S)\chi_S$。任何实函数 $u$ 只依赖 $J$ 时，由对未固定坐标求平均可知其 Fourier 系数在 $S\nsubseteq J$ 上为零。因此 $f-g_J$ 与 $g_J-u$ 正交，且

$$
\|f-u\|_2^2=\|f-g_J\|_2^2+\|g_J-u\|_2^2\ge\|f-g_J\|_2^2.
$$

Parseval 给出最小误差恰等于 $\sum_{S\nsubseteq J}|\widehat f(S)|^2$。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

由 $\sum_{S\ni i}3^{-|S|}|\widehat f(S)|^2\le I_i^{3/2}$，对 $|S|\le k$ 有 $3^{-|S|}\ge3^{-k}$，故这一低频块的未加权能量至多 $3^k I_i^{3/2}$。任何 $S\nsubseteq J$ 都含有某个 $i\notin J$；因此对遗漏坐标求和可覆盖相关的所有非负项：

$$
\sum_{\substack{S\nsubseteq J\\|S|\le k}}|\widehat f(S)|^2
\le3^k\sum_{i\notin J}I_i^{3/2}\le3^k\sqrt{\tau}\sum_{i\notin J}I_i
\le3^k\sqrt{\tau}I.
$$

同时 $|S|>k$ 时的能量至多 $(k+1)^{-1}\sum_S|S||\widehat f(S)|^2=I/(k+1)$，这是总影响度公式。通过上一题的条件平均误差恒等式，即得总平方误差至多 $3^k\sqrt{\tau}I+I/(k+1)$。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

$I=0$ 时，所有非空 Fourier 系数均为零，故常值函数就是 $f$，可取 $J=\varnothing$。$I>0$ 时定义 $k=\max(1,\lceil2I/\varepsilon\rceil)$、$\tau=(\varepsilon/(2I3^k))^2$。此时 $3^k\sqrt{\tau}I=\varepsilon/2$，且 $k+1\ge2I/\varepsilon$ 给出 $I/(k+1)\le\varepsilon/2$。由上题得到 $\|f-g_J\|_2^2\le\varepsilon$。每个 $i\in J$ 满足 $I_i\ge\tau$，故 $|J|\tau\le I$，于是

$$
|J|\le\min\left\{n,\frac{I}{\tau}\right\}
=\min\left\{n,\frac{4I^3 3^{2k}}{\varepsilon^2}\right\}.
$$

若 $\tau>1$，因每个影响度是概率，$J$ 为空；上一题的估计仍适用，故不需另行修改参数。此时平方误差就是方差，上述推导仍保证它不超过 $\varepsilon$。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

在固定 $X_J=x_J$ 的纤维上，设 $p=\mathbb P(f=1\mid X_J=x_J)$。条件均值 $g_J=2p-1$。预测 $+1$ 的条件错误概率为 $1-p$，预测 $-1$ 的条件错误概率为 $p$；所以选择多数符号（平局任意）最优，条件最小错误概率是 $\min(p,1-p)=(1-|g_J|)/2$。对 $X_J$ 取平均即得精确公式。由 $|g_J|\le1$ 可知 $1-|g_J|\le1-g_J^2$，且 $\mathbb E(fg_J)=\mathbb Eg_J^2$（条件平均或正交性），所以

$$
\min_h\mathbb P(f\ne h)\le\frac12\mathbb E(1-g_J^2)
=\frac12\mathbb E(f-g_J)^2.
$$

这里最小值遍历所有依赖 $J$ 的布尔函数。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

若 $i\in R$，翻转第 $i$ 坐标使 $\chi_R$ 的符号必变，因此 $I_i=1$；否则不变，$I_i=0$。总影响度为 $|R|$。如果存在 $i\in R\setminus J$，条件均值在每个纤维上都等于零，因为翻转这个自由坐标将 $f=+1$ 与 $f=-1$ 的点一一配对。这样任意仅依赖 $J$ 的布尔预测者在每个纤维上的错误概率恰为 $1/2$，故总体亦为 $1/2$。当 $R\subseteq J$ 时可以直接取 $h=f$，错误为零。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

设 $g$ 的 Fourier 次数不超过 $k$，定义 $h$ 的 Fourier 系数 $\widehat h(S)=3^{|S|/2}\widehat g(S)$。由噪声算子的乘子公式，$T_{1/\sqrt3}h=g$。因此 Bonami 不等式和 Parseval 给

$$
\|g\|_4\le\|h\|_2
=\left(\sum_{|S|\le k}3^{|S|}|\widehat g(S)|^2\right)^{1/2}
\le3^{k/2}\|g\|_2.
$$

另一方面用 Hölder 指数 $3/2,3$，

$$
\mathbb E|g|^2\le(\mathbb E|g|)^{2/3}(\mathbb E|g|^4)^{1/3},
\qquad \|g\|_2\le\|g\|_1^{1/3}\|g\|_4^{2/3}.
$$

合并得 $\|g\|_2\le\|g\|_1^{1/3}3^{k/3}\|g\|_2^{2/3}$。若 $g\ne0$，除去右侧的 $\|g\|_2^{2/3}$ 再立方，得 $\|g\|_2\le3^k\|g\|_1$。零函数时显然成立。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

对次数上界 $k$ 归纳。$k=0$ 时非零常数的非零概率为一。假设次数不超过 $k-1$ 的结论成立。若 $g$ 恒为非零常数，仍直接成立；否则选一个非零 Fourier 项所含坐标 $i$，把函数写为 $g=a(\widehat x_i)+x_i b(\widehat x_i)$，其中 $b$ 是非零次数不超过 $k-1$ 的多项式。归纳假设说明 $\mathbb P(b\ne0)\ge2^{-(k-1)}$。对每个 $b(\widehat x_i)\ne0$ 的其余坐标配置，$a+b,a-b$ 至少一个非零，所以条件非零概率至少 $1/2$。取平均得 $\mathbb P(g\ne0)\ge2^{-k}$。当 $n\ge k$，取 $g=\prod_{i=1}^k(1+x_i)/2$，恰在前 $k$ 个坐标都等于一时非零，非零概率为 $2^{-k}$，其最高 Fourier 项非零、次数恰为 $k$，故达到下界。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

把 $f=\sum_S\widehat f(S)\chi_S$ 在 $x_i=1,-1$ 处分别代入相减并除以二。不含 $i$ 的项相抵，含 $i$ 的项贡献 $\widehat f(S)\chi_{S\setminus\{i\}}$。因此

$$
q_i(\widehat x_i)=\sum_{S\ni i}\widehat f(S)\chi_{S\setminus\{i\}}(\widehat x_i),
$$

次数至多为 $k-1$。因为 $f$ 为布尔函数，$q_i$ 的值为 $-1,0,1$，对给定其余坐标，翻转第 $i$ 个坐标是否改变函数值无关于初始的 $x_i$ 符号，而恰取决于 $q_i$ 是否非零。因此 $I_i=\mathbb P(q_i\ne0)$；若坐标相关，$q_i$ 非零，第二题得 $I_i\ge2^{-(k-1)}$。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

设 $m$ 为相关坐标数。对 $k\ge1$，第三题的估计逐相关坐标求和得 $m2^{-(k-1)}\le\sum_iI_i(f)$。又总影响度恒等式及 Parseval 给

$$
\sum_iI_i(f)=\sum_S|S||\widehat f(S)|^2
\le k\sum_S|\widehat f(S)|^2=k.
$$

从而 $m\le k2^{k-1}$。当 $k=0$，函数是常数，相关坐标为零。若坐标不相关，翻转它对任意输入均不改变函数值。两个输入只要在所有相关坐标上一致，就可以通过依次翻转那些不相关坐标互相转化，中间函数值始终不变。因此函数严格只依赖相关坐标，删去其余坐标不会产生任何错误。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

对每个 $v\in\{-1,1\}^r$，地址指标函数的表示是 $\prod_{j=1}^r(1+v_ja_j)/2$，所以

$$
f(a,y)=\sum_v y_v\prod_{j=1}^r(1+v_ja_j)/2.
$$

每项次数至多 $r+1$，而固定 $v$ 的 Fourier 项 $y_v a_1\cdots a_r$ 系数 $2^{-r}\prod_jv_j$ 非零，其它数据变量对应的项无法取消这一项，故精确次数为 $r+1$。当地址取 $v$ 时，翻转数据符号 $y_v$ 改变输出，故所有 $2^r$ 个数据坐标相关。对任一地址位 $j$，选择两个恰在该位不同的地址 $v,v'$，让 $y_v=1,y_{v'}=-1$，翻转该位就改变输出，故全部 $r$ 个地址位均相关。相关坐标数恰为 $r+2^r=2^{k-1}+k-1$，其中 $k=r+1$，随 $k$ 指数增长，所以任何统一精确坐标数上界都不能只按 $k$ 的固定次多项式增长。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

$f$ 为布尔函数，故 $f^2=1$。$g$ 是次数不超过一的正交投影，所以 $\|g-f\|_2=\sqrt\varepsilon$，$\|g\|_2\le\|f\|_2=1$。由 Cauchy–Schwarz，

$$
\|g^2-1\|_1=\|(g-f)(g+f)\|_1
\le\|g-f\|_2\|g+f\|_2\le 2\sqrt\varepsilon.
$$

立方体上每个符号平方为一，因而 $g^2-1$ 的 Fourier 次数至多二。第68章给 $\|g^2-1\|_2\le3^2\|g^2-1\|_1\le18\sqrt\varepsilon$，平方得 $\|g^2-1\|_2^2\le324\varepsilon$。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

设 $A=\sum_{i=0}^n a_i^2=1-\varepsilon$。展开一次多项式的平方，并用 $x_i^2=1$，得常数项 $A-1$、一次项 $2a_0a_i x_i$ 及二次项 $2a_i a_jx_ix_j$（$1\le i<j$）。由正交性，

$$
(A-1)^2+4\sum_{0\le i<j\le n}a_i^2a_j^2
=\|g^2-1\|_2^2\le324\varepsilon.
$$

故配对能量至多 $81\varepsilon$。令 $m=\max_{0\le i\le n}a_i^2$，则 $\sum_i a_i^4\le mA$。展开平方和，由配对界，

$$
A^2=\sum_i a_i^4+2\sum_{i<j}a_i^2a_j^2\le mA+162\varepsilon.
$$

对 $\varepsilon\le1/2$，$A\ge1/2$，所以 $m\ge A-162\varepsilon/A\ge1-\varepsilon-324\varepsilon=1-325\varepsilon$。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

若 $0\le\varepsilon\le1/2$，选 $j$ 达到最大系数平方 $m$。用 $\chi_0=1,\chi_j=x_j$（$j\ge1$），令 $h=\operatorname{sgn}(a_j)\chi_j$；若 $a_j=0$，符号任取。由于 $f,h\in\{\pm1\}$，$\mathbb E(fh)=|a_j|=1-2\mathbb P(f\ne h)$。又 $0\le |a_j|\le1$，所以

$$
\mathbb P(f\ne h)=\frac{1-|a_j|}{2}\le\frac{1-m}{2}\le\frac{325}{2}\varepsilon\le163\varepsilon.
$$

若 $\varepsilon>1/2$，取与 $\mathbb E f$ 同符号的常数（平局任取），错误不超过 $1/2$，仍小于 $163\varepsilon$。反方向，对任意常数或符号坐标 $h$，它在一次投影的目标子空间内，故由正交投影最小化平方误差，

$$
\varepsilon=\|f-g\|_2^2\le\|f-h\|_2^2=4\mathbb P(f\ne h)=4\delta.
$$

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

若 $\mathbb E f=0$，则 $a_0=0$，与两个常数的相关性都为零，不一致概率都恰为 $1/2$。在 $0\le\varepsilon<1/326$ 时，第二题给 $m\ge1-325\varepsilon>0$，故达到最大值的指标必非零，得到真正的单坐标 $h=\pm x_j$，而第三题的估计给 $\mathbb P(f\ne h)\le325\varepsilon/2$。更一般地，只要最大一次系数的绝对值严格为正，就存在一个单坐标近似的错误小于 $1/2$，优于任何常数；上述小误差条件正保证这一性质，并提供定量集中界。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

设 $\alpha=2^{-r}$。常数系数 $a_0=\mathbb E f_r=1-2\alpha$。对 $1\le i\le r$，在 $A_r$ 内 $X_i=1$，而 $\mathbb EX_i=0$，因此 $\mathbb E f_rX_i=-2\mathbb E(\mathbf1_{A_r}X_i)=-2\alpha$。其余坐标独立于 $A_r$，一次系数为零。对 $r\ge3$，$1-2\alpha>2\alpha$，故与任意常数或符号坐标的最大相关为 $1-2\alpha$，最小错误概率为 $\alpha$，由常数一达到。高次能量由 Parseval 给

$$
\varepsilon_r=1-(1-2\alpha)^2-r(2\alpha)^2=4\alpha-4(r+1)\alpha^2.
$$

因此 $\varepsilon_r/\alpha=4[1-(r+1)2^{-r}]\to4$，而最小错误概率恰为 $\alpha$。所以两者的比值趋于 $1/4$，不可能对所有函数建立最小错误是 $o(\varepsilon)$ 的统一估计。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

记 $R_if(x)=f(x^i)$。翻转为保持测度的自逆映射，故 $R_i^*=R_i$ 与 $R_i^2=I$。由 $D_i=(I-R_i)/2$ 得 $D_i^*=D_i$ 且 $D_i^2=(I-2R_i+I)/4=D_i$。因此 $\mathbb E[D_i fD_i g]=\mathbb E[fD_i g]$，求和即 $\mathcal E(f,g)=\mathbb E[fLg]$。

在 Fourier 基上，若 $i\in S$，则翻转 $\chi_S$ 改变符号，$D_i\chi_S=\chi_S$；否则为零。因而 $L\chi_S=|S|\chi_S$。乘子 $e^{-t|S|}e^{-s|S|}=e^{-(t+s)|S|}$ 给出半群性质，对其求导得到 $dP_tf/dt=-LP_tf$。有限和允许逐项计算，故

$$
\frac d{dt}\|P_tf\|_2^2
=-2\mathbb E[(P_tf)L(P_tf)]=-2\mathcal E(P_tf,P_tf).
$$

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

若 $a>b>0$，由积分表示和 Cauchy–Schwarz，

$$
\begin{aligned}
(a^{q/2}-b^{q/2})^2
&=\frac{q^2}{4}\left(\int_b^a 1\cdot s^{(q-2)/2}\,ds\right)^2\\
&\le\frac{q^2}{4}(a-b)\frac{a^{q-1}-b^{q-1}}{q-1}.
\end{aligned}
$$

交换 $a,b$ 可处理反序；$b=0$ 可令正的下端趋于零，因 $q>1$ 所有相关幂均连续至零。$a=b$ 时两边皆零。$q=2$ 时被积因子为常数，两边恰是 $(a-b)^2$，因此总取等；若 $a\ne b$ 且 $q\ne2$，非退化区间上 $s^{(q-2)/2}$ 非恒定，Cauchy–Schwarz 严格。

代入每个坐标的二点值、除以四并求期望与坐标和，得到

$$
\mathcal E(u^{q/2},u^{q/2})\le
\frac{q^2}{4(q-1)}\mathcal E(u^{q-1},u).
$$

最后将第六十三章的对数 Sobolev 不等式用于 $u^{q/2}$，左端为 $\operatorname{Ent}(u^q)$，从而得到系数 $q^2/[2(q-1)]$ 的熵界。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

记 $M=\mathbb Eu^q$，在严格正值及有限空间上求导合法。由于 $u'=-Lu$，

$$
M'=q'\mathbb E[u^q\log u]+q\mathbb E[u^{q-1}u']
=q'\mathbb E[u^q\log u]-q\mathcal E(u^{q-1},u).
$$

于是

$$
\begin{aligned}
\frac d{dt}\frac{\log M}{q}
&=-\frac{q'}{q^2}\log M+\frac{q'}{qM}\mathbb E[u^q\log u]
-\frac{\mathcal E(u^{q-1},u)}{M}\\
&=\frac{q'}{q^2M}\operatorname{Ent}(u^q)
-\frac{\mathcal E(u^{q-1},u)}M.
\end{aligned}
$$

若 $q'=2(q-1)>0$，上一题的熵界可以直接乘以正系数，所得第一项至多 $\mathcal E(u^{q-1},u)/M$，抵消第二项。故导数非正。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

解微分方程 $q'(t)=2(q(t)-1)$、$q(0)=p>1$，得到 $q(t)=1+(p-1)e^{2t}$。对严格正函数 $h$，第三题保证 $\|P_th\|_{q(t)}\le\|h\|_p$。任意实或复函数 $f$ 均满足 $|P_tf|\le P_t|f|\le P_t(|f|+\epsilon)$；取范数并令 $\epsilon\downarrow0$，由有限集合上的连续性即得 $\|P_tf\|_{q(t)}\le\|f\|_p$。

若 $0<\rho\le\sqrt{(p-1)/(q-1)}$，取 $t=-\log\rho$，则 $q(t)\ge q$；概率测度上的范数单调性给出 $\|T_\rho f\|_q\le\|P_tf\|_{q(t)}\le\|f\|_p$。若 $\rho=0$，使用 $|\mathbb Ef|\le\|f\|_p$ 即可。特别地，$p=3/2,q=3$ 时 $\sqrt{(p-1)/(q-1)}=\sqrt{(1/2)/2}=1/2$，由下一题知这已是最大参数。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

取 $f_\epsilon=1+\epsilon x_1$、$0<\epsilon<1$。对有限 $r\ge1$，在零处 Taylor 展开：

$$
\frac{(1+\epsilon)^r+(1-\epsilon)^r}2
=1+\tfrac12 r(r-1)\epsilon^2+o(\epsilon^2),
$$

再作 $1/r$ 次幂，得 $\|f_\epsilon\|_r=1+\tfrac12(r-1)\epsilon^2+o(\epsilon^2)$。$T_\rho f_\epsilon=1+\rho\epsilon x_1$，故全体函数上的超收缩蕴含

$$
1+\tfrac12(q-1)\rho^2\epsilon^2+o(\epsilon^2)
\le1+\tfrac12(p-1)\epsilon^2+o(\epsilon^2).
$$

减去一、除以 $\epsilon^2/2$ 并令 $\epsilon\downarrow0$，得到 $(q-1)\rho^2\le p-1$。若 $p=1<q$，则只有 $\rho=0$ 可能，此时平均算子确满足 $\|T_0 f\|_q=|\mathbb Ef|\le\|f\|_1$。另若 $p=q=1$，条件期望的三角不等式及 $Y$ 的均匀边缘给出 $\mathbb E_X|T_\rho f(X)|\le\mathbb E_Y|f(Y)|$，故所有 $\rho\in[0,1]$ 皆可行。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

设 $f=\mathbf1_A$，$\alpha=\mathbb Ef$。Fourier 乘子及 Parseval 给出 $\|T_\rho f\|_2^2=\sum_{j=0}^n\rho^{2j}W_j$。由第七十章在 $p=1+\rho^2,q=2$ 的超收缩（$0<\rho\le1$），

$$
\sum_{j=0}^n\rho^{2j}W_j\le\|f\|_{1+\rho^2}^2
=\alpha^{2/(1+\rho^2)}.
$$

因为 $W_j\ge0$，且 $j\le k$ 时 $\rho^{2j}\ge\rho^{2k}$，故

$$
\rho^{2k}\sum_{j=0}^k W_j
\le\sum_{j=0}^n\rho^{2j}W_j\le\alpha^{2/(1+\rho^2)}.
$$

除以正的 $\rho^{2k}$ 就得到合计界，单层也受该合计界约束。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

记 $L=\log(1/\alpha)>0$，$s=\rho^2$。由第一题及恒等式 $\alpha^{2/(1+s)}=\alpha^2e^{2Ls/(1+s)}$，有

$$
\sum_{j=0}^k W_j\le\alpha^2s^{-k}e^{2Ls}.
$$

对 $s^{-k}e^{2Ls}$ 的对数求导为 $2L-k/s$，二阶导数为 $k/s^2>0$。若 $1\le k\le 2L$，唯一无约束最小点 $s=k/(2L)$ 位于 $(0,1]$，代入得到 $\alpha^2(2eL/k)^k$。若 $k>2L$，同一候选参数会大于一，超出噪声参数允许范围；此时直接用 Parseval 的 $\sum_{j=0}^k W_j\le\|f\|_2^2=\alpha$。

当 $\alpha=0$ 时 $f=0$，每一层均为零；当 $\alpha=1$ 时 $f=1$，只剩零层 $W_0=1$。无需在这两个情形中取对数或选取上述参数。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

由 $T_\rho$ 的条件期望表示，联合概率是 $\mathbb E[\mathbf1_A(X)T_\rho\mathbf1_B(X)]$。噪声算子自伴且 $T_{\sqrt\rho}^2=T_\rho$，因为它们在 Fourier 基上的乘子为 $(\sqrt\rho)^{|S|}$（零层为一）。若 $0<\rho\le1$，则第七十章以 $p=1+\rho,q=2$、噪声参数 $\sqrt\rho$ 给出

$$
\begin{aligned}
\mathbb P(X\in A,Y\in B)
&=\langle T_{\sqrt\rho}\mathbf1_A,T_{\sqrt\rho}\mathbf1_B\rangle\\
&\le\|T_{\sqrt\rho}\mathbf1_A\|_2\|T_{\sqrt\rho}\mathbf1_B\|_2\\
&\le\alpha^{1/(1+\rho)}\beta^{1/(1+\rho)}.
\end{aligned}
$$

若 $\rho=0$，独立性给出精确的 $\alpha\beta$；$\rho=1$ 时 $Y=X$，联合概率为 $\mathbb P(A\cap B)\le\sqrt{\alpha\beta}$。任一个集合为空时两边皆为零。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

将第三题用于 $B=A$、再除以 $\alpha>0$ 得保持概率至多 $\alpha^{(1-\rho)/(1+\rho)}$。指定参数下，指数为 $(1/3)/(5/3)=1/5$，保持概率不超过 $2^{-15/5}=1/8$，所以离开概率至少 $7/8$。

若要求该上界不超过 $1/4$，等价于

$$
15\frac{1-\rho}{1+\rho}\ge2
\quad\Longleftrightarrow\quad
13\ge17\rho.
$$

因此 $0\le\rho\le13/17$ 就足够，且对于这一上界是最大允许区间。未由此断言实际概率在 $\rho>13/17$ 时一定大于 $1/4$。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

每个固定坐标的指示函数为 $(1+\sigma_ix_i)/2$，独立相乘即

$$
f(x)=2^{-r}\sum_{S\subseteq R}\left(\prod_{i\in S}\sigma_i\right)\chi_S(x).
$$

由 Fourier 基正交性，非零系数恰对应 $S\subseteq R$，绝对值为 $2^{-r}=\alpha$。故 $W_k=\alpha^2\binom rk$，且 $\sum_{k=0}^rW_k=\alpha^22^r=\alpha$，与 Parseval 一致。

给定 $X\in A$，对所有 $i\in R$ 已有 $X_i=\sigma_i$。噪声条件独立，坐标保持率为 $(1+\rho)/2$，故要求全部固定坐标不翻转的概率是 $((1+\rho)/2)^r$。第三题给出其上界 $2^{-r(1-\rho)/(1+\rho)}$。$\rho=0$ 时两边均为 $2^{-r}$；$\rho=1$ 时两边均为一。因此两个端点均取等。这也包含 $r=0$（全集）的情形。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

因为 $f>0$ 且空间有限，$\log f$ 有界。于是 $r\to0$ 时，

$$
\mathbb E f^r=1+r\mathbb E\log f+O(r^2),\qquad
\log\mathbb E f^r=r\mathbb E\log f+O(r^2).
$$

所以 $\log M_r(f)=r^{-1}\log\mathbb E f^r\to\mathbb E\log f=\log M_0(f)$，指数化得到连续性。

若 $0<r<1$，函数 $v\mapsto v^r$ 凹，由条件 Jensen 得 $(P_tf)^r\ge P_t(f^r)$。取全体输入期望后，噪声保持均匀分布，故 $\mathbb E(P_tf)^r\ge\mathbb E f^r$，最后取正的 $1/r$ 次幂保持方向。若 $r<0$，该幂函数凸，所以 $\mathbb E(P_tf)^r\le\mathbb E f^r$，取负的 $1/r$ 次幂反转方向，仍得 $M_r(P_tf)\ge M_r(f)$。若 $r=0$，同样用凹函数 $\log$ 得 $\mathbb E\log(P_tf)\ge\mathbb E\log f$，指数化即可。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

令 $a\ge b>0$。不论 $r$ 正负，

$$
(a^{r/2}-b^{r/2})^2
=\frac{r^2}{4}\left(\int_b^a v^{r/2-1}dv\right)^2
\le\frac{r^2}{4}(a-b)\int_b^a v^{r-2}dv .
$$

因 $r<1$，最后的积分为 $(a^{r-1}-b^{r-1})/(r-1)$，分子分母均非正或负，所以积分非负。写成

$$
(a^{r/2}-b^{r/2})^2\le
-\frac{r^2}{4(1-r)}(a-b)(a^{r-1}-b^{r-1}).
$$

反序时交换 $a,b$ 得同式。逐坐标取两个值 $u(x)$、$u(x^i)$、除以四并求和取期望，得到 $\mathcal E(u^{r/2},u^{r/2})\le-[r^2/(4(1-r))]\mathcal E(u^{r-1},u)$。对 $u^{r/2}$ 应用第63章的对数 Sobolev 不等式，左端成为 $\operatorname{Ent}(u^r)$，得

$$
\operatorname{Ent}(u^r)\le-\frac{r^2}{2(1-r)}\mathcal E(u^{r-1},u).
$$

由于 $u\mapsto u^{r-1}$ 递减，每坐标的差值乘积非正，故 $\mathcal E(u^{r-1},u)\le0$，使右端为非负。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

令 $u=P_tf$，$r=1-(1-p)e^{2t}$、$N=\mathbb Eu^r$。在 $r\ne0$ 处，$\partial_t u=-Lu$，逐项求导得

$$
N'=r'\mathbb E[u^r\log u]-r\,\mathcal E(u^{r-1},u).
$$

因 $\log M_r(u)=r^{-1}\log N$，由商法则，

$$
(\log M_r(u))'=\frac{r'}{r^2N}\operatorname{Ent}(u^r)-\frac{\mathcal E(u^{r-1},u)}N.
$$

注意 $r'=-2(1-r)<0$。将第二题熵上界乘以这一负系数时方向反转，得到第一项不小于 $\mathcal E(u^{r-1},u)/N$，而右式第二项正为该值的相反数，所以导数非负。

函数 $r(t)$ 的唯一零点为 $t_*=\tfrac12\log(1/(1-p))>0$。半群作用于严格正函数不改变其正下界（条件平均至少是 $\min f>0$），也不超过原上界，因此 $\log u(t)$ 一致有界。应用第一题展开，误差 $O(r^2)$ 在 $t_*$ 的邻域内统一成立，故 $\log M_{r(t)}(u(t))$ 在此处连续趋于 $\mathbb E\log u(t_*)$。既然两侧各自非减且零点连续，整体非减。由 $u(0)=f,r(0)=p$，即得 $M_{r(t)}(P_tf)\ge M_p(f)$。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

给定 $q\le p$，令 $t_0=\frac12\log((1-q)/(1-p))\ge0$，则 $r(t_0)=q$。只要 $0<\rho\le\sqrt{(1-p)/(1-q)}$，$t=-\log\rho\ge t_0$。由第三题及固定指数的单调性，

$$
M_q(T_\rho f)=M_q(P_{t-t_0}P_{t_0}f)\ge M_q(P_{t_0}f)\ge M_p(f).
$$

$\rho=0$ 输出为常数 $\mathbb Ef$，用凹幂 Jensen 得 $M_p(f)\le\mathbb Ef$。这证明充分性。

对必要性，令 $f_\epsilon=1+\epsilon x_1$，$0<\epsilon<1$。对 $r\ne0$，计算两点均值 $(1/2)[(1+\epsilon)^r+(1-\epsilon)^r]=1+r(r-1)\epsilon^2/2+o(\epsilon^2)$，再取 $1/r$ 次幂，得 $M_r(f_\epsilon)=1+(r-1)\epsilon^2/2+o(\epsilon^2)$。若 $r=0$，几何平均 $\sqrt{1-\epsilon^2}=1-\epsilon^2/2+o(\epsilon^2)$ 与同式一致。噪声输出为 $1+\rho\epsilon x_1$，所以不等式对所有正函数成立必蕴含

$$
(q-1)\rho^2\ge p-1
\quad\Longleftrightarrow\quad
\rho^2\le\frac{1-p}{1-q}.
$$

这证明阈值必要。$p=1/2,q=-1$ 时最大参数为 $\sqrt{(1/2)/2}=1/2$。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

设集合为 $A$，质量 $\alpha=\mathbb P(A)>0$。当 $\rho<1$，立方体上每个输入点到每个输出点的条件转移概率均严格正，故 $T_\rho\mathbf1_A>0$ 处处成立。将定理应用于严格正的 $\mathbf1_A+\epsilon$，其输出为 $T_\rho\mathbf1_A+\epsilon$。当 $\epsilon\downarrow0$，输出仍有严格正的有限点值极限，故任意有限实指数的广义平均都连续；原 $p>0$ 指数的幂平均亦对零值连续，因而可取极限。

对 $p=1/2,q=0$，最大参数为 $\sqrt{1/2}$。所以 $0\le\rho\le1/\sqrt2$ 时

$$
\exp\bigl(\mathbb E\log T_\rho\mathbf1_A\bigr)
\ge(\mathbb E\sqrt{\mathbf1_A})^2=\alpha^2.
$$

左端就是有限立方体上全部输出点值的几何平均。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

由于 $f\ge0,g>0$，写 $f^p=(fg)^p g^{-p}$。取通常 Hölder 指数 $1/p>1$、$1/(1-p)>1$，

$$
\mathbb E f^p\le(\mathbb E fg)^p
(\mathbb E g^{-p/(1-p)})^{1-p}.
$$

记 $p'=p/(p-1)$。对不等式取正的 $1/p$ 次幂，得 $M_p(f)\le(\mathbb E fg)(\mathbb E g^{p'})^{(1-p)/p}=(\mathbb E fg)/M_{p'}(g)$。因后者分母严格正有限，可乘回得到所求。$f\ge0$ 只需使用其正幂和乘积，故允许有零值；$g$ 要进入负幂表达，需要严格正（此处先限制为有限空间，避免零值或非可积问题）。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

对 $0<\rho<1$ 和非空 $A,B$，$T_\rho\mathbf1_B$ 严格正。第一题用在 $f=\mathbf1_A,g=T_\rho\mathbf1_B$ 上得到

$$
\mathbb P(X\in A,Y\in B)
\ge\alpha^{1/p_1} M_{p_1'}(T_\rho\mathbf1_B).
$$

若 $\rho^2\le(1-p_1)(1-p_2)$，利用 $1-p_1'=1/(1-p_1)$ 可改写为 $\rho^2\le(1-p_2)/(1-p_1')$，正好满足第72章定理输入指数 $p_2$、输出指数 $p_1'<0$ 的阈值。故最后一项至少 $\alpha^{1/p_1}M_{p_2}(\mathbf1_B)=\alpha^{1/p_1}\beta^{1/p_2}$。选择 $p_1=p_2=1-\rho$ 给 $(\alpha\beta)^{1/(1-\rho)}$。$\rho=0$ 时输出独立，概率恰为 $\alpha\beta$，也等于对称下界在零处的表达。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

记 $A_0=\log(1/\alpha)>0,B_0=\log(1/\beta)>0$。最大化 $\alpha^{1/p_1}\beta^{1/p_2}$ 等价于最小化 $A_0/p_1+B_0/p_2$。如果约束 $(1-p_1)(1-p_2)\ge\rho^2$ 为严格不等，那么可增大 $p_2$ 至使约束取等，而目标降低，故只需要考虑等号。令 $u=1-p_1$、$1-p_2=\rho^2/u$，其范围为 $\rho^2<u<1$。目标 $h(u)=A_0/(1-u)+B_0u/(u-\rho^2)$ 在两端趋无穷。其二阶导数为 $2A_0/(1-u)^3+2B_0\rho^2/(u-\rho^2)^3>0$，所以唯一临界点即全局极小。令一阶导为零得到 $\sqrt{A_0}/(1-u)=\rho\sqrt{B_0}/(u-\rho^2)$，解出

$$
u_*=\frac{\rho^2\sqrt{A_0}+\rho\sqrt{B_0}}{\sqrt{A_0}+\rho\sqrt{B_0}}.
$$

可见 $\rho^2<u_*<1$，因为分子分别减去 $\rho^2$ 倍分母或者被分母减去分子，都给正值。回代 $p_1=1-u_*,p_2=1-\rho^2/u_*$，

$$
p_1=\frac{(1-\rho^2)\sqrt{A_0}}{\sqrt{A_0}+\rho\sqrt{B_0}},
\quad
p_2=\frac{(1-\rho^2)\sqrt{B_0}}{\sqrt{B_0}+\rho\sqrt{A_0}}.
$$

故极小的目标值为 $(A_0+B_0+2\rho\sqrt{A_0B_0})/(1-\rho^2)$，负指数化即所求下界。此最优性只在双参数定理族内成立。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

此处 $\alpha\beta=2^{-10}$，$1/(1-\rho)=2$，对称下界为 $2^{-20}$。而 $A_0=9\log2,B_0=\log2$，$\sqrt{A_0B_0}=3\log2$，故第三题最优目标值为

$$
\frac{(9+1+3)\log2}{3/4}=\frac{52}{3}\log2.
$$

不对称优化下界是 $2^{-52/3}$，大于 $2^{-20}$（改善倍数 $2^{8/3}$）。也可直接核对 $p_1=9/14,p_2=3/10$，此时 $(1-p_1)(1-p_2)=(5/14)(7/10)=1/4=\rho^2$，且 $9/p_1+1/p_2=14+10/3=52/3$。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

令 $A$ 与 $B$ 在同一组 $r$ 个坐标上分别固定为正、负。$X$ 均匀给 $\mathbb P(X\in A)=2^{-r}$。条件于 $X\in A$，每个这些坐标必须翻转才有 $Y\in B$，而噪声翻转独立，其翻转概率为 $(1-\rho)/2$。其他坐标不设限制，故联合概率恰为

$$
2^{-r}((1-\rho)/2)^r.
$$

在 $r=4,\rho=1/2$，结果为 $2^{-12}$。两集合质量均为 $2^{-4}$，第二题的对称下界为 $(2^{-8})^{1/(1/2)}=2^{-16}$，第71章的上界为 $(2^{-8})^{1/(3/2)}=2^{-16/3}$，确有 $2^{-16}\le2^{-12}\le2^{-16/3}$。

若 $\rho=0$，每个坐标的输出独立均匀，所以精确概率就是质量乘积 $2^{-2r}$，上下界皆等号。若 $\rho=1$，输出恒等输入，如果 $r\ge1$，两个子立方体不交，联合概率为零；因此此端点不可能有仅凭两个正质量就严格正的普遍下界。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

由正交性及半群乘子，每个非空 $S$ 对 $\sum_i\|P_tD_i f\|_2^2$ 的贡献为 $|S|e^{-2t|S|}|\widehat f(S)|^2$。乘二并对 $t$ 积分，因 $\int_0^\infty 2|S|e^{-2t|S|}dt=1$，即得 $\operatorname{Var}f$。写 $D_i f=x_i g_i(x_{\widehat i})$ 后，$P_tD_i f=e^{-t}x_iP_t^{\widehat i}g_i$。完整超收缩给 $\|P_t^{\widehat i}g_i\|_2\le\|g_i\|_{1+e^{-2t}}$；代入积分并置 $u=e^{-2t}$，有 $-du=2e^{-2t}dt$，故

$$
\operatorname{Var}f\le\sum_i\int_0^1\|g_i\|_{1+u}^2du=\sum_i\int_0^1\|D_i f\|_{1+u}^2du.
$$

相等的最后一步使用 $|x_i|=1$。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

非零函数令 $R=\|g\|_2/\|g\|_1\ge1$，$a=\log R$。由 $1/(1+u)=\theta+(1-\theta)/2$ 解得 $\theta=(1-u)/(1+u)$，Hölder 给 $\|g\|_{1+u}\le\|g\|_1^\theta\|g\|_2^{1-\theta}$。于是平方后

$$
\|g\|_{1+u}^2\le\|g\|_2^2e^{-2a\theta}\le\|g\|_2^2e^{-a(1-u)}.
$$

若 $a>0$，积分的指数因子为 $(1-e^{-a})/a$，不超过 $\min(1,1/a)\le2/(1+a)$。若 $a=0$，积分上界直接为 $\|g\|_2^2$，比统一界 $2\|g\|_2^2$ 更强。若 $g=0$，原积分为零，约定右端贡献为零即可，无须计算零除零。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

逐坐标将上一题应用于第一题的积分，得到

$$
\operatorname{Var}f\le 2\sum_{i:D_if\ne0}\frac{\|D_if\|_2^2}{1+\log(\|D_if\|_2/\|D_if\|_1)}.
$$

对 $f=x_1$，均值零、方差一，唯一非零差分 $D_1 f=x_1$ 的所有幂范数均为一，因此能量积分及超收缩所得积分恰为一；统一对数式右端为二。两者的差来自对积分的粗估，不是方差恒等式的误差。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

布尔差分的绝对值恰为翻转指示函数，故 $\|D_i f\|_1=I_i$、$\|D_i f\|_2^2=I_i$。对 $I_i>0$ 代入得到

$$
V\le2\sum_i\frac{I_i}{1+\tfrac12\log(1/I_i)}\le4\sum_i\frac{I_i}{1+\log(1/I_i)},\qquad V=\operatorname{Var}f.
$$

零项按零解释。令 $I=\sum_iI_i$、$\delta=\max_iI_i$。若 $\delta=0$，函数沿每条边不变，即为常数。否则第一式给 $I\ge V(1+\tfrac12\log(1/\delta))/2$，特别地 $I\ge V\log(1/\delta)/4$。又 $I\le n\delta$。当 $n\ge2$ 且 $\delta<n^{-1/2}$ 时，代入 $\log(1/\delta)>\tfrac12\log n$ 得 $\delta\ge V\log n/(8n)$；其余情形用 $\log n\le\sqrt n$、$V\le1$ 得 $\delta\ge n^{-1/2}\ge V\log n/n$。后一初等不等式由 $\sqrt x-\log x$ 在 $x>0$ 的最小值 $2-\log4>0$ 可证。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

设 $r\ge1$，$\alpha=2^{-r}$。由于 $f$ 的均值为 $2\alpha-1$，方差为 $4\alpha(1-\alpha)$。对于参与限制的坐标，翻转是否改变 $f$ 恰取决于其余 $r-1$ 个受限坐标是否均取指定值，概率为 $2^{1-r}=2\alpha$；其他坐标的影响度为零。因此第一 Talagrand 形式的右端为

$$
\frac{4r\alpha}{1+\frac{r-1}{2}\log2}\sim\frac{8}{\log2}\alpha.
$$

实际方差 $\sim 4\alpha$，故两者同为 $\Theta(2^{-r})$，且上界与实际值之比趋于 $2/\log2$。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

有限 Fourier 和可逐项求导：

$$
C_f'(\rho)=\sum_{S\ne\varnothing}|S|\rho^{|S|-1}|\widehat f(S)|^2.
$$

$g_i$ 在剩余坐标的频率 $S\setminus\{i\}$ 上系数为 $\widehat f(S)$（$i\in S$）。噪声乘子 $\sqrt\rho$ 的平方贡献为 $\rho^{|S|-1}$，求和于 $i$ 后即为上式，因此 $C_f'(\rho)=\sum_i\|T_{\sqrt\rho}^{\widehat i}g_i\|_2^2$。当 $\rho=0$，仅单元素频率留下，导数为 $\sum_i|\widehat f(\{i\})|^2$；此处常数乘子为一。$\rho=1$ 处导数为 $\sum_i\|D_i f\|_2^2$。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

布尔差分 $g_i$ 的绝对值仅取零、一，非零概率为 $I_i$。完整超收缩在 $p=1+t,q=2$ 给 $\|T_{\sqrt t}^{\widehat i}g_i\|_2^2\le I_i^{2/(1+t)}$，因此由零处协方差为零可得

$$
C_f(\rho)\le\sum_i\int_0^\rho I_i^{2/(1+t)}dt\le \rho\sum_i I_i^{2/(1+\rho)}.
$$

设 $0<I_i<1$，$a_i=\log(1/I_i)>0$。当 $t\le\rho$，指数差 $2/(1+t)-2/(1+\rho)=2(\rho-t)/[(1+t)(1+\rho)]$ 至少为 $2(\rho-t)/(1+\rho)^2$。故积分不超过

$$
I_i^{2/(1+\rho)}\int_0^\rho e^{-2a_i(\rho-t)/(1+\rho)^2}dt
\le I_i^{2/(1+\rho)}\min\left(\rho,\frac{(1+\rho)^2}{2a_i}\right).
$$

若 $I_i=0$ 贡献为零，若 $I_i=1$ 贡献为 $\rho$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

若 $V=0$，协方差恒零。否则以权重 $|\widehat f(S)|^2/V$ 在非空频率上定义概率分布。对 $0<\sigma<\rho<1$，置 $\gamma=\log\rho/\log\sigma\in(0,1)$；于是 $\rho^{|S|}=(\sigma^{|S|})^\gamma$。函数 $s^\gamma$ 在非负实数上凹，Jensen 给

$$
C_f(\rho)/V\le (C_f(\sigma)/V)^\gamma.
$$

乘回 $V$ 得 $C_f(\rho)\le V^{1-\gamma}C_f(\sigma)^\gamma$。对于布尔序列，$V\le1$，故在一个固定 $\sigma\in(0,1)$ 处收敛到零时，对更大的固定 $\rho<1$ 仍收敛到零；对较小 $\rho$ 使用谱项逐项单调，$\rho=0$ 原本就为零。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

给定 $0<\epsilon<1$，选 $\sigma=(1-\epsilon)/(1+\epsilon)$，则 $0<\sigma<1$ 且 $2/(1+\sigma)=1+\epsilon$。第二题给 $C_{f_n}(\sigma)\le\sigma A_\epsilon(f_n)$；第三题遂推出所有固定 $\rho\in[0,1)$ 的协方差都趋零。特别地，$\epsilon=2/3$ 时 $\sigma=1/5$，在 $\rho=1/2$ 处

$$
C_f(1/2)\le V^{1-\gamma}(A_{2/3}(f)/5)^\gamma,\qquad\gamma=\frac{\log2}{\log5}.
$$

这里 $\epsilon=1$ 会产生 $\sigma=0$，不能用上述定正相关插值，因此没有由本方法推出一般平方影响度充分判据。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

单调递增时 $g_i=(f(1,x_{\widehat i})-f(-1,x_{\widehat i}))/2$ 取值零、一，故 $I_i=\mathbb E g_i=\mathbb E(x_if)=\widehat f(\{i\})$。保留协方差谱中的单元素项得 $C_f(\rho)\ge\rho\sum_i I_i^2$。固定 $\rho>0$ 处协方差趋零遂要求平方影响度和趋零。反之对奇偶函数，唯一非零系数在全坐标集，值为一，故 $C_{f_n}(\rho)=\rho^n\to0$（每个固定 $\rho<1$）；翻转任一坐标必改变函数，所以每个 $I_i=1$，平方和为 $n$，不趋零。当 $n\ge2$ 时，某个剩余坐标取负会改变相对于 $x_i$ 的单调方向，这与单调性假设并不相容。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

展开外函数 $f(y)=\sum_S\widehat f(S)\prod_{i\in S}y_i$。因每个 $g_i$ 平衡，$g_i(x^{(i)})=\sum_{T_i\ne\varnothing}\widehat g_i(T_i)\chi_{T_i}(x^{(i)})$ 无常数项。把内函数展开代入外函数后，全局频率 $T$ 出现在外频率 $S$ 的项中当且仅当 $S=\{i:T\cap B_i\ne\varnothing\}$，并且每个被选中的局部频率恰为 $T_i=T\cap B_i$。因变量块两两不交，没有其他相同频率的项。故 $\widehat F(T)=\widehat f(S)\prod_{i\in S}\widehat g_i(T_i)$。平衡假设保证被选中的内函数确实贡献非空频率；若存在常数项，则可选中一个块但最终频率不含该块，唯一性会失效。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

独立坐标噪声的 Fourier 乘子对全局频率 $T$ 为 $\prod_i\rho_i^{|T\cap B_i|}$，且不同频率交叉期望为零。应用上一题平方系数的公式并按非空块集合 $S$ 求和，

$$
\mathbb E[F(X)F(Y)]
=\sum_S|\widehat f(S)|^2\prod_{i\in S}\left(\sum_{T_i\ne\varnothing}|\widehat g_i(T_i)|^2\rho_i^{|T_i|}\right)
=\sum_S|\widehat f(S)|^2\prod_{i\in S}P_{g_i}(\rho_i).
$$

最后利用所有 $g_i$ 的空频率为零。若内函数均为 $g$ 且 $\rho_i=\rho$，乘积化为 $P_g(\rho)^{|S|}$，全和为 $P_f(P_g(\rho))$，即 $P_F=P_f\circ P_g$。外函数若不平衡，此式描述未中心化的乘积期望；若平衡，则为协方差。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

翻转位于第 $i$ 块的坐标 $j$，首先必须使 $g_i$ 输出改变，这一事件仅由第 $i$ 块输入决定，概率为 $I_j(g_i)$。其次固定其他块输出后，外函数在第 $i$ 个符号位的两个取值必须不同，这只取决于其他块输入，且它们的输出独立均匀，故该事件概率为 $I_i(f)$。两事件独立，所以 $I_{(i,j)}(F)=I_i(f)I_j(g_i)$。求和给 $I(F)=\sum_i I_i(f)I(g_i)$；平方后求和给 $\sum_{i,j}I_{(i,j)}(F)^2=\sum_i I_i(f)^2\sum_jI_j(g_i)^2$。若 $g_i=g$ 对所有 $i$，这两式分别是外内函数总影响度及平方影响度和的乘积。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

平衡符号函数由 Parseval 有 $\sum_{k\ge1}p_k=1$，其中 $p_k$ 是 $k$ 次频率能量。若只有一次能量，则 $g(x)=\sum_i a_ix_i$；平方恒为一使所有二元频率的系数 $2a_ia_j=0$（$i\ne j$），而 $\sum_i a_i^2=1$，故恰一个 $a_i=\pm1$，即带符号独裁。反之非独裁必有某个 $k\ge2$ 的 $p_k>0$。对 $0<\rho<1$，$\rho^k\le\rho$ 且该项严格较小，故 $0<P_g(\rho)<\rho$。序列 $P_g^{\circ n}(\rho)$ 递减、被零下界控制，极限 $L\in[0,\rho]$，由连续性满足 $P_g(L)=L$，所以只能为零。递归树平衡，协方差等于该生成函数，固定 $\rho\in(0,1)$ 时趋零；$\rho=0$ 本身即为零，故成立。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

逐个符号取值核对，多数函数 $g=(x_1+x_2+x_3-x_1x_2x_3)/2$，故有三个一次系数 $1/2$、一个三次系数 $-1/2$，其余零。因此 $P_g(\rho)=\frac34\rho+\frac14\rho^3$。某坐标只有在其余两个符号相异时为关键，所以概率为 $1/2$，也由 Fourier 影响度公式 $1/4+1/4=1/2$ 核对。深度 $n$ 有 $3^n$ 个叶，每个叶影响度由产品法则为 $2^{-n}$，总影响度 $3^n2^{-n}=(3/2)^n$，平方影响度和为 $3^n4^{-n}=(3/4)^n$，与逐层乘法同样一致。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

平衡性使 $p_0=0$，平方 Fourier 系数由 Parseval 总和为一，故 $p_k$ 为正整数支撑的概率分布。定义 $Z_0=1$，每代各个体独立地产生 $N$ 个子代，$\mathbb P(N=k)=p_k$。条件于 $Z_n$ 与前 $n$ 代，独立子代的生成函数乘积为 $\mathbb E(z^{Z_{n+1}}\mid\mathcal F_n)=P(z)^{Z_n}$。所以 $G_{n+1}(z)=G_n(P(z))$，$G_0(z)=z$，归纳得 $G_n=P^{\circ n}$。第76章的函数复合公式给 $P_{f_n}=P^{\circ n}$，故正整数谱次数分布和 $Z_n$ 的分布具同一个概率生成函数，完全相等。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

条件平均和方差分别是 $\mu Z_n$ 和 $\sigma^2Z_n$。因此 $W_n=Z_n/\mu^n\ge0$ 且 $\mathbb E(W_{n+1}\mid\mathcal F_n)=W_n$，从 $\mathbb EW_0=1$ 得 $\mathbb EZ_n=\mu^n$。差分的条件均值为零，条件方差为 $\sigma^2 Z_n/\mu^{2n+2}$，故

$$
\mathbb E(W_{n+1}-W_n)^2=\sigma^2\mu^{-n-2}.
$$

较早的差对较后的过滤可测，所以与较后差的乘积期望由后差条件均值为零而为零。正交性给

$$
\mathbb EW_n^2=1+\sum_{j<n}\sigma^2\mu^{-j-2}
=1+\frac{\sigma^2}{\mu(\mu-1)}(1-\mu^{-n}).
$$

由于几何和有限，$\|W_n-W_k\|_2^2$ 对 $n>k$ 等于相应尾和，随 $k\to\infty$ 趋零。由 $L^2$ 完备得到极限 $W$，其非负性由依概率收敛保持。范数收敛保持均值及二阶矩，得 $\mathbb EW=1,\operatorname{Var}(W)=\sigma^2/[\mu(\mu-1)]$。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

条件于第一代子代数 $N$，后续由 $N$ 棵独立同分布的子树构成，每棵子树的归一化代数 $W_n^{(i)}$ 均以 $L^2$ 极限 $W^{(i)}$ 收敛，且与 $N$ 独立。原过程有 $W_{n+1}=\mu^{-1}\sum_{i=1}^N W_n^{(i)}$。由于 $N\le m$，有限随机和的 $L^2$ 误差可由所有 $m$ 项误差的 $L^2$ 范数之和控制，故取极限得分布关系 $W\stackrel{\mathrm{law}}=\mu^{-1}\sum_{i=1}^N W^{(i)}$。非负性给和为零恰当所有 $N$ 项为零。若 $p=\mathbb P(W=0)$，独立性给 $p=\mathbb E p^N=P(p)$。非独裁使 $P(p)<p$ 对 $0<p<1$，故 $p$ 只能为零或一。$p=1$ 将意味着有限可积的 $W$ 恒为零，与 $\mathbb EW=1$ 冲突，故 $p=0$。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

写 $s_n=1-\rho_n$。若 $s_n\mu^n\to t<\infty$，则 $\rho_n\to1$，最终为正，$\log\rho_n=-s_n+O(s_n^2)$。由 $W_n=Z_n/\mu^n\to W$ 依概率且 $s_n^2\mu^n\to0$，得 $Z_n\log\rho_n\to-tW$ 依概率；指数化得 $\rho_n^{Z_n}\to e^{-tW}$ 依概率。均在 $[0,1]$ 中，期望也收敛（期望绝对差不超过任意阈值加超过阈值的概率），故 $P_{f_n}(\rho_n)\to\mathbb E e^{-tW}$。若 $s_n\mu^n\to\infty$，则 $\rho_n^{Z_n}\le e^{-s_n\mu^n W_n}$。对任意 $\eta>0$，期望最多 $\mathbb P(W_n\le\eta)+e^{-s_n\mu^n\eta}$。后一项趋零，而前一项上极限最多 $\mathbb P(W\le2\eta)$，因为 $\mathbb P(|W_n-W|>\eta)\to0$。令 $\eta\downarrow0$ 后者趋零，得协方差极限零。当 $t=0$ 期望为一、有限正 $t$ 时严格介于零一之间。符号函数的两输出不相等概率为 $(1-P_{f_n}(\rho_n))/2$，所以对应极限分别为零、$(1-\mathbb E e^{-tW})/2$ 或 $1/2$。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

由子树极限关系及独立性，$L(t)=\mathbb Ee^{-tW}=\mathbb E[L(t/\mu)^N]=P(L(t/\mu))$。使用恒等式 $e^{-u}=1-u+u^2\int_0^1(1-v)e^{-vu}dv$，令 $u=tW$，积分余项除以 $t^2$ 后被 $W^2/2$ 控制，且逐点趋于 $W^2/2$。由支配收敛，

$$
L(t)=1-t+\tfrac12\left(1+\frac{\sigma^2}{\mu(\mu-1)}\right)t^2+o(t^2).
$$

三元多数中 $P(z)=3z/4+z^3/4$，所以 $\mu=3/2$、$\sigma^2=3-(3/2)^2=3/4$。临界尺度 $(2/3)^n$，$\operatorname{Var}W=(3/4)/[(3/2)(1/2)]=1$，过渡曲线满足 $L(t)=3L(2t/3)/4+L(2t/3)^3/4$，以及 $L(t)=1-t+t^2+o(t^2)$。奇偶函数中 $N=m$ 恒定，$\mu=m,\sigma^2=0$，所以 $Z_n=m^n$、$W=1$ 恒定，临界尺度 $m^{-n}$，$L(t)=e^{-t}$，方差为零。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

由概率系数 $\sum_jp_j=1$、$p_j\ge0$，对 $0<z<1$ 有 $0<P(z)\le z$，且因某 $j\ge2$ 的正权重，实际严格小于 $z$。函数 $P(z)/z=\sum_jp_jz^{j-1}$ 非减，故对固定 $0<R<1$ 和 $0<z\le R$，$P(z)/z\le P(R)/R=q_R<1$。因此每次迭代不超出区间 $[0,R]$，归纳得 $P^{\circ n}(z)\le q_R^n z$，零点亦成立。于是整个区间一致收敛到零。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

若 $0<p_1<1$，记 $A(z)=P(z)/(p_1z)$，零处定义为一。因为 $z\in[0,1]$，$1\le A(z)\le1+[(1-p_1)/p_1]z$。令 $z_j=P^{\circ j}(z)$；相邻比 $z_{j+1}=p_1 z_jA(z_j)$ 逐步相乘给 $p_1^{-n}z_n=z\exp(\sum_{j<n}\log A(z_j))$。由第一题，对 $0\le z\le R<1$，$0\le\log A(z_j)\le Cz_j\le CRq_R^j$，故其级数绝对一致收敛，定义连续函数

$$
K(z)=z\exp\left(\sum_{j\ge0}\log A(P^{\circ j}(z))\right).
$$

因为在每个 $[0,R]$ 上对数和一致有界，指数保持一致极限，归一化迭代一致趋于 $K$。$z>0$ 时 $K(z)>0$，且当 $z\downarrow0$，整级数最多 $Cz/(1-q_R)\to0$，所以 $K(z)/z\to1$。最后由归一化极限重新索引，$K(P(z))=\lim_n p_1^{-n}P^{\circ(n+1)}(z)=p_1K(z)$。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

最低谱次数 $k\ge2$ 时，$A_k(z)=P(z)/z^k$ 在 $[0,1]$ 上连续且介于 $p_k$ 和一之间，定义 $b(z)=-\log A_k(z)$，其值在 $[0,-\log p_k]$。令 $\ell_n=-\log P^{\circ n}(z)$，则 $\ell_{n+1}=k\ell_n+b(z_n)$。反复相除得到

$$
\ell_n/k^n=-\log z+\sum_{j=0}^{n-1}k^{-j-1}b(z_j).
$$

级数一致收敛并由几何和控制，极限为连续函数 $D(z)$，满足 $-\log z\le D(z)\le-\log z-\log p_k/(k-1)$。重新索引归一化极限，$D(P(z))=kD(z)$。又

$$
k^nD(z)-\ell_n=\sum_{i\ge0}k^{-i-1}b(z_{n+i})\longrightarrow-\frac{\log p_k}{k-1}
$$

由 $z_{n+i}\to0$ 及级数支配收敛。对 $z$ 在任意紧子区间内，第一题给 $z_{n+i}$ 一致趋零，所以这一收敛也一致。故 $\ell_n=k^nD(z)+\log p_k/(k-1)+o(1)$，取负指数即得 $z_n\sim p_k^{-1/(k-1)}e^{-k^nD(z)}$。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

谱生成函数为 $\mathbb E\rho^{Z_n}$。若 $p_1>0$，每一代唯一存续个体都生一个子代的事件概率为 $p_1^n$，其上 $Z_n=1$；故 $P_{f_n}(\rho)\ge\rho p_1^n$。由第二题精确式 $P_{f_n}(\rho)\sim K(\rho)p_1^n$，确有 $K(\rho)\ge\rho$，底层单链事件的指数与整个协方差的指数相同。若最少子代数为 $k\ge2$，则总有 $Z_n\ge k^n$，所以 $\mathbb E\rho^{Z_n}\le \rho^{k^n}$。所有前 $n$ 代个体均恰产生 $k$ 个子代的事件，需 $1+k+\cdots+k^{n-1}=(k^n-1)/(k-1)$ 个独立出生数为 $k$，概率为 $p_k^{(k^n-1)/(k-1)}$，其上 $Z_n=k^n$，故下界为此概率乘 $\rho^{k^n}$。取负对数并除以 $k^n$ 再令 $n\to\infty$，恰得到第三题 $D$ 的两个界；精确首项额外确定该极限存在及前因子。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

三元多数有 $P(z)=3z/4+z^3/4$，$p_1=3/4$，故由第二题 $P^{\circ n}(\rho)\sim K(\rho)(3/4)^n$，其中 $K(\rho)>0$ 由归一化极限定义。$k$ 元奇偶（$k\ge2$）的唯一非零 Fourier 系数在全 $k$ 元频率上，故 $P(z)=z^k$，最低次数 $k$、$p_k=1$，没有一次谱权重。第三题中 $A_k(z)=1$、$b(z)=0$，故 $D(z)=-\log z$，前因子为一，$P^{\circ n}(\rho)=\rho^{k^n}$ 精确成立。这是第二类双指数递归衰减，而非第一类线性归一化。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

因为 $\mu>1$，当 $t\ge1$，取 $n=\lfloor\log_\mu t\rfloor$ 则 $\mu^n\le t<\mu^{n+1}$，令 $v=t/\mu^n\in[1,\mu)$；这些不等式亦证明分解唯一。由 $L(\mu t)=P(L(t))$ 归纳得 $L(t)=P^{\circ n}(L(v))$。因 $W>0$ 几乎处处，$L$ 连续且随参数非增，$0<L(\mu)\le L(v)\le L(1)<1$。所以所有新的生成函数初始值都在固定紧子区间 $[L(\mu),L(1)]$，上一章规范化的统一收敛可用于它们，并得到对 $v$ 一致的余项。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

取 $\beta=-\log p_1/\log\mu$，则 $\mu^\beta=p_1^{-1}$。写 $t=\mu^n v$，由第一题及上一章一致收敛，

$$
t^\beta L(t)=v^\beta p_1^{-n}P^{\circ n}(L(v))
=v^\beta K(L(v))+o(1).
$$

基本区间上的 $\Theta_0(v)=v^\beta K(L(v))$ 连续且严格正；由 $K(P(z))=p_1K(z)$ 和 $L(\mu)=P(L(1))$，

$$
\Theta_0(\mu)=\mu^\beta p_1K(L(1))=\Theta_0(1).
$$

所以它连续延拓为乘法周期 $\mu$ 的函数 $\Theta$，有 $\Theta(\mu t)=\Theta(t)$。由于 $v$ 范围固定且统一余项趋零，得 $L(t)=t^{-\beta}(\Theta(t)+o(1))$。$\Theta_0$ 在紧基本区间上正最小值存在、最大值有限，故取充分大的 $t$ 便有 $ct^{-\beta}\le L(t)\le Ct^{-\beta}$，而这不保证 $t^\beta L(t)$ 收敛至单个常数。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

对 $x>0$，事件 $W\le x$ 上 $e^{-W/x}\ge e^{-1}$，故 $F_W(x)\le eL(1/x)\le eC x^\beta$（$x$ 小）。反向先固定 $A>0$：分割事件 $W\le A/t$ 与其余，在余区 $e^{-tW}\le e^{-A/2}e^{-tW/2}$，故

$$
F_W(A/t)\ge L(t)-e^{-A/2}L(t/2)\ge(c-e^{-A/2}2^\beta C)t^{-\beta}
$$

对足够大 $t$。选 $A$ 足够大使最后括号至少 $c/2$，取 $t=A/x$ 即得下界 $(c/2)A^{-\beta}x^\beta$。所以近零尾具有双边 $x^\beta$ 量级。对任意 $s>0$，由 $W>0$ 和 Tonelli 可写

$$
\mathbb E W^{-s}=\Gamma(s)^{-1}\int_0^\infty t^{s-1}L(t)dt.
$$

零端被 $t^{s-1}$ 控制而可积，远端由双边幂界，收敛当且仅当 $\int_1^\infty t^{s-\beta-1}dt$ 收敛，即 $s<\beta$；等号时为调和型发散。所以负矩有限恰在 $0<s<\beta$。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

若最低谱次数 $k\ge2$，置 $\theta=\log k/\log\mu$，因 $\mu\ge k$，$0<\theta\le1$。对 $t=\mu^n v$，

$$
\frac{-\log L(t)}{t^\theta}
=v^{-\theta}\frac{-\log P^{\circ n}(L(v))}{k^n}
\to v^{-\theta}D(L(v))
$$

一致于基本区间。函数 $v^{-\theta}D(L(v))$ 连续严格正，且在 $v=\mu$ 处为 $\mu^{-\theta}D(P(L(1)))=\mu^{-\theta}kD(L(1))=D(L(1))$，故延拓成连续正乘法周期函数 $\Psi$。得 $-\log L(t)=t^\theta(\Psi(t)+o(1))$，从而 $e^{-Ct^\theta}\le L(t)\le e^{-ct^\theta}$ 对大 $t$ 成立。代入上一题的 Gamma 积分，任意 $s>0$ 均有限。若 $\theta<1$，$F_W(x)\le e^{tx}L(t)\le e^{tx-ct^\theta}$ 对大 $t$，取 $t=(c\theta/x)^{1/(1-\theta)}$，有 $tx=c\theta t^\theta$，故

$$
F_W(x)\le\exp[-c(1-\theta)(c\theta/x)^{\theta/(1-\theta)}]
$$

对小 $x$ 成立。这里只证明上界，不据此声称相应下界已经成立。若 $\theta=1$，则 $\mu=k$ 迫使生殖变量恒为 $k$，因为它总不小于 $k$ 且均值等于 $k$，故 $W=1$、$F_W(x)=0$ 当 $x<1$。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

三元多数有 $P(z)=3z/4+z^3/4$、$\mu=3/2$。所以幂指数 $\beta=-\log(3/4)/\log(3/2)=\log(4/3)/\log(3/2)$，其负矩 $s$ 有限当且仅当 $0<s<\beta$。其幂尾可带乘法周期函数。纯 $k$ 元奇偶有 $P(z)=z^k$，故 $\mu=k$、$\theta=1$，生殖数固定、归一化过程恒为一，即 $W=1$。因此 $L(t)=e^{-t}$、$-\log L(t)=t$，$\Psi$ 恒为一。一般证明只建立连续正的周期调制，并未排除非常数情形；同样也未证明所有非平凡谱都会产生非常数调制，故不能把周期函数擅自替换为固定常数。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

令 $m=\max\{j:p_j>0\}$。由于非确定性，$m>\mu$。让前 $n$ 代每个个体恰有 $m$ 个后代，该事件概率 $p_m^{1+m+\cdots+m^{n-1}}>0$。条件于该事件，$W$ 分布为 $\mu^{-n}\sum_{\ell=1}^{m^n}W_\ell$，其条件均值 $(m/\mu)^n$ 随 $n$ 趋向无穷。若 $W$ 有有限几乎处处上界，条件均值也受同一上界，矛盾。因此 $W$ 的本质上确界无穷。

若分布有最大原子质量 $a>0$，取达到它的点 $w$。固定 $W_2,\ldots,W_j$ 后，和变量在固定点的原子概率至多 $a$。对 $j\ge2$，在正概率事件 $W_2>\mu w$ 上，所有变量非负，故和等于 $\mu w$ 的条件概率为零，得到严格小于 $a$ 的概率。由 $\sum_{j\ge2}p_j>0$ 和分枝方程，$\mathbb P(W=w)<a$，矛盾。因此不存在原子。最大质量若有正上确界必达到，是因为大于其一半的原子只能有限个。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

生成函数递推 $P^{\circ(n+1)}=p_1P^{\circ n}+\sum_{k\ge2}p_k(P^{\circ n})^k$。乘以 $p_1^{-(n+1)}$ 后，第一项成为上一代归一化生成函数，剩余项系数非负，故 $a_{n+1,j}\ge a_{n,j}$。一次项每代恰乘 $p_1$，初始 $P^{\circ0}(z)=z$，因此 $a_{n,1}=1$、$a_1=1$。

当 $P(z)=pz+(1-p)z^2$、$0<p<1$，二次系数递推为

$$
a_{n+1,2}=a_{n,2}+p^{-(n+1)}(1-p)(p^n)^2=a_{n,2}+(1-p)p^{n-1}.
$$

从 $a_{0,2}=0$ 出发求和，得到 $a_{n,2}=(1-p^n)/p$，故 $a_2=1/p$。这只是前两个极限系数，并不自动给出全分布的闭式表达。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

令 $a_j=\lim_n a_{n,j}$ 且 $\sigma=\sum_ja_j\nu^{*j}$。正测度和定义合法，Tonelli 给任意 $t>0$，

$$
\int e^{-tx}d\sigma(x)=\sum_ja_jL(t)^j=K(L(t))<\infty.
$$

故 $\sigma([0,R])\le e^{tR}K(L(t))<\infty$。因为 $\nu$ 无原子，对每个实数 $x$，$\nu^{*j}(\{x\})=0$（可对部分和条件化），故 $\sigma(\{x\})=0$。同样 $\nu_n$ 无原子。由分枝公式和系数非减性，$\nu_n([0,x])$ 逐点递增至 $\sigma([0,x])$；这些局部有限无原子测度的累计函数连续。Dini 定理应用于任意紧区间（可包含零，因为零处无原子），给一致收敛。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

写 $H(x)=\lim_np_1^{-n}F_W(\mu^{-n}x)$。则

$$
H(\mu x)=p_1^{-1}\lim_{n\to\infty}p_1^{-(n-1)}F_W(\mu^{-(n-1)}x)
=\mu^\beta H(x).
$$

因 $H$ 连续且 $H(x)\ge F_W(x)>0$ 对 $x>0$，$B(x)=x^{-\beta}H(x)$ 连续严格正，并满足 $B(\mu x)=B(x)$。其中 $F_W(x)>0$ 可通过前 $n$ 代全为唯一后代的正概率事件得到：在该事件上 $W$ 同分布为 $\mu^{-n}W'$，选 $n$ 足够大，$\mathbb P(W'\le\mu^nx)>0$。对任意趋零序列 $x_r>0$，写 $x_r=\mu^{-n_r}v_r$、$1\le v_r<\mu$，有 $n_r\to\infty$。由上一题在 $[1,\mu]$ 上的一致收敛，

$$
x_r^{-\beta}F_W(x_r)-B(x_r)
=v_r^{-\beta}\left[p_1^{-n_r}F_W(\mu^{-n_r}v_r)-H(v_r)\right]\to0.
$$

由于趋零序列任意，精确周期首项成立。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

利用 $e^{-ty}=t\int_y^\infty e^{-tx}dx$，对非负积分应用 Tonelli：

$$
K(L(t))=\int e^{-ty}d\sigma(y)=t\int_0^\infty e^{-tx}\sigma([0,x])dx
=t\int_0^\infty e^{-tx}x^\beta B(x)dx.
$$

若 $B(x)\equiv C$，换元 $u=tx$ 得

$$
K(L(t))=Ct^{-\beta}\int_0^\infty e^{-u}u^\beta du
=C\Gamma(\beta+1)t^{-\beta}.
$$

这说明常数小尾调制对应常数 Laplace 侧调制，但正文的一般推导只得到 $B$ 连续、正且在乘法尺度下周期，不能由周期性本身推出它为常数。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

令 $a=\mu/k>1$。事件 $E_n$ 是前 $n$ 代的每个个体都恰有 $k$ 个后代，共需 $1+k+\cdots+k^{n-1}$ 次独立生育，因此概率为 $p_k^{(k^n-1)/(k-1)}$。条件均值 $\mathbb E(W\mid E_n)=(k/\mu)^n=a^{-n}$，Markov 给 $\mathbb P(W\le2a^{-n}\mid E_n)\ge1/2$。

取最小 $n$ 使 $2a^{-n}\le x$。对充分小 $x$ 有 $n\ge1$，且 $n<1+\log_a(2/x)$。故
$k^n\le k(2/x)^\xi$，其中 $\xi=\log k/\log(\mu/k)>0$。于是

$$
-\log\mathbb P(W\le x)\le
\log2+\frac{k^n-1}{k-1}|\log p_k|
\le C x^{-\xi}
$$

对充分小 $x$ 成立。因此得到所求概率下界，并且 $\xi=\theta/(1-\theta)$ 与第79章上界的幂指数相同。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

取 $A\ge 4C/[\mu(\mu-1)]$，这与 $A(1-1/\mu)\ge4C/\mu^2$ 等价。令 $\delta>0$ 小到 $A\delta/\mu\le1$ 且 $2\delta/\mu\le s_0$。基例 $\log M_0(t)=t\le t+At^2$。若第 $n$ 轮上界对整个 $[0,\delta]$ 成立，因 $t/\mu\le\delta$，有 $s=\log M_n(t/\mu)\le t/\mu+A(t/\mu)^2\le2t/\mu\le s_0$，而 $s\ge0$。故

$$
\log M_{n+1}(t)=f(s)\le t+A t^2/\mu+4Ct^2/\mu^2\le t+At^2.
$$

由归纳和 Fatou，$M(t)\le\liminf_n M_n(t)\le e^{t+At^2}$ 在小区间有限。任意 $t>0$，取 $j$ 使 $t/\mu^j\le\delta$，由极限分枝方程的正项期望（不需要预先可积），

$$
M(t)=P^{\circ j}(M(t/\mu^j))<\infty.
$$

最后 $M(0)=1$，故所有有限非负参数的矩母函数有限。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

设 $s_n=\log P^{\circ n}(z)$，$z>1$；$ms_n+\log p_m\le s_{n+1}\le ms_n$。于是归一化序列 $s_n/m^n$ 相邻的差在 $[\log p_m/m^{n+1},0]$，从几何级数可得剩余差界 $|\log p_m|/[m^n(m-1)]$，与初值 $z>1$ 无关，因此特别在任何紧子区间一致收敛。有限步迭代连续，极限 $D_+$ 连续。又 $P^{\circ n}(z)\to\infty$，取 $s_N>|\log p_m|/(m-1)$。下界递推求和得到

$$
\frac{s_{N+\ell}}{m^\ell}\ge s_N+\log p_m\sum_{j=1}^\ell m^{-j}
\ge s_N+\frac{\log p_m}{m-1}>0.
$$

令 $\ell\to\infty$ 并除以 $m^N$ 得 $D_+(z)>0$。指标移动给 $D_+(P(z))=mD_+(z)$。于是对 $B_+(v)=v^{-\gamma}D_+(M(v))$，因 $\mu^\gamma=m$ 和 $M(\mu)=P(M(1))$，有 $B_+(\mu)=\mu^{-\gamma}mD_+(M(1))=B_+(1)$，故周期延拓连续。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

令 $\tau=m/\mu>1$，取 $E_n^+$ 为前 $n$ 代全部最大后代的事件。其概率 $p_m^{(m^n-1)/(m-1)}$。条件于它，$W$ 分布为 $\mu^{-n}\sum_{\ell=1}^{m^n}W_\ell$。和的均值 $m^n$、方差 $m^n\operatorname{Var}(W)$，故 Chebyshev 得 $\mathbb P(W\ge\tau^n/2\mid E_n^+)\ge1-4\operatorname{Var}(W)/m^n\ge1/2$ 当 $n$ 足够大。选最小 $n$ 使 $\tau^n/2\ge x$，则 $m^n\le m(2x)^\zeta$，$\zeta=\log m/\log(m/\mu)$，因此

$$
\mathbb P(W\ge x)\ge\tfrac12p_m^{(m^n-1)/(m-1)}\ge e^{-C x^\zeta}.
$$

另一侧由 $\log M(t)\le Ct^\gamma$，$\gamma=\log m/\log\mu>1$，Chernoff 得 $\mathbb P(W\ge x)\le e^{-tx+Ct^\gamma}$。取 $t=(x/(C\gamma))^{1/(\gamma-1)}$ 后，指数等于 $-C(\gamma-1)t^\gamma$，即 $-c x^{\gamma/(\gamma-1)}$。因为 $\gamma/(\gamma-1)=\zeta$，两种方法给出相同的对数尾幂指数。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

这里 $\mu=(2+4)/2=3$，$k=2,m=4$。近零端的 Laplace 指数 $\theta=\log2/\log3$，相应概率尾指数

$$
\xi=\frac{\theta}{1-\theta}=\frac{\log2}{\log(3/2)}\approx1.7095.
$$

无穷端的矩母函数对数指数 $\gamma=\log4/\log3$，相应大值尾的指数

$$
\zeta=\frac{\gamma}{\gamma-1}=\frac{\log4}{\log(4/3)}\approx4.8188.
$$

因此存在正的常数，使充分小 $x$ 时 $-\log\mathbb P(W\le x)\asymp x^{-\xi}$，充分大 $x$ 时 $-\log\mathbb P(W\ge x)\asymp x^\zeta$。两个指数不相同，分别反映极少与极多后代事件的代价。这里只规定抽象有限后代分布，其概率实现不需要预先构造 Boolean 函数。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

若 $|\Phi(t)|=1$ 对 $t\ne0$ 成立，则

$$
\mathbb E|e^{itW}-\Phi(t)|^2=1-|\Phi(t)|^2=0.
$$

所以 $e^{itW}$ 几乎处处等于单位复数 $\Phi(t)=e^{i\theta}$，即 $W$ 几乎处处落在可数集合 $\{(\theta+2\pi k)/t:k\in\mathbb Z\}$ 中。若无原子，该集合质量零，矛盾。因此特征函数在非零参数处的模严格小于一。反向不成立：取等概率三点分布在 $0,1,\sqrt2$。若非零 $t$ 使特征函数模为一，则三个单位相位必须相同，因零点相位是一，所以 $t$ 与 $\sqrt2t$ 都属于 $2\pi\mathbb Z$；非零 $t$ 将导致 $\sqrt2$ 为有理数，矛盾。故该分布虽有三个原子，仍满足所有非零参数处特征函数模小于一。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

由 $W\stackrel d=\mu^{-1}\sum_{\ell=1}^N W_\ell$，条件于 $N=j$ 并利用独立性，

$$
\Phi(\mu t)=\sum_jp_j\Phi(t)^j=P(\Phi(t)).
$$

由正系数，$|\Phi(\mu^nt)|\le P^{\circ n}(|\Phi(t)|)$。因无原子性和连续性，存在 $0<\rho<1$ 使 $|\Phi(v)|\le\rho$ 对所有 $1\le v\le\mu$。对于 $|t|=\mu^nv$，
$|\Phi(t)|\le P^{\circ n}(\rho)$。

若 $p_1>0$，第78章给 $P^{\circ n}(\rho)\le C_0p_1^n=C_0\mu^{-n\beta}$，因此至多 $C_0\mu^\beta |t|^{-\beta}$。若 $p_1=0$ 且最低次数 $k\ge2$，$P(z)\le z^k$ 在 $[0,1]$ 成立，故 $P^{\circ n}(\rho)\le\exp(-|\log\rho|k^n)\le\exp[-|\log\rho|\mu^{-\theta}|t|^\theta]$。最后对 $|t|\le1$ 用 $|\Phi(t)|\le1$ 增大常数，即可得到正文全轴界。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

全阶导数可由 Fourier 反演逐项微分，因为每个 $|t|^r e^{-c|t|^\theta}$ 都可积。于是

$$
\|f^{(r)}\|_\infty\le\frac C\pi\int_0^\infty t^r e^{-ct^\theta}dt
=\frac{C}{\pi\theta}c^{-(r+1)/\theta}\Gamma((r+1)/\theta).
$$

由主控积分，各阶导数连续。原分布支撑在非负半轴，其连续密度在负半轴必须恒为零，否则存在一个负半轴开区间具有正质量。因此所有负半轴上的导数均为零，由连续性传至零点，得到 $f^{(r)}(0)=0$ 对所有整数 $r\ge0$ 成立。即密度在零点无限阶平坦。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

这里

$$
\beta=\frac{\log(4/3)}{\log(3/2)}\approx0.7095.
$$

因此 $1\cdot\beta<1$ 而 $2\beta>1$，故最小整数 $b$ 为二。进一步 $3\beta>2$，所以三次卷积已有连续的一阶导数。原分布的 Fourier 衰减本身不保证特征函数可积（该上界的逆幂指数小于一）；然而二次卷积可用于原分布绝对连续性的证明。这也说明不能把卷积的光滑性无条件转嫁给原密度。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

若 $\nu^{*b}$ 绝对连续，则对任何 Lebesgue 零集 $A$ 和任意实数 $y$，$\nu^{*b}(A-y)=0$。因此当 $j\ge b$，由卷积定义

$$
\nu^{*j}(A)=\int\nu^{*b}(A-y)d\nu^{*(j-b)}(y)=0,
$$

其中 $j=b$ 时余下因子为零点质量。设 $D_{\mu^{-n}}$ 为缩放，逆像 $\mu^n A$ 仍是零集，所以对 $j\ge b$，$(D_{\mu^{-n}})_\#\nu^{*j}(A)=0$。分枝条件式给

$$
\nu(A)=\sum_j\mathbb P(Z_n=j)(D_{\mu^{-n}})_\#\nu^{*j}(A)
\le\mathbb P(Z_n<b).
$$

因为 $Z_n/\mu^n\to W>0$ 几乎处处且 $\mu>1$，$Z_n\to\infty$ 几乎处处，故右端趋零。因此任意零集的 $\nu$ 质量为零，即原分布绝对连续。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

取非负密度代表 $f$ 及其各卷积 $f_j$。因 $a_{n,j}\uparrow a_j$，正项和 $g_n=\sum_j a_{n,j}f_j$ 逐点非减，且由单调收敛趋至 $g=\sum_ja_jf_j$。对于固定 $R<\infty$，极限测度在 $[0,R]$ 上质量有限，故 $g$ 在该区间可积，

$$
\int_0^R|g-g_n|dx=\int_0^R g\,dx-\int_0^R g_n\,dx\to0.
$$

由比例缩放的密度公式，$\mu^{n(\beta-1)} f(\mu^{-n}x)$ 与 $g_n(x)$ 均为 $\nu_n$ 的密度，故二者几乎处处相等。每个 $n$ 仅需排除一个 Lebesgue 零集，再对所有自然数 $n$ 取并仍为零。因此在该共同满测集上，声称的尺度归一化收敛成立。更换 $f$ 的任意等价代表同样只会产生这些尺度变换后的可数零集。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

由于 $g$ 局部可积，$H(x)=\int_0^xg(t)dt$ 在任意有限区间绝对连续，且几乎处处的导数为 $g(x)$。从尺度恒等式 $H(\mu x)=\mu^\beta H(x)$，除去两端导数不存在以及线性缩放来的零测集，得 $\mu g(\mu x)=\mu^\beta g(x)$ 几乎处处。因此 $x^{1-\beta}g(x)$ 几乎处处满足乘法周期性。

在基本区间 $[1,\mu)$ 上任取这个函数的可测代表 $b_0$，定义 $b(\mu^k v)=b_0(v)$ 对 $k\in\mathbb Z$、$v\in[1,\mu)$。因分解唯一，定义良好且严格周期。对每个 $k$，原来的几乎处处周期等式有限次迭代后仍成立（线性缩放保零测集）；排除全部整数 $k$ 的可数零集并，即得 $b$ 与原函数几乎处处相等。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

$L(z)$ 在右闭半平面连续，且对于 $a>0$，$|L(a+ib)|\le\mathbb E e^{-aW}<1$。对于边界 $a=0$ 和 $1\le|b|\le\mu$，无原子性及上一章结果同样给 $|L(ib)|<1$。故紧矩形 $0\le a\le t_0$、$1\le|b|\le\mu$ 有统一最大模 $\rho<1$。当 $|\xi|\ge1$，取 $n,v$ 满足 $|\xi|=\mu^nv$，$1\le v<\mu$，用复变换递推，

$$
|L(t_0-i\xi)|=\left|P^{\circ n}(L(t_0/\mu^n-i\operatorname{sign}(\xi)v))\right|
\le P^{\circ n}(\rho)\le C p_1^n\le C'\,|\xi|^{-\beta}.
$$

对 $|\xi|<1$ 由有界性增大常数。一定要包含 $a=0$ 的边界，因为缩放后实部 $t_0/\mu^n\downarrow0$，若只在严格正实部的点态严格不等式成立，未必能给不依赖 $n$ 的 $\rho<1$。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

由正系数 $a_j$，对于任意 $0<r<1$，级数 $\sum_j a_j z^j$ 在 $|z|\le r$ 绝对一致收敛，因为 $\sum_j a_jr^j=K(r)<\infty$，故定义解析函数。由于 $a_{n,j}\uparrow a_j$ 且 $|L(t_0-i\xi)|\le L(t_0)<1$，逐项支配收敛给

$$
p_1^{-n}P^{\circ n}(L(t_0-i\xi))\to K(L(t_0-i\xi)).
$$

两边绝对值都由 $K(|L(t_0-i\xi)|)$ 控制，进而由 $[K(L(t_0))/L(t_0)]|L(t_0-i\xi)|$ 控制，因为 $K(r)/r$ 非减。上一题给 $C(1+|\xi|)^{-\beta}$ 的主控；若 $\beta>1$ 可积。因此这两变换分别对应连续有界倾斜密度，且二者的反演差绝对值一致不超过 $(2\pi)^{-1}$ 倍变换差的 $L^1$ 范数。由支配收敛，该范数趋零，故倾斜密度一致收敛。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

当 $\beta>2$ 时，上题中 $C(1+|\xi|)^{-\beta}$ 连同乘 $|\xi|$ 后都可积。因此倾斜密度及其一阶导数可由 Fourier 反演逐项微分，而且变换的差在相应主控下趋零，两个函数的一阶一致收敛均在整个实轴上成立。将倾斜密度乘回 $e^{t_0x}$ 后，在紧区间 $[1,\mu]$ 上保留函数值及一阶导数的一致收敛（使用乘积法则）。于是

$$
\mu^{n(\beta-1)}f(\mu^{-n}v)\to g(v),\qquad
\mu^{n(\beta-2)}f'(\mu^{-n}v)\to g'(v)
$$

均在该区间上一致。第二个指数来自一次链式微分乘上 $\mu^{-n}$。若只有 $\beta>1$，原密度和极限密度仍连续，尺度密度本身仍局部一致收敛，并且有周期首项，但上述 Fourier 主控不能一般保证一阶导数存在并收敛，因为乘 $|\xi|$ 后可能不可积。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

无原子性给 $|L(iv)|<1$ 对 $v\ne0$，紧区间 $1\le v\le\mu$ 上可取统一上界 $\rho_0<1$。由连续性，在 $0\le u\le\eta$ 的小邻域仍能保持统一模界 $\rho<1$。于是大频率 $|\xi|=\mu^n v$ 下，$L(-a-i\xi)=P^{\circ n}(L(-a/\mu^n-i v))$（负频率用共轭），其中实部参数 $a/\mu^n$ 足够小，从而模不超过 $P^{\circ n}(\rho)=O(p_1^n)$，即 $O(|\xi|^{-\beta})$。对于任意大的 $a$，不能以非格点性直接获得相同模界，因为 $e^{aW}$ 已不是单位模权重；在零频处甚至必然有 $L(-a)>1$。证明需要的恰是基本尺度上一个小实部邻域的稳定性，而不是对任意正倾斜参数的模小于一。

</div>
<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

要求 $B\beta>r+1=5$，即 $B/3>5$，所以最小整数 $B=16$。此时 $B\beta=16/3>5$，变换与 $|\xi|^4$ 的乘积在无穷端由指数 $4-16/3=-4/3$ 的可积幂主控。Fourier 反演得到倾斜密度前4阶导数有界，乘回 $e^{-ax}$ 就有第84.2节所需衰减。

</div>
<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

步长 $h=3$。第1代为 $\{2,5\}$；第2代为 $\{4,7,10,13,16,19,22,25\}$；第3代为 $\{8+3i:0\le i\le39\}$，因为 $(125-8)/3=39$。对当前种群 $l$，由每个个体选2或5后代，下一代恰为 $\{2l+3j:0\le j\le l\}$。相邻种群 $l,l+3$ 的两条区间起点差6，而上一条至少含 $l+1\ge3$ 个格点，所以离散区间相连或重叠。归纳得到从 $2^n$ 到 $5^n$ 的完整步长3区间。

</div>
<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

对每个 $0\le\ell\le r$，导数项由 $C\mu^{n(\ell+1)}e^{-a\mu^n\epsilon}$ 乘相应概率控制，有限个停止种群的常数取最大值。因此内层求和不超过 $C\mu^{n(\ell+1)}e^{-a\mu^n\epsilon}$。相邻项之比为

$$
\mu^{\ell+1}e^{-a\epsilon(\mu-1)\mu^n}\longrightarrow0,
$$

所以级数绝对一致收敛。由全体有限阶导数的一致收敛，在每个正的紧区间内可逐项微分。本论证只用了每一代停止概率的和不超过1，以及停止时间几乎处处有限来获得完整混合表示；并未使用 $\sum_n n\mathbb P(\tau=n)<\infty$，故不需要有限均值。

</div>
<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

取连续紧支撑函数 $h(s)>0$ 对 $u<s<v$ 且在区间端点为零，并有 $0\le h\le f$；例如在 $(u,v)$ 内取 $\min(f(s),(s-u)(v-s))$，区间外取零。由于 $f$ 在区间闭包附近连续且非负，该定义连续。对 $y\in(ju,jv)$，$y/j\in(u,v)$；在卷积积分中取前 $j-1$ 个变量均足够接近 $y/j$，则最后一个变量也落在该区间。积分区域正体积、被积函数严格正，故 $h^{*j}(y)>0$（$j=1$ 直接成立）。由非负卷积及连续代表可得 $f^{*j}\ge h^{*j}$ 处处成立。分枝情形下，任意 $x>0$ 可取足够大的 $n$ 和可达的 $j$，使 $j/\mu^n\in(x/v,x/u)$，因为极端种群比值下端趋零、上端趋无穷且格距趋零。固定代的密度混合于是给严格正的一个贡献 $\mathbb P(Z_n=j)\mu^n f_j(\mu^n x)$，故密度在 $x$ 处严格正。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

第85.2节的高阶主控条件为 $B\beta>r+1$。取 $\beta=1/5,r=2$，需 $B/5>3$，故最小整数 $B=16$。低阶的15项由每项在正半轴的光滑性与有限系数逐项收敛处理；高阶和由加权 Fourier 可积主控处理。

</div>
<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

$W>0$ 且有限几乎处处，故 $0<e^{-t_0W}<1$ 几乎处处，期望 $q_0\in(0,1)$。又 $|\ell(\xi)|\le q_0$，对 $j\ge B$ 有 $|\ell|^j\le|\ell|^B q_0^{j-B}$。故由系数非负及 $a_{n,j}\le a_j$，

$$
\sum_{j\ge B}a_{n,j}|\ell|^j
\le|\ell|^Bq_0^{-B}\sum_{j\ge B}a_jq_0^j
\le|\ell|^Bq_0^{-B} K(q_0),
$$

极限级数同样成立。第80章仅保证 $K(q)$ 在 $0\le q<1$ 有限，$K(1)$ 不需要收敛；指数倾斜恰好带来 $q_0<1$，使上界有限。

</div>
<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

从一个初始个体开始，因后代至少为一，若第 $n$ 代恰有一个个体，则每代都必须恰好产生一个后代。这一事件概率为 $p_1^n$，所以 $a_{n,1}=p_1^{-n}p_1^n=1$，取极限得 $a_1=1$。由非负密度级数得 $g(x)\ge f_1(x)$ 几乎处处，利用光滑代表连续性得处处成立，且 $f_1(x)>0$。故 $g$ 的基本紧区间最小值严格正，$b(x)=x^{1-\beta}g(x)$ 亦然。将 $x=\mu^{-n}v$、$1\le v<\mu$ 代入，有 $f_1(x)/(x^{\beta-1}b(x))=g_n(v)/g(v)$。两者差于1的模至多 $\|g_n-g\|_{\infty,[1,\mu]}/\min_{[1,\mu]}g$，由一致收敛趋零。

</div>
<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

由 $g(x)=x^{\beta-1}b(x)$ 与定义 $b_r=x^{r+1-\beta}g^{(r)}$，直接求导得

$$
\begin{aligned}
b_1(x)&=(\beta-1)b(x)+xb'(x),\\
b_2(x)&=(\beta-1)(\beta-2)b(x)+2(\beta-1)xb'(x)+x^2b''(x).
\end{aligned}
$$

从 $b(\mu x)=b(x)$ 求导有 $\mu b'(\mu x)=b'(x)$、$\mu^2b''(\mu x)=b''(x)$，因此各项乘法周期性成立。仅有 $b>0$ 并不足以控制其一阶、二阶导数符号；例如形式上 $b$ 为正常数而 $1<\beta<2$ 时，二阶系数严格负，$\beta=1$ 或2时为零。故不能从主密度系数正性直接得到导数系数正性。

</div>
<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

记 $\varphi=\omega\log x$。由于 $\int_0^1u^{1+i\omega}du=1/(2+i\omega)$，

$$
\begin{aligned}
B_0(x)&=\int_0^1u(2+\cos(\omega\log(xu)))du\\
&=1+\operatorname{Re}\frac{e^{i\varphi}}{2+i\omega}
=1+\frac{2\cos\varphi+\omega\sin\varphi}{4+\omega^2}.
\end{aligned}
$$

当 $x$ 乘 $\mu$ 时 $\varphi$ 增加 $2\pi$，周期成立。振荡幅值为 $1/\sqrt{4+\omega^2}\le1/2$，所以 $B_0(x)\ge1/2>0$。这一计算只是核对密度周期积分关系的形式例子。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

此多项式的 $p=3/4,p_3=1/4$，所以首个非线性度数 $k=3$。由系数公式，

$$
a_3=\frac{1/4}{3/4-(3/4)^3}
=\frac{16}{21}.
$$

因低次系数 $a_2=0$，故 $K(z)=z+(16/21)z^3+O(z^4)$，而代入逆函数关系 $K(H(w))=w$ 得 $H(w)=w-(16/21)w^3+O(w^4)$。逆函数的首个非线性项符号相反。

</div>
<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

在 $|z|\le R<1$，正系数及系数单调性给 $|P^{\circ n}(z)|\le P^{\circ n}(R)=p^n K_n(R)\le p^nK(R)\to0$，一致成立。由 $K'(0)=1$，存在零附近的两个开邻域使 $K$ 在其中为全纯双射，逆函数为 $H$。充分大 $n$ 时 $P^{\circ n}(z)$ 全部落在 $K$ 的这一局部邻域内，而 Schröder 方程迭代给 $K(P^{\circ n}(z))=p^nK(z)$。对等式施加该局部逆得结论。过程只反演那些已被迭代送到零附近的值，不需要 $z$ 本身位于局部邻域，也无需 $K$ 在全单位圆盘单叶。

</div>
<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

Cauchy 估计给 $|d_j|\le\eta R^{-j}$，且 $|\ell(\xi)|\le q_0<R$。于是

$$
\left|\sum_{j\ge B}d_j\ell(\xi)^j\right|
\le\eta(|\ell(\xi)|/R)^B\sum_{j\ge0}(q_0/R)^j
=\frac{\eta|\ell(\xi)|^B}{R^B(1-q_0/R)}.
$$

再用 $|\ell(\xi)|\le C(1+|\xi|)^{-\beta}$。欲有包括二阶导数的加权积分收敛，要求 $B\beta>r+1=3$，即 $B>12$，最小整数13。这也使低阶有限和只有12项，它们由第84章局部光滑性单独处理。

</div>
<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

$g_\ell$ 对应解析级数 $K^\ell$，而 $K(z)$ 的一次系数为一且全部系数非负，所以 $K^\ell$ 的 $z^\ell$ 系数为一，其余非零系数也非负。因而 $\mathcal D_{K^\ell}\ge f_\ell$ 几乎处处，再由二者在正半轴连续，处处成立。第84章的严格正密度及卷积正性给 $f_\ell(x)>0$。对非空正紧区间 $I$，连续正函数 $g_k$ 的最小值 $m_I>0$。第86.4节写为 $g-g_n=a_k p^{(k-1)n}g_k+O_I(p^{kn})$，当 $n$ 充分大使误差界至多 $(a_k m_I/2)p^{(k-1)n}$，就有

$$
\frac{a_k m_I}2 p^{(k-1)n}\le g(x)-g_n(x)
\le C_I p^{(k-1)n}\quad(x\in I).
$$

这给统一的非零首项和双边量级。

</div>
<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

令 $K(z)=z+a_2z^2+a_3z^3+O(z^4)$。将 $P(z)=p z+(1-p)z^2$ 代入 $K(P)=p K$，比较二次项得

$$
(1-p)+a_2p^2=pa_2,\qquad a_2=1/p.
$$

比较三次项得 $2a_2p(1-p)+a_3p^3=pa_3$，即 $a_3=2/[p(1+p)]$。设 $H(w)=w+h_2w^2+h_3w^3+O(w^4)$，由 $K(H(w))=w$ 有 $h_2=-a_2=-1/p$、$h_3=-a_3-2a_2h_2=2a_2^2-a_3=2/[p^2(1+p)]$。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

由于 $D_\mu(s_1+\cdots+s_\ell)=D_\mu(s_1)+\cdots+D_\mu(s_\ell)$，缩放推前与卷积交换，所以

$$
(D_\mu)_\#\sigma^{*\ell}=((D_\mu)_\#\sigma)^{*\ell}
=(p\sigma)^{*\ell}=p^\ell\sigma^{*\ell}.
$$

若 $g_\ell$ 是卷积密度，左端密度是 $\mu^{-1}g_\ell(x/\mu)$，故 $\mu^{-1}g_\ell(x/\mu)=p^\ell g_\ell(x)$ 几乎处处。将 $x$ 替换成 $\mu x$，并用 $p=\mu^{-\beta}$ 得 $g_\ell(\mu x)=\mu^{\ell\beta-1}g_\ell(x)$ 几乎处处。两个函数在正半轴连续，因此等式处处成立。

</div>
<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

$\mu=3/4+3/4=3/2$，$\beta=\log(4/3)/\log(3/2)$，$k=3$。第86章得 $h_2=0,h_3=-16/21$。因此

$$
f_1(x)=x^{\beta-1}b_1(x)-\frac{16}{21}x^{3\beta-1}b_3(x)+O(x^{4\beta-1}).
$$

$b_3(x)=x^{1-3\beta}g_3(x)$ 是严格正乘法周期函数，$g_3$ 为 Schröder 测度三次卷积密度。修正的绝对幂次为 $3\beta-1$，相对于主项的阶数为 $x^{2\beta}$；修正为负，且相对于主密度的首个偏离在充分小正点均不为零。

</div>
<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

每个 $b_\ell$ 在全正半轴有统一上界，$\ell\beta-1>-1$，因此各有限项在零端可积。余项绝对值至多 $C s^{(M+1)\beta-1}$ 对充分小的 $s>0$ 成立，故积分余项至多 $C x^{(M+1)\beta}/((M+1)\beta)$。每个保留项通过 $s=xu$ 代换积分成

$$
\int_0^x s^{\ell\beta-1}b_\ell(s)ds=x^{\ell\beta}\int_0^1u^{\ell\beta-1}b_\ell(xu)du=x^{\ell\beta}B_\ell(x).
$$

故余项较第 $M$ 级的形式幂 $x^{M\beta}$ 多一个 $x^\beta$；若 $h_M=0$，实际最后非零保留项更早，差距更大。这里各 $B_\ell$ 严格正且有界，故不隐藏额外随 $x$ 增长的系数。

</div>
<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

第86章第5题给 $h_1=1$、$h_2=-1/p$、$h_3=2/[p^2(1+p)]$。代入第87.2节公式，

$$
f_1(x)=x^{\beta-1}b_1(x)-\frac1p x^{2\beta-1}b_2(x)
+\frac{2}{p^2(1+p)}x^{3\beta-1}b_3(x)
+O(x^{4\beta-1}).
$$

其中 $\mu=2-p$、$\beta=-\log p/\log(2-p)$，各 $b_\ell$ 是正的乘法周期函数。这是按修正幂次排列的有限阶渐近，而非纯 Taylor 展开。

</div>
<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

由 $g_\ell(x)=x^{\ell\beta-1}b_\ell(x)$ 直接求导，

$$
b_{\ell,1}(x)=(\ell\beta-1)b_\ell(x)+x b_\ell'(x).
$$

从 $b_\ell(\mu x)=b_\ell(x)$ 得 $\mu b_\ell'(\mu x)=b_\ell'(x)$，因此上式乘法周期。形式例取 $b_\ell(x)\equiv C>0$，若 $\ell\beta<1$，则 $b_{\ell,1}=(\ell\beta-1)C<0$；若 $\ell\beta=1$，则它恒为零。所以周期密度系数的正性不能转化成导数系数的正性。该例只说明逻辑界限，不要求它来自某个实际分枝模型。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

记 $\gamma=\ell\beta>0$。由 $A_\ell(\log x)=\sum_n a_{\ell,n}x^{i\omega_n}$，可写

$$
g_\ell(x)=\sum_n a_{\ell,n}x^{\gamma+i\omega_n-1}.
$$

系数绝对可和，近零的绝对积分由 $x^{\gamma-1}$ 控制。故

$$
x^{-\gamma}\int_0^x g_\ell(v)dv
=\sum_n\frac{a_{\ell,n}}{\gamma+i\omega_n}x^{i\omega_n}.
$$

令 $x=e^u$，累计周期的展开使用 $e^{i\omega_nu}$。对 Laplace 周期，在 $r=e^u x$ 的积分换元中 $\log x=\log r-u$，于是

$$
C_\ell(u)=\sum_n a_{\ell,n}e^{-i\omega_nu}
\int_0^\infty e^{-r}r^{\gamma+i\omega_n-1}dr
=\sum_n\Gamma(\gamma+i\omega_n)a_{\ell,n}e^{-i\omega_nu}.
$$

求和积分交换由 $\Gamma(\gamma)\sum |a_{\ell,n}|<\infty$ 保证。这里出现负频率符号不是系数取了共轭，而是 Laplace 参数增加时典型原变量尺度减小。

</div>
<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

若 $A_1=A$ 恒定，则 $g_1(x)=Ax^{\beta-1}$，只有零频模式。$C_1=A\Gamma(\beta)$，$C_\ell=C_1^\ell$，所以

$$
A_\ell=\frac{[A\Gamma(\beta)]^\ell}{\Gamma(\ell\beta)}.
$$

特别直接卷积计算给

$$
(g_1*g_1)(x)=A^2\int_0^x v^{\beta-1}(x-v)^{\beta-1}dv
=A^2 x^{2\beta-1}\int_0^1u^{\beta-1}(1-u)^{\beta-1}du.
$$

Beta 积分为 $\Gamma(\beta)^2/\Gamma(2\beta)$（例如将乘积 Gamma 积分以两变量之和及比例换元），故归一化周期正是 $A_2=A^2\Gamma(\beta)^2/\Gamma(2\beta)$，与 Laplace 结果吻合。

</div>
<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

此时 $a_{1,0}=A$、$a_{1,1}=a_{1,-1}=A\delta/2$，其余为零。故设

$$
c_0=A\Gamma(\beta),\qquad
c_+=\frac{A\delta}{2}\Gamma(\beta+i\omega_1),\qquad
c_-=\frac{A\delta}{2}\Gamma(\beta-i\omega_1)=\overline{c_+}.
$$

则 $C_1(u)=c_0+c_+e^{-i\omega_1u}+c_-e^{i\omega_1u}$。平方的常数系数为 $c_0^2+2c_+c_-$，二次谐波 $e^{-2i\omega_1u}$ 的系数为 $c_+^2$，对侧为其共轭。因此

$$
a_{2,0}=\frac{c_0^2+2|c_+|^2}{\Gamma(2\beta)},\qquad
a_{2,2}=\frac{c_+^2}{\Gamma(2\beta+2i\omega_1)},\qquad a_{2,-2}=\overline{a_{2,2}}.
$$

Gamma 非零保证反演合法。即使原密度周期只有一个非零正频率，平方卷积也会产生新的二次谐波；常数模式也受到原振荡项影响。

</div>
<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

令 $I_m(z)=\int_0^1 v^{z-1}(1-v)^m dv$，$\operatorname{Re}z>0$。$m=0$ 时 $I_0(z)=1/z$。若 $m\ge1$，分部积分的两端边界消失，得 $I_m(z)=mI_{m-1}(z+1)/z$，归纳即 $I_m(z)=m!/[z(z+1)\cdots(z+m)]$。换元 $v=r/m$，

$$
m^z I_m(z)=\int_0^m r^{z-1}(1-r/m)^m dr.
$$

对固定 $r>0$，核趋于 $e^{-r}$，绝对值由 $r^{\operatorname{Re}z-1}e^{-r}$ 控制，因此左侧趋于 $\Gamma(z)$。

另一方面

$$
m^z I_m(z)=z^{-1}\exp\left(z\left(\log m-\sum_{j=1}^m\frac1j\right)
-\sum_{j=1}^m\left[\log(1+z/j)-z/j\right]\right).
$$

第二个和由 Taylor 展开的 $O(j^{-2})$ 尾绝对收敛；第一个调和和差有极限，例如 $\sum_{j=1}^m1/j-\log m$ 非增且由 $\sum_{j=1}^m1/j\ge\log(m+1)$ 保证下界（递增 $m$ 时用 $\log(1+1/m)\ge1/(m+1)$）。所有主支对数合法，因为 $1+z/j$ 实部为正。因此指数的极限有限，指数非零且 $z\ne0$，证明 $\Gamma(z)\ne0$。

</div>
<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

设真实系数 $c_n$ 的测量值为 $c_n+\epsilon_n$，反演得到 $(c_n+\epsilon_n)/\Gamma(\gamma+i\omega_n)$，因此该 Fourier 模的误差绝对值为

$$
\frac{|\epsilon_n|}{|\Gamma(\gamma+i\omega_n)|}.
$$

由 Gamma 指数界，对任意 $0<\theta<\pi/2$，

$$
\frac1{|\Gamma(\gamma+i\omega_n)|}\ge
\frac{(\cos\theta)^\gamma}{\Gamma(\gamma)}e^{\theta|\omega_n|}.
$$

若希望反演误差不超过固定阈值 $\eta$，必须有 $|\epsilon_n|\le\eta|\Gamma(\gamma+i\omega_n)|$，特别必须不超过 $C_\theta\eta e^{-\theta|\omega_n|}$。这是必要的测量精度条件，并不宣称这一指数上界自身足以保证反演误差小。高频测量误差因此可能在反演中被指数放大。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

设 $\operatorname{Re}z>-\gamma$，$\mu=e^T$。用乘法尺度分段并换元 $x=\mu^{-j}v$，

$$
\begin{aligned}
\int_0^1 x^{z+\gamma-1}b(x)dx
&=\sum_{j=0}^\infty e^{-jT(z+\gamma)}
\int_{\mu^{-1}}^1 v^{z+\gamma-1}b(v)dv\\
&=\frac{\int_{\mu^{-1}}^1 v^{z+\gamma-1}b(v)dv}{1-e^{-T(z+\gamma)}} .
\end{aligned}
$$

每个分段中的 $b(\mu^{-j}v)=b(v)$；几何级数绝对收敛因为 $\operatorname{Re}(z+\gamma)>0$。分子是固定正紧区间积分的整函数。候选点 $z_0=-\gamma-i\omega_n$ 处分母为零，且导数 $Te^{-T(z_0+\gamma)}=T$。分子值为

$$
\int_{\mu^{-1}}^1 v^{-1-i\omega_n}b(v)dv=\int_{-T}^0 A(u)e^{-i\omega_nu}du=T a_n.
$$

故留数为 $a_n$，若为零则该简单分母零点被抵消。

</div>
<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

由第87章，$A_\ell(u)=b_\ell(e^u)$ 严格正且连续周期，故平均 $a_{\ell,0}=T^{-1}\int_0^TA_\ell(u)du>0$。第89.3节给 $z=-\ell\beta$ 的留数 $h_\ell a_{\ell,0}$。当 $h_\ell\ne0$，这个乘积非零，故必是实际简单极点，留数与 $h_\ell$ 同号。

对 $n\ne0$，系数 $a_{\ell,n}$ 是正周期函数与振荡复相位的积分，可能因振荡抵消而恰为零，即使函数本身处处严格正。若系数零，对应的简单极点可去。不能从密度周期正性推出其所有 Fourier 模式非零。

</div>
<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

由 $P(z)=\tfrac34 z+\tfrac14 z^3$，$p=3/4,\mu=P'(1)=3/2$，故

$$
\beta=\frac{\log(4/3)}{\log(3/2)}.
$$

首个高阶非零后代系数是 $p_3=1/4$，所以 $k=3$。由 Schröder 方程 $K(P(z))=pK(z)$，比较二、三次系数可知 $K$ 的二次系数为零，三次系数满足 $p_3+a_3^{\rm Sch}p^3=pa_3^{\rm Sch}$。因此

$$
a_3^{\rm Sch}=\frac{1/4}{3/4-(3/4)^3}=\frac{16}{21},\qquad h_3=-\frac{16}{21}.
$$

所以除 $z=-\beta$ 的正留数极点外，首个下一行的确定实极点为 $z=-3\beta$，留数 $-(16/21)a_{3,0}<0$。实点 $-2\beta$ 及其整条候选竖线均无极点，因为 $h_2=0$。

</div>
<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

在 $z=-\beta$ 的某个小圆盘，亚纯展开给

$$
\mathcal M(z)=\frac{a_{1,0}}{z+\beta}+\mathcal H(z)
$$

其中 $\mathcal H$ 全纯。微分得到 $\mathcal M'(z)=-a_{1,0}(z+\beta)^{-2}+\mathcal H'(z)$，后一项在更小的紧圆盘有界。故当 $\gamma\uparrow\beta$，

$$
-\mathcal M'(-\gamma)=\frac{a_{1,0}}{(\beta-\gamma)^2}+O(1).
$$

由于对于每个 $\gamma<\beta$、足够接近 $\beta$，$-\gamma$ 在初始全纯半平面中，直接用第89.1节积分下微分合法，给 $-\mathcal M'(-\gamma)=\mathbb E[W^{-\gamma}(-\log W)]$。因此所需渐近成立；尽管 $-\log W$ 可取负值，发散的正首项由小 $W$ 区域决定。

</div>
<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

对固定 $x>0,\operatorname{Re}u>0$，令 $r=tx$，得到 $\int_0^\infty t^{u-1}e^{-tx}dt=x^{-u}\Gamma(u)$。当 $0<\operatorname{Re}u<\beta$，对绝对值应用相同实指数换元，积分期望为 $\Gamma(\operatorname{Re}u)\mathbb E W^{-\operatorname{Re}u}<\infty$。因此 Fubini 适用并给

$$
\int_0^\infty t^{u-1}L(t)dt=\Gamma(u)\mathcal M(-u).
$$

若 $z_0=-\ell\beta-i\omega_n$，$u_0=-z_0$，则 $\mathcal M(z)$ 的极项为 $h_\ell a_{\ell,n}/(z-z_0)$。代入 $z=-u$，分母变成 $-(u-u_0)$，所以 $\mathcal M(-u)$ 的留数是 $-h_\ell a_{\ell,n}$。Gamma 在 $u_0$ 的实部为正，全纯且非零，乘积留数为 $-h_\ell a_{\ell,n}\Gamma(u_0)$。

若首项密度周期恒定，所有 $a_{1,n}$ 在 $n\ne0$ 时为零，$a_{1,0}>0$，$h_1=1$。因此第一条候选竖线 $\operatorname{Re}u=\beta$ 上仅实点 $\beta$ 有极点，留数 $-a_{1,0}\Gamma(\beta)\ne0$；乘 Gamma 不会产生新的极点，也不会将这一非零极点抵消。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

给定 $\mathcal F_{n+\ell}$，真实分枝极限的条件表示为 $W=\mu^{-(n+\ell)}\sum_{i=1}^{Z_{n+\ell}}W_i$（等式指条件分布）。故当 $Z_{n+\ell}=j$，

$$
\mathbb P(E_n(v)\mid\mathcal F_{n+\ell})=F_j(\mu^\ell v).
$$

由条件期望，

$$
\mathbb P(Z_{n+\ell}=j,E_n(v))
=\mathbb P(Z_{n+\ell}=j)F_j(\mu^\ell v)
=p^{n+\ell}a_{n+\ell,j}F_j(\mu^\ell v).
$$

若 $\ell<0$，需要 $n\ge-\ell$ 才有相应代数；固定 $\ell$ 时这一条件最终自动满足。除以 $F_1(\mu^{-n}v)$ 并令 $n\to\infty$，即得 $\pi_{v,\ell}(j)$。利用 $H(\mu^\ell v)=p^{-\ell}H(v)$（正负整数均成立），

$$
\sum_{j\ge1}\pi_{v,\ell}(j)=\frac{p^\ell H(\mu^\ell v)}{H(v)}=1.
$$

所以逐点极限具有总质量一，确实是概率而不是带有逃逸质量的次概率分布。

</div>
<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

若 $S_j$ 是 $j$ 个独立的 $W$ 的和，则指数 Markov 不等式给

$$
\mathbb P(S_j\le a)=\mathbb P(e^{-tS_j}\ge e^{-ta})\le e^{ta}(\mathbb Ee^{-tW})^j=e^{ta}L(t)^j.
$$

对 $v\in[v_0,v_1]$，条件概率公式中的 $a_{n+\ell,j}\le a_j$，阈值满足 $\mu^\ell v\le\mu^\ell v_1$，且对足够大 $n$ 分母 $p^{-n}F_1(\mu^{-n}v)\ge H(v_0)/2$。故条件及极限概率统一受 $Ca_jL(t)^j$ 控制。选 $b$ 满足 $1<b<1/L(t)$，就有 $\sum_j a_j(bL(t))^j=K(bL(t))<\infty$。

先截断至 $j\le J$，固定每个 $j$ 的条件概率由 $a_{n+\ell,j}\to a_j$ 及分母一致收敛而在正紧区间上一致收敛；余下带权和由 $2C\sum_{j>J}a_j(bL(t))^j$ 控制，可任意小。两步合并即得带权全变差收敛。对 $j^k$ 使用 $j^k\le C_{k,b}b^j$，即可导出任意固定阶矩收敛。若只有每个固定 $j$ 逐点收敛，即使总质量趋一，也可能在趋于无穷的状态上放置很小概率而导致高阶矩变大；带指数权主控排除了这种情形。

</div>
<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

由于后代数至少一，$Z_h=1$ 当且仅当前 $h$ 次生殖始终为一次后代，即前 $h$ 代没有真正分枝。按 $\tau$ 的定义，这就是 $\tau\ge h$。无条件其概率是 $p^h$。因此对固定整数 $\ell$、$n+\ell\ge0$，

$$
\mathbb P(\tau-n\ge\ell,E_n(v))=p^{n+\ell}F_1(\mu^\ell v)
$$

并由除以条件事件及尺度极限给 $S_v(\ell)=p^\ell F_1(\mu^\ell v)/H(v)$。

原分枝方程为 $F_1(x)=\sum_{j\ge1}p_j F_j(\mu x)$。代入 $x=\mu^\ell v$，得到

$$
S_v(\ell)-S_v(\ell+1)=\frac{p^\ell}{H(v)}\sum_{j\ge2}p_jF_j(\mu^{\ell+1}v).
$$

存在某 $j\ge2$ 的 $p_j>0$，且 $\mathbb P(W\le a/j)>0$ 对 $a>0$ 成立，因独立性 $F_j(a)\ge F_1(a/j)^j>0$。所以每一个相邻尾差严格正。两端尾极限分别为1和0，故这些尾差确为总和为一且所有整数质量正的概率分布。

</div>
<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

$p=3/4$、$\mu=P'(1)=3/2$，第一个真正分枝是 $k=3$。比较 Schröder 方程的三次项可得 $p_3+a_3^{\rm Sch}p^3=pa_3^{\rm Sch}$，因此

$$
a_3^{\rm Sch}=\frac{1/4}{3/4-(3/4)^3}=\frac{16}{21}.
$$

右尾为 $p^\ell/H(v)$（$\ell\to+\infty$），左尾为

$$
\frac{16}{21} v^{2\beta}\frac{B_3(v)}{B_1(v)}p^{-2\ell}
+O(p^{-3\ell})\qquad(\ell\to-\infty).
$$

所以若用正的距离 $R$ 表示离中心很远的偏移，右尾衰减率约 $e^{-R|\log p|}$，左尾衰减率约 $e^{-2R|\log p|}$，后者是前者指数的两倍。常数依赖所选尺度相位 $v$。

</div>
<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

由 $H(\mu v)=p^{-1}H(v)$，

$$
S_{\mu v}(\ell)=p^\ell F_1(\mu^{\ell+1}v)/(p^{-1}H(v))=S_v(\ell+1).
$$

这恰是 $D_v-1$ 的整数尾概率，故两者同分布。由第90.4节，对充分大整数 $R$，$\mathbb P(D_v\ge R)=O(p^R)$，$\mathbb P(D_v<-R)=O(p^{(k-1)R})$。由于 $k\ge2$、$p<1$，合并得 $\mathbb P(|D_v|\ge R)\le C p^R$（平移一位仅改变常数）。对任意固定整数 $m\ge1$，

$$
\mathbb E|D_v|^m
\le \sum_{R=0}^\infty (R+1)^m \mathbb P(|D_v|\ge R)<\infty
$$

因为多项式乘几何级数可和。这里同时使用了偏移的正尾和负尾，而不只从无条件首次分枝是几何时间推断条件偏移矩。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

由 $K(P(z))=\sum_{i\ge1}a_iP(z)^i=p\sum_{j\ge1}a_jz^j$，比较第 $j$ 项；因 $P(z)^i$ 的最低次数为 $i$，左边仅含 $i\le j$ 项，得到 $\sum_i a_iQ_{ij}=pa_j$。

另一方面 $S_i=W_1+\cdots+W_i$ 按分枝方程，可表示为 $\mu^{-1}$ 乘 $Q_{ij}$ 分布抽得的 $j$ 个独立原极限之和。因此

$$
F_i(x)=\sum_{j\ge1} Q_{ij} F_j(\mu x).
$$

取 $x=\mu^\ell v$，就得到 $\sum_jQ_{ij}^{(v,\ell)}=1$，因为分母 $F_i(\mu^\ell v)>0$；每个条件转移项均非负。它对于下一代仍保留 $j<i$ 不可能的性质。

</div>
<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

起点边际为 $\pi_{v,r}(i_r)=p^r a_{i_r} F_{i_r}(\mu^r v)/H(v)$。相继乘以条件转移

$$
\prod_{\ell=r}^{s-1}Q_{i_\ell i_{\ell+1}}\frac{F_{i_{\ell+1}}(\mu^{\ell+1}v)}{F_{i_\ell}(\mu^\ell v)}
$$

可见各中间 $F$ 因子及起点的 $F_{i_r}(\mu^rv)$ 逐项相消，仅剩末端 $F_{i_s}(\mu^s v)$。于是得到正文 $\Pi_{v;r,s}$ 公式。

从右移除末状态，对 $i_s$ 求和，$Q_{i_{s-1}i_s}F_{i_s}(\mu^s v)$ 之和恰是 $F_{i_{s-1}}(\mu^{s-1}v)$，从而恢复短窗口概率。反方向从左移除首状态，$\sum_{i_r}a_{i_r}Q_{i_ri_{r+1}}=p a_{i_{r+1}}$，起点因子变为 $p^{r+1}a_{i_{r+1}}$，也恢复相应短窗口。任意有限子窗口皆可通过增大窗口再消去不需要的状态得到，所以一致性完整成立。

</div>
<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

条件转移只允许 $j\ge i$，因此在可数个相邻时间上几乎处处都单调，路径整体在整数时间上非减。由 $\pi_{v,\ell}(1)=p^\ell F_1(\mu^\ell v)/H(v)$，当 $\ell\to-\infty$，该概率趋一。过去极限 $Z_{-\infty}=\inf_\ell\mathcal Z_\ell^{(v)}$ 为正整数，且事件 $\{\mathcal Z_\ell^{(v)}=1\}$ 随 $\ell$ 向过去扩张，因此连续性给 $\mathbb P(Z_{-\infty}=1)=1$。正整数的下确界为1时，至少某个时刻已经等于1；由单调性，更早各时刻恒为1。

未来方面，对固定 $K$，由边际公式

$$
\mathbb P(\mathcal Z_\ell^{(v)}\le K)\le p^\ell H(v)^{-1}\sum_{j\le K}a_j\longrightarrow0.
$$

这些事件随 $\ell$ 增大而递减，因此未来上确界不超过 $K$ 的概率为零。取所有正整数 $K$ 的可数并，即知几乎处处未来种群趋于无穷。若没有路径单调性，单时刻概率趋于1或0一般不能直接推出这样的几乎处处最终状态陈述。

</div>
<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

因为 $\mathbb EW=1$，由 $e^{-x}\ge1-x$ 得 $L(1/M)\ge1-1/M$。当 $M\ge2,j\le M$，

$$
L(1/M)^j\ge(1-1/M)^M\ge e^{-2},
$$

其中最后由 $M\log(1-1/M)\ge-M/(M-1)\ge-2$ 得出。由于 $K(z)=\sum_j a_jz^j$ 且系数非负，

$$
\sum_{j\le M}a_j
\le e^2\sum_{j\le M}a_jL(1/M)^j
\le e^2K(L(1/M)).
$$

第88章的 Laplace 周期归一化给 $K(L(t))=t^{-\beta}C_1(\log t)$，其中 $C_1$ 连续周期从而全局有界。取 $t=1/M$，得到 $\sum_{j\le M}a_j\le C M^\beta$。对 $M=1$ 只需适当扩大常数。该方法直接控制非负系数部分和，并未需要对每一项 $a_j$ 单独求渐近表达。

</div>
<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

由联合概率公式，

$$
P_\ell:=\mathbb P(|V^{(v)}-\mu^{-\ell}\mathcal Z_\ell^{(v)}|>\epsilon)
=\frac{p^\ell}{H(v)}\sum_j a_j\mathbb P(|S_j-j|>\epsilon\mu^\ell,\ S_j\le v\mu^\ell).
$$

令 $M=\lceil4v\mu^\ell\rceil$。对 $j\le M$，忽略阈值再用 Chebyshev 及 $\mathbb E S_j=j,\operatorname{Var}(S_j)=j\operatorname{Var}(W)$，得到该部分至多

$$
\frac{p^\ell \operatorname{Var}(W)}{H(v)\epsilon^2\mu^{2\ell}}\sum_{j\le M}j a_j
\le C_{\epsilon,v}p^\ell\mu^{-2\ell}M^{\beta+1}=O_{\epsilon,v}(\mu^{-\ell}).
$$

对 $j>M$，选 $t_0>0$ 足够小使 $L(t_0)\le e^{-t_0/2}$，由 $j>4v\mu^\ell$ 得

$$
\mathbb P(S_j\le v\mu^\ell)\le
e^{t_0v\mu^\ell}L(t_0)^j\le e^{-t_0j/4}.
$$

故该部分至多

$$
\frac{p^\ell}{H(v)}\sum_{j>M} a_j e^{-t_0j/4}
\le\frac{p^\ell}{H(v)}e^{-t_0M/8}K(e^{-t_0/8}) .
$$

两部分关于 $\ell\to+\infty$ 都可和，所以 $\sum_\ell P_\ell<\infty$；第一 Borel–Cantelli 引理给对每个 $\epsilon>0$，该偏差事件几乎处处仅有限次出现。再对 $\epsilon=1/k$ 取可数交，得到 $\mu^{-\ell}\mathcal Z_\ell^{(v)}\to V^{(v)}$ 几乎处处。本证明只用联合单代概率、原 $W$ 的独立和方差及可和尾估计，不需要条件过程具有原分枝鞅性质。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

由于 $\sum_jp_j=1$、所有可能后代 $j\ge k$，对 $s\ge0$ 有

$$
p_ke^{-ks}\le P(e^{-s})\le e^{-ks}.
$$

取负对数即 $ks\le g(s)\le ks-\log p_k$。由 $\psi_{n+1}=g(\psi_n)$，归一化 $B_n=k^{-n}\psi_n$ 满足

$$
0\le B_{n+1}-B_n=k^{-n-1}\big(g(\psi_n)-k\psi_n\big)
\le k^{-n-1}|\log p_k|.
$$

对 $n$ 起所有差求和得尾界 $|\log p_k|/[(k-1)k^n]$，它与 $v$ 无关，因而统一收敛。由定义

$$
B(\mu v)=\lim_n k^{-n}\psi(\mu^{n+1}v)
=k\lim_n k^{-(n+1)}\psi(\mu^{n+1}v)=kB(v).
$$

正性来自 $B\ge B_0=\psi(v)>0$。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

定义 $S(s)=\sum_jp_je^{-js}$。则 $S'(s)=-\sum_j jp_je^{-js}$、$S''(s)=\sum_jj^2p_je^{-js}$，所以 $g'=-S'/S=\mathbb E_{\pi(s)}N$，$g''=-(S''S-(S')^2)/S^2=-\operatorname{Var}_{\pi(s)}(N)$。对 $j>k$ 有 $\pi_j(s)\le(p_j/p_k)e^{-(j-k)s}\le(p_j/p_k)e^{-s}$，故

$$
g'(s)-k=\sum_{j>k}(j-k)\pi_j(s)\le C e^{-s},
\quad
|g''(s)|\le\sum_{j>k}(j-k)^2\pi_j(s)\le C'e^{-s}.
$$

在固定紧区间 $[A,B]$，$\psi_j(v)\ge k^j\psi(A)$，链式法则给 $B_n'(v)=\psi'(v)\prod_{j<n}[g'(\psi_j)/k]$。因子不小于1且与1的差被一致可和级数 $Ce^{-k^j\psi(A)}$ 控制，故乘积一致收敛至正有限函数。再取对数导数，得到

$$
\frac{B_n''}{B_n'}=\frac{\psi''}{\psi'}+
\sum_{j<n}\frac{g''(\psi_j)}{g'(\psi_j)}\psi_j'.
$$

由 $g'\le m$ 有 $\psi_j'\le m^j\max\psi'$；又分母至少 $k$，所以右侧级数一致可和。基本积分公式逐次传递一阶与二阶导数的局部一致极限，给出 $C^2$ 正则性。因为原 $\psi''<0$ 且级数非正，同时 $B'>0$，所得 $B''<0$。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

从 $B(\mu v)=kB(v)$ 求导，得 $B'(\mu v)=qB'(v)$，其中 $q=k/\mu\in(0,1)$。$B'>0$ 且严格递减，固定一个正 $v$，分别沿 $\mu^n v$ 和 $\mu^{-n}v$ 使导数趋0及无穷，因此连续 $B'$ 的值域恰为正半轴，且每个 $w>0$ 有唯一原像 $v_w$。严格凹性使 $B(v)-vw$ 在导数为零的 $v_w$ 达到唯一最大值；因 $B(0+)=0$，严格递减导数说明 $\int_0^{v_w}B'(v)dv>v_wB'(v_w)$，故最大值严格正。导数严格单调的连续逆 $v_w$ 给率函数连续性。

在 $I_-(qw)$ 的上确界中替换 $v=\mu u$，有

$$
B(\mu u)-\mu u q w=k(B(u)-uw).
$$

对所有正 $u$ 取上确界即 $I_-(qw)=k I_-(w)$。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

$B_n(v)=k^{-n}\psi(\mu^nv)$，所以 $B_n'(v)=(\mu/k)^n\psi'(\mu^nv)=q^{-n}\mathbb E_{\mu^nv}W$。二阶求导给 $B_n''=-(\mu^2/k)^n\operatorname{Var}_{\mu^nv}(W)$，于是归一化变量方差恰为 $-k^{-n}B_n''$。导数的收敛保证均值趋 $B'(v)$，方差趋零，故固定宽度窗口的倾斜概率趋一。

对目标 $q^nw$，选 $v>v_w$，则 $w'=B'(v)<w$。取 $\epsilon\in(0,\min(w',w-w'))$，窗口 $A_n=\{|q^{-n}W-w'|\le\epsilon\}$ 完全落在目标左尾内。逆倾斜给

$$
\mathbb P(W\le q^nw)\ge
\exp[-k^n(B_n(v)-v(w'-\epsilon))]\mathbb P_{\mu^nv}(A_n).
$$

取负对数除以 $k^n$ 后，上极限至多 $B(v)-vw'+v\epsilon$，因为最后的倾斜概率趋1。先令 $\epsilon\downarrow0$，再令 $v\downarrow v_w$，得到上极限至多 $I_-(w)$。另一方面 Chernoff 下界于负对数给 $I_-(w)$，故配对证明成立。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

设同为非增的函数列 $f_n$ 在紧区间逐点趋于连续函数 $f$（非减情形取负号）。给定 $\epsilon>0$，由 $f$ 的一致连续性选择有限网格，使相邻网格点间的 $f$ 振荡至多 $\epsilon$。对充分大 $n$，所有网格点的 $|f_n-f|$ 至多 $\epsilon$。由于任一点的 $f_n$ 位于相邻网格点函数值之间，误差至多 $2\epsilon$，故一致收敛。

取 $f_n(w)=-k^{-n}\log\mathbb P(W\le q^nw)$，在 $[1,1/q]$ 上一致趋于正连续 $I_-(w)$。写任意小 $x=q^nw$，其中 $1\le w<1/q$，且 $n\to\infty$。因基本区间上 $I_-(w)$ 的正下界，一致收敛意味着

$$
\frac{-\log\mathbb P(W\le x)}{k^nI_-(w)}\to1.
$$

反复用尺度式 $I_-(q w)=kI_-(w)$，分母恰为 $I_-(x)$。令 $\alpha=\log k/\log(1/q)$，$L_-(x)=x^\alpha I_-(x)$ 即为正连续函数且 $L_-(qx)=L_-(x)$。所以负对数等于 $x^{-\alpha}L_-(x)(1+o(1))$，对任意方式 $x\downarrow0$ 都成立。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

因为每个可能后代均不超过 $m$，$p_me^{ms}\le P(e^s)\le e^{ms}$ 对 $s\ge0$ 成立。因此 $ms+\log p_m\le g(s)\le ms$，进而

$$
0\le C_n(v)-C_{n+1}(v)\le m^{-n-1}|\log p_m|.
$$

求和给 $m^{-n}|\log p_m|/(m-1)$ 的统一剩余误差。Jensen 给 $P(e^s)=\mathbb Ee^{sN}\ge e^{\mu s}$，故 $\lambda_J\ge\mu^J\lambda(v)\to\infty$。选 $J$ 使 $\lambda_J>|\log p_m|/(m-1)$，从此层利用下递推 $\lambda_{j+1}\ge m\lambda_j+\log p_m$ 得极限至少 $m^{-J}(\lambda_J-|\log p_m|/(m-1))>0$。由定义向尺度 $\mu$ 缩放一个单位，即有 $C(\mu v)=mC(v)$。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

设 $S(s)=\sum_jp_je^{js}$，$g=\log S$。对它求导，得 $g'=S'/S=\mathbb E_{\pi^+(s)}N$，$g''=S''/S-(S'/S)^2=\operatorname{Var}_{\pi^+(s)}(N)$。对 $j<m$，分母至少 $p_me^{ms}$，因而 $\pi_j^+(s)\le(p_j/p_m)e^{-(m-j)s}\le(p_j/p_m)e^{-s}$。求和给

$$
0\le m-g'\le C e^{-s},\qquad 0\le g''\le \mathbb E(m-N)^2\le C'e^{-s}.
$$

令 $\lambda_j(v)=\lambda(\mu^jv)$，在正紧区间上 $\lambda_j\ge\mu^j\lambda(A)$，于是乘积表达

$$
C_n'=\lambda'\prod_{j<n}g'(\lambda_j)/m
$$

中各因子属于 $[1/m,1]$，缺失量被一致可和的 $C'e^{-\mu^j\lambda(A)}$ 控制。所以取对数得到严格正且一致的极限。二阶式

$$
C_n''/C_n'=\lambda''/\lambda'+\sum_{j<n}
[g''(\lambda_j)/g'(\lambda_j)]\lambda_j'
$$

的尾被 $\lambda_j'\le m^j\max\lambda'$ 给出的超几何衰减支配，也一致收敛。由于 $C_n$ 本身一致收敛，连续微积分基本定理将两个导数极限与 $C',C''$ 对应。因 $\lambda''>0$、全部级数项非负且 $C'>0$，所以 $C''>0$。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

由缩放，$C'(\mu v)=rC'(v)$，$r=m/\mu>1$。再用严格凸性 $C''>0$，$C'$ 为严格递增且向两端取极限0和无穷，因此存在唯一 $v_w$ 使 $C'(v_w)=w$。函数 $vw-C(v)$ 严格凹，在 $v_w$ 达到唯一最大值。由 $C(0+)=0$ 和 $C'$ 严格递增，$C(v_w)=\int_0^{v_w}C'(u)du<v_ww$，故率函数正。

因为 $C''\ne0$，局部逆函数定理给 $v_w$ 连续可微。求导

$$
I_+'(w)=v_w+w v_w'-C'(v_w)v_w'=v_w>0.
$$

最后替换 $v=\mu u$，$v(rw)-C(v)=m(uw-C(u))$，取上确界得 $I_+(rw)=mI_+(w)$。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

$C_n'=m^{-n}\mu^n\lambda'(\mu^nv)=r^{-n}\mathbb E_{\mu^nv}^+W$，$C_n''=m^{-n}\mu^{2n}\lambda''(\mu^nv)$，故归一化变量均值为 $C_n'$、方差为 $m^{-n}C_n''$。均值趋 $C'(v)$，方差趋0，Chebyshev 给出任意固定窗口的概率趋一。

对 $x_n=r^nw$，任意 $v>0$ 由 Chernoff，

$$
-\log\mathbb P(W\ge x_n)/m^n\ge vw-C_n(v),
$$

取下极限和上确界得到 $I_+(w)$ 的下界。对反方向，选 $v>v_w$，其目标倾斜均值 $w'=C'(v)>w$，取 $\epsilon<w'-w$。事件 $A_n=\{|r^{-n}W-w'|\le\epsilon\}$ 位于上尾之内，倾斜概率趋一。逆倾斜取负指数权重在窗口上端点的下界，

$$
\mathbb P(W\ge x_n)\ge e^{m^n(C_n(v)-v(w'+\epsilon))}
\mathbb P_{\mu^nv}^+(A_n).
$$

负对数归一化上极限至多 $vw'+v\epsilon-C(v)$。依次令 $\epsilon\downarrow0,v\downarrow v_w$ 即得 $I_+(w)$，两边一致。因高尾的逆倾斜指数为负，窗口中 $W$ 越大权重越小，所以此处采用区间上界 $w'+\epsilon$。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

在 $N=2,4$ 各半的情况下，$\mu=(2+4)/2=3$。小尾指数和乘法周期缩放为

$$
\alpha=\frac{\log2}{\log(3/2)},\qquad q=\frac23.
$$

大尾指数和周期缩放为

$$
\beta=\frac{\log4}{\log(4/3)},\qquad r=\frac43.
$$

对应周期函数分别满足 $L_-(2x/3)=L_-(x)$、$L_+(4x/3)=L_+(x)$。如果将最小后代数改为1且仍保持某个更大的可能后代数，最大后代归一化只依赖有限最大值、非确定性及 $1<\mu<m$，故同一右尾证明继续成立（若仍取最大4且各半，新的均值是 $5/2$）。

但近零的 Böttcher 归一化使用 $k\ge2$，关键是 $k^{-n}$ 的几何差和可求、$\psi_j\ge k^j\psi(v)$ 给导数修正的超几何小量、倾斜方差含 $k^{-n}$ 并趋零。改成 $k=1$ 后这些核心条件均不再成立，最低幂迭代应使用前几章的 Schröder 理论，而不能将本章左尾伸缩指数机械代入。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

换元 $\xi=\lambda\zeta$ 得 $\|f_\lambda\|_2=\|f\|_2$ 和
$$
E_df_\lambda(x,t)=\lambda^{d/2}\int e^{i(\lambda x\cdot\zeta+\lambda^2t|\zeta|^2)}f(\zeta)\,d\zeta .
$$
再换 $(x,t)=(X/\lambda,T/\lambda^2)$，时空 Jacobian 为 $\lambda^{-(d+2)}$，故范数尺度为 $\lambda^{d/2-(d+2)/q}$（$q=\infty$ 同样取指数 $1/q=0$）。若全时空有界估计成立，选非零 Schwartz 输入满足 $Ef$ 非零，范数有限且正。右侧的输入范数不变，因此指数为正时令 $\lambda\to\infty$、为负时令 $\lambda\to0$ 都产生矛盾。只能 $q=2(d+2)/d$。这个推导不证明该指数上的实际有界性。

</div>
<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

对第 $m$ 次卷积（$m\ge2$）取正交坐标第一组 $y=m^{-1/2}\sum\xi_j$，其余为 $z\in\mathbb R^{d(m-1)}$。令 $k=d(m-1)$、$s=\sqrt m\,y$，由正交性 $d\xi_1\cdots d\xi_m=m^{-d/2}ds\,dz$，且能量为 $|s|^2/m+|z|^2$。极坐标给 $dz=r^{k-1}dr\,d\omega$；固定 $s$ 换 $\tau=|s|^2/m+r^2$，有 $r^{k-1}dr=\tfrac12(\tau-|s|^2/m)^{(k-2)/2}d\tau$。对测试函数积分即得到
$$
\frac{|\mathbb S^{k-1}|}{2m^{d/2}}(\tau-|s|^2/m)^{(k-2)/2}1_{\{\tau>|s|^2/m\}}.
$$
边界的原像为 $z=0$，是零测集，没有边界质量。两种特殊参数使 $k=2$，$|\mathbb S^1|=2\pi$，常数分别为 $\pi/\sqrt3$ 与 $\pi/2$。

</div>
<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

在 $k=2$ 时纤维测度 $\tfrac1{2m^{d/2}}d\omega$ 的总质量为 $c=\pi/m^{d/2}$。将 $\prod f(\xi_j)$ 与常数 $1$ 作 Cauchy–Schwarz，得密度平方至多为 $c$ 乘以 $\prod |f(\xi_j)|^2$ 的纤维积分。对此积分在 $s,\tau$ 上加和，恢复原频率空间积分 $\|f\|_2^{2m}$，故加权密度属于 $L^2$。Schwartz 输入的扩展幂 $(Ef)^m$ 为相应密度之逆变换，按本章约定其平方范数为 $(2\pi)^{d+1}$ 倍密度平方范数。代入 $d=1,m=3$ 得 $4\pi^3/\sqrt3$；代入 $d=2,m=2$ 得 $4\pi^4$。由线性界，Schwartz 逼近的延拓在目标 $L^{2m}$ 中 Cauchy，因此定义唯一有界 $L^2$ 延拓。

</div>
<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

设 $f=C e^{-a|\xi|^2+b\cdot\xi}$、$\operatorname{Re}a>0$，则它 Schwartz 且非零。在固定 $s,\tau$ 的纤维上
$$
\prod_{j=1}^m f(\xi_j)=C^m e^{-a\sum|\xi_j|^2+b\cdot\sum\xi_j}=C^m e^{-a\tau+b\cdot s}.
$$
所以函数在纤维内为常数，和 $1$ 之间 Cauchy–Schwarz 等号成立；积分和 Plancherel 都是等式，故达到前述上界。非零取等即说明常数不能再减小。要分类全部取等者，则还须从几乎处处的纤维常值条件反推出 $f$ 必有某种形式，尚未证明这种反推。

</div>
<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

对 $u=(2\pi)^{-d/2}E_df$，$d=1$ 时范数六次方额外乘 $(2\pi)^{-3}$，常数为 $1/(2\sqrt3)$；$d=2$ 时范数四次方额外乘 $(2\pi)^{-4}$，常数为 $1/4$。单位化 Fourier 反演意味着 $\|u_0\|_2=\|f\|_2$。对二维情形和有限测度的 $B\subset\mathbb R^3$，Cauchy–Schwarz 给 $\int_B |u|^2\le |B|^{1/2}(\int |u|^4)^{1/2}\le \tfrac12 |B|^{1/2}\|u_0\|_2^2$。固定时刻 $t$，单位化空间 Fourier 变换等于 $e^{it|\xi|^2}f(\xi)$，其模为 $|f|$，由 Plancherel 确知能量恒为 $\|u_0\|_2^2$。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

由 $s=\xi+\eta$、$2\tau-s^2=(\eta-\xi)^2$，在 $\tau>s^2/2$ 时两逆分别是 $(a,b),(b,a)$，其中 $a=(s-\sqrt{2\tau-s^2})/2$、$b=(s+\sqrt{2\tau-s^2})/2$。导数矩阵第一行为 $(1,1)$，第二行为 $(2\xi,2\eta)$，故行列式 $2(\eta-\xi)$。两半平面可分别光滑换元，推前密度把两逆的贡献相加，得到 $(f(a)g(b)+f(b)g(a))/(2(b-a))$。对角线是零测集，与 $\tau=s^2/2$ 对应，因而没有剩余的边界测度。

</div>
<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

若 $I$ 在 $J$ 左侧且间隔 $\delta>0$，只有 $f(a)g(b)$ 这项非零，密度平方合并 Jacobian 给
$$
\int |M|^2=\int_{I\times J}\frac{|f(\xi)|^2|g(\eta)|^2}{2(\eta-\xi)}\,d\xi\,d\eta.
$$
因为 $\eta-\xi\ge\delta$，右侧有限；Plancherel 乘 $(2\pi)^2$ 即得恒等式及 $\|EfEg\|_2\le\sqrt2\pi\delta^{-1/2}\|f\|_2\|g\|_2$。若距离不超过 $C\delta$，反向界也成立，平方常数为 $2\pi^2/(C\delta)$。取 $I=[-\epsilon,0]$、$J=[\delta,\delta+\epsilon]$、单位 $L^2$ 范数函数，平方范数夹在 $2\pi^2/(\delta+2\epsilon)$ 与 $2\pi^2/\delta$ 之间；令 $\epsilon\downarrow0$，知统一距离系数不能下降。

</div>
<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

在有序逆 $a<b$ 中，令 $r=b-a$，则 $w^2=r/\sqrt2$，$ds\,d\tau=2r\,da\,db$。平方卷积密度的分母是 $4r^2$，故三项乘积为 $1/(2\sqrt2)$ 倍 $|f(a)g(b)+f(b)g(a)|^2 da\,db$。积分对称，可用全平面积分的一半；展开全平面平方得到两项 $\|f\|_2^2\|g\|_2^2$ 和交叉项
$$
2\operatorname{Re}\int f(a)\overline{g(a)}g(b)\overline{f(b)}\,da\,db=2|\langle f,g\rangle|^2 .
$$
因此平方密度积分为 $(\|f\|_2^2\|g\|_2^2+|\langle f,g\rangle|^2)/(2\sqrt2)$。乘以 $(2\pi)^2$ 得 $\sqrt2\pi^2$ 倍括号内容。交换两频率造成相干，不能把两个密度项的平方分别积分后直接相加。

</div>
<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

取 $f=1_{[0,1]}$，密度为 $1/(b-a)$ 当 $0<a<b<1$。其平方积分为 $2\int_{0<a<b<1}(b-a)^{-1}da\,db$。限制到 $1/4<a<1/2$，$b=a+r$、$0<r<1/4$，得下界 $\tfrac12\int_0^{1/4}dr/r=+\infty$。若 $(Ef)^2\in L^2$，由 Plancherel 及分布 Fourier 变换的唯一性，密度必须属于 $L^2$，矛盾。对于任意非零连续 Schwartz $f$，选区间 $[c,c+\ell]$ 使 $|f|\ge k>0$，在 $c+\ell/4<a<c+\ell/2$、$0<b-a<\ell/4$ 上平方密度积分至少为 $2k^4\int da\int dr/r$，同样发散。

</div>
<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

加权恒等式及 Cauchy–Schwarz 给双线性映射 $B(f,g)=\mathcal D(Ef\,Eg)$ 满足 $\|B(f,g)\|_2^2\le 2\sqrt2\pi^2\|f\|_2^2\|g\|_2^2$。若 Schwartz 序列分别在 $L^2$ 收敛到 $f,g$，则 $B(f_n,g_n)-B(f_m,g_m)=B(f_n-f_m,g_n)+B(f_m,g_n-g_m)$；有界性和 Cauchy 性推出目标空间收敛。独立于逼近列（对两组序列用同一差估计），得到唯一连续双线性延拓，精确式右边连续故保留。当 $\langle f,g\rangle=0$，平方系数为 $\sqrt2\pi^2$；当 $f=g$，则为 $2\sqrt2\pi^2$。抛物缩放使乘积函数变为 $\lambda(EfEg)(\lambda x,\lambda^2 t)$，其 Fourier 密度为 $\lambda^{-2}M(s/\lambda,\tau/\lambda^2)$；权重乘 $\lambda^{1/2}$，平方积分加上 Jacobian $\lambda^3$，净因子 $\lambda^{-4+1+3}=1$。故加权范数恰不变，与右侧输入 $L^2$ 范数和内积不变相符。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

乘子模恒为 $1$，Plancherel 给等距性。乘子相乘使 $U(t)U(s)=U(t+s)$，且 $U(-t)U(t)=I$，因此每个均是酉算子，伴随等于逆。对 $L^2$ 初值
$$
\|U(t)f-f\|_2^2=\int|e^{it|\xi|^2}-1|^2|\widehat f_{\rm un}(\xi)|^2d\xi
$$
由 $4|\widehat f_{\rm un}|^2$ 支配、点态趋零，得零时刻强连续；借群性质推出任意时刻强连续。对 Schwartz $f$，Fourier 端可逐时微分，$i\,d(e^{it|\xi|^2})/dt=-|\xi|^2 e^{it|\xi|^2}$，恰是 Laplace 乘子，故 $i\partial_tU(t)f=\Delta U(t)f$，初值为 $f$。

</div>
<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

当 $a>0$ 实数时，一维 Gaussian Fourier 变换为 $\int e^{-a\xi^2+ix\xi}d\xi=\sqrt{\pi/a}\,e^{-x^2/(4a)}$；作 $d$ 维乘积，再乘 $(2\pi)^{-d}$ 得 $(4\pi a)^{-d/2}e^{-|x|^2/(4a)}$。当 $\operatorname{Re}a>0$ 时，任意参数紧集上各参数导数由多项式乘 $e^{-c|\xi|^2}$ 控制，积分全纯；右侧以右半平面对数定义也全纯，在实正轴相等，故恒等定理给全域相等。将单位化 Fourier 正逆变换各自的 $(2\pi)^{-d/2}$ 代入乘子表示，交换积分后核恰为 $(2\pi)^{-d}\int e^{-a|\xi|^2+ix\cdot\xi}$，卷积无需再乘常量。

</div>
<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

当 $t\ne0$，在 $a=\epsilon-it$ 时 $|K_a(x)|=(4\pi|a|)^{-d/2}e^{-\epsilon|x|^2/(4|a|^2)}\le(4\pi|t|)^{-d/2}$，故对 $f\in\mathcal S$，卷积由常数乘 $|f|$ 支配可取极限。Fourier 端由 $|\widehat f_{\rm un}|$ 支配亦可取极限，两者相等，得到核 $K_t(x)=(4\pi(-it))^{-d/2}e^{-i|x|^2/(4t)}$。核模恒为 $(4\pi |t|)^{-d/2}$，故卷积 $L^\infty$ 范数不超过此常数乘 $L^1$ 范数。令非负光滑紧支撑 $\psi$ 满足 $\int\psi=1$，取 $f(y)=e^{i|y|^2/(4t)}\psi(y)$，则 $\|f\|_1=1$ 且 $K_t*f(0)=(4\pi(-it))^{-d/2}$。卷积连续，所以本质上确界至少为该模，证明算子范数精确。

</div>
<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

端点指数为 $p_0=1,q_0=\infty$ 及 $p_1=2,q_1=2$，范数界分别为 $M_0=(4\pi|t|)^{-d/2},M_1=1$。取插值参数 $\vartheta=2/r$，则输出倒数 $(1-\vartheta)/\infty+\vartheta/2=1/r$，输入倒数 $(1-\vartheta)/1+\vartheta/2=1-1/r=1/r'$。Riesz–Thorin 界为 $M_0^{1-\vartheta}M_1^\vartheta=(4\pi|t|)^{-d(1/2-1/r)}$，恰得所需色散式。$r=2,\infty$ 为端点，对于其他 $r$ 这里只得插值上界，不能断言常数已锐。

</div>
<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

从 $f_\lambda(x)=\lambda^{d/2}f(\lambda x)$ 的 Fourier 缩放 $\widehat f_{\lambda,{\rm un}}(\xi)=\lambda^{-d/2}\widehat f_{\rm un}(\xi/\lambda)$ 出发，换 $\xi=\lambda\eta$ 得 $U(t)f_\lambda(x)=\lambda^{d/2}(U(\lambda^2t)f)(\lambda x)$。先空间换元给 $\lambda^{d/2-d/r}$，再时间换元给 $\lambda^{-2/q}$。因此若对所有 $f$ 有统一 $L^2$ 到 $L^qL^r$ 界，选非零 Schwartz 输入使目标范数正且有限，缩放保持 $L^2$，令 $\lambda$ 趋零与无穷表明 $d/2-d/r-2/q=0$。然而这是由假定有界性导出的必要条件，并未从条件反推有界性；需另外控制全时空轨道，例如下一章的 $TT^*$ 证明。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

容许条件给 $\gamma=d(1/2-1/r)=2/q$，非端点 $q>2$ 保证 $0<\gamma<1$。令 $\alpha=1-\gamma$、$a=q'=q/(q-1)$，则 $1/a=1-1/q>\alpha=1-2/q$ 且 $a>1$，即 $1<a<1/\alpha$。输出指数 $1/b=1/a-\alpha=1/q$，所以 $b=q$。HLS 作用于时间核 $|t|^{\alpha-1}=|t|^{-\gamma}$。当 $q=2$ 时 $\gamma=1$、$\alpha=0$，时间核 $|t|^{-1}$ 不局部可积；这里的 HLS 定理只在 $0<\alpha<1$ 成立，故本证明不能覆盖端点。

</div>
<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

若 $F$ 光滑紧时间支撑、取 Schwartz 空间值，则 $\int\|U(-s)F(s)\|_2 ds=\int\|F(s)\|_2 ds<\infty$，所以 $T^*F$ 为良好 $L^2$ Bochner 积分。由 $U(t)$ 在 $L^2$ 有界且群性质，$TT^*F(t)=\int U(t-s)F(s)ds$，在 $L^2$ 成立。由于 $|t-s|^{-\gamma}$ 局部可积并且 $\|F(s)\|_{r'}$ 在紧时间支撑内有界，色散界保证对每个 $t$ 相同积分在 $L^r$ 中存在；用紧支撑光滑空间测试配对识别两个积分。因此 Minkowski 给
$$
\|TT^*F(t)\|_r\le (4\pi)^{-\gamma}\int |t-s|^{-\gamma}\|F(s)\|_{r'}ds.
$$
上一题 HLS 参数推得其 $L_t^q$ 范数至多 $C_{\mathrm D}\|\|F(s)\|_{r'}\|_{L^{q'}_s}$，即 $C_{\mathrm D}\|F\|_{L^{q'}L^{r'}}$。

</div>
<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

由 $T^*$ 的定义与酉性，$\|T^*F\|_2^2=\int\langle U(t)T^*F,F(t)\rangle dt$。使用两层 Hölder 以及上一题得 $\|T^*F\|_2^2\le\|TT^*F\|_{L^qL^r}\|F\|_{L^{q'}L^{r'}}\le C_{\mathrm D}\|F\|_{L^{q'}L^{r'}}^2$。因此 $\left|\int\langle U(t)f,F(t)\rangle dt\right|=|\langle f,T^*F\rangle|\le C_{\mathrm D}^{1/2}\|f\|_2\|F\|_{L^{q'}L^{r'}}$。测试函数在该空间稠密，故此配对延拓为有界线性（或按内积约定为共轭线性）泛函；混合 $L^qL^r$ 对偶表示给出一个对应函数，其混合范数不超过常数。它在所有测试函数配对上与酉传播一致，所以是同一分布并几乎处处相同。整个流程只预先构造了 $L^2$ 中的传播及测试函数的伴随，没有预设所求混合范数有限。

</div>
<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

对测试函数，色散和 Minkowski 得 $\|\mathcal D F(t)\|_r\le (4\pi)^{-\gamma}\int_{s<t}|t-s|^{-\gamma}\|F(s)\|_{r'}ds$。因为右侧非负，不超过全时间卷积，HLS 给 $\|\mathcal D F\|_{L^qL^r}\le C_{\mathrm D}\|F\|_{L^{q'}L^{r'}}$。又 $\mathcal D F(t)=U(t)T^*(1_{\{s<t\}}F)$，由有界 $T^*$ 和酉性得 $\sup_t\|\mathcal DF(t)\|_2\le C_{\mathrm D}^{1/2}\|F\|_{L^{q'}L^{r'}}$。测试函数的逼近保证两种定义延拓且相容。对于一般输入及 $t_n\to t$，截断源的差范数是区间 $(\min(t_n,t),\max(t_n,t))$ 上 $\|F(s)\|_{r'}^{q'}$ 积分的 $1/q'$ 次方，趋零。因此 $T^*$ 作用在这些截断源所得 $L^2$ 向量连续；再用 $U(t)$ 的酉性及强连续性，即得 $\mathcal DF\in C_tL^2_x$。

</div>
<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

令 $u=U(t)u_0-i\int_0^t U(t-s)F(s)ds$，对光滑输入求导，使用 $i\partial_t U=\Delta U$，得到 $i\partial_t u=\Delta U(t)u_0-i\int_0^t\Delta U(t-s)F(s)ds+F(t)=\Delta u+F(t)$，且 $u(0)=u_0$。将 $F$ 以零扩展到实轴，三角不等式、齐次与迟后估计给
$$
\|u\|_{L^q([0,T];L^r)}\le C_{\mathrm D}^{1/2}\|u_0\|_2+C_{\mathrm D}\|F\|_{L^{q'}([0,T];L^{r'})}.
$$
同理由酉估计和能量迟后估计给 $\sup_{[0,T]}\|u(t)\|_2\le\|u_0\|_2+C_{\mathrm D}^{1/2}\|F\|_{L^{q'}L^{r'}}$，其中源范数均在 $[0,T]$。对于一般输入可用逼近定义温和解并保持估计。当 $d=3,r=3$，容许关系 $2/q+1=3/2$ 给 $q=4$，$\gamma=1/2,\alpha=1/2$，HLS 指数 $a=q'=4/3,b=4$，满足 $1/b=1/a-\alpha$。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

固定时间 $t$，空间 Fourier 系数是 $a_ne^{in^2t}$，模为 $|a_n|$，因此 Parseval 得 $\|U_a(\cdot,t)\|_2^2=\sum|a_n|^2$。若一整数对满足 $n+m=s,n^2+m^2=E$，则 $nm=(s^2-E)/2$。所以无序对必须是唯一二次多项式 $z^2-sz+(s^2-E)/2$ 的两个根；若根相异，有序对只有两种交换次序，若根相同只一种。若根并非整数或不符合支撑，则可能没有任何贡献。

</div>
<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

在时空 Fourier 系数中，无序相异对 $n<m$ 贡献 $a_nb_m+a_mb_n$，相同对贡献 $a_nb_n$。由 Parseval，
$$
\|U_aU_b\|_2^2=\sum_{n<m}|a_nb_m+a_mb_n|^2+\sum_n|a_nb_n|^2.
$$
展开平方，两纯平方及对角项合计为 $\sum_{n,m}|a_n|^2|b_m|^2=\|a\|_2^2\|b\|_2^2$。交叉项为 $2\operatorname{Re}\sum_{n<m}a_n\bar b_n\bar a_m b_m=|\sum_n a_n\bar b_n|^2-\sum_n|a_nb_n|^2$，即所需。无限序列先由 $b=a$ 的四阶上界延拓至 $L^4$，再用 Hölder 使两截断乘积在 $L^2$ 收敛；右侧各项亦因 $\ell^2$ 及 $\ell^\infty$ 控制而收敛，故精确公式延续。

</div>
<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

取 $b=a$，精确式成为 $\|U_a\|_4^4=2\|a\|_2^4-\sum|a_n|^4$，故范数系数上界 $2^{1/4}$。当 $M$ 个非零系数各模 $M^{-1/2}$ 时，$\|a\|_2=1$、四阶范数四次方 $2-1/M$，趋于 $2$，所以常数最佳。任意非零序列都有一项 $|a_n|^4>0$，故不存在非零取等者。若支撑至多 $M$，Cauchy–Schwarz 给 $(\sum|a_n|^2)^2\le M\sum|a_n|^4$，所以 $\|U_a\|_4^4\le(2-1/M)\|a\|_2^4$。恰 $M$ 个等模非零系数达到，因而这个有限支撑常数锐且可取等。

</div>
<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

支撑不交意味着每个 $a_n\overline b_n$ 与 $a_nb_n$ 皆为零，故双线性精确式只剩 $\|a\|_2^2\|b\|_2^2$，开根得结论。它不依赖支撑的离散距离。对任何非零 $a$，$\|U_a\|_4^4\ge\|a\|_2^4>0$（由精确式或单位测度上的 Jensen）。在实时间轴上每一个长度 $2\pi$ 的周期内未归一化时空四阶积分相同且正，因此无穷多个周期的总积分发散。这说明整周期正交估计不是全时间轴的色散估计。

</div>
<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

频带 $|n|\le N$ 上，Cauchy–Schwarz 给 $\|U_a\|_\infty\le\sqrt{2N+1}\|a\|_2$，故 $\|U_a\|_6^6\le\|U_a\|_\infty^2\|U_a\|_4^4\le2(2N+1)\|a\|_2^6$。另一方面 $U_a^3$ 每个 Fourier 系数是相应三元共振类的乘积项之和，按类用 Cauchy–Schwarz，平方不超过该类大小乘每个乘积模平方之和。再对 $(s,E)$ 求和，由 Parseval 和每个三元组恰属于一类得 $\|U_a\|_6^6\le (\sup r_N(s,E))\|a\|_2^6$。$(0,4,5)$ 与 $(1,2,6)$ 的和各为 $9$、平方和各为 $41$，但显然不是排列关系（$N\ge6$），故三元共振不能照搬二元唯一无序对的分类。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

展开 $3(n_1^2+n_2^2+n_3^2)-(n_1+n_2+n_3)^2=\sum_{i<j}(n_i-n_j)^2$。令 $u=n_1-n_3,v=n_2-n_3$，右边为 $(u-v)^2+u^2+v^2=2(u^2-uv+v^2)$，故 $H=(3E-s^2)/2=\mathcal N(u+v\omega)$。给定 $s,u,v$，$n_3=(s-u-v)/3,n_1=n_3+u,n_2=n_3+v$，要求 $s-u-v\equiv0\pmod3$ 且三者位于频带；所以共振到范数表示是单射。$H=0$ 由正定平方分解知 $u=v=0$，最多一个三元组。$H\le3E/2\le9N^2/2$，故范数表示范围受 $N^2$ 控制。

</div>
<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

$\mathcal N(z)=z\bar z$，故 $\mathcal N(zw)=\mathcal N(z)\mathcal N(w)$，且 $\mathcal N(u+v\omega)=u^2-uv+v^2$ 为非负整数。单位必须范数一，反之范数一者逆为共轭。此方程由 $(u-v/2)^2+3v^2/4=1$ 只允许 $v=0,\pm1$；逐个可得 $(u,v)=(\pm1,0),(0,1),(1,1),(0,-1),(-1,-1)$，恰六个单位。对 $a/b=x+y\omega$，把 $x,y$ 各舍入整数 $u,v$，$(x-u)^2-(x-u)(y-v)+(y-v)^2\le3/4$，因此余数 $r=a-b(u+v\omega)$ 的范数严格小于除数。Euclidean 算法有限并给 Bezout 组合。非单位元素按范数归纳分解为不可约元；若不可约元 $\pi$ 整除 $ab$ 而不整除 $a$，则 Bezout 等式 $s\pi+ta=1$ 乘 $b$ 说明 $\pi\mid b$，所以不可约等于素元，消去相伴因子即可证明唯一性（差单位与排列）。

</div>
<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

$\mathcal N(z)=H$ 蕴含 $z\bar z=H$，故 $z$ 为 $H$ 的环约数。普通素数 $p$ 的环范数 $p^2$，其每个环不可约因子的范数只能是大于一且整除 $p^2$ 的整数，即 $p$ 或 $p^2$；因子数最多二（计重）。于 $p^e$ 中最多两个不同环素因子，各指数最多 $2e$；不同普通素数对应的素因子不相伴，因为范数不同。故环约数数目（包括单位）至多 $6\prod_p(2e_p+1)^2\le6\prod_p(e_p+1)^4=6\tau(H)^4$，这控制表示数。对任意 $\eta>0$，选 $P$ 使大素数 $p\ge P$ 满足 $p^\eta\ge2$，则 $e+1\le2^e\le p^{\eta e}$。有限小素数各自的 $(e+1)p^{-\eta e}$ 上确界有限，乘这些常数得 $\tau(H)\le C_\eta H^\eta$。将指数换为 $\eta/4$ 即 $R(H)\le C'_\eta H^\eta$。

</div>
<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

由首题，若 $H=0$ 共振类至多一项；否则 $r_N(s,E)\le R(H)\le C_\eta H^\eta\le C'_\eta N^{2\eta}$，故对所有共振类有统一上界 $C''_\eta N^{2\eta}$。第98章 Parseval 和逐类 Cauchy–Schwarz 公式给 $\|U_a\|_6^6\le(\sup r_N)\|a\|_2^6$，取六次根得 $\|U_a\|_6\le(C''_\eta)^{1/6}N^{\eta/3}\|a\|_2$。令 $\eta=3\epsilon$ 即所求。约数估计中小素数范围及有限常数随 $\eta$ 改变，在 $\eta\downarrow0$ 时无统一控制；因此不能直接将 $\epsilon=0$ 代入得到统一常数，也未由此证明最佳损失。

</div>
<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

令 $n=n_0+k$、$b_k=a_{n_0+k}$，则 $nx+n^2t=n_0x+n_0^2t+k(x+2n_0t)+k^2t$，故 $U_a=e^{i(n_0x+n_0^2t)}U_b(x+2n_0t,t)$。整数中心保证这是环面上良定义的剪切，固定时间空间平移保测，因子模一，所以所有 $L^p$ 范数保持。若 $4\le p\le6$，选择 $\theta$ 满足 $1/p=(1-\theta)/4+\theta/6$，Hölder 插值给 $\|U_a\|_p\le\|U_a\|_4^{1-\theta}\|U_a\|_6^\theta$，代入相应界即所述。若 $p\ge6$，使用 $\|U_a\|_p^p\le\|U_a\|_\infty^{p-6}\|U_a\|_6^6$，以及 $\|U_a\|_\infty\le(2N+1)^{1/2}\|a\|_2$ 和 $L^6$ 的 $N^\epsilon$ 界。取 $p$ 次根，幂指数为 $(p-6)/(2p)+6\epsilon/p\le1/2-3/p+\epsilon$，常数吸收 $2N+1\le3N$，得所述界。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

立方恒等式给 $n^3+m^3=(n+m)^3-3nm(n+m)$。若 $s\ne0$，则 $nm=(s^3-E)/(3s)$，故 $n,m$ 为 $z^2-sz+(s^3-E)/(3s)=0$ 的两根，无序对唯一。当 $s=0$，自动 $m=-n$，于是 $E=n^3+(-n)^3=0$，所有反号对都属于同一 $(0,0)$ 纤维。没有其它重复无序对纤维，因为 $s\ne0$ 已证明唯一。

</div>
<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

乘积的时空 Fourier 系数为 $C_{s,E}=\sum_{n+m=s,n^3+m^3=E}a_nb_m$，Parseval 得 $\|V_aV_b\|_2^2=\sum|C_{s,E}|^2$。若只按无序对归类，对 $n\ne m$ 有 $|a_n b_m+a_m b_n|^2$，对 $n=m$ 有 $|a_n b_n|^2$。展开求和即
$$
D=\|a\|_2^2\|b\|_2^2+|\langle a,b\rangle|^2-\sum|a_nb_n|^2 .
$$
前题保证所有 $s\ne0$ 纤维恰是这些无序对，故只需从 $D$ 中减去零和对的单独贡献 $D_0=|a_0b_0|^2+\sum_{n>0}|a_nb_{-n}+a_{-n}b_n|^2$，并加上实际合并贡献 $C_0=|\sum a_n b_{-n}|^2$。故 $\|V_aV_b\|_2^2=D-D_0+C_0$。由 $D_0\ge0$ 及 Cauchy–Schwarz 分别控制 $|\langle a,b\rangle|^2,C_0\le\|a\|_2^2\|b\|_2^2$，得到平方范数不超过 $3\|a\|_2^2\|b\|_2^2$，开方即所求。

</div>
<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

令 $b=a$，则 $D=2\|a\|_2^4-\sum|a_n|^4$，$D_0=|a_0|^4+4\sum_{n>0}|a_n a_{-n}|^2=2\sum|a_n a_{-n}|^2-|a_0|^4$，$C_0=|\sum a_na_{-n}|^2$。代入即得单波第四矩精确式。令 $a_n=(2N)^{-1/2}$ 于 $1\le |n|\le N$，其余零，范数一，四次和及乘积平方和均为 $1/(2N)$，反号积和为一，$a_0=0$。所以第四矩恰等 $2-1/(2N)-1/N+1=3-3/(2N)$。令 $N\to\infty$，结合上界三，得线性范数锐 $3^{1/4}$；用同样两个输入，双线性范数锐 $\sqrt3$。

</div>
<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

若仅支持 $n>0$，则 $a_0=0$ 且 $a_n a_{-n}=0$ 对所有 $n$，精确第四矩变为 $2\|a\|_2^4-\sum|a_n|^4\le2\|a\|_2^4$。取 $a_n=N^{-1/2}$ 当 $1\le n\le N$，范数一，第四矩 $2-1/N$ 趋二，故锐常数 $2^{1/4}$。一般双边非零序列的 $\sum|a_n|^4>0$，且 $D_0\ge0$、$C_0\le\|a\|_2^4$，所以第四矩至多 $3\|a\|_2^4-\sum|a_n|^4<3\|a\|_2^4$。因此非零序列不能达到 $3^{1/4}$ 等号（一般平方可积序列的恒等式延拓见下一题）。

</div>
<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

有限截断 $a^{(N)}$ 在 $\ell^2$ 中趋于 $a$。由已证四范数界作用于截断差，$V_{a^{(N)}}$ 在 $L^4$ 中 Cauchy，得到极限；在归一概率空间上 $L^4$ 收敛蕴含 $L^2$ 收敛，故它和通常 Fourier 的 $L^2$ 极限相同。对于 $b$ 类似，由 Hölder 得两有限波乘积在 $L^2$ 收敛到极限乘积。恒等式的 $D$ 中内积和范数连续，逐项积的 $\ell^2$ 连续性来自 $\ell^2\subset\ell^\infty$；$D_0$ 由同一连续性加反号序列等距映射得到，$C_0$ 中相应和则由 Cauchy–Schwarz 连续。因此恒等式传极限，上界与锐性保留。全文只使用范数极限，没有要求逐点收敛。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

令 $n=n_1+n_2$，则相位差 $\Omega=n_1^3+n_2^3-n^3=-3nn_1n_2$。对 $n=0$，空间导数乘因子 $in=0$，所以输出恒零。对于 $n\ne0$，输入均值零保证 $n_1n_2\ne0$，从而 $\Omega\ne0$，时间积分 $\int_0^t e^{i\Omega r}dr=(e^{i\Omega t}-1)/(i\Omega)$。与 $in e^{in^3t}$ 相乘，使 $n/\Omega=-1/(3n_1n_2)$，于是
$$
\widehat W_t(n)=\sum_{n_1+n_2=n}\frac{a_{n_1}b_{n_2}}{3n_1n_2}
(e^{in^3t}-e^{i(n_1^3+n_2^3)t})
$$
求和仅包含非零输入频率。此式准确区分零输出与零输入共振。

</div>
<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

设 $A_n=|a_n|,B_n=|b_n|$，$A_n'=A_n/|n|,B_n'=B_n/|n|$（零频取零）。由 $|n_1+n_2|\le|n_1|+|n_2|$，
$$
|n||\mathcal B(a,b)_n|\le (A'*B+A*B')_n/3.
$$
Young 不等式 $\|u*v\|_2\le\|u\|_1\|v\|_2$ 是将卷积作为平移序列加权求和后用 $\ell^2$ 三角不等式。Cauchy–Schwarz 给 $\|A'\|_1\le(\sum_{n\ne0}n^{-2})^{1/2}\|a\|_2=\pi\|a\|_2/\sqrt3$；$B'$ 同理。代入得 $\|\mathcal B(a,b)\|_{\dot H^1}\le 2\pi\|a\|_2\|b\|_2/(3\sqrt3)$。输出零均值故普通 $H^1$ 范数不超过齐次范数的 $\sqrt2$ 倍。

</div>
<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

精确式写 $W_t=S(t)\mathcal B(a,b)-\mathcal B(S(t)a,S(t)b)$，而 $S(t)$ 保持 $\ell^2$ 与 $\dot H^1$ 范数，故两项各不超过 $2\pi\|a\|_2\|b\|_2/(3\sqrt3)$，相加给统一界。取 $a_N=1,b_1=1$，其它系数零，则唯一输出频率 $N+1$，$\Omega=-3N(N+1)$。在 $t_N=\pi/(3N(N+1))$ 时相位差使两指数之差模二，故 Fourier 系数模 $2/(3N)$。因此对任意 $\epsilon>0$，$\|W_{t_N}\|_{\dot H^{1+\epsilon}}=2(N+1)^{1+\epsilon}/(3N)\to\infty$，而输入范数始终一。由于 $t_N\to0$，任意固定正时间窗上的统一更高阶界也失败。

</div>
<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

取 $a_0=1,b_N=1$（其余均零），则输出频率 $n=N$，$\Omega=0$。直接在时间积分中使用 $\int_0^t1\,dr=t$，得到 $\widehat W_t(N)=iNte^{iN^3t}$ 且无其他输出。于是 $\|W_t\|_2=N|t|$，任意固定非零 $t$ 下都无关于 $N$ 的统一界，两个输入 $\ell^2$ 范数仍是一。这说明零输入共振绕开了非零输入的倒频率公式；零输出共振则不同，它始终被空间导数消去。

</div>
<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

对零均值的 $\ell^2$ 输入截断，上一题的双线性界结合双线性差分展开，给截断正常形在 $\dot H^1$ 中 Cauchy；因输出零均值，亦在普通 $H^1$ 中 Cauchy。$S(t)$ 保持输入范数及输出范数，所以对两截断的 $W_t$ 的差有相同统一时间控制，得到连续时间的 $H^1$ 极限（有限截断连续且一致收敛），并保留正常形恒等式。对有限时间窗 $[0,T]$，两输入的线性波一致在 $L^2$ 中收敛；乘积一致在 $L^1$ 收敛，因为 Hölder 给
$$
\|uv-u'v'\|_1\le\|u-u'\|_2\|v\|_2+\|u'\|_2\|v-v'\|_2.
$$
对任意固定光滑空间测试 $\psi$，时间积分内将传播算子和空间导数移到测试上，所得测试的无穷范数在整个有限时间窗有界（例如用绝对 Fourier 系数求和，因光滑且传播只乘单位模因子）。于是截断乘积的一致 $L^1$ 收敛足以传递时间积分；其分布极限便是原二次 Duhamel 积分，而此前的 $H^1$ 极限在分布意义唯一，二者一致。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

直接展开 $(i+j+k)^3-i^3-j^3-k^3$，混合项为 $3(i^2j+i^2k+ij^2+j^2k+ik^2+jk^2)+6ijk$，恰为 $3(i+j)(j+k)(k+i)$。当 $(s,E)$ 固定，$P=(s^3-E)/3=(i+j)(j+k)(k+i)$ 固定。令 $u=i+j,\ v=j+k,\ w=k+i$，则 $i=s-v,j=s-w,k=s-u$，所以给定 $s$ 后这组因子编码唯一确定原三元组。由于各 $|i|,|j|,|k|\le N$，每个因子模至多 $2N$，故 $|P|\le8N^3$。

</div>
<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

设 $M=\prod p^{e_p}$。一个正因子三元组的每个素因子指数分配的方案数为 $\binom{e_p+2}{2}\le(e_p+1)^2$，故 $\tau_3(M)\le\tau(M)^2$。固定 $\eta>0$，足够大的素数 $p$ 满足 $p^\eta\ge2$，于是对于任意 $e\ge0$，$e+1\le2^e\le p^{\eta e}$；每个其余有限个素数有有限的 $C_{p,\eta}=\sup_{e\ge0}(e+1)p^{-\eta e}$（指数衰减支配线性增长）。乘积得到 $\tau(M)\le C_\eta M^\eta$。当 $P$ 非零，三个因子的符号（固定乘积符号）仅有四种，绝对值有 $\tau_3(|P|)$ 种。由单射得
$$
|\mathcal F_{s,E}|\le4\tau_3(|P|)\le4 C_\eta^2|P|^{2\eta}\le C_\eta'N^{6\eta}.
$$

</div>
<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

退化纤维 $P=0$ 恰为三事件 $i+j=0,j+k=0,k+i=0$ 的联合，固定 $s$ 时另一个频率即为 $s$，故每个事件的加权系数和均为 $a_s A$，$A=\sum_na_na_{-n}$。任意两事件的交集是三元组 $(s,-s,s)$ 的一个排列，贡献 $a_s^2a_{-s}$；若 $s=0$，三事件同时相交且唯一三元组 $(0,0,0)$，贡献 $a_0^3$，否则无三重交集。因此容斥给 $C_s=3a_s A-3a_s^2a_{-s}+1_{\{s=0\}}a_0^3$。对实际并集取绝对值后放大为三个事件的绝对贡献总和，得
$$
|C_s|\le3|a_s|\sum_n|a_n a_{-n}|\le3|a_s|\|a\|_2^2,
$$
平方对 $s$ 求和得 $\sum |C_s|^2\le9\|a\|_2^6$。这不需要控制退化纤维的基数。

</div>
<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

Parseval 给 $\|V_a\|_6^6=\sum_{s,E}|\sum_{\mathcal F_{s,E}}a_i a_j a_k|^2$。对 $P=0$ 部分直接用第三题的退化估计，最多 $9\|a\|_2^6$。对 $P\ne0$，每纤维内部 Cauchy–Schwarz 给平方贡献 $\le|\mathcal F_{s,E}|\sum_{\mathcal F_{s,E}}|a_i a_j a_k|^2$。利用第二题且纤维互不重叠，和不超过 $C_\epsilon N^{6\epsilon}\sum_{i,j,k}|a_i a_j a_k|^2=C_\epsilon N^{6\epsilon}\|a\|_2^6$。总和 $\le(9+C_\epsilon N^{6\epsilon})\|a\|_2^6$，$N\ge1$，取六次根并重命名常数得 $C_\epsilon' N^\epsilon\|a\|_2$。证明没有对 $\epsilon=0$ 是否可能作结论。

</div>
<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

若只有一个 $a_n=c\ne0$，$V_a=ce^{i(nx+n^3t)}$ 的模恒为 $|c|$，在归一概率测度下 $\|V_a\|_6=|c|=\|a\|_2$。因此统一上界不可能含任何趋零于大 $N$ 的因子。若三个输入支撑均在 $[-N,N]$，由 $1/2=1/6+1/6+1/6$ 的 Hölder 指数关系，
$$
\|V_aV_bV_c\|_2\le\|V_a\|_6\|V_b\|_6\|V_c\|_6
\le C_\epsilon^3 N^{3\epsilon}\|a\|_2\|b\|_2\|c\|_2.
$$
若希望三线性界的指数写为任意给定 $\delta>0$，逐个使用 $\epsilon=\delta/3$ 即可。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

时间 Fourier 反演给 $u_n(t)=(2\pi)^{-1/2}\int e^{it\tau}\widetilde u(n,\tau)d\tau$。置 $\tau=n^3+\sigma$ 与 $a_n(\sigma)=\widetilde u(n,n^3+\sigma)$ 并对 $n$ 求和，得到 $u(x,t)=(2\pi)^{-1/2}\int e^{it\sigma}V_{a(\sigma)}(x,t)d\sigma$。固定 $\sigma$ 时，$V_{a(\sigma)}$ 的时间周期 $2\pi$，因为 $n^3$ 为整数。任意长度不超过完整周期的时间区间，其对六次幂的积分不超过一个完整周期的积分（非负且周期）。$e^{it\sigma}$ 不改变模，所以相同的 $C_\epsilon N^\epsilon$ 线性估计适用于叠加中的每项完整或短窗范数。

</div>
<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

用上题的调制分解，Minkowski 得
$$
\|u\|_{L^6(J\times\mathbb T)}\le(2\pi)^{-1/2}\int\|V_{a(\sigma)}\|_{L^6(J\times\mathbb T)}d\sigma
\le (2\pi)^{-1/2}C_\epsilon N^\epsilon\int\|a(\sigma)\|_2d\sigma .
$$
当 $b>1/2$ 时 $\int(1+\sigma^2)^{-b}d\sigma<\infty$，由 Cauchy–Schwarz，
$$
\int\|a(\sigma)\|_2d\sigma
\le \big(\int\langle\sigma\rangle^{-2b}d\sigma\big)^{1/2}
\big(\sum_n\int\langle\sigma\rangle^{2b}|a_n(\sigma)|^2d\sigma\big)^{1/2}.
$$
后一因子按定义恰为 $X^{0,b}$ 范数。由此得到 $C_{\epsilon,b}N^\epsilon\|u\|_{X^{0,b}}$ 的上界，对任意 $|J|\le2\pi$ 均成立。

</div>
<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

取 $0<\epsilon<s$，频率按 $j=0$ 时 $|n|\le1$、$j\ge1$ 时 $2^{j-1}<|n|\le2^j$ 分解成 $u_j$。对各项用截断估计、三角不等式和 Cauchy–Schwarz，
$$
\|u\|_6\le C_{\epsilon,b}\sum_j2^{\epsilon j}\|u_j\|_{X^{0,b}}
\le C_{\epsilon,b}(\sum_j2^{-2(s-\epsilon)j})^{1/2}
(\sum_j2^{2sj}\|u_j\|_{X^{0,b}}^2)^{1/2}.
$$
几何级数因 $s-\epsilon>0$ 收敛；后一平方和因频带不交且 $\langle n\rangle^{2s}\asymp_s2^{2sj}$ 被常数倍 $\|u\|_{X^{s,b}}^2$ 控制。所以 $\|u\|_6\le C_{s,b}\|u\|_{X^{s,b}}$。测试类稠密，因该有界线性估计及 $L^6$ 完备性可唯一扩展。空间正则度 $s>0$ 在几何级数和中被使用，不能由此断言 $s=0$ 也成立。

</div>
<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

在调制分解中，对每个 $\sigma$ 固定 $t$，各空间 Fourier 系数为 $e^{it(n^3+\sigma)}a_n(\sigma)$，模不变，故由加权 $\ell^2$ 的 Minkowski 得
$$
\|u(\cdot,t)\|_{H^s}\le (2\pi)^{-1/2}\int(\sum_n\langle n\rangle^{2s}|a_n(\sigma)|^2)^{1/2}d\sigma
\le C_b\|u\|_{X^{s,b}}
$$
最后由 $b>1/2$ 的同一 Cauchy–Schwarz 积分。这一界独立于 $t$。测试函数时间连续；一般 $X^{s,b}$ 元素用测试近似，由此估计使时间轨道在全时间一致 Cauchy 于 $H^s$，完备性得到有界连续轨道且极限不依赖近似选择。所以是到 $C_b(\mathbb R;H^s)$ 的连续嵌入，未使用六范数的空间损失条件。

</div>
<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

只支持 $n=0$，令 $\widetilde u_N(0,\tau)=(1+\tau^2)^{-1/2}\chi(\tau/N)$，其中截断 $\chi$ 光滑、$0\le\chi\le1$、在 $[-1,1]$ 等于一、$[-2,2]$ 外零。记 $K_N=\int(1+\tau^2)^{-1/2}\chi(\tau/N)d\tau$，则 $K_N\ge\int_{-N}^N(1+\tau^2)^{-1/2}d\tau\to\infty$。$X^{s,1/2}$ 范数平方为 $\int (1+\tau^2)^{-1/2}\chi(\tau/N)^2d\tau\le K_N$，而时间零处空间常数为 $K_N/\sqrt{2\pi}$，故 $H^s$ 范数与源范数之比至少 $\sqrt{K_N/(2\pi)}\to\infty$。这否定临界连续时间点迹的统一界，也说明以同一调制 $L^1$ 控制的端点转移方法失效。但是 $L^6$ 的时空积分并不要求某个固定时刻的点迹受控，故该例本身没有否定另一种更精细的临界六范数估计。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

令 $\tau=\phi(\xi)$；在单调区间上 $d\tau$ 的绝对 Jacobian 为 $|\phi'|d\xi$。带权波的时间 Fourier 表达为
$$
h_x(\tau)=e^{ix\xi(\tau)}\widehat f(\xi(\tau))/\sqrt{|\phi'(\xi(\tau))|}
$$
（支像之外补零）。由时间 Plancherel 和反换元，
$$
\|v(x,\cdot)\|_2^2=\int_{\phi(I)}|h_x(\tau)|^2d\tau=\int_I|\widehat f(\xi)|^2d\xi.
$$
若有多个不交频率支 $I_j$，分别得 $h_{j,x}$。每个 $\tau$ 至多 $N$ 个非零项，故 $|\sum_jh_{j,x}|^2\le N\sum_j|h_{j,x}|^2$，积分给 $\|v(x,\cdot)\|_2^2\le N\|f\|_2^2$；当支像互不重叠时平方和逐点恰相等，故恢复单支精确式。所有公式对频率乘模一相位依然成立。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

Airy 相位 $\xi^3$ 在两半轴单调，导数为 $3\xi^2$，两个支像分别为正负半轴，故带权 $\sqrt3|\xi|$ 的波具有精确 $\|f\|_2$ 时间范数。在非零频率上 $\partial_x$ 乘子 $i\xi$ 和 $|\xi|$ 仅差单位模相位，因此
$$
\|\partial_x V(t)f(x)\|_{L_t^2}^2=\frac13\|f\|_2^2.
$$
直接换元得时间 Fourier 变换为 $ie^{ix\xi}\widehat f(\xi)/(3\xi)$、$\xi=\sqrt[3]{\tau}\ne0$。因 $d\tau=3\xi^2d\xi$，平方范数无零频发散。对 Fourier 支撑远离零且光滑紧致的 $f$ 先证此式，然后用该类在 $L^2$ 的稠密性及上界延拓到所有 $L^2$ 初值，定义固定空间点的时间 $L^2$ 迹。对于 Schwartz 初值，可截掉零频和大频率，由 $\xi\widehat f$ 可积逐点恢复普通导数，从而延拓与原波相符。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

沿 $x_0+vt$ 相位变为 $\phi_v(\xi)=\xi^3+v\xi$，导数 $3\xi^2+v$。当 $v\ge0$，相位全轴严格递增（$v=0$ 的单点导数零按两支处理），故权 $\sqrt{|3\xi^2+v|}$ 产生精确单支时间范数。若 $v<0$，令 $a=\sqrt{-v/3}$，临界点 $-a,a$ 的相位值分别为 $2a^3,-2a^3$，所以两侧增支和中间减支的像共同重合于 $(-2a^3,2a^3)$。每个普通值至多三反像，带权波时间范数至多 $\sqrt3\|f\|_2$。

选非零 $h\in C_c^\infty((-2a^3,2a^3))$，在三支上取 $\widehat f(\xi)=e^{-ix_0\xi}|\phi_v'(\xi)|^{1/2}h(\phi_v(\xi))$，其余处零。每支远离临界点，时间 Fourier 变换恰为 $h$，合计为 $3h$。输入平方范数由三支换元为 $3\|h\|_2^2$，故左右范数比为 $3/\sqrt3=\sqrt3$，证明锐性。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

$\phi(\xi)=\xi^2$ 的权为 $\sqrt2|\xi|^{1/2}$。单一半轴上相位单调，故 $|D_x|^{1/2}U(t)f(x)$ 的时间范数精确为 $\|f\|_2/\sqrt2$。全频率上两个半轴的时间频率像都是正半轴，故带 $\sqrt2|\xi|^{1/2}$ 权的范数至多 $\sqrt2\|f\|_2$，除 $\sqrt2$ 即得全频率常数一。

为检验锐性，取非零 $h\in C_c^\infty((0,\infty))$，固定 $x_0$，令 $\widehat f(\xi)=e^{-ix_0\xi}\sqrt{2|\xi|}h(\xi^2)$。两支带相位导数平方根权的时间变换均为 $h$，而输入范数为 $\sqrt2\|h\|_2$。故半阶导数波在 $x_0$ 的时间范数为 $2\|h\|_2/\sqrt2=\|f\|_2$，上界达到。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

$\phi(\xi)=\xi^{2m+1}$ 在全实轴严格递增，导数 $(2m+1)\xi^{2m}$ 在零点外为正。两半轴支像不相交；其平方根权为 $\sqrt{2m+1}|\xi|^m$。普通 $m$ 阶空间导数乘子 $(i\xi)^m$ 与 $|\xi|^m$ 仅差单位模相位，因此对传播 $V_m(t)$，每个固定空间点满足
$$
\|\partial_x^m V_m(t)f(x)\|_{L_t^2}=(2m+1)^{-1/2}\|f\|_2.
$$
先在非零紧频域证明再由稠密性延拓；非零初值全部给同一范数比，因此常数精确。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

对 $f\in L^2$ 取内积与 $\int V(-s)\partial_xF(s)ds$ 配对。先取光滑 $f,F$，利用酉伴随及空间导数的分部积分，配对绝对值至多
$$
\int_\mathbb R\|F(x,\cdot)\|_2\|\partial_xV(s)f(x)\|_2dx
=\frac1{\sqrt3}\|F\|_{L_x^1L_t^2}\|f\|_2 .
$$
取所有单位 $f$ 上确界得到对偶估计，并可由稠密性延拓。令 $u_0=\int V(-s)\partial_xF(s)ds$，利用传播群律及导数交换（先在光滑类），
$$
\partial_xV(t)u_0=\partial_x^2\int_\mathbb R V(t-s)F(s)ds .
$$
再用齐次平滑，得其 $L_x^\infty L_t^2$ 范数至多 $\|F\|_{L_x^1L_t^2}/3$。若积分仅在 $s<t$，上述 $u_0$ 变为随输出时间变化的函数，齐次估计不再是作用于同一初值的时间积分，故不能直接以此给迟后平滑界。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

先取空间 Fourier，时间上卷积核为 $\mathbf1_{r>0}e^{-\epsilon r+i\xi^3r}$；其普通 Fourier 积分
$$
\int_0^\infty e^{-\epsilon r+i(\xi^3-\tau)r}dr
=\frac1{\epsilon+i(\tau-\xi^3)}.
$$
空间二阶导数乘子为 $-\xi^2$，所以时空乘子为 $-\xi^2/(\epsilon+i(\tau-\xi^3))=-i\xi^2/(\xi^3-a)$，其中 $a=\tau-i\epsilon$。三个单根满足 $r_j^3=a$，对数微分给 $\xi^2/(\xi^3-a)=\sum_j(\xi-r_j)^{-1}/3$。取 $a$ 的角度 $\theta\in(-\pi,0)$，根角为 $\theta/3,\theta/3+2\pi/3,\theta/3+4\pi/3$。第一、第三根位于下半平面，第二根位于上半平面；无实根。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

若 $\operatorname{Im}r>0$，
$$
\int_0^\infty i e^{i(r-\xi)x}dx=1/(\xi-r);
$$
若 $\operatorname{Im}r<0$，则在负半轴积分 $-ie^{i(r-\xi)x}$ 也得同值。故按普通 Fourier 核卷积规范，$-i\xi^2/(\xi^3-a)$ 的空间核为
$$
K_{\tau,\epsilon}(x)=\frac13\mathbf1_{x>0}\sum_{\operatorname{Im}r_j>0}e^{ir_jx}
-\frac13\mathbf1_{x<0}\sum_{\operatorname{Im}r_j<0}e^{ir_jx}.
$$
相应半轴每项指数均模不超过一；正半轴一项、负半轴两项，故一致上界为 $2/3$。对时间 Fourier 后的输入 $\widehat F_t$ 卷积，并逐 $\tau$ 取绝对值，
$$
|\mathcal F_t(\partial_x^2w_\epsilon)(x,\tau)|\le(2/3)\int|\widehat F_t(y,\tau)|dy .
$$
再取 $L^2_\tau$，由 Minkowski 与 Plancherel，
$$
\|\partial_x^2w_\epsilon(x,\cdot)\|_2\le(2/3)\int\|\widehat F_t(y,\cdot)\|_2dy
=(2/3)\|F\|_{L_x^1L_t^2}.
$$
右端无关 $x,\epsilon$，故得所求混合范数界。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

在光滑且时间紧支撑、空间 Schwartz 的输入类中，对固定 $x,t$，积分只涉及有界的 $s$ 区间，且 $\partial_x^2V(t-s)F(s)(x)$ 由 $(2\pi)^{-1/2}\int|\xi^2\widehat F(\xi,s)|d\xi$ 控制；该支配量可积。阻尼因子 $e^{-\epsilon(t-s)}$ 在 $s<t$ 模不超过一，且趋向一。因此逐点强制去阻尼，得到 $\partial_x^2w_\epsilon(x,t)\to\partial_x^2\int_{-\infty}^tV(t-s)F(s)ds$。由对时间平方积分使用 Fatou，
$$
\left\|\partial_x^2\int_{-\infty}^tV(t-s)F(s)ds(x)\right\|_{L_t^2}
\le(2/3)\|F\|_{L_x^1L_t^2}.
$$
逐 $x$ 同一上界给所求混合范数估计。光滑紧支撑类在 $L_x^1(L_t^2)$ 中稠密，输出空间 $L_x^\infty(L_t^2)$ 完备，因此光滑逼近输出为 Cauchy 列，极限不依赖逼近方式，得到唯一连续延拓。区间输入可零延拓，故常数与区间长度无关。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

对光滑数据写
$$
u(t)=V(t)f+\int_0^t V(t-s)\partial_xF(s)ds .
$$
齐次能量恰为 $\|f\|_2$，对非齐次项用 $V(t)$ 酉性将其化为 $\int_0^t V(-s)\partial_xF(s)ds$ 的范数。第一题对偶界限制于 $0\le s\le t$，故
$$
\sup_{0\le t\le T}\|u(t)\|_2
\le\|f\|_2+\frac1{\sqrt3}\|F\|_{L_x^1L_t^2([0,T])}.
$$
齐次项的一阶导数局部时间范数由第104章精确平滑界控制（限制时间只会减小范数）。非齐次项空间导数为迟后传播的二阶导数积分，第四题估计与 $T$ 无关，故
$$
\|\partial_xu\|_{L_x^\infty L_t^2([0,T])}
\le\frac1{\sqrt3}\|f\|_2+\frac23\|F\|_{L_x^1L_t^2([0,T])}.
$$
对一般 $L^2$ 初值和所述混合范数输入可由已有两类有界延拓定义对应输出；同样的估计成立。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

因 $\varphi''$ 连续且绝对值 $\ge\lambda$，符号固定，故 $\varphi'$ 严格单调。令 $h=\sqrt\lambda$，若 $|\varphi'|\le h$ 区域非空，其内任意两点间距不超过 $2h/\lambda$（导数的变化至少为 $\lambda$ 乘距离），所以该区域振荡积分绝对值至多 $2/\sqrt\lambda$。其补最多两个区间。在任一个 $[c,d]$，通过 $e^{i\varphi}=(e^{i\varphi})'/(i\varphi')$ 分部积分，
$$
\left|\int_c^d e^{i\varphi}dx\right|\le 2/h+\int_c^d |\varphi''|/|\varphi'|^2dx.
$$
最后积分为 $1/\varphi'$ 的总变差，因 $\varphi'$ 单调且固定符号，倒数同样单调、值域长度至多 $1/h$，故每一区间贡献至多 $3/h$。两种区域相加，$2/\sqrt\lambda+6/\sqrt\lambda=8/\sqrt\lambda$。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

相位 $u^3+\eta u$ 的二导数为 $6u$，故在两个外半轴 $|u|\ge1$ 的任意有限截断上，应用前题各得 $8/\sqrt6$；中间区间长度至多二。因此任意 $R>0,\eta$ 有统一积分绝对值界 $C_0=2+16/\sqrt6$。当固定 $\eta$ 而 $|u|$ 充分大，一阶导数 $3u^2+\eta\ge c u^2>0$。对尾部用分部积分，边界项至多常数乘 $A^{-2}$，剩余项界来自 $\int_A^\infty6u/(3u^2+\eta)^2du=O(A^{-2})$，另一端同理，故极限存在。在 $\eta$ 有界集合，选同一足够大的 $A$ 即得一致尾界，极限连续。

当 $t>0$ 时在核内令 $u=t^{1/3}\xi$，得 $K_t(x)=t^{-1/3}K_1(xt^{-1/3})$；当 $t<0$，令 $\xi\mapsto-\xi$，将问题变为正时间 $|t|$ 且空间坐标 $-x$，故 $K_t(x)=|t|^{-1/3}K_1(\operatorname{sgn}(t)x|t|^{-1/3})$。由前面无量纲界 $\|K_t\|_\infty\le C_0|t|^{-1/3}/(2\pi)$。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

对有限频率截断，$\xi$ 的积分范围有限、$f\in L^1$，所以 Fubini 得
$$
K_{t,R}*f(x)=\frac1{2\pi}\int_{-R}^R e^{ix\xi+it\xi^3}\left(\int e^{-iy\xi}f(y)dy\right)d\xi
=\frac1{\sqrt{2\pi}}\int_{-R}^R e^{ix\xi+it\xi^3}\widehat f(\xi)d\xi .
$$
Schwartz 初值的 $\widehat f$ 可积，故右边趋 $V(t)f(x)$。前题给 $|K_{t,R}|\le C_A|t|^{-1/3}$ 一致于空间及截断参数，所以左边通过 $C_A|t|^{-1/3}|f(y)|$ 的可积支配趋 $K_t*f(x)$。从而
$$
\|V(t)f\|_\infty\le\|K_t\|_\infty\|f\|_1\le C_A|t|^{-1/3}\|f\|_1 .
$$
通过 $L^1$ 稠密性可延拓；对于 $L^1\cap L^2$ 初值，以两范数同时收敛的 Schwartz 逼近，得到相同的卷积与酉传播极限。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

酉界为 $L^2\to L^2$ 常数一，色散边界为 $L^1\to L^\infty$ 常数 $C_A|t|^{-1/3}$。设从前者向后者的插值参数为 $\theta$，则 $1/r=(1-\theta)/2$、$1/r'=(1-\theta)/2+\theta$，故 $\theta=1-2/r$。Riesz–Thorin 得
$$
\|V(t)f\|_r\le(C_A|t|^{-1/3})^\theta\|f\|_{r'}
=C_A^{1-2/r}|t|^{-(1-2/r)/3}\|f\|_{r'}.
$$
$r=6$ 时 $\theta=2/3$，时间幂 $-2/9$；$r=4$ 时 $\theta=1/2$，时间幂 $-1/6$。端点 $r=2,\infty$ 分别是原始酉界和色散界。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

由 $v=u^3$ 换元，
$$
K_1(0)=\frac1{3\pi}\int_0^\infty v^{-2/3}\cos v\,dv .
$$
对 $\epsilon>0$，Gamma 公式给 $\int_0^\infty v^{-2/3}e^{-(\epsilon-i)v}dv=\Gamma(1/3)(\epsilon-i)^{-1/3}$。在尾部 $[A,\infty)$，分部积分 $e^{iv}$ 后，$v^{-2/3}e^{-\epsilon v}$ 的端点值和总变差各最多 $A^{-2/3}$，故尾界统一为 $2A^{-2/3}$（含 $\epsilon=0$）。有限区间上支配收敛，故阻尼极限等于条件积分。令 $\epsilon\to0$，主支复幂趋 $e^{i\pi/6}$，取实部给
$$
K_1(0)=\Gamma(1/3)\cos(\pi/6)/(3\pi)>0.
$$
由缩放，$|K_t(0)|=|t|^{-1/3}K_1(0)$。用 $L^1$ 范数一的近似单位与连续有界核卷积，其原点值趋 $K_t(0)$，所以传播算子范数至少为该值。已有上界与之同阶，因此若声称另一时间幂且常数对所有 $t\ne0$ 统一，取 $t\to0$ 或 $\infty$ 必矛盾。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

空间色散使时间核为 $|t-s|^{-\gamma}$，$\gamma=(1-2/r)/3$。要将时间 $L^{q'}$ 送入 $L^q$，HLS 的阶取 $1-\gamma$，需 $1/q=1/q'-(1-\gamma)=\gamma-1/q$，即 $\gamma=2/q$，等价 $3/q+1/r=1/2$。当 $2<r\le\infty$，$0<\gamma\le1/3$，$q\ge6$ 且 $q'$ 在 $(1,\infty)$，有 $1/q'-(1-\gamma)=1/q>0$，故分数积分条件满足。对 $r=4$，$3/q=1/4$ 得 $q=12$；$r=6$ 时 $3/q=1/3$ 得 $q=9$；$r=\infty$ 时 $3/q=1/2$ 得 $q=6$。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

对测试 $F$，定义 $T^*F=\int_\mathbb R V(-s)F(s)ds$。用酉性保证 $L_x^2$ 积分存在并有
$$
V(t)T^*F=\int V(t-s)F(s)ds=TT^*F(t).
$$
色散估计及 Minkowski（空间无穷指数用绝对值、取上确界）给
$$
\|TT^*F(t)\|_r\le C_A^{1-2/r}\int |t-s|^{-\gamma}\|F(s)\|_{r'}ds .
$$
由前题时间 HLS，$\|TT^*F\|_{L^qL^r}\le D_r\|F\|_{L^{q'}L^{r'}}$。伴随恒等和 Hölder 给
$$
\|T^*F\|_2^2=\int\langle TT^*F(t),F(t)\rangle dt
\le D_r\|F\|_{L^{q'}L^{r'}}^2.
$$
故 $T^*$ 范数至多 $\sqrt{D_r}$。由输入范数中的测试稠密性，该映射有唯一连续延拓至一般输入。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

由第2题，$\left|\int\langle V(t)f,F(t)\rangle dt\right|\le\sqrt{D_r}\|f\|_2\|F\|_{L^{q'}L^{r'}}$。当 $1<r,q<\infty$，混合范数对偶即给齐次估计。若 $r=\infty$，先取 Schwartz $f$，$u(t,x)$ 联合连续且全时空有界，$M(t)=\sup_{\mathbb Q}|u(t,x)|$ 可测。给任意非负有界紧支撑时间函数 $a$ 及 $\varepsilon>0$，按有理数枚举选可测的首个 $x_j(t)$ 使 $|u(t,x_j)|>M(t)-\varepsilon$，并选可测的离散小半径 $r(t)$ 使区间内值与中心差至多 $\varepsilon$。利用中心的单位相位 $\theta(t)$，取
$$
F(t,x)=a(t)\theta(t)\mathbf1_{\{|x-x_j(t)|\le r(t)\}}/(2r(t)).
$$
则 $\|F\|_{L_t^{6/5}L_x^1}=\|a\|_{6/5}$，且配对实部至少为 $\int a(M-2\varepsilon)$。该测试可在固定有界时间区间上用光滑紧支撑输入近似于 $L^{6/5}L^1$，因为 $u$ 有界，配对收敛由 Hölder 保证。因此取配对界，令 $\varepsilon\to0$，得 $\int aM\le\sqrt{D_\infty}\|f\|_2\|a\|_{6/5}$。标量对偶给 $\|u\|_{L^6L^\infty}\le\sqrt{D_\infty}\|f\|_2$；最后经 Schwartz 初值在 $L^2$ 稠密、有界估计和混合空间完备性延拓，即得所求，而没有滥用 $L^\infty$ 的 Banach 对偶。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

对迟后积分直接取空间范数，
$$
\|\mathcal DF(t)\|_r\le C_A^{1-2/r}\int_{s<t}|t-s|^{-\gamma}\|F(s)\|_{r'}ds .
$$
因被积标量非负，放宽至全实轴后应用时间 HLS，得 $\|\mathcal DF\|_{L_t^qL_x^r}\le D_r\|F\|_{L_t^{q'}L_x^{r'}}$。能量界则由
$$
\mathcal DF(t)=V(t)T^*(\mathbf1_{\{s<t\}}F),\qquad
\|\mathcal DF(t)\|_2\le\sqrt{D_r}\|\mathbf1_{\{s<t\}}F\|_{L^{q'}L^{r'}}
\le\sqrt{D_r}\|F\|_{L^{q'}L^{r'}}
$$
得到，对 $t$ 取上确界成立。一般输入由输入范数稠密延拓。若只研究 $[0,T]$，将 $F$ 在区间外置零，则当 $t\in[0,T]$ 时迟后积分就是从零至 $t$，两常数与 $T$ 无关。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

置 $f_\lambda(x)=\lambda^{1/2}f(\lambda x)$，空间积分换元给 $\|f_\lambda\|_2=\|f\|_2$，而 Fourier 变换为 $\lambda^{-1/2}\widehat f(\xi/\lambda)$。传播积分置 $\eta=\xi/\lambda$，得到 $V(t)f_\lambda(x)=\lambda^{1/2}V(\lambda^3t)f(\lambda x)$。逐层空间、时间换元给
$$
\|V(t)f_\lambda\|_{L_t^qL_x^r}
=\lambda^{1/2-1/r-3/q}\|V(t)f\|_{L_t^qL_x^r},
$$
无穷指数时相应倒数取零。若所求统一界对某非零初值的所有缩放成立且其混合范数有限正，则 $\lambda$ 的这个幂必须为零，否则令 $\lambda\to0$ 或 $\infty$ 即可击破与 $\lambda$ 无关的上界。因此 $3/q+1/r=1/2$ 必要，但该尺度条件本身未证明有界估计。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

对 $\Phi(\xi,\eta)=(\xi+\eta,\xi^3+\eta^3)$，微分矩阵
$$
D\Phi=\begin{pmatrix}1&1\\3\xi^2&3\eta^2\end{pmatrix},
\qquad |\det D\Phi|=3|\eta-\xi||\eta+\xi|.
$$
在 $\zeta=\xi+\eta\ne0$ 时 $\tau=\xi^3+\eta^3=\zeta^3-3\zeta\xi\eta$，所以给定 $(\zeta,\tau)$，积为 $P=(\zeta^3-\tau)/(3\zeta)$。两频率即 $w^2-\zeta w+P=0$ 的两根。若 $\xi\ne\eta$，判别式 $\Delta=\zeta^2-4P=(\xi-\eta)^2>0$，有序分支 $\xi<\eta$ 的逆就是
$$
(\xi,\eta)=\left(\frac{\zeta-\sqrt\Delta}2,\frac{\zeta+\sqrt\Delta}2\right).
$$
在开区域 $\zeta\ne0,\Delta>0$ 上此逆光滑，Jacobian 非零。除去同频与反射频率直线后，整个映射的两个原像是该有序分支和它的交换，因此做换元时须计入两个有序贡献。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

记 $F(\xi,\eta)=\widehat f(\xi)\widehat g(\eta)$。在原双重积分中把 $\xi>\eta$ 的部分交换坐标，得到 $\xi<\eta$ 上的 $J^{1/2}(F(\xi,\eta)+F(\eta,\xi))$；两条退化直线为零测集。可先限 $J>\epsilon$，再取极限。按题1可逆换元 $d\zeta d\tau=Jd\xi d\eta$，因此在二维酉逆 Fourier 常数 $(2\pi)^{-1}$ 下，时空 Fourier 密度为 $(F(\xi,\eta)+F(\eta,\xi))/\sqrt J$。其平方积分换回输入坐标恰消掉 $J$，得
$$
\|\mathcal B(f,g)\|_2^2=\int_{\Omega_0}|F(\xi,\eta)+F(\eta,\xi)|^2d\xi d\eta .
$$
全积分可由有序域的有限积分控制，故截断可取极限并用 Plancherel。由于被积函数交换对称，域 $\Omega_0$ 的积分为全平面的半数，展开全平面两个模平方项之和为 $2\|\widehat f\|_2^2\|\widehat g\|_2^2$，复交叉项为 $2\operatorname{Re}(\int\widehat f\overline{\widehat g}\int\widehat g\overline{\widehat f})=2|\langle f,g\rangle|^2$。因此除二即精确公式 $\|f\|_2^2\|g\|_2^2+|\langle f,g\rangle|^2$。频域光滑紧支撑初值的结论经双线性界延拓到 $L^2$，故公式仍成立。$J^{1/2}$ 内含 $\sqrt3$，若改用不含三的权，范数平方应除三。$g=f\ne0$ 时上界二取等。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

若两频段 $E,F$ 不交，则对任意有序点 $(\xi,\eta)$，$F(\xi,\eta)$ 与其交换项不可能同时非零（同一变量不可能同时落在两个支撑）。无权乘积换元后 Fourier 密度为 $(F(\xi,\eta)+F(\eta,\xi))/J$，平方换回输入坐标后权为 $J^{-1}$，而交叉项消失；两项各自输入区域重新拼回 $E\times F$，故
$$
\|U(t)f\,U(t)g\|_2^2=\iint_{E\times F}\frac{|\widehat f(\xi)|^2|\widehat g(\eta)|^2}{3|\xi^2-\eta^2|}d\xi d\eta.
$$
若 $J\ge j_0>0$，该式上界为 $\|f\|_2^2\|g\|_2^2/j_0$，以有界紧支撑频谱近似即可延拓。低频 $|\xi|\le N/2$、高频 $|\eta|\ge N$ 时 $|\eta^2-\xi^2|\ge N^2-N^2/4=3N^2/4$，故 $J\ge9N^2/4$，开平方即系数 $2/(3N)$。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

设 $\xi\in[N,N+h]$、$\eta\in[N+2h,N+3h]$，$0<h\le N$，则 $h\le\eta-\xi\le3h$、$2N\le\eta+\xi\le2N+4h\le6N$。因此 $6Nh\le J\le54Nh$。因频段不交，使用题3积分恒等式，直接压住分母得
$$
\frac{\|f\|_2^2\|g\|_2^2}{54Nh}\le\|U(t)fU(t)g\|_2^2\le
\frac{\|f\|_2^2\|g\|_2^2}{6Nh}.
$$
对归一化初值开平方，上下界均为常数倍 $(Nh)^{-1/2}$。该结果不是说任意两个高频段都如此，而是利用明确的和频 $\sim N$ 与差频 $\sim h$；这组矩形同时表明两参数的幂次具有匹配下界。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

选 $E=[N,N+h],F=[-N+2h,-N+3h]$，$0<h<N/4$。则 $2N-3h\le|\xi-\eta|\le2N$，所以差频大；但 $2h\le\xi+\eta\le4h$，故 $0<6h(2N-3h)\le J\le24Nh$。取两个频域光滑非零函数分别支撑于两个区间的内部并归一化 $\|f\|_2=\|g\|_2=1$，由题3得到
$$
\|U(t)f\,U(t)g\|_2^2\ge\frac1{24Nh},\qquad
\|U(t)f\,U(t)g\|_2\ge(24Nh)^{-1/2}.
$$
固定 $N$，令 $h\downarrow0$，虽然两频段的距离始终大于 $5N/4$，乘积范数却无界。若仅用差频的正下界宣称某个统一有限乘积常数，就与此反例矛盾。Airy 相位的频率导数为 $x+3t\xi^2$，一致解释了正负对称频率的传播速度相同。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

二维酉 Fourier 逆变换为 $(2\pi)^{-1}\iint e^{i(x\xi+t\tau)}\widehat u(\tau,\xi)d\tau d\xi$。令 $\tau=\lambda+\xi^3$，内层空间积分乘 $(2\pi)^{-1/2}$ 正好为 $U(t)f_\lambda$，其中 $\widehat f_\lambda(\xi)=\widehat u(\lambda+\xi^3,\xi)$，得到
$$
u=(2\pi)^{-1/2}\int e^{it\lambda}U(t)f_\lambda d\lambda.
$$
同时由 $d\tau=d\lambda$ 及 Plancherel 知 $\|u\|_{X^{0,b}}^2=\int\langle\lambda\rangle^{2b}\|f_\lambda\|_2^2d\lambda$。当 $b>1/2$，Cauchy–Schwarz 给 $\int\|f_\lambda\|_2d\lambda\le C_b\|u\|_{X^{0,b}}$，$C_b^2=\int(1+\lambda^2)^{-b}d\lambda$。用 Gamma 表示和 Tonelli，
$$
C_b^2=\frac1{\Gamma(b)}\int_0^\infty t^{b-1}e^{-t}\int_\mathbb R e^{-t\lambda^2}d\lambda\,dt
=\frac{\sqrt\pi}{\Gamma(b)}\int_0^\infty t^{b-3/2}e^{-t}dt
=\frac{\sqrt\pi\Gamma(b-1/2)}{\Gamma(b)}.
$$
有限性要求 $b>1/2$。$U(t)$ 酉且强连续，故调制积分的 $L^2_x$ 范数有可积主控 $\|f_\lambda\|_2$，得连续时间代表。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

分别代入两个自由叠加公式，因 $\mathfrak B$ 只作用空间频率，得
$$
\mathfrak B(u,v)=\frac1{2\pi}\iint e^{it(\lambda+\mu)}\mathcal B(f_\lambda,g_\mu)d\lambda d\mu .
$$
时间指数模为一，Minkowski 与第108章 $\|\mathcal B(f,g)\|_2\le\sqrt2\|f\|_2\|g\|_2$ 给
$$
\|\mathfrak B(u,v)\|_2\le\frac{\sqrt2}{2\pi}\int\|f_\lambda\|_2d\lambda\int\|g_\mu\|_2d\mu
\le\frac{\sqrt2 C_b^2}{2\pi}\|u\|_{X^{0,b}}\|v\|_{X^{0,b}}.
$$
对初始光滑紧支撑的时空 Fourier 密度这些积分直接合法，由所得连续双线性界延拓到一般输入；且右边的自由波积分可在 $L^2_{t,x}$ 理解。若两输入空间支撑不交，每个切片初值也不交，第108章交叉配对项消失，故常数 $\sqrt2$ 改为一。若支撑为低高频，第108章无权乘积估计为 $2\|f_\lambda\|_2\|g_\mu\|_2/(3N)$，用同一调制叠加与 Minkowski 得 $\|uv\|_2\le(2/(3N))(C_b^2/(2\pi))\|u\|_{X^{0,b}}\|v\|_{X^{0,b}}$。由时间 $L^2_x$ 代表与局部积分收敛，所得乘积与通常乘积一致。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

令 $f_R(x)=R^{1/2}f(Rx)$，由换元 $\|f_R\|_2=\|f\|_2$、$\widehat f_R(\xi)=R^{-1/2}\widehat f(\xi/R)$，$g_R$ 同理。加权振荡积分中设 $\xi=R\xi',\eta=R\eta'$，两初值密度乘 $R^{-1}$、权 $J^{1/2}$ 乘 $R$、双频率体积乘 $R^2$，指数变为 $i(Rx(\xi'+\eta')+R^3t(\xi'^3+\eta'^3))$。因此
$$
\mathcal B(f_R,g_R)(t,x)=R^2\mathcal B(f,g)(R^3t,Rx).
$$
取平方，$R^4$ 正好与 $dt\,dx$ 变换后的 $R^{-4}$ 抵消，故全时空平方范数不变。若在 $|t|\le T_0$ 的原波平方积分为 $c_0>0$，则新波在 $|t|\le T_0/R^3$ 的平方积分仍恰为 $c_0$。取相互不交的非零初值支撑时第108章保证全时空范数平方为 $\|f\|_2^2\|g\|_2^2>0$，故确可选这样一个有限 $T_0$。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

$L>4$，取光滑 $\chi_L$ 支撑 $[1,2L]$、在 $[2,L]$ 为一且介于零和一，定义 $\widehat\psi_L=\chi_L(\lambda)/(\lambda\sqrt{\log L})$。则
$$
\|\psi_L\|_{H^{1/2}}^2
=\frac1{\log L}\int_1^{2L}\frac{\langle\lambda\rangle\chi_L^2}{\lambda^2}d\lambda
\le\sqrt2\frac{\log(2L)}{\log L}\le C.
$$
若 $|t|\le1/(4L)$，支撑内 $|t\lambda|\le1/2$，所以酉 Fourier 逆变换的实部至少为 $(2\pi)^{-1/2}\cos(1/2)\log(L/2)/\sqrt{\log L}\ge c\sqrt{\log L}$。取上题非零自由双线性波与 $R^3\ge4LT_0$，令 $u_L=\psi_L U(t)f_R,v_L=\psi_L U(t)g_R$，它们的时空 Fourier 密度分别是 $\widehat\psi_L(\tau-\xi^3)\widehat f_R(\xi)$ 和 $\widehat\psi_L(\tau-\xi^3)\widehat g_R(\xi)$。所以输入 $X^{0,1/2}$ 范数等于 $\|\psi_L\|_{H^{1/2}}\|f\|_2,\|\psi_L\|_{H^{1/2}}\|g\|_2$，有界。

乘子不作用时间，故输出为 $\psi_L^2\mathcal B(f_R,g_R)$。集中区间 $|t|\le T_0/R^3$ 包含于 $|t|\le1/(4L)$，所以其平方范数至少为 $c^4(\log L)^2 c_0$，趋于无穷。这与假定统一端点估计矛盾。初值及时间函数均可取光滑紧频谱，故时空密度也光滑紧频谱，输入可以为 Schwartz 函数。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

在 $|\lambda|\le L$ 的调制带内，端点 Cauchy–Schwarz 给
$$
\int\|f_\lambda\|_2d\lambda
\le\left(\int_{-L}^L(1+\lambda^2)^{-1/2}d\lambda\right)^{1/2}\|u\|_{X^{0,1/2}}
=\big[2\log(L+\sqrt{1+L^2})\big]^{1/2}\|u\|_{X^{0,1/2}} .
$$
第二输入同样；Minkowski 双重积分及自由加权界使两次因子相乘，故对 $L\ge2$ 有 $\|\mathfrak B(u,v)\|_2\le C\log L\,\|u\|_{X^{0,1/2}}\|v\|_{X^{0,1/2}}$。上题反例的调制支撑在 $[1,2L]$，输入范数一致有界而输出范数至少为 $c^2\sqrt{c_0}\log L$。若改用统一调制半径 $2L$，其对数与 $\log L$ 同阶，故任何 $o(\log L)$ 的代价都不可能作为统一估计。对 $b<1/2$，逐点权满足 $\langle\lambda\rangle^{2b}\le\langle\lambda\rangle$，故同一个反例输入范数在 $X^{0,b}$ 下依然有界，而输出仍发散；所以不能期待任何该范围内的全频统一估计。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

在任一子区间 $[u,v]$ 上若 $\phi'$ 单调且 $|\phi'|\ge\lambda$，则
$$
\int_u^v e^{i\phi(y)}dy
=\left[\frac{e^{i\phi(y)}}{i\phi'(y)}\right]_u^v
-\int_u^v e^{i\phi(y)}\left(\frac1{i\phi'(y)}\right)'dy .
$$
端点项至多 $2/\lambda$，积分绝对值至多 $2/\lambda$，因为 $1/\phi'$ 单调，其总变差至多 $2/\lambda$。如果 $|\phi''|\ge\mu$ 且同号，则 $\phi'$ 单调，满足 $|\phi'|\le\sqrt{\mu}$ 的区间长度至多 $2/\sqrt{\mu}$（平均值定理）。其余两段各用第一界，故任意子区间无权积分至多 $C/\sqrt\mu$。令 $F(y)=\int_u^y e^{i\phi(z)}dz$，对可微权 $w$ 用 $\int_u^v wF'=w(v)F(v)-\int_u^v w'F$，得到加权界为对应无权界乘 $\|w\|_\infty+\int|w'|$。截短后各导数下界、单调性、权的范数或全变差都不会恶化，因而常数统一。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

令 $\eta=|a|\xi$，$d\xi\,|\xi|^{-1/2}=|a|^{-1/2}d\eta\,|\eta|^{-1/2}$，相位为 $\sigma\eta+\beta\eta^3$，其中 $\sigma=a/|a|$、$\beta=b/|a|^3$。只需证明余下积分统一有界。负轴代换为正轴时相位换号，无影响；小于一的正轴绝对积分至多二。

对 $\eta\in[R,2R]$、$R=2^j\ge1$，权的上确界与全变差之和 $\le2R^{-1/2}$。记 $\gamma=|\beta|R^2$。若 $\gamma\le1/24$，则 $|\phi'|\ge1-12\gamma\ge1/2$；若 $\gamma\ge1$，$|\phi'|\ge3\gamma-1\ge2\gamma$。一阶界给每段加权积分 $\le CR^{-1/2}$。其余 $1/24<\gamma<1$ 时 $|\phi''|\ge6\gamma/R>1/(4R)$，故二阶界给每段 $\le CR^{-1/2}\sqrt R=C$。四个不同的此类二进区间将使最大 $\gamma$ 至少为最小的 $4^3=64$ 倍，而所允许范围之比不足 $24$，所以至多三个。所有非近驻点区间的和由 $\sum_{j\ge0}2^{-j/2}$ 控制，近驻点的有限个常数亦有界。还原因子得到 $|K_{\epsilon,M}(a,b)|\le C|a|^{-1/2}$；任何端点截断都只取了所估计二进区间的子区间。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

按 $2^{-j-1}r\le|x-y|<2^{-j}r$，$j\ge0$，内段每个环的积分至多
$$
(2^{-j-1}r)^{-1/2}\int_{|x-y|<2^{-j}r}|g(y)|dy
\le C2^{-j/2}r^{1/2}Mg(x) .
$$
求和为 $Cr^{1/2}Mg(x)$。外段应用 Hölder，得到
$$
\int_{|x-y|\ge r}|x-y|^{-1/2}|g(y)|dy
\le \left(\int_{|z|\ge r}|z|^{-2}dz\right)^{1/4}\|g\|_{4/3}
=2^{1/4}r^{-1/4}\|g\|_{4/3}.
$$
若 $Mg(x)>0$ 且有限，令 $r=(\|g\|_{4/3}/Mg(x))^{4/3}$，两项均为常数乘 $\|g\|_{4/3}^{2/3}(Mg(x))^{1/3}$；若任一点的 $Mg=0$，其一切中心区间中 $g$ 几乎处处零，积分也为零。若 $Mg=\infty$，该集合由 Hardy–Littlewood 极大不等式为零测集。取四次方积分，利用
$$
\|I_{1/2}g\|_4^4\le C\|g\|_{4/3}^{8/3}\int(Mg)^{4/3}
\le C'\|g\|_{4/3}^{8/3+4/3}=C'\|g\|_{4/3}^4 .
$$
即得到所需有界性，任意 $g$ 的符号不影响对绝对值的主控。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

令 $T$ 为本章有限频率算子。对 $g$ 有界且紧支撑，有限频率确保 Fubini，伴随的频率因子是 $|\xi|^{-1/4}$、相位共轭。将 $T^*g$ 代回 $T$，合成核
$$
(2\pi)^{-1}\int_{\epsilon<|\xi|<M}
e^{i[(x-y)\xi+(t(x)-t(y))\xi^3]}|\xi|^{-1/2}d\xi .
$$
由前两题，$|TT^*g(x)|\le CI_{1/2}|g|(x)$，故 $\|T^*g\|_2^2\le C\|g\|_{4/3}^2$。显式频率积分与紧支撑试验函数配对合法，对偶、稠密性给 $\|Th\|_4\le C\|h\|_2$。常数与 $t(x)$ 无关。

令 $h(\xi)=|\xi|^{1/4}\widehat f(\xi)$，$f$ 为 Schwartz，$Th$ 是在 $t(x)$ 处的截断自由波。在有限时间集合中选达到最大模的最小指标，选择集合由有限个可测不等式刻画而可测。于是 $Th$ 的模等于对应有限最大值。频率截断误差由 $\int_{|\xi|\le\epsilon\ \text{或}\ |\xi|\ge M}|\widehat f(\xi)|d\xi$ 控制，随截断消去统一趋零。Fatou 保留同一 $L^4$ 界。令有限时间集合依次包含前 $n$ 个有理数，最大值单调增到有理时间上确界；时间连续性使其等于全时间上确界，单调收敛完成证明。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

由 $\widehat f_R(\xi)=R^{-1/2}\widehat f(\xi/R)$ 和逆 Fourier 积分换元 $\xi=R\eta$，有 $U(t)f_R(x)=R^{1/2}U(R^3t)f(Rx)$。对任意实时间取上确界，$\mathcal M_A f_R(x)=R^{1/2}\mathcal M_Af(Rx)$。取四次方积分，则 $\|\mathcal M_A f_R\|_4=R^{1/4}\|\mathcal M_Af\|_4$。同样 $\|f_R\|_{\dot H^s}=R^s\|f\|_{\dot H^s}$。非零且频谱在 $[1,2]$ 的 Schwartz 函数两边均有限，且左边非零（包含 $t=0$）。若统一界成立，则 $R^{1/4-s}$ 在全部 $R>0$ 必有界，故指数只能为零。对 $N\le|\xi|\le2N$ 的频谱，
$$
\|f\|_{\dot H^{1/4}}^2=\int|\xi|^{1/2}|\widehat f|^2d\xi
\le(2N)^{1/2}\|f\|_2^2 .
$$
代入极大界得 $CN^{1/4}\|f\|_2$；归一化尺度的非零初值经放缩也达到该数量级。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

取 $\|f_j-f\|_{H^{1/4}}\le2^{-j}$ 的 Schwartz 近似，$w_j=f_{j+1}-f_j$ 满足 $\sum \|w_j\|_{\dot H^{1/4}}<\infty$。上一章给出 $\sum_j\|\mathcal M_A w_j\|_4<\infty$；Minkowski 与单调收敛说明非负函数的和 $G=\sum \mathcal M_Aw_j$ 属于 $L^4$，故有限几乎处处。在 $G(x)<\infty$ 的点，
$$
\sup_t|U(t)f_k(x)-U(t)f_j(x)|\le\sum_{\ell=j}^{k-1}\mathcal M_A w_\ell(x)\to0 \quad(k\ge j\to\infty).
$$
故有全时间的一致极限 $u(t,x)$，每个这样的 $x$ 对时间连续。$L^2$ 酉性给 $\|U(t)(f_j-f)\|_2=\|f_j-f\|_2\to0$，固定时间取几乎处处收敛子列，得 $u(t,\cdot)=U(t)f$ 作为 $L^2$ 等价类。在零时刻特别有 $u(0,x)=f(x)$ 几乎处处。另一套近似提供的连续代表 $v$ 也在每个有理时刻与 $U(t)f$ 几乎处处相同，剔除可数个零测集以后，连续性保证 $u(t,x)=v(t,x)$ 对全时间成立。这样既有逐点初值收敛，又不会把不同时间的不可数零测集未经论证地合并。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

$W=c\sqrt N$；代换 $\xi=N+Wr$，有 $\int W^{-1}|\psi((\xi-N)/W)|^2d\xi=\|\psi\|_2^2=1$，因此 $\|f_N\|_2=1$。频谱支撑在 $[N,N+W]$；在 $N\ge1,c\le1/10$ 下，$N\le\langle\xi\rangle\le\sqrt5N$，故
$$
\min(1,5^{s/2})N^s\le\|f_N\|_{H^s}\le\max(1,5^{s/2})N^s,
$$
这对负 $s$ 也有效。对 $\xi=N+h$，
$$
x(N+h)+t(N+h)^3=xN+tN^3+(x+3tN^2)h+3tNh^2+th^3 .
$$
选 $t=-x/(3N^2)$ 恰好消除一阶项，变为 $2xN/3-xh^2/N-xh^3/(3N^2)$。残差模在 $x\in[-2,-1],0\le h\le c\sqrt N$ 上不超过 $2c^2+2c^3/(3\sqrt N)<1/4$。时间选择为正且属于 $[1/(3N^2),2/(3N^2)]$，所以趋零一致。此带宽取得二阶相位的可控常数量级。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

给定 $\delta>0$，对充分大的 $N$，上题的 $t_N(x)$ 总在 $(0,\delta)$ 中。去掉常数相位后，由 $\widehat f_N\ge0$ 和残差模不超过 $1/4$，
$$
\left|U(t_N(x))f_N(x)\right|
\ge\frac{\cos(1/4)}{\sqrt{2\pi}}\int\widehat f_N(\xi)d\xi
=\frac{\cos(1/4)}{\sqrt{2\pi}}\sqrt c\,N^{1/4}\int_0^1\psi(r)dr .
$$
严格正的系数与 $x,N$ 无关。因此任意 $1\le p\le\infty$ 的区间 $L^p$ 极大范数至少为 $c_0N^{1/4}$，因为区间长度为一。若统一估计 $\|\sup_{0<t<\delta}|U(t)f|\|_{L^p([-2,-1])}\le C\|f\|_{H^s}$ 成立，代入便需 $c_0N^{1/4}\le C_sN^s$，对 $s<1/4$ 矛盾。对 $1\le p\le4$，有限区间 Hölder 以及上一章全局 $L^4$ 极大界完成 $s=1/4$ 的上界。也可将 $f_N$ 除以 $N^s$ 使右端一致有界，那么左端在整个区间超过随 $N$ 趋无穷的阈值，排除了统一的相应弱型范数界。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

对紧光滑 $\widehat u$ 使用 $\tau=\xi^3+\lambda$ 换元和酉 Fourier 逆变换，
$$
u(t,x)=(2\pi)^{-1/2}\int e^{it\lambda}U(t)f_\lambda(x)d\lambda,\quad
\|u\|_{X^{1/4,b}}^2=\int\langle\lambda\rangle^{2b}\|f_\lambda\|_{H^{1/4}}^2d\lambda .
$$
逐点取模并对 $t$ 取上确界后，积分可由 $\mathcal M_A f_\lambda$ 主控。Minkowski 和自由估计给
$$
\|\sup_t|u|\|_4\le C\int\|f_\lambda\|_{H^{1/4}}d\lambda
\le C\left(\int(1+\lambda^2)^{-b}d\lambda\right)^{1/2}\|u\|_{X^{1/4,b}} .
$$
积分在 $b>1/2$ 有限。取光滑紧频谱的稠密近似 $u_j$，使误差 $\|u_j-u\|_{X^{1/4,b}}\le2^{-j}$。上述界使 $\sum_j\sup_t|u_{j+1}(t,x)-u_j(t,x)|$ 落在 $L^4_x$，从而几乎处处有限，在这些点 $u_j$ 对全时间一致收敛为连续极限。又因 $X^{1/4,b}$ 权至少为一，Plancherel 说明 $u_j\to u$ 于 $L^2_{t,x}$，所以所得点态极限与 $u$ 的时空函数等价。Fatou 得相同极大估计；连续代表如果均与该时空函数几乎处处相同，则 Fubini 与时间连续性使它们对几乎每个 $x$ 全时间相同。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

选择 $\widehat\theta_L=\chi_L(\lambda)/(\lambda\sqrt{\log L})$，$0\le\chi_L\le1$ 支撑 $[1,2L]$ 而在 $[2,L]$ 为一。因为 $\langle\lambda\rangle\le\sqrt2\lambda$ 于支撑上，
$$
\|\theta_L\|_{H^{1/2}}^2\le\frac{\sqrt2}{\log L}\int_1^{2L}\frac{d\lambda}{\lambda}\le 2\sqrt2 .
$$
在零时刻，$\theta_L(0)\ge(2\pi)^{-1/2}\log(L/2)/\sqrt{\log L}\ge (2\sqrt{2\pi})^{-1}\sqrt{\log L}$。设 $f$ 为一个固定非零且支撑有界光滑频谱的 Schwartz 函数，$u_L(t,x)=\theta_L(t)U(t)f(x)$。时空 Fourier 侧出现调制平移 $\widehat\theta_L(\tau-\xi^3)\widehat f(\xi)$，于是 $X^{1/4,1/2}$ 范数一致有界，但时间极大 $L^4_x$ 范数至少为 $\theta_L(0)\|f\|_4\to\infty$。输入可为全时空 Schwartz，因为上述时空频谱也是光滑紧支撑。对于 $b<1/2$，右侧权逐点减小，同一反例仍成立。

若调制限制在 $|\lambda|\le L$，第4题的 Cauchy–Schwarz 因子变为
$$
\left(\int_{-L}^L(1+\lambda^2)^{-1/2}d\lambda\right)^{1/2}
=\big[2\log(L+\sqrt{1+L^2})\big]^{1/2}\le C\sqrt{\log L}
$$
（$L\ge2$）。刚才的例子以调制半径 $2L$ 为界，输出至少为正的常数乘 $\sqrt{\log L}$，故反例与上界匹配。$\log(2L)$ 与 $\log L$ 同阶，不能用更低的对数幂代替该因子。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

对固定 $q\in\mathbb Q$，$U(q)f$ 是 $L^2$ 等价类；两代表只差一个零测集。全部有理时刻可数，零测集之并仍零测，故其点态上确界 $M_m f$ 的等价类与代表无关。对给定 $f,g$，在所有相关有理时刻线性恒等式 $U(q)(f-g)=U(q)f-U(q)g$ 几乎处处成立；去掉这些可数例外集后逐点三角再取上确界，$M_m(f-g)\le M_m f+M_m g$。

若 $f_j\in\mathcal F_{m,k}(I)$ 且 $f_j\to f$ 于 $H^s$，因 $s\ge0$，也在 $L^2$ 收敛。取任意有限时刻集合并记有限最大值为 $G_N$。有 $\|G_N(f_j)-G_N(f)\|_{L^2(I)}\le\sum_{i=1}^N\|U(q_i)(f_j-f)\|_2=N\|f_j-f\|_2\to0$。由 $L^2$ 收敛可取几乎处处收敛子列，并在极限严格大于 $k$ 的点上使用 Fatou，得
$$
|\{G_N(f)>k\}\cap I|\le\liminf_j|\{G_N(f_j)>k\}\cap I|\le\eta
$$
（取适当子列已足以证明最后界）。选有限时刻集合按序穷尽全部 $(0,1/m)$ 的有理数，$G_N(f)$ 逐点非减到 $M_m f$，相应超水平集合也递增；测度连续性给其测度 $\le\eta$，因此 $f\in\mathcal F_{m,k}(I)$，证明闭性。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

第111章波包 $\widehat f_N(\xi)=(c\sqrt N)^{-1/2}\psi((\xi-N)/(c\sqrt N))$ 可取非负光滑 $\psi$，$\|f_N\|_{H^s}\le C_s N^s$。在 $x\in[-2,-1]$，取 $t_N(x)=-x/(3N^2)$，它一致趋零，且驻点相位消去一次项后，相位差绝对值 $\le1/4$，故 $|U(t_N(x))f_N(x)|\ge c_0 N^{1/4}$。对充分大 $N$，全部这些时间在 $(0,1/m)$，又由于光滑紧频谱，每个 $x$ 的时间函数连续，有理时间上确界不小于该选定时间的模。归一化 $F_N=N^{-s}f_N$ 使范数至多 $C_s$，但 $M_mF_N\ge c_0N^{1/4-s}\to\infty$ 于整个区间。对给定 $I=(a,b)$、$0<b-a\le1$，选 $A=b+1$，则 $I-A\subset[-2,-1]$；定义 $G_N(x)=F_N(x-A)$。平移乘以 Fourier 相位，保持 $H^s$ 范数并与 $U$ 交换，故 $M_mG_N(x)=M_mF_N(x-A)$ 具有同样下界于 $I$。光滑初值的直接积分代表与可数固定时刻的 $L^2$ 代表几乎处处一致，故下界在此类别证明所用的代表意义下也成立。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

若存在 $f_0,r>0$ 使整个 $B_X(f_0,r)\subset\mathcal F_{m,k}(I)$，则任意 $\|h\|_X<r$ 下，$f_0+h,f_0$ 均在该集合。由第一题次可加性，
$$
\{x\in I:M_mh>2k\}\subset
\{x\in I:M_m(f_0+h)>k\}\cup\{x\in I:M_m f_0>k\}
$$
在剔除零测集后成立，所以左侧测度至多 $2\eta<|I|$。第二题给出 $G_N$，其范数至多 $C_s$、极大函数在 $I$ 上至少 $c_0N^{1/4-s}$。取固定乘子 $r/(2(C_s+1))$ 得 $h_N$，范数 $<r$，但 $M_mh_N$ 于 $I$ 几乎处处趋于无穷且具有与 $x$ 无关的下界，故充分大时左侧测度为 $|I|$，矛盾。故 $\mathcal F_{m,k}(I)$ 内部为空；它已闭，故无处稠密。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

固定 $I$、取 $\eta=|I|/4$。由第一、三题，$X\setminus\mathcal F_{m,k}(I)$ 开且稠密。$H^s$ 完备，故 Baire 定理断言可数交 $\mathcal R(I)=\bigcap_{m,k}(X\setminus\mathcal F_{m,k}(I))$ 仍稠密，特别非空。对于其中的任意 $f$，每个 $m,k$ 都有 $|\{M_m f>k\}\cap I|>\eta$。固定 $m$，当 $k$ 增大时这些集合递减，有限测度使其交集测度等于极限。交集为 $\{M_m f=\infty\}\cap I$，其测度至少 $\eta$。再因窗口随 $m$ 缩小，$\{M_m f=\infty\}$ 关于 $m$ 递减，同理取交得到 $|D_f\cap I|\ge\eta$，其中 $D_f=\{x:\forall m,\ M_m f(x)=\infty\}$。对每个这样的 $x$，可对任意 $j$ 选时间 $0<q<1/j$ 使 $|U(q)f(x)|>j$，因此沿趋零的有理时间绝对值上极限无穷。这是固定 $f$ 的结论，而非不同波包各自出现高峰的结论。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

有理端点且长度不超过一的非空开区间族 $\mathcal I$ 可数。对每个 $I$，$\mathcal R(I)$ 都是稠密剩余集，故它们的可数交 $\mathcal R$ 仍是稠密剩余。对 $f\in\mathcal R$，第四题保证 $|D_f\cap I|\ge |I|/4$ 对所有 $I\in\mathcal I$ 成立。若 $D_f^c$ 有正测度，取其 Lebesgue 密度点 $x_0$，存在任意小的对称区间 $J$ 使 $|D_f\cap J|/|J|$ 趋零。由有理数稠密，在每个 $J$ 内取有理端点开区间 $I\subset J$，$|I|>|J|/2$ 且长度不超过一，于是 $|D_f\cap I|/|I|\le2|D_f\cap J|/|J|\to0$，与统一四分之一界矛盾。故 $D_f^c$ 为零测集，在几乎所有空间点沿趋零的有理时间传播模上极限无穷。另一方面固定时间的 $L^2$ 强连续来自 Fourier 乘子由模一且点态连续，支配收敛给 $\|U(t)f-f\|_2\to0$。这是关于积分范数的极限，可保证挑选某些趋零子列的几乎处处收敛，却不能控制所有有理时间的逐点上确界，故无矛盾。这里稠密剩余指 Baire 类别，并非随机概率意义。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

将 $\eta=|a|\xi$ 代入，外部因子为 $|a|^{-1/2}$，相位变为 $\sigma\eta+\gamma\phi_\beta(\eta)$，$\gamma=b/|a|^\beta,\sigma=\operatorname{sgn}a$。负半轴反射后改若干符号，归为正轴 $\Phi(\eta)=\sigma\eta+\gamma\eta^\beta$。$\eta\le1$ 的积分绝对值至多二。对 $R\le\eta\le2R$、$R=2^j\ge1$，令 $v=|\gamma|R^{\beta-1}$，权范数和总变差之和 $\le2R^{-1/2}$。若 $v\le(2\beta 2^{\beta-1})^{-1}=v_0$，则 $|\Phi'|=|\sigma+\beta\gamma\eta^{\beta-1}|\ge1/2$；若 $v\ge2/\beta=v_1$，则 $|\Phi'|\ge\beta v-1\ge\beta v/2$。$\Phi'$ 均单调，故一阶振荡界乘权后给 $C_\beta R^{-1/2}$。它在所有二进区间上求和有限。

其余 $v\in(v_0,v_1)$ 时，$|\Phi''|=\beta(\beta-1)|\gamma|\eta^{\beta-2}\ge\beta(\beta-1)v_0\min(1,2^{\beta-2})/R$。二阶界给无权积分 $O_\beta(\sqrt R)$，乘权为 $O_\beta(1)$。$v$ 随每个二进倍增乘 $2^{\beta-1}>1$，所以中间区间数量由 $1+\lceil\log(v_1/v_0)/((\beta-1)\log2)\rceil$ 控制。若 $\gamma=0$，全部归于小 $v$ 情形。各估计对任意子区间都成立，故可任意截断，最后恢复外部因子得到 $C_\beta|a|^{-1/2}$。当 $\beta$ 接近一，曲率及中间区间数量的常数会退化，本证明不提供统一于 $\beta$ 的界。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

对任意可测 $t(x)$ 设
$$
Th(x)=(2\pi)^{-1/2}\int_{\epsilon<|\xi|<M}e^{i(x\xi+t(x)\phi_\beta(\xi))}|\xi|^{-1/4}h(\xi)d\xi .
$$
对紧支撑有界试验函数 $g$，有限频率允许 Fubini，核为 $(2\pi)^{-1}$ 乘第一题带权振荡积分，参数 $a=x-y,b=t(x)-t(y)$。所以 $|TT^*g|\le C_\beta I_{1/2}|g|$。第110章已证明 $I_{1/2}:L^{4/3}\to L^4$ 有界，故
$$
\|T^*g\|_2^2=\langle TT^*g,g\rangle\le C_\beta\|g\|_{4/3}^2 .
$$
用 $L^4$ 对偶得 $\|Th\|_4\le C_\beta\|h\|_2$，常数与可测时间选择、频率截断无关。取 $h=|\xi|^{1/4}\widehat f(\xi)$。对有限时间集合，选择取到最大模的最小指标，构成可测时间选择；故有限最大值有同样的范数上界。Schwartz 初值的频谱可积，使截断误差一致趋零，Fatou 保持界；再逐步遍历有理时间，单调收敛及时间连续性给全时间极大估计。缩放 $\widehat f_N=N^{-1/2}\widehat f(\xi/N)$，由相位齐次性得 $U_\beta(t)f_N(x)=N^{1/2}U_\beta(N^\beta t)f(Nx)$。于是极大 $L_x^4$ 范数乘 $N^{1/4}$，$\dot H^s$ 范数乘 $N^s$。频谱远离零的非零 Schwartz $f$ 在两边有限且左侧非零，若齐次估计对所有 $N>0$ 同常数成立，则 $N^{1/4-s}$ 对所有 $N$ 有界，只有 $s=1/4$。这同时说明高低频的双向尺度限制。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

取非负非零 $\psi\in C_c^\infty((0,1)),\|\psi\|_2=1$，$W=c_\beta\sqrt N$ 且 $c_\beta\le1$。$\widehat f_N=W^{-1/2}\psi((\xi-N)/W)$ 位于 $[N,2N]$，所以 $\|f_N\|_2=1,\ \|f_N\|_{H^s}\asymp_s N^s$。对 $x\in[-2,-1]$ 设 $t=-x/(\beta N^{\beta-1})>0$，趋零一致。正轴相位为 $\xi^\beta$，其一次 Taylor 项与空间一次相位相消：
$$
x(N+u)+t(N+u)^\beta=xN+tN^\beta+(x+t\beta N^{\beta-1})u+t\mathcal R_N(u)
=xN+tN^\beta+t\mathcal R_N(u).
$$
在 $0\le u\le W$，二阶导数的上界给 $|\mathcal R_N(u)|\le C_\beta N^{\beta-2}u^2$，所以余相位 $\le (2C_\beta/\beta)c_\beta^2$。固定足够小的 $c_\beta>0$ 使此量 $\le1/4$。乘去常数相位，积分实部至少为 $\cos(1/4)(2\pi)^{-1/2}\sqrt{c_\beta}N^{1/4}\int\psi>0$。故每个足够小窗口 $(0,\delta)$ 的极大值在整个 $x$ 区间都达到至少 $C N^{1/4}$（足够大 $N$ 时上述时间必落在窗口内）。$s<1/4$ 时用 $N^{-s}f_N$ 归一化得到有界输入而极大值无穷增长，排除统一局部估计。$1\le p\le4$ 在 $s=1/4$ 时由第二题的 $L^4$ 界和有限测度区间的 Hölder 不等式确实成立。因此该范围的统一局部估计阈值精确为 $1/4$。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

对 $f\in H^{1/4}$，取 Schwartz 近似使 $\|f_j-f\|_{H^{1/4}}\le2^{-j}$。第二题给
$$
\sum_j\left\|\sup_t|U_\beta(t)(f_{j+1}-f_j)|\right\|_4
\le C_\beta\sum_j\|f_{j+1}-f_j\|_{\dot H^{1/4}}<\infty.
$$
因此非负极大函数的和在 $L^4$，在同一全测集上轨道 $U_\beta(t)f_j(x)$ 关于全时间一致 Cauchy，极限为时间连续函数。对每个固定时间，酉性又使这些近似强 $L^2$ 收敛到 $U_\beta(t)f$，故连续极限是其代表；在零时刻等于 $f$ 几乎处处，得到初值的几乎处处逐点恢复。

对 $0\le s<1/4$，$H^s$ 完备且每个 $U_\beta(q):H^s\to L^2$ 连续；第三题提供范数有界而局部极大值一致趋无穷的 Schwartz 波包。它们的时间传播连续，故对有理时间仍有同样下界，并且传播与空间平移交换，允许把波包放大到任何长度不超过一的区间。以上分别满足第112章闭集论证（有限时间收敛）、空内部论证（小范数波包）及有理区间稠密交的条件。因此按第112章推理，存在稠密剩余的 $H^s$ 初值，其趋零正有理时间的传播模在几乎所有空间点具有无穷上极限。负阶分布没有在此处假定 $L^2$ 值，故不纳入该代表结论。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

取非零 Schwartz $f$ 使 $\widehat f$ 光滑紧支撑于 $[1,2]$。$\beta=1$ 时，两类相位在正轴均等于 $\xi$，因此
$$
U_1(t)f(x)=(2\pi)^{-1/2}\int e^{i(x+t)\xi}\widehat f(\xi)d\xi=f(x+t).
$$
取全体实时间，$\sup_t|f(x+t)|=\|f\|_\infty>0$，是整条实线上的非零常函数，其 $L^4$ 范数为无穷；而 $f$ 的频谱支撑远离零且紧，对任意实阶 $s$ 都有有限 $\dot H^s$ 范数。所以任何形如 $\|\sup_t|U_1(t)f|\|_4\le C\|f\|_{\dot H^s}$ 的全时间全空间界都不可能成立。第一题中 $\Phi''=\beta(\beta-1)\gamma\eta^{\beta-2}$ 的正曲率因子在 $\beta=1$ 真正消失，驻点尺度控制不再适用；相位本身的纯平移行为直接排除了所求估计，而非仅仅缺少一种证明。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

在定义积分中置 $\xi=N\eta$，由正尺度齐次性 $\phi(N\eta)=N^\beta\phi(\eta)$，

$$
K_N(t,x)=N K_1(N^\beta t,Nx).
$$

上界因而为 $CN\min(1,|N^\beta t|^{-1/2})$。两项相等恰在 $|N^\beta t|=1$；小于此尺度时主要是带宽产生的绝对积分界，大于此尺度后曲率抵消更强。该尺度由相位齐次性决定，与 $x$ 无关。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

令 $R=|t|^{-1/4}$，取唯一 $j_0$ 使 $2^{j_0}\le R<2^{j_0+1}$。低频和满足 $\sum_{j\le j_0}2^j=2^{j_0+1}\le2R$；高频项为 $|t|^{-1/2}2^{-j}$，所以

$$
|t|^{-1/2}\sum_{j>j_0}2^{-j}
=|t|^{-1/2}2^{-j_0}\le2|t|^{-1/2}/R=2|t|^{-1/4}.
$$

两组共同给 $\sum_j\|K_{2^j}\|_\infty\le C|t|^{-1/4}$。借助上一章正文的分布核识别，卷积与 Young 不等式得到 $\|U(t)f\|_\infty\le C|t|^{-1/4}\|f\|_1$。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

条件 $w\to\infty$ 要求 $\gamma>0$；因 $1<\beta<2$，$(2-\beta)/2<1/2$，下面所得范围会自动保证 $w/N\to0$。在移动中心处 Taylor 余项至多 $C N^{\beta-2}w^2=C N^{\beta-2+2\gamma}$，若要求上界趋零，需 $\gamma<(2-\beta)/2$。因此取

$$
0<\gamma<(2-\beta)/2.
$$

此时相位实部最终正且一致远离零，输出振幅至少与 $w$ 同阶，因而趋无穷。边界 $\gamma=(2-\beta)/2$ 时应在宽度前另加足够小常数来确保余项小，虽不趋零也能得到正文反例。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

使用正文波包 $\widehat f_N=\psi((\xi-N)/w)$，$w=\kappa N^{(2-\beta)/2}$。其频支撑离零且 $\|f_N\|_1$ 与 $N$ 无关。作用 $|D|^{-s}$ 后，在该频带上乘子是正实的，满足 $|\xi|^{-s}\ge c_s N^{-s}$。在 $x=-\phi'(N)$ 去掉常数相位，余相位绝对值至多 $\pi/3$，从而输出实部下界为

$$
|U(1)|D|^{-s} f_N(x)|\ge cN^{-s}w=c\kappa N^{(2-\beta)/2-s}.
$$

若 $s<(2-\beta)/2$，输出趋无穷，与一致界矛盾。这里只给出必要条件；在临界及更高阶时，如果还考虑任意接近零的频带，需要额外低频分析。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

在 $\beta\ge2$ 有 $\|U(t)\|_{1\to\infty}\le C|t|^{-1/\beta}$ 及 $\|U(t)\|_{2\to2}=1$。Riesz–Thorin 插值参数取 $\theta=2/r$，其定义域倒数 $1/r'=1-\theta/2$、值域倒数 $1/r=\theta/2$，得到

$$
\|U(t)h\|_r\le C^{1-2/r}|t|^{-(1-2/r)/\beta}\|h\|_{r'}.
$$

对测试 $h_\lambda(x)=h(\lambda x)$，有 $\|h_\lambda\|_{r'}=\lambda^{-1/r'}\|h\|_{r'}$，而 $\|U(t)h_\lambda\|_r=\lambda^{-1/r}\|U(\lambda^\beta t)h\|_r$。令 $\lambda=|t|^{-1/\beta}$，固定非零测试使 $U(\pm1)h$ 非零，则算子范数下界与 $|t|^{-(1/r'-1/r)/\beta}$ 同阶，正好是上式的时间幂。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

由 $2/q+1/r=1/2$，有 $\gamma=(1-2/r)/2=2/q$。插值中的带宽因子 $N^{(2-\beta)(1-2/r)/2}=N^{(2-\beta)\gamma}$，即 $N^{2(2-\beta)/q}$。时间核的分数积分阶为 $\alpha=1-\gamma=1-2/q$。输入指数 $a=q'=q/(q-1)>1$，且 $1/a=1-1/q>\alpha$，输出指数满足 $1/b=1/a-\alpha=1/q$。HLS 将标量时间核卷积映至 $L^q$，从而 $TT^*$ 的算子范数为至多 $C N^{2(2-\beta)/q}$。再用 $\|T^*F\|_2^2=\langle TT^*F,F\rangle$ 开平方，才得到原传播 $T$ 的指数 $(2-\beta)/q$。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

当 $r=6$，二次型关系 $2/q=1/2-1/6=1/3$ 给 $q=6$，导数损失为 $(2-3/2)/6=1/12$。无导数缩放关系则要求 $(3/2)/q=1/3$，即 $q=9/2$。但固定宽度高频包在移动截面上具有统一下界，并能持续长度与 $N^{1/2}$ 同阶的时间，因此其 $L_t^{9/2}L_x^6$ 范数至少与 $N^{1/9}$ 同阶，而输入 $L^2$ 范数固定。令 $N\to\infty$ 排除所猜测的无导数估计。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

二次型关系给 $q=6$，因此 $s_\beta=(2-4)/6=-1/3$，结论是 $\|U(t)f\|_{L_t^6L_x^6}\le C\||D|^{-1/3}f\|_2$。全频无导数关系给 $4/q=1/3$，即 $q=12$，结论为 $\|U(t)f\|_{L_t^{12}L_x^6}\le C\|f\|_2$。二者时间指数不同。若在前一种结论中改用非齐次范数 $\|(1+|D|^2)^{-1/6}f\|_2$，考虑 $f_\lambda(x)=\lambda^{1/2}f(\lambda x)$，$\lambda\downarrow0$。非齐次范数趋向 $\|f\|_2$，但由缩放左侧为 $\lambda^{-1/3}\|U(t)f\|_{L_t^6L_x^6}$，趋无穷。这直接排除不经低频处理的全频非齐次替换。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

取 $\widehat f_N(\xi)=\psi(\xi-N)$，令 $I=[-bN^{2-\beta},bN^{2-\beta}]$。对所有 $t\in I$、$x\in[-t\phi'(N)-b,-t\phi'(N)+b]$，正文 Taylor 估计保证 $|U(t)f_N(x)|\ge c$。由每个时间截面的长度为 $2b$，有 $\|U(t)f_N\|_{L_x^r}\ge c(2b)^{1/r}$。再对时间积分，

$$
\|U(t)f_N\|_{L_t^qL_x^r}\ge c(2b)^{1/r+1/q}N^{(2-\beta)/q}.
$$

移动条带不是一个固定的空间区间，因为其中心速度 $|\phi'(N)|=\beta N^{\beta-1}$。若强行固定空间中心，Taylor 相位中的线性项 $(x+t\phi'(N))\eta$ 就不能统一控制，原来取实部的正下界失效。混合范数先按每个时间的空间截面计算，恰能使用移动条带。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

令 $2<r<\infty$、$\beta/q+1/r=1/2$，$\gamma=(1-2/r)/\beta=2/q$。由上一章色散插值，

$$
\left\|\int_{s<t}U(t-s)F(s)\,ds\right\|_r
\le C\int_{s<t}|t-s|^{-\gamma}\|F(s)\|_{r'}ds
\le C\int_{\mathbb R}|t-s|^{-\gamma}\|F(s)\|_{r'}ds.
$$

$0<\gamma<1$，HLS 如前给外层 $L^q_t$ 范数至多 $C\|F\|_{L_t^{q'}L_x^{r'}}$。先对紧时支撑、光滑空间输入做积分，再由稠密性延拓。证明直接使用非负标量核，限制积分区域后只会减小上界；没有从任意有符号时空算子的全时间有界性推出迟后有界性，因此无需额外的迟后截断定理。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

偶相位的导数为 $\beta\operatorname{sgn}(\xi)|\xi|^{\beta-1}$，严格递增，所以 $J=0$ 当且仅当 $\xi=\eta$。奇相位的导数为 $\beta|\xi|^{\beta-1}$，故 $J=0$ 当且仅当 $|\xi|=|\eta|$，即 $\xi=\eta$ 或 $\xi=-\eta$。固定输出频率 $S$ 后，$\eta=S-\xi$，剩余映射 $\tau=G_S(\xi)$，导数为 $\phi'(\xi)-\phi'(S-\xi)$。偶相位导数差符号为 $2\xi-S$ 的符号；奇相位且 $S\ne0$ 时符号为 $S(2\xi-S)$ 的符号。所以在 $\xi<S/2$、$\xi>S/2$ 上分别严格单调，且每个分支只可能有一个逆像。奇相位的 $S=0$ 对应原频率平面零测的反射线，不计入非退化换元。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

若 $\xi\in[N,2N]$、$\eta\in[M,2M]$ 且 $N\ge8M>0$，则 $\eta\le N/4$，$\xi\ge N$。两种相位在正频率相同，故

$$
\beta(1-4^{1-\beta})N^{\beta-1}
\le J=\beta(\xi^{\beta-1}-\eta^{\beta-1})
\le\beta 2^{\beta-1}N^{\beta-1}.
$$

两常数正且只依赖 $\beta$。因全部支撑满足 $\xi>\eta$，无权单分支 Plancherel 恒等式给精确积分 $\iint |\widehat f|^2|\widehat g|^2/J$。用上述速度差的上下界分别估计，使平方范数介于两个常数乘 $N^{1-\beta}\|f\|_2^2\|g\|_2^2$ 之间，开平方得双侧界。若只有速度下界、或存在多支干涉，则不一定有这种统一下界。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

在正频区间中 $\phi''(\xi)=\beta(\beta-1)\xi^{\beta-2}=(3/4)\xi^{-1/2}$。若频差与 $\Delta$ 同阶且两频率与 $N$ 同阶，由中值定理 $J\asymp N^{-1/2}\Delta$。单分支恒等式遂给

$$
\|U(t)f\,U(t)g\|_{L^2_{t,x}}\asymp N^{1/4}\Delta^{-1/2}\|f\|_2\|g\|_2.
$$

因此当 $\Delta$ 固定，频带越高，群速度差越小，双线性上界的常数反而随 $N^{1/4}$ 增长。这与二次相位曲率恒定或高于二次时曲率增加的情形不同。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

取正半轴区间 $I=[u,v]\subset(0,\infty)$、反射区间 $-I$，其中 $u<v$。对每个 $\xi\in(u,v)$，$-\xi$ 位于 $-I$ 的内部，故存在 $\epsilon_\xi>0$ 使 $(-\xi-\epsilon_\xi,-\xi+\epsilon_\xi)\subset-I$。于是

$$
\int_{-I}\frac{d\eta}{|\xi+\eta|}
\ge\int_{-\xi-\epsilon_\xi}^{-\xi+\epsilon_\xi}\frac{d\eta}{|\xi+\eta|}
=2\int_0^{\epsilon_\xi}\frac{dh}{h}=+\infty.
$$

非负性允许 Tonelli，整个双积分发散。若 $\widehat f,\widehat g$ 在这对小区间上正下界，则奇相位 $\phi'(\xi)=\beta|\xi|^{\beta-1}$，速度差与 $|\xi+\eta|$ 同阶（频率尺度固定），由单分支精确式可知无权乘积不在全时空 $L^2$。频率中心的普通距离很大，但速度只依赖绝对值，反射处速度相同；故频率间隔并不是此情形所需的条件。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

设 $f=g$，并先取光滑紧频支撑。映射 $\mathcal T(\xi,\eta)$ 关于交换 $\xi,\eta$ 不变，该交换将 $\xi<\eta$ 与 $\xi>\eta$ 对应起来。权 $J^{1/2}$ 与密度 $\widehat f(\xi)\widehat f(\eta)$ 也对称，故两分支 Fourier 密度相同。单分支平方密度积分为

$$
\iint_{\xi<\eta}|\widehat f(\xi)|^2|\widehat f(\eta)|^2d\xi d\eta
=\tfrac12\|f\|_2^4
$$

（交换对称、对角线及退化反射线为零测）。总 Fourier 密度是该密度的两倍，因此平方范数为 $4\cdot\tfrac12\|f\|_2^4=2\|f\|_2^4$。开平方得 $\sqrt2\|f\|_2^2$，确实达到全频加权估计的常数。稠密延拓还可将等号传递给一般 $L^2$ 自乘积的加权传播。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

交换 $a,b$ 可假设 $a\le b$。令 $t=a/b\in(0,1]$，则

$$
\frac{(a+b)^\beta-a^\beta-b^\beta}{a(a+b)^{\beta-1}}
=\frac{(1+t)^\beta-1-t^\beta}{t(1+t)^{\beta-1}}.
$$

分母正，分子由 $(1+t)^\beta-1=\int_0^t\beta(1+r)^{\beta-1}dr>\int_0^t\beta r^{\beta-1}dr=t^\beta$ 而正。当 $t\downarrow0$，分子除以 $t$ 趋于 $\beta$，其余因子趋于一。故右端在闭区间 $[0,1]$ 连续且严格正，有界于两个正数之间，即得双侧式。$\beta=2$ 时直接展开为 $2ab$，且当 $a\le b$，$ab$ 与 $a(a+b)$ 因子只差最多二，和一般估计一致。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

这里 $n=1$，$M=N$，奇相位共振为 $\Omega=1-N^\beta+(N-1)^\beta$。由总体下界，$\lvert\Omega\rvert\asymp N^{\beta-1}$，故 $|n/\Omega|\asymp N^{1-\beta}$。由于本例 $n=1$，$1/|\Omega|$ 与 $|n/\Omega|$ 数值相同；区别在一般反射高频 $k=N,\ell=-N+n$ 且 $0<|n|\ll N$ 时体现。因 $|k|\asymp|\ell|\asymp N$，有 $|\Omega|\asymp |n|N^{\beta-1}$，因而

$$
1/|\Omega|\asymp (|n|N^{\beta-1})^{-1},\qquad
|n/\Omega|\asymp N^{1-\beta}.
$$

散度型二次项的输出因子消除了小 $|n|$ 的分母，在非零输出间距很小时尤为重要。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

$\beta=3$ 时 $\phi(k)=k^3$，直接展开 $\Omega=3k\ell(k+\ell)=3k\ell n$，故非零输入输出上的乘子恰为 $1/(3k\ell)$。因为 $|n|^{\sigma+1}\le C_\sigma(|k|^{\sigma+1}+|\ell|^{\sigma+1})$，有

$$
|n|^{\sigma+1}|1/(3k\ell)|
\le C_\sigma(|k|^\sigma/|\ell|+|\ell|^\sigma/|k|).
$$

用 $\ell^1*\ell^2\to\ell^2$ 及 $\sum_{\ell\ne0}|\ell|^{-2-2\sigma}<\infty$ 给 $H^{\sigma+1}$ 增益。锐性取 $f_N=N^{-\sigma}e^{iNx}$、$g=e^{ix}$，输入范数均为一，输出唯一频率 $N+1$，系数 $N^{-\sigma-1}/3$。若输出范数为 $H^{\sigma+1+\epsilon}$，则与 $N^\epsilon$ 同阶，故不能统一提高指数。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

$\beta-2=-1/2$，所以当 $\sigma\ge1/2$ 时定理给

$$
\|\mathcal N_{3/2}(f,g)\|_{H^{\sigma-1/2}}
\le C_\sigma\|f\|_{H^\sigma}\|g\|_{H^\sigma}.
$$

取高低单频测试 $f_N=N^{-\sigma}e^{iNx}$、$g=e^{ix}$，输入范数一，输出频率 $N+1$。一般符号下界给 $|(N+1)/\Omega(N,1)|\asymp N^{1/2}$，故若输出指数为 $\sigma+\theta$，输出范数与 $N^{\theta+1/2}$ 同阶。任何正 $\theta$ 都使该量发散，甚至 $\theta=0$ 也失败。事实上该族已经证明输出阶不能高于 $\sigma-1/2$。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

对有限 Galerkin 系统，交互变量满足 $a_n'=(in/2)\sum e^{-it\Omega}a_k a_\ell$。在 $n,k,\ell\ne0$ 的和式内，奇幂共振下界使 $\Omega\ne0$。用

$$
\frac{in}{2}e^{-it\Omega}=-\frac n{2\Omega}\partial_t(e^{-it\Omega})
$$

对每项积分分部，得到边界 $-\frac n{2\Omega}(e^{-it\Omega}a_k(t)a_\ell(t)-a_k(0)a_\ell(0))$，以及余项 $\frac n{2\Omega}\int_0^t e^{-ir\Omega}(a_k'a_\ell+a_k a_\ell')dr$。对有限频率求和即所需恒等式。若允许输入零频率，因 $\phi(0)=0$ 会出现 $\Omega=0$ 的共振项，不能使用该除法；若输出为零，原非线性乘子 $in$ 为零，零模保持但 $\Omega$ 也为零，所以不能形式地将其写成 $0/0$。这两个约定分别排除了输入共振和输出零模式。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

写 $U_a^\phi U_b^\phi=\sum_s e^{isx}F_s(t)$，其中 $F_s(t)=\sum_{n+m=s}a_nb_m e^{it(\phi(n)+\phi(m))}$。空间归一化 Parseval 给 $\int|U_a^\phi U_b^\phi|^2 dx/(2\pi)=\sum_s |F_s(t)|^2$。展开每一平方，再对时间积分，每两个有序对的交叉项乘上

$$
\frac{1}{2T}\int_{-T}^T e^{it(\phi(n)+\phi(m)-\phi(n')-\phi(m'))}\,dt
=\frac{\sin(T\Delta)}{T\Delta}
$$

（$\Delta=0$ 时取连续值一）。对固定非零实数 $\Delta$，绝对值至多 $1/(T|\Delta|)$ 而趋零，不需要 $\Delta$ 是整数。由于序列有限支撑，展开有限，逐项取极限合法，最终同 $(s,E)$ 的所有项先求和、再取模平方，得到 $M_\infty^\phi=\sum_{s,E}|\sum_{n+m=s,\phi(n)+\phi(m)=E}a_nb_m|^2$。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

对任意 $u>0$，由 $\phi_e'(x)=p\operatorname{sgn}(x)|x|^{p-1}$ 严格递增得

$$
(H_s^e)'(u)=\phi_e'(s/2+u)-\phi_e'(s/2-u)>0 .
$$

所以在 $u\ge0$ 上严格单调，给定 $(s,E)$ 至多有一个无序对。对单波 $b=a$，非对角对贡献 $4|a_n|^2|a_m|^2$，对角对贡献 $|a_n|^4$。合计为 $2(\sum_n|a_n|^2)^2-\sum_n|a_n|^4$。恰有 $M$ 个等模系数且单位范数意味着每个非零模长为 $M^{-1/2}$，因而 $\sum |a_n|^4=M^{-1}$，长时四次矩为 $2-1/M$。它与非零频率位置及相位均无关。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

对 $s\ne0$、$u>0$，$|s/2+u|^2-|s/2-u|^2=2su$，所以两个绝对值的大小关系由 $s$ 的符号决定。$p-1>0$，故

$$
(H_s^o)'(u)=p(|s/2+u|^{p-1}-|s/2-u|^{p-1})
$$

的符号严格等于 $s$ 的符号。这证明非零和纤维中每个能量仍至多对应一个无序对；而 $s=0$ 时奇性使所有反号对能量均为零。若全部无序对单独计数，展开得到 $D(a,b)$，其中零和无序对贡献 $D_0=|a_0b_0|^2+\sum_{n>0}|a_nb_{-n}+a_{-n}b_n|^2$。实际零和对全部同频，因此其贡献应为 $C_0=|\sum_n a_n b_{-n}|^2$。替换这一纤维就得到 $M_\infty^{\phi_o}=D-D_0+C_0$。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

取 $a_n=(2N)^{-1/2}$ 对 $1\le |n|\le N$，其余为零。则 $\sum |a_n|^2=1$、$\sum |a_n|^4=1/(2N)$，$D_0=4N/(2N)^2=1/N$，而 $\sum_n a_na_{-n}=1$，故

$$
M_\infty^{\phi_o}(a,a)=2-1/(2N)-1/N+1=3-3/(2N).
$$

由 $D\le2\|a\|_2^4$、$D_0\ge0$、$C_0\le\|a\|_2^4$ 知单位列四次矩不超过三，上述列说明三不能降低。若只支持严格正频率，所有和为零的对系数都为零，故 $D_0=C_0=0$，矩变成 $2-\sum_n|a_n|^4$。取正频率 $1,\ldots,N$ 上等模的单位列得 $2-1/N\to2$，证明最佳常数为二。有限非零列的四次和总为正，所以上述两种最佳常数分别只在扩张支撑的极限中逼近，不精确取等。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

对 $N>1$，函数 $F(x)=x^p$ 在 $[N-1,N+1]$ 二阶连续可微。两次积分或分别对左右 Taylor 余项积分得

$$
F(N+1)+F(N-1)-2F(N)=p(p-1)\int_{-1}^1(1-|s|)(N+s)^{p-2}\,ds .
$$

将 $N^{p-2}$ 提出后，$(1+s/N)^{p-2}$ 在 $[-1,1]$ 上一致趋一，且三角权积分为一，故能量差为 $p(p-1)N^{p-2}(1+o(1))$。当 $1<p<2$ 时，它严格正且趋于零。固定 $T$ 时相应 Cesàro 核 $\sin(T\Delta)/(T\Delta)$ 随 $N\to\infty$ 趋一而不是零。因此固定时间窗上，高频相邻对可能几乎没有相位抵消，虽然对每个固定频率位置，取 $T\to\infty$ 仍得到零交叉项。这正说明两个极限不能无条件交换。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

令 $B_T(t)=T^{-1}\mathbf1_{[-T/2,T/2]}(t)$，则两个区间的交叠长度为 $(T-|t|)_+$，故 $B_T*B_T=W_T$。直接积分给 $\widehat B_T(\Delta)=\sin(T\Delta/2)/(T\Delta/2)$，卷积的 Fourier 变换为乘积，因而

$$
K_T(\Delta)=\left(\frac{\sin(T\Delta/2)}{T\Delta/2}\right)^2
\le\min(1,4/(T^2\Delta^2)).
$$

令 $X=(T\rho)^{-1/q}$，间隔假设给第 $j$ 行非对角和至多 $C_c\sum_{l=1}^{2N+1}\min(1,(X/l)^{2q})$，其中每个距离 $l$ 最多产生两个索引。总和显然不超过 $C_c(2N+1)$。 当 $X\ge1$，前 $\lfloor X\rfloor$ 项至多 $X$，尾和不超过 $C_q X^{2q}X^{1-2q}=C_q X$；当 $X<1$，总和不超过 $C_qX^{2q}\le C_qX$。合并得 $C_{c,q}\min(N,X)$。再用 $|c_j\overline c_k|\le(|c_j|^2+|c_k|^2)/2$ 及对称的行列界，非对角二次型绝对值不超过此行和上界乘 $\sum_j |c_j|^2$。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

因为一阶导数局部绝对连续，

$$
(H_s^e)'(w)=p(p-1)\int_{s/2-w}^{s/2+w}|x|^{p-2}\,dx .
$$

若 $p\ge2$，长度相同的区间对偶非减函数 $|x|^{p-2}$ 的积分最小于零中心：取区间中心 $h\ge0$，积分关于 $h$ 的导数为 $|h+w|^{p-2}-|h-w|^{p-2}\ge0$（$p=2$ 时积分恒定）。故 $(H_s^e)'(w)\ge p(p-1)\int_{-w}^w|x|^{p-2}dx=2p w^{p-1}$，积分从 $v$ 至 $u$ 得 $2(u^p-v^p)\ge2(u-v)^p$，最后一步由 $(v+h)^p-v^p\ge h^p$（对 $v$ 求导非负）。若 $1<p<2$，有效区间全在 $[-N,N]$ 内，$|x|^{p-2}\ge N^{p-2}$ 几乎处处，于是导数至少为 $2p(p-1)N^{p-2}w$，再积分得到 $p(p-1)N^{p-2}(u^2-v^2)\ge p(p-1)N^{p-2}(u-v)^2$。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

先取正整数 $s$，设 $A=s/2+w$、$B=|s/2-w|$，则 $A-B=\min(s,2w)\ge1$ 对 $w\ge1/2$ 成立。若 $1<p<2$，在 $[B,A]\subset[0,N]$ 上积分 $(p-1)x^{p-2}$ 得 $A^{p-1}-B^{p-1}\ge (p-1)N^{p-2}(A-B)\ge(p-1)N^{p-2}$；若 $p\ge2$，幂次超加性得到 $A^{p-1}-B^{p-1}\ge(A-B)^{p-1}\ge1$。因此 $(H_s^o)'(w)\ge c_p\rho$ 对所需范围内 $w\ge1/2$ 成立。不同无序整数对的半差满足 $u-v\ge1$，所以 $[v,u]$ 至少一半在 $w\ge1/2$，积分得能量差至少 $(c_p/2)\rho (u-v)$。负 $s$ 使用奇性 $H_{-s}^o=-H_s^o$，结论对绝对值相同。$s=0$ 时 $\phi_o(n)+\phi_o(-n)=0$，整条空间零频系数恒为 $\sum_n a_n b_{-n}$，其模平方乘时间窗积分一，恰为 $C_0$，不受 $T$ 改变。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

对 $1,\ldots,M$ 的有序对，空间和从 $2$ 到 $2M$，计数先由一增至 $M$，再相反下降至一，因此

$$
\sum_s r_s^2=M^2+2\sum_{j=1}^{M-1}j^2
=M^2+\frac{(M-1)M(2M-1)}3
=\frac{M(2M^2+1)}3 .
$$

取 $a_n=M^{-1/2}$ 在这些频率，故每个有序对系数为 $1/M$，能量都在 $[0,2M^p]$ 内。若 $TM^p\le1/2$，则任意两对的 $|T\Delta|\le1$，核 $K_T(\Delta)\ge1/2$（例如 $\sin x/x\ge1-x^2/6$ 对 $|x|\le1/2$）。每个空间和内的全部 $r_s^2$ 项均非负，至少各为 $1/(2M^2)$，故 $A_T^{\phi_e}(a,a)\ge\sum_s r_s^2/(2M^2)=(2M^2+1)/(6M)\ge M/3$。这个下界同时说明短时间窗口中许多非精确共振可共同提供矩质量。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

在 $[N-M+1,N]$ 上 $M\le N/2$，故每个 Taylor 中间点 $\xi\ge N/2$。由 $1<p<2$，

$$
|n^p-N^p-pN^{p-1}(n-N)|
\le\frac{p(p-1)}2(N/2)^{p-2}M^2 .
$$

固定空间和 $s$ 时，任意两对频率的常数项、线性项合计相同；四个余项的绝对值之和至多 $C_p N^{p-2}M^2$，故所有对应能量差绝对值有此上界。若 $TN^{p-2}M^2\le c_p'$，所有核值至少一半，上一题平移频带后照样推出 $A_T^{\phi_e}\ge M/3$。令 $X=\min(N,(TN^{p-2})^{-1/2})$，选足够小只依赖 $p$ 的常数 $\varepsilon\le1/2$。若 $\varepsilon X\ge2$，取 $M=\lfloor\varepsilon X\rfloor$，有 $M\le N/2$、$M\ge\varepsilon X/2$ 并满足小相位条件。于是下界至少 $c_p X$。若 $\varepsilon X<2$ 或 $N=1$，则 $1+X$ 由只依赖 $p$ 的常数控制，单频单位列给矩恰为一。因此全部参数下的单位列上确界至少 $c_p(1+X)$，与第2节上界同阶。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

因 $\nabla\phi$ 在振幅的紧支撑上无零，存在邻域使其范数下界为某个正数。定义 $V=\nabla\phi/|\nabla\phi|^2$ 在该邻域，并在邻域外用光滑截断延拓，则支撑上 $V\cdot\nabla e^{i\lambda\phi}=i\lambda e^{i\lambda\phi}$。所以

$$
I(\lambda)=(i\lambda)^{-1}\int(V\cdot\nabla e^{i\lambda\phi})a
=-(i\lambda)^{-1}\int e^{i\lambda\phi}\operatorname{div}(Va).
$$

紧支撑使边界项为零。令 $\mathscr Df=\operatorname{div}(Vf)$；每次使用 $\mathscr D$ 仍是光滑紧支撑于原振幅支撑的函数，因此重复 $N$ 次合法，得 $I(\lambda)=(-1)^N(i\lambda)^{-N}\int e^{i\lambda\phi}\mathscr D^N a$，故 $|I(\lambda)|\le\lambda^{-N}\|\mathscr D^N a\|_1$。后者常数与 $\lambda$ 无关。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

一维 $Q(x)=hx^2/2$、$h\ne0$。将阻尼后的振幅 Fourier 反演式代入并由 Fubini，计算

$$
\int_\mathbb R e^{-(\varepsilon-i\lambda h)x^2/2+i\xi x}dx
=\sqrt{2\pi}(\varepsilon-i\lambda h)^{-1/2}
e^{-\xi^2/(2(\varepsilon-i\lambda h))}.
$$

正实参数的 Gaussian Fourier 公式解析延拓至 $\operatorname{Re}w>0$ 给该表达式。令 $\varepsilon\downarrow0$，若 $h>0$，$w=\varepsilon-i\lambda h$ 辐角趋 $-\pi/2$，故逆平方根的相位趋 $e^{i\pi/4}$；若 $h<0$ 则相位趋 $e^{-i\pi/4}$。指数趋于 $e^{-i\xi^2/(2\lambda h)}$。由于阻尼前的振幅可积、傅里叶变换也可积，且右侧指数模不超过一、逆平方根模不超过 $(\lambda|h|)^{-1/2}$，两侧均可支配取极限。因此得到一维精确式。多维时正交对角化 $H$，乘遍各个方向的 Gaussian 系数，累计模长 $(2\pi/\lambda)^{d/2}|\det H|^{-1/2}$、总相位 $e^{i\pi\sigma(H)/4}$，指数重组成 $-i\xi^\mathsf TH^{-1}\xi/(2\lambda)$，即所求公式。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

令 $v=\xi^\mathsf TH^{-1}\xi/(2\lambda)$ 为实数，利用积分 Taylor 余项（所有实参数下指数模为一），

$$
\left|e^{-iv}-\sum_{k=0}^{N-1}\frac{(-iv)^k}{k!}\right|\le |v|^N/N!.
$$

因 $\mathcal L_H=\sum (H^{-1})_{ij}\partial_i\partial_j$ 的 Fourier 乘子为 $-\xi^\mathsf TH^{-1}\xi$，有

$$
(2\pi)^{-d}\int (-i\xi^\mathsf TH^{-1}\xi)^k\widehat a(\xi)d\xi=i^k(\mathcal L_H^k a)(0).
$$

所以在精确式的积分中逐阶识别得到 $\sum_{k=0}^{N-1}(i/(2\lambda))^k(\mathcal L_H^ka)(0)/k!$。余项的绝对值受 $\|H^{-1}\|^N|\xi|^{2N}/(2^N\lambda^N N!)$ 控制，乘 $\widehat a$ 绝对值积分及外部 $O(\lambda^{-d/2})$，即得 $C_{d,H,N}\lambda^{-d/2-N}\int |\xi|^{2N}|\widehat a(\xi)|d\xi$。这证明了指定系数的符号和余项，而不是只给形式级数。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

先将驻点平移为零，采用二阶积分 Taylor 公式得 $\phi(x)-\phi(0)=x^\mathsf TB(x)x/2$，其中 $B(x)=2\int_0^1(1-t)D^2\phi(tx)dt$。固定正交变换使 $B(0)=H_0$ 对角，其所有顺序主子式都非零；缩小邻域后仍非零。逐次对称消元给 $B=L D L^\mathsf T$，枢轴由顺序主子式之比给出，故非零且在小邻域符号不变。消元各项仅用光滑系数的加减乘除（除数枢轴不为零），故 $L,D$ 光滑。令 $S=|D|^{1/2}L^\mathsf T$、$J=\operatorname{diag}(\operatorname{sgn}D_{ii})$，便有 $B=S^\mathsf T J S$。取 $y=S(x)x$，其在零点导数 $S(0)$ 可逆，逆函数定理给局部微分同胚，并将相位化为 $\phi(0)+y^\mathsf T Jy/2$。

在零点，取行列式绝对值得 $|\det H_0|=|\det S(0)|^2$，因为 $|\det J|=1$。故换元后的振幅在零为 $b(0)=a(0)|\det S(0)^{-1}|=a(0)/\sqrt{|\det H_0|}$。二次主项的签名由 $J$ 的正负数决定，与 $H_0$ 相同，因为可逆实矩阵的合同变换保持惯性指数。这就给一般非退化驻点的准确主项因子。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

利用两方向分离，

$$
I(\lambda)=\int e^{-(1-i\lambda)x^2/2}dx\int e^{-(1+i\lambda)y^2/2}dy
=\frac{2\pi}{(1-i\lambda)^{1/2}(1+i\lambda)^{1/2}}
=\frac{2\pi}{\sqrt{1+\lambda^2}}.
$$

两个平方根互为共轭，乘积为正。$H=\operatorname{diag}(1,-1)$、$|\det H|=1$、签名零，$a(0)=1$，故主项为 $2\pi/\lambda$，与直接展开一致。进一步 $\mathcal L_H=\partial_x^2-\partial_y^2$，由于振幅对称，$(\mathcal L_H a)(0)=-1-(-1)=0$，所以首个通常可能出现的 $O(\lambda^{-2})$ 项系数消失。精确式展开为 $2\pi/\lambda-\pi/\lambda^3+O(\lambda^{-5})$，首个非零修正为 $-\pi/\lambda^3$。公式既解释主项相位互相抵消，也解释误差比任意振幅的一般界还小。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

对于临界流形上的光滑路径 $\gamma(t)$，$\nabla\phi(\gamma(t))=0$，故 $(\phi\circ\gamma)'(t)=\langle\nabla\phi,\gamma'\rangle=0$。连通光滑流形路径连通，所以相位沿分支为常数。对梯度等式沿路径求导得 $D^2\phi(\gamma(t))\gamma'(t)=0$，所有切方向都由适当路径得到，因此切空间包含于 Hessian 的核。Morse–Bott 条件恰要求核没有额外方向；由于 Hessian 对称，正交法向空间被其保持，限制矩阵可逆。该实对称法向矩阵在任何局部光滑法向标架中连续，特征值随矩阵连续，且不能通过零，故正负特征值数局部常数。在连通分支上因此全局常数；不同正交基只造成正交合同，不改变这些数和行列式绝对值。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

对 $\Psi(s,y)=\Gamma(s)+\sum_\alpha y_\alpha n_\alpha(s)$，在 $y=0$ 的微分列向量为 $\partial_{s_i}\Gamma(s)$ 与 $n_\alpha(s)$。前者切向、后者为正交单位法向，因此微分的 Gram 矩阵为 $\operatorname{diag}(g(s),I_r)$。欧氏体积雅可比绝对值为 Gram 行列式的平方根，故 $J_\Psi(s,0)=\sqrt{\det g(s)}$。二阶 Taylor 法向矩阵 $B(s,0)$ 恰为法向 Hessian，因为 $y$ 坐标的微分向量为 $n_\alpha$，且梯度在临界流形零。对局部平滑合同分解 $B=S^\mathsf T J S$，变换 $(s,y)\mapsto(s,v=S(s,y)y)$ 在 $y=0$ 的雅可比为分块三角矩阵，对角块 $I_k,S(s,0)$，所以绝对行列式为 $|\det S(s,0)|=\sqrt{|\det B(s,0)|}$。换回积分时乘其倒数，与第一个变换合起来正是 $\sqrt{\det g(s)}/\sqrt{|\det H^\perp(\Gamma(s))|}$。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

经局部单位分解和上一题的坐标变换，单个临界图贡献变为 $e^{i\lambda\phi_M}\int ds\int e^{i\lambda v^\mathsf T Jv/2}b(s,v)dv$，其中 $b$ 联合光滑紧支撑。对于每个切参数，上一章二次公式的主项为 $(2\pi/\lambda)^{r/2}e^{i\pi\sigma(J)/4}b(s,0)$，余项受 $C\lambda^{-r/2-1}\int|\xi|^2|\widehat b(s,\xi)|d\xi$ 控制。为核对一致性，取整数 $m$ 使 $2m>r+2$。因为 $b$ 支撑于固定紧集且各阶导数一致有界，用 $(1-\Delta_v)^m b$ 的 $L^1_v$ 界得 $|\widehat b(s,\xi)|\le C_m(1+|\xi|^2)^{-m}$；乘 $|\xi|^2$ 后在 $\mathbb R^r$ 可积，常数与 $s$ 无关。且切参数支撑也紧，因此积分误差仍为 $O(\lambda^{-r/2-1})$。主项积分 $\int b(s,0)ds$ 由第二题等于 $\int_M \chi a/\sqrt{|\det H^\perp|}\,d\sigma$。在所有临界图求和，单位分解使截断和为一；剩余无驻点区域重复积分分部为任意阶小量，故得到所求干净驻相公式。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

对 $\phi(x)=\frac12(|x|^2-1)^2$，有 $\nabla\phi=2(|x|^2-1)x$、$D^2\phi=4xx^\mathsf T+2(|x|^2-1)I$。在环带内临界集为单位球面，当 $|x|=1$，Hessian 为 $4xx^\mathsf T$，切空间 $x^\perp$ 上为零，单位法向 $x$ 对应唯一非零特征值四。故余维一、签名正一、相位值零，法向行列式平方根为二。定理给

$$
I(\lambda)=\tfrac12(2\pi/\lambda)^{1/2}e^{i\pi/4}\int_{S^{d-1}}a\,d\sigma+O(\lambda^{-3/2}).
$$

若 $a(x)=A(|x|)$，极坐标化为 $\lvert S^{d-1}\rvert\int e^{i\lambda (r^2-1)^2/2}A(r)r^{d-1}dr$，振幅紧支撑于给定正环带。在 $r=1$ 唯一驻点的二阶导数为四，振幅值为 $A(1)$，故一维公式给主项 $\lvert S^{d-1}\rvert A(1)(2\pi/\lambda)^{1/2}e^{i\pi/4}/2$ 和同阶误差，恰等于前式的球面积分。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

对相位 $\phi(x,y)=y^4$，梯度为 $(0,4y^3)$，临界直线 $y=0$ 上 Hessian 全为零，核维数二而切空间维数一，法向特征值为零，故 Morse–Bott 条件失败。令 $c_\lambda(y)=c_0(\lambda^{1/4}y)$，其中 $c_0\ge0$、非零、支撑于 $(-1/2,1/2)$。换元 $v=\lambda^{1/4}y$ 得

$$
\int e^{i\lambda y^4}c_\lambda(y)dy
=\lambda^{-1/4}\int e^{iv^4}c_0(v)dv .
$$

在支撑上 $|v^4|\le1/16$，$\cos(v^4)>0$，所以常数的实部严格正。这明确展示退化相位的相干尺度 $\lambda^{-1/4}$。但此振幅随 $\lambda$ 改变，其导数范数也随 $\lambda$ 改变，因而这个精确缩放计算并没有给任意固定振幅的渐近展开，更不能证明其首项不消失（例如固定振幅在临界点附近恒零时会有无驻点快速衰减）。固定振幅需要单独的四阶导数估计或退化驻相展开，不能无条件采用非退化法向公式。

</div>


## 第一百二十二章

[返回本章](122_sphere_fourier_restriction_dyadic_ttstar_knapp.md)

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

由球面有限测度和 $f$ 可积、$g\in L^2(\sigma)\subset L^1(\sigma)$，可交换积分：

$$
\int_S\widehat f(\omega)\overline{g(\omega)}\,d\sigma
=\int f(x)\left(\int_S e^{-ix\cdot\omega}\overline{g(\omega)}\,d\sigma\right)dx
=\int f(x)\overline{Eg(x)}dx.
$$

若延拓有界，由上式及 Hölder 取所有 $\|g\|_2\le1$ 的上确界就得限制界。反向若限制有界，则对固定 $g$，线性泛函 $f\mapsto\langle Rf,g\rangle$ 的 $L^p$ 范数至多 $C\|g\|_2$，由 $L^p$ 对偶表示得到 $L^{p'}$ 函数，且它和原连续的积分 $Eg$ 在所有 Schwartz 测试上的积分一致，因而 a.e. 相等。

取 $g=Rf$ 得 $\|Rf\|_2^2=\langle f,ERf\rangle$（也可取共轭，因左端实）。直接代入 $\widehat f$ 并用 Fubini 得 $ERf=K*f$，其中 $K(x)=\int_S e^{ix\cdot\omega}d\sigma$。若 $\|K*f\|_{p'}\le C\|f\|_p$，则 $\|Rf\|_2^2\le C\|f\|_p^2$。取平方根，再使用 Schwartz 在有限 $p$ 的稠密性，便得到限制的连续延拓及其对偶延拓界。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

由球面旋转不变性取 $x=Re_d$。对 $R\le1$，核绝对值不超过球面面积。$R>1$ 时，相位为高度 $\omega_d$。其球面切梯度是 $e_d-\omega_d\omega$，只有 $\omega=\pm e_d$ 时为零，故非极点局部图上的相位梯度非零。

在极点附近参数化 $\omega=(u,\pm\sqrt{1-|u|^2})$，梯度在 $0$ 为零，Hessian 为 $\mp I_{d-1}$，行列式不为零。以固定光滑分割将核积分写成这些局部图的振荡积分；极点图的振幅含光滑曲面密度 $(1-|u|^2)^{-1/2}$，支撑取在 $|u|$ 严格小于一处。第120章的非退化驻相各给阶 $R^{-(d-1)/2}$，其余有限个图由反复非驻相积分分部给任意阶 $R^{-N}$。选足够大的 $N$ 后求和即得大 $R$ 的所需界；与小 $R$ 界合并得到 $(1+R)^{-(d-1)/2}$。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

若 $B(\xi,r)$ 不与球面相交，面积为零。否则取 $\omega_0$ 在交集内，三角不等式使交集包含于 $B(\omega_0,2r)\cap S$。对小 $r$，旋转让 $\omega_0=e_d$，此球冠局部参数 $u$ 满足 $|u|\le2r$，且曲面密度在这一小图有固定上界，面积至多 $Cr^{d-1}$。对较大 $r$，总面积有限而 $r^{d-1}$ 有正下界，扩大 $C$ 同样成立。

令 $R=2^j$，$\chi_j=\chi(\cdot/R)$。Fourier 缩放和 Schwartz 快速衰减给 $|\widehat\chi_j(v)|\le C_N R^d(1+R|v|)^{-N}$。由 $\widehat K_j=\int_S\widehat\chi_j(\xi-\omega)d\sigma$，距 $\xi$ 至多 $R^{-1}$ 的部分贡献至多 $C R^d R^{-(d-1)}=CR$。对距在 $2^{l-1}/R$ 与 $2^l/R$ 之间的部分，衰减因子至多 $C_N 2^{-lN}$（常数吸收 $2^N$），面积至多 $C(2^l/R)^{d-1}$，二者相乘及 $R^d$ 得

$$
C_N R\,2^{-l(N-d+1)}.
$$

取 $N>d-1$ 求和为 $O(R)$，所有估计与中心 $\xi$ 无关。因此乘子统一上界 $CR$，Plancherel 即给 $\|T_j\|_{2\to2}\le CR$。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

取 $\theta=2/p'$，则插值的输入倒数 $(1-\theta)+\theta/2=1/p$、输出倒数 $\theta/2=1/p'$。在 $L^1\to L^\infty$ 界 $CR^{-(d-1)/2}$ 与 $L^2\to L^2$ 界 $CR$ 之间作插值得指数

$$
-\frac{d-1}{2}(1-\theta)+\theta
=-\frac{d-1}{2}+\frac{d+1}{p'}.
$$

若 $p'>2(d+1)/(d-1)$，该值为负，二进的 $R=2^j$ 形成有限几何和，低频块也有界，因此 $T=\sum T_j$ 在 $L^p\to L^{p'}$ 算子范数收敛。对 Schwartz $f$，核截断卷积由有界核和 $f\in L^1$ 逐点趋于 $K*f$，故算子范数极限等于实际卷积。第1题的二次型和对偶论证得两种有界算子。等价的输入严格范围为 $p<2(d+1)/(d+3)$，$p=1$ 也可直接由有限球面面积得到。

在 $p'=2(d+1)/(d-1)$ 时每个块的估计仅为 $O(1)$，没有任何可求和衰减。不能从这些分块范数直接推全和有界；这不是一个反例，因为不同块之间可能具有比绝对求和更精细的抵消或正交结构。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

选择北极图 $|u|\le\delta$，$g_\delta$ 为其指示函数。曲面密度在这里上下有正常数界，故面积可比于 $\delta^{d-1}$，输入二范数可比于 $\delta^{(d-1)/2}$。对 $|x'|\le c/\delta$、$|x_d|\le c/\delta^2$ 的盒，乘 $e^{-ix_d}$ 后被积相位为 $x'\cdot u+x_d(\sqrt{1-|u|^2}-1)$；分别由 Cauchy–Schwarz 和有理化恒等式

$$
1-\sqrt{1-v}=\frac v{1+\sqrt{1-v}}\le v,\quad0\le v\le1
$$

得两项模长至多 $c$。取 $2c\le\pi/3$，则整个积分的实部至少面积的一半，故模长 $\gtrsim\delta^{d-1}$。盒体积可比于 $\delta^{-(d-1)}\delta^{-2}=\delta^{-(d+1)}$，于是

$$
\frac{\|Eg_\delta\|_q}{\|g_\delta\|_2}\gtrsim
\delta^{(d-1)/2-(d+1)/q}.
$$

若指数负，右端随 $\delta\to0$ 发散。故必要条件是 $q\ge2(d+1)/(d-1)$。当 $d=3$ 得 $q\ge4$。若恰等号，该比值下界为一常数量级，不能用此例排除端点。

</div>

## 第一百二十三章

[返回本章](123_paraboloid_extension_sharp_l4_convolution_gaussian.md)

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

对 $g_\lambda(\xi)=\lambda^{-n/2}g(\xi/\lambda)$，换元 $\xi=\lambda u$ 给 $\|g_\lambda\|_2^2=\int\lambda^{-n}|g(u)|^2\lambda^n du=\|g\|_2^2$。同样在延拓积分换元，

$$
Eg_\lambda(x,t)=\lambda^{n/2}Eg(\lambda x,\lambda^2 t).
$$

在时空范数中换 $(y,s)=(\lambda x,\lambda^2t)$，体积元 $dxdt=\lambda^{-(n+2)}dyds$。故 $\|Eg_\lambda\|_q=\lambda^{n/2-(n+2)/q}\|Eg\|_q$。假定估计成立，选非零 Schwartz 输入，其输出不为零（例如 Gaussian 在原点积分为正）且按估计有有限范数。如果指数正，令 $\lambda\to\infty$ 导致矛盾；若负，令 $\lambda\to0$。因此指数必须零，即 $q=2(n+2)/n$，它在 $n=2$ 恰等于四。本题只给必要条件，不从尺度推充分性。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

由推前定义，对非负紧支撑测试函数有

$$
\int\varphi\,d(\mu*\mu)=\iint\varphi(\xi+\eta,|\xi|^2+|\eta|^2)\,d\xi d\eta.
$$

令 $\zeta=\xi+\eta,v=(\xi-\eta)/2$，反变换每个坐标的矩阵为 $\begin{pmatrix}1/2&1\\1/2&-1\end{pmatrix}$，行列式 $-1$，绝对 Jacobian 全部相乘为一。平方和交叉项相消，得 $|\zeta|^2/2+2|v|^2$。在 $v$ 的极坐标中 $\varphi$ 不依赖角，故

$$
\iint\varphi(\zeta,|\zeta|^2/2+2|v|^2)\,dv\,d\zeta
=2\pi\int d\zeta\int_0^\infty
\varphi(\zeta,|\zeta|^2/2+2r^2)r\,dr.
$$

换 $s=|\zeta|^2/2+2r^2$，有 $rdr=ds/4$（零半径不影响积分），结果为

$$
\frac\pi2\int_{\mathbb R^2}\int_{|\zeta|^2/2}^\infty\varphi(\zeta,s)dsd\zeta.
$$

由于任意非负紧支撑测试函数均成立，卷积密度为 $\pi/2$ 乘抛物上方区域的指示函数，边界零测。没有额外边界质量，因为 $v=0$ 的集合在原积分中零测。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

记 $r^2=(s-|\zeta|^2/2)/2>0$，同第2题换元，加权卷积密度为

$$
G=\tfrac14\int_0^{2\pi}g(\zeta/2+r\omega)g(\zeta/2-r\omega)d\theta.
$$

$H$ 同式将乘积换成模平方。带质量 $\pi/2$ 的角测度上的 Cauchy–Schwarz 直接给 $|G|^2\le(\pi/2)H$，区域外二者均零。又

$$
\int H=\iint |g(\xi)|^2|g(\eta)|^2d\xi d\eta=\|g\|_2^4,
$$

所以 $\|G\|_2^2\le(\pi/2)\|g\|_2^4$。先取 Schwartz 输入，原测度 $g\mu$ 有限，其自卷积也有限，故密度 $G$ 可积。卷积的 Fourier 乘法说明 $(Eg)^2$ 是 $G$ 的正号 Fourier 积分；三维非单位变换的 Plancherel 给

$$
\|Eg\|_4^4=\|(Eg)^2\|_2^2
=(2\pi)^3\|G\|_2^2\le4\pi^4\|g\|_2^4.
$$

取四次根即常数 $\sqrt2\pi$。若一般 $g\in L^2$，取 Schwartz 逼近 $g_j\to g$；差分估计保证 $Eg_j$ 在 $L^4$ 中 Cauchy，完整性给唯一极限，任意两种逼近列交错即可证明极限相同。极限保留有界性与线性，因此是全 $L^2$ 的连续延拓。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

取 $g=e^{-a|\xi|^2}$，$a>0$。能量纤维内 $\xi=\zeta/2+r\omega,\eta=\zeta/2-r\omega$，两者平方和恒为 $s$，故 $g(\xi)g(\eta)=e^{-as}$ 恒定。角积分中函数为常数，Cauchy–Schwarz 取等；因 $\|g\|_2>0$，上一题的常数不能降低。

独立核对：对复 Gaussian 参数 $a-it$ 的实部正，逐坐标公式得

$$
Eg(x,t)=\frac{\pi}{a-it}\exp\left(-\frac{|x|^2}{4(a-it)}\right).
$$

取四次模得到前因子 $\pi^4/(a^2+t^2)^2$ 和指数 $-a|x|^2/(a^2+t^2)$。二维 Gaussian 积分 $\int e^{-c|x|^2}dx=\pi/c$，因此时空四次范数为

$$
\frac{\pi^5}{a}\int_\mathbb R\frac{dt}{a^2+t^2}
=\frac{\pi^6}{a^2}.
$$

而输入二范数平方 $\int e^{-2a|\xi|^2}d\xi=\pi/(2a)$，四次方为 $\pi^2/(4a^2)$；两者比为 $4\pi^4$。取四次根为 $\sqrt2\pi$，与卷积证明一致。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

$n$ 维线性换元的每个坐标块绝对行列式仍为一，所以 $d\xi d\eta=d\zeta dv$。极坐标体积为 $|S^{n-1}|r^{n-1}dr$；对 $n=1$，两个方向各权一，公式也成立。能量为 $s=|\zeta|^2/2+2r^2$，故 $r^{n-1}dr=r^{n-2}ds/4$，代入测试函数积分给 a.e. 密度

$$
\frac{|S^{n-1}|}{4}
\left(\frac{s-|\zeta|^2/2}{2}\right)^{(n-2)/2}
\mathbf1_{\{s>|\zeta|^2/2\}}.
$$

对 $n=1$，幂次 $-1/2$，接近边界发散但仍是局部可积密度。对 $n>2$，幂次正，能量差趋无穷时发散。只有 $n=2$ 密度在其支撑内部为一致的非零常数，全部空间上有界。这与第一题 $q=2(n+2)/n$ 恰为四当且仅当 $n=2$ 吻合。所以其余维数不能仅通过以全域卷积密度上界作为 Cauchy–Schwarz 常数，直接复制无权 $L^4$ 定理。

</div>


## 第一百二十四章

[返回本章](124_sphere_analytic_distribution_family_endpoint_kernel.md)

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

在 $\operatorname{Re}\zeta>-1$ 时，对于紧支撑光滑测试 $\varphi$，定义配对

$$
\langle D_\zeta,\varphi\rangle=\frac1{\Gamma(\zeta+1)}\int_0^\infty u^\zeta\varphi(u)du.
$$

局部一致可积性允许对复参数求导，所以解析。利用 $\partial_u u^{\zeta+1}=(\zeta+1)u^\zeta$，在此范围下 $\operatorname{Re}(\zeta+1)>0$ 使原分部积分的零端边界项消失，再利用 Gamma 递推得 $\partial_u D_{\zeta+1}=D_\zeta$。给任意复参数紧集，固定整数 $k$ 使 $\operatorname{Re}(\zeta+k)>-1$，定义

$$
\langle D_\zeta,\varphi\rangle
=\frac{(-1)^k}{\Gamma(\zeta+k+1)}\int_0^\infty u^{\zeta+k}\varphi^{(k)}(u)du.
$$

这是解析配对，且由微分恒等式与原定义或其他选择的 $k$ 相容，故在全平面定义整解析分布族。特别 $D_{-1}=\partial_u D_0$；而 $D_0$ 为正半轴指示函数，故 $\langle D_{-1},\varphi\rangle=-\int_0^\infty\varphi'(u)du=\varphi(0)$，正是 $\delta_0$。未规范化的 $u^\zeta$ 积分在 $\zeta=-1$ 附近通常因 $\varphi(0)\int_0^1u^\zeta du=\varphi(0)/(\zeta+1)$ 而有极点，Gamma 倒数的零恰使分布延拓在该处有限。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

对测试 $\varphi(\xi)$，当 $\operatorname{Re}z>-1$ 用极坐标 $\xi=r\omega$，再换 $u=1-r^2$，有 $r^{d-1}dr=-\tfrac12(1-u)^{(d-2)/2}du$；积分成为 $u\in[0,1]$ 的正幂积分，其光滑振幅靠近零为

$$
a(u)=\tfrac12(1-u)^{(d-2)/2}
\int_{S^{d-1}}\varphi(\sqrt{1-u}\,\omega)d\sigma.
$$

取光滑截断 $\chi(u)=1$ 于零附近，且支撑限制在 $|u|$ 小而小于一的范围。边界部分用 $\langle D_z,\chi a\rangle$ 延拓；其他球内部分直接以 $(1-\chi(1-r^2))(1-r^2)^z/\Gamma(z+1)$ 积分定义，因为其支撑远离 $1-r^2=0$，为参数整函数。两者合并在原区域与 $M_z$ 一致；由唯一性在全复参数平面上独立于截断。延拓支撑不会离开闭球（测试支撑若不交闭球，两部分恒零）。

$z=-1$ 时第二部分因 $1/\Gamma(0)=0$ 而为零，第一部分由 $D_{-1}=\delta_0$ 变为 $a(0)$。因此

$$
\langle M_{-1},\varphi\rangle=\frac12\int_{S^{d-1}}\varphi(\omega)d\sigma(\omega).
$$

这证明它恰是半倍表面测度；系数 $1/2$ 来自径向变量 $u=1-r^2$ 的导数，不可省略。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

由旋转不变性令 $x=Re_1$。写 $\xi=(t,\eta)$，固定 $t\in(-1,1)$，令 $L=1-t^2$。对 $d-1$ 维 $\eta$ 用极坐标及 $r=\sqrt L\,v^{1/2}$ 换元，

$$
\int_{|\eta|^2<L}(L-|\eta|^2)^z d\eta
=\frac{|S^{d-2}|}{2} L^{z+(d-1)/2}
\int_0^1 v^{(d-3)/2}(1-v)^z dv.
$$

Beta 积分等于 $\Gamma((d-1)/2)\Gamma(z+1)/\Gamma(z+(d+1)/2)$，而 $|S^{d-2}|/2=\pi^{(d-1)/2}/\Gamma((d-1)/2)$，故再除以 $\Gamma(z+1)$ 后得到

$$
K_z(R)=\pi^{(d-1)/2}\int_{-1}^1 e^{iRt}
\frac{(1-t^2)^{z+(d-1)/2}}{\Gamma(z+(d+1)/2)}dt.
$$

这个计算在 $\operatorname{Re}z>-1$ 绝对可积。令 $\zeta=z+(d-1)/2$，在右端点用 $u=1-t$ 将分布变为 $D_\zeta(u)(2-u)^\zeta$（加局部截断）；左端点用 $u=1+t$ 同样，内部直接以普通函数定义。因为端点附近 $2-u$ 正且光滑，复幂随参数整解析，与 $D_\zeta$ 的配对仍为解析分布，并与初始积分一致。两边对 $z$ 都解析，所以由唯一性恒等式延拓到所有参数，积分应解释为与光滑指数的紧支撑分布配对。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

取截断 $\chi(Ru)$，其中 $\chi$ 在 $[0,1]$ 等于一、在 $[2,\infty)$ 等于零。近零部分 $\chi(Ru)u^{i\tau}a(u)$ 的绝对积分至多 $2\|a\|_\infty/R$。另令 $b=(1-\chi(Ru))u^{i\tau}a(u)$，它平滑且紧支撑在开半轴，分两次积分部，

$$
\left|\int_0^\infty e^{\pm iRu}b(u)du\right|\le R^{-2}\int_0^\infty|b''(u)|du.
$$

令 $M=\max_{j\le2}\|a^{(j)}\|_\infty$。未触及截断导数的项，由 $u^{i\tau}$ 的模一及导数界 $|\tau|/u$、$|\tau|(|\tau|+1)/u^2$，绝对积分至多

$$
C M\left(c+|\tau|\int_{1/R}^{c}u^{-1}du
+|\tau|(|\tau|+1)\int_{1/R}^{c}u^{-2}du\right)
\le C_c M R(1+|\tau|)^2.
$$

区间为空时按零积分。剩余项含一或二阶截断导数，其支撑在 $u\in[1/R,2/R]$，$u^{-1}\le R$，支撑长度 $1/R$。截断一阶及二阶导数分别为 $O(R)$、$O(R^2)$；故与至多一阶的其他因子导数相乘再积分，也不超过 $C MR(1+|\tau|)^2$。因此远离零部分在除以 $R^2$ 后不超过 $C_c M(1+|\tau|)^2/R$。与近零部分求和即得结论。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

当 $z=-(d+1)/2+i\tau$，第3题横截面分布指数为 $-1+i\tau$。在右端点用 $u=1-t$，乘局部光滑截断 $a_\tau(u)=\chi(u)(2-u)^{-1+i\tau}$ 后，分布配对化为（差一个单位模常相位）

$$
-\frac1{\Gamma(1+i\tau)}\int_0^\infty u^{i\tau}e^{-iRu}
(a_\tau'(u)-iRa_\tau(u))du.
$$

因为 $2-u$ 在截断支撑内有正下界及有限上界，虚幂模一，有限阶导数满足 $\|a_\tau^{(j)}\|_\infty\le C_j(1+|\tau|)^j$。当 $R\ge1$，用第4题控制含 $R$ 的项，得到 $R\cdot R^{-1}$ 乘有限次数的 $1+|\tau|$；含 $a_\tau'$ 的项用绝对积分也只得到多项式增长。若 $R\le1$，两项直接控制。左端点同理。内部远离端点时核被积函数的绝对值由 $C/|\Gamma(i\tau)|$ 控制。利用递推 $1/\Gamma(i\tau)=i\tau/\Gamma(1+i\tau)$，所有部分合并最多为多项式乘 $|\Gamma(1+i\tau)|^{-1}$。

Gamma 反射及递推给 $\Gamma(1+i\tau)\Gamma(1-i\tau)=\pi\tau/\sinh(\pi\tau)$，也就是模平方；在零处极限一。故倒数至多 $Ce^{C|\tau|}$，连同多项式因子吸收到 $C_de^{C_d(1+|\tau|)}$。估计与 $R$ 无关，旋转不变性使之为全空间核界。

</div>

## 第一百二十五章

[返回本章](125_tomas_stein_endpoint_three_lines_bilinear_interpolation.md)

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

当 $z=i\tau$，$M_{i\tau}$ 是球内的普通有界函数，模恰为 $1/|\Gamma(1+i\tau)|$。因为逆变换按 $(2\pi)^{-d}\int e^{ix\cdot\xi}$ 定义，而 $K_z$ 的定义没有该系数，所以 $\widehat K_{i\tau}=(2\pi)^d M_{i\tau}$。对 Schwartz 函数有

$$
\widehat{T_{i\tau} f}=(2\pi)^d M_{i\tau}\widehat f.
$$

Plancherel 给 $\|T_{i\tau} f\|_2\le(2\pi)^d\|M_{i\tau}\|_\infty\|f\|_2$。第124章的 Gamma 估计使该算子范数至多 $C_d e^{C_d(1+|\tau|)}$。对紧支撑的简单测试输入（在 $L^1\cap L^2$ 内），球内乘子可积，$\widehat f$ 有界，故 Fourier 积分可交换得普通 $K_z*f$；所以它与 Plancherel 的算子扩展一致。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

令 $B=(d+1)/2$、$z=-B\zeta$。两竖线对应 $\operatorname{Re}\zeta=0,1$，而目标 $z=-1$ 对应 $\theta=B^{-1}=2/(d+1)$。互补插值输入满足

$$
1/p=(1-\theta)/2+\theta=\frac12+\frac1{d+1}=\frac{d+3}{2(d+1)}.
$$

因此 $p=2(d+1)/(d+3)$，且 $p(1+\theta)/2=1$。给归一化简单函数 $\|f\|_p=1$，令 $f_\zeta=\operatorname{sgn} f\,|f|^{p(1+\zeta)/2}$（零值设零），非零值用实对数定义复幂，所以依赖 $\zeta$ 全纯。因模长为 $|f|^{p(1+\operatorname{Re}\zeta)/2}$，在左线 $\operatorname{Re}\zeta=0$ 有 $\int|f_\zeta|^2=\int|f|^p=1$，在右线 $\operatorname{Re}\zeta=1$ 有 $\int|f_\zeta|=\int|f|^p=1$。在 $\zeta=\theta$ 恰有 $f_\theta=f$。对 $g_\zeta$ 同理。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

对有限个非零系数的简单函数 $f_\zeta,g_\zeta$，在各自紧支撑内展开双线性积分为有限项。每项的核 $K_{-B\zeta}(x-y)$ 对参数解析，$x-y$ 在固定紧集。第124章用 $D_z=\partial_u^k D_{z+k}$ 表达边界分布，在整个带内可固定 $k>B$，使 $\operatorname{Re}(z+k)>0$。把分布导数移到光滑测试振幅后，有限阶导数对于紧集 $x-y$ 一致有界、参数紧块内积分一致支配，故每项积分保持解析，亦连续到边界。球内其余部分普通积分也满足这些性质。

在整带取标准竖线 Stirling 上界控制 $1/\Gamma(z+k+1)$，其参数实部在正的有界区间内；这至多为 $C e^{C|\operatorname{Im}z|}(1+|\operatorname{Im}z|)^C$。内部部分的 $1/\Gamma(z+1)$ 可由 Gamma 递推移到该实部范围并增加有限次数多项式因子。所以核在紧空间集内至多线性指数增长，简单函数系数的模在带内有界，整个 $H$ 同样。于是 $e^{\zeta^2}H(\zeta)$ 由于 $-|\operatorname{Im}\zeta|^2$ 的实指数项而在闭带有界。

在 $\operatorname{Re}\zeta=0$，第1题和第2题的两个 $L^2$ 归一化给 $|H|\le C_d e^{C_d(1+|\operatorname{Im}\zeta|)}$；在另一线使用第124章左竖线核界和两个 $L^1$ 归一化得到同样形式。指数阻尼后两条边界的上界为只依赖 $d$ 的常数。依据 Hadamard 三线定理，$\theta$ 处 $|e^{\theta^2}H(\theta)|\le A_0^{1-\theta}A_1^\theta\le C_d$。由 $f_\theta=f,g_\theta=g,z=-1$ 和重新引入原范数，得

$$
\left|\iint K_{-1}(x-y)f(y)g(x)\,dy\,dx\right|
\le C_d\|f\|_p\|g\|_p .
$$

全过程是双线性形式；若在定义 $H$ 时直接取 $\overline{g_\zeta}$，复共轭会把 $\zeta$ 变成反全纯依赖，不能对其直接应用三线定理。最终范数对偶可以自由取任意 $g$，故并不要求在中间引入共轭。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

由第124章第2题 $M_{-1}=\sigma/2$，所以 $2K_{-1}=K=\int_S e^{ix\cdot\omega}d\sigma$。对紧支撑简单测试的双线性估计从 $K_{-1}$ 换成 $K$ 只增加常数二。若 $f$ 为 Schwartz 函数，选择紧支撑简单 $f_j$ 同时在 $L^1,L^p$ 中趋近 $f$；由空间截断和有限值近似可直接构造。因为 $K$ 有界，双线性配对关于两个 $L^1$ 输入连续，所以取测试 $f_j,\overline{f_j}$ 后可令 $j\to\infty$，得到

$$
\left|\int (K*f)(x)\overline f(x)dx\right|\le C_d\|f\|_p^2 .
$$

第122章二次型关系表明左端恰为 $\int_S|\widehat f|^2d\sigma$。取平方根即限制界。Schwartz 在 $L^p$ 稠密，且目标 $L^2(\sigma)$ 完整，故限制算子唯一有界延拓到一般 $L^p$。

对于 $g\in L^2(\sigma)$，它也可积，原延拓积分定义为连续有界函数。第122章配对公式将该积分与限制算子的对偶配对对应；由限制范数界和 $L^p$ 对偶表示，得到 $L^{p'}$ 函数，原延拓积分与它在 Schwartz 测试上的配对相同，故 a.e. 一致。这里 $p'=2(d+1)/(d-1)$，所以完整端点结论成立。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

临界输出指数 $q_0=2(d+1)/(d-1)$，代入 $d=2,3,4$ 分别得 $6,4,10/3$。对有限 $q\ge q_0$，已有端点延拓 $\|Eg\|_{q_0}\le C_d\|g\|_2$，而有限面积 Cauchy–Schwarz 给 $\|Eg\|_\infty\le \sigma(S^{d-1})^{1/2}\|g\|_2$。直接估计

$$
\int|Eg|^q\le\|Eg\|_\infty^{q-q_0}\int|Eg|^{q_0}
$$

并取 $q$ 次根，得到所有更高指数的有界性；$q=\infty$ 直接成立。

另一方面第122章选择小球冠指示 $g_\delta$，其二范数可比于 $\delta^{(d-1)/2}$，在切向尺度 $\delta^{-1}$、法向尺度 $\delta^{-2}$ 的相干盒上延拓模至少常数倍 $\delta^{d-1}$。盒体积为 $\delta^{-(d+1)}$ 量级，故范数比至少为常数倍

$$
\delta^{(d-1)/2-(d+1)/q}.
$$

当 $q<q_0$ 指数为负，令 $\delta$ 趋零比值无界，排除更低指数的统一延拓估计。结合本章端点证明，固定 $L^2(\sigma)$ 输入下的全部输出指数范围是 $q_0\le q\le\infty$。这不提供最优数值常数。

</div>


## 第一百二十六章

[返回本章](126_sharp_strichartz_tensor_collision_projection_deficit.md)

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

在两种情形下中心子空间由 $(\xi,\ldots,\xi)$ 张成，其自然单位标度坐标 $\sigma=\sum_j\xi_j/\sqrt k$。例如 $n=2,k=2$ 可令 $v=(\xi_1-\xi_2)/\sqrt2\in\mathbb R^2$，对应正交变换；$n=1,k=3$ 可选

$$
\sigma=\frac{\xi_1+\xi_2+\xi_3}{\sqrt3},\quad
v_1=\frac{\xi_1-\xi_2}{\sqrt2},\quad
v_2=\frac{\xi_1+\xi_2-2\xi_3}{\sqrt6}.
$$

三个坐标行向量两两正交且长度一，所以同样正交。两种情形都有 $s=\sum_j|\xi_j|^2=|\sigma|^2+|v|^2=|\zeta|^2/k+|v|^2$，正交变换绝对 Jacobian 为一，而 $d\sigma=k^{-n/2}d\zeta$，于是原空间体积元为 $k^{-n/2}d\zeta\,dv$。

令 $v=r\omega(\theta)$，$dv=r\,dr\,d\theta$。当 $\zeta$ 固定时 $ds=2r\,dr$，对角度积分 $2\pi$ 消去，得到总动量能量推前的密度为

$$
C_{n,k}1_{\{s>|\zeta|^2/k\}},\qquad C_{n,k}=\pi k^{-n/2}.
$$

具体为 $C_{1,3}=\pi/\sqrt3$ 和 $C_{2,2}=\pi/2$。半径零对应原相对平面中的单点，面积为零，故推前不额外给边界原子。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

令 $Q_\theta$ 在相对坐标平面上旋转、保持中心，因正交性 $U_\theta F=F\circ Q_\theta$ 保持 $L^2$ 范数，并有 $U_\theta^*=U_{-\theta}$。它在角参数上强连续：先在连续紧支撑函数上由支配收敛，再利用密度和等距性推广。故 $PF=(2\pi)^{-1}\int U_\theta Fd\theta$ 的 Bochner 积分存在且范数不超过 $\|F\|_2$。由角度平移和周期性 $U_\alpha PF=PF$，再积分得 $P^2=P$；由伴随关系及反向角换元得 $P^*=P$。故 $P$ 是正交投影。其像在所有 $U_\alpha$ 下不变，而任一不变元素自身的旋转均值就是自身，所以值域正是共同不变子空间。

展开差平方并积分，

$$
\frac1{2\pi}\int_0^{2\pi}\|U_\theta F-F\|^2\,d\theta
=2\|F\|^2-2\operatorname{Re}\langle PF,F\rangle .
$$

由正交投影有 $\langle PF,F\rangle=\|PF\|^2$ 且 $\|F\|^2=\|PF\|^2+\|(I-P)F\|^2$。所以平均旋转差平方等于 $2\|(I-P)F\|^2$。这一公式对任意 $F\in L^2$ 成立，无需点态定义旋转平均的每个角纤维。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

先对 Schwartz 的 $g_1,\ldots,g_k$，取张量 $F=\prod_j g_j(\xi_j)$，其推前密度由第1题换元给

$$
G(\zeta,s)=\frac{k^{-n/2}}2\int_0^{2\pi}
F(\zeta,r,\theta)d\theta=C_{n,k} PF(\zeta,r),
\quad r=\sqrt{s-|\zeta|^2/k}.
$$

公式在内部区域成立且外部为零。因为 $PF$ 独立于角度，同样的体积换元给 $\|PF\|^2=C_{n,k}\int|PF(\zeta,r)|^2\,d\zeta ds$，而 $\|G\|_2^2=C_{n,k}^2\int|PF(\zeta,r)|^2\,d\zeta ds$。因此后者等于 $C_{n,k}\|PF\|^2$。另一方面延拓乘积是 $G$ 的正号 Fourier 积分，故在 $n+1$ 维用 Plancherel，

$$
\|\prod_j Eg_j\|_2^2=(2\pi)^{n+1}C_{n,k}\|PF\|^2.
$$

投影收缩且张量的平方范数为 $\prod_j\|g_j\|_2^2$，得到乘积界。先取所有 $g_j=g$，便有对角的 $L^2\to L^{2k}$ 延拓界，由密度定义一般 $L^2$ 输入的延拓。

现在取 $g_{j,m}\to g_j$ 在 $L^2$，且每个 $g_{j,m}$ 为 Schwartz，则 $Eg_{j,m}\to Eg_j$ 在 $L^{2k}$。乘积作望远镜展开，每项中只一个因子为差，Hölder 给 $L^2$ 范数由其 $L^{2k}$ 差范数乘其余有界 $L^{2k}$ 范数控制，所以趋零。相同地，张量差望远镜展开，每一项的 $L^2$ 范数是各因子范数乘积，故趋零；再由 $P$ 连续，恒等式两侧均收敛至相应极限。这证明了全部 $L^2$ 输入的精确式。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

两种情形的常数 $A_{n,k}=(2\pi)^{n+1}C_{n,k}$ 分别为

$$
A_{1,3}=4\pi^3/\sqrt3,\qquad A_{2,2}=4\pi^4.
$$

所以延拓估计范数常数为 $(4\pi^3/\sqrt3)^{1/6}$ 和 $\sqrt2\pi$。取 $g(\xi)=e^{-|\xi|^2}$，其张量等于 $e^{-s}$，在圆旋转下不变，故 $Pg^{\otimes k}=g^{\otimes k}$ 并达到第3题上界，证明常数尖锐。

由第3题对角恒等式及 $\|g^{\otimes k}\|^2=\|g\|_2^{2k}$，亏损恰为

$$
\mathcal D(g)=A_{n,k}(\|g^{\otimes k}\|^2-\|Pg^{\otimes k}\|^2)
=A_{n,k}\|(I-P)g^{\otimes k}\|^2.
$$

代入第2题的旋转差均值式得到

$$
\mathcal D(g)=\frac{A_{n,k}}{4\pi}
\int_0^{2\pi}\|U_\theta g^{\otimes k}-g^{\otimes k}\|^2d\theta .
$$

因此取等当且仅当 $(I-P)g^{\otimes k}=0$，等价于它属于投影的值域，即所有 $U_\theta$ 共同不变。公式精确反映张量的旋转误差，但没有直接给出原因子到 Gaussian 族的距离界。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

令 $g(\xi)=Ce^{-a|\xi|^2+b\cdot\xi}$，$\operatorname{Re}a>0$。平方模在无穷远由负二次指数支配，故平方可积。其张量为 $C^k e^{-as+b\cdot\zeta}$，只依赖旋转不变的 $(\zeta,s)$，所以 $Pg^{\otimes k}=g^{\otimes k}$，亏损零。

乘以实相位 $\exp(i(r+b_0\cdot\xi+t_0|\xi|^2))$ 会使张量整体乘 $\exp(i(kr+b_0\cdot\zeta+t_0s))$，这一模长一乘子在旋转下不变，因而与 $P$ 交换且在张量 $L^2$ 中酉。因此亏损不变。频移 $g(\xi-a_0)$ 对每个张量坐标同时平移，中心改变而相对坐标不变，所以对全张量的平移酉算子与旋转和 $P$ 交换，也保持亏损。

对尺度 $g_\lambda(\xi)=\lambda^{-n/2}g(\xi/\lambda)$，其张量为 $\lambda^{-nk/2}F(u/\lambda)$，由 Jacobian $\lambda^{nk}$ 可知此算子酉，且整体伸缩与任何线性旋转交换，故仍与 $P$ 交换。所以由第4题亏损恒等式，三类变换都严格保持亏损及尖锐商。它们使复 Gaussian 的参数产生频率中心、相位、尺度及传播时间等变化。

</div>

## 第一百二十七章

[返回本章](127_sharp_strichartz_all_gaussian_extremizers_smoothing.md)

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

记 $F=g^{\otimes k}$，$h=g*\gamma_\epsilon$，其中 $\gamma_\epsilon=(4\pi\epsilon)^{-n/2}e^{-|\cdot|^2/(4\epsilon)}$。由 Young $h\in L^2$，又由 Fourier 卷积公式 $\widehat h=e^{-\epsilon|\xi|^2}\widehat g$，乘子处处非零，故 $g\ne0$ 推出 $h\ne0$。对每个实输入点，卷积绝对收敛，因为 Gaussian 的平移属于 $L^2$，可使用 Cauchy–Schwarz。

将 $k$ 个卷积积分相乘，Fubini 给 $h^{\otimes k}=F*\Gamma_\epsilon$，其中 $\Gamma_\epsilon=\gamma_\epsilon^{\otimes k}$ 是 $\mathbb R^{nk}$ 上的各向同性 Gaussian。对正交 $Q$ 换元，

$$
(F*\Gamma_\epsilon)(Qu)=\int F(Qv)\Gamma_\epsilon(Q(u-v))\,dv
=((F\circ Q)*\Gamma_\epsilon)(u).
$$

若 $F\circ Q=F$ 几乎处处，则两侧即给平滑张量同样不变。由于平滑后连续，此等式也逐点成立。

为证整性，将积分核延拓为 $\exp(-\sum_j(z_j-u_j)^2/(4\epsilon))$，而不对 $z$ 取共轭。当 $z$ 在任一复紧集内，核的绝对值和任意有限阶参数导数都由常数倍多项式乘 $e^{-|u|^2/(8\epsilon)}$ 控制，属于 $L^2(du)$。与 $g\in L^2$ 相乘后可积，故允许在积分下取复导数，证明 $h$ 整。它在实域连续且不恒零，因而有一点非零，再取一个足够小的实开球或区间 $U$，其上处处非零，$L=\nabla h/h$ 于是光滑良定义。此步骤不要求全局复对数分支。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

二元碰撞保持中心 $m=(x+y)/2$，将相对向量 $(x-y)/2$ 旋转。固定 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，微分旋转角在零处，得到两变量变化速度分别为 $J(x-y)/2,-J(x-y)/2$。不变式 $h(x)h(y)$ 的参数导数为零，乘以二，得到

$$
J(x-y)\cdot[\nabla h(x)h(y)-h(x)\nabla h(y)]=0.
$$

在 $x,y\in U$ 处除以非零乘积，得 $J(x-y)\cdot[L(x)-L(y)]=0$。对于任意实 $v$，令 $x=y+t v$ 代入并除以 $t^2$，取 $t\to0$ 得 $Jv\cdot DL(y)v=0$。若矩阵为 $\begin{pmatrix}a&b\\c&d\end{pmatrix}$，取 $v=(1,0)$ 得 $c=0$，取 $v=(0,1)$ 得 $b=0$，取 $v=(1,1)$ 得 $a=d$。故 $DL=\lambda I$。

因为 $L$ 光滑，$\partial_2\lambda=\partial_2\partial_1 L_1=\partial_1\partial_2L_1=0$，同理 $\partial_1\lambda=0$。在连通球内 $\lambda$ 为常数，积分即 $L(x)=\lambda x+b$。因此

$$
\nabla\big[h(x)e^{-\lambda|x|^2/2-b\cdot x}\big]
=e^{-\lambda|x|^2/2-b\cdot x}[\nabla h(x)-(\lambda x+b)h(x)]=0.
$$

由连通性，括号所代表的函数为常数 $C\ne0$，故 $h(x)=Ce^{\lambda|x|^2/2+b\cdot x}$ 在 $U$ 上成立。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

令

$$
B=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix}.
$$

显然 $B^\mathsf T=-B$ 且 $B(1,1,1)^\mathsf T=0$，故 $e^{tB}$ 正交（求导 $(e^{tB})^\mathsf T e^{tB}$ 为零）并保持中心方向。它限制在二维正交补上为连续的一参数正交群，从恒等开始，故为旋转。因 $B(x,y,z)^\mathsf T=(y-z,z-x,x-y)^\mathsf T$，张量不变式关于 $t$ 在零的导数为

$$
(y-z)h'(x)h(y)h(z)+(z-x)h(x)h'(y)h(z)+(x-y)h(x)h(y)h'(z)=0.
$$

在三个点均位于非零区间 $U$ 时，除以因子乘积，得 $(y-z)L(x)+(z-x)L(y)+(x-y)L(z)=0$。固定任意两个不同的 $y,z\in U$，解关于 $L(x)$ 的方程，

$$
L(x)=L(y)+(x-y)\frac{L(z)-L(y)}{z-y}.
$$

故在整个区间内 $L(x)=\lambda x+b$。直接微分 $h(x)e^{-\lambda x^2/2-bx}$，由 $h'=Lh$ 得零导数，所以常值 $C\ne0$。因而 $h$ 在 $U$ 上为 $Ce^{\lambda x^2/2+bx}$。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

由第2题或第3题，平滑函数在实开集上有 $h(x)=Ce^{-a|x|^2+b\cdot x}$（$a=-\lambda/2$）。两侧延拓为复整函数，其中复平方表达为 $\sum_j z_j^2$。在该实开集中选一个小矩形，固定其他实坐标并对第一个变量用一元整函数恒等定理，再固定已有延拓的变量、对下一个变量重复，最终得到全域恒等。$h\in L^2$ 且 $C\ne0$，故 $\operatorname{Re}a>0$：否则若实部为负则平方模二次增长，等于零则模平方是实线性指数乘正常数，两者均不可积。

Gaussian Fourier 积分给

$$
\widehat h(\xi)=C_1 e^{-|\xi|^2/(4a)-i b\cdot\xi/(2a)}
$$

其中 $C_1\ne0$。可先对正实二次系数及实线性系数完成平方，再用全纯参数延拓；条件 $\operatorname{Re}a>0$ 确保积分绝对收敛及紧参数区间内支配。因 $\widehat h=e^{-\epsilon|\xi|^2}\widehat g$，得到

$$
\widehat g(\xi)=C_1 e^{-A|\xi|^2+B\cdot\xi},\qquad
A=1/(4a)-\epsilon,\quad B=-ib/(2a).
$$

由 Plancherel 知 $\widehat g\in L^2$，从相同的可积性检查推出 $\operatorname{Re}A>0$，不需要把增长的逆热乘子无条件施加于任意函数。然后对这个 Gaussian 作逆 Fourier（与正号变换只相差归一化及符号），得到几乎处处 $g(\xi)=C_0e^{-a_0|\xi|^2+b_0\cdot\xi}$，其中 $a_0=1/(4A)$，故 $\operatorname{Re}a_0>0$。逆变换常数非零，因为原函数非零。这完成从平滑函数向仅平方可积输入的反推。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

两种情形的尖锐亏损等于正的常数乘 $\|(I-P)g^{\otimes k}\|^2$。所以对非零极值，张量在全部碰撞旋转下不变。第1题的 Gaussian 平滑使该不变性保存并使因子成为非零整函数。在局部非零区域，第2、3题分别对相对二维旋转求导，证明平滑函数具有仿射对数导数。第4题利用整性和平方可积性得到全域复 Gaussian，再反卷积回原输入。于是必要条件为

$$
g(\xi)=C_0e^{-a_0|\xi|^2+b_0\cdot\xi},\qquad
C_0\ne0,\quad\operatorname{Re}a_0>0,\quad b_0\in\mathbb C^n
$$

（几乎处处）。充分性由其张量 $C_0^k e^{-a_0 s+b_0\cdot\zeta}$ 只依赖总动量和能量得到。进一步，频率平移 $\xi\mapsto\xi-\xi_0$ 在指数中仅增加线性项和常数，调制相位 $e^{i\ell\cdot\xi}$ 增加纯虚线性系数，二次相位 $e^{it_0|\xi|^2}$ 改变 $a_0$ 的虚部，均不损害 $\operatorname{Re}a_0>0$，所以这些全在已列极值族内。实正系数 Gaussian 和复相位都包括在内。

本证明适用于 $(n,k)=(1,3),(2,2)$，其关键是相对频率空间二维，角积分后密度无半径幂，尖锐亏损恰为同一正交投影的范数差。在其他维数或非整数临界指数，卷积与投影结构不能照搬，因而并未由此得到那些情形的全体极值结论。

</div>


## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

固定 $\omega_1$，令 $\omega_2$ 的极轴为 $\omega_1$，则球面面积对内积 $t$ 的推前为 $2\pi\,dt$。$r=|\omega_1+\omega_2|$ 满足 $r^2=2+2t$，从而 $dt=r\,dr$；再乘自由选择 $\omega_1$ 的面积 $4\pi$，得到半径质量 $8\pi^2r\,dr$，无端点原子。共同旋转使和向量方向均匀，故与 $r^2dr\,d\sigma(\widehat\zeta)$ 比较得密度

$$
C(\zeta)=\frac{2\pi}{r}1_{\{0<r<2\}}.
$$

对于给定 $\zeta$，$|\omega_1|=|\zeta-\omega_1|=1$ 推出 $\omega_1\cdot\zeta=r^2/2$，从而

$$
(\omega_1,\omega_2)=\left(\zeta/2+\sqrt{1-r^2/4}v,\quad
\zeta/2-\sqrt{1-r^2/4}v\right),\qquad v\perp\zeta,\ |v|=1 .
$$

严格地说，对固定半径的有序点对轨道，所有配置由共同旋转得到。用归一 Haar 群平均表示轨道上的平均，再按半径积分。群平均的和方向均匀，而固定和方向后的稳定子群对垂直圆传递，故条件分布为圆上的归一角度平均，记作 $P_\zeta$。于是对乘积测试的带权密度为 $C(\zeta)\int f_1f_2\,dP_\zeta$。连续测试决定有限测度，继而可推广至有界可测测试。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

令前两点按 $P_\zeta$、后两点按 $P_{-\zeta}$ 独立取样，再按 $C(\zeta)^2d\zeta$ 积分。这定义有限碰撞测度 $\mathscr C$，总质量

$$
\int C^2d\zeta=4\pi^2(4\pi)\int_0^2dr=32\pi^3.
$$

为证全置换对称性，取径向非负平滑近似恒等 $\rho_\epsilon$，在四点乘积面积上乘密度 $\rho_\epsilon(\sum_i\omega_i)$。每个近似测度全置换不变。对连续乘积测试 $\prod_i f_i(\omega_i)$，其积分等于 $\int G_{12}(\zeta)(G_{34}*\rho_\epsilon)(-\zeta)d\zeta$，其中 $G_{ij}=f_i\sigma*f_j\sigma$。两密度被常数倍 $C$ 控制，故在 $L^2$，近似恒等收敛与 Cauchy–Schwarz 给出极限 $\int G_{12}(\zeta)G_{34}(-\zeta)d\zeta$，恰为碰撞测度积分。取所有 $f_i=1$ 时，Cauchy–Schwarz 和 $\|\rho_\epsilon\|_1=1$ 还给近似测度总质量不超过 $\|C\|_2^2$；故可用连续乘积测试的有限线性组合一致逼近任意连续测试，将收敛和置换对称性传给极限。最后，由共同旋转不变性与球面面积唯一旋转不变概率，任一坐标边缘为 $32\pi^3\sigma/(4\pi)=8\pi^2\sigma$。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

若有一对 $(a_i,b_i)$ 同时为零，两边皆零。否则逐对除以 $\sqrt{a_i^2+b_i^2}$，因两端同次数齐次，只需证明归一情形。归一后的六项和为向量

$$
(a_1a_2,b_1b_2,a_1b_2+b_1a_2)
$$

与

$$
(b_3b_4,a_3a_4,a_3b_4+b_3a_4)
$$

的内积。第一向量范数平方为 $1+2a_1b_1a_2b_2\le3/2$，第二同理。故内积至多 $3/2$，六项平均至多 $1/4$，恰为归一后右端。若等号成立且四对均非零，范数估计须全部取等，所以每个 $a_i b_i$ 在归一化后等于 $1/2$，即每对两值相等。此条件也使六项平均恰好取等。

对非负有界球面 $f$，令 $a_i=f(\omega_i),b_i=f(-\omega_i)$。碰撞测度全置换对称性把 $J(f)=\int a_1a_2b_3b_4\,d\mathscr C$ 写成六项平均，再用上述不等式，即 $J(f)\le J(f_\star)$，其中 $f_\star^2=(f^2+f(-\cdot)^2)/2$。它的 $L^2$ 范数由面积测度反极点不变性保持。若 $f_\star$ 正且为常数，四对均非零在碰撞测度下几乎处处成立；积分取等强制点态代数等号，因单坐标边缘是 $8\pi^2\sigma$，推出 $f(\omega)=f(-\omega)$ 几乎处处。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

碰撞测度支撑于 $\sum_i\omega_i=0$ 且 $|\omega_i|=1$。将平方和展开：

$$
\sum_{j=2}^4|\omega_1+\omega_j|^2
=6+2\omega_1\cdot(\omega_2+\omega_3+\omega_4)
=6-2=4.
$$

对非负偶 $f$，其四个因子乘积直接给 $J(f)$ 的碰撞积分；将恒等式乘该乘积再积分，三个带权项因置换对称而相等。因此

$$
J(f)=\frac34\int|\omega_1+\omega_2|^2\prod_i f(\omega_i)d\mathscr C .
$$

按定义将前后对条件化；两次乘积平均因偶性相同，也是实数。二者之积乘 $C^2$ 就是 $|(f\sigma*f\sigma)(\zeta)|^2$，故
$J(f)=\frac34\int|\zeta|^2|(f\sigma*f\sigma)(\zeta)|^2d\zeta$。这里系数 $3/4$ 来自三个相等加权项与平方和常数四，而非估计误差。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

在条件圆概率上，

$$
(C\int f_1f_2\,dP_\zeta)^2
\le C^2\int f_1^2f_2^2\,dP_\zeta
$$

其中 $f_i$ 为非负有界输入。当两个输入均为 $f$ 时右端正是 $C(f^2\sigma*f^2\sigma)(\zeta)$。代入第4题式子，再用 $|\zeta|^2C(\zeta)=2\pi|\zeta|$，得

$$
J(f)\le \frac{3\pi}{2}\iint|\omega+\eta|f^2(\omega)f^2(\eta)
d\sigma(\omega)d\sigma(\eta).
$$

反转 $\eta$ 并使用 $f$ 的偶性，把加号改成减号。对任意复输入，首先有界截断其模；圆平均的三角不等式使模替换不减小 $J$，第3题的对称化也不减小 $J$，但二者均保持 $L^2$ 范数。对一般 $L^2$ 函数取保持相位的有界截断，模及其反极点二元范数均在 $L^2$ 收敛；第125章端点使延拓在 $L^4$ 收敛。平方模在 $L^1$ 收敛（Cauchy–Schwarz 估计平方差），距离核有界，所以相应二次型也收敛。由极限即得到一般输入的上界，以其反极点平均平方模代入距离二次型。

</div>

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

近零有 $0\le1-\cos(\xi\cdot z)\le|\xi|^2|z|^2/2$，乘 $|\xi|^{-4}$ 后是局部可积的 $|\xi|^{-2}$；远处则至多 $2|\xi|^{-4}$，三维径向积分 $\int_1^\infty2r^{-2}dr$ 有限。故

$$
I(z)=\int(1-\cos(\xi\cdot z))|\xi|^{-4}d\xi
$$

有限。旋转不变性给 $I(z)=I(|z|e_1)$；若 $|z|=r>0$，作 $\eta=r\xi$，分母从 $|\xi|^{-4}$ 产生 $r^4$，体积元产生 $r^{-3}$，故 $I(z)=rI(e_1)$。$I(e_1)$ 非负且在余弦严格小于一的某一开集有正积分，故严格正，定义 $c_0=1/I(e_1)>0$ 即得 $|z|=c_0 I(z)$。原点两端皆零。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

设 $\nu$ 有限、紧支撑、实且总质量零。先取全变差测度，使用 Tonelli 和第1题，

$$
\int\iint(1-\cos(\xi\cdot(x-y)))|\xi|^{-4}
d|\nu|(x)d|\nu|(y)d\xi
=c_0^{-1}\iint |x-y|\,d|\nu|(x)d|\nu|(y)<\infty.
$$

因此对符号测度适用绝对 Fubini。内层积分常数项为 $\nu(\mathbb R^3)^2=0$，余弦项为 $|\widehat\nu(\xi)|^2$，故

$$
\mathcal E(\nu)=-c_0\int|\widehat\nu(\xi)|^2|\xi|^{-4}d\xi\le0.
$$

若等号成立，$\widehat\nu$ 几乎处处为零；有限测度变换连续，故处处为零。任意紧支撑光滑 $\varphi$ 的 Fourier 反演为绝对积分，$\widehat\varphi$ 快速衰减且 $\nu$ 有限，交换积分得 $\int\varphi d\nu=0$。利用卷积平滑可将任意紧支撑连续测试一致逼近为紧支撑光滑函数，故 $\nu$ 对全部这些测试为零。由测度的唯一性 $\nu=0$，反向显然。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

由旋转不变性固定北极 $\omega$；以 $t=\omega\cdot\eta$ 积分，

$$
\int|\omega-\eta|d\sigma(\eta)=2\pi\int_{-1}^1\sqrt{2-2t}\,dt
=\frac{16\pi}{3}.
$$

故 $\mu_0=M\sigma/(4\pi)$ 的势在球面恒为 $4M/3$，能量为 $4M^2/3$。任何相同质量的非负球面测度 $\mu$ 可写成 $\mu_0+\nu$，其中 $\nu$ 紧支撑、实、有限且总质量零。能量展开的交叉项等于两倍恒势乘零质量，故

$$
\mathcal E(\mu)=4M^2/3+\mathcal E(\nu)\le4M^2/3.
$$

第2题等号刚性表明达到极大值当且仅当 $\nu=0$，即均匀分布。$M=0$ 时只有零非负测度，也符合结论。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

令 $g^2=(|f|^2+|f(-\cdot)|^2)/2$、$M=\|f\|_2^2$。第128章给 $J(f)\le(3\pi/2)\mathcal E(g^2\sigma)$，第3题将右边控制为 $(3\pi/2)(4M^2/3)=2\pi M^2$。于是

$$
\|Ef\|_4^4=(2\pi)^3J(f)\le16\pi^4\|f\|_2^4.
$$

取四次方根得常数 $2\pi$。对 $f=1$，卷积密度的平方积分为 $32\pi^3$，而 $\|1\|_2^4=(4\pi)^2$，比值 $J(1)/\|1\|_2^4=2\pi$，所以确实取等。也可将 $E1$ 在轴 $x/|x|$ 上直接积分：对 $r=|x|>0$，

$$
E1(x)=2\pi\int_{-1}^1e^{irt}dt=4\pi\frac{\sin r}{r},
$$

在 $r=0$ 时取连续值 $4\pi$。这确定了常数输入延拓的径向形状，并与卷积计算相符。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

若 $f\ne0$ 达到上界，链 $J(f)\le J(|f|)\le J(g)\le(3\pi/2)\mathcal E(g^2\sigma)\le2\pi M^2$ 每一项都取等。第3题严格性推出 $g^2=M/(4\pi)>0$ 几乎处处；这还蕴含 $|f|$ 本质有界，因为 $|f|^2\le2g^2$。于是第128章反极点的有界等号证明适用，并由其非零对条件和碰撞边缘刚性得到 $|f|(\omega)=|f|(-\omega)$。结合 $g^2$ 常值，$|f|=\sqrt{M/(4\pi)}$。非负输入本身就是该常数，反向由第4题成立。复相位例 $f(\omega)=c e^{ix_0\cdot\omega}$ 满足 $Ef(x)=cE1(x+x_0)$，平移的 $L^4$ 范数不变，且输入范数为 $|c|\|1\|_2$，故达到等号。这只证明给定相位族的充分性，不声称所有复相位均如此。

设 $\nu=g^2\sigma-M\sigma/(4\pi)$，第2、3题给 $\frac{4M^2}{3}-\mathcal E(g^2\sigma)=c_0\int|\widehat\nu|^2|\xi|^{-4}d\xi$，代入上述链并乘上 $(2\pi)^3$，得到

$$
16\pi^4M^2-\|Ef\|_4^4
\ge(2\pi)^3\frac{3\pi c_0}{2}
\int|\widehat\nu(\xi)|^2|\xi|^{-4}d\xi .
$$

右侧是对平均平方模分布的非负亏损控制，而不测量输入的复相位。

</div>


## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

对 $T_H$，固定 $\omega$ 的核绝对面积积分为 $C=2\pi\int_{-1}^1|H(t)|dt$，固定 $\eta$ 同样。Cauchy–Schwarz 给

$$
|T_H f(\omega)|^2\le C\int_{S^2}|H(\omega\cdot\eta)||f(\eta)|^2d\sigma(\eta).
$$

对 $\omega$ 积分并交换非负积分，得 $\|T_H f\|_2\le C\|f\|_2$。若 $Y\in\mathcal H_l$，将其对保持 $\omega$ 的旋转群平均，不改变核积分；此平均仍为次数 $l$ 的调和齐次多项式限制并关于轴旋转不变，故为 $t=\omega\cdot\eta$ 的多项式，满足 Legendre 方程。该次数的多项式解仅有一维，归一化为 $P_l(1)=1$；平均在极轴点值仍为 $Y(\omega)$，故等于 $Y(\omega)P_l(t)$。极坐标面积积分给

$$
T_H Y=2\pi Y(\omega)\int_{-1}^1H(t)P_l(t)dt.
$$

Legendre 正交性由自伴微分方程在端点 $1-t^2$ 消失的分部积分得到。用 Rodrigues 公式，$P_l$ 的首项系数为 $a_l=(2l)!/(2^l(l!)^2)$，其 $l$ 阶导数是 $l!a_l$。将 Rodrigues 表达代入一个因子，分部积分 $l$ 次，边界项均因 $(t^2-1)^l$ 的端点零点阶数而消失，于是

$$
\int_{-1}^1 P_l(t)^2dt
=\frac{a_l}{2^l}\int_{-1}^1(1-t^2)^l dt
=\frac{(2l)!}{2^{2l}(l!)^2}\frac{2^{2l+1}(l!)^2}{(2l+1)!}
=\frac2{2l+1}.
$$

其中积分数值由 Beta 积分或分部积分递推直接求得。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

对固定 $0<r<1$，生成函数可写成 $\sum_{j\ge0}r^jP_j(t)$，其 Taylor 收敛在 $t\in[-1,1]$ 上一致绝对（生成函数对于这些 $t$ 在复 $r$ 的单位圆内解析，在任意严格较小圆上一致有界）。乘 $P_l$ 积分，用第1题正交性，

$$
\int_{-1}^1(1-2rt+r^2)^{-1/2}P_l(t)dt=\frac{2r^l}{2l+1}.
$$

当 $r\ge1/2$，根号内 $(1-r)^2+2r(1-t)\ge1-t$，所以乘固定有界 $P_l$ 后受可积的 $(1-t)^{-1/2}$ 控制。令 $r\uparrow1$ 得 $I_l^-=\int (2-2t)^{-1/2}P_l(t)dt=2/(2l+1)$。由第1题球谐降维，逆弦长核本征值为 $\kappa_l^-=2\pi I_l^-=4\pi/(2l+1)>0$。正交分解中任意非零函数至少一项非零，故二次型严格正；每阶空间有限维且 $\sup_{l>n}\kappa_l^-\to0$，所以球谐有限秩截断在算子范数中逼近全算子，得紧性。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

由 $\sqrt{2-2t}=(2-2t)(2-2t)^{-1/2}$、第2题 $I_l^-=2/(2l+1)$ 及递推 $(2l+1)tP_l=(l+1)P_{l+1}+lP_{l-1}$，可知

$$
I_l^+=2I_l^--\frac{2}{2l+1}[(l+1)I_{l+1}^-+lI_{l-1}^-]
=\frac4{2l+1}\left(1-\frac{l+1}{2l+3}-\frac l{2l-1}\right)
=-\frac8{(2l-1)(2l+1)(2l+3)}.
$$

$l=0$ 时末项省略，数值仍相同。乘 $2\pi$ 得
$\kappa_l^+=-16\pi/((2l-1)(2l+1)(2l+3))$。具体 $l=0$ 时直接积分 $\int_{-1}^1\sqrt{2-2t}dt=8/3$，故 $\kappa_0^+=16\pi/3$。$l=1$ 时 $P_1(t)=t$，换元 $u=1-t$，积分 $\sqrt2\int_0^2(1-u)u^{1/2}du=8/3-16/5=-8/15$，乘 $2\pi$ 为 $-16\pi/15$，与通式吻合。所有 $l\ge1$ 的三个分母因子均正，故相应谱值严格负。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

对实均值零 $h\in L^2$，$h_0=0$，用第3题谱及球谐正交性，直接有

$$
-\langle K_+h,h\rangle
=16\pi\sum_{l\ge1}\frac{\|h_l\|_2^2}{(2l-1)(2l+1)(2l+3)}.
$$

系数为严格正且对 $l\ge1$ 与 $l^{-3}$ 双侧同阶；谱规范的 $(1+l(l+1))^{-3/2}$ 亦同阶，所以整个和与 $\|h\|_{H^{-3/2}}^2$ 双侧可比。若 $q\ge0$、$M=\int q$，分解 $q=M/(4\pi)+h$，均值零的 $h$ 与常数模式正交且 $K_+$ 保持模式，故能量交叉项零。常数能量为

$$
\kappa_0^+\|M/(4\pi)\|_2^2=(16\pi/3)\,(M^2/(4\pi))=4M^2/3.
$$

因此 $4M^2/3-\langle K_+q,q\rangle$ 恰为前述负阶能量和，$l\ge1$ 的投影正是 $q_l$，得到精确亏损。其高频权衰减，故例如在各高阶单模上单位 $L^2$ 范数的亏损趋零，不能用该二次型统一控制均值零密度的 $L^2$ 范数。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

令 $q=(|f|^2+|f(-\cdot)|^2)/2$，对于 $f\in L^4$，$q\in L^2$、$q$ 非负偶、积分 $M=\|f\|_2^2$。球谐次数 $l$ 在取负作用下变为 $(-1)^l$ 倍，故偶函数的奇数模式投影为零。第128章反极点对称及带权估计给 $J(f)\le(3\pi/2)\langle K_+q,q\rangle$。因 $2\pi M^2=(3\pi/2)(4M^2/3)$，第4题得

$$
2\pi M^2-J(f)\ge
(3\pi/2)\,16\pi\sum_{\substack{l\ge2\\l\mathrm{\ even}}}
\frac{\|q_l\|_2^2}{(2l-1)(2l+1)(2l+3)}.
$$

右边系数即 $24\pi^2$。这个亏损只测量反极点平均后的平方模分布；譬如 $f=ce^{ip\cdot\omega}$ 的 $q$ 是常数，不论 $p$ 取何值，右边都为零。甚至任意单位模相位代入时该右边亦零，所以只由此不能区分不同复相位的延拓能量，也不能证明全相位分类。

</div>

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

对于有界球面 $h$，密度推前给
$\int C D_h=\iint C(\omega+\eta)h(\omega)h(\eta)d\sigma^2$，其中 $C=2\pi/|\zeta|$ 在允许半径内，异常点对零测，绝对积分由逆弦长核每行有限积分保证。将 $\eta$ 反极点变换，得 $\int h KA h$。同理把其中一方 $h$ 改为常数 $1$，得 $\int C B_h=8\pi^2\int h$，因 $K1=8\pi^2$。

第一式用偶近似恒等 $\rho_\epsilon$ 处理：由 $B_h\in L^2$，$\int B_h\overline{B_h*\rho_\epsilon}\to\|B_h\|^2$。将两个卷积中的无权面积变量先求差，其推前为 $C$，准确得到

$$
\int B_h\overline{B_h*\rho_\epsilon}
=\iint h(\omega)\overline{h(\eta)}(C*\rho_\epsilon)(\omega-\eta)d\sigma^2 .
$$

为过极限，若 $|\zeta|\ge2\epsilon$，核平均至多 $4\pi/|\zeta|$；若 $|\zeta|<2\epsilon$，$\rho_\epsilon$ 上界为 $O(\epsilon^{-3})$，积分中的奇性区域包含于半径 $3\epsilon$ 球，故 $C*\rho_\epsilon\le C_0\epsilon^{-3}\int_{|u|\le3\epsilon}|u|^{-1}du=O(\epsilon^{-1})\le O(|\zeta|^{-1})$。非零、非反极点的点对上 $0<|\omega-\eta|<2$ 且密度连续，支配收敛得 $\|B_h\|_2^2=\int h\,\overline{Kh}$。

对一般 $L^2$，由锐延拓估计及 Plancherel、Hölder，$\|g\sigma*h\sigma\|_2\le\sqrt{2\pi}\|g\|_2\|h\|_2$，混合卷积连续；而 $K$ 之前已证在 $L^2$ 有界，反极点变换等距。这使上述三式由有界函数密度逼近传给全部 $L^2$。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

$h=a+ib$、$m_a=\int a$。由 $\|1+h\|_2^2=4\pi+2m_a+\|h\|_2^2$，范数项的常数为 $32\pi^3$、一次为 $32\pi^2m_a$、二次为 $16\pi^2\|h\|_2^2+8\pi m_a^2$。卷积 $C+2B_h+D_h$ 的平方中常数 $\|C\|_2^2=32\pi^3$、一次 $4\operatorname{Re}\int C B_h=32\pi^2m_a$ 与之抵消，二次为 $4\|B_h\|_2^2+2\operatorname{Re}\int C D_h$。第1题与球谐谱给

$$
\|B_h\|^2=\sum_l k_l(\|a_l\|^2+\|b_l\|^2),\quad
\operatorname{Re}\int C D_h=\sum_l(-1)^l k_l(\|a_l\|^2-\|b_l\|^2),\quad
k_l=\frac{8\pi^2}{2l+1}.
$$

因 $m_a^2=4\pi\|a_0\|^2$，代入亏损二次项后 $a_0,b_0$ 系数均零。对 $l\ge1$ 的实、虚系数分别为

$$
16\pi^2\left(1-\frac{2+(-1)^l}{2l+1}\right),\qquad
16\pi^2\left(1-\frac{2-(-1)^l}{2l+1}\right).
$$

$l=1$ 的实部系数 $32\pi^2/3$，虚部零；$l=2$ 分别为 $32\pi^2/5$、$64\pi^2/5$，后续 $l$ 递增时分数不超过 $3/(2l+1)\le3/7<3/5$，所以正系数中的最小值为 $32\pi^2/5$。零空间就是实虚常数和虚一次球谐 $\mathcal T=\{A+iB+ip\cdot\omega\}$。对实 Hilbert 内积正交于 $\mathcal T$ 的扰动，其 $a_0,b_0,b_1$ 全为零，故 $Q(h)\ge(32\pi^2/5)\|h\|^2$。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

在范数平方的四次展开中，二次之后仅剩 $8\pi m_a\|h\|^2+2\pi\|h\|^4$，且 $|m_a|\le\sqrt{4\pi}\|h\|$。在卷积平方中，二次之后仅剩 $4\operatorname{Re}\langle B_h,D_h\rangle+\|D_h\|^2$。由混合卷积界，$\|B_h\|\le \sqrt{2\pi}\|1\|_2\|h\|$、$\|D_h\|\le\sqrt{2\pi}\|h\|^2$，故这些项分别为 $O(\|h\|^3)$、$O(\|h\|^4)$。因此存在与 $h$ 无关的 $C>0$ 使

$$
|\mathfrak D(1+h)-Q(h)|\le C(\|h\|^3+\|h\|^4).
$$

选 $\delta>0$ 使 $C(\delta+\delta^2)\le16\pi^2/5$。若 $\|h\|\le\delta$ 且 $h\perp\mathcal T$，则第2题严格谱隙给
$\mathfrak D(1+h)\ge(32\pi^2/5-16\pi^2/5)\|h\|^2=(16\pi^2/5)\|h\|^2$。这里所有范数只需球面 $L^2$，不需逐点小扰动。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

定义 $h=e^{-s-it-ip\cdot\omega}f-1$，实参数 $s,t,p_1,p_2,p_3$；为使与零空间正交，设其五个实矩条件

$$
\int\operatorname{Re}h=0,\quad
\int\operatorname{Im}h=0,\quad
\int\omega_i\operatorname{Im}h=0\ (1\le i\le3).
$$

记这些条件的左端组成 $\Phi$。指数乘子及其任意有限阶参数导数在紧球面上统一有界，且对参数连续，故作为 $L^2$ 乘子光滑；矩泛函是连续实线性泛函，所以 $\Phi$ 对复 $L^2$ 的实 Banach 变量及有限维参数光滑。基点 $(1,0,0,0)$ 有 $\Phi=0$，参数变化给 $dh=-ds-i dt-i dp\cdot\omega$。因为 $\int1=4\pi,\int\omega_i=0,\int\omega_i\omega_j=(4\pi/3)\delta_{ij}$，参数 Jacobian 的矩阵就是 $\operatorname{diag}(-4\pi,-4\pi,-4\pi/3,-4\pi/3,-4\pi/3)$，可逆。由隐函数定理，对于 $f$ 在 $L^2$ 的某个邻域中，存在唯一足够小且连续依赖 $f$ 的参数，使五式成立。由此得到 $f=e^{s+it+ip\cdot\omega}(1+h)$，且 $h\perp\mathcal T$、$f\to1$ 时 $h\to0$。所以已消除了复常数倍与三个空间平移相位的一阶退化方向。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

空间平移相位满足 $E(e^{ip\cdot\omega}f)(x)=Ef(x+p)$，所以保持 $L^4$ 延拓范数和输入 $L^2$ 范数；乘复常数 $c$ 则使两四次项均乘 $|c|^4$。由第4题，对于 $f$ 足够接近一，有 $f=c e^{ip\cdot\omega}(1+h)$，$|c|$ 足够接近一、$h$ 小且垂直零空间。第3题给

$$
\mathfrak D(f)=|c|^4\mathfrak D(1+h)
\ge\frac{16\pi^2}{5}|c|^4\|h\|^2 .
$$

而 $c e^{ip\cdot\omega}\in\mathcal M$，所以 $\operatorname{dist}(f,\mathcal M)\le|c|\|h\|$。在一个足够小邻域内 $|c|\ge1/2$，故 $\mathfrak D(f)\ge c_*\operatorname{dist}(f,\mathcal M)^2$ 对某个正常数成立。

对任意 $c_0\ne0,p_0$，如 $\|f-c_0e^{ip_0\cdot\omega}\|\le |c_0|\delta_*$，令 $g=e^{-ip_0\cdot\omega}f/c_0$，则 $\|g-1\|\le\delta_*$。相位乘法和非零复数倍使 $\mathcal M$ 双射到自身，因此 $\operatorname{dist}(f,\mathcal M)=|c_0|\operatorname{dist}(g,\mathcal M)$；亏损乘 $|c_0|^4$，遂得 $\mathfrak D(f)\ge c_*|c_0|^2\operatorname{dist}(f,\mathcal M)^2$。该结论只需靠近已知极值族，证明其局部平方稳定性；在远离此族的区域是否尚有极值函数、极小序列是否必靠近此族，都不能直接从局部隐函数及谱隙推出。

</div>

## 第一百三十二章

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

第129章给 $|f|$ 为正常数，除以该常数使 $|f|=1$。第128章的条件圆分解将 $J(f)$ 写成 $\int C(s)^2|b(s)|^2d^3s$，其中 $b(s)=\int f(\omega)f(\eta)dP_s$，且 $C(s)=2\pi/|s|$ 在 $0<|s|<2$ 上。两点面积乘积的推前有密度 $C(s)$，所以原来的模一条件几乎处处传到条件圆。于是 $|b|\le1$，等号给 $\int C^2(1-|b|^2)=0$，故 $|b|=1$ 几乎处处。对条件圆，乘积的均方偏差恰等于 $1-|b|^2$，所以再用两点面积乘积的推前密度 $C(s)$（不是四点碰撞密度 $C(s)^2$）积分得

$$
\int_{S^2\times S^2}|f(\omega)f(\eta)-b(\omega+\eta)|^2d\sigma(\omega)d\sigma(\eta)=0.
$$

因此乘积函数方程是面积乘积几乎处处成立。两个密度在 $0<|s|<2$ 都严格正而有限，故二者所涉及的例外集一致；边界没有两点和质量。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

叉积分别垂直于 $\omega,\eta$，故 $V$ 切向；两分量和为零，流 $\Phi_t$ 保持两点和。固定另一变量时，每一分量均生成球面刚性旋转，旋转保持球面积，因而该分量关于自身变量的散度为零。乘积流形的总散度是二者之和，也为零。由体积 Jacobian 演化式 $\dot J_t=(\operatorname{div}V)\circ\Phi_t\,J_t$、$J_0=1$，流保面积乘积，故零测集的原像仍为零测集。设 $F=f(\omega)f(\eta)$，解答1中函数方程及保和性使固定 $t$ 时 $F\circ\Phi_t=F$ 几乎处处。于是对光滑测试 $\varphi$，变元替换得 $\int F\,\varphi\circ\Phi_t=\int F\varphi$。在紧流形上测试及其导数一致有界，$F$ 有界，所以对 $t$ 在零点求导给 $\int F V\varphi=0$。由散度零，这正是 $VF=0$ 的分布定义。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

由叉积三重积，$V=-\sum_j\eta_jL_j^{(\omega)}-\sum_j\omega_jL_j^{(\eta)}$。对 $F=f\otimes f$ 应用该恒等式（各项导数只作用一个变量），得 $VF=0$ 等价于

$$
\sum_j W_j(\omega)\eta_j f(\eta)+\sum_j\omega_j f(\omega)W_j(\eta)=0 .
$$

以第二个变量的光滑函数 $q$ 测试，得到 $A(q)^TW=-f D(q)^T\omega$，其中 $A(q)=\int \eta f(\eta)q(\eta)d\sigma$、$D(q)=\langle W,q\rangle$。若这些 $A(q)$ 不能张成三维复空间，取非零 $z$ 消去它们，得 $(z\cdot\eta)f(\eta)$ 对每个光滑测试为零，所以该有界函数几乎处处为零。$|f|=1$ 推出连续函数 $z\cdot\eta$ 几乎处处为零，进而处处为零，代入坐标基得 $z=0$，矛盾。故可选三个测试组成可逆矩阵 $R$（各行为 $A(q_i)^T$）。记 $Q$ 各行为 $D(q_i)^T$，解线性系统得 $W=fM\omega$，$M=-R^{-1}Q$ 为常矩阵。这时弱导数有明确的有界函数代表。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

把 $W=fM\omega$ 代回张量等式，两个分布都由有界函数表示。除去模一的 $f(\omega)f(\eta)$，得到

$$
0=\eta^TM\omega+\omega^TM\eta
=\eta^T(M+M^T)\omega .
$$

左端连续且几乎处处零，所以选 $\eta,\omega$ 为任意两坐标基得 $M+M^T=0$。任意三维复反对称矩阵可写 $M\omega=\omega\times a$，其中 $a$ 固定。于是 $L_j f=f L_j(a\cdot\omega)$，对光滑乘子用分布乘积法则得 $L_j(e^{-a\cdot\omega}f)=0$。在球面每个小坐标片，两个线性独立的旋转向量场构成切空间标架，所以所有坐标偏导算子是它们的光滑系数线性组合；按散度形式的弱导数定义，该组合对分布也成立。除去局部的光滑正面积密度，可知两个普通坐标分布偏导都为零。卷积平滑后梯度为零，在较小连通坐标球上为常数，取局部 $L^1$ 极限后仍几乎处处常数。坐标球重叠加连通性得全局一个常数，故 $f=\gamma e^{a\cdot\omega}$。由模一，$|\gamma|e^{\operatorname{Re}a\cdot\omega}=1$ 处处，对反极点比较得 $\operatorname{Re}a=0$、$|\gamma|=1$。恢复归一前的模，$f=c e^{ip\cdot\omega}$，$p$ 实向量、$c\ne0$。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

第129章给常数是极值，延拓 $E(ce^{ip\cdot\omega})(x)=cE1(x+p)$，所以所有平面波相位函数是极值；解答4证明无其他。若 $ce^{ip\cdot\omega}=c'e^{iq\cdot\omega}$ 且非零，连续性使几乎处处等式处处成立，实函数 $(p-q)\cdot\omega$ 的值落于某个离散等差集合，球面连通性使其为常数；比较 $\omega,-\omega$ 得常数零，因此 $p=q,c=c'$。

两单位模相位的内积为 $\int e^{i(p-q)\cdot\omega}d\sigma$。令 $r=|p-q|>0$，旋转 $p-q$ 到第三坐标轴后，面积元 $2\pi\,dt$，$-1<t<1$，给

$$
\int e^{i(p-q)\cdot\omega}d\sigma
=2\pi\int_{-1}^1 e^{irt}dt=4\pi\frac{\sin r}{r}.
$$

故相距很远的相位内积趋零；相应差的平方范数趋 $8\pi$。例如取 $p_j=j\pi e_1$，任何不同两项内积精确为零，所以这些同范数极值在 $L^2$ 中无 Cauchy 子列，极值族不紧。

</div>

## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

第128–129章不等式链为 $J(f)\le J(F)\le J(g)\le(3\pi/2)\mathcal E(q\sigma)\le2\pi M^2$，依次相减并求和就是四项精确分解，各项非负。对有界输入在条件圆记 $H=f(\omega)f(\eta)$，$d=\mathbb E|H|$、$b=\mathbb E H$，条件卷积核给第一差为 $\int C^2(d^2-|b|^2)$。独立条件副本满足 $d^2=\mathbb E|H||H'|$、$|b|^2=\mathbb E\operatorname{Re}(H\overline{H'})$；写 $H=|H|Z,H'=|H'|Z'$，差便是 $\frac12\mathbb E(|H||H'||Z-Z'|^2)$。单位模时 $F=g=1$，锐上界等于 $J(1)$，所以其他三项差全为零；且条件均方差 $\mathbb E|H-b|^2=1-|b|^2$。因此

$$
\int_{S^2\times S^2}|H-b(\omega+\eta)|^2d\sigma^2
=\int C(s)(1-|b(s)|^2)d^3s
\le \pi^{-1}\int C(s)^2(1-|b(s)|^2)d^3s
=\mathfrak D(f)/\pi ,
$$

因为 $C\ge\pi$ 于允许的两点和内。这是准确的均方近函数方程，不直接给近线性相位的距离。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

归一每一非零对 $(a_i,b_i)$ 使其平方和为一，令 $\epsilon_i=(a_i-b_i)^2=1-2a_ib_i$。第128章用于六项和的两个向量的范数平方为 $1+2a_1b_1a_2b_2$ 和 $1+2a_3b_3a_4b_4$。利用 $\epsilon_i\in[0,1]$，第一项为 $3/2-(\epsilon_1+\epsilon_2-\epsilon_1\epsilon_2)/2\le3/2-(\epsilon_1+\epsilon_2)/4$，第二项同样。范数乘积不超过两平方范数的算术平均，故六项和不超过 $3/2-\sum_i\epsilon_i/8$。除以六，恢复原每对的尺度 $\sqrt2g_i$，其乘积是 $4\prod_i g_i$，所以逐点亏损至少 $\frac1{12}\prod_i g_i\sum_i\epsilon_i$。当 $0<a\le g\le b$ 时，$\prod_i g_i\ge a^4$ 且 $\epsilon_i\ge(F(\omega_i)-F(-\omega_i))^2/(2b^2)$。四点测度的每个边缘为 $8\pi^2\sigma$，故积分下界为

$$
\frac1{12}\frac{a^4}{2b^2}(4)(8\pi^2)\|F-F(-\cdot)\|_2^2
=\frac{4\pi^2a^4}{3b^2}\|F-F(-\cdot)\|_2^2.
$$

这里正常数下界依赖 $g$ 不退化；若允许 $g$ 同时趋零或无统一上界，不能用此常数直接控制奇模差。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

第130章的谱亏损权与 $(1+l(l+1))^{-3/2}$ 在 $l\ge1$ 同阶，故 $\|q-q_0\|_{H^{-3/2}}^2\le C_0^2\mathfrak D$。设 $r=q-q_0$、$\alpha=2s/(2s+3)$。对每个 $l$，把 $\|r_l\|_2^2$ 写成 $[(1+l(l+1))^{-3/2}\|r_l\|_2^2]^\alpha[(1+l(l+1))^s\|r_l\|_2^2]^{1-\alpha}$；两权指数相抵消。对级数用 Hölder 及开平方给 $\|r\|_2\le\|r\|_{H^{-3/2}}^\alpha\|r\|_{H^s}^{1-\alpha}\le C_0^\alpha B^{1-\alpha}\mathfrak D^{\alpha/2}$。逆三角不等式给 $\big|\|(F,F(-\cdot))/\sqrt2\|-\|(F,F)/\sqrt2\|\big|\le|F-F(-\cdot)|/\sqrt2$，即 $|g-F|$ 的上界。再有 $|g-\sqrt{q_0}|\le |r|/\sqrt{q_0}$。结合解答2及三角不等式，

$$
\|F-\sqrt{q_0}\|_2\le
\frac{\sqrt3 b}{2\sqrt2\pi a^2}\mathfrak D^{1/2}
+\frac{C_0^\alpha}{\sqrt{q_0}}B^{1-\alpha}\mathfrak D^{\alpha/2}.
$$

两个指数分别为 $1/2$ 与 $s/(2s+3)$，所以正阶正则性提供了强范数模信息，而没有假设距离核的负阶亏损本身足够强。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

对 $f\in K_{s,B}$，高于阶数 $N$ 的球谐尾部平方和至多 $B^2(1+(N+1)(N+2))^{-s}$。任给序列，对有限维的低阶投影应用有界序列紧性，逐次抽取子列并取对角；每个有限投影收敛，一致尾界再使整个对角子列在 $L^2$ 中 Cauchy。其强极限仍有单位范数，而每个有限正阶谱平方和不超过 $B^2$，取上确界知极限仍在 $K_{s,B}$，所以紧。因 $\mathfrak D$ 连续，第132章给零亏损点恰属于 $\mathcal M$。对单位范数 $f$ 若距离 $d_f<\epsilon$，选 $ce^{ip\cdot\omega}$ 距离小于 $2\epsilon$，取 $\epsilon\le1/4$，得 $|c|\sqrt{4\pi}>1/2$。再取 $2\epsilon<\delta_*/(2\sqrt{4\pi})$，即可应用第131章局部界：

$$
\mathfrak D(f)\ge c_* |c|^2 d_f^2\ge c_*d_f^2/(16\pi).
$$

若 $d_f\ge\epsilon$，该子集因距离函数连续而紧，且没有零亏损点，非空时 $\mathfrak D$ 有正最小值 $\kappa$。又 $0\in\mathcal M$ 给 $d_f\le1$，所以 $\mathfrak D(f)\ge\kappa d_f^2$。取两常数较小者（远部分为空仅用近部分）即得结论。紧性只保证 $\kappa>0$，不提供其显式数值。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

设 $N=\|f\|_2>0$。若 $\|f\|_{H^s}\le BN$，则 $f/N$ 属于归一类。由于 $\mathcal M$ 是复标量倍封闭的锥且线性相位乘子将它双射自身，

$$
\mathfrak D(f)=N^4\mathfrak D(f/N),\quad
\operatorname{dist}(f,\mathcal M)=N\operatorname{dist}(f/N,\mathcal M).
$$

故解答4给 $\mathfrak D(f)\ge c_{s,B}N^2\operatorname{dist}(f,\mathcal M)^2$。若 $e^{-ip\cdot\omega}f/N$ 而非 $f/N$ 满足正则性界，同样应用，因为两个量对相位乘子均不变。

相位逃逸的例子 $f_p=e^{ip\cdot\omega}/\sqrt{4\pi}$ 虽不具紧性却已经在 $\mathcal M$ 内，距离和亏损都为零。为了证明它弱趋零，先取固定阶数的球谐 $Y$。对每个 $p$ 选旋转将其移到第三坐标轴，旋转后的 $Y$ 在同一有限维球谐空间，基系数一致有界。对该空间每个固定光滑基函数 $Y_j$，球面纬度坐标给

$$
\int e^{i|p|\omega_3}\overline{Y_j(\omega)}d\sigma
=\int_{-1}^1 e^{i|p|t}\int_0^{2\pi}
\overline{Y_j(\sqrt{1-t^2}\cos\phi,\sqrt{1-t^2}\sin\phi,t)}\,d\phi\,dt\to0
$$

由一维 Riemann–Lebesgue 引理，该内层平均有界可积。有限维系数有界即给任意原固定球谐的振荡积分趋零；由球谐有限和在 $L^2$ 稠密及序列单位范数，得全体 $L^2$ 测试下的弱零极限。不能有正阶有界子列，否则紧性给强极限，而弱极限只能为零，与单位范数矛盾。故无额外正则性的任意近极值序列还需相位调参后的紧性或直接统一距离估计，不能由本章结论自动推出。

</div>

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

若 $a=0$ 则 $\sum_{t\in\mathbb F_p}\chi(at)=p$；否则 $\chi(a)\ne1$ 且 $\chi(a)^p=1$，由等比和得零。多维按坐标乘得 $\sum_\xi\chi(\xi\cdot(x-y))=p^d 1_{\{x=y\}}$。将 $\widehat h$ 定义代入反演式的右端，利用这个和恰消去非对角项，得到 $h(x)$。平方范数同样展开：

$$
\sum_\xi|\widehat h(\xi)|^2
=\sum_{x,y}h(x)\overline{h(y)}\sum_\xi\chi(\xi\cdot(x-y))
=p^d\sum_x|h(x)|^2.
$$

抛物线测度的每点权为 $1/p$，故 $\|f\|_{2,\sigma}^2=p^{-1}\sum|f|^2$，延拓含 $p^{-1}$ 因子。目标 $\mathbb F_p^2$ 的计数四次范数没有附加 $p^{-2}$。若目标改为概率四次范数，四次和要除以 $p^2$，范数和相应延拓常数乘 $p^{-1/2}$。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

若 $u+v=s,u^2+v^2=q$，因 $2$ 可逆，$uv=(s^2-q)/2$。所以 $u,v$ 是首一二次式 $X^2-sX+(s^2-q)/2$ 的两根，根的重数准确决定唯一无序点对。若它们不同则有两个有序点对，若相等只有一个；无根则无合法点对。展开四个 $p^{-1}$ 的延拓因子并对 $x,t$ 求和，由正交分别给 $p$ 与守恒等式，因而

$$
\|Ef\|_4^4=p^{-2}\sum_{\substack{u+v=u'+v'\\u^2+v^2=u'^2+v'^2}}
f(u)f(v)\overline{f(u')f(v')}.
$$

对每个有序 $(u,v)$，$u\ne v$ 时恰有两种 $(u',v')$，且乘积相同，贡献 $2|f(u)|^2|f(v)|^2$；$u=v$ 时仅一次。故结果等于 $p^{-2}[2(\sum|f|^2)^2-\sum|f|^4]$，相位恰好消失。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

令 $M=\|f\|_{2,\sigma}^2$，Cauchy–Schwarz 给 $\sum|f|^4\ge p^{-1}(\sum|f|^2)^2=pM^2$，取等当且仅当平方模恒定。代入解答2，得 $\|Ef\|_4^4\le(2-1/p)M^2$，常数输入达到，故锐利。由于原式相位完全不出现，所有非零恒定模 $a>0$ 的复函数都是极值，并无额外相位限制。亏损

$$
\mathfrak D=p^{-2}(\sum|f|^4-pM^2)=p^{-2}\sum_u(|f(u)|^2-M)^2.
$$

若 $M>0$，在每个非零值取同一相位、改模为 $\sqrt M$，零点随意补单位相位，构造极值 $g$。由于 $||f|-\sqrt M|\le||f|^2-M|/\sqrt M$，有 $\|f-g\|_{2,\sigma}^2\le p\mathfrak D/M$，所以到极值族距离不超过该上界。这个量明确含 $p$，没有提供关于 $p$ 一致的稳定性常数。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

平方展开 $\|Ef\,Eg\|_2^2$ 同样受两个守恒量限制，每个不同无序点对的纤维和为 $f(u)g(v)+f(v)g(u)$，而重根点对的纤维和为 $f(u)g(u)$。故

$$
p^2\|Ef\,Eg\|_2^2=
\sum_u|f(u)g(u)|^2+\sum_{\{u,v\},\,u\ne v}|f(u)g(v)+f(v)g(u)|^2 .
$$

将不同点对的平方两项与对角合并，得到 $(\sum|f|^2)(\sum|g|^2)$；交叉项恰为 $\sum_{u\ne v}f(u)\overline{g(u)}\overline{f(v)}g(v)=|\sum f\overline g|^2-\sum|f|^2|g|^2$。除以 $p^2$ 给

$$
\|Ef\,Eg\|_2^2=\|f\|_{2,\sigma}^2\|g\|_{2,\sigma}^2+
|\langle f,g\rangle_\sigma|^2-p^{-2}\sum|f|^2|g|^2 .
$$

若两支撑不交，最后两项皆为零，开平方即精确乘积，不需要再引入任意域距离的概念。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

当 $t=0$，$E1(x,0)=p^{-1}\sum_u\chi(xu)=1_{\{x=0\}}$。若 $t\ne0$，记 $S=\sum_u\chi(tu^2+xu)$，则

$$
|S|^2=\sum_{h,v}\chi(th^2+xh)\chi(2thv).
$$

这里用 $h=u-v$；对 $h\ne0$，内层和为零，$h=0$ 的内层和为 $p$，故 $|S|=\sqrt p$。于是 $|E1(x,t)|=p^{-1/2}$ 对全部 $x$ 与 $t\ne0$ 成立，四次和为 $1+p(p-1)p^{-2}=2-1/p$。对于二维参数 $u,v$，固定和 $s$ 后置 $u=s/2+w,v=s/2-w$，二次和只给 $w\cdot w$ 的值，不再确定两个根。纤维可能有整个有限域圆的多个点，故不能把一维参数的唯一无序点对直接推广过去。

</div>

## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

对 $p\equiv3\bmod4$，若 $z^2=-1$，则 $z^{p-1}=-1$ 与 Fermat 小定理矛盾。所以 $x^2+y^2=0$ 时，若 $y\ne0$ 就会产生 $(x/y)^2=-1$，否则 $x=0$，故零圆仅含零向量。对 $r\ne0$，令二次字符为 $\eta$。计算满足 $z^2=x^2-r$ 的解数：每个 $x$ 可选 $1+\eta(x^2-r)$ 个 $z$，而等式亦为 $(x-z)(x+z)=r$，非零第一因子有 $p-1$ 种，第二因子唯一，并由 $2$ 可逆确定 $x,z$。故

$$
\sum_x\eta(x^2-r)=-1,\qquad
\#\{(x,y):x^2+y^2=r\}=p+\sum_x\eta(r-x^2)=p+1.
$$

最后用 $\eta(-1)=-1$。在 $p\equiv1\bmod4$ 中，$\eta(-1)=1$（由乘法群的循环性），取 $\iota^2=-1$，零圆为 $(x-\iota y)(x+\iota y)=0$ 的两条相异直线之并，故大小 $2p-1$，非零圆的同样字符计算给 $p-1$。因此纤维计数结构发生实质变化。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

在给定 $s=u+v,q=Q(u)+Q(v)$ 时置 $w=u-s/2$，则 $v=s/2-w$，故二次守恒等价于 $Q(w)=q/2-Q(s)/4$。解答1证明大小一恰是 $w=0$，其他纤维均有 $p+1$ 个点对。目标空间有三个有限域坐标，字符正交贡献 $p^3$，而四个延拓因子每个含 $p^{-2}$，所以

$$
J(f)=p^{-5}\sum_{s,q}|A_f(s,q)|^2.
$$

纤维 Cauchy–Schwarz 给非对角点对权 $p+1$、对角权一，因此上界为 $p^{-5}[(p+1)(\sum|f|^2)^2-p\sum|f|^4]$。令 $M=p^{-2}\sum|f|^2$，由 $\sum|f|^4\ge p^2M^2$，得 $J(f)\le(1+1/p-1/p^2)M^2$。取常数输入时所有纤维乘积恒定且模常数，故锐利。将总亏损写为先减上述带权上界、再减实际 $J$，得到

$$
\mathfrak D(f)=p^{-4}\sum_u(|f(u)|^2-M)^2+
p^{-5}\sum_{s,q}\left[|\mathcal F(s,q)|\sum_{\mathcal F(s,q)}|f(u)f(v)|^2-|A_f(s,q)|^2\right].
$$

第一项非负，第二项每个纤维是 Cauchy–Schwarz 差，均非负（也等于纤维大小平方乘条件方差）。零亏损恰强制模常数及每个纤维乘积恒定，反向也充分。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

非零极值的模为正常数，除以 $f(0)$ 后 $\zeta(0)=1$ 且 $|\zeta|=1$。若 $v\cdot w=0$，$(x,x+v+w)$ 与 $(x+v,x+w)$ 的和相同，二次和差为 $2v\cdot w=0$，由解答2纤维乘积恒定给

$$
\zeta(x)\zeta(x+v+w)=\zeta(x+v)\zeta(x+w).
$$

取 $x=0,v=(a,0),w=(0,b)$，得 $\zeta(a,b)=g(a)h(b)$，$g(a)=\zeta(a,0)$、$h(b)=\zeta(0,b)$。取 $v=(1,1),w=(1,-1)$、$x=(a,b)$，得

$$
g(a)g(a+2)h(b)^2=g(a+1)^2h(b+1)h(b-1).
$$

模一保证每个值非零，故 $\frac{g(a)g(a+2)}{g(a+1)^2}=\frac{h(b+1)h(b-1)}{h(b)^2}$。两边独立依赖 $a,b$，对于所有 $a,b$ 都等式成立，所以各为同一常数 $C$，且其模为一。右侧移一格即得到 $h$ 与 $g$ 相同的循环二阶比值条件。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

将 $g$ 视为整数上的 $p$ 周期模一函数且 $g(0)=1$。定义 $l_j=g(j+1)/g(j)$，二阶比值条件化为 $l_{j+1}=C l_j$，递推即 $l_j=g(1)C^j$，从而 $g(j)=g(1)^jC^{j(j-1)/2}$。由于 $l_p=l_0$ 有 $C^p=1$；再由 $g(p)=1$、$p$ 奇使 $p(p-1)/2$ 为 $p$ 的倍数，得 $g(1)^p=1$。于是 $C=\chi(2A)$、$g(1)=\chi(A+B)$ 对唯一 $A,B\in\mathbb F_p$，所以 $g(j)=\chi(Aj^2+Bj)$。函数 $h$ 具有同一 $C$，故 $h(j)=\chi(Aj^2+Dj)$，二次系数相同。恢复归一化，极值恰写为 $f(u)=c\chi(AQ(u)+b\cdot u)$，$c\ne0,b=(B,D)$。反向检验：平方模恒定，纤维上的乘积为 $c^2\chi(Aq+b\cdot s)$，因此解答2两个亏损项都为零。若两组参数产生同一非零函数，代入零得 $c$ 相同；再由字符的核仅零，二次线性多项式差在每个点为零。对坐标基的正负取值相加相减，利用 $2$ 可逆给二次系数和各个线性系数差皆零，故参数唯一。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

对 $f=1$，$t=0$ 时由两维字符正交有 $E1(x,0)=1_{\{x=0\}}$。若 $t\ne0$，二次指数和沿两个坐标分解为两个一维 Gauss 和的乘积，每个模为 $\sqrt p$，而延拓的前因子为 $p^{-2}$，所以 $|E1(x,t)|=1/p$。故四次和恰为 $1+p^2(p-1)/p^4=1+1/p-1/p^2$，验证锐常数。另取固定 $p$ 的任意单位范数近极值序列 $f_j$，其处于有限维复函数空间的单位球面，此集合紧。若到极值族的距离不趋零，就存在具有严格正距离下界的子列；再由紧性抽强收敛子列 $f_{j_k}\to f_\infty$，范数仍为一、亏损由有限阶多项式连续性趋零，故 $f_\infty$ 属于解答4完整极值族。这与正距离下界矛盾。因此距离趋零。这一论证依赖固定维数 $p^2$，不能为变化的素数序列提供统一的相位稳定性常数。

</div>


## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

在大小为 $n$ 的纤维，$\mathcal P F$ 为平均 $\bar F$，故 $\sum|F-\bar F|^2=\sum|F|^2-|\sum F|^2/n$。乘权 $p^{-5}n$ 再求和，得正文的投影平方；每个纤维权重恒定，常数与零平均向量正交，故这是正交投影。第135章的第一项 $p^{-4}\sum_u(|f(u)|^2-\|f\|_2^2)^2$ 正是 $p^{-2}\||f|^2-\|f\|_2^2\|_2^2$，另一项由投影公式等于 $\|\mathcal R(f\otimes f)\|_{\mathcal H}^2$。由投影压缩和纤维权不超过 $p+1$，

$$
\|\mathcal R(f\otimes g)\|_{\mathcal H}^2\le
p^{-5}(p+1)\sum_{u,v}|f(u)|^2|g(v)|^2
=(1+1/p)\|f\|_2^2\|g\|_2^2 .
$$

平方根即所需双线性界。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

平移 $u,v$ 同时加 $z$，守恒量 $s=u+v$ 变为 $s+2z$，二次和 $q$ 变为 $q+2z\cdot(u+v)+2Q(z)=q+2z\cdot s+2Q(z)$。所以每纤维双射到一个同大小的新纤维，保持权重及纤维平均，故相应平移算子是加权 Hilbert 空间的酉算子且与 $\mathcal R$ 交换。显然 $L\chi_k$ 在点对平移下乘以 $\chi(k\cdot z)$，所以 $\mathcal R L\chi_k$ 也具有此特征值。若 $k\ne k'$，取使 $\chi((k-k')\cdot z)\ne1$ 的 $z$，则由酉性两像的内积乘以该非平凡相位后必须保持不变，故内积为0。常数模式的像被 $\mathcal R$ 消去，因为 $L1=2$ 为纤维常数。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

$k\ne0$ 时均匀字符和为0，每点模为1，所以 $\sum_{u,v}|L\chi_k(u,v)|^2=2p^4$，对角项 $\sum_u|L\chi_k(u,u)|^2=4p^2$。权重非对角为 $p+1$、对角为1，故总权项 $p^{-5}[(p+1)2p^4-p\cdot4p^2]=2+2/p-4/p^2$。另一方面对给定纤维，参数 $w$ 的圆为 $Q(w)=r$，由 $w\mapsto-w$ 对称性，$\sum_\mathcal F L\chi_k=2\chi(k\cdot s/2)B_k(r)$。对 $r$ 作 Fourier 正交计算

$$
\sum_r|B_k(r)|^2=p^{-1}\sum_t\left|\sum_w\chi(k\cdot w+tQ(w))\right|^2.
$$

$t=0$ 项为0；$t\ne0$ 时，两个独立一维 Gauss 和大小都为 $\sqrt p$，其乘积平方模为 $p^2$，故总值 $p(p-1)$。每个 $s$ 的纤维 $q$ 与 $r$ 一一对应，因此扣去的平方项为 $p^{-5}\cdot4p^2\cdot p(p-1)=4/p-4/p^2$。差值为 $2-2/p$。对不同非零字符由解答2正交，Parseval 应用到任意 $h$ 的均值零部分，得到 $\|\mathcal RLh\|_{\mathcal H}^2=(2-2/p)\|h-\bar h\|_2^2$。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

$\|1+\epsilon h\|_2^2=1+2\epsilon\operatorname{Re}\bar h+\epsilon^2\|h\|_2^2$，而点态平方模为 $1+2\epsilon\operatorname{Re}h+\epsilon^2|h|^2$，故模亏损的二阶系数 $4p^{-2}\|\operatorname{Re}(h-\bar h)\|_2^2$。张量展开为 $1\otimes1+\epsilon Lh+\epsilon^2 h\otimes h$；常数张量被 $\mathcal R$ 消去，因此纤维亏损二阶系数为解答3的 $ (2-2/p)\|h-\bar h\|_2^2$。两项相加，写均值零部分为 $a+ib$ 则实方向系数 $2-2/p+4/p^2$，虚方向 $2-2/p$；真正二阶导数为这些系数的两倍。由于 $p\ge3$，非零方向二阶系数不小于 $4/3$，而整个复常数方向被两项同时消去。离散调制参数不提供新的无穷小连续方向。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

选最近极值并除以它，亏损在此单位模调制下不变；因可独立调整体相位，最近者变为1时 $\bar f\ge0$ 实。令 $h=f-1,d=\|h\|_2$，由单位范数有 $1=1+2\bar h+d^2$，故 $\|h-\bar h\|_2^2=d^2-d^4/4$。三角不等式和解答1、3给

$$
\sqrt{\mathfrak D(f)}\ge
\sqrt{2-2/p}\,d\sqrt{1-d^2/4}
-\sqrt{1+1/p}d^2\ge d/2
$$

当 $d\le1/4,p\ge3$。后一个常数可由 $\sqrt{2-2/p}\ge\sqrt{4/3}$、$\sqrt{1+1/p}\le\sqrt{4/3}$ 直接验证。反向，$\|h\|_\infty\le p d$，所以 $p^{-1}\||f|^2-1\|_2\le 2d/p+d^2\le d$；纤维投影又 $\le\sqrt2 d+\sqrt{4/3}d^2\le2d$。合并给 $\mathfrak D(f)\le d^2+4d^2=5d^2$。这里的点态上界含 $p$，但其在模亏损中被 $p^{-1}$ 抵消，碰撞双线性界本身亦与 $p$ 无关，因此不需要假设 $h$ 的最大模统一很小。

</div>

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

归一输入下模亏损为 $p^{-4}\sum(|f|^2-1)^2$，故 $||f(u)|^2-1|\le p^2\sqrt\Delta$，概率 $L^2$ 模误差至多 $p\sqrt\Delta$。若 $\Delta\le1/(16p^4)$，平方模至少 $3/4$。对纤维的乘积列 $z_i$，展开 $n\sum|z_i|^2-|\sum z_i|^2=\sum_{i<j}|z_i-z_j|^2$。因此由总纤维亏损的系数 $p^{-5}$，任意两同纤维乘积 $A,B$ 差模不超过 $p^{5/2}\sqrt\Delta$；它们均有模至少 $3/4$。因为

$$
|A/|A|-B/|B||\le |A-B|/|A|+||A|-|B||/|A|
\le2|A-B|/\min(|A|,|B|),
$$

相位乘积差至多 $(8/3)p^{5/2}\sqrt\Delta\le\varepsilon=4p^{5/2}\sqrt\Delta$。整体单位相位归一化只共同乘上一个单位因子，故该估计仍适用。正交矩形的两个对角点对守恒量相同，因此得到近似矩形方程。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

矩形基点0且两边沿坐标轴，$\zeta(0)=1$，故 $|\zeta(a,b)-g(a)h(b)|\le\varepsilon$。再取 $(1,1),(1,-1)$ 为正交边，矩形基点 $(a,b)$，用近似坐标分离替换四个相位。在一个二项乘积中两次替换的误差至多 $2\varepsilon$，因为所有相位模一；左右两边加原矩形错共 $\le5\varepsilon$。于是 $|g(a)g(a+2)h(b)^2-g(a+1)^2h(b+1)h(b-1)|\le5\varepsilon$，除单位模分母得到 $|G(a)-H(b)|\le5\varepsilon$。取 $C=H(0)$，$|G(a)-C|\le5\varepsilon$；用 $G(0)$ 作中介再得 $|H(b)-C|\le10\varepsilon$。将 $h$ 的中心下标平移一格，便得到两坐标共同的近似二阶比值 $C$，误差至多 $\gamma=10\varepsilon$。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

最近 $p$ 次单位根 $z_0$ 满足 $z/z_0=e^{i\theta},|\theta|\le\pi/p$。因 $|\sin a|\ge2|a|/\pi$ 对 $|a|\le\pi/2$，得 $|z^p-1|\ge2p|\theta|/\pi$，而 $|z-z_0|\le|\theta|$，所以 $|z-z_0|\le\pi|z^p-1|/(2p)$。

令 $l_j=\varphi(j+1)/\varphi(j)$，近似方程给 $|l_{j+1}-Cl_j|\le\gamma$，归纳有 $|l_j-l_0C^j|\le j\gamma$。$l_p=l_0$ 给 $|C^p-1|\le p\gamma$，故共同的最近根 $C_0$ 与 $C$ 差模不超过 $(\pi/2)\gamma$，新递推误差 $\le3\gamma$。归纳 $|l_j-l_0C_0^j|\le3j\gamma$，再望远镜估计模一乘积，得 $|\varphi(j)-l_0^jC_0^{j(j-1)/2}|\le\sum_{i<j}3i=3j(j-1)\gamma/2$。在 $j=p$ 处因 $p$ 奇及 $C_0^p=1$，得 $|l_0^p-1|\le3p(p-1)\gamma/2$；其最近根 $\lambda_\varphi$ 与 $l_0$ 的距离 $\le3p\gamma$。故再替换 $l_0^j$ 的误差至多 $3jp\gamma$，总误差对于 $0\le j<p$ 不超过 $5p^2\gamma$。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

选择 $A$ 使 $C_0=\chi(2A)$，并分别令 $\lambda_g=\chi(A+B_1),\lambda_h=\chi(A+B_2)$。于是解答3恢复每条精确字符 $\chi(Aj^2+B_i j)$，二次参数必须相同。用模一乘积差的三角不等式，

$$
|\zeta(a,b)-\chi(AQ(a,b)+B_1a+B_2b)|
\le\varepsilon+10p^2\gamma
\le101p^2\varepsilon=404p^{9/2}\sqrt\Delta.
$$

将 $f(0)/|f(0)|$ 作为整体相位，得到单位范数极值 $m$。模误差在概率范数下 $\le p\sqrt\Delta$，所以 $\|f-m\|_2\le405p^{9/2}\sqrt\Delta$。对剩余情况 $\Delta>1/(16p^4)$，单位输入到任一单位极值距离不超过2，而 $512p^{9/2}\sqrt\Delta>128p^{5/2}>2$。因此 $d(f,\mathcal M)\le512p^{9/2}\sqrt\Delta$ 对全部单位输入成立，并可平方反解为全局亏损下界。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

解答4给 $d\le512p^{9/2}\sqrt\Delta$，若 $\Delta\le (2048)^{-2}p^{-9}$，则必有 $d\le1/4$，进入第136章的统一局部邻域。此时由该章两侧估计 $d^2/4\le\Delta\le5d^2$，尤其 $d\le2\sqrt\Delta$，这一步的常数不依赖素数。但是进入邻域的前置阈值 $(2048)^{-2}p^{-9}$ 随 $p$ 增大趋0，因此整个证明并未获得一个固定的、与素数无关的全局亏损阈值或全局下界常数。非分裂纤维权重与极值分类是此前纠错和局部界的基础，不能直接改用于分裂素域。

</div>

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

每个 $a$ 的平方根数为 $1+\eta(a)$，故 $\sum_x\chi(x^2)=\sum_a\eta(a)\chi(a)=G$，常数项由正交性消失。对 $s\ne0$ 用 $a\mapsto sa$ 代换，得 $\sum_x\chi(sx^2)=\eta(s)G$。又

$$
|G|^2=\sum_{x,y}\chi((x-y)(x+y))=\sum_{u,v}\chi(uv)=p,
$$

其中变换可逆且只有 $u=0$ 的内和非零。共轭 $\overline G=\eta(-1)G$，遂 $G^2=\eta(-1)|G|^2=\eta(-1)p$。最后 $sx^2+bx=s(x+b/(2s))^2-b^2/(4s)$，在全域平移重新求和，得 $\eta(s)G\chi(-b^2/(4s))$。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

由正交性 $1_{S_r}(x)=p^{-1}\sum_s\chi(s(Q(x)-r))$。插入 Fourier 和，$s=0$ 项为 $p^{-1}\sum_x\chi(\xi\cdot x)=p^{d-1}1_{\{\xi=0\}}$，其余项对每个坐标用解答1，乘积为 $G^d\eta(s)^d\chi(-Q(\xi)/(4s))$，所以

$$
F_r(\xi)=p^{d-1}1_{\{\xi=0\}}+p^{-1}G^d\sum_{s\ne0}\eta(s)^d\chi(-rs-Q(\xi)/(4s)).
$$

另一方面由于 $S_r=-S_r$，$\overline{F_r(\xi)}=\sum_{x\in S_r}\chi(-\xi\cdot x)=F_r(\xi)$，即变换为实数。即使一维和及 Gauss 因子分别可能不是实数，也不影响组合后的实谱。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

取 $\xi=0$。偶维 $G^d=\epsilon_dp^{d/2}$、$\epsilon_d=\eta(-1)^{d/2}$，而 $\sum_{s\ne0}\chi(-rs)$ 在 $r=0$ 时为 $p-1$，否则为 $-1$，故

$$
k_0=p^{d-1}+\epsilon_d(p-1)p^{d/2-1},\quad
k_r=p^{d-1}-\epsilon_dp^{d/2-1}\ (r\ne0).
$$

求和得 $p^d$，因为校正项相消。奇维 $\eta(s)^d=\eta(s)$，相应一维和为 $\eta(-r)G$（含 $r=0$），再用 $G^{d+1}=\eta(-1)^{(d+1)/2}p^{(d+1)/2}$，得 $k_r=p^{d-1}+\epsilon'_d p^{(d-1)/2}\eta(-r)$，其中 $\epsilon'_d=\eta(-1)^{(d+1)/2}$。校正项在全域和为零，故总数仍为 $p^d$。偶维零半径时，对 $\xi\ne0$，若 $Q(\xi)=0$，一维和为 $p-1$；否则令 $s^{-1}$ 作变量，和为 $-1$。因此对应本征值分别为 $\epsilon_d(p-1)p^{d/2-1}$ 和 $-\epsilon_dp^{d/2-1}$。若某类频率不存在，当然不会在实际谱中出现。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

字符 $e_\xi(x)=p^{-d/2}\chi(\xi\cdot x)$ 由加性正交为完整正交归一基，且

$$
A_r e_\xi(x)=e_\xi(x)\sum_{z\in S_r}\chi(\xi\cdot z)=F_r(\xi)e_\xi(x).
$$

常数对应 $\xi=0$，本征值 $k_r$；其正交补上范数 $\lambda_r=\max_{\xi\ne0}|F_r(\xi)|$。对 $E,H$，记 $N=p^d$，$g_E=1_E-|E|/N$，$g_H=1_H-|H|/N$。由距离对计数 $n(E,H;r)=\langle A_r1_H,1_E\rangle$，将常数及去中心部分展开，交叉项为零，主项为 $k_r|E||H|/N$，余项 $\langle A_rg_H,g_E\rangle$。Cauchy–Schwarz 和谱界给

$$
|\langle A_rg_H,g_E\rangle|\le
\lambda_r\sqrt{|E|(1-|E|/N)|H|(1-|H|/N)}.
$$

若 $k_r>0$、$\sqrt{|E||H|}>N\lambda_r/k_r$，则主项严格大于粗误差界 $\lambda_r\sqrt{|E||H|}$，故 $n(E,H;r)>0$。

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

当 $k_r>0$，$P_r=A_r/k_r$ 保持常数和非负性，每点转移和为1。由自伴性均匀概率不变。展开去中心函数于 $\xi\ne0$ 的正交基，$n$ 次转移使各分量乘 $(F_r(\xi)/k_r)^n$，所以 $\|P_r^ng-\overline g\|_2\le (\lambda_r/k_r)^n\|g-\overline g\|_2$。只有 $\lambda_r/k_r<1$ 时该界保证几何收敛。当 $r=0$，每点自环的贡献为 $g(x)$，去掉后算子 $A_0-I$，度数 $k_0-1$，频率本征值 $F_0(\xi)-1$。有序距离对计数应减去 $|E\cap H|$，恰去除同一位置的对。若零球面只有原点，去自环后度数为零，不能直接除以度数定义转移。

</div>

## 第一百三十九章

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

$b=0$ 时，$\sum_{s\ne0}\eta(s)\chi(as)$ 在 $a=0$ 为0，否则以 $as$ 作变量给 $\eta(a)G$，所以一式覆盖全部 $a$。使用 $s^{-1}$ 代换及 $\eta(s^{-1})=\eta(s)$ 得 $\mathcal S(a,b)=\mathcal S(b,a)$。对固定 $b$ 的 $a$ 变量取负号 Fourier 变换，

$$
\sum_a\mathcal S(a,b)\chi(-au)
=\sum_{s\ne0}\eta(s)\chi(b/s)\sum_a\chi(a(s-u)).
$$

若 $u=0$，没有合法非零 $s$ 贡献；若 $u\ne0$，只有 $s=u$，其内和为 $p$，故变换为 $p\eta(u)\chi(b/u)$。零参数和对称性亦给 $a=0$ 时值为 $\eta(b)G$。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

固定 $b\ne0$，令 $H(a)=G\eta(b)\sum_{v^2=4ab}\chi(v)$。求其负号 Fourier 变换，由 $v$ 唯一确定 $a=v^2/(4b)$，得

$$
\widehat H(u)=G\eta(b)\sum_v\chi(v-uv^2/(4b)).
$$

$u=0$ 时变换为0；$u\ne0$ 时配方给 $\widehat H(u)=G^2\eta(b)\eta(-u/(4b))\chi(b/u)$。由 $G^2=\eta(-1)p$ 及字符乘法，系数正好为 $p\eta(u)$。与解答1一致，由 Fourier 反演 $H=\mathcal S(\cdot,b)$。平方根至多两个，故 $|\mathcal S(a,b)|\le2|G|=2\sqrt p$；当 $a,b\ne0$ 且 $ab$ 非平方时值为0，平方时根 $\pm v$ 给共轭相位和 $2\operatorname{Re}\chi(v)$。恰一个参数非零时由解答1或唯一零根知模为 $\sqrt p$，两个参数皆零时和为0。所有参数均被覆盖。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

令 $d=2m+1$，$\epsilon=\eta(-1)^{m+1}$。前章变换对 $\xi\ne0$ 给 $F_r(\xi)=G^d\mathcal S(-r,-Q(\xi)/4)/p$。若 $Q(\xi)=0$，零参数式给 $F_r(\xi)=\epsilon p^m\eta(-r)$；若非零，显式式给

$$
F_r(\xi)=\frac{G^{d+1}}p\eta(-Q(\xi)/4)\sum_{v^2=rQ(\xi)}\chi(v)
=\epsilon p^m\eta(-Q(\xi))\sum_{v^2=rQ(\xi)}\chi(v).
$$

当 $r\ne0$，根数至多2，所以全频率 $\xi\ne0$ 的谱模不超过 $2p^m$；对 $r=0$，若 $Q(\xi)=0$，值为0，若 $Q(\xi)\ne0$，唯一根 $v=0$，本征值绝对值恰为 $p^m$。存在非零频率 $\xi=(1,0,\ldots,0)$ 落入后一情形，故 $\lambda_0=p^m$。零频率独立为度数 $p^{2m}+\epsilon p^m\eta(-r)$，未计入这些谱模。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

对 $r\ne0$，$k_r\ge p^{2m}(1-p^{-m})$、$\lambda_r\le2p^m$。所以 $N\lambda_r/k_r\le2p^{m+1}/(1-p^{-m})$。若 $\sqrt{|E||H|}$ 严格大于该上界，距离实现充分条件对每个非零 $r$ 同时成立。又 $P_r=A_r/k_r$ 的去中心谱模至多 $2p^m/(p^{2m}-p^m)=2/(p^m-1)$，$p^m>3$ 时它小于1，因而按该比例给出几何混合界；边界 $p^m=3$ 不可由此作严格结论。零球面 $k_0=p^{2m}$、$\lambda_0=p^m$。去自环后度数 $k_0-1>0$，余谱本征值 $F_0(\xi)-1$ 的模至多 $p^m+1$，归一化谱模至多 $(p^m+1)/(p^{2m}-1)=1/(p^m-1)<1$，得到几何混合。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

令 $g=1_E-|E|/N$，则 $D_r-\mu_r=A_rg$ 且 $\|g\|_2^2=|E|(1-|E|/N)$。由去中心谱范数，$\|D_r-\mu_r\|_2^2\le\lambda_r^2|E|(1-|E|/N)$。若 $D_r(x)=0$，差平方为 $\mu_r^2=k_r^2|E|^2/N^2$，故这类中心的个数不超过 $\lambda_r^2N^2(1-|E|/N)/(k_r^2|E|)$。对 $r\ne0$，再除以总中心数 $N=p^{2m+1}$，代 $\lambda_r\le2p^m$ 和 $k_r\ge p^{2m}(1-p^{-m})$，比例至多

$$
\frac{4p(1-|E|/N)}{(1-p^{-m})^2|E|}.
$$

其余因子有统一有限上界且 $m\ge1$，所以 $|E|/p\to\infty$ 时坏中心比例趋零。若要求同一中心实现全部非零距离，坏事件为各 $r\ne0$ 缺少该距离之并。由并集界比例至多上述上界乘 $p-1$，故 $|E|/p^2\to\infty$ 足够；没有证明这个更强规模是必要条件。

</div>

## 第一百四十章

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

第138章公式在偶维 $2m$、$r=0$ 时为 $F_0(\xi)=p^{2m-1}1_{\{\xi=0\}}+\epsilon q\sum_{t\ne0}\chi(-Q(\xi)/(4t))$，$q=p^{m-1},\epsilon=\eta(-1)^m$。若 $Q(\xi)=0$，和为 $p-1$；否则由 $t^{-1}$ 代换及正交性得 $-1$。去掉自环使每个频率值减1，故 $\xi=0$ 时为 $k=pq^2+\epsilon(p-1)q-1$，非零各向同性频率为 $r=\epsilon(p-1)q-1$，剩余频率为 $s=-\epsilon q-1$。完整字符基中零频率一个，非零各向同性频率数为零球面大小减1即 $k$，剩余 $N-1-k$。当 $m=1,\epsilon=-1$，$k=0$，零球面仅0，无自环图为空。其他情形由参数直接见两种非平凡频率类均非空，且图非空非完全。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

设 $\Pi_0=\mathbf J/N$ 为常数正交投影。由解答1，$(A-rI)(A-sI)$ 在常数正交补上为0，在常数上为 $(k-r)(k-s)$ 倍，故

$$
A^2=(r+s)A-rsI+\frac{(k-r)(k-s)}{N}\mathbf J.
$$

记最后系数为 $\mu_0$。对角元 $(A^2)_{xx}=k$，$A_{xx}=0$，所以 $k=-rs+\mu_0$。由 $r+s=\epsilon(p-2)q-2$、$rs=-(p-1)q^2-\epsilon(p-2)q+1$ 及 $k=pq^2+\epsilon(p-1)q-1$，得 $\mu_0=q^2+\epsilon q$，而 $\lambda_0=r+s+\mu_0=q^2+\epsilon(p-1)q-2$。也可用 $k-r=pq^2,\ k-s=pq(q+\epsilon)$、$N=p^2q^2$ 直接核对 $\mu_0$ 的公式。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

不同顶点 $x,y$ 的 $(A^2)_{xy}$ 等于遍历所有 $z$ 的乘积 $A_{xz}A_{zy}$ 之和，故是共同邻点数。由解答2矩阵恒等式，邻接时为 $r+s+\mu_0=\lambda_0$，非邻接为 $\mu_0$。于是非空非完全的图有固定度数及两个共同邻点常数，强正则参数为 $(p^2q^2,pq^2+\epsilon(p-1)q-1,q^2+\epsilon(p-1)q-2,q^2+\epsilon q)$。固定顶点，对其邻居和非邻居之间的边数作双计数，得到 $k(k-1-\lambda_0)=(N-k-1)\mu_0$。显式参数给 $k-1-\lambda_0=(p-1)q^2$、$N-k-1=(p-1)q(pq-\epsilon)$、$k=(pq-\epsilon)(q+\epsilon)$，因此两侧确相等。非平凡情形 $\mu_0=q(q+\epsilon)>0$，任意非邻接点均有二步路径，且图并非完全，因此连通、直径恰为2。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

当 $m=1,\epsilon=1$，取 $i^2=-1$。变换 $(u,v)=(x_1+ix_2,x_1-ix_2)$ 行列式 $-2i\ne0$，$Q(x)=uv$。零距离边对应不同点共享一个坐标，即棋盘车图。每点有 $2(p-1)$ 邻点，共享一个坐标的两点在该行列内另有 $p-2$ 个共同邻点，不共享坐标的两点有另外两角为共同邻点。一般非平凡情形，由三个谱子空间知随机游走的去常数谱范数为 $\max(|r|,|s|)/k$。正符号时两个模为 $(p-1)q-1$ 和 $q+1$，负符号时最大模为 $(p-1)q+1$；当 $m\ge2$，$q\ge p$，从 $k=pq^2+\epsilon(p-1)q-1$ 可验证均严格小于 $k$。二维正符号时 $\max(p-2,2)<2p-2$，也严格成立。因此幂次给几何混合。谱投影 $\Pi_r=[A-sI-(k-s)\Pi_0]/(r-s)$ 在 $r$ 空间为1，在常数和 $s$ 空间为0；$\Pi_s=I-\Pi_0-\Pi_r$ 对应 $s$ 空间。由正交基即得 $A^n=k^n\Pi_0+r^n\Pi_r+s^n\Pi_s$。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

令 $g=1_E-|E|/N$，因为 $g\perp1$，谱正交分解给 $e(E,E)=\langle A1_E,1_E\rangle=k|E|^2/N+r\|\Pi_rg\|^2+s\|\Pi_sg\|^2$。后两项的范数平方和为 $\|g\|^2=|E|(1-|E|/N)$，以 $\theta_-=\min(r,s)$ 及 $\theta_+=\max(r,s)$ 夹逼，即

$$
k|E|^2/N+\theta_-|E|(1-|E|/N)
\le e(E,E)\le
k|E|^2/N+\theta_+|E|(1-|E|/N).
$$

由于 $r\ne s$，左侧取等当且仅当 $g$ 的较大本征值空间分量为0，右侧取等当且仅当较小本征值空间分量为0。$g=0$（空集或全集）也满足两种条件。这给精确的谱取等方向而非额外假设。

</div>

## 第一百四十一章

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

若非退化对称双线性型的全部对角值为0，极化给 $B$ 恒零，矛盾。因此存在对角值非零的向量，其一维空间非退化，正交补也非退化，归纳得到对角基及非零对角数 $a_j$。换基改变 Gram 行列式为一个非零平方因子，故 $\epsilon_W=\eta((-1)^m\det D)$ 基不变。对角基下加性正交给

$$
\#\{x:Q(x)=0\}=p^{-1}\sum_t\prod_{j=1}^{2m}\sum_u\chi(ta_ju^2).
$$

$t=0$ 项为 $p^{2m-1}$；非零 $t$ 时乘积为 $\eta(t)^{2m}\eta(\prod_j a_j)G^{2m}=\epsilon_W p^m$，因为 $G^2=\eta(-1)p$。求和得 $p^{2m-1}+\epsilon_W(p-1)p^{m-1}$。当 $m\ge2$，负符号时仍有 $p^{m-1}[p^m-(p-1)]>1$，所以总有非零各向同性向量。二维时正符号计数 $2p-1>1$，负符号仅1。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

取非零各向同性向量 $e$，由 $B$ 非退化，存在 $f$ 使 $B(e,f)=1$（对任意非零配对值缩放）。置 $f'=f-Q(f)e/2$，则 $B(e,f')=1$、$Q(f')=0$，所以其张成平面 Gram 矩阵为 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，非退化、行列式 $-1$。故 $W=H\oplus H^\perp$ 为正交直和，若余空间有根向量，它正交整个 $W$，只能为0。因为行列式平方类满足 $\det D\sim -\det D_{H^\perp}$，余空间偶维符号 $\eta((-1)^{m-1}\det D_{H^\perp})$ 等于 $\epsilon_W$。当剩余维数至少4，解答1仍给非零各向同性向量，继续分解。最后二维余空间若正符号仍可分解一双曲平面，若负符号则无非零各向同性向量。所以分别得到 $m$ 或 $m-1$ 个双曲平面；从每个平面取一个 $e$ 向量，由各平面正交，张成的空间上 $Q$ 恒零，给出所需维数下界。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

若 $L$ 全各向同性，则极化得 $B|_{L\times L}=0$，故 $L\subseteq L^\perp$。由非退化性，$W\to W^*$ 为同构，再限制到 $L^*$ 满射，核为 $L^\perp$，故 $\dim L+\dim L^\perp=2m$，有 $\dim L\le m$。若负符号且 $\dim L=m$，将 $L$ 的基延拓得到 Gram 矩阵 $D'=\begin{pmatrix}0&R\\R^T&S\end{pmatrix}$，$R$ 若奇异，就有非零 $L$ 向量正交全部基，矛盾。将前后 $m$ 列互换，行列式符号为 $(-1)^{m^2}=(-1)^m$，而所得块三角矩阵行列式为 $(\det R)^2$。于是 $\epsilon_W=\eta((-1)^m\det D')=\eta((\det R)^2)=1$，矛盾。因此负符号至多 $m-1$。与解答2匹配，正符号 Witt 指数 $m$，负符号 $m-1$。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

非空团可平移使其中一顶点成为0，因为差向量不因平移改变，邻接保持。此时每个点 $x$ 有 $Q(x)=0$，且任意两点 $Q(x-y)=0$；极化给 $B(x,y)=0$。则 $L=\operatorname{span} E$ 上所有配对均为0，故 $Q|_L=0$。解答3给 $\dim L\le w(V)$，所以 $|E|\le p^{w(V)}$。逆向取解答2构造的最大维数全各向同性子空间，全部点的差仍在子空间，故有达到 $p^{w(V)}$ 的团。标准型行列式1，符号 $\epsilon=\eta(-1)^m$，因此最大团数在两符号下分别为 $p^m$、$p^{m-1}$。若一团达到上界，其平移后的集合 $E\subseteq L$ 必满足 $|E|=|L|=p^{w(V)}$，故等于一个最大维数全各向同性子空间；平移回去便得到全部最大团恰为此类子空间的陪集。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

第140章谱下界对独立集 $E$ 给

$$
0=e(E,E)\ge k|E|^2/N+\theta|E|(1-|E|/N).
$$

若 $|E|>0$，约去 $|E|$ 并移项得到 $|E|\le N(-\theta)/(k-\theta)$。谱下界取等恰在去中心指示函数完全位于最小本征空间，所以独立集达到 Hoffman 界当且仅当这一谱条件成立。正符号时 $\theta=-q-1$，$k-\theta=pq(q+1)$、$N=p^2q^2$，即上界 $pq=p^m$。负符号非空图时 $\theta=-(p-1)q-1$，$k-\theta=pq^2$，上界 $p((p-1)q+1)$。二维正符号的车图中，主对角线共有 $p$ 个点，没有两个点同行列，故达到正符号界；二维负符号为空图，全部 $p^2$ 个点独立，和显式数值在 $q=1$ 时相容。高维没有从这里直接构造独立集达到界，不能把谱上界或全各向同性团的构造当成独立集的锐性证明。

</div>

## 第一百四十二章

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

因 $U$ 全零型，极化给 $U\subset U^\perp$。定义 $\overline B([x],[y])=B(x,y)$ 对 $x,y\in U^\perp$，改代表元加 $U$ 向量不改变值。若 $[x]$ 与商的所有向量正交，则 $x\in(U^\perp)^\perp=U$，所以商型非退化；维数为 $(2m-r)-r=2(m-r)$。为证符号，若 $r>0$，取 $e\in U\setminus\{0\}$ 并构造双曲伴随 $f$，使 $B(e,f)=1,Q(f)=0$。分解 $W=H_0\oplus W'$，$H_0=\operatorname{span}(e,f)$。因 $U\subset e^\perp$，任何 $u\in U$ 在该分解下没有 $f$ 分量，写为 $a e+w'$，而 $e\in U$ 所以 $w'\in U$。令 $U'=U\cap W'$，得 $U=\mathbb F_p e\oplus U'$、$U^\perp=\mathbb F_p e\oplus(U')^\perp_{W'}$。于是 $U^\perp/U$ 等价于 $(U')^\perp_{W'}/U'$，且 $W'$ 由移去双曲平面而保持符号，归纳得商符号 $\epsilon$；零维商仅在正符号可能出现，约定符号为正。若一个全零型空间包含 $U$，它必包含于 $U^\perp$，其商像全零型；反向任意商中的全零型空间原像亦全零型，维数增加 $r$。所以两者对应。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

第141章给维数 $2j$、符号 $\epsilon$ 空间的零点数为 $p^{2j-1}+\epsilon(p-1)p^{j-1}$，除去零向量后每条零型线恰含 $p-1$ 个非零向量，故

$$
\ell_j^\epsilon=\frac{p^{2j-1}+\epsilon(p-1)p^{j-1}-1}{p-1}
=\frac{(p^j-\epsilon)(p^{j-1}+\epsilon)}{p-1}.
$$

构造逐维零型旗，已固定 $j$ 维空间时，其延伸到 $j+1$ 维的方式恰是约化商的零型线，商维数 $2(m-j)$ 且符号 $\epsilon$，故有 $\ell_{m-j}^\epsilon$ 种。总旗数为 $\prod_{j=0}^{r-1}\ell_{m-j}^\epsilon$。固定一个 $r$ 维零型末空间，里面的任意子空间自动全零型，逐次选择普通线性商的一维空间，旗数为 $\prod_{k=1}^r(p^k-1)/(p-1)$。每旗有唯一末空间，除掉该重复数并代入 $\ell$ 得

$$
N_{m,r}^\epsilon=
\prod_{j=0}^{r-1}(p^{m-j}-\epsilon)(p^{m-j-1}+\epsilon)/
\prod_{k=1}^r(p^k-1).
$$

在 $r=0$ 空积均为1；若 $r$ 大于 Witt 指数，则无此空间。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

正符号 $w=m$，解答2中分子的全部 $p^{m-j}-1$ 因子与分母 $\prod_{k=1}^m(p^k-1)$ 相消，余 $\prod_{j=0}^{m-1}(p^j+1)$。负符号 $w=m-1$ 时，分子的 $p^{m-j-1}-1$ 因子与分母 $\prod_{k=1}^{m-1}(p^k-1)$ 相消，余 $\prod_{j=2}^m(p^j+1)$，$m=1$ 时解释为空积1。固定一个零型 $r$ 维空间 $U$，其约化商的 Witt 指数为 $w-r$、半维数 $m-r$ 且符号不变，故包含它的最大空间数为 $N_{m-r,w-r}^\epsilon$，若商为零维则唯一原像是 $U$ 自身。取 $m=2,p=3$，正符号最大平面数 $(1+1)(3+1)=8$，零型线数 $(9-1)(3+1)/(3-1)=16$；固定零型线约化到正符号二维，故有2个最大平面包含它。负符号最大空间恰为线，数为 $9+1=10$，零型线数 $(9+1)(3-1)/(3-1)=10$，每条线只有一个最大空间包含它。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

最大团恰为最大零型空间 $L$ 的陪集，见第141章的极化证明。每个方向有 $p^{2m-w}$ 个陪集，方向不同不可能产生相同陪集（从差集合可恢复方向），故总团数 $p^{2m-w}b_0$，其中 $b_0=N_{m,w}^\epsilon$。固定顶点 $x$ 时每个方向恰一个陪集经过它，计 $b_0$。若 $x\ne y$ 相邻，差向量张成零型线，包含该线的最大方向由约化商计数，数为 $b_1=N_{m-1,w-1}^\epsilon$；每个方向恰一个经过两点的陪集。若不相邻则无共同团。关联矩阵的 $CC^T$ 条目恰是两个点的共同团数，故对角 $b_0$、相邻 $b_1$、其余为0，即 $b_0 I+b_1A$。若 $a+L$ 和 $b+M$ 有公共点 $z$，分别可写为 $z+L,z+M$，交集为 $z+(L\cap M)$，大小 $p^{\dim(L\cap M)}$；若无公共点则大小0。后一大小正是 $C^TC$ 条目。负符号二维 $w=0$ 时 $C$ 为单位矩阵，不使用边的包含数。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

数每个最大方向所含零型线，共 $b_0(p^w-1)/(p-1)$ 个关联对；反向每条零型线有 $b_1$ 个包含它的最大方向，共 $\ell_m^\epsilon b_1$。令两数相等，代入解答2线数，正符号 $w=m$ 给比 $b_0/b_1=p^{m-1}+1$，负符号 $m\ge2,w=m-1$ 给比 $p^m+1$。对标准二次型，第140章令 $q=p^{m-1}$，正符号最小邻接本征值 $-q-1$ 恰令关联矩阵 $CC^T=b_0I+b_1A$ 的相应本征值为0，其他更大邻接本征值给严格正值。故 $\ker(CC^T)$ 正好是邻接最小本征空间；又 $\langle CC^T v,v\rangle=\|C^T v\|^2$，故等于 $\ker(C^T)$，即所有最大团求和为0的顶点函数空间。负符号非空图最小本征值为 $-(p-1)q-1$，加 $b_0/b_1=pq+1$ 后得到 $q>0$。因此 $CC^T$ 全部本征值严格正，$C$ 行满秩。$w=0$ 情形则因 $C=I$ 直接满秩。

</div>

## 第一百四十三章

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

分裂空间最大零型空间维数 $m$，其陪集共有 $p^{2m}/p^m=p^m$ 个，且每个是团。独立集 $E$ 在每个团内至多有一点，所以 $|E|\le p^m$。若等号成立，由总点数，每个陪集恰取一点；此论证对任何最大零型方向成立。反向若 $E$ 对所有方向的全部陪集恰取一点，则大小 $p^m$。若有不同两点差为零型非零向量，差的线可扩张为最大零型空间：第142章约化商仍分裂、维数 $2(m-1)$，在商中取最大空间并取原像即得，$m=1$ 时线自身已经最大。于是两点同属这一方向的同一陪集，违反条件，故独立。仅选择一个方向并各取一点不会排除其它方向的配对，不能用较弱条件替代所有方向的横截要求。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

令 $h_L(x)=\sum_{\ell\in L}\mathbf1_E(x+\ell)$。其 Fourier 变换为

$$
\widehat h_L(\xi)=p^{-2m}\sum_{y\in W}\mathbf1_E(y)\chi(-B(\xi,y))
\sum_{\ell\in L}\chi(B(\xi,\ell)).
$$

内和在 $\xi\in L^\perp$ 时为 $|L|$，否则由非平凡有限加性特征求和为0。最大零型 $L$ 半维且 $L\subset L^\perp$，故 $L=L^\perp$。若 $|E|=p^m$，则 $\widehat h_L(0)=|L||E|/p^{2m}=1$，由反演 $h_L=1$ 当且仅当 $\widehat{\mathbf1_E}(\xi)=0$ 在 $L$ 的全部非零频率。所有非零零型向量都在某个最大 $L$ 中，因此解答1的横截条件等价于所有非零零型频率系数消失。去中心指示函数为 $\mathbf1_E-p^{-m}\mathbf1$，在每个最大团上的和是 $1-p^{-m}p^m=0$，故在 $C^T$ 核内；反向在该核内即各团取一点。第142章证明该核为标准分裂图最小邻接本征空间，正与 Hoffman 取等条件一致。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

取双曲坐标 $W=\mathbb F_p^m\oplus\mathbb F_p^m$、$Q(x,y)=2x\cdot y$。方向 $0\oplus\mathbb F_p^m$ 的每个陪集固定第一坐标 $x$，横截条件要求唯一第二坐标 $g(x)$，故极值集合是函数图。任意两个不同第一坐标的点差二次值 $2(x-x')\cdot(g(x)-g(x'))$；由于2可逆，独立性等价于差内积非零。反向满足此条件的任意函数图自然包含 $p^m$ 点且独立。若 $g(x)=g(x')$ 而 $x\ne x'$，差内积为0，故 $g$ 单射，有限等大集合上亦双射。双射不充分，例如 $m\ge2$ 时交换前两个坐标、保持其余坐标的函数是双射，但对 $x=e_1,x'=0$ 的差，$g(e_1)-g(0)=e_2$ 与 $e_1$ 内积为0，故图不独立。$m=1$ 时则任何双射均满足非零差乘积条件。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

若一个对称型退化，则存在非零根向量与所有向量正交，尤其自身二次值0，所以各向异性迫使非退化。对非退化型按第141章对角化；维数至少3时取前三个非零对角系数 $a_1,a_2,a_3$。集合 $\{a_1x^2:x\in\mathbb F_p\}$ 和 $\{-a_3-a_2y^2:y\in\mathbb F_p\}$ 的大小都为 $(p+1)/2$，其总和为 $p+1>p$，故有相等元素，得到 $a_1x^2+a_2y^2+a_3=0$。对应向量 $(x,y,1,0,\ldots)$ 非零而各向同性，矛盾。

在 $m=2$ 的分裂四维中，任选非平方 $\alpha\in\mathbb F_p^\times$，设 $g(x_1,x_2)=(x_1,-\alpha x_2)$。对非零差 $v$，$v\cdot g(v)=v_1^2-\alpha v_2^2$ 不可能为0：若 $v_2=0$，$v_1\ne0$；否则令 $\alpha=(v_1/v_2)^2$ 矛盾。函数图是线性2维空间、有 $p^2$ 个点，它独立而且大小达上界。一般仿射线性图 $g(x)=Mx+b$ 的条件等价于 $v^T S v\ne0$ 对非零 $v$，其中 $S=(M+M^T)/2$。这要求一个 $m$ 维各向异性二次型，所以 $m\ge3$ 时不可能。更高维非线性函数并未被此论证排除。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

每个最大团需要所有不同颜色，故分裂偶维至少 $p^m$ 色。若 $S$ 是各向异性 $r$ 维子空间，任意陪集内两点差都在 $S$，非零差二次值非零，因此按陪集分色可用 $p^{2m-r}$ 个颜色。分裂二维取 $y=x$ 的1维空间，其 $Q(x,x)=2x^2$ 对非零点非零，得到 $p$ 色。分裂四维取解答4的2维空间，得到 $p^2$ 色，均达到团下界。任意分裂 $2m$ 维且 $m\ge2$ 含前两个双曲平面四维直和，故含此2维空间，得 $p^m\le\chi_{\rm graph}\le p^{2m-2}$。若按线性映射 $\ell$ 的取值染色，同色差恰为 $\ker\ell$，合法当且仅当该核各向异性。解答4限制核维数至多2，故实际颜色数 $|\operatorname{im}\ell|=p^{2m-\dim\ker\ell}\ge p^{2m-2}$。取2维各向异性平面的商线性映射恰达上界，故这是最小线性色数。一般染色未要求颜色类为同一子空间的陪集，因而不能由此断言其色数相同。若一般染色恰用 $p^m$ 色，则由总顶点数和每个独立色类最多 $p^m$ 点，所有色类都达到大小上界，必满足全部横截条件；但这没有证明这些颜色类分割存在。

</div>


## 第一百四十四章

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

因为 $S\subset\mathbb F_p^\times$，各 $r$ 具有乘法逆元。令 $P_S(s)=\prod_{r\in S}(1-r^{-1}s)$，则 $P_S(0)=1$，每个 $r\in S$ 使对应因子为0。对 $E$ 中任意不同点 $x,y$，已知 $Q(x-y)\in S$，故 $H_S(x,y)=P_S(Q(x-y))=0$；而 $H_S(x,x)=P_S(0)=1$。因此以 $E$ 索引的主子矩阵恰为 $I_{|E|}$，从整矩阵删行删列得到，故其秩 $|E|$ 不超过 $\operatorname{rank}_{\mathbb F_p}H_S$。当 $S=\mathbb F_p^\times$ 时，由费马小定理，$P_S(s)$ 与 $1-s^{p-1}$ 在所有 $p$ 个域点上相同，次数都至多 $p-1$，故为同一多项式。

秩论证的低秩分解依赖有限域乘法、幂和插值根的性质；例如 $s^{p-1}=1$ 对非零域点成立，并非将域点代表为实整数时仍成立。即使最终矩阵恰为零一矩阵，有限域秩和复秩也可能不同，低秩证书必须在指定数域内计算。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

设 $k\ge1$，多项式展开为 $\sum_{\alpha,\gamma}c_{\alpha,\gamma}x^\alpha y^\gamma$，每项满足 $|\alpha|+|\gamma|\le2k$。将第一组 $|\alpha|\le k-1$ 的所有项按同一 $\alpha$ 合并为 $x^\alpha U_\alpha(y)$，每个求值外积矩阵秩至多1。第二组 $|\alpha|\ge k,|\gamma|\le k-1$ 按 $\gamma$ 合并为 $V_\gamma(x)y^\gamma$，同样秩至多1。第三组 $|\alpha|\ge k,|\gamma|\ge k$ 中总次数界强迫 $|\alpha|=|\gamma|=k$；按 $\alpha$ 合并，贡献不超过次数恰好为 $k$ 的多重指标数。

对 $|\alpha|\le k-1$，引入非负整数 $\alpha_{d+1}=k-1-|\alpha|$，把它等价为 $d+1$ 个非负整数和为 $k-1$，隔板法得 $\binom{d+k-1}{k-1}$。对 $|\alpha|=k$，$d$ 个非负整数之和为 $k$，数量 $\binom{d+k-1}{k}$。由秩的次可加性，

$$
\operatorname{rank}H_S\le
2\binom{d+k-1}{k-1}+\binom{d+k-1}{k}=R_{d,k}.
$$

该分解在有限域上完全有效。若不同多项式在域点上求值相关，则真实矩阵秩可能更低，但不会使秩界增大。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

固定 $r\ne0$，取 $P(s)=1-s/r$。设 $B$ 为 $Q$ 的对称极化，因 $p$ 奇，$Q(x-y)=Q(x)+Q(y)-2B(x,y)$，故

$$
H(x,y)=(1-Q(x)/r)-Q(y)/r+2B(x,y)/r.
$$

前两项各依赖一个变量，可写为两项外积（另一因子为常数1），所以秩至多2。双线性型可表示为 $B(x,y)=x^TMy=\sum_{i=1}^d x_i(My)_i$，每个求值外积秩至多1，合计最多 $d$。因此秩不超过 $d+2$，而在共同距离为 $r$ 的点集上 $H[E,E]=I_{|E|}$，得 $|E|\le d+2$。若距离集合 $S$ 为空，则任何不同点都违反给定条件，点集至多一个点，无需作插值次数分割。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

零距离独立集的所有非零差二次值在 $\mathbb F_p^\times$，令 $k=p-1$。第二题给

$$
|E|\le R_p(d)=2\binom{d+p-2}{p-2}+\binom{d+p-2}{p-1}.
$$

固定素数 $p$ 时，利用二项式表达式为 $p-1$ 阶多项式，例如 $\binom{d+p-2}{p-1}=\prod_{j=0}^{p-2}(d+j)/(p-1)!$，另一项次数 $p-2$。故 $R_p(2m)=O(m^{p-1})$，而 $m^{p-1}/p^m\to0$，可由相邻项比率趋 $1/p<1$ 证明。充分大 $m$ 时 $R_p(2m)<p^m$。分裂空间大小 $p^m$ 的横截独立集，不论其函数图是线性还是非线性，都会给大小 $p^m$ 的单位主子矩阵，与这个有限域秩上界矛盾。若正常染色使用 $K$ 色，每一颜色类至多 $R_p(d)$，所以 $p^d\le K R_p(d)$，得到 $\chi_{\mathrm{graph}}\ge\lceil p^d/R_p(d)\rceil$。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

$p=3$ 给 $k=2$，故 $R_3(d)=2(d+1)+d(d+1)/2$，代入 $d=2m$ 为 $r(m)=2m^2+5m+2$。基例 $r(4)=54<81=3^4$。又 $r(m+1)=2m^2+9m+9$，所以

$$
3r(m)-r(m+1)=4m^2+6m-3>0\qquad(m\ge4).
$$

若 $r(m)<3^m$，便有 $r(m+1)<3r(m)<3^{m+1}$，完成归纳。八维分裂图顶点数 $3^8=6561$，独立数满足 $\alpha_{\mathrm{graph}}\le54$；由各向异性平面是独立集可另得 $\alpha_{\mathrm{graph}}\ge9$。色数满足 $\chi_{\mathrm{graph}}\ge\lceil6561/54\rceil=122$（因为 $54\cdot121=6534<6561$，$54\cdot122=6588\ge6561$）；用该各向异性平面的仿射陪集划分，得 $\chi_{\mathrm{graph}}\le3^6=729$。故 $9\le\alpha_{\mathrm{graph}}\le54$ 与 $122\le\chi_{\mathrm{graph}}\le729$ 均为验证过的界，未断言其中任一端点必为最优值。

</div>

## 第一百四十五章

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

域点满足 $x_i^3=x_i$，故每个多项式函数可降为在各变量上次数至多2的表示。若这种多项式表示零函数，固定前 $d-1$ 个坐标，把它当作最后坐标的次数不超过2的多项式；三个域点都是根，故每个系数在全部前 $d-1$ 坐标上消失。以一变量的同一根数事实为归纳基，得到所有系数为零，故标准表示唯一。

非退化对角型 $Q(x)=\sum a_i x_i^2$，$a_i\ne0$。若所列特征之间有线性关系，降幂后观察四次项 $x_i^2x_j^2$（$i\ne j$），其在 $Q^2$ 中的系数 $2a_i a_j$ 非零，且其它特征最高总次数3，因此 $Q^2$ 的系数必零。然后对每个 $i$ 取 $j\ne i$，三次单项式 $x_i x_j^2$ 在 $Qx_i$ 中系数 $a_j\ne0$，其余 $Qx_{i'}$ 无该项，故全部 $Qx_i$ 系数必零。剩余特征是互不相同的一次、二次和常数标准单项式，按唯一性其系数均零。故全体特征函数线性独立，对应求值矩阵 $U$ 满列秩。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

在特征3下 $-2=1$，所以 $Q(x-y)=Q(x)+Q(y)+B(x,y)$。平方并用 $-2=1$ 再简化：

$$
\begin{aligned}
1-Q(x-y)^2={}&1-Q(x)^2-Q(y)^2\\
&+Q(x)B(x,y)+Q(y)B(x,y)\\
&+Q(x)Q(y)-B(x,y)^2 .
\end{aligned}
$$

第一行在两侧特征 $(1,Q^2)$ 上的系数矩阵为 $\begin{pmatrix}1&-1\\-1&0\end{pmatrix}$，行列式 $-1\ne0$，故秩2。第二行的 $B=\sum a_i x_i y_i$，用一次特征所有 $x_i$、三次特征所有 $Q(x)x_i$ 分块，对应系数矩阵

$$
C_{13}=\begin{pmatrix}0&D_a\\D_a&0\end{pmatrix},\qquad
D_a=\operatorname{diag}(a_i).
$$

若 $C_{13}(u,v)^T=0$，两方程是 $D_av=0,D_au=0$，由于每个 $a_i\ne0$，只能 $u=v=0$。因此它的秩为 $2d$。第三行只涉及二次特征，不与前两块发生系数混合。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

第三行 $Q(x)Q(y)-B(x,y)^2$ 的展开为

$$
\sum_{i,j}a_i a_j x_i^2 y_j^2
-\sum_i a_i^2 x_i^2 y_i^2
-\sum_{i<j}2a_i a_j x_i x_j y_i y_j.
$$

混合二次特征的对角系数 $-2a_i a_j=a_i a_j$ 非零，贡献秩 $\binom d2$；平方特征块为 $D_a(\mathbf J_d-I_d)D_a$，两端对角可逆，秩为 $\operatorname{rank}(\mathbf J_d-I_d)$。若 $(\mathbf J_d-I_d)v=0$，以 $s=\sum_i v_i$ 记，则每个 $v_i=s$，这时 $s=ds$，即 $(d-1)s=0$。当 $d\not\equiv1\pmod3$，只有 $s=0$；当 $d\equiv1\pmod3$，全部常数向量都在核中且核恰一维。因此二次块秩为 $d+\binom d2-\mathbf1_{\{d\equiv1\pmod3\}}$。和前题秩相加，再用 $U$ 满列秩及下一题秩等式，得

$$
\operatorname{rank}_{\mathbb F_3}H
=2+2d+\frac{d(d+1)}2-\mathbf1_{\{d\equiv1\pmod3\}}.
$$

由于只使用 $a_i\ne0$，该表达式与二次型正负符号无关。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

设 $U$ 为 $N\times r$ 矩阵，列秩为 $r$，因此对应 $\mathbb F_3^r\to\mathbb F_3^N$ 线性映射为单射，转置 $U^T$ 由秩与转置不变性为满射到 $\mathbb F_3^r$。故 $CU^T$ 的像恰为 $C$ 的像，把它再经单射 $U$ 映射，像维数不变，故 $\operatorname{rank}(UCU^T)=\operatorname{rank}C$，即使 $C$ 不可逆也成立。

$d=1$ 时非退化二次型只有0为零点，因此 $H=I_3$，秩3。对其余维数直接使用第三题表达式：

$$
\begin{array}{c|rrrr}
d&2&4&8&10\\ \hline
2+2d+d(d+1)/2&9&20&54&77\\
\mathbf1_{\{d\equiv1\pmod3\}}&0&1&0&1\\
\operatorname{rank}_{\mathbb F_3}H&9&19&54&76
\end{array}
$$

$d=1$ 不能代入通式，因为 $Q^2$ 与平方特征相关、三次特征降成一次特征，第二节满列秩前提失败。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

将零距离图的无自环邻接矩阵记 $A$，则 $H=A+I$。第140章的复 Fourier 完整谱经过平移1，在偶维 $d=2m$ 时为 $k+1$、$\epsilon(p-1)p^{m-1}$、$-\epsilon p^{m-1}$。空频率类忽略；实际出现的三个形式均不为零，因此在 $\mathbb C$ 上 $H$ 可逆，秩 $p^{2m}$，对 $p=3$ 即 $3^{2m}$。但特征3下 $z^3-1=(z-1)^3$，故不存在非平凡三次单位根；此外复 Fourier 变换的归一化涉及除以 $3^d$，该整数在 $\mathbb F_3$ 为0。不能把复数域上的特征值模3后就据此声称得到原模3矩阵的谱分解或秩；必须在实际系数域中另行求值分析。

$d=10$ 的分裂三元图顶点数 $3^{10}=59049$，精确秩为76。独立集对应单位子矩阵，所以 $\alpha_{\mathrm{graph}}\le76$；色数至少 $\lceil59049/76\rceil=777$（$76\cdot776=58976<59049$，$76\cdot777=59052$）。各向异性平面的9点构造给 $\alpha_{\mathrm{graph}}\ge9$，其陪集给 $\chi_{\mathrm{graph}}\le3^8=6561$。这些界并非精确独立数和色数，只是精确有限域秩所给的组合后果。

</div>
