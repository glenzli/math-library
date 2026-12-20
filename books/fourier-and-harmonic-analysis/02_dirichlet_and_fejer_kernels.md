# 第二章　Dirichlet 核与 Fejér 核

拿 $f(x)=\cos(2x)$ 试一次 Fourier 截断。只保留常数项，或者再加上频率为 $1$ 的正弦、余弦项，得到的都是零；保留到频率 $2$ 时，才得到原来的函数。若把这三个近似取平均，结果反倒变成了 $\frac13\cos(2x)$。单看这个例子，平均似乎只是把正确的答案往回拉。但如果函数不能用有限个频率写出，我们就不能指望多算几项便精确还原它。怎样判断截断究竟给出了多好的近似？与其只盯着留下了哪些系数，不如固定一点 $x$，把近似写成对各处函数值的加权积分。这样就能问两个更具体的问题：这些权重会不会取负？离 $x$ 较远的函数值又占多大分量？

## 从部分和到 Dirichlet 核

**定义 2.1（部分和与周期卷积）。** 下文所说的可积周期函数，是指 $2\pi$ 周期且在 $[-\pi,\pi]$ 上 Riemann 可积的函数 $f:\mathbb R\to\mathbb C$。复值函数的实部和虚部分别积分。记 $dm(t)=dt/(2\pi)$，这样常数 $1$ 在一个周期上的积分就是 $1$。对整数 $k$ 和非负整数 $n$，分别定义 Fourier 系数和部分和为
$$
\widehat f(k)=\int_{-\pi}^{\pi}f(t)e^{-ikt}\,dm(t),
\qquad
S_n f(x)=\sum_{k=-n}^{n}\widehat f(k)e^{ikx}.
$$
对连续的 $2\pi$ 周期函数 $K:\mathbb R\to\mathbb C$，定义周期卷积
$$
(f*K)(x)=\int_{-\pi}^{\pi}f(x-t)K(t)\,dm(t),
\qquad x\in\mathbb R.
$$

复指数写法和前章的三角写法给出同一个部分和。若 $a_k,b_k$ 分别是用 $1/\pi$ 归一化的余弦、正弦系数，则对 $k\ge1$，由 $e^{\mp ikt}=\cos(kt)\mp i\sin(kt)$ 得 $\widehat f(\pm k)=(a_k\mp ib_k)/2$。把正、负频率配起来就是 $a_k\cos(kx)+b_k\sin(kx)$，而 $\widehat f(0)=a_0/2$。

后面要用到前章的整周期正交。用复指数写出来，对任意整数 $k,\ell$，它是
$$
\int_{-\pi}^{\pi}e^{i(k-\ell)t}\,dm(t)=
\begin{cases}
1,&k=\ell,\\
0,&k\ne\ell.
\end{cases}
$$
第二种情形也可直接积分核对：指数函数在两个端点的值相同。另一个有用的事实是，可积周期函数在任何长度为 $2\pi$ 的区间上都可积，且积分相同。把新区间的起点按周期移入 $[-\pi,\pi)$，再将超出 $\pi$ 的那一段左移 $2\pi$，两段便拼成 $[-\pi,\pi]$。因此卷积中的 $f(x-t)$ 可积，乘上连续的 $K(t)$ 后仍可积。

**定义 2.2（Dirichlet 核）。** 对每个非负整数 $n$，定义
$$
D_n(t)=\sum_{k=-n}^{n}e^{ikt},\qquad t\in\mathbb R.
$$

**命题 2.3（部分和的卷积表示）。** 对每个非负整数 $n$，$D_n$ 是实值偶函数，且
$$
D_n(t)=
\begin{cases}
\dfrac{\sin((n+\tfrac12)t)}{\sin(t/2)},&t\notin 2\pi\mathbb Z,\\[6pt]
2n+1,&t\in 2\pi\mathbb Z.
\end{cases}
\qquad
\int_{-\pi}^{\pi}D_n(t)\,dm(t)=1.
$$
对每个 $0<\delta\le\pi$，在 $\delta\le |t|\le\pi$ 上有 $|D_n(t)|\le 1/\sin(\delta/2)$。若 $f:\mathbb R\to\mathbb C$ 是 $2\pi$ 周期函数，且在 $[-\pi,\pi]$ 上 Riemann 可积，则对所有 $x\in\mathbb R$，有 $S_n f(x)=(f*D_n)(x)$。

**证明。** 把定义 2.1 的系数积分代入部分和，将有限求和移入积分，得到
$$
\begin{aligned}
S_n f(x)
&=\int_{-\pi}^{\pi} f(u)\sum_{k=-n}^{n}e^{ik(x-u)}\,dm(u)\\
&=\int_{x-\pi}^{x+\pi}f(x-t)D_n(t)\,dm(t).
\end{aligned}
$$
第二步令 $t=x-u$。对固定的 $x$，被积函数关于 $t$ 是 $2\pi$ 周期的。按本节的整周期换区间规则，最后一个积分可改在 $[-\pi,\pi]$ 上取，这正是 $(f*D_n)(x)$。这里没有用到无穷级数的收敛。

把定义 2.2 中的 $k$ 和 $-k$ 配对，就得到 $D_n(t)=1+2\sum_{k=1}^{n}\cos(kt)$，所以 $D_n$ 实值且为偶函数。由本节的整周期正交式（取 $\ell=0$），积分只留下 $k=0$ 的一项，故为 $1$。若 $t\in 2\pi\mathbb Z$，原和式中的每项都是 $1$；否则用有限几何和，
$$
D_n(t)=e^{-int}\frac{1-e^{i(2n+1)t}}{1-e^{it}}
      =\frac{\sin((n+\tfrac12)t)}{\sin(t/2)}.
$$
最后一步把 $1-e^{iu}$ 写成 $-2ie^{iu/2}\sin(u/2)$，指数因子相消。当 $\delta\le |t|\le\pi$ 时，分母的绝对值至少为 $\sin(\delta/2)$，而分子的绝对值至多为 $1$。这就给出所需的界。$n=0$ 时，核恒为 $1$。

归一化保证常数函数不会被改动，却不保证权重非负。例如 $D_1(\pi)=1+2\cos\pi=-1$。再看离零的地方：虽然正弦商的分子振荡得越来越快，但一旦为估计误差而取绝对值，正负抵消就不起作用了。

**反例 2.4（Dirichlet 核的绝对尾积分不趋于零）。** 固定任意 $0<\delta<\pi$，则 $\int_{\delta\le |t|\le\pi}|D_n(t)|\,dm(t)$ 在 $n\to\infty$ 时不趋于零。

**证明。** 在 $[\delta,\pi]$ 上，命题 2.3 的正弦商分母介于 $0$ 和 $1$ 之间。因此 $|D_n(t)|\ge|\sin((n+\tfrac12)t)|\ge\sin^2((n+\tfrac12)t)$。只取尾部的正半边就得到
$$
\begin{aligned}
\int_{\delta\le |t|\le\pi}|D_n(t)|\,dm(t)
&\ge \frac1{2\pi}\int_\delta^\pi\sin^2((n+\tfrac12)t)\,dt\\
&=\frac{\pi-\delta}{4\pi}
  +\frac{\sin((2n+1)\delta)}{4\pi(2n+1)}.
\end{aligned}
$$
右端趋于 $(\pi-\delta)/(4\pi)>0$。

## 把截断平均以后

不用逐点修补 $D_n$ 的负值。另一种做法是把前几次截断各取一份，再取平均。比如最初两个核的平均是 $(D_0(t)+D_1(t))/2=1+\cos t$，已经没有负值了。项数更多时，非负性来自一个平方公式。

**定义 2.5（Cesàro 平均与 Fejér 核）。** 对每个非负整数 $n$ 和定义 2.1 中的可积周期函数 $f$，定义
$$
\sigma_n f(x)=\frac1{n+1}\sum_{j=0}^{n}S_j f(x),
\qquad
F_n(t)=\frac1{n+1}\sum_{j=0}^{n}D_j(t).
$$
$\sigma_n f$ 称为部分和的 Cesàro 平均，$F_n$ 称为 Fejér 核。平均从第 $0$ 项算起，共有 $n+1$ 项。

**命题 2.6（Fejér 核的平方公式、归一化与尾界）。** 对每个非负整数 $n$，$F_n$ 是实值偶函数，且对任意 $t\in\mathbb R$，
$$
F_n(t)=\frac1{n+1}\left|\sum_{r=0}^{n}e^{irt}\right|^2\ge0.
$$
它满足
$$
\int_{-\pi}^{\pi}F_n(t)\,dm(t)=1,\qquad
0\le\int_{\delta\le |t|\le\pi}F_n(t)\,dm(t)
\le\frac1{(n+1)\sin^2(\delta/2)}
\quad(0<\delta\le\pi).
$$
若 $f:\mathbb R\to\mathbb C$ 是 $2\pi$ 周期函数，且在 $[-\pi,\pi]$ 上 Riemann 可积，则对所有 $x\in\mathbb R$，
$$
\sigma_n f(x)=(f*F_n)(x)
=\sum_{k=-n}^{n}\left(1-\frac{|k|}{n+1}\right)\widehat f(k)e^{ikx}.
$$

**证明。** 由命题 2.3，平均各个 $f*D_j$，再把有限求和移入积分，便得到 $f*F_n$。频率 $k$ 若满足 $|k|\le n$，便出现在 $|k|,|k|+1,\ldots,n$ 这 $n+1-|k|$ 次截断中。因此 $\sigma_n f$ 的频率权重如上式所示。同理，$F_n$ 中 $e^{ikt}$ 的系数为 $(n+1-|k|)/(n+1)$，而 $|k|>n$ 时没有这一项。

另一方面，展开模平方，
$$
\left|\sum_{r=0}^{n}e^{irt}\right|^2
=\sum_{r=0}^{n}\sum_{s=0}^{n}e^{i(r-s)t}.
$$
当 $0\le k\le n$ 时，满足 $r-s=k$ 的 $s$ 可取 $0,\ldots,n-k$；当 $-n\le k<0$ 时，交换 $r,s$ 来计数。两种情形都有 $n+1-|k|$ 对。除以 $n+1$ 后，所得系数与 $F_n$ 的逐一相同。这就证明了平方公式。实值与偶性也可从 $D_j$ 的平均直接看出。

由命题 2.3，每个 $D_j$ 的积分为 $1$，所以 $F_n$ 的积分也是 $1$。对平方公式中的有限和使用几何和，得到
$$
F_n(t)=
\begin{cases}
\dfrac{1}{n+1}
\left(\dfrac{\sin((n+1)t/2)}{\sin(t/2)}\right)^2,
& t\notin 2\pi\mathbb Z,\\[8pt]
n+1,&t\in 2\pi\mathbb Z .
\end{cases}
$$
第二种情形是因为原和式的 $n+1$ 项全等于 $1$。在 $\delta\le |t|\le\pi$ 上，分子正弦的绝对值至多为 $1$，分母正弦的绝对值至少为 $\sin(\delta/2)$。于是 $F_n(t)\le 1/((n+1)\sin^2(\delta/2))$。积分区域的归一化长度至多为 $1$，这就得到尾界。$\delta=\pi$ 时尾积分为零；$n=0$ 时 $F_0=1$，$\sigma_0 f=\widehat f(0)$。

从频率看，固定的 $k$ 所受的折扣会随 $n$ 增大而消失。但仅凭这一点，还不能把无穷多个频率的误差加在一起估计。平方公式给了另一条路：总权重为 $1$，而对任意固定的 $\delta>0$，离零至少 $\delta$ 的那部分权重会趋于零。核并不是在远处处处为零，而是远处的积分越来越小。

## 一致收敛：把近处和远处分开

卷积中的 $t$ 表示从 $x$ 到取样点 $x-t$ 的位移。要让卷积接近 $f(x)$，近处需要 $f(x-t)$ 与 $f(x)$ 相差不大，远处则只需权重足够小。要对所有 $x$ 同时做到这一点，选取“近处”的范围时就不能依赖于 $x$。

**定理 2.7（Fejér 平均一致收敛）。** 若 $f:\mathbb R\to\mathbb C$ 连续且以 $2\pi$ 为周期，则
$$
\lim_{n\to\infty}\sup_{x\in\mathbb R}|\sigma_n f(x)-f(x)|=0.
$$

**证明。** 连续函数在闭有界区间上有界且一致连续。由周期性，$M=\sup_{x\in[-\pi,\pi]}|f(x)|$ 在整条实线上也是上界。给定 $\varepsilon>0$，在 $[-2\pi,2\pi]$ 上用一致连续性，取 $0<\delta\le\pi$。对任意 $x$ 和 $|t|<\delta$，将 $x$ 按周期平移到 $[-\pi,\pi]$，并把 $x-t$ 作同样的平移，所得两点都在 $[-2\pi,2\pi]$ 上，距离为 $|t|$。因此可以取同一个 $\delta$，使所有这些点都满足 $|f(x-t)-f(x)|<\varepsilon/2$。

由命题 2.6 的卷积公式与积分归一化，可以把 $f(x)$ 放进积分中相减。再用 $F_n\ge0$，得到
$$
\begin{aligned}
|\sigma_n f(x)-f(x)|
&\le\int_{-\pi}^{\pi}|f(x-t)-f(x)|F_n(t)\,dm(t)\\
&\le\frac{\varepsilon}{2}
  +\frac{2M}{(n+1)\sin^2(\delta/2)}.
\end{aligned}
$$
第二步中，$|t|<\delta$ 的部分用 $\varepsilon/2$ 乘以至多为 $1$ 的权重；其余部分用 $2M$ 乘以命题 2.6 的尾界。现在 $\delta$ 已固定，第二项随 $n$ 增大而趋于零，且与 $x$ 无关。因此对充分大的 $n$，上式右端小于 $\varepsilon$，得到一致收敛。

这里收敛的是平均 $\sigma_n f$，不是未经平均的 $S_n f$。若在证明中换回 $D_n$，卷积表示和归一化仍成立，但反例 2.4 表明离零的绝对尾积分不能照此估计为趋于零。

**例题 2.8（折线函数的 Fejér 平均）。** 设 $f$ 是 $[-\pi,\pi]$ 上 $f(x)=|x|$ 的 $2\pi$ 周期延拓。求每个非负整数 $n$ 的 $\sigma_n f$，并用 $x=0$ 处的极限求所有正奇数的平方倒数之和。

**解。** 由定义 2.1，$\widehat f(0)=\pi/2$。对整数 $k\ne0$，偶性使正弦积分为零，分部积分给出
$$
\widehat f(k)
=\frac1\pi\int_0^\pi t\cos(kt)\,dt
=\frac1\pi\left[\frac{t\sin(kt)}{k}+\frac{\cos(kt)}{k^2}\right]_0^\pi
=\frac{(-1)^k-1}{\pi k^2}.
$$
代入命题 2.6 的频率公式，再合并正、负频率，得
$$
\sigma_n f(x)=\frac{\pi}{2}
-\frac4\pi\sum_{\substack{1\le k\le n\\ k\text{ 为奇数}}}
 \left(1-\frac{k}{n+1}\right)\frac{\cos(kx)}{k^2}.
$$
$n=0$ 时，和式为空。由于区间两端取值相同，周期延拓在接缝处也是连续的；折点不影响连续性。定理 2.7 因此给出 $\sigma_n f(0)\to0$。

在 $x=0$ 的和式中，固定一个整数 $K\ge1$，前 $K$ 项的权重逐项趋于 $1$。加权和与未加权级数中 $k>K$ 的部分，各自都不超过 $\sum_{k>K}1/k^2\le 1/K$；后一界由 $1/k^2\le 1/(k-1)-1/k$ 得到。先取足够大的 $K$，再令 $n$ 增大，就可把加权和的极限认作未加权级数。由 $\sigma_n f(0)\to0$，得到
$$
\sum_{\substack{k\ge1\\ k\text{ 为奇数}}}\frac1{k^2}=\frac{\pi^2}{8}.
$$

**反例 2.9（跳点处不一定还原点值）。** 令 $h(x)=1$ 当 $\sin x\ge0$，令 $h(x)=-1$ 当 $\sin x<0$。这是可积的 $2\pi$ 周期函数。对每个非负整数 $n$，都有 $\sigma_n h(0)=0\ne h(0)$，因而 $\sigma_n h$ 不一致收敛到 $h$。

**证明。** 由命题 2.6，$\sigma_n h(0)=\int_{-\pi}^{\pi}h(-t)F_n(t)\,dm(t)$。除 $t=0,\pm\pi$ 外，$h(-t)=-h(t)$；又因为 $F_n$ 是偶函数，正、负半区间的积分恰好相消。有限个点的取值不影响 Riemann 积分，故结果为零。把跳点的取值改成左右两侧的中间值，虽能消去这些点上的误差，却不能使平均一致收敛到改值后的函数：每个平均都是连续的三角多项式，而连续函数的一致极限必连续，改值后的函数仍有跳跃。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 对 $m\in\mathbb Z$，令 $f_m(x)=e^{imx}$。对每个非负整数 $n$，求 $\sigma_n f_m(x)$ 和 $\sup_{x\in\mathbb R}|\sigma_n f_m(x)-f_m(x)|$。分别处理 $n<|m|$ 与 $n\ge |m|$，并说明 $m=0$ 时的结果。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 设 $f,g$ 是定义 2.1 中的可积周期函数，记 $\|u\|_\infty=\sup_{x\in\mathbb R}|u(x)|$。证明对每个非负整数 $n$，
$$
\|\sigma_n f-\sigma_n g\|_\infty\le\|f-g\|_\infty.
$$
再证明，若 $f$ 实值且对所有 $x$ 有 $a\le f(x)\le b$，则也有 $a\le \sigma_n f(x)\le b$。找一个满足 $0\le f\le1$ 的连续 $2\pi$ 周期函数，使 $S_1 f(0)<0$。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 对非负整数 $n$ 和 $0<\delta<\pi$，证明
$$
\left|\int_{\delta\le |t|\le\pi}D_n(t)\,dm(t)\right|
\le \frac{2}{\pi(n+\tfrac12)\sin(\delta/2)}.
$$
提示：在 $[\delta,\pi]$ 上对分子正弦作分部积分。解释为何这个结论与反例 2.4 不矛盾。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 设 $f$ 是定义 2.1 中的可积周期函数，且在 $x_0\in\mathbb R$ 处有有限的左极限 $L_-$ 和右极限 $L_+$。证明 $\sigma_n f(x_0)\to (L_-+L_+)/2$，无论 $f(x_0)$ 取什么值。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设 $f:\mathbb R\to\mathbb C$ 是 $2\pi$ 周期函数，且存在常数 $L\ge0$，使任意 $x,y\in\mathbb R$ 都满足 $|f(x)-f(y)|\le L|x-y|$。证明对每个非负整数 $n$，
$$
\sup_{x\in\mathbb R}|\sigma_n f(x)-f(x)|
\le \frac{\pi L}{n+1}\left(\frac12+\log(n+1)\right).
$$
提示：分别用平方公式和正弦商估计 $F_n(t)$，再选一个合适的分点。

</div>
