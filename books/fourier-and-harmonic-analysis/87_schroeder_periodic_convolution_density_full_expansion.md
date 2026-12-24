# 第八十七章 Schröder 周期卷积密度的全阶展开

第86章已由 Schröder 解析函数的局部逆得到尺度密度的定量误差与第一个卷积修正。本章将整个有限阶 Taylor 展开传递至概率密度，并利用极限测度的乘法尺度关系，把各个卷积项化为具有确定指数的光滑周期系数。同时给出同阶累计概率及导数渐近，说明哪一项必定严格非零，哪一项可能退化。

## 87.1 卷积密度的尺度关系

沿用 $p=p_1\in(0,1)$、$\beta=-\log p/\log\mu>0$，以及 Schröder 极限测度 $\sigma(dx)=g(x)dx$。第80章的尺度关系可写为：对 Borel 集 $A\subseteq[0,\infty)$，

$$
\sigma(\mu A)=p^{-1}\sigma(A)=\mu^\beta\sigma(A).
$$

等价地，令 $D_\mu:s\mapsto\mu s$，则 $(D_\mu)_\#\sigma=p\sigma$。因卷积与线性缩放交换，$(D_\mu)_\#\sigma^{*\ell}=p^\ell\sigma^{*\ell}$。对密度做换元，

$$
g_\ell(\mu x)=\mu^{\ell\beta-1}g_\ell(x)
$$

几乎处处成立；由第86章各卷积密度在正半轴上的光滑性可推广为处处等式。定义光滑正周期函数

$$
b_\ell(x)=x^{1-\ell\beta}g_\ell(x)>0,\qquad b_\ell(\mu x)=b_\ell(x).
$$

特别 $b_1=b$ 即第85章的首项系数。每个固定 $\ell$ 的 $b_\ell$ 在基本区间 $[1,\mu]$ 上有统一正下界与有限上界，同时由周期性推广到整个正半轴。尽管如此，各阶导数归一化系数并不必严格为正。

## 87.2 逆函数系数的任意有限阶展开

设局部逆 $H(w)=\sum_{\ell\ge1}h_\ell w^\ell$，$h_1=1$。固定整数 $M\ge1$，第86.2节给

$$
K_n(z)=\sum_{\ell=1}^M h_\ell p^{(\ell-1)n}K(z)^\ell+O_{R,M}(p^{Mn})
$$

在任意固定子圆盘上一致。用第86.3节的密度转换估计，任取非负整数 $r$ 及正紧区间 $I$，

$$
\left\|g_n-\sum_{\ell=1}^M h_\ell p^{(\ell-1)n}g_\ell\right\|_{C^r(I)}
=O_{I,M,r}(p^{Mn}).
$$

而 $g_n(v)=\mu^{n(\beta-1)}f_1(\mu^{-n}v)$，故对每个足够小的 $x>0$ 写唯一 $x=\mu^{-n}v$、$1\le v<\mu$，则

$$
\begin{aligned}
f_1(x)
&=\mu^{-n(\beta-1)}g_n(v)\\
&=\sum_{\ell=1}^M h_\ell\mu^{-n(\ell\beta-1)}g_\ell(v)
+O(\mu^{-n((M+1)\beta-1)})\\
&=\sum_{\ell=1}^M h_\ell x^{\ell\beta-1}b_\ell(x)
+O(x^{(M+1)\beta-1}).
\end{aligned}
$$

最后一步使用 $v$ 在固定区间且周期系数 $b_\ell(v)=b_\ell(x)$。于是

$$
\boxed{f_1(x)=\sum_{\ell=1}^M h_\ell x^{\ell\beta-1}b_\ell(x)+O_M(x^{(M+1)\beta-1})\quad(x\downarrow0).}
$$

这是每个有限截断阶数下的一致尺度渐近，不声称把 $M\to\infty$ 后得到收敛的无穷密度展开，因为卷积阶数的常数以及逆函数系数可能增长。

由第86章 $h_2=\cdots=h_{k-1}=0$、$h_k=-a_k<0$。取 $M=k$，因 $b_k$ 严格正且有统一下界，得到

$$
x^{\beta-1}b_1(x)-f_1(x)\sim a_k x^{k\beta-1}b_k(x).
$$

所以首个偏离项在全部充分小正点严格为正，是具有确定符号的非零修正，并非只是在某个尺度子序列上出现。

## 87.3 累计概率的相应周期展开

定义

$$
B_\ell(x)=\int_0^1 u^{\ell\beta-1} b_\ell(xu)\,du.
$$

由于 $\ell\beta>0$ 且 $b_\ell$ 有统一正上下界，该积分有限、严格正且乘法周期。由第87.1节也有 $\sigma^{*\ell}([0,x])=x^{\ell\beta}B_\ell(x)$。将密度的有限阶展开从零积分到 $x$，各误差项可积，因为 $(M+1)\beta-1>-1$，于是

$$
F_W(x)=\sum_{\ell=1}^M h_\ell x^{\ell\beta}B_\ell(x)
+O_M(x^{(M+1)\beta}).
$$

特别首项与第85章分布函数周期一致，而首个修正为 $-a_k x^{k\beta}B_k(x)$。用 $F_W$ 的相对首项除法，还得到

$$
\frac{F_W(x)}{x^\beta B_1(x)}
=1-a_k x^{(k-1)\beta}\frac{B_k(x)}{B_1(x)}+O(x^{k\beta}).
$$

因为 $B_1$ 有严格正的下界，所以这个除法合法。不可把分布函数和密度的周期比值混用：二者通过积分核相联，但通常不是同一个函数。

## 87.4 任意阶导数的尺度渐近

对固定非负整数 $r$，设

$$
b_{\ell,r}(x)=x^{1+r-\ell\beta}g_\ell^{(r)}(x).
$$

通过第87.1节的尺度恒等式求导，得到 $b_{\ell,r}(\mu x)=b_{\ell,r}(x)$。由第87.2节的 $C^r$ 估计，

$$
\mu^{n(\beta-1-r)}f_1^{(r)}(\mu^{-n}v)
=\sum_{\ell=1}^M h_\ell p^{(\ell-1)n}g_\ell^{(r)}(v)+O(p^{Mn})
$$

在基本区间一致。与密度本身相同的尺度代换给

$$
f_1^{(r)}(x)=\sum_{\ell=1}^M h_\ell x^{\ell\beta-1-r}b_{\ell,r}(x)
+O_{M,r}(x^{(M+1)\beta-1-r}).
$$

对 $r>0$ 只保证周期系数光滑和有界，并不保证其正性或远离零。因此不能在未检查其非零性的情况下，将这一加性展开变成对应导数的相对等价。

最后，应将这个结果理解为尺度迭代解析结构与密度正半轴光滑性相结合的具体产物。若去掉有限正整数后代、非确定和 $p_1>0$ 等假设，Schröder 逆的局部方程或之前的 Fourier 衰减可能改变，当前展开不能无条件推广。

## 习题

<div data-mb-exercise="ch87-ex01">

从 $(D_\mu)_\#\sigma=p\sigma$ 推导 $\sigma^{*\ell}$ 的缩放关系，并严格说明其密度的尺度恒等式为何处处成立。

</div>
<div data-mb-exercise="ch87-ex02">

设 $P(z)=\tfrac34 z+\tfrac14 z^3$，求原密度相较于首项的第一个非零修正的幂次及符号，并写出相关周期函数。

</div>
<div data-mb-exercise="ch87-ex03">

由密度的有限阶展开证明累计概率的同阶展开，特别解释积分余项为什么至少比最后保留项多一个 $x^\beta$ 的因子。

</div>
<div data-mb-exercise="ch87-ex04">

对 $P(z)=p z+(1-p)z^2$，利用第86章习题的逆函数系数，写出 $M=3$ 时密度的前三项渐近式。

</div>
<div data-mb-exercise="ch87-ex05">

表达 $b_{\ell,1}$ 与 $b_\ell$ 的关系，验证其乘法周期，并给出一个说明即使 $b_\ell$ 为正常数，$b_{\ell,1}$ 也未必严格正的形式例子。

</div>

[本章习题解答](SOLUTIONS.md#第八十七章)
