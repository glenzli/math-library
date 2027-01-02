# 第二十九章　Orlicz 模量、Luxemburg 范数与 Orlicz 心空间

Orlicz 空间使用一般的凸增长函数刻画积分可积性，并借助 Luxemburg 范数使相应函数空间成为 Banach 空间。本章给出范数的等价单位球判据、互补函数及广义 Hölder 不等式，并分析有界函数的稠密性与增长函数倍增条件的关系。

## 29.1 N 函数、模量与 Luxemburg 范数

在有限测度空间 $(X,\mathcal A,\mu)$ 上，本章考虑实值可测函数。取有限值凸函数 $\Phi:[0,\infty)\to[0,\infty)$，满足 $\Phi(0)=0$、$\Phi(t)>0$ 对 $t>0$ 成立，并且
$$
                \lim_{t\downarrow0}\frac{\Phi(t)}t=0,\qquad
                \lim_{t\to\infty}\frac{\Phi(t)}t=\infty .
$$
这样的增长函数称为 $N$ 函数。记
$$
 \rho_\Phi(f)=\int_X\Phi(|f|)\,d\mu,\qquad
 L^\Phi=\{f:\rho_\Phi(f/r)<\infty\text{ 对某个 }r>0\},
\qquad
 \|f\|_\Phi=\inf\{r>0:\rho_\Phi(f/r)\le1\}.
 \tag{29.1}
$$
函数统一按几乎处处相等识别。$\rho_\Phi$ 是模量，式 (29.1) 中的下确界定义 Luxemburg 范数，二者须予区分。

**定理 29.1（范数与完备性）。** $L^\Phi$ 关于 $\|\cdot\|_\Phi$ 是 Banach 空间。对任意 $r>0$，有精确判据
$$
                        \|f\|_\Phi\le r
                            \quad\Longleftrightarrow\quad \rho_\Phi(f/r)\le1 .
 \tag{29.2}
$$
并且它连续嵌入 $L^1(\mu)$。

**证明。** 凸性给 $\Phi(\theta t)\le\theta\Phi(t)$ 对 $0\le\theta\le1$。又由凸性及原点为零可知 $\Phi(t)/t$ 在正半轴单调不减，由严格正性推出 $\Phi$ 严格递增。故某个尺度上的模量有限时，继续缩小函数总能让模量不超过一。若 $r$ 大于范数，从定义可选取一个不超过 $r$ 的可用尺度；$\Phi$ 递增，故 $r$ 也可用。对 $r$ 从上方逼近，单调收敛给临界尺度可用，得到 (29.2)；反向则直接由定义。

齐次性由换尺度得到。若 $\|f\|_\Phi=0$ 而 $|f|$ 在正测度集合上超过某个 $b>0$，那么让 $r$ 趋零便会由 $\Phi(b/r)\to\infty$ 违反 (29.2)。对 $a,b>0$ 且 $\rho_\Phi(f/a),\rho_\Phi(g/b)\le1$，由单调性与凸性，
$$
 \rho_\Phi\!\left(\frac{f+g}{a+b}\right)
       \le \frac{a}{a+b}\rho_\Phi(f/a)+\frac{b}{a+b}\rho_\Phi(g/b)\le1 .
$$
因此空间对和封闭，并得到三角不等式。

最后取常数 $C$ 使 $t\le C+\Phi(t)$ 对 $t\ge0$ 恒成立，可由无穷端超线性得到。对模量不超过一的函数积分，得 $\|\cdot\|_1\le(C\mu(X)+1)\|\cdot\|_\Phi$。若 $(f_j)$ 在 Orlicz 范数下 Cauchy，则先在 $L^1$ 中趋于某个 $f$，并有子列几乎处处趋于同一极限。对任意 $\varepsilon>0$，当 $i,j$ 足够大，(29.2) 给 $\rho_\Phi((f_i-f_j)/\varepsilon)\le1$；沿上述子列让 $j\to\infty$，由 Fatou 引理得 $\rho_\Phi((f_i-f)/\varepsilon)\le1$。因此 $f_i-f\in L^\Phi$、$f\in L^\Phi$，且同一估计还蕴含 Luxemburg 范数收敛。$\square$

关于这种以函数空间的单位球定义范数的原始工作，可参看 [Luxemburg 的论文](https://repository.tudelft.nl/record/uuid%3A252868f8-d63f-42e4-934c-20956b86783f)。

## 29.2 互补函数与广义 Hölder 不等式

定义互补函数
$$
                 \Psi(s)=\sup_{t\ge0}\{st-\Phi(t)\}\qquad(s\ge0).
 \tag{29.3}
$$
超线性使上确界有限。它是凸函数，并对 $s>0$ 为正：取足够小的 $t>0$ 便使 $\Phi(t)/t<s$。考察 $s$ 趋于零时，固定任意 $\eta>0$，若 $s<\Phi(\eta)/\eta$，则 $t\ge\eta$ 不会给出正值，从而 $0\le\Psi(s)\le s\eta$；所以 $\Psi(s)/s\to0$。无穷端则固定任意大的 $t$，用 $\Psi(s)/s\ge t-\Phi(t)/s$，得比值趋于无穷。故 $\Psi$ 自身也是 $N$ 函数。

**命题 29.2（Young–Orlicz Hölder 界）。** 对 $f\in L^\Phi$、$g\in L^\Psi$，
$$
                         \int_X |fg|\,d\mu
                               \le2\|f\|_\Phi\|g\|_\Psi .
 \tag{29.4}
$$

**证明。** 由 (29.3) 恒有 $st\le\Phi(t)+\Psi(s)$。若两个范数均正，取 $t=|f|/\|f\|_\Phi$、$s=|g|/\|g\|_\Psi$ 并积分；由 (29.2) 两个模量分别至多一。若某范数为零，函数几乎处处为零，结论直接成立。$\square$

常数二来自归一化后两个模量分别不超过一。下一章研究该积分配对是否表示所有连续线性泛函，其中有界函数在 Luxemburg 范数下的稠密性是关键条件。

## 29.3 Orlicz 心空间与倍增条件

定义
$$
              E^\Phi=\{f:\rho_\Phi(f/r)<\infty\text{ 对每个 }r>0\}.
$$
它称为 Orlicz 核心或心空间；心空间要求每个尺度上的模量均有限，而全空间只要求某个尺度上的模量有限。

**定理 29.3（截断核心与倍增条件）。** 在有限测度空间上，$E^\Phi$ 恰好是 $L^\infty$ 在 $L^\Phi$ 范数下的闭包。如果存在 $A,t_0>0$ 使
$$
                    \Phi(2t)\le A\Phi(t)\qquad(t\ge t_0),
 \tag{29.5}
$$
则 $E^\Phi=L^\Phi$。

**证明。** 对 $f\in E^\Phi$，取 $f_M=\operatorname{sgn}(f)\min(|f|,M)$。对任意固定 $r>0$，模量 $\rho_\Phi((f-f_M)/r)$ 被 $\Phi(|f|/r)$ 支配并逐点趋零。由支配收敛和 (29.2)，$\|f-f_M\|_\Phi\to0$。反过来，若可由有界 $g$ 范数逼近 $f$，给定 $r>0$，选取满足 $\|f-g\|_\Phi\le r/2$ 的有界函数。于是
$$
         \rho_\Phi(f/r)\le\tfrac12\rho_\Phi(2(f-g)/r)+
                                     \tfrac12\rho_\Phi(2g/r)<\infty ,
$$
第一项由 (29.2)，第二项用 $\mu(X)<\infty$。这证明闭包的等式。

在 (29.5) 下，逐次倍增可控制任意固定倍率；在 $t<t_0$ 的小值部分，每个固定倍率下的模量被积函数均有有限上界。因此模量只要在一个尺度有限，便在每个尺度有限，结论成立。$\square$

倍增条件约束增长函数在较大自变量处的相对增长幅度；单纯有 $\Phi(t)/t\to\infty$ 并不足以推出它。指数增长正好会留下两种空间的差别。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1** 取 $\Phi(t)=t^p/p$、$1<p<\infty$。求 $\Psi$ 与 $\|f\|_\Phi$，证明此时 $E^\Phi=L^\Phi$。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2** 若 $A$ 可测且 $0<\mu(A)<\infty$，求指标函数 $1_A$ 的 Luxemburg 范数，并说明 $\mu(A)\to0$ 时该范数的极限。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3** 设 $\|f_j\|_\Phi\le M$ 对一族函数成立，$M>0$。利用 $\Phi(t)/t$ 的单调性证明该函数族在 $L^1$ 中一致可积，给出大值部分的显式上界。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4** 对 $p>1$，令 $\Phi(t)=t^p(1+\log(1+t))$。验证它是 $N$ 函数，并给出满足 (29.5) 的统一倍增常数。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5** 在 $(0,1)$ 取 $f_j=j1_{(0,1/j)}$。证明虽然 $\|f_j\|_1=1$，对每个本章的 $N$ 函数都有 $\|f_j\|_\Phi\to\infty$。

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
