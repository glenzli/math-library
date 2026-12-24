# 第三十七章　Bell 数的离散鞍点：盒数的高斯涨落怎样传给块数

Dobiński 和式的项 $m^n/m!$ 一开始变大，后来却因阶乘的惩罚而落下去。真正决定 Bell 数大小的，不只是最大的一项，还包括其附近有差不多多宽的一片整数。先用 Stirling 公式找到峰的位置，再用二阶导数给峰宽，就能同时得到 Bell 数的渐近式和随机盒数的高斯极限。不过二阶近似只在峰附近正确，不能直接拿去替代整个无限和；我们还需要一条覆盖两头的衰减估计。最后，独立的 Poisson 空盒在这个越来越宽的尺度上难以察觉，于是均匀分拆的块数拥有同样的极限。

## 37.1 选中心和尺度

对 $n\to\infty$，令 $r=r_n>0$ 唯一满足 $r\mathrm e^r=n$，置

$$
 x=\mathrm e^r=\frac nr,\qquad
 \sigma=\sqrt{\frac{x}{1+r}}.
$$

$r\to\infty$，而 $\sigma\to\infty$、$\sigma/x\to0$。由 Stirling 公式，令

$$
 F_n(y)=n\log y-y\log y+y,\qquad w_m=\frac{m^n}{m!}.
$$

则 $w_m=(2\pi m)^{-1/2}\exp(F_n(m))(1+O(1/m))$。有 $F_n'(y)=n/y-\log y$，$F_n''(y)=-n/y^2-1/y$，故 $F_n$ 唯一的最大点是 $x$，且 $F_n''(x)=-1/\sigma^2$。峰的位置可能不是整数；$\sigma$ 趋于无穷，说明最近整数偏差与峰宽相比可以忽略。

## 37.2 中间的高斯与两头的截断

固定 $L>0$，对 $|m-x|\le L\sigma$ 用 Taylor 公式。此时 $m/x\to1$ 一致成立，在 $y\in[x/2,2x]$ 有 $F_n'''(y)=2n/y^3+1/y^2=O((r+1)/x^2)$，乘上 $(L\sigma)^3$ 后趋零。因此对中央窗口一致地有

$$
 w_m=\frac{\exp(F_n(x))}{\sqrt{2\pi x}}
           \exp\!\left(-\frac{(m-x)^2}{2\sigma^2}\right)(1+o(1)).
$$

坐标 $(m-x)/\sigma$ 的网格间隔为 $1/\sigma$，故中央窗口除以 $\exp(F_n(x))\sigma/\sqrt x$ 后，和式趋于相应的标准高斯积分。

为把窗口扩到全体，先在 $[x/2,2x]$ 用 $-F_n''(y)\ge (r+1)/(4x)$，得 $F_n(m)\le F_n(x)-(m-x)^2/(8\sigma^2)$。在这段里 $\sqrt m$ 至少为 $\sqrt{x/2}$，因此去掉 $L\sigma$ 以内的点，其余和经过同样的归一化可由常数乘两侧 Gaussian 尾控制，且当 $L\to\infty$ 时消失。再处理两端：

- 若 $1\le m<x/2$，$F_n$ 在峰左侧递增，故所有项的指数不超过 $F_n(x/2)\le F_n(x)-x^2/(32\sigma^2)$。只有至多 $x$ 项，指数损失已是 $x(r+1)$ 的常数倍，远胜这个多项式因子。
- 若 $m>2x$，凹性给 $F_n(m)\le F_n(2x)+F_n'(2x)(m-2x)$，而 $F_n'(2x)=-r/2-\log 2$。所以从右端阈值起可按几何级数求和，且起点已经有 $F_n(2x)\le F_n(x)-x^2/(8\sigma^2)$ 的指数损失。

所有外侧界可用同一个 Stirling 上界 $w_m\le C\exp(F_n(m))/\sqrt m$（$m\ge1$）。于是以先令 $n\to\infty$、再令 $L\to\infty$ 的次序，中央高斯已经给出整和。

## 37.3 Bell 数、块数与相邻阶的比值

**定理。** 均匀的 $n$ 标号集合分拆的块数记为 $K_n$。则

$$
 B_n\sim\frac{\exp(nr-n+x-1)}{\sqrt{1+r}},
 \qquad
 \frac{K_n-x}{\sigma}\Longrightarrow N(0,1).
$$

**证明。** 上一节给 $\sum_m w_m\sim\exp(F_n(x))\sigma/\sqrt{x}$。利用 $F_n(x)=nr-n+x$、$\sigma/\sqrt x=1/\sqrt{1+r}$ 及 Dobiński 公式前的 $\mathrm e^{-1}$，得第一个结论。对任意固定标准化阈值，只把中央和求到该阈值，其余中心近似与尾部估计不变。除以完整和之后，$M$ 在中心 $x$、尺度 $\sigma$ 下便趋于标准高斯。由[随机盒模型](36_dobinski_bell_numbers_and_poisson_empty_boxes.md)，$K_n=M-E$，且 $E\sim\operatorname{Poisson}(1)$。因为 $\sigma\to\infty$，$E/\sigma$ 依概率趋零，故 $K_n$ 有同样的极限。

**推论。** 对固定非负整数 $j$，$B_{n-j}/B_n\sim x^{-j}$。确实，充分大的 $n$ 下由盒数分布得比值为 $\mathbb E M^{-j}$。在 $M\ge x/2$ 时，$(x/M)^j$ 有统一上界 $2^j$，且归一化盒数的集中性使其依概率趋于一。而 $M<x/2$ 的概率按上一节左端估计指数小，乘上 $(x/M)^j\le x^j$ 也趋零。因此 $\mathbb E(x/M)^j\to1$。也可以细比两个相邻阶的鞍点主项来求此比值；这里用盒数分布的集中性，省去了另行展开鞍点随阶数的变化。

## 习题

<div data-mb-exercise="ch37-ex01">

由 $r+\log r=\log n$ 找到 $r$ 的二阶近似 $r=\log n-\log\log n+O(\log\log n/\log n)$，并化简 $x,\sigma$ 的首阶量级。

</div>

<div data-mb-exercise="ch37-ex02">

把 Bell 数的渐近式改写为 $\log B_n$ 的加法展开，保留到 $o(1)$，并说明为什么 $\mathrm e^{-1}$ 不能在这个精度下丢掉。

</div>

<div data-mb-exercise="ch37-ex03">

对固定实数 $t$，令 $m_t=\lfloor x+t\sigma\rfloor$ 与 $m_0=\lfloor x\rfloor$。求 $w_{m_t}/w_{m_0}$ 的极限，并解释为什么舍去小数部分不会影响它。

</div>

<div data-mb-exercise="ch37-ex04">

用块数的高斯极限求 $\Pr(|K_n-x|\le\sigma)$ 的极限，并说明为什么 $K_n/x$ 依概率趋于一。

</div>

<div data-mb-exercise="ch37-ex05">

对随机分拆，由相邻阶比值求两个指定标号同块的概率首阶式，并求大小恰为固定 $j\ge1$ 的块数的期望首阶式。

</div>
