# 第四十九章　Chebyshev 节点上的正 Hermite–Fejér 插值

插值多项式一定要匹配导数吗？也可以只读取函数值，再人为地把节点处的导数都规定为零。通常这听上去像是引入了错误信息，但在 Chebyshev 节点上，这个选择得到的每个权重都非负。于是高次插值既通过原来的数据点，又保留了加权平均应有的稳定性；代价是即使输入为直线，也不再精确再现它。

## 49.1 双节点条件与显式权重

令 $\theta_j=(j-\tfrac12)\pi/n$，$x_j=\cos\theta_j$，$j=1,\ldots,n$。记 $T_n(\cos\theta)=\cos(n\theta)$。Hermite–Fejér 算子 $H_n$ 将 $f$ 送到唯一的次数不超过 $2n-1$ 的多项式，满足

$$
(H_nf)(x_j)=f(x_j),\qquad (H_nf)'(x_j)=0\quad(1\le j\le n).
$$

唯一性：两个解的差在每个节点都有至少二重根，故除非差为零，否则次数至少 $2n$。为得到存在性，设 $\ell_j(x)=T_n(x)/(T_n'(x_j)(x-x_j))$，在 $x_j$ 以连续值 $1$ 定义。令

$$
h_j(x)=\bigl(1-2\ell_j'(x_j)(x-x_j)\bigr)\ell_j(x)^2.
$$

对其它节点 $\ell_j$ 已经消失，平方后连导数也为零；在 $x_j$，括号中的一次项恰好抵消平方的导数。因此 $H_nf(x)=\sum_j f(x_j)h_j(x)$。

Chebyshev 多项式满足 $(1-x^2)T_n''-xT_n'+n^2T_n=0$，可直接对 $\cos(n\theta)$ 作两次变量代换求导得到。在 $x_j$，有 $2\ell_j'(x_j)=T_n''(x_j)/T_n'(x_j)=x_j/(1-x_j^2)$。又由一次变量代换 $T_n'(x_j)^2=n^2/(1-x_j^2)$，从而

$$
h_j(x)=\frac{1-x x_j}{n^2}\left(\frac{T_n(x)}{x-x_j}\right)^2.
$$

于是 $h_j\ge0$ 在 $[-1,1]$ 上成立。因常数 $1$ 满足相应的插值条件，$\sum h_j=1$。所以 $H_nf$ 在每一点都在节点值的最小值和最大值之间，并且作为 $C[-1,1]$ 上的算子，$\|H_n\|_{\infty\to\infty}=1$。

## 49.2 用二次距离检验局部化

由权重公式和对称性 $\sum_j x_j=0$，有一个精确恒等式：

$$
\sum_{j=1}^n h_j(x)(x_j-x)^2
=\frac{T_n(x)^2}{n^2}\sum_{j=1}^n(1-x x_j)
=\frac{T_n(x)^2}{n}.
$$

在 $x=x_j$ 时也是成立的，可以由连续性补上。因而对固定 $d>0$，

$$
\sum_{|x_j-x|\ge d} h_j(x)\le \frac1{nd^2}.
$$

对连续 $f$，将误差和分成近、远两类，得 $\|H_nf-f\|_\infty\le\omega_f(d)+2\|f\|_\infty/(nd^2)$，其中 $\omega_f$ 是普通连续模。先取 $d$ 小，再将 $n$ 取大，就得到一致收敛。证明不要求精确再现一次函数，只要求正权总和为一、权重逐渐集中在评价点附近。

## 49.3 角度网格读出更快的 Lipschitz 界

若 $f$ 的 Lipschitz 常数为 $L$，误差至多 $L\sum_j h_j(x)|x_j-x|$。由上一节 Cauchy–Schwarz 只有 $L/\sqrt n$；这里可把距离拆到角度网格上得到更强的界。写 $x=\cos\theta$，对 $\theta\ne\theta_j$ 置 $A=\sin((\theta+\theta_j)/2)$、$B=|\sin((\theta-\theta_j)/2)|$，则 $A\ge B>0$，且

$$
\frac{1-x x_j}{|x-x_j|}
=\frac{A^2+B^2}{2AB}\le\frac1B\le\frac{\pi}{|\theta-\theta_j|}.
$$

第一步用和差化积；$A^2-B^2=\sin\theta\,\sin\theta_j\ge0$；最后一步用正弦在 $[0,\pi/2]$ 的弦下界。设 $\theta_{j_0}$ 最近。它与 $\theta$ 距离至多 $\pi/(2n)$，且 $|\cos n\theta|\le n|\theta-\theta_{j_0}|$，故该项对一次距离和的贡献至多 $\pi^2/(2n)$。其余项的距离至少 $(|j-j_0|-1/2)\pi/n$，每个 $|j-j_0|$ 至多出现两次。用 $|\cos n\theta|\le1$ 逐项求和，得到

$$
\sup_x\sum_j h_j(x)|x_j-x|
\le \frac{\pi^2}{2n}+\frac{2}{n}\sum_{m=1}^{n-1}(m-\tfrac12)^{-1}
=O\left(\frac{1+\log n}{n}\right).
$$

评价点若正好是节点，则距离和为零，不用对除零的中间式强行赋值。

## 49.4 某些 Lipschitz 函数真的出现对数

取 $f(t)=|t|$，在 $x=0$ 评价。$n$ 偶数时 $T_n(0)^2=1$ 且节点没有零，故

$$
(H_n f)(0)=\frac1{n^2}\sum_{j=1}^n\frac1{|x_j|}.
$$

角度离 $\pi/2$ 的距离，从最近到最远依次为 $(m+\frac12)\pi/n$，成对出现。因为 $|x_j|=\sin|\theta_j-\pi/2|\le|\theta_j-\pi/2|$，上式至少为常数乘 $\log n/n$。因此对所有 Lipschitz 数据不能把上一节的对数统一扔掉。若 $n$ 是奇数，零本身是插值节点，误差在这个点却恰好为零。下一章将看到，即便函数光滑，这种随 $n$ 与位置变化的振荡也不会完全消失。

## 49.5 习题

<div data-mb-exercise="ch49-ex01">

令 $n=2$。显式求 $H_2(t)(x)$ 和 $H_2(t^2)(x)$；核对它们在 $x=\pm1/\sqrt2$ 的值与导数。

</div>

<div data-mb-exercise="ch49-ex02">

直接用 $h_j$ 的公式证明 $\sum_j h_j(1)|x_j-1|=1/n$。给出在 $x=-1$ 的对应恒等式。

</div>

<div data-mb-exercise="ch49-ex03">

对 $0<\beta\le2$，证明 $\sum_j h_j(x)|x_j-x|^\beta\le (T_n(x)^2/n)^{\beta/2}$。若 $f$ 满足指数 $0<\beta\le1$ 的 Hölder 条件，这给出什么一致误差界？

</div>

<div data-mb-exercise="ch49-ex04">

$n=2m$ 时，写出 $(H_n|\cdot|)(0)$ 的含正弦倒数的精确和；用正弦的两个界把它夹在常数倍的 $(1+\log n)/n$ 之间。

</div>

<div data-mb-exercise="ch49-ex05">

当 $n\ge2$，选一个正节点 $x_j$，证明 $x>1/x_j$ 时 $h_j(x)<0$。构造一个在 $[-1,1]$ 上处处非负的多项式输入，使插值多项式在这段区间外取负。

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
