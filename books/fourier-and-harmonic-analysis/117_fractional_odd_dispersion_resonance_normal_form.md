# 第一百一十七章 一般奇幂色散的共振因子与二次正常形

上一章用速度差衡量两个线性波包在时空中的分离。本章考察非线性乘积进入第三个频率时，输入相位和与输出相位之间的失配。对于奇幂相位，这个失配具有一个推广 Airy 三次共振恒等式的双侧因子界，由此可以判断二次正常形到底增益还是损失空间导数。正常形除以相位失配时，低输入频率和接近相消的输出频率都是潜在退化位置，需要在因子界里显式区分。

## 117.1 三频共振的因子化尺度

固定 $\beta>1$，定义实奇函数 $\phi(\xi)=\operatorname{sgn}(\xi)|\xi|^\beta$（$\phi(0)=0$），及二次共振差

$$
\Omega(k,\ell)=\phi(k+\ell)-\phi(k)-\phi(\ell).
$$

令 $n=k+\ell$、$M=\max(|k|,|\ell|,|n|)$。我们要证明对于 $k\ell n\ne0$，

$$
c_\beta|k\ell n|M^{\beta-3}
\le|\Omega(k,\ell)|\le C_\beta|k\ell n|M^{\beta-3}.
$$

**证明。** 首先对正数 $a,b$，假设 $a\le b$，置 $t=a/b\in(0,1]$。写

$$
(a+b)^\beta-a^\beta-b^\beta=b^\beta[(1+t)^\beta-1-t^\beta].
$$

函数 $F(t)=((1+t)^\beta-1-t^\beta)/t$ 在 $(0,1]$ 连续，严格正（因为 $\beta>1$，或由积分 $(a+b)^\beta-b^\beta>\int_0^a\beta r^{\beta-1}dr=a^\beta$），且当 $t\downarrow0$ 趋于 $\beta>0$。所以 $F$ 延拓到 $[0,1]$ 后有正下界及有限上界。得到

$$
(a+b)^\beta-a^\beta-b^\beta\asymp_\beta \min(a,b)(a+b)^{\beta-1}.
$$

若 $k,\ell$ 同号，可用奇性化为正数情形，且 $|n|=|k|+|\ell|$。若异号且非零和，例如 $k>0,\ell<0,n>0$，则 $k=|\ell|+n$，所以

$$
\Omega=n^\beta-(|\ell|+n)^\beta+|\ell|^\beta.
$$

绝对值仍由同一个正数差的尺度控制。其他异号情形由交换两输入及同时改变符号化为此情形。

综上三个量 $|k|,|\ell|,|n|$ 中最大者等于另外两者之和。令最小量为 $m>0$，则中间量位于 $[M/2,M]$，所以 $|k\ell n|\asymp mM^2$。上述正数估计给 $|\Omega|\asymp m M^{\beta-1}$，也就是所需因子界。若 $k=0$、$\ell=0$ 或 $n=0$，由定义与奇性确实有 $\Omega=0$；反向由下界可知没有其他实二次共振。

当 $\beta=3$，恰有 $\Omega=3k\ell n$，与经典周期 Airy 正常形一致。当 $\beta$ 趋向 $1$，相位趋向线性函数，所有二次共振差都趋于零，故上述双侧常数的正下界不能对 $\beta\downarrow1$ 保持统一。

## 117.2 周期正常形的符号

在 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ 上，使用 Fourier 系数 $\widehat f(k)=(2\pi)^{-1}\int_0^{2\pi}f(x)e^{-ikx}dx$。对零均值三角多项式 $f,g$，定义

$$
\widehat{\mathcal N_\beta(f,g)}(n)=
\sum_{\substack{k+\ell=n\\k\ell\ne0}}
\frac{n}{\Omega(k,\ell)}\widehat f(k)\widehat g(\ell),\qquad n\ne0,
$$

且输出零频率定义为零。这个符号正好来自散度型二次项的时间积分分部。由上一节，

$$
\left|\frac n{\Omega(k,\ell)}\right|
\asymp_\beta \frac{M^{3-\beta}}{|k\ell|}.
$$

若高低输入分别为 $|k|\asymp N$、$|\ell|\asymp m\ll N$，输出也与 $N$ 同阶，符号为 $N^{2-\beta}/m$；若高频输入几乎反射、$|k|\asymp|\ell|\asymp N$，输出很小但非零，符号为 $N^{1-\beta}$。后者可见小输出频率因子被散度型非线性消去，不像二次共振分母单独出现时那样奇异。

## 117.3 Sobolev 导数阶的充要尺度

对于零均值函数，用范数 $\|f\|_{H^\sigma}=(\sum_{k\ne0}|k|^{2\sigma}|\widehat f(k)|^2)^{1/2}$；它与同阶普通非齐次 Sobolev 范数在零均值子空间上等价。

**定理（周期双线性正常形界）。** 对 $\sigma\ge\max(0,2-\beta)$，存在常数 $C_{\sigma,\beta}$，使

$$
\|\mathcal N_\beta(f,g)\|_{H^{\sigma+\beta-2}}
\le C_{\sigma,\beta}\|f\|_{H^\sigma}\|g\|_{H^\sigma}.
$$

此外，对于固定这样的 $\sigma$，不能将输出的指数统一提高为 $\sigma+\beta-2+\epsilon$（任意 $\epsilon>0$）。

**证明。** 设 $r=\sigma+\beta-2\ge0$。利用 $|n|\le M\le2\max(|k|,|\ell|)$，

$$
|n|^r\left|\frac n\Omega\right|
\le C M^{\sigma+1}/(|k\ell|)
\le C\left(\frac{|k|^\sigma}{|\ell|}+\frac{|\ell|^\sigma}{|k|}\right).
$$

最后一步按哪一个输入频率更大分割即可，例如 $|k|\ge|\ell|$ 时 $M\asymp|k|$，主项为 $|k|^\sigma/|\ell|$。将其用到 Fourier 系数卷积，Young 不等式给

$$
\|\mathcal N_\beta(f,g)\|_{H^r}
\le C\left(\||k|^\sigma\widehat f(k)\|_{\ell^2}\|\widehat g(\ell)/|\ell|\|_{\ell^1}
+\|\widehat f(k)/|k|\|_{\ell^1}\||\ell|^\sigma\widehat g(\ell)\|_{\ell^2}\right).
$$

因 $\sigma\ge0$，由 Cauchy–Schwarz 及 $\sum_{k\ne0}k^{-2}<\infty$，

$$
\|\widehat g(k)/|k|\|_{\ell^1}
\le\left(\sum_{k\ne0}|k|^{-2-2\sigma}\right)^{1/2}\|g\|_{H^\sigma}.
$$

同样控制另一项，得所求界。由 Fourier 多项式在零均值 Sobolev 中稠密，该双线性映射连续延拓。

为了检验最优阶数，取单频 $f_N=N^{-\sigma}e^{iNx}$、$g=e^{ix}$，其 $H^\sigma$ 范数均为一。$n=N+1$，由前节高低频符号的双侧估计 $|(N+1)/\Omega(N,1)|\asymp N^{2-\beta}$。若输出指数为 $\sigma+\theta$，则

$$
\|\mathcal N_\beta(f_N,g)\|_{H^{\sigma+\theta}}\asymp N^{\theta+2-\beta}.
$$

故当 $\theta>\beta-2$ 时右端趋无穷，任何一致双线性界都不可能。证毕。

当 $\beta>2$，这给正的空间平滑阶 $\beta-2$；$\beta=2$ 时只保持原阶；$1<\beta<2$ 时为一个负的阶数，即这类二次正常形会损失导数。定理给的是指定 $\sigma$ 范围内的结论；若 $\sigma<\max(0,2-\beta)$，尚需额外低正则性分析，不能仅由这个证明宣称失败。

## 117.4 正常形来自怎样的时间积分

考虑零均值周期模型形式方程

$$
\partial_t u=i\phi(D)u+\tfrac12\partial_x(u^2).
$$

以下恒等式可先在对有限 Fourier 模作投影的 Galerkin 方程中严格推导，和式中只保留允许的频率；或对足够光滑且级数可逐项微分的解使用。非线性零频率自动为零，均值保持。

令 $a_n(t)=e^{-it\phi(n)}\widehat u(n,t)$，则

$$
a_n'(t)=\frac{in}{2}\sum_{k+\ell=n}e^{-it\Omega(k,\ell)}a_k(t)a_\ell(t).
$$

对非零 $n$，零均值只留下 $k\ell\ne0$，共振因子下界保证 $\Omega\ne0$。由 $(e^{-it\Omega})'=-i\Omega e^{-it\Omega}$，逐项时间积分分部，

$$
\begin{aligned}
a_n(t)-a_n(0)
={}&-\sum_{k+\ell=n}\frac n{2\Omega}
[e^{-it\Omega}a_k(t)a_\ell(t)-a_k(0)a_\ell(0)]\\
&+\sum_{k+\ell=n}\frac n{2\Omega}
\int_0^t e^{-ir\Omega}
[a_k'(r)a_\ell(r)+a_k(r)a_\ell'(r)]dr .
\end{aligned}
$$

两项求和均排除零输入频率。边界项正是 $\mathcal N_\beta$（差一个因子 $1/2$ 及可由线性传播恢复的相位），所以第3节解释了该边界项的空间阶。剩余积分代回方程后是三次项，要证明非线性解存在、唯一性或更长时间存在仍需额外的三次估计；这个二次代数恒等式本身并不能直接承担这些结论。

## 习题

<div data-mb-exercise="ch117-ex01">

对正数 $a,b$ 且 $\beta>1$，证明 $(a+b)^\beta-a^\beta-b^\beta\asymp\min(a,b)(a+b)^{\beta-1}$，并核对 $\beta=2$ 的精确公式。

</div>

<div data-mb-exercise="ch117-ex02">

设 $k=N$、$\ell=-N+1$，$N\ge2$ 整数。估计奇幂色散的 $\Omega$ 及 $n/\Omega$，说明与单独求 $1/\Omega$ 的区别在一般小输出 $n$ 下如何体现。

</div>

<div data-mb-exercise="ch117-ex03">

当 $\beta=3$，写出正常形的精确乘子，证明对任意 $\sigma\ge0$ 有输出 $H^{\sigma+1}$ 增益，并给出锐阶反例。

</div>

<div data-mb-exercise="ch117-ex04">

当 $\beta=3/2$，在 $\sigma\ge1/2$ 时写出正常形 Sobolev 界，并证明不能换成一个正导数增益的估计。

</div>

<div data-mb-exercise="ch117-ex05">

设 Galerkin 模型恰有非零输入对应 $\Omega\ne0$，从交互变量积分方程推导二次边界项和剩余积分；解释为何零均值条件与非零输出条件都需要明确。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十七章)
