# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**1.1** 第 $2$ 模式方程为 $q''+4q'+4q=0$，重根为 $-2$。初值要求 $q(0)=1,q'(0)=0$，所以
$$
q_2(t)=(1+2t)e^{-2t}.
$$
其余模式初值为零，方程的唯一性使其全部恒为零。于是 $u(x,t)=(1+2t)e^{-2t}\phi_2(x)$。求导得 $q_2'=-4t e^{-2t}$、$q_2''=(-4+8t)e^{-2t}$，代入方程与初值均正确。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**1.2** 初速度平方范数为 $2^2=4$，初位移导数的平方范数用正交性得 $1^2\cdot1^2+3^2\cdot(1/2)^2=13/4$。故
$$
E(0)=\tfrac12(4+13c^2/4)=2+13c^2/8.
$$
由能量恒等式且 $E(T)\ge0$，得到 $\int_0^T\|v_x\|_2^2dt\le (2+13c^2/8)/\eta$，对每个 $T\ge0$ 都成立。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**1.3** 此时第 $1$ 模式方程是 $q''+2q'+q=0$，重根 $-1$，初值 $q(0)=0,q'(0)=1$ 给 $q=te^{-t}$。导数为 $(1-t)e^{-t}$，该模式以外的初值为零。由初值能量为 $1/2$，而 $q,q'\to0$ 表明最终能量为零。直接积分，
$$
2\int_0^\infty(1-t)^2e^{-2t}dt
=2\left(\frac12-2\frac14+\frac14\right)=\frac12 .
$$
其中各项积分由分部积分或指数矩公式得到。累计耗散恰等于全部初始能量。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**1.4** 因 $\sum n^2(n^{-2})^2=\sum n^{-2}<\infty$，初位移属于 $H_0^1$，零初速度属于 $L^2$。由于部分和外的模式初值恰好为高频尾，由定理 1.3 的能量估计，
$$
E_{\mathrm{err}}(t)\le\frac{c^2}{2}\sum_{n>N}n^{-2}
\le\frac{c^2}{2}\int_N^\infty x^{-2}dx
=\frac{c^2}{2N}.
$$
这里差值能量按 $(u-u_N,v-v_N)$ 定义。上界对所有时间成立，不需先求每个时间系数。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**1.5** 所有 $n>1$ 的初始系数为零，故它们的唯一系数解为零。第一个模式特征方程为 $r^2+5r+4=(r+1)(r+4)=0$。$q(t)=2e^{-t}$ 满足方程和给定两个初值，因唯一性它就是所求解，所以
$$
E(t)=\tfrac12(4e^{-2t}+4\cdot4e^{-2t})=10e^{-2t}.
$$
再求导得到 $E'=-20e^{-2t}=-\eta\|v_x\|_2^2$，与第一章耗散公式一致。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**2.1** 第 $n$ 模式的方程是 $r^2+n^2r+n^2=0$。$n=1$ 时两根为 $(-1\pm i\sqrt3)/2$，是振荡衰减。$n=2$ 时重根为 $-2$，时间函数由 $e^{-2t}$ 与 $te^{-2t}$ 线性组成。$n=3$ 时两根为 $(-9\pm3\sqrt5)/2$，均为实负数，因此是非振荡的两个指数分支。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**2.2** $\epsilon=\min(1/2,1)=1/2$，且
$$
M=3/2+(1/2)/4=13/8.
$$
于是 $2M=13/4$，指数率 $2\epsilon/M=8/13$，定理给
$$
E(t)\le \frac{13}{4}E(0)e^{-8t/13}.
$$
这一结论同时覆盖所有有限能量初值，也不要求初值只含有限多个空间模式。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**2.3** 对每个 $n>2$，取 $q_n(0)=1$ 和 $q_n'(0)=r_n^{\mathrm{s}}$，只保留这一模式。于是 $q_n(t)=e^{r_n^{\mathrm{s}}t}$，直接由能量公式得 $E(t)=E(0)e^{2r_n^{\mathrm{s}}t}$，且 $E(0)>0$。若某个 $\gamma>2$ 给出共同估计，则 $e^{(2r_n^{\mathrm{s}}+\gamma)t}\le C_0$ 对任意 $t\ge0$。由命题 2.2，$r_n^{\mathrm{s}}\to-1$，故对充分大的 $n$ 有 $2r_n^{\mathrm{s}}+\gamma>0$。再令 $t\to\infty$，左侧发散，矛盾。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**2.4** 因慢根有界，有限能量要求且等价于 $\sum n^{2-2p}<\infty$（这也保证 $\sum |b_n|^2<\infty$），即 $p>3/2$。对固定有限 $t$，因 $r_n^{\mathrm{s}}$ 被两个有限负常数夹住，$\sum n^4|q_n(t)|^2$ 的收敛性等价于 $\sum n^{4-2p}$ 的收敛性；当 $p\le5/2$ 时发散，排除 $H^2$。当 $p>5/2$ 时，此加权平方和有限，正弦部分和在 $H^2(I)$ 中为 Cauchy 列（零阶、一阶与二阶导数的平方范数各由相应 Parseval 和控制），故位移确实属于 $H^2$。所求范围正是 $3/2<p\le5/2$。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**2.5** 快根公式给 $|r_n^{\mathrm f}|\le\eta n^2$，因此 $|b_n|\le\eta/n$，而 $n^2 |a_n|^2=n^{-4}$。两个初值的所需平方和均收敛，故有有限能量解。纯快根输入给 $q_n(t)=n^{-3}e^{r_n^{\mathrm f}t}$，于是
$$
\sum_{n\ge n_0}n^{2k}|q_n(t)|^2
\le\sum_{n\ge n_0}n^{2k-6}e^{-\eta n^2t}<\infty
$$
用于固定 $t>0$ 和任意固定 $k$。最后一步由指数衰减快于任意幂次增长得到。这一初值把所有慢根的系数选成零，故高频位移有强光滑化；定理 2.3 刻意保留只指数于时间而不于波数加快的慢根支路，因此没有这样的结论。二者一致说明时间分支选择的重要性。

</div>
