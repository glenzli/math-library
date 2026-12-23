# 第十六章　为什么有的锁频区间只在二阶才看得见

第十五章算出正弦圆映射的整数锁频区间：一步的位置变化可以恰好是整数。但要判断每两步走一圈，或者每五步走两圈，就要把映射真正复合两次、五次，而不能只把单步极值除以步数。一个有用的改写是先固定初相位，再解出恰好返回所需的频率参数。所有初相位给出的参数构成一张完整的图，把这张图向参数轴投影就是锁频区间。弱驱动时，它的一阶变化可由一圈内的有限平均算出；若这项恰好抵消，还要再看下一阶，不能宣判没有锁频。

## 16.1 对每个初相位解一次参数

取实轴提升
$$
F_{\omega,\varepsilon}(x)=x+\omega+\varepsilon f(x),
$$
其中 $f$ 是实值、一周期、二次连续可微函数，$\varepsilon\ge0$ 且 $\varepsilon\|f'\|_\infty<1$，故提升严格递增。固定既约有理数 $p/q$，$q\ge1$，记 $a=p/q$。整数 $p$ 可以为负，这里用的是实值提升的旋转数。

**命题 16.1（锁住有理数的区间）。** 对每个 $x$ 存在唯一的参数 $\omega=W_\varepsilon(x)$ 满足
$$
F_{\omega,\varepsilon}^q(x)=x+p.
$$
$W_\varepsilon$ 是连续的一周期函数，且
$$
\{\omega:\rho(F_{\omega,\varepsilon})=p/q\}
=[\min_x W_\varepsilon(x),\max_x W_\varepsilon(x)].
$$
当一个点在图上满足 $W'_\varepsilon(x)>0$ 时，对应的周期轨道局部吸引；当 $W'_\varepsilon(x)<0$ 时，对应轨道局部排斥。极值点上的返回映射导数等于一，不能仅凭此断言极值是非退化折叠。

**证明。** 令 $H(x,\omega)=F_{\omega,\varepsilon}^q(x)-x-p$。沿轨道 $x_0=x,\ x_{j+1}=F_{\omega,\varepsilon}(x_j)$，参数导数从 $\partial_\omega x_0=0$ 出发，按
$$
\partial_\omega x_{j+1}
=1+(1+\varepsilon f'(x_j))\partial_\omega x_j
$$
更新，得 $\partial_\omega H\ge1$。另一方面逐步求和可知 $H$ 离 $q\omega-p$ 的距离至多 $q\varepsilon\|f\|_\infty$。所以它对固定 $x$ 随 $\omega$ 严格增，从负无穷到正无穷，有唯一零点。隐函数定理给出 $W_\varepsilon$ 的可微性；提升等变性和根唯一性给出周期性。第十五章的有理旋转数判定恰好等价于 $H$ 至少有一个零点。因此锁频集合就是 $W_\varepsilon$ 的像；连续周期函数的像是闭区间。最后在零点曲线上有 $H_x=-H_\omega W'_\varepsilon$，故那里
$$
(F_{\omega,\varepsilon}^q)'(x)=1-H_\omega W'_\varepsilon(x)>0.
$$
当 $W'_\varepsilon$ 为正时导数小于一，局部压缩；为负时导数大于一，局部逆映射压缩，故正向排斥。

**例题 16.2（一个有理区间可以精确求出）。** 取 $f(x)=\cos(2\pi q x)$。证明 $p/q$ 的锁频区间恰为 $[a-\varepsilon,a+\varepsilon]$。

**解。** 把 $F$ 写成平移 $T_a$ 与 $G(x)=x+\omega-a+\varepsilon f(x)$ 的复合。因为 $f(x+a)=f(x)$，两者交换。于是 $F^q-p=G^q$，它有不动点当且仅当 $G$ 有不动点：若 $G(x)>x$，保序性使 $G^q(x)>x$，小于时同理。$G$ 的不动点方程就是 $\omega-a=-\varepsilon\cos(2\pi qx)$，恰得到所述区间。虽然这条证明只求了一个锁频值，$F$ 在区间外仍可能具有别的有理旋转数。

## 16.2 一阶只保留分母的整数倍频

**定理 16.3（有限共振平均）。** 记
$$
A_q(x)=\frac1q\sum_{j=0}^{q-1}f(x+ja).
$$
则对所有 $x$ 一致有
$$
\left|W_\varepsilon(x)-a+\varepsilon A_q(x)\right|
\le (q-1)\|f'\|_\infty\|f\|_\infty\,\varepsilon^2.
$$
因此锁频端点分别为 $a-\varepsilon\max A_q+O(\varepsilon^2)$ 与 $a-\varepsilon\min A_q+O(\varepsilon^2)$，宽度为 $\varepsilon(\max A_q-\min A_q)+O(\varepsilon^2)$。若 $f(x)=\sum_{k\in\mathbb Z}\widehat f(k)e^{2\pi i kx}$，则 $A_q$ 保留且只保留 $q\mid k$ 的项。

**证明。** 在 $\omega=W_\varepsilon(x)$ 上，把 $q$ 步位移相加得 $q(\omega-a)=-\varepsilon\sum_{j=0}^{q-1}f(x_j)$，故 $|\omega-a|\le\varepsilon\|f\|_\infty$。于是
$$
|x_j-(x+ja)|\le j\bigl(|\omega-a|+\varepsilon\|f\|_\infty\bigr)
\le 2j\varepsilon\|f\|_\infty.
$$
在位移和式中把 $f(x_j)$ 换成 $f(x+ja)$，逐项用均值定理，最后除以 $q$，得到的误差至多 $\varepsilon^2 (2/q)\|f'\|_\infty\|f\|_\infty\sum_{j=0}^{q-1} j$，化简即为所述上界。一致误差不会增大取极值的误差，故得到两个端点。对于 Fourier 项，平均乘数是 $q^{-1}\sum_{j=0}^{q-1}e^{2\pi i k j p/q}$。若 $q\mid k$，每项都等于一；否则由既约性和有限等比和，平均为零。$f$ 二次连续可微保证系数可求和，从而可以逐项平均。

这个误差界控制固定 $q$；若让 $q$ 随 $\varepsilon$ 增大，不能把 $O(\varepsilon^2)$ 当作与分母无关的常数。也没有说一个共振谐波缺失就完全没有锁频。锁频曲面及其边界的更一般数值延拓可参见 [Schilder 与 Peckham 的研究](https://www.d.umn.edu/~bpeckham/export/Papers/ComputingArnold_resubmit_15May06.pdf)。

## 16.3 第一谐波抵消后，半整数区间仍然打开

**例题 16.4（单正弦的半整数区间）。** 对 $f(x)=\sin(2\pi x)$，证明 $\rho(F_{\omega,\varepsilon})=1/2$ 的区间为
$$
\left[\tfrac12-\tfrac\pi2\varepsilon^2+O(\varepsilon^3),\
      \tfrac12+\tfrac\pi2\varepsilon^2+O(\varepsilon^3)\right]
\quad(\varepsilon\downarrow0).
$$

**解。** 这里 $A_2(x)=0$，故在返回曲线上 $\delta=W_\varepsilon(x)-1/2=O(\varepsilon^2)$，而且一致。精确的两步方程写成
$$
0=2\delta+\varepsilon\big[f(x)+f(x+1/2+\delta+\varepsilon f(x))\big].
$$
由 $f(x+1/2)=-f(x)$ 和 $f'(x+1/2)=-f'(x)$，对第二项作一致 Taylor 展开给
$$
0=2\delta-\varepsilon^2 f(x)f'(x)+O(\varepsilon^3).
$$
其中 $\varepsilon\delta f'(x)=O(\varepsilon^3)$，二次余项乘 $\varepsilon$ 后也是 $O(\varepsilon^3)$。而 $f(x)f'(x)=\pi\sin(4\pi x)$，故 $\delta=(\pi/2)\varepsilon^2\sin(4\pi x)+O(\varepsilon^3)$。取最小和最大，得到两个端点；宽度为 $\pi\varepsilon^2+O(\varepsilon^3)$。一阶平均为零，只说明复制第一谐波时两个相位的贡献抵消；第二步的起点已被第一步挪动，这个挪动产生了二阶项。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 若 $f\equiv c$，对任意既约 $p/q$，求 $W_\varepsilon$ 和锁频集合。解释为什么这里一阶宽度为零确实不是高阶小宽度。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 取 $p/q=2/3$，$f(x)=4+\sin(2\pi x)+2\cos(6\pi x)-3\sin(12\pi x)$。求 $A_q(x)$；不要求解其极值，证明一阶宽度系数至少为 $4$。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 若 $f(x+1/q)=f(x)$，证明 $W_\varepsilon(x)=p/q-\varepsilon f(x)$ 精确成立。这个结果是否要求 $f$ 只有一个谐波？

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 对 $f(x)=\cos(2\pi x)$ 的整数锁频区间，假设 $0<2\pi\varepsilon<1$。在区间内部找到两个固定相位，解释哪个吸引、哪个排斥；核对上端点相位导数为一而二阶相位导数非零。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 令 $f\in C^2$ 且 $f(x+1/2)=-f(x)$，考虑 $p/q=1/2$。给出两个端点到二阶的公式，并证明若 $f$ 不恒为零，则二阶宽度系数严格正。

</div>
