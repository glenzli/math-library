# 第四十七章　梯度只有临界的 n 次可积时，还能控制什么

上一章的端点条件能逐点控制函数，这给了一个自然的问题：退回通常的临界 Sobolev 条件时，究竟只是损失了一点连续性，还是连函数的大小都完全无法约束？先看一种对数形状：它在任意小球里都能取得任意大的值，却仍有有限的梯度能量。再看相反的一面：这些高值的占用体积必须足够小，因而可以对函数作一定的指数放大，仍把积分控制在固定范围内。

## 47.1 一个对数峰辨别每一种 Lorentz 刻度

取 $0<\beta<1$，令
$$
 u_\beta(x)=
 \begin{cases}
   (\log(e/|x|))^\beta-1,&0<|x|<1,\\
   0,& |x|\ge1 .
 \end{cases}
 \tag{47.1}
$$
原点的单个值任取，不影响下面的计算。

**命题 47.1（严格区分梯度的累加尺度）。** 上式在原点附近本质无界。对 $1\le q<\infty$，
$$
     |\nabla u_\beta|\in L^{n,q}
              \quad\Longleftrightarrow\quad q(1-\beta)>1,
 \tag{47.2}
$$
而 $|\nabla u_\beta|\in L^{n,\infty}$ 恒成立。特别地，当 $\beta<1-1/n$ 时，$u_\beta\in W^{1,n}_0(B_1)$，却没有有界代表。

**证明。** 对 $0<r<1$，梯度模为 $g(r)=\beta r^{-1}(\log(e/r))^{\beta-1}$，随 $r$ 单调下降：其对 $\log r$ 的对数导数为 $-1+(1-\beta)/\log(e/r)<0$。这也是弱梯度；在挖掉原点小球后分部积分，内边界项大小至多为常数乘 $r^{n-1}(\log(e/r))^\beta$，随 $r\downarrow0$ 消失。外边界函数值零，不新增跳跃项。用 $s=\omega_n r^n$ 记体积刻度，则
$$
       s^{1/n}g^*(s)=\beta\omega_n^{1/n}
         \left(1+\frac1n\log\frac{\omega_n}{s}\right)^{\beta-1},
             \qquad 0<s<\omega_n .
 \tag{47.3}
$$
其他刻度取零。代入上一章的范数，再令 $t=1+n^{-1}\log(\omega_n/s)$，有限 $q$ 的积分与 $\int_1^\infty t^{-q(1-\beta)}\,dt$ 成正比。$q=\infty$ 的上确界也有限。$q=n$ 就是通常的 $L^n$；当它有限，$u_\beta$ 自己也在 $L^n$，因为径向体积以指数衰减，而对数只按幂增长。它在球面的迹为零，故在 $W_0^{1,n}(B_1)$。最后因每个够小的球都有正测度，原点附近的发散不是改一点值能消掉的。$\square$

由此对每个 $q>1$ 都可找出 $L^{n,q}$ 中的梯度，却不产生有界函数；第 46 章中的累加指数一不能换成任何更大的指数。

## 47.2 临界指数：不只估计最高值，还估计它能持续多久

记 $p'=n/(n-1)$，令 $w:[0,\infty)\to\mathbb R$ 局部绝对连续，$w(0)=0$、$\int_0^\infty |w'|^n\le1$。直接 Hölder 仅给 $|w(t)|^{p'}\le t$。若就此把 $e^{|w(t)|^{p'}-t}$ 估成一，积分并没有上界；需要排除「在很长的一段时间上都几乎取等」。

**引理 47.2（临界指数的一维估计）。** 在这些条件下，
$$
               \int_0^\infty e^{|w(t)|^{p'}-t}\,dt\le C_n .
 \tag{47.4}
$$

**证明。** 记 $a=(n-1)/n$、$F(t)=t-|w(t)|^{p'}\ge0$，并固定 $s>0$。若 $F(t_1)\le s$ 且 $t_1>s$，则到 $t_1$ 时已经用了至少 $(1-s/t_1)^{n-1}$ 的能量：这是 $|w(t_1)|$ 的下界与 Hölder 的上界相比较所得。因此尾段能量至多 $(n-1)s/t_1$。

现在若 $t_2>t_1$ 且也有 $F(t_2)\le s$，令 $\Delta=t_2-t_1$。由 $|w(t_1)|\le t_1^a$ 和尾段 Hölder，
$$
       (t_2-s)^a-t_1^a
                \le \bigl((n-1)s/t_1\bigr)^{1/n}\Delta^a .
$$
当 $\Delta\ge2s$，左端至少为 $(a/2)t_2^{-1/n}\Delta$：用 $r^a$ 的导数在 $[t_1,t_2-s]$ 上的下界，并注意 $\Delta-s\ge\Delta/2$。记 $B_n=(n-1)(2/a)^n$，化简得到 $\Delta/t_2\le B_n s/t_1$。若 $t_1\ge2B_n s$，代入 $t_2=t_1+\Delta$ 得 $\Delta\le2B_n s$。$\Delta<2s$ 时也满足这个上界。因此集合 $\{F\le s\}$ 在 $[2B_n s,\infty)$ 内至多铺开长度 $2B_n s$，而更早的一段本身也只有这长。由水平层积分，
$$
       \int_0^\infty e^{-F(t)}\,dt
        =\int_0^\infty e^{-s}|\{t\ge0:F(t)\le s\}|\,ds
        \le 4B_n\int_0^\infty se^{-s}\,ds=4B_n .
$$
这给出一个只依赖维数的常数。$\square$

## 47.3 临界常数与集中反例

**定理 47.3（Trudinger–Moser 的临界指数）。** 令 $\Omega$ 为非空、有限测度的开集。若 $u\in W_0^{1,n}(\Omega)$、$\|\nabla u\|_{L^n}\le1$，则
$$
 \frac1{|\Omega|}\int_\Omega e^{\alpha_n|u|^{p'}}\,dx\le C_n,\qquad
                   \alpha_n=n\sigma_{n-1}^{1/(n-1)}.
 \tag{47.5}
$$
把 $\alpha_n$ 换成任何更大的数，便不再有同类的统一界。

**证明。** 先在单位球上取径向函数 $u(r)$、球面零迹。令 $t=n\log(1/r)$、$w(t)=n^{(n-1)/n}\sigma_{n-1}^{1/n}u(e^{-t/n})$。链式法则与极坐标给
$$
 \int_0^\infty |w'|^n\,dt=\int_{B_1}|\nabla u|^n\,dx,
 \qquad
 \int_{B_1} e^{\alpha_n |u|^{p'}}\,dx
           =\omega_n\int_0^\infty e^{|w(t)|^{p'}-t}\,dt.
$$
径向 $W^{1,n}$ 函数在远离原点的紧半径区间有绝对连续代表，因此换元合法；零迹给 $w(0)=0$。引理 47.2 即给单位球结论。把球缩放到体积 $|\Omega|$，梯度的 $L^n$ 范数不变，指数积分乘相同的体积因子。一般函数使用经典的 Pólya–Szegő 对称递减重排定理作为输入：把 $|u|$ 重排到同体积球，指数积分不变，且所得零迹函数的梯度 $L^n$ 范数不增。于是得到 (47.5)。

为看上界不能再增大，在单位球内令 $s=\log(1/r)$ 并设
$$
           U_T(r)=\sigma_{n-1}^{-1/n}T^{-1/n}\min(s,T),\qquad T>0 .
 \tag{47.6}
$$
它在球面为零，在 $r<e^{-T}$ 为常数；直接积分得 $\|\nabla U_T\|_n^n=1$，因为只有长度 $T$ 的对数区间有导数，且导数的 $n$ 次幂正与 $1/T$ 成比例。小球部分的指数积分为
$$
      \omega_n \exp\!\left(\bigl(\alpha\,\sigma_{n-1}^{-1/(n-1)}-n\bigr)T\right).
$$
若 $\alpha>\alpha_n$，随 $T\to\infty$ 发散。对任一非空开集，可把这个序列缩放到内部一个球再补零，梯度归一化仍成立。$\square$

[N. Trudinger 不等式的 Moser 尖锐形式](https://iumj.s3-us-west-2.amazonaws.com/abstracts/20101_abs.pdf)揭示了临界替代：不是逐点压住 $u$，而是精确控制高值的体积。它与上一章用更强的梯度条件得到连续性，是两种不同的修补方式。

## 习题

<div data-mb-exercise="ch47-ex01">

**47.1** 令 $n=3,\beta=2/5$。计算 $|\nabla u_\beta|$ 属于哪些 $L^{3,q}$（含 $q=\infty$），再给出 $q=2$ 时 (46.1) 归一化下的精确值。

</div>

<div data-mb-exercise="ch47-ex02">

**47.2** 令 $n=3,\beta=1/2$，考虑 $\int_{B_1}\exp(\lambda|u_\beta|^2)\,dx$。判断 $\lambda=3$ 时是否有限，以及对于 $0<\lambda<3$ 和 $\lambda>3$ 有何区别。只求这个具体函数的积分，不要把它当作全体 Sobolev 函数的统一估计。

</div>

<div data-mb-exercise="ch47-ex03">

**47.3** 对 (47.6) 的 $U_T$，写出梯度模的递减重排，证明当 $T\ge1$ 时 $\||\nabla U_T|\|_{L^{n,1}}$ 上下同阶于 $T^{(n-1)/n}$。为何这不违反 (47.5)？

</div>

<div data-mb-exercise="ch47-ex04">

**47.4** 对每个固定有限 $q\ge1$，证明 $U_T\to0$ 于 $L^q(B_1)$，但 $\|U_T\|_\infty\to\infty$，且 $\|\nabla U_T\|_n=1$。标出最大值具体出现在什么尺度。

</div>

<div data-mb-exercise="ch47-ex05">

**47.5** 用 (47.5) 推出归一化函数的高次矩估计 $\|u\|_{L^p(\Omega)}\lesssim_n p^{1/p'}|\Omega|^{1/p}$（只需先证 $p=kp'$，再对其余 $p\ge p'$ 插值或用单调性）。再在单位球用 $U_T$ 证明 $p^{1/p'}$ 的增长阶不能改小。

</div>

[本章习题解答](SOLUTIONS.md#第四十七章)
