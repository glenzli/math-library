# 第二十章　Poisson 括号的形式线性化与同调障碍

在 Poisson 张量为零的点，括号的常数项没有信息，第一次有用的信号来自线性项。它定义了一个李代数，但这不足以说明附近的全部括号都能换坐标变成线性的。要判断一个具体的高次项能否去掉，应先问 Jacobi 恒等式对它强迫了什么，再问同阶坐标改动可以产生哪些改变量。这两个问题分别给出余循环和余边界，于是一个原本难以逐项猜坐标的过程，变成每一阶上有限维的线性方程。

## 20.1 零点处的线性近似

在原点附近用坐标 $x_1,\ldots,x_n$ 写 $\pi_{ij}(x)=\{x_i,x_j\}$，假设 $\pi(0)=0$。以下以全体 Taylor 级数为对象，次数是系数关于坐标的总次数；若两个双向导数算子（双导子）的系数分别从第 $a,b$ 阶起不为零，它们彼此出现在 Jacobi 式中的项从 $a+b-1$ 阶起，因为外层括号只对内层系数求一次坐标导数。

记线性项为 $\pi_1$。Jacobi 恒等式的最低一次部分只来自两个线性项，因此 $\pi_1$ 本身是 Poisson 括号。等价地，在原点余切空间 $\mathfrak g=T_0^*M$ 中，按线性系数定义

$$
 [dx_i,dx_j]=\sum_k \frac{\partial\pi_{ij}}{\partial x_k}(0)\,dx_k
$$

即得李括号。把形式坐标空间认作 $\mathfrak g^*$，记 $\ell_\xi(x)=x(\xi)$，则 $\{\ell_\xi,\ell_\eta\}_1=\ell_{[\xi,\eta]}$。对齐次次数 $m$ 的多项式空间 $S^m\mathfrak g$ 定义

$$
 \rho_\xi f=\{\ell_\xi,f\}_1.
$$

线性括号保持该次数，且 Jacobi 给 $[\rho_\xi,\rho_\eta]=\rho_{[\xi,\eta]}$，故这是一个有限维 $\mathfrak g$-模。

## 20.2 Jacobi 给出余循环，坐标改动给出余边界

假设已经选择了形式坐标，使介于线性项和齐次次数 $m\ge2$ 之间的各项都消失。令 $C(\xi,\eta)$ 是 $\{\ell_\xi,\ell_\eta\}$ 的 $m$ 次项，它属于 $S^m\mathfrak g$，并对 $\xi,\eta$ 反对称。以 $\rho$ 为系数作用，Chevalley–Eilenberg 微分在一次与二次分别为

$$
\begin{aligned}
 (\delta D)(\xi,\eta)
   &=\rho_\xi D(\eta)-\rho_\eta D(\xi)-D([\xi,\eta]),\\
 (\delta C)(\xi,\eta,\zeta)
   &=\sum_{\mathrm{cyc}}\left[\rho_\xi C(\eta,\zeta)
                              -C([\eta,\zeta],\xi)\right].
\end{aligned}
$$

其中循环和在 $(\xi,\eta,\zeta),(\eta,\zeta,\xi),(\zeta,\xi,\eta)$ 上求和。由李代数 Jacobi 及系数作用的表示性质，$\delta^2=0$；这里二次上同调 $H^2$ 就是二余循环模去一次微分的像。

**命题（首个高次项的障碍）。** $C$ 满足 $\delta C=0$。若令新坐标 $y_\xi=\ell_\xi+D(\xi)$，其中 $D:\mathfrak g\to S^m\mathfrak g$ 线性，则在新坐标中第 $m$ 次项变成 $C+\delta D$，更低的已确定次数不变。因此在固定前面坐标喷流的意义下，第 $m$ 阶可被消去，当且仅当 $[C]=0$ 于 $H^2(\mathfrak g,S^m\mathfrak g)$。

**证明。** 展开 $\sum_{\rm cyc}\{\ell_\xi,\{\ell_\eta,\ell_\zeta\}\}=0$ 的 $m$ 次项。只有两种贡献：外层取线性括号作用于内层 $C$，或外层取 $C$ 作用于内层线性坐标 $\ell_{[\eta,\zeta]}$。其和为

$$
 \sum_{\mathrm{cyc}}\bigl[\rho_\xi C(\eta,\zeta)+C(\xi,[\eta,\zeta])\bigr]=\delta C.
$$

两个高次项相互作用的次数至少 $2m-1>m$，因此并无额外项。对新坐标求括号，保留至 $m$ 次，则得 $\ell_{[\xi,\eta]}+C(\xi,\eta)+\rho_\xi D(\eta)-\rho_\eta D(\xi)$。将首项换成 $y_{[\xi,\eta]}-D([\xi,\eta])$，恰得所示的 $\delta D$。次数 $m$ 的多项式由旧坐标改写成新坐标时，差至少 $2m-1$，所以不改变这一阶。故结论不只描述一个形式类，也确实给出了求改动 $D$ 的线性方程。

## 20.3 逐阶消去为何能拼成形式坐标

**定理（形式线性化判据）。** 若 $H^2(\mathfrak g,S^m\mathfrak g)=0$ 对每个整数 $m\ge2$ 成立，则存在切于恒等的形式坐标变换，将原 Taylor 括号变为其线性 Poisson 括号。

**证明。** 从 $m=2$ 开始。上一命题使得每一步可以选择一个 $D_m$，把第 $m$ 次项清零而保留所有较低次数。将这些坐标变换按构造的顺序复合：对任一预先指定的次数上界 $N$，次数 $m>N$ 的坐标改动不会影响这个有限喷流。因此复合在每个次数上稳定，确定一个形式坐标变换。它的线性项仍是恒等，所以可逐次求逆：已有逆到 $m-1$ 次后，待求的 $m$ 次补正在线性项恒等之下以系数一出现，唯一地抵消当前 $m$ 次偏差。最后每个高次项都已经在足够早的一步被消掉，故形式括号恰为线性项。

这里获得的是逐阶稳定的级数，不声称级数在某邻域收敛，也不把一个光滑括号等同于它的 Taylor 级数。一个给定阶的余循环还依赖前面已选坐标；命题给出的障碍是相对这些已固定喷流的。关于 Poisson 零点与线性近似的经典背景，可参看 [Weinstein 的原始论文](https://sumizdat.com/homepage/weinstein__splitting.pdf)。

## 习题

<div data-mb-exercise="ch20-ex01">

在平面上取 $\pi_1=x\partial_x\wedge\partial_y$。写出 $\mathfrak g$ 的李括号，以及 $\rho_\xi,\rho_\eta$ 对齐次单项式 $x^ay^{m-a}$ 的作用，其中 $\ell_\xi=x,\ell_\eta=y$。

</div>

<div data-mb-exercise="ch20-ex02">

若线性项 $\pi_1=0$，证明一个切于恒等的形式改动不能改变首个非零齐次项。用 $x^2\partial_x\wedge\partial_y$ 给出不能线性化到零的例子。

</div>

<div data-mb-exercise="ch20-ex03">

对 $\pi=(x+x^2+xy)\partial_x\wedge\partial_y$，用一次余链公式找一个齐次二次坐标改动，清掉括号中的二次项。用原坐标双导子直接核对。

</div>

<div data-mb-exercise="ch20-ex04">

对 $Q\in S^m\mathfrak g$ 定义 $D(\xi)=\rho_\xi Q$。直接证明 $\delta D=0$，并说明它与线性 Poisson 括号的 Hamilton 导数有什么关系。

</div>

<div data-mb-exercise="ch20-ex05">

设 $\Phi(x)=x+U_m(x)+O_{\ge m+1}$ 与 $\Psi(x)=x+V_m(x)+O_{\ge m+1}$，其中 $U_m,V_m$ 齐次 $m\ge2$。求两者复合的 $m$ 次项及 $\Phi^{-1}$ 的 $m$ 次项，并说明为什么可以按次构造总变换。

</div>

[查看本章题解](SOLUTIONS.md#第二十章)
