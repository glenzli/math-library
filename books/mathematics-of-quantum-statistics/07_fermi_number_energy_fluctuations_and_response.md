# 第七章　费米占据的涨落与固定平均粒子数的响应

第六章得到了低温能量的二次项。要进一步谈热容，却不能直接对一个带大 O 余项的公式求导，除非另有导数控制。更稳妥的路线是回到概率模型：粒子数和能量的波动，恰好就是对化学势与温度的导数。调温同时调整化学势、让平均粒子数不变时，要从能量的总波动中扣掉能被粒子数线性解释的部分。我们先在有限模式表上逐项证明，再在三维态密度积分中计算低温极限。

## 7.1　巨正则模式的方差账

先取 $m\ge1$ 个有界单粒子模式，能量为 $E_1,\ldots,E_m$。每个模式至多占据一次，记 $X_j\in\{0,1\}$。以第六章的能量单位记温度 $T$。巨正则权重为 $\exp(-(H-\mu N)/T)$，其中
$$
N=\sum_j X_j,\qquad H=\sum_j E_j X_j.
$$
由于权重因式分解，$X_j$ 相互独立，均值为 $f_j=f_T(E_j;\mu)$，方差为 $w_j=f_j(1-f_j)>0$（$T>0$ 且 $\mu,E_j$ 有限）。所以
$$
\operatorname{Var}N=\sum_j w_j,\quad
\operatorname{Cov}(H,N)=\sum_j E_j w_j,\quad
\operatorname{Var}H=\sum_j E_j^2 w_j .
\tag{7.1}
$$
占据数的方差并不是能量模式数；低温时，一个远低于化学势的模式几乎全满，方差仍几乎为零。

**引理 7.1（有限模式响应）。** 任一不依赖参数的可观测量 $A$ 满足
$$
\partial_\mu\mathbb E A=\frac{\operatorname{Cov}(A,N)}{T},
\qquad
\left.\partial_T\mathbb E A\right|_\mu
 =\frac{\operatorname{Cov}(A,H-\mu N)}{T^2}.
\tag{7.2}
$$

**证明。** 对有限个配置逐项求导。分子权重求 $\mu$ 导数时每项额外乘 $N/T$，而配分函数导数除以自身是 $\mathbb E N/T$；商法则留下协方差。保持 $\mu$ 固定而对 $T$ 求导时，额外因子为 $(H-\mu N)/T^2$，商法则同样给第二个等式。特别 $\partial_\mu\mathbb E N=\operatorname{Var}N/T>0$，故在固定温度下平均粒子数随化学势严格增大。

## 7.2　固定的是平均值，不是每次的粒子数

固定一个目标 $n\in(0,m)$。对任意正 $T$，$\mathbb E_{T,\mu}N$ 随 $\mu$ 连续从 $0$ 变到 $m$，且严格递增，所以唯一确定 $\mu(T)$。由 (7.2) 的正导数，隐函数定理给出其可微性。记 $C_{\bar N}$ 为沿这条曲线的能量导数。

**定理 7.2（协方差扣除式）。** 在固定 $\mathbb E N=n$ 的巨正则曲线上，
$$
C_{\bar N}=\frac{d}{dT}\mathbb E H
=\frac1{T^2}\left(\operatorname{Var}H
 -\frac{\operatorname{Cov}(H,N)^2}{\operatorname{Var}N}\right)\ge0.
\tag{7.3}
$$
括号内等于 $\sum_j w_j(E_j-\bar E_w)^2$，其中 $\bar E_w=\sum_jw_jE_j/\sum_jw_j$。

**证明。** 由 (7.2) 对 $\mathbb E N=n$ 求全导数，
$$
0=\frac{\operatorname{Cov}(H,N)-\mu\operatorname{Var}N}{T^2}
 +\frac{\operatorname{Var}N}{T}\mu'(T).
$$
解出 $\mu'(T)$，再沿曲线对 $\mathbb E H$ 求导并代入；带 $\mu$ 的项抵消，剩下 (7.3)。由 (7.1) 将括号展开成以 $w_j$ 为权的平方差和，即知非负。若至少两个模式能量不同，则由于有限参数时各 $w_j>0$，不等式严格。

固定 $\mathbb E N$ 不等于要求 $N$ 在每个配置上都相同。正则系综若固定整数粒子数，需把状态空间限制到该粒子数；用 (7.3) 从巨正则波动中扣除一项并不会一般地重建那个条件分布。练习 7.2 给出仅两个模式就能分开二者的例子。

## 7.3　连续态中有多少模式能参与低温响应

在第六章的三维连续态密度中，取 $g(E)=A\sqrt E$，固定平均密度 $\rho>0$ 并使用对应的 $\mu(T)$。对 $j=0,1,2$ 定义
$$
L_j(T)=\int_0^\infty (E-\mu(T))^j g(E)
                  f_T(E;\mu(T))(1-f_T(E;\mu(T)))\,dE.
$$
这些量是连续积分里相应的每体积方差权重；相对于固定能量原点移动到 $\mu(T)$，不会改变 (7.3) 中的平方差组合。直接对密度和能量积分求导得到
$$
\frac{du}{dT}\bigg|_\rho
=\frac1{T^2}\left(L_2-\frac{L_1^2}{L_0}\right).
\tag{7.4}
$$
具体地，在固定 $\mu$ 下 $\partial_T\rho=L_1/T^2$、$\partial_\mu\rho=L_0/T$，而 $\partial_Tu=(L_2+\mu L_1)/T^2$、$\partial_\mu u=(L_1+\mu L_0)/T$，代入 $\mu'(T)=-L_1/(T L_0)$ 即得。所有这些导数可在任意正温紧邻域内用多项式乘指数尾支配，所以这一步并未对低温大 O 余项直接求导。

**命题 7.3（三维低温热容）。** 温度趋于零时，
$$
\frac{du}{dT}\bigg|_\rho
=\frac{\pi^2}{3}g(E_{\rm F})\,T+o(T)
=\frac{\pi^2\rho}{2E_{\rm F}}T+o(T).
\tag{7.5}
$$

**证明。** 令 $W(x)=e^x/(1+e^x)^2$，它是偶函数，被 $e^{-|x|}$ 控制，且积分为 $1$。换元 $E=\mu(T)+Tx$ 给
$$
T^{-j-1}L_j(T)
=\int_{-\mu(T)/T}^{\infty}x^j g(\mu(T)+Tx)W(x)\,dx.
$$
对每个固定 $x$，下界最终不再限制它，且 $\mu(T)\to E_{\rm F}$。将被积函数定义为在原域外为零，在足够小的 $T$ 下，其绝对值有多项式乘 $e^{-|x|}$ 的可积上界，故由支配收敛，所求极限为 $g(E_{\rm F})\int_\mathbb R x^jW(x)\,dx$。零阶矩为 $1$；一阶矩因偶性为零；二阶矩用 $W(x)=-F'(x)$ 和分部积分得到 $4\int_0^\infty xF(x)\,dx=\pi^2/3$，其中 $F$ 是第六章的阶跃边缘函数。于是 $L_0\sim T g(E_{\rm F})$、$L_1=o(T^2)$、$L_2\sim T^3(\pi^2/3)g(E_{\rm F})$。代入 (7.4)，扣除项为 $o(T^3)$，得 (7.5)。最后用 $\rho=(2/3)A E_{\rm F}^{3/2}$ 化简系数。这里先使用连续态密度，不能把它直接用于固定有限且有能隙的模式表。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 若所有有限模式都有同一能量 $E_0$，证明 $\partial_\mu\mathbb E N>0$，但固定平均粒子数的热容为零。解释两者并不冲突。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 只有能量 $0,\varepsilon>0$ 的两个模式。巨正则下固定 $\mathbb E N=1$，求 $\mu(T)$ 与 $C_{\bar N}$；再直接限制到 $N=1$ 的正则系综求热容，并比较低温下的指数尺度。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 若每个 $E_j$ 加同一常数 $c$，同时化学势也加 $c$，证明固定平均粒子数曲线上 (7.3) 的热容不变。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 固定三维平均密度，在相应的 $(T,\mu(T))$ 上求 $\partial_\mu\rho_T$ 的低温极限，并说明这里的偏导为什么不是沿固定密度曲线对 $\mu$ 作全导数。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 若固定有限能谱在低温曲线上满足 $|E_j-\mu(T)|\ge\eta>0$ 对所有模式成立，证明 $0\le C_{\bar N}=O(T^{-2}e^{-\eta/T})$，并说明这不与三维连续态的线性结果矛盾。

</div>
