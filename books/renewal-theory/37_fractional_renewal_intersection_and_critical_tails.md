# 第三十七章　重尾时钟交会有一个指数门槛

单条时钟若常被长间隔隔开，虽然最后会重新响起，在一个很晚的指定日期正好更新的概率却会变小。两条独立时钟要在同一天响，概率还要相乘。这里用一族可完整核对的间隔律，算出哪一侧几乎处处能够再相遇，哪一侧会以正概率永不同步，并求临界点附近第一次再相遇的等待尾部。

## 37.1 一族整数间隔的更新概率可以逐项写出

给定 $0<\alpha<1$，由概率生成函数
$$
 F_\alpha(z)=1-(1-z)^\alpha,\qquad 0\le z<1
 \tag{37.1}
$$
定义间隔。广义二项展开中 $z^k$ 的系数为 $\alpha(1-\alpha)\cdots(k-1-\alpha)/k!$（$k=1$ 时分子为 $\alpha$），全为正，且 $z\uparrow1$ 时和趋一，所以确实是正整数的概率律。又 $(1-F_\alpha(z))/(1-z)=(1-z)^{\alpha-1}\to\infty$；这正是 $\mathbb E[\sum_{j=0}^{X-1}z^j]$ 的极限，故间隔均值无限。

记 $u_\alpha(n)$ 为从 0 启动的第 $n$ 天的更新概率。按首个间隔展开更新方程，得 $\sum_n u_\alpha(n)z^n=1/(1-F_\alpha(z))=(1-z)^{-\alpha}$，因此
$$
 u_\alpha(n)=\frac{\Gamma(n+\alpha)}{\Gamma(\alpha)\Gamma(n+1)}
       \sim \frac{n^{\alpha-1}}{\Gamma(\alpha)}\qquad(n\to\infty).
 \tag{37.2}
$$
这里 $\Gamma$ 是 Gamma 积分，系数式可由二项展开或比较 $U'_\alpha=\alpha U_\alpha/(1-z)$ 的系数得到；渐近比值由 Stirling 公式给出。

## 37.2 再相遇概率与临界线

两个独立时钟的指数分别为 $\alpha,\beta$，记 $v_n=u_\alpha(n)u_\beta(n)$、$C=1/(\Gamma(\alpha)\Gamma(\beta))$。由（37.2），$v_n\sim C n^{\alpha+\beta-2}$。

**定理 37.1（必然再相遇的阈值及未相遇概率）。** 若 $\alpha+\beta\ge1$，共同点几乎处处无限多，但两次共同点之间的平均时间无限。若 $\alpha+\beta<1$，则再次相遇失败的概率是
$$
 \mathbb P(T=\infty)=
 \frac{\Gamma(1-\alpha)\Gamma(1-\beta)}{\Gamma(1-\alpha-\beta)}.
 \tag{37.3}
$$

**证明。** 由幂级数求和判据，$\sum_n v_n$ 发散当且仅当 $\alpha+\beta\ge1$。结合[上一章](36_independent_renewal_intersections_and_common_periods.md)定理 36.2 得再相遇与共同点数的结论。发散一侧，虽然 $V(z)=\sum_n v_nz^n$ 趋无穷，但 $v_n\to0$，所以 $(1-z)V(z)\to0$（有限首项消失，余项由 $v_n$ 的上界控制）。故
$$
 \mathbb E T =\lim_{z\uparrow1}\frac{1-f(z)}{1-z}
             =\lim_{z\uparrow1}\frac1{(1-z)V(z)}=\infty.
$$

收敛一侧，用 Beta 积分
$$
 u_\beta(n)=\frac1{B(\beta,1-\beta)}
             \int_0^1 t^{n+\beta-1}(1-t)^{-\beta}\,dt .
$$
该式由 $B(x,y)=\Gamma(x)\Gamma(y)/\Gamma(x+y)$ 验证。以非负项交换求和和积分，代入 $\sum_nu_\alpha(n)t^n=(1-t)^{-\alpha}$，得到
$$
 \sum_{n\ge0}v_n
 =\frac{B(\beta,1-\beta-\alpha)}{B(\beta,1-\beta)}
 =\frac{\Gamma(1-\beta-\alpha)}
             {\Gamma(1-\alpha)\Gamma(1-\beta)} .
$$
再由（36.3）取倒数，得（37.3）。这里 Beta 积分的第二个参数为正，恰与此侧的收敛条件一致。

## 37.3 从母函数读出下一次共同更新的尾

用 $a_n=\mathbb P(T>n)$，在每个 $0<z<1$，
$$
 \sum_{n\ge0} a_n z^n
 =\frac{1-f(z)}{1-z}=\frac1{(1-z)V(z)}.
 \tag{37.4}
$$
第一式由每条轨迹上 $\sum_{n<T} z^n=(1-z^T)/(1-z)$ 得到，若 $T=\infty$ 则取 $z^T=0$。以下在再相遇概率一的情形推导尾部。

设 $r=\alpha+\beta-1\in(0,1)$；此时 $v_n\sim Cn^{r-1}$。写 $z=e^{-t}$，则
$$
 t^r V(e^{-t})\longrightarrow C\Gamma(r)\qquad(t\downarrow0).
 \tag{37.5}
$$
确实，对 $n$ 大到足以把 $v_n$ 夹在 $(C\pm\varepsilon)n^{r-1}$ 之间后，$t^r\sum n^{r-1}e^{-tn}$ 是 $x^{r-1}e^{-x}$ 的 Riemann 和。限制到任意紧区间 $0<\delta\le x\le M$ 时正常收敛，小端的贡献用 $\sum_{n\le\delta/t}n^{r-1}\le c_r(\delta/t)^r$ 控制为 $O(\delta^r)$，大端由 $x^{r-1}e^{-x}$ 的单调指数尾控制。有限初项乘 $t^r$ 后消失，从而给（37.5）。若 $\alpha+\beta=1$，$v_n\sim C/n$，换用恒等式 $\sum_{n\ge1}z^n/n=\log(1/(1-z))$ 和同样的系数夹逼，得到 $V(z)\sim C\log(1/(1-z))$。

需要一点反向推断：生成函数的渐近并不对任意非负数列逐系数成立，但等待尾单调，可以用这项额外信息取回系数。

**引理 37.2（两种慢变因子下的单调反演）。** 设 $a_n\ge0$ 非增，$0<\rho\le1$，慢变因子 $\ell(s)$ 在大 $s$ 时取 $1$ 或 $1/\log s$。若
$$
 \sum_{k\ge0}a_k e^{-tk}\sim K t^{-\rho}\ell(1/t)\qquad(t\downarrow0),\qquad K>0,
$$
则 $a_n\sim K n^{\rho-1}\ell(n)/\Gamma(\rho)$。

**证明。** 先求累计量。定义重标测度
$$
 \mu_n=\frac{1}{n^\rho\ell(n)}\sum_{k\ge0}a_k\,\delta_{k/n}.
$$
它在每个 $s>0$ 的 Laplace 变换趋 $Ks^{-\rho}$，因为 $\ell(n/s)/\ell(n)\to1$。为避免对无穷质量的测度直接做弱收敛，先乘 $e^{-x}$，再用 $y=e^{-x}$ 将其推到 $[0,1]$。推送后的有限测度的第 $j$ 阶矩趋 $K(j+1)^{-\rho}$，$j=0,1,\ldots$。这些矩也是由 $K x^{\rho-1}e^{-x}\,dx/\Gamma(\rho)$ 经相同坐标推送得到的。有限测度总质量有界，而多项式在 $[0,1]$ 上一致逼近连续函数，故推送测度弱收敛到这一给定极限。对任意 $b>0$，在 $y\ge e^{-b}$ 的部分乘回 $1/y$，此处乘子有界、边界 $y=e^{-b}$ 没有极限原子，得到
$$
 \mu_n([0,b])\longrightarrow \frac{K b^\rho}{\Gamma(\rho+1)}.
$$
再用单调性：区间 $(n,(1+\delta)n]$ 上的系数至多为 $a_n$，区间 $((1-\delta)n,n]$ 上的系数至少为 $a_n$，$0<\delta<1$。将各区间的和用累计量极限替换，项数除以 $n$ 都趋 $\delta$。因此 $a_n/[n^{\rho-1}\ell(n)]$ 的下、上极限分别夹在 $(K/\Gamma(\rho+1))[(1+\delta)^\rho-1]/\delta$ 之上与 $(K/\Gamma(\rho+1))[1-(1-\delta)^\rho]/\delta$ 之下。让 $\delta\downarrow0$，二者给同一个常数 $K/\Gamma(\rho)$。

**推论 37.3（共同等待的幂尾与临界对数尾）。** 若 $\alpha+\beta>1$，$r=\alpha+\beta-1$，则
$$
 \mathbb P(T>n)\sim
 \frac{n^{-r}}{C\Gamma(r)\Gamma(1-r)} .
 \tag{37.6}
$$
若 $\alpha+\beta=1$，则
$$
 \mathbb P(T>n)\sim\frac1{C\log n}.
 \tag{37.7}
$$

**证明。** 由（37.5）及 $1-e^{-t}\sim t$，把 $z=e^{-t}$ 代到（37.4），得到尾母函数的 Laplace 形式分别渐近为 $[C\Gamma(r)]^{-1}t^{-(1-r)}$ 与 $C^{-1}t^{-1}/\log(1/t)$。$a_n=\mathbb P(T>n)$ 非增，按引理 37.2 取 $(\rho,\ell)=(1-r,1)$ 或 $(1,1/\log)$ 立即得到两式。

临界的 $1/\log n$ 衰减意味着每一对时钟最终都会再相遇，但在任意给定的有限观察期里，不能把“还没看到相遇”轻易当作永远不会同步。这和阈值以下的正概率缺陷是两种不同现象。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 取 $\alpha=1/2$。算间隔律前三个正质量，以及 $u_\alpha(0),u_\alpha(1),u_\alpha(2)$。为什么间隔质量和更新质量不应逐项相同？

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 两列指数均为 $1/4$，求永不再次相遇的概率。用一个 Gamma 函数表达式表示即可。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 两列指数均为 $1/2$。判断是否再次相遇、平均等待是否有限，并写出（37.7）的常数。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 若 $\alpha=3/4,\beta=2/3$，求共同等待的尾指数和常数（可用 Gamma 函数）。由该尾能否有有限均值？

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 将判据推广到 $k\ge2$ 个相互独立、都从 0 开始的上述时钟，指数为 $\alpha_1,\ldots,\alpha_k$。给出所有时钟共同再次更新概率为一的条件。构造三条时钟，使每一对几乎处处能再次相遇，但三条并非必然再同时更新。

</div>
