# 第二章　周期 Poisson 方程：零频与混叠

一条首尾相接的细管受到周期分布的热源。若只考虑一维稳态传导，经过无量纲化，我们要解的是 $-u''=f$。把方程沿一圈积分，左边是零：如果净热源不为零，又没有额外的散热项，就不存在这样的周期稳态。对离散样值，也有一条相似的条件。但是，连续积分为零与样值平均为零不是一回事。第一章的混叠在这里会影响的不只是误差，还包括离散方程能否求解。

以下沿用第一章的 $2\pi$ 周期、傅里叶系数 $\widehat f_k$、奇数网格 $N=2m+1$ 及空间 $V_m$。对连续周期函数 $v$，写 $\langle v\rangle=(2\pi)^{-1}\int_{-\pi}^{\pi}v(x)\,\mathrm dx$，并用 $\|v\|_\infty=\sup_{x\in\mathbb R}|v(x)|$。

## 2.1 为什么要固定解的平均值

若 $u:\mathbb R\to\mathbb C$ 是 $C^2$ 的 $2\pi$ 周期函数，那么 $u'$ 也是周期函数。因此 $-u''=f$ 必须满足 $\langle f\rangle=0$。反过来，方程并不决定常数项：给一个解加任意常数，二阶导数不变。我们用 $\langle u\rangle=0$ 选定其中一个。

**命题 2.1（连续问题的傅里叶解）。** 设 $f:\mathbb R\to\mathbb C$ 连续且 $2\pi$ 周期，$\sum_{k\in\mathbb Z}|\widehat f_k|<\infty$。周期问题
$$
-u''=f,\qquad \langle u\rangle=0,\qquad u\in C^2(\mathbb R)
$$
有解当且仅当 $\widehat f_0=0$。有解时，周期解唯一，且
$$
u(x)=\sum_{k\ne0}\frac{\widehat f_k}{k^2}\,e^{ikx}.
$$

**证明。** 沿周期积分给出必要条件。若 $\widehat f_0=0$，右侧的数项系数绝对可和，且对 $k\ne0$ 有 $(1+|k|)^2/k^2\le4$。所以该级数及其前两阶逐项导数都一致收敛；逐项微分合法，理由与命题 1.10 相同，也可直接在部分和的微积分基本定理中取极限。逐项积分给出 $\langle u\rangle=0$，求两阶导后得到 $-u''(x)=\sum_{k\ne0}\widehat f_k e^{ikx}=f(x)$，最后一步用到引理 1.5。

若 $u_1,u_2$ 都是解，它们的差 $w$ 满足 $w''=0$，从而 $w(x)=ax+b$，其中 $a,b\in\mathbb C$。周期性迫使 $a=0$，零平均又迫使 $b=0$。

除以 $k^2$ 会压低解中的高频。但在真正除之前，如果离散采样已经把某个频率错认成了低频，这份压低就发生在错误的频率上。

## 2.2 截断右端与只用网格样值

先假设能够计算精确的傅里叶系数。把右端截断为 $P_m f=\sum_{|k|\le m}\widehat f_k e^{ikx}$，再求零平均的三角多项式解，得
$$
u_m^{\mathrm G}(x)=\sum_{0<|k|\le m}\frac{\widehat f_k}{k^2}e^{ikx}.
$$
这就是 Fourier–Galerkin 解：周期残差 $-(u_m^{\mathrm G})''-f$ 的每个 $|k|\le m$ 的系数都为零。整数指数波在连续周期平均下正交，故换一种说法，残差与 $V_m$ 的每个函数都正交。若 $m=0$，式中为空和，$u_0^{\mathrm G}=0$。

如果只有 $f_j=f(x_j)$，就不能直接使用这些连续系数。记 $\bar f_N=N^{-1}\sum_j f_j$，$c_k(f)$ 是命题 1.3 的插值系数。下面先问能否在节点上严格满足原右端，再说明常见的去平均操作对应什么方程。

**命题 2.2（配点问题的可解性）。** 对任意 $m\ge0$，给定 $f_0,\ldots,f_{N-1}\in\mathbb C$。存在满足 $\langle v\rangle=0$ 及 $-v''(x_j)=f_j$（$0\le j<N$）的 $v\in V_m$，当且仅当 $\bar f_N=0$；存在时唯一。对任意样值，使用中心化右端 $f_j-\bar f_N$ 后总存在唯一解，记为
$$
u_N^{\mathrm C}(x)=\sum_{0<|k|\le m}\frac{c_k(f)}{k^2}\,e^{ikx}.
$$

**证明。** 因为 $-v''\in V_m$，节点条件由插值唯一性等价于 $-v''=I_N f$。左侧的零频系数为零，右侧的零频系数是 $\bar f_N$。若它为零，对各个非零频率除以 $k^2$，再把解的零频系数固定为零，就同时得到存在性和唯一性。中心化只改变插值函数的常数项，因此同一公式适用。$N=1$ 时中心化右端和配点解都是零；未中心化的问题仍要求唯一一个样值为零。

若使用第 1 章的混叠关系，$\bar f_N=\sum_{t\in\mathbb Z}\widehat f_{tN}$，于是连续平均为零只排除了 $t=0$ 那一项。去平均不是在事后补求一个常数解，而是把采样右端投到离散算子的值域。

**例 2.3（同一个热源，两种离散解）。** 取 $N=5$，$f(x)=\cos x+\tfrac14\cos(6x)$。此时 $\langle f\rangle=\bar f_5=0$，连续解为
$$
u(x)=\cos x+\frac1{144}\cos(6x).
$$
连续截断舍去频率 $6$，所以 $u_2^{\mathrm G}=\cos x$，全区间最大误差为 $1/144$。但每个网格节点满足 $\cos(6x_j)=\cos x_j$，所以 $I_5f=\tfrac54\cos x$，$u_5^{\mathrm C}=\tfrac54\cos x$。在 $x=0$ 就有
$$
u_5^{\mathrm C}(0)-u(0)=\frac14-\frac1{144}=\frac{35}{144}.
$$
这个误差来自把频率 $6$ 的右端按频率 $1$ 去求逆，而不是求解线性系统时出现的舍入误差。

## 2.3 把两种误差分开记账

对绝对可和的右端，高频有两种去向：它们在连续解中留下小幅振荡，在配点解中却可能折回低频。令 $k_N(\ell)\in\{-m,\ldots,m\}$ 表示与 $\ell$ 模 $N$ 同余的唯一代表元。

**命题 2.4（截断、混叠与解误差）。** 在命题 2.1 的可解条件下，对 $m\ge0$，
$$
\begin{aligned}
\|u-u_m^{\mathrm G}\|_\infty
&\le \sum_{|\ell|>m}\frac{|\widehat f_\ell|}{\ell^2},\\
\|u_N^{\mathrm C}-u_m^{\mathrm G}\|_\infty
&\le \sum_{\substack{|\ell|>m\\ k_N(\ell)\ne0}}
          \frac{|\widehat f_\ell|}{k_N(\ell)^2}.
\end{aligned}
$$
特别地，$\|u-u_N^{\mathrm C}\|_\infty\le 2\sum_{|\ell|>m}|\widehat f_\ell|$，当 $m\to\infty$ 时趋于零。

**证明。** 第一条是连续解的尾和估计。对第二条，把命题 1.6 代入 $u_N^{\mathrm C}$，并减去 $u_m^{\mathrm G}$，其差等于
$$
\sum_{0<|k|\le m}\ \sum_{\substack{t\in\mathbb Z\\ t\ne0}}
\frac{\widehat f_{k+tN}}{k^2}e^{ikx}.
$$
因为每个非零 $k$ 满足 $1/k^2\le1$，该级数由绝对可和的右端系数控制。其指标 $\ell=k+tN$ 恰好把 $|\ell|>m$ 且 $k_N(\ell)\ne0$ 的整数各取一次。逐项取绝对值得第二条。两条估计相加，并用 $\ell^2\ge1$ 和 $k_N(\ell)^2\ge1$，得最后的误差界。

如果能从解析表达式直接积分出低频，Galerkin 法不受样值折返影响。如果只拿到均匀样值，配点法只需要一次离散系数变换，但有一项额外的混叠误差。这两种成本和误差的区别，在许多比 Poisson 更复杂的谱离散中仍然存在。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 取 $N=5$，$f(x)=2+\sin(2x)$。说明原周期问题与原配点问题为什么都无解。对右端去掉平均值后，写出零平均的连续解和配点解，并解释为何二者恰好相同。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 令 $N=2m+1\ge3$，$f(x)=\cos(Nx)$。求 $\langle f\rangle,\bar f_N,u$ 和 $u_N^{\mathrm C}$。比较中心化右端下的节点残差与原右端下的全区间残差。若换成 $f(x)=\sin(Nx)$，这两个残差分别如何？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 取任意 $m\ge1$，设 $f$ 为 $C^2$ 的零平均周期函数。证明
$$
\|u-u_m^{\mathrm G}\|_\infty\le\frac{2\|f''\|_\infty}{3m^3},\qquad
\|u-u_N^{\mathrm C}\|_\infty
\le\left(\frac{2}{3m^3}+\frac{2}{m}\right)\|f''\|_\infty .
$$
第二个估计只需给充分上界，不要求最优。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 对网格样值定义 $\|v\|_{2,N}=(N^{-1}\sum_j|v_j|^2)^{1/2}$。记配点解的节点向量为 $W(v)$。证明对任意两组样值 $v,z\in\mathbb C^N$，
$$
\|W(v)-W(z)\|_{2,N}\le\|v-z\|_{2,N}.
$$
对 $N\ge3$ 求取等的充要条件；另说明 $N=1$ 的情形。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 取零平均的右端 $f$，额外假定 $\sum_{k}|k|^s|\widehat f_k|<\infty$，其中 $s>0$，并保留命题 2.1 的条件。用命题 2.4 分别给出两种解的随 $m$ 变化的代数误差阶。解释为什么同样的论证不能无条件给配点解多加两阶。

</div>
