# 习题解答

## 第一章　反复用正核平均，怎样找到保持形状的函数

<div data-mb-solution="sol-positive-integral-01-01" data-mb-for="positive-integral-01-01">

**1.1** 取 $f(y)=y$。由于 $Tf(x)=k(x,0)f(0)=0$，虽有 $k\geq1$ 却得不到严格正输出。这里 $f$ 在 $(1/2,1]$ 上正，但这个非空相对开集的测度为零。第 1.1 节用满支撑确保非零非负连续 $f$ 有 $\int f\,d\mu>0$，从而可以用核的正下界推出 $Tf(x)>0$。

</div>

<div data-mb-solution="sol-positive-integral-01-02" data-mb-for="positive-integral-01-02">

**1.2** 对任意 $f$，有 $Tf=a\int bf\,d\mu$。若 $f\geq0$ 非零，因为 $b>0$ 且 $\mu$ 满支撑，系数 $\int bf\,d\mu$ 严格正。因此用 $\int Tf\,d\mu$ 作归一化分母，第一次便得到 $\phi=a/\int a\,d\mu$。代入 $T\phi$ 得 $T\phi=\lambda\phi$，其中 $\lambda=\int ab\,d\mu>0$。

</div>

<div data-mb-solution="sol-positive-integral-01-03" data-mb-for="positive-integral-01-03">

**1.3** 对 $f(x)=a+bx$，积分给 $Tf(x)=a+b/2+x(3a/2+5b/6)$。因此在基 $1,x$ 上矩阵为 $\begin{pmatrix}1&1/2\\3/2&5/6\end{pmatrix}$，迹为 $11/6$，行列式为 $1/12$。特征值是 $\lambda_\pm=(11\pm\sqrt{109})/12$。任何非零特征向量 $(a,b)$ 都有 $a\ne0$，第一行给 $b=2(\lambda_\pm-1)a$。当 $a>0$，$\lambda_+>1$ 使对应的函数处处严格正。$0<\lambda_-<1/2$ 时，端点取值 $a$ 和 $(2\lambda_--1)a$ 异号。故只有 $\lambda_+$ 对应严格正的特征函数。

</div>

<div data-mb-solution="sol-positive-integral-01-04" data-mb-for="positive-integral-01-04">

**1.4** 满支撑及核的严格正性保证 $Tf$ 处处正。连续函数 $Tf/\phi$ 在紧空间上有严格正最小值 $c$ 及有限最大值 $C$。因此 $c\phi\leq Tf\leq C\phi$。用 $T$ 保持实函数的逐点序和 $T\phi=\lambda\phi$ 迭代，得到

$$
c\lambda^{n-1}\phi\leq T^nf\leq C\lambda^{n-1}\phi\qquad(n\geq1).
$$

对 $\mu$ 积分后用 $\int\phi\,d\mu=1$，再取 $n$ 次方根。两端都趋于 $\lambda$，故中间亦如此。

</div>

<div data-mb-solution="sol-positive-integral-01-05" data-mb-for="positive-integral-01-05">

**1.5** 定理 1.2 的证明给出 $\|g_{j+1}-g_j\|_\infty\leq(M/m^2)(b_j-a_j)$，而从第 $n$ 轮继续迭代有 $b_{n+i}-a_{n+i}\leq q^i(b_n-a_n)$。对 $i\geq0$ 的差求和，并用 $g_{n+i}\to\phi$，得到所求上界。若此轮 $b_n=a_n$，误差界等于零。此时 $r_n$ 也已经处处等于 $\lambda$，故 $Tg_n=\lambda g_n$。

</div>

## 第二章　抽去总体放大后，剩下的变化为什么会衰减

<div data-mb-solution="sol-positive-integral-02-01" data-mb-for="positive-integral-02-01">

**2.1** 因测度给每点权重 $1/2$，算子矩阵为 $T=\tfrac12\begin{pmatrix}3&1\\1&3\end{pmatrix}$。向量 $(1,1)$、$(1,-1)$ 的特征值分别为 $2,1$。第一支已经按测度归一化，所以 $\phi=1$、$P=T/2$。两列和均为一，因此 $\pi(g)=(g(1)+g(2))/2$ 满足不变性与归一化，由定理 2.1 它就是唯一所求泛函。$\ker\pi=\mathbb C(1,-1)$，故 $P^n$ 的限制范数恰为 $2^{-n}$。本例 $m=1,M=3$，定理给的 $q=5/6$，大于这一空间上的实际单步因子 $1/2$。

</div>

<div data-mb-solution="sol-positive-integral-02-02" data-mb-for="positive-integral-02-02">

**2.2** 习题 1.2 给出 $\lambda=\int ab\,d\mu$ 与 $\phi=a/\int a\,d\mu$。代入 $Pg=T(\phi g)/(\lambda\phi)$ 得

$$
Pg(x)=\frac{\int abg\,d\mu}{\int ab\,d\mu} .
$$

输出与 $x$ 无关，而且输入为常数时保持其值，故一次即可达到极限。由定理 2.1，$\pi(g)$ 恰为右边的积分比值。

</div>

<div data-mb-solution="sol-positive-integral-02-03" data-mb-for="positive-integral-02-03">

**2.3** 令 $(T^{\mathrm t}v)(y)=\int k(x,y)v(x)\,d\mu(x)$。转置核满足同样的紧性、连续性和严格正性假设，由定理 1.2 存在 $T^{\mathrm t}\psi=\lambda'\psi$，其中 $\psi>0$、$\int\psi\,d\mu=1$。Fubini 给

$$
\lambda\int\phi\psi\,d\mu=\int (T\phi)\psi\,d\mu
=\int\phi\,T^{\mathrm t}\psi\,d\mu=\lambda'\int\phi\psi\,d\mu .
$$

公共积分严格正，故 $\lambda'=\lambda$。对任意 $g\in E$，有

$$
\int \phi\psi Pg\,d\mu=\frac1\lambda\int\psi\,T(\phi g)\,d\mu
=\frac1\lambda\int(T^{\mathrm t}\psi)\phi g\,d\mu
=\int\phi\psi g\,d\mu .
$$

因此 $\int\phi\psi g\,d\mu/\int\phi\psi\,d\mu$ 是归一化的有界不变泛函，由唯一性它等于 $\pi(g)$。

</div>

<div data-mb-solution="sol-positive-integral-02-04" data-mb-for="positive-integral-02-04">

**2.4** 有 $Tf=a\int af+b\int bf$，并且 $\int ab=0$。所以 $Ta=a$、$Tb=b$、$T^2=T$，值域为 $\operatorname{span}_{\mathbb C}\{a,b\}$，恰是特征值 $1$ 的特征空间。取一个支撑在 $(1/3,2/3)$ 中的非零连续函数可见零也是特征值。对 $z\notin\{0,1\}$，$(z-1)^{-1}T+z^{-1}(I-T)$ 是 $zI-T$ 的逆，故全谱为 $\{0,1\}$。值域中的函数都在中间开区间为零。若 $f$ 处处严格正，则 $\int af,\int bf$ 都严格正，$Tf\ne0$。所以两个特征空间均没有严格正的函数。

</div>

<div data-mb-solution="sol-positive-integral-02-05" data-mb-for="positive-integral-02-05">

**2.5** 对方程作用 $\pi$，由不变性得 $\pi(f)=0$。反过来，若 $\pi(f)=0$，定理 2.1 给 $\|P^nf\|_\infty\leq q^n D(f)$。因此级数 $\sum_{n\geq0}P^nf$ 在 $E$ 中收敛，定义

$$
v=\sum_{n=0}^\infty P^n f,\qquad
\|v\|_\infty\leq\frac{D(f)}{1-q}
$$

每项的 $\pi$ 值都是零，因此 $\pi(v)=0$。对部分和作用 $I-P$ 得 $f-P^{N+1}f$，此式趋于 $f$，故它解方程。任两解之差属于 $\ker(I-P)$，由定理 2.2，这个核为常数空间。加上 $\pi(v)=0$ 的限制后只能有这一解。

</div>
