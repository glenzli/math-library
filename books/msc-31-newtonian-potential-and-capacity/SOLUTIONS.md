# 习题解答

## 第一章　球面平均怎样辨认点源

<div data-mb-solution="newton-01-translated-source-answer" data-mb-for="newton-01-translated-source">

**1.1** 在三维，$c_3=1/(4\pi)$。故在 $x\ne b$ 时有 $U(x)=m/(4\pi|x-b|)$，而 $U(b)=+\infty$。球面上的外法向就是远离 $b$ 的径向方向，所以 $-\partial_n U=m/(4\pi r^2)$。乘以球面积 $4\pi r^2$ 后，负法向总通量为 $m$。

对任意 $\psi\in C_c^\infty(\mathbb R^3)$，令 $z=x-b$，则 $\psi(z+b)$ 也是测试函数，且其 $z$ 变量 Laplace 算子等于 $\Delta\psi(z+b)$。由定理 1.1，

$$
\int U(x)(-\Delta\psi(x))\,dx
=m\int\Phi(z)(-\Delta_z[\psi(z+b)])\,dz
=m\psi(b).
$$

因此分布源确为 $m\delta_b$。

</div>

<div data-mb-solution="newton-01-crossing-source-means-answer" data-mb-for="newton-01-crossing-source-means">

**1.2** 定理 1.2 分别应用到距中心为 $1$ 和 $3$ 的两份点源。以 $c=1/(4\pi)$ 记三维常数，则平均为

$$
c\left(\frac1{\max(r,1)}+\frac2{\max(r,3)}\right)
=
\begin{cases}
5c/3,&0<r\le1,\\
c(1/r+2/3),&1<r\le3,\\
3c/r,&3<r.
\end{cases}
$$

中心值是 $5c/3$。当 $r>1$ 时，第一项比中心贡献严格小，第二项至多等于其中心贡献，所以平均与中心值相等恰在 $0<r\le1$ 时。等号包含点源恰落在球面上的 $r=1$。

</div>

<div data-mb-solution="newton-01-two-shells-answer" data-mb-for="newton-01-two-shells">

**1.3** 将两个球壳的内、外位势按质量加权，写 $c=1/(4\pi)$，得到

$$
U_\mu(x)=
\begin{cases}
2c/3,&0\le r\le1,\\
(c/3)(r^{-1}+1),&1<r\le2,\\
c/r,&2<r.
\end{cases}
$$

中段在 $r=1$ 处的右极限为 $2c/3$，在 $r=2$ 的值为 $c/2$，与相邻段一致。三段导函数依次为 $0$、$-c/(3r^2)$、$-c/r^2$。沿 $r$ 增大的方向，$r=1$ 处导数右值减左值为 $-c/3$，$r=2$ 处为 $-c/4+c/12=-c/6$。负跳量乘以相应球面面积，分别得到壳上的质量 $1/3$ 和 $2/3$。

</div>

<div data-mb-solution="newton-01-volume-ball-answer" data-mb-for="newton-01-volume-ball">

**1.4** 球内公式的径向导数是 $-c_d(d-2)r/R^d$，球外公式的径向导数是 $-c_d(d-2)r^{1-d}$。二者在 $R$ 的极限都是 $-c_d(d-2)R^{1-d}$，位势值也连续。球内只须对 $|x|^2$ 求 Laplace 算子，得到

$$
-\Delta U_{\mu_R}=\frac{c_dd(d-2)}{R^d}
=\frac{d}{\omega_{d-1}R^d}\qquad (|x|<R).
$$

球外由第一章的核计算知 $-\Delta U_{\mu_R}=0$。取含测试函数支撑的大球，在 $B(0,R)$ 与外球环分别对 $\psi\nabla U_{\mu_R}-U_{\mu_R}\nabla\psi$ 用散度公式。界面项由 $U_{\mu_R}$ 和径向导数的左右极限配对，因两区的外法向相反而抵消。大球边界无贡献，留下球内常密度。它等于球体积的倒数，故源恰是均匀的球内概率测度。

</div>

<div data-mb-solution="newton-01-collapsing-shell-answer" data-mb-for="newton-01-collapsing-shell">

**1.5** 若 $f$ 有界连续，则 $|\int f\,d\sigma_\varepsilon-f(0)|\le\sup_{|x|=\varepsilon}|f(x)-f(0)|\to0$。对任意与原点距离至少为 $a>0$ 的集合，一旦 $\varepsilon<a$，球壳公式给出 $U_{\sigma_\varepsilon}(x)=\Phi(x)$ 在该集合上成立。

差值几乎处处非负，且只在 $|x|<\varepsilon$ 有非零值，故

$$
\begin{aligned}
\|\Phi-U_{\sigma_\varepsilon}\|_{L^1(\mathbb R^d)}
&=c_d\omega_{d-1}\int_0^\varepsilon\bigl(r^{2-d}-\varepsilon^{2-d}\bigr)r^{d-1}\,dr\\
&=c_d\omega_{d-1}\varepsilon^2\left(\frac12-\frac1d\right)
=\frac{\varepsilon^2}{2d}.
\end{aligned}
$$

在中心，球壳位势为 $c_d\varepsilon^{2-d}$，随 $\varepsilon\downarrow0$ 发散到 $+\infty$，与极限点源的中心位势相符。

</div>

## 第二章　单位电荷怎样在紧集上取得最低能量

<div data-mb-solution="newton-02-scaling-answer" data-mb-for="newton-02-scaling">

**2.1** 写 $T(x)=a+\lambda x$。当 $\lambda>0$ 时，$T$ 将 $K$ 同胚地映到 $a+\lambda K$，推前 $T_\#\mu$ 给出对应概率测度族之间的双射。核满足 $\Phi(Tx-Ty)=\lambda^{2-d}\Phi(x-y)$，包括对角线上的无穷值。因此

$$
I(T_\#\mu)=\lambda^{2-d}I(\mu),\qquad
w(a+\lambda K)=\lambda^{2-d}w(K).
$$

取倒数即得容量等式。若 $K$ 容量为正，$T_\#\mu_*$ 取得新的下确界，故由唯一性为新的平衡测度。空集的像仍为空集，容量为零。$\lambda=0$ 时，非空 $K$ 的像只有点 $a$，同样容量为零。

</div>

<div data-mb-solution="newton-02-countable-compacts-answer" data-mb-for="newton-02-countable-compacts">

**2.2** 空集的容量由定义为零。若非空紧集 $K$ 可数，对任意 $\mu\in\mathcal P(K)$ 将 $K$ 写成单点的不交并。可数可加性给出 $1=\sum_{x\in K}\mu(\{x\})$，故至少有一点 $x$ 带正质量。积测度 $\mu\otimes\mu$ 给对角点 $(x,x)$ 赋予正质量，核在该处无穷大，故自能无穷大。对题给序列及其极限点组成的紧集，即使令 $\mu(\{0\})=0$，质量和仍迫使某个 $e_1/n$ 有正质量，所以容量仍为零。

</div>

<div data-mb-solution="newton-02-two-sphere-energy-answer" data-mb-for="newton-02-two-sphere-energy">

**2.3** $\sigma_R$ 支撑在 $K$ 上，其位势在 $K$ 处处等于 $w_R=c_dR^{2-d}$，故由定理 2.3，$\sigma_R$ 是唯一平衡测度，$\operatorname{Cap}(K)=1/w_R$。又 $I(\sigma_r)=w_r=c_dr^{2-d}$，且 $I(\sigma_r,\sigma_R)=\int U_{\sigma_R}\,d\sigma_r=w_R$。因此

$$
\begin{aligned}
I(t\sigma_r+(1-t)\sigma_R)-w(K)
&=t^2w_r+2t(1-t)w_R+(1-t)^2w_R-w_R\\
&=t^2 c_d(r^{2-d}-R^{2-d}).
\end{aligned}
$$

括号严格为正，故只要内壳承担正质量，能量就严格上升。

</div>

<div data-mb-solution="newton-02-growth-and-critical-segment-answer" data-mb-for="newton-02-growth-and-critical-segment">

**2.4** 令 $q=d-2>0$。对 $x,y\in\mathbb R^d$，由 $|x-y|^{-q}=\int_{|x-y|}^\infty q r^{-q-1}\,dr$ 及 Tonelli 定理，

$$
U_\mu(x)=c_dq\int_0^\infty\mu(B(x,r))r^{-q-1}\,dr.
$$

该恒等式允许无穷值。对 $x\in K$，$r\le1$ 时积分用 $Cr^s$ 控制，$r>1$ 则用总质量 $1$ 控制。故 $U_\mu(x)\le c_d q(C/(s-q)+1/q)$ 一致成立，再对 $\mu$ 积分就得自能有限。

在三维令 $K$ 为单位线段。固定 $0<r\le1$，令 $n=\lceil2/r\rceil$，将线段切成 $n$ 个等长的不交 Borel 小段，端点各归到一段。段长至多 $r/2$。记各段质量为 $m_i$，则同段中两点距离严格小于 $r$，故

$$
\int \mu(B(x,r))\,d\mu(x)\ge\sum_{i=1}^n m_i^2\ge \frac1n\ge \frac r3.
$$

第二步用 $\sum m_i=1$ 的 Cauchy–Schwarz 不等式，最后一步用 $n\le 3/r$。当 $q=1$ 时，把这个估计代入自能的分层积分，在 $0<r\le1$ 上得到下界 $\frac{c_3}{3}\int_0^1r^{-1}\,dr=+\infty$。均匀线段测度满足 $\mu(B(x,r))\le2r$，所以仅有临界增长指数 $s=q$ 时仍可能出现无穷能量。

</div>

<div data-mb-solution="newton-02-decreasing-compact-sets-answer" data-mb-for="newton-02-decreasing-compact-sets">

**2.5** 由单调性，$\operatorname{Cap}(K_n)$ 递减到某个 $L\ge\operatorname{Cap}(K)$。若 $L=0$，结论立即成立。若 $L>0$，则每个 $K_n$ 有平衡测度 $\mu_n$。由引理 2.1 在 $\mathcal P(K_1)$ 中选弱收敛子列，记其极限为 $\mu$。对每个固定 $m$，当 $n\ge m$ 时，$\int\operatorname{dist}(x,K_m)\,d\mu_n(x)=0$。距离函数在 $K_1$ 上连续有界，故 $\mu$ 对它的积分也为零。由于 $K_m$ 闭，$\mu(K_m)=1$，从而 $\mu(K)=1$。

能量下半连续给出 $I(\mu)\le\lim_{n\to\infty}w(K_n)=1/L<\infty$。故 $w(K)\le 1/L$，即 $\operatorname{Cap}(K)\ge L$。连同前一不等式，得到容量等式，且 $\mu$ 取得 $w(K)$。因此任何弱收敛子列的极限都是 $K$ 的唯一平衡测度。若整个序列没有弱收敛于该极限，则有一个连续测试函数和一个子列，沿该子列积分始终与极限积分相隔某个正距离。引理 2.1 从中再选出弱收敛子列，与极限的唯一性冲突，故全序列弱收敛。

</div>
