# 习题解答

## 第一章　局部展开怎样换基点

<div data-mb-solution="reg-sol-01-01" data-mb-for="reg-01-01">

**1.1　配对保留尺度。** 换元 $z=x+(\lambda^2 w_1,\lambda w_2)$。体积因子 $\lambda^3$ 与核中的 $\lambda^{-3}$ 抵消，乘积 $(z_1-x_1)(z_2-x_2)$ 变成 $\lambda^3w_1w_2$，故

$$
\int_{\mathbb R^2}(z_1-x_1)(z_2-x_2)\varphi_x^\lambda(z)\,\mathrm dz
=\lambda^3\int_{\mathbb R^2} w_1w_2\varphi(w)\,\mathrm dw .
$$

取一个非负非零的光滑函数，支撑在 $(1/4,3/4)^2$ 内，例如两个这种一维函数的乘积。其积分乘数严格为正，可缩放使其属于 $\mathcal B^r$ 而仍保有正矩。若关于 $w_1$ 偶对称，则 $w_1w_2\varphi(w)$ 关于 $w_1$ 奇对称，积分为零。

</div>

<div data-mb-solution="reg-sol-01-02" data-mb-for="reg-01-02">

**1.2　逐层检查平移。** 乘开 $(U+\eta)(V+\zeta)^2$，按加权次数得到

$$
\begin{array}{c|l|c}
\text{次数}&\text{分量}&\text{系数绝对值之和的上界}\\ \hline
4&UV^2&1\\
3&2\zeta UV&2\lambda\\
2&\zeta^2 U+\eta V^2&2\lambda^2\\
1&2\eta\zeta V&2\lambda^3\\
0&\eta\zeta^2&\lambda^4
\end{array}
$$

这里 $|\eta|\le\lambda^2$、$|\zeta|\le\lambda$。每一层 $\beta$ 的位移因子恰为 $4-\beta$ 阶。例如 $UV$ 的次数为 $3$，其系数只带一个一阶空间位移。

</div>

<div data-mb-solution="reg-sol-01-03" data-mb-for="reg-01-03">

**1.3　时间项遗漏在哪一阶。** 在 $x=(a,b)$，$f$ 的值为 $a$、空间导数为零，而时间导数对应的符号 $U$ 是二阶。加权一次截断因此是常数 $a$。取 $z=(a+\lambda^2,b)$，其尺度距离为 $\lambda$，截断误差恰为 $\lambda^2$。误差除以 $\lambda^3$ 后趋于无穷。

缩放测试的配对由换元给出

$$
\langle f-a,\varphi_x^\lambda\rangle
=\lambda^2\int_{\mathbb R^2}w_1\varphi(w)\,\mathrm dw .
$$

例如取非负非零的光滑测试，支撑在 $1/4<w_1<3/4$、$|w_2|<1/2$，并按测试类要求归一化。积分为正，因而测试确实读到二阶误差。

</div>

<div data-mb-solution="reg-sol-01-04" data-mb-for="reg-01-04">

**1.4　Taylor 预测的分层误差。** 因为 $\partial_x f=t+3x^2$、$\partial_t f=x$、$\partial_x^2 f=6x$，所以

$$
F(a,b)=(ab+b^3)\mathbf1+(a+3b^2)V+bU+3bV^2.
$$

把这个式子的 $U,V$ 换成 $U+\eta,V+\zeta$。常数项得到 $ab+b^3+(a+3b^2)\zeta+b\eta+3b\zeta^2$。而真正的新常数项为 $(a+\eta)(b+\zeta)+(b+\zeta)^3$。二者之差是 $\eta\zeta+\zeta^3$。同样直接比较一次系数和二次系数得到

$$
\begin{aligned}
(F((a,b)+h)-\Gamma_hF(a,b))_0
&=(\eta\zeta+\zeta^3)\mathbf1,\\
(F((a,b)+h)-\Gamma_hF(a,b))_1
&=(\eta+3\zeta^2)V,\\
(F((a,b)+h)-\Gamma_hF(a,b))_2
&=\zeta U+3\zeta V^2 .
\end{aligned}
$$

若 $h=(\lambda^2,\lambda)$ 且 $\lambda>0$，它的尺度距离是 $\lambda$，相应范数依次为 $2\lambda^3$、$4\lambda^2$、$4\lambda$。各层都达到了对应的 $3-\beta$ 次，无法只靠 $f$ 的光滑性把这里的阶数提高。

</div>

<div data-mb-solution="reg-sol-01-05" data-mb-for="reg-01-05">

**1.5　一个可结合但失配的换中心法。** 由线性性，$C(x-y)+C(y-z)=C(x-z)$，故所给算子有 $\Gamma^C_{xy}\Gamma^C_{yz}=\Gamma^C_{xz}$。但是对所有坐标符号同时写出模型相容性，得到

$$
(z-x)+C(x-y)=z-y .
$$

这要求 $C h=h$ 对所有 $h=x-y$ 成立。若 $C=\mathrm{Id}$，命题 1.1 给出相容性，故条件还是充分的。

对题设剪切 $C$，用形式时间符号 $U$，且取 $x-y=(0,\lambda)$。换中心后的常数系数为 $\lambda$，而从二阶降到零阶的模型大小估计要求一个统一的 $C_0$ 使 $|\lambda|\le C_0|\lambda|^2$。让 $\lambda\downarrow0$ 可见第二条模型大小估计失败。

</div>

## 第二章　怎样从相容的局部模型读出分布

<div data-mb-solution="reg-sol-02-01" data-mb-for="reg-02-01">

**2.1　由相容性读出导数。** 由 $\Gamma_{yx}X=X+(y-x)$，模型化条件等价于 $a,b$ 局部有界，且对紧集中的近邻点有

$$
|a(y)-a(x)-b(x)(y-x)|\le C_K|y-x|^{3/2},
\qquad |b(y)-b(x)|\le C_K |y-x|^{1/2}.
$$

对第一式除以 $|y-x|$，得到固定 $x$ 的差商趋向 $b(x)$。第二式给出导数 $b$ 局部 $1/2$-Hölder。反之，若 $a\in C^{1,1/2}_{\rm loc}$ 且 $b=a'$，在包含 $x,y$ 之间线段的紧区间上取 $b$ 的 Hölder 常数 $H$。由基本微积分，

$$
|a(y)-a(x)-b(x)(y-x)|\le \int_0^{|y-x|} H r^{1/2}\,\mathrm dr
=\tfrac23 H |y-x|^{3/2}.
$$

连续性保证紧区间上的局部上界。定理 2.2 表明唯一重构是由 $a$ 给出的分布。

</div>

<div data-mb-solution="reg-sol-02-02" data-mb-for="reg-02-02">

**2.2　一个点的测试量级。** 在每个中心，

$$
\langle w,\varphi_x^\lambda\rangle
=c\lambda^{-S}\varphi(-D_{\lambda^{-1}}x)
+b\int_{\mathbb R^d}\varphi(z)\,\mathrm dz .
$$

若 $c\ne0$，绝对值至多 $|c|\lambda^{-S}+2^d|b|$，所以 $\gamma\le -S$ 时成立。反过来取 $x=0$ 及一个 $\varphi(0)>0$ 的固定测试，Dirac 项有非零的 $\lambda^{-S}$ 系数，而常数项有界。对足够小的 $\lambda$，绝对值至少为 $\tfrac12|c|\varphi(0)\lambda^{-S}$，故 $\gamma>-S$ 时不成立。

若 $c=0$ 而 $b\ne0$，统一上界是 $2^d|b|$，因此 $\gamma\le0$ 时成立。取一个积分非零的测试可知 $\gamma>0$ 时不成立。若 $c=b=0$，任意指数都成立。

</div>

<div data-mb-solution="reg-sol-02-03" data-mb-for="reg-02-03">

**2.3　无幂次的衰减也能辨认分布。** 使用定理 2.1 的同一个平滑核。此时在每个紧集上 $|w_\lambda(x)|\le M C_K/\log(e/\lambda)$。对固定测试 $\psi$，仍有 $\langle w,\psi\rangle=\lim_{\lambda\to0}\int w_\lambda(x)\psi(x)\,\mathrm dx$。右边的绝对值由 $M C_K\|\psi\|_{L^1}/\log(e/\lambda)$ 控制，因而为零。

反过来看逐尺度近似的相邻差。取 $\eta$ 为非零的光滑紧支撑函数、$u_0=0$，令 $u_n=\eta\sum_{k=1}^n k^{-1}$。相邻差的局部范数为 $\|\eta\|_{\infty;K}/(n+1)$，但 $\langle u_n,\eta\rangle$ 发散。平滑核的估计每次直接控制同一分布在当下尺度的读数，取极限即可。近似序列的估计只控制相邻的变化，通常需要把整列变化相加。

</div>

<div data-mb-solution="reg-sol-02-04" data-mb-for="reg-02-04">

**2.4　测到真正的三阶余项。** 在 $(a,b)$ 的数据是

$$
F(a,b)=(e^a+b^3)\mathbf1+3b^2 V+e^a U+3bV^2 .
$$

命题 1.2 给出 $\gamma=3$ 的相容性，定理 2.2 给出重构 $e^t+x^3$。在原点，$\Pi_0F(0)$ 是 $1+t$。用 $t=\lambda^2 w_1,\ x=\lambda w_2$ 换元，得到

$$
\lambda^{-3}\langle f-\Pi_0F(0),\varphi_0^\lambda\rangle
=\int_{\mathbb R^2}
\left(\lambda^{-3}(e^{\lambda^2 w_1}-1-\lambda^2 w_1)+w_2^3\right)
\varphi(w)\,\mathrm dw.
$$

支撑内的第一项由 $\tfrac12 e\lambda |w_1|^2$ 控制，所以极限是 $\int w_2^3\varphi(w)\,\mathrm dw$。取支撑在 $|w_1|<1/2$、$1/4<w_2<3/4$ 内的非负非零光滑测试并归一化，极限为正。

</div>

<div data-mb-solution="reg-sol-02-05" data-mb-for="reg-02-05">

**2.5　偶核近似测试函数的速率。** 令 $K$ 包含 $\operatorname{supp}\psi+[-1,1]^d$。分布 $w$ 在 $K$ 上连续，所以存在 $C_w,m$，使其配对由 $C_w$ 乘测试函数至多 $m$ 阶导数的最大上确界范数控制。对 $\partial^j\psi$（$|j|_1\le m$）按位移 $-D_\lambda v$ 展开至一次。常数项与原值抵消。由于 $\rho$ 为偶且各坐标的一阶矩为零，线性项积分为零。剩下的绝对值由

$$
\tfrac12\max_{|k|_1\le m+2}\|\partial^k\psi\|_\infty
\left(\sum_i \lambda^{s_i}|v_i|\right)^2
$$

控制。核的支撑内 $|v_i|\le1$，所以括号平方至多是 $d^2\lambda^{2s_{\min}}$。对核积分并用 $\int\rho=1$ 后，再用 $w$ 的有限阶界，可取 $C=\tfrac12 C_w d^2\max_{|k|_1\le m+2}\|\partial^k\psi\|_\infty$。该常数所用的紧集和阶数都与 $\lambda$ 无关。

</div>
