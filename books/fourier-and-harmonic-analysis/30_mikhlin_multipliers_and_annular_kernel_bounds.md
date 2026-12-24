# 第三十章　从几阶频率导数，怎样读出全空间的乘子界

用 Fourier 变换可以把微分方程中的导数变成乘法，或按频率删去不想要的信号。在平方可积空间里，频率上的系数只要有界就够了，能量估计由 Plancherel 定理直接给出。换一个积分指数，这种逐点估计就不再管用，因为频率操作的核会把各处的输入连在一起。一个有用的替代条件是：每将频率放大一倍，符号的导数量也按相同的比例重新计算。本章证明，检查有限阶这种无量纲导数，足以在所有中间指数上控制乘子，并说明这些条件来自核的尾部，而不是来自核逐点绝对可积。

## 30.1 乘子与尺度归一化

用 Fourier 约定 $\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx$，有界符号 $m$ 的乘子定义为 $\widehat{T_mf}=m\widehat f$，先在 $L^2$ 上定义。取整数 $N=\lfloor d/2\rfloor+1$，并设
$$
 M_N(m)=\max_{|\alpha|\le N}\sup_{\xi\ne0}|\xi|^{|\alpha|}|\partial^\alpha m(\xi)|.
$$
$\alpha$ 是多重指标；零阶要求就是符号有界。没有要求 $m$ 在原点连续。

**定理 30.1（Mikhlin 判据）。** 若 $m\in C^N(\mathbb R^d\setminus\{0\})$ 且 $M=M_N(m)<\infty$，则
$$
 \|T_m f\|_p\le C_{d,p}M\|f\|_p,\qquad 1<p<\infty .
$$
对 $f\in L^1\cap L^2$ 还具有弱一型估计
$$
 |\{|T_mf|>\lambda\}|\le C_d M\|f\|_1/\lambda,\qquad \lambda>0 .
$$

**证明。** 下两节证明环带核的积分差分界，再用该界处理一次 Calderón–Zygmund 分解。这里采用保证整数阶可直接核对的版本；更一般的分环带平方积分条件见 [Hörmander 的乘子论文](https://projecteuclid.org/journals/acta-mathematica/volume-104/issue-1-2/Estimates-for-translation-invariant-operators-in-Lp-spaces/10.1007/BF02547187.full)。

## 30.2 一个环带，两条可加的核估计

取径向光滑函数 $\chi$，在 $|\xi|\le1$ 时为 $1$，在 $|\xi|\ge2$ 时为 $0$，且沿径向递减（允许平坦区间）。记 $\eta(\xi)=\chi(\xi)-\chi(2\xi)$，则它支撑在 $1/2\le|\xi|\le2$，且对 $\xi\ne0$，$\sum_{j\in\mathbb Z}\eta(2^{-j}\xi)=1$。这个和在每点只有有限项，恒等式是望远镜求和。

写 $a_j(\xi)=m(2^j\xi)\eta(\xi)$，其逆 Fourier 变换为 $k_j$。代表第 $j$ 个环带的原尺度核为
$$
 K_j(x)=2^{jd}k_j(2^j x).
$$
因为 $a_j$ 的支撑远离原点，通过链式法则，$\|a_j\|_{C^N}$ 及每个 $\|\xi_\ell a_j\|_{C^N}$ 都至多为固定常数乘 $M$。在逆 Fourier 变换上，乘 $x^\alpha$ 对应频率求导，乘频率 $\xi_\ell$ 对应空间求导。Plancherel 因而给出
$$
 \|(1+|x|)^N k_j\|_2+\|(1+|x|)^N\nabla k_j\|_2\le C_d M .
$$
权重 $(1+|x|)^N$ 可由常数乘 $\sum_{|\alpha|\le N}|x^\alpha|$ 控制，所以只用了不超过 $N$ 阶导数。现在设 $\sigma=N-d/2>0$。Cauchy–Schwarz 不等式给出
$$
 \int_{|x|>R}|k_j(x)|\,dx\le C_d M(1+R)^{-\sigma},
 \qquad \|\nabla k_j\|_1\le C_dM .
$$
前一界使用 $\int_{|x|>R}(1+|x|)^{-2N}\,dx\le C_d(1+R)^{d-2N}$；这正是 $N>d/2$ 在证明中起作用的地方。

**引理 30.2（核的统一积分差分）。** 对任意有限 $F\subset\mathbb Z$ 和任意 $y\ne0$，有
$$
 \int_{|x|>2|y|}\left|\sum_{j\in F}\bigl(K_j(x-y)-K_j(x)\bigr)\right|\,dx\le C_d M .
$$

**证明。** 低频端 $2^j|y|\le1$，对 $k_j$ 沿线段积分其梯度并换元，得到 $\|K_j(\cdot-y)-K_j\|_1\le C_d M\,2^j|y|$。高频端 $2^j|y|>1$，在积分域上同时有 $|x|>2|y|$ 和 $|x-y|>|y|$，故两个核均可用各自的尾界，得到 $C_dM(2^j|y|)^{-\sigma}$。用三角不等式把有限和分开之后，对这两个半边的等比级数分别求和，结果与 $F,y$ 都无关。注意这不是宣称 $\sum_j\|K_j\|_1<\infty$；小相对位移提供了低频端的因子。

## 30.3 从坏立方体移开，再用抵消控制尾部

**证明（定理 30.1 的弱型与强型）。** 先按齐次性归一化 $M=1$（$M=0$ 时算子为零）。令 $T_F$ 为有限环带乘子，核是 $K_F=\sum_{j\in F}K_j$。有限重叠和 Plancherel 给 $\|T_F\|_{2\to2}\le C_d$。对 $f\in L^1\cap L^2$ 和阈值 $\lambda>0$，取二进网格上满足 $\langle |f|\rangle_Q>\lambda$ 的极大立方体 $Q$。它们互不相交，总体积不超过 $\|f\|_1/\lambda$；每个父立方体的平均不超过 $\lambda$，所以 $\langle|f|\rangle_Q\le 2^d\lambda$。设 $g=f$ 在这些立方体外，在 $Q$ 内令 $g=f_Q$；设 $b_Q=(f-f_Q)1_Q$。由分化定理、平均值不等式与零平均，有
$$
 \|g\|_\infty\le 2^d\lambda,\qquad
 \|g\|_1\le\|f\|_1,\qquad
 \int b_Q=0,\qquad
 \sum_Q\|b_Q\|_1\le2\|f\|_1 .
$$
因此 $T_Fg$ 的超水平集由 Chebyshev 不等式和 $L^2$ 界控制，其测度不超过 $C_d\|f\|_1/\lambda$。

将每个 $Q$ 以中心 $c_Q$ 扩大 $4\sqrt d$ 倍，其并集 $\Omega$ 仍满足 $|\Omega|\le C_d\|f\|_1/\lambda$。对 $x\notin\Omega$，减去只含 $c_Q$ 的核值：
$$
 T_Fb_Q(x)=\int_Q\bigl(K_F(x-y)-K_F(x-c_Q)\bigr)b_Q(y)\,dy .
$$
域外必有 $|x-c_Q|>2|y-c_Q|$（忽略边界零测集），于是引理 30.2 保证 $\int_{\Omega^c}|T_Fb_Q|\le C_d\|b_Q\|_1$。先求有限子和，再取极限：$b_Q$ 的级数在 $L^2$ 收敛，因为它们支集互不相交且 $\sum_Q\|b_Q\|_2^2\le C\|f\|_2^2$；从 $T_F$ 的 $L^2$ 收敛可抽取几乎处处收敛的子列，域外积分界由 Fatou 引理保留。再用 Chebyshev，得到坏部分在域外的弱型估计。合并好部分、坏部分及 $\Omega$，便得有限环带乘子的统一弱型界。

取 $F=[-L,L]\cap\mathbb Z$ 并令 $L\to\infty$，有 $T_F f\to T_mf$ 于 $L^2$。其几乎处处收敛子列和 Fatou 引理给 $T_m$ 同样的弱型界。再用弱一型和强二型之间的 Marcinkiewicz 插值定理得 $1<p<2$；对 $p>2$，伴随乘子符号是 $\overline m$，同样的导数界与 $p'<2$ 上的对偶性给出所求。缩放回一般 $M$ 就得两式。这里所用的插值定理与下一章同名的乘子判据是两个不同的结论。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　零次齐次不等于全局光滑。** 证明 $m(\xi)=-i\xi_\ell/|\xi|$ 满足任意有限阶的尺度导数界，故本章重新给出 Riesz 变换的 $L^p$ 有界性。说明为何原点的值不影响算子。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　热时间改变不了尺度常数。** 对 $m_t(\xi)=e^{-t|\xi|^2}$，证明 $t>0$ 时 $M_N(m_t)$ 一致有界；再用显式高斯核给出相应算子的 $L^p$ 范数上界 $1$。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　给每一圈独立设增益。** 对任意有界复数列 $(\varepsilon_j)$，证明 $m(\xi)=\sum_j\varepsilon_j\eta(2^{-j}\xi)$ 满足 $M_N(m)\le C_d\sup_j|\varepsilon_j|$，并解释为什么不需要 $\sum_j|\varepsilon_j|<\infty$。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　两端为什么都恰能加起来。** 写 $r=|y|>0$，选 $j_0$ 使 $2^{j_0}r\le1<2^{j_0+1}r$。给出引理 30.2 里两个几何级数的显式统一上界，并说明若尾部指数 $\sigma=0$，证明在哪里失效。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　乘子判据不能给出两个强端点。** 对一维 Hilbert 变换用输入 $f=1_{(0,1)}$，在端点附近和无穷远处分别读出强 $\infty$ 型和强一型为何失败。

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
