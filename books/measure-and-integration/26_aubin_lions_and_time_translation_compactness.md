# 第二十六章　Aubin–Lions 紧性定理与时间平移

对时间依赖的函数族，空间正则性的有界估计不足以保证时空范数下相对紧。本章在三个连续嵌入的 Banach 空间中，利用中间空间与较弱空间间的 Ehrling 不等式，将时间平移估计转化为目标空间中的平移控制，再借助时间分段平均证明 Aubin–Lions 紧性定理。

## 26.1 紧嵌入与 Ehrling 不等式

设 $X,B,Y$ 为 Banach 空间，连续线性嵌入 $X\hookrightarrow B\hookrightarrow Y$，第一条嵌入紧，且嵌入均为单射；把它们记成兼容的包含。$B$ 为目标空间，$X$ 用于空间正则性估计，$Y$ 用于时间正则性估计。

**引理 26.1（Ehrling 不等式）。** 对每个 $\epsilon>0$，存在 $C_\epsilon<\infty$，使
$$
 \|x\|_B\le\epsilon\|x\|_X+C_\epsilon\|x\|_Y\quad(x\in X).
 \tag{26.1}
$$

**证明。** 反设对某个 $\epsilon$ 不存在相应常数。对每个整数 $k$ 取一个反例并按 $B$ 范数归一，使 $\|x_k\|_B=1$、$\epsilon\|x_k\|_X+k\|x_k\|_Y<1$。$X$ 有界性和紧嵌入给一个在 $B$ 收敛的子列；其极限的 $B$ 范数为一，而连续嵌入到 $Y$ 后该子列趋零。由单射，极限必须为零，矛盾。$\square$

这个不等式没有预先给出 $C_\epsilon$ 如何发散，也不等价于幂次插值。它表明在 $X$ 范数一致有界的条件下，$Y$ 范数趋零蕴含 $B$ 范数趋零。

## 26.2 时间平移估计与 Aubin–Lions 紧性定理

设 $1\le p<\infty$，$T>0$。各向量积分按[第二十一章](21_pettis_measurability_bochner_integral_and_variation.md)的 Bochner 意义理解。对一族 $u$，假设 $\|u\|_{L^p(0,T;X)}\le M$；时间控制可直接给为
$$
 \sup_u\|u(\cdot+\rho)-u\|_{L^p(0,T-\rho;Y)}
   \longrightarrow0\qquad(\rho\downarrow0).
 \tag{26.2}
$$
时间平移条件还可由时间导数的估计推出：若每个 $u$ 在 $Y$ 中有绝对连续代表
$$
 u(t)=u(0)+\int_0^t v(s)\,ds,\qquad \|v\|_{L^1(0,T;Y)}\le K,
 \tag{26.3}
$$
则时间差的 $Y$ 范数由 $\int_t^{t+\rho}\|v(s)\|_Y\,ds$ 控制。将该标量被积函数零延拓后，以长度 $\rho$ 的移动积分核与它卷积，Minkowski 的积分形式给
$$
 \|u(\cdot+\rho)-u\|_{L^p(0,T-\rho;Y)}\le\rho^{1/p}K.
 \tag{26.4}
$$
事实上先把积分变量 $s$ 固定，时间核 $t\mapsto\mathbf1_{\{t<s<t+\rho\}}$ 的 $L^p$ 范数至多 $\rho^{1/p}$，再对 $s$ 积分即可，因此只须假设 $v$ 属于 $L^1(Y)$。

**定理 26.2（Aubin–Lions 的时间平移形式）。** 在上述嵌入条件下，若一族函数在 $L^p(0,T;X)$ 中有界，且满足 (26.2)，则它在 $L^p(0,T;B)$ 中相对紧。特别地，(26.3) 足以给出结论。

**证明。** 将 (26.1) 用在时间差上，取 $L^p$ 范数并使用三角不等式。有
$$
 \|u(\cdot+\rho)-u\|_{L^p(0,T-\rho;B)}
 \le 2\epsilon M+C_\epsilon\|u(\cdot+\rho)-u\|_{L^p(0,T-\rho;Y)}.
$$
先固定小的 $\epsilon$，再选小的 $\rho$，即得在 $B$ 中的一致时间平移连续性。

现在把 $[0,T]$ 均分为 $N$ 段 $I_j$，长 $h=T/N$。设 $A_h u$ 在每段上等于 $h^{-1}\int_{I_j}u(s)\,ds$（在 $X$ 中积分）。在每个时间分段内应用 Jensen 不等式，与[上一章的格内估计](25_kolmogorov_riesz_and_finite_cell_averages.md)相同地得到
$$
 \begin{aligned}
 \|u-A_hu\|_{L^p(0,T;B)}^p
 &\le h^{-1}\sum_j\int_{I_j}\int_{I_j}\|u(t)-u(s)\|_B^p\,ds\,dt\\
 &\le \frac{2}{h}\int_0^h
      \|u(\cdot+\rho)-u\|_{L^p(0,T-\rho;B)}^p\,d\rho.
 \end{aligned}
 \tag{26.5}
$$
这里按间距 $\rho$ 积分，没有用对区间端点外的延拓；除去同一分段的限制得到右侧上界。因此 $A_h$ 的逼近误差在整族上趋零。固定 $h$ 后，每段的平均在 $X$ 中有界于 $h^{-1/p}M$，所以各段的平均值在 $B$ 中相对紧。对有限段取有限网的乘积，便给整个 $A_h$ 像在 $L^p(B)$ 中的有限网。加上任意小的统一近似误差，原族全有界；完备性给相对紧。$\square$

## 26.3 热方程的时空强紧性

设 $\Omega\subset\mathbb R^n$ 为有界开集，取 $X=H_0^1(\Omega)$、$B=L^2(\Omega)$、$Y=H^{-1}(\Omega)=(H_0^1(\Omega))^*$，并用完整 $H^1$ 范数定义其对偶范数。上一章由零延拓和平移估计证明了第一条嵌入紧；对第二条，$f$ 作用为 $\varphi\mapsto\int_\Omega f\varphi$，Cauchy–Schwarz 给连续性，测试函数的 $L^2$ 稠密性给单射。在 $H^{-1}$ 中，$\Delta u$ 由 $\langle\Delta u,\varphi\rangle=-\int_\Omega\nabla u\cdot\nabla\varphi$ 定义，因而
$$
 \|\Delta u\|_{H^{-1}}\le\|\nabla u\|_2.
$$
例如已知 $u_j$ 在 $L^2(0,T;H_0^1)$ 中有界，且其 $H^{-1}$ 值时间积分形式满足 $\partial_t u_j=\Delta u_j+f_j$，其中 $f_j$ 在 $L^2(0,T;H^{-1})$ 中有界，则 $\partial_t u_j$ 在 $L^1(0,T;H^{-1})$ 也一致有界。故可以抽取子列在时空 $L^2$ 强收敛。强收敛可用于证明某些非线性表达式的收敛，而弱收敛一般不足以得到该结论，例如实值情形 $u_j^2\to u^2$ 于 $L^1$，因为
$$
 \|u_j^2-u^2\|_{L^1((0,T)\times\Omega)}
 \le \|u_j-u\|_{L^2((0,T)\times\Omega)}
        \bigl(\|u_j\|_{L^2((0,T)\times\Omega)}+\|u\|_{L^2((0,T)\times\Omega)}\bigr).
$$

结论不是逐时刻一致收敛；支撑测度趋零而高度不变的函数列可以在有限指数 $L^p$ 中收敛于零，而不在 $L^\infty$ 中收敛于零。更一般的时间指数和紧性刻画见 [Simon 的论文](https://doi.org/10.1007/BF01762360)。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　时间分段平均的精确误差。** 对 $u(t)=t$、$T=1$ 和 $p=2$，计算等分平均 $A_hu$ 与 $\|u-A_hu\|_2^2$，并用时间平移差核对 (26.5) 的上界。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　三类加权序列空间的 Ehrling 不等式。** 对实序列 $x=(x_j)_{j\ge1}$，分别以 $\|x\|_X^2=\sum j^2x_j^2$、$\|x\|_B^2=\sum x_j^2$、$\|x\|_Y^2=\sum j^{-2}x_j^2$ 为范数平方，各空间取使相应级数有限的全部序列。证明第一条嵌入紧，并用 Cauchy–Schwarz 给出 (26.1) 的显式 $C_\epsilon$。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　时间导数属于 $L^p$ 时的改进估计。** 若 (26.3) 中的 $v$ 实际还有 $\|v\|_{L^p(0,T;Y)}\le K_p$，把 (26.4) 改进为 $K_p\rho$。比较当 $p>1$ 时两种收敛速率。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　L∞ 时间范数下的反例。** 取 $T=1,X=B=Y=\mathbb R$，选非零 $\psi\in C_c^\infty((-1/4,1/4))$，定义 $u_k(t)=\psi(k(t-1/2))$。验证时间导数在 $L^1$ 有界且各有限 $p$ 有 $u_k\to0$；证明它在 $L^\infty$ 没有强收敛子列。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　空间紧嵌入的必要性。** 取 $X=B=Y=\ell^2$，$u_j(t)=e_j$ 为标准基的常值轨道。核对两个时间假设，计算两条轨道的 $L^p(0,T;\ell^2)$ 距离，并指出缺少定理的哪条条件。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
