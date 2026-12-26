# 习题解答

## 半变差与有界积分

<div data-mb-solution="semivariation-sharp-two-answer" data-mb-for="semivariation-sharp-two">

**1.1** 空集和全集的质量均为零，两个单点质量的绝对值为 $1$，所以 $M(\Omega)=1$。对实数值测度，标量化只会乘一个绝对值不超过 $1$ 的系数，故 $s(\Omega)=v(\Omega)=2$。$I_\Omega(h)=h(1)-h(2)$，在 $h=(1,-1)$ 时达到 $2$，且在单位球上不可能更大。因此 $s/M=2$，一般不能减小这个常数。

</div>

<div data-mb-solution="semivariation-axis-sums-answer" data-mb-for="semivariation-axis-sums">

**1.2** 单点的半变差分别是 $1$ 和 $2$。对单位方向 $(u,w)$，两个原子的标量变差之和为 $|u|+2|w|\le\sqrt5$，等号由 $(u,w)=(1,2)/\sqrt5$ 取得。因此全集的半变差是 $\sqrt5$，比两单点的和小。取 $h\equiv1$，得到 $I_\Omega h=(1,2)$，其范数为 $\sqrt5$，正好取得积分算子的范数。

</div>

<div data-mb-solution="semivariation-linear-image-answer" data-mb-for="semivariation-linear-image">

**1.3** 有界性使 $L$ 与范数收敛的和交换，因而 $L\mu$ 是向量测度。对 $\|y^*\|\le1$，
$$
y^*(L\mu)=(y^*\circ L)\mu,\qquad \|y^*\circ L\|\le\|L\|.
$$
若 $\|L\|=0$，半变差为零；否则先除以 $\|L\|$、再使用半变差定义得到所求不等式。积分交换式先由有限分块和给出，再由有界函数的一致简单逼近和 $L$ 的连续性得到。若 $L$ 等距，则对每个 $h$ 有 $\|L(I_Eh)\|=\|I_Eh\|$，对有界函数单位球取上确界并用命题 1.2，得 $s_{L\mu}(E)=s_\mu(E)$。

</div>

<div data-mb-solution="semivariation-weighted-density-answer" data-mb-for="semivariation-weighted-density">

**1.4** 两个坐标泛函将向量测度分别变为 $d\ell$ 与 $t\,d\ell$，故坐标积分公式给出
$$
I_E(t^n)=\left(\int_E t^n\,d\ell(t),\,\int_E t^{n+1}\,d\ell(t)\right).
$$
取 $E=[0,1]$ 得 $\big((n+1)^{-1},(n+2)^{-1}\big)$。两个坐标都是非负的，各自小于或等于全集的对应坐标，因此两者的 Euclidean 范数对 $E$ 一致趋零。逐点极限是 $1_{\{1\}}$，它在两个坐标的标量测度下都为零几乎处处；故极限积分在每个 $E$ 上都为零。

</div>

<div data-mb-solution="semivariation-control-measure-answer" data-mb-for="semivariation-control-measure">

**1.5** 若结论不成立，有 $\eta>0$ 及一列子序列 $E_{n_k}$ 满足 $s(E_{n_k})\ge\eta$。因原序列的 $\rho$ 测度趋零，可进一步令 $\rho(E_{n_k})\le 2^{-k}$。置 $F_m=\bigcup_{k\ge m}E_{n_k}$、$F=\bigcap_m F_m$。由次可加性，$\rho(F)\le\sum_{k\ge m}2^{-k}$ 对每个 $m$ 成立，故 $\rho(F)=0$。对任意 $A\subset F_m$，$A\cap F$ 零测，因而 $\mu(A)=\mu(A\setminus F)$。对上确界取遍 $A$ 得 $M(F_m)=M(F_m\setminus F)$。$F_m\setminus F$ 递减至空集，于是定理 1.3 与命题 1.1 给出 $M(F_m)\to0$。最后，
$$
\eta\le s(E_{n_m})\le2M(E_{n_m})\le 2M(F_m)\longrightarrow0,
$$
矛盾。只要求 $\rho$-零集对 $\mu$ 为零，不要求 $\mu$ 有相对于 $\rho$ 的范数可积密度。

</div>

## 原子模型

<div data-mb-solution="atomic-integrals-harmonic-weights-answer" data-mb-for="atomic-integrals-harmonic-weights">

**2.1** 命题 2.1 给出 $v(E)=1+1/2=3/2$、$s(E)=\sqrt{1+1/4}=\sqrt5/2$。取 $h=1_E$，则 $\|h\|_\infty=1$，积分是 $e_1+\tfrac12 e_2$，其范数为 $\sqrt5/2$，取得上界。

</div>

<div data-mb-solution="atomic-integrals-log-endpoint-answer" data-mb-for="atomic-integrals-log-endpoint">

**2.2** 这里 $b_n=1/(\sqrt n(\log n)^\beta)$（$n\ge 2$），故 $b\in\ell^2$ 等价于
$$
\sum_{n\ge2}\frac{1}{n(\log n)^{2\beta}}<\infty.
$$
被加项的连续版本对于充分大的 $n$ 单调递减，对任意固定实 $\beta$ 都成立：其对数导数为 $-(1+2\beta/\log x)/x$，大 $x$ 时为负。比较积分并令 $u=\log x$，尾部的收敛等价于 $\int^\infty u^{-2\beta}\,du<\infty$，即 $\beta>1/2$。因此当且仅当 $\beta>1/2$ 时向量可积。其余情形 $b\notin\ell^2$，在定理 2.2 的构造中取连续块 $J_k$ 使块范数至少为 $1$，就给出单个 $y\in\ell^2$ 使 $\sum_n|y_n b_n|=\infty$。

</div>

<div data-mb-solution="atomic-integrals-sparse-obstruction-answer" data-mb-for="atomic-integrals-sparse-obstruction">

**2.3** 此时 $b_n$ 是二的幂集合的指标，属于 $\ell^\infty$ 但不属于 $c_0$；定理 2.2 直接给出两种可积性的结论。若 $M<N$，差 $I_\Omega f_N-I_\Omega f_M$ 的坐标为 $1_{\{M<n\le N,\ n=2^k\text{ for some }k\ge0\}}$。在 $(M,N]$ 中有二的幂时距离为 $1$，无二的幂时为零；在任意大的 $M$ 后可取 $N$ 使距离为 $1$，故不存在 $c_0$ 中的范数极限。

</div>

<div data-mb-solution="atomic-integrals-scalar-absolute-answer" data-mb-for="atomic-integrals-scalar-absolute">

**2.4** $b_n=(-1)^n n^{-3/4}$，故 $\sum_n |b_n|^2=\sum_n n^{-3/2}<\infty$，按定理 2.2 向量可积。因 $v$ 在点 $n$ 的质量为 $1/n$，有 $\int |f|\,dv=\sum_n n^{-3/4}=\infty$，交替符号并不能使绝对和收敛。对每个 $E$，截断误差平方至多为
$$
\sum_{n>N}n^{-3/2}\le\int_N^\infty t^{-3/2}\,dt=2N^{-1/2}\qquad(N\ge1).
$$
范数上界因而是 $\sqrt2\,N^{-1/4}$，与 $E$ 无关。

</div>

<div data-mb-solution="atomic-integrals-dominated-coordinates-answer" data-mb-for="atomic-integrals-dominated-coordinates">

**2.5** 记 $b^{(j)}_n=a_nf_j(n)$、$b_n=a_nf(n)$。逐点极限保持 $|b_n|\le |c_n|$，所以所有 $b^{(j)}$ 和 $b$ 都在 $\ell^2$ 中，按定理 2.2 各函数向量可积。对任何 $K$，
$$
\|b^{(j)}-b\|_2^2\le\sum_{n\le K}|b^{(j)}_n-b_n|^2+4\sum_{n>K}|c_n|^2.
$$
先令 $K$ 足够大使第二项任意小，再令 $j$ 大使有限和足够小。限制在任意 $E$ 不会增大 $\ell^2$ 范数，所以 $\sup_E\|1_E(b^{(j)}-b)\|_2\to0$。这里的控制量是坐标平方和，不是 $\sup_{j,n}|f_j(n)|$。

</div>
