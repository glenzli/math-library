# 习题解答

## 第一章

<div data-mb-solution="stationary-mode-increment-answer" data-mb-for="stationary-mode-increment">

**1.1　同一模态在两个时刻的差。** 设 $\delta=|t-s|$。两时刻的方差均为 $1/(2\omega)$，协方差为 $e^{-\omega\delta}/(2\omega)$，故

$$
\mathbb E[(\phi_t-\phi_s)^2]=\frac{1-e^{-\omega\delta}}{\omega}.
$$

由于 $\omega>0$，这个式子恰在 $\delta=0$ 为零。对固定的 $\omega$，由 $e^{-\omega\delta}=1-\omega\delta+O(\delta^2)$ 得方差为 $\delta+O(\delta^2)$，所以首项为 $\delta$。

</div>

<div data-mb-solution="two-site-reflection-covariance-answer" data-mb-for="two-site-reflection-covariance">

**1.2　两个位置的相同与相反振动。** 对称和反对称单位向量 $v_+=(e_1+e_2)/\sqrt2$、$v_-=(e_1-e_2)/\sqrt2$ 是 $A$ 的本征向量，本征值分别为 $m^2$ 和 $m^2+2\kappa$。令 $\omega_-=\sqrt{m^2+2\kappa}$。由于 $t,s\ge0$，两个位置的反射协方差为

$$
e_1^{\mathsf T} C(-t,s)e_2
=\frac{e^{-m(t+s)}}{4m}-\frac{e^{-\omega_-(t+s)}}{4\omega_-}.
$$

两项的符号来自 $e_2=(v_+-v_-)/\sqrt2$。因为 $\omega_->m$，第二项相对第一项的绝对值为 $(m/\omega_-)e^{-(\omega_--m)(t+s)}$，趋于零。因此大时间由对称模态的频率 $m$ 支配。

</div>

<div data-mb-solution="conditioned-mode-residual-covariance-answer" data-mb-for="conditioned-mode-residual-covariance">

**1.3　同侧剩余的相关性。** 令 $c=1/(2\omega)$，展开 $\zeta_t^+=\phi_t-e^{-\omega t}\phi_0$ 与 $\zeta_s^+$ 的乘积。两个交叉项各为 $-c e^{-\omega(t+s)}$，最后的共同零时刻项为 $+c e^{-\omega(t+s)}$。因此

$$
\mathbb E[\zeta_t^+\zeta_s^+]
=c\big(e^{-\omega|t-s|}-e^{-\omega(t+s)}\big).
$$

$t=s$ 时是 $c(1-e^{-2\omega t})$。当 $t,s>0$，上式为正，因为 $|t-s|<t+s$。条件独立分开的是反射面的两侧，处于同一侧的两个残差仍含共同的高斯涨落。

</div>

<div data-mb-solution="oscillatory-perturbation-breaks-reflection-answer" data-mb-for="oscillatory-perturbation-breaks-reflection">

**1.4　混入一点平稳振荡。** 命题 1.1 与正文的平稳振荡例都给出普通半正定核，两个二次型以非负系数相加仍半正定。取 $t_j=\pi/2+j\pi$，$j\in\mathbb N_0$。此时 $\cos(2t_j)=-1$，故

$$
K_a(-t_j,t_j)=\frac{1-a}{2\omega}e^{-2\omega t_j}-a .
$$

随着 $j\to\infty$，右端趋于 $-a<0$，因此对足够大的 $j$，一个时刻的线性观测已经违反反射正性。

</div>

<div data-mb-solution="time-reflected-square-norm-answer" data-mb-for="time-reflected-square-norm">

**1.5　平方观测的反射长度。** 令 $\lambda=e^{-\omega t}$。给定 $q$ 时，$\phi_t=\lambda q+\zeta_t^+$，残差中心化且方差为 $c(1-\lambda^2)$。所以

$$
JF(q)=\lambda^2q^2+c(1-\lambda^2)-c=\lambda^2(q^2-c).
$$

由 $\mathbb E[e^{u q}]=e^{cu^2/2}$ 取四阶导，得 $\mathbb E[q^4]=3c^2$，因此 $\mathbb E[(q^2-c)^2]=2c^2$。按 (1.6)，所求平方长度为 $2c^2e^{-4\omega t}$。

</div>

## 第二章

<div data-mb-solution="linear-observable-equivalence-answer" data-mb-for="linear-observable-equivalence">

**2.1　何时两个观测代表零态？** 条件平均是 $(f+E_tg)^{\mathsf T}q$。因此

$$
\|[\phi_0(f)+\phi_t(g)]\|^2
=\overline{(f+E_tg)}^{\,\mathsf T} C_0 (f+E_tg).
$$

因为 $C_0$ 正定，等价的零态条件为 $f=-E_tg$。

</div>

<div data-mb-solution="one-particle-semigroup-norm-answer" data-mb-for="one-particle-semigroup-norm">

**2.2　最慢的模态。** 以 (2.6) 将一粒子空间写成 $\mathbb C^d$，$P_s$ 的特征值为 $e^{-s\omega_j}$。令 $\omega_{\min}=\min_j\omega_j$、$\omega_{\max}=\max_j\omega_j$。对单位向量 $v$，在本征基中的平方像范数是 $\sum_j e^{-2s\omega_j}|v_j|^2$，至多为 $e^{-2s\omega_{\min}}$。当 $s>0$ 时，恰在 $v$ 属于最小频率本征空间时取等号。其范数为 $e^{-s\omega_{\min}}$。所有特征值都为正，所以逆存在，逆的最大特征值即其算子范数 $e^{s\omega_{\max}}$。

</div>

<div data-mb-solution="centered-quadratic-energy-answer" data-mb-for="centered-quadratic-energy">

**2.3　两个频率怎样加在一起。** 令 $\lambda_j=e^{-s\omega_j}$。由 (2.4)，

$$
P_s(q_jq_k)=\lambda_j\lambda_k q_j q_k
 +\delta_{jk}c_j(1-\lambda_j^2).
$$

再减去 $\delta_{jk}c_j$，得 $P_s B_{jk}=e^{-s(\omega_j+\omega_k)}B_{jk}$。若 $j\ne k$，两个坐标独立，故 $\|B_{jk}\|^2=c_jc_k$。若 $j=k$，由一维高斯的四阶矩，有 $\|B_{jj}\|^2=3c_j^2-2c_j^2+c_j^2=2c_j^2$。

</div>

<div data-mb-solution="reflection-null-space-not-ideal-answer" data-mb-for="reflection-null-space-not-ideal">

**2.4　一个零态的平方。** $R$ 正是条件分解的残差，故 $JR=0$、$[R]=0$。它独立于零时刻，且方差为 $c(1-e^{-2\omega t})$，$c=1/(2\omega)$，所以

$$
J(R^2)=c(1-e^{-2\omega t}),\qquad
[R^2]=c(1-e^{-2\omega t})[1]\ne0.
$$

若直接用观测乘法，选等价代表 $R$ 与选代表 $0$ 平方所得的类不同。因此这种乘法无法下降到商。零时间的乘法算子有独立的良定义理由，见第三章。

</div>

<div data-mb-solution="recover-frequency-matrix-answer" data-mb-for="recover-frequency-matrix">

**2.5　从两个协方差恢复频率。** 等时协方差 $C_0=C(0,0)$ 可逆。令 $B=C(s,0)C_0^{-1}$，由 (1.2) 及交换性得 $B=e^{-s\Omega}$，是特征值在 $(0,1)$ 的实对称矩阵。定义 $\log B$ 在 $B$ 的各本征空间乘对应特征值的实对数。于是

$$
\Omega=-s^{-1}\log B,\qquad
A=s^{-2}(\log B)^2.
$$

若实对称矩阵 $X$ 满足 $e^X=B$，则 $X$ 与 $B$ 交换。限制在 $B$ 的任一本征空间（特征值 $\beta$），再对 $X$ 正交对角化，每个特征值 $x$ 都满足 $e^x=\beta$，故都等于 $\log\beta$。所以 $X$ 在该空间只能是 $\log\beta$ 倍的恒等算子，给出唯一性。

</div>

## 第三章

<div data-mb-solution="two-mode-creation-and-annihilation-answer" data-mb-for="two-mode-creation-and-annihilation">

**3.1　先作用在第二模态，再作用在第一模态。** 因为第二模态初始占据数为零，$q_2^{\mathrm{op}}|1,0\rangle=\sqrt{c_2}|1,1\rangle$。再对第一模态作用，可产生一个或湮灭一个，故

$$
q_1^{\mathrm{op}}q_2^{\mathrm{op}}|1,0\rangle
=\sqrt{c_1c_2}\big(\sqrt2\,|2,1\rangle+|0,1\rangle\big).
$$

两个占据基向量的能量分别为 $2\omega_1+\omega_2$ 和 $\omega_2$。

</div>

<div data-mb-solution="fourth-wick-polynomial-on-vacuum-answer" data-mb-for="fourth-wick-polynomial-on-vacuum">

**3.2　隔离四粒子部分。** 在 $e^{ux}e^{-u^2/2}$ 中，$u^4$ 的系数为 $x^4/24-x^2/4+1/8$。故 $\mathrm{He}_4(x)=x^4-6x^2+3$，并有

$$
c^2\mathrm{He}_4(q/\sqrt c)=q^4-6cq^2+3c^2.
$$

由乘法对应，算子为 $Q^4-6cQ^2+3c^2I$。它作用在真空的像，经 $\mathcal U$ 送到 $c^2\mathrm{He}_4(q/\sqrt c)=c^2\sqrt{4!}\,h_4(q)$。因此像为 $c^2\sqrt{24}|4\rangle$，只有四粒子分量。

</div>

<div data-mb-solution="time-ordered-four-point-function-answer" data-mb-for="time-ordered-four-point-function">

**3.3　四个等距时刻的相关。** 从右向左，用 $Q$ 和 $e^{-sH}$ 作用，前四步为

$$
|\mathbf0\rangle
\xrightarrow{Q}\sqrt c\,|1\rangle
\xrightarrow{e^{-sH}}\sqrt c\,\lambda|1\rangle
\xrightarrow{Q}c\lambda(|0\rangle+\sqrt2\,|2\rangle)
\xrightarrow{e^{-sH}}c\lambda(|0\rangle+\sqrt2\,\lambda^2|2\rangle).
$$

接下来的 $Q$ 给出一粒子分量 $c^{3/2}\lambda(1+2\lambda^2)|1\rangle$ 和三粒子分量。再过一次 $e^{-sH}$，一粒子系数乘以 $\lambda$。最后 $\langle\mathbf0|Q=\sqrt c\,\langle1|$，只取一粒子分量，所求矩阵元为 $c^2(\lambda^2+2\lambda^4)$。

</div>

<div data-mb-solution="one-mode-real-time-commutator-answer" data-mb-for="one-mode-real-time-commutator">

**3.4　从欧氏衰减到实时间相位。** 作用在 $|n\rangle$ 上，先乘 $e^{-in\omega t}$；若接着湮灭一个量子，最后乘 $e^{i(n-1)\omega t}$，总相位为 $e^{-i\omega t}$。产生一个量子的相位则为 $e^{i\omega t}$。因此在 $\mathcal D$ 上，

$$
Q(t)=\sqrt c\big(e^{-i\omega t}a+e^{i\omega t}a^\dagger\big).
$$

用 $[a,a^\dagger]=I$，得

$$
[Q(t),Q(0)]=c(e^{-i\omega t}-e^{i\omega t})I
=-\frac{i}{\omega}\sin(\omega t)\,I .
$$

</div>

<div data-mb-solution="occupation-cutoff-commutator-answer" data-mb-for="occupation-cutoff-commutator">

**3.5　占据数截断的误差出现在哪一态？** 对 $0\le n<N$，两次操作均可像全空间中那样计算，$a_Na_N^\dagger$ 和 $a_N^\dagger a_N$ 分别乘 $n+1$ 和 $n$。在 $|N\rangle$ 上，提升后被投影丢弃，故前者为零；后者仍给 $N|N\rangle$，在 $N=0$ 时也给零。因此在截断空间上

$$
[a_N,a_N^\dagger]=I-(N+1)|N\rangle\langle N|.
$$

其迹为 $(N+1)-(N+1)=0$。误差集中于最高占据态，恰好抵消其余态对迹的贡献。

</div>
