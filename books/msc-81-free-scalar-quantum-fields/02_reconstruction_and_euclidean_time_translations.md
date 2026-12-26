# 第二章　怎样从正时间观测得到状态和能量

一个正时间观测可以有真实的高斯涨落，却在时间反射的二次型中长度为零。若要把观测当作状态向量，零长度的观测就应代表零态。第一章的零时间条件平均告诉我们怎样识别这些观测，而且仍能把有相同条件平均的观测向未来平移，得到相同的结果。线性观测尤其简单，得到的状态空间维数恰等于保留的空间模态数，时间平移的衰减率则给出各模态的能量。

## 2.1　把反射平方长度为零的观测商掉

沿用[第一章](01_euclidean_covariance_and_reflection_positivity.md)的 $d,\Omega,C_0,\nu$，在 $L^2(\nu)$ 中用对第二个变量线性的复内积。令

$$
\mathcal N=\{F\in\mathcal P_+\mid\langle F,F\rangle_{\mathrm{ref}}=0\}.
$$

由式 (1.6)，$\mathcal N=\ker J$，因此是线性子空间。若 $F$ 换成同一等价类中的 $F+N$，$N\in\mathcal N$，则 $J(F+N)=JF$，所以

$$
\langle[F],[G]\rangle=\int\overline{JF(q)}\,JG(q)\,\mathrm d\nu(q)
\tag{2.1}
$$

是商空间 $\mathcal P_+/\mathcal N$ 上良定义的正定内积。记其 Hilbert 完备化为 $\mathcal H_{\mathrm{ref}}$。每个 $JF$ 都是多项式，且每个关于 $q$ 的多项式 $p(q)$ 都是时间零观测 $p(\phi_0)$ 的像。因此 $[F]\mapsto JF$ 等距延拓为从 $\mathcal H_{\mathrm{ref}}$ 到 $L^2(\nu)$ 中**多项式的闭包**的酉映射。下文通过这个映射直接使用多项式坐标。常数 $1$ 对应单位向量 $[1]$，称为真空。

商的作用可以直接看出来。对 $t>0$ 和实向量 $f$，

$$
J\big(\phi_t(f)-\phi_0(E_t f)\big)=0,\qquad E_t=e^{-t\Omega}.
\tag{2.2}
$$

因此对于重建态，只需保留这个观测对零时刻的线性部分。对原来的随机观测，余下的噪声仍有协方差 $C_0(I-E_t^2)$，当 $f\ne0$ 时它的普通方差严格为正。

## 2.2　平移之后为什么还能得到同一个态

对 $s\ge0$，令 $\tau_s$ 把 $F$ 中的所有时间 $t$ 改为 $t+s$。为使 $[F]\mapsto[\tau_sF]$ 良定义，需要证明 $\tau_s\mathcal N\subseteq\mathcal N$。为此先把 (2.2) 的条件分解移到任意时刻。

若 $u\le s$ 且 $t\ge0$，由 (1.2) 有

$$
\mathbb E[(\phi_{s+t}-E_t\phi_s)\phi_u^{\mathsf T}]
=C_0e^{-(s+t-u)\Omega}-E_tC_0e^{-(s-u)\Omega}=0 .
\tag{2.3}
$$

对任意有限组未来时刻和过去时刻，残差族与过去观测族联合高斯。由协方差为零，两族独立，且按平稳性残差律与第一章在零时刻所取的律相同。因此给定包含 $\phi_s$ 的有限组过去观测后，$F$ 的平移版 $\tau_sF$ 的条件平均是 $(JF)(\phi_s)$。这就是这里所需的时间 Markov 性质。

记 $\eta_s$ 为独立于 $q$ 的中心高斯向量，协方差为

$$
D_s=C_0(I-E_s^2).
$$

$s=0$ 时 $\eta_0=0$。定义对多项式的算子 $P_s$，

$$
(P_s p)(q)=\mathbb E_{\eta_s}\big[p(E_s q+\eta_s)\big].
\tag{2.4}
$$

因为 $\phi_s$ 在给定 $\phi_0=q$ 时正好有 $E_s q+\eta_s$ 的分布，先以上面的过去观测求条件平均，再以 $\phi_0$ 求条件平均，可得

$$
J(\tau_s F)=P_s(JF).
\tag{2.5}
$$

所以零长度的类在平移后仍为零，$\tau_s$ 确实下降到商空间。

**定理 2.1（欧氏时间的收缩半群）。** (2.4) 在 $\mathcal H_{\mathrm{ref}}$ 上延拓为强连续的自伴收缩半群 $(P_s)_{s\ge0}$。每个 $P_s$ 为正算子，即 $\langle p,P_s p\rangle\ge0$。它保持真空，并按 (2.5) 实现正欧氏时间平移。

**证明。** 首先，若 $Q\sim\nu$ 且与 $\eta_s$ 独立，则 $Q_s=E_s Q+\eta_s$ 是中心高斯，其协方差为 $E_s C_0 E_s+D_s=C_0$，故 $Q_s\sim\nu$。由条件期望的平方模估计，

$$
\int |P_s p|^2\,\mathrm d\nu\le
\mathbb E[|p(Q_s)|^2]=\int |p|^2\,\mathrm d\nu .
$$

故 $P_s$ 延拓为收缩。其次，$(Q,Q_s)$ 的两个边缘协方差相同，交叉协方差 $C_0E_s$ 对称，所以交换两项不改变联合高斯律。于是

$$
\langle p,P_s b\rangle=\mathbb E[\overline{p(Q)}b(Q_s)]
=\mathbb E[\overline{p(Q_s)}b(Q)]
=\langle P_s p,b\rangle .
$$

这对多项式成立，延拓后给出自伴性。

两次使用 (2.4) 时，均值变为 $E_tE_s q=E_{s+t}q$，噪声可取为 $E_t\eta_s+\eta_t$，其中两次使用的高斯向量独立。其协方差为

$$
E_tD_s E_t+D_t=C_0(I-E_{s+t}^2)=D_{s+t}.
$$

由此得 $P_sP_t=P_{s+t}$，且 $P_0=I$。特别地，$\langle p,P_s p\rangle=\|P_{s/2}p\|^2$。由 (2.4) 可见 $P_s1=1$。

最后，在每个固定多项式上，(2.4) 的系数由 $E_s$ 的条目及有限阶高斯矩连续地决定。高斯矩可由 $\exp(u^{\mathsf T}D_su/2)$ 的有限阶系数给出，因此随 $D_s$ 连续，包含 $D_0=0$ 时的值。在有限维的有界次数多项式空间中，系数收敛给出 $L^2(\nu)$ 收敛，所以 $P_s p\to p$ 当 $s\downarrow0$。用多项式的稠密性和统一的收缩界将结论推广到 $\mathcal H_{\mathrm{ref}}$，再用半群性质得到每个 $s\ge0$ 处的强连续性。$\square$

## 2.3　从线性观测读出一粒子能量

令 $\mathcal H_1$ 为 $\mathcal H_{\mathrm{ref}}$ 中由 $[\phi_t(f)]$ 张成的闭子空间，$t\ge0$、$f\in\mathbb C^d$。由 (2.2)，每个线性类可由零时刻的线性式表示。令 $v_f=C_0^{1/2}f$，则

$$
[\phi_t(f)]\longmapsto E_t v_f\in\mathbb C^d
\tag{2.6}
$$

是酉同构。事实上，(1.5) 给出这些生成向量的 Gram 矩阵正是右侧向量的 Gram 矩阵。故该映射线性且等距，时间零的 $f$ 可遍历整个 $\mathbb C^d$，所以它满射。

由 (2.5) 或直接由时间平移，在此同构下

$$
P_s|_{\mathcal H_1}=e^{-s\Omega}.
$$

因此一粒子能量算子为 $\Omega$。这是在有限维空间中对半群在 $s=0$ 的导数取负号，所得本征值 $\omega_j$ 对应衰减率。由于每个 $\omega_j>0$，这与真空向量始终不随 $s$ 变化相区别。

例如取 $\Omega=\operatorname{diag}(1,3)$，$f=(1,1)^{\mathsf T}$，则

$$
\|[\phi_t(f)]\|^2=\frac12e^{-2t}+\frac16 e^{-6t}.
$$

平方长度随时间由两个速率分量叠加，较慢的频率 $1$ 决定大时间的主导项。把线性观测换成二次或更高的多项式后，同一个半群还会出现频率之和。[下一章](03_boson_fock_space_and_field_operators.md) 将给出这些高次部分的正交基，并把增加或减少一个粒子的操作写成算子。

## 习题

<div data-mb-exercise="linear-observable-equivalence">

**2.1　何时两个观测代表零态？** 设 $t>0$，$f,g\in\mathbb C^d$。求 $[\phi_0(f)+\phi_t(g)]$ 的平方范数，并写出它为零的充要条件。

</div>

<div data-mb-exercise="one-particle-semigroup-norm">

**2.2　最慢的模态。** 求 $P_s|_{\mathcal H_1}$ 的算子范数。若 $s>0$，说明在哪些单位向量上取到这个范数。再求它在 $\mathcal H_1$ 中的逆的算子范数。

</div>

<div data-mb-exercise="centered-quadratic-energy">

**2.3　两个频率怎样加在一起。** 在 $\Omega$ 的正交本征基中，写 $q_j$ 为第 $j$ 个坐标，$c_j=1/(2\omega_j)$。对 $B_{jk}(q)=q_jq_k-\delta_{jk}c_j$，求 $P_sB_{jk}$，并分别在 $j\ne k$ 和 $j=k$ 时求 $B_{jk}$ 的平方范数。

</div>

<div data-mb-exercise="reflection-null-space-not-ideal">

**2.4　一个零态的平方。** 在单模态取 $R=\phi_t-e^{-\omega t}\phi_0$，$t>0$。先求 $[R]$，再求 $[R^2]$。由此判断能否直接用观测的乘法定义商上任意两个状态的乘法。

</div>

<div data-mb-exercise="recover-frequency-matrix">

**2.5　从两个协方差恢复频率。** 已知 $C(0,0)$ 和 $C(s,0)$，其中 $s>0$ 固定。由这两个矩阵消去共同的方差因子，求 $A$，并说明所需的实对称矩阵对数为何唯一。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
