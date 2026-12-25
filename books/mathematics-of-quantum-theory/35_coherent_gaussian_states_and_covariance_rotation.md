# 第三十五章　量子振子的波包可以转一圈回来，为什么宽度不总是圆形

上章证明，连续的一维谐振子在一组离散 Hermite 本征态上对角化。将许多本征态按合适的系数叠起来，可以组成一个移动的波包，甚至使它的平均位置和动量遵循普通经典振子的运动。不过波包的宽度和方向也会变化；同样的两种方差有时还包含位置与动量之间的协方差。下面用升降算子和严格的不确定性等式理解相干态、压缩态和它们的运动。

## 35.1　相干态是降算子的本征态

沿用第 34 章的量子谐振子记号。对任意 $z\in\mathbb C$，定义
$$
 \psi_z=e^{-|z|^2/2}\sum_{n=0}^\infty\frac{z^n}{\sqrt{n!}}\phi_n.
 \tag{35.1}
$$
由指数级数 $\sum |z|^{2n}/n!=e^{|z|^2}$，它是归一化态。更一般地，定义振子形式空间
$$
 \mathcal D=\left\{\psi=\sum_n c_n\phi_n:
             \sum_n(n+1)|c_n|^2<\infty\right\}.
$$
有限 Hermite 组合在这个加权范数下稠密。对这些组合，由 (34.2) 和 (34.3) 可得 $\|Q\psi\|^2+\|P\psi\|^2=\sum_n(2n+1)|c_n|^2$。取截断级数的极限，利用乘法算子 $Q$（定义域为 $q\psi\in L^2$）和弱导数算子 $P$（定义域为 $H^1(\mathbb R)$）各自的闭性，得到每个 $\mathcal D$ 中的向量都具有平方可积的位置、动量作用，且同一范数恒等式成立。Schwartz 态属于 $\mathcal D$，因为上章已经证明它们甚至在 $D(H)$ 中。由 (34.4) 对截断级数取极限，升降算子的逐项作用在 $\mathcal D$ 上合法。

**命题 35.1（相干态概率及时间演化）。** 对 $\psi_z$，
$$
 \begin{aligned}
 a\psi_z&=z\psi_z,\qquad
 \Pr_{\psi_z}(N=n)=e^{-|z|^2}|z|^{2n}/n!,\\
 \langle Q\rangle&=\sqrt2\,\operatorname{Re}z,\qquad
 \langle P\rangle=\sqrt2\,\operatorname{Im}z,\\
 e^{-iHt/\hbar}\psi_z&=e^{-i\omega t/2}\psi_{ze^{-i\omega t}} .
 \end{aligned}
 \tag{35.2}
$$

**证明。** (35.1) 的系数按阶乘衰减，故属于 $\mathcal D$（事实上属于能量算子的任意正整数次幂定义域）。逐项使用 $a\phi_n=\sqrt n\,\phi_{n-1}$ 后改索引，便得到 $a\psi_z=z\psi_z$。能级概率是正交基展开系数模平方，正是均值为 $|z|^2$ 的 Poisson 分布。用 $a=(Q+iP)/\sqrt2$ 对归一化态求期望得位置与动量均值。最后利用 (34.6)，每项相位 $e^{-i\omega(n+1/2)t}$ 拆成共同相位及 $z^n$ 的旋转相位，即得时间演化式。证毕。

反过来，$\mathcal D$ 中满足 $a\psi=z\psi$ 的非零向量，按 Hermite 系数比较满足 $c_{n+1}=z c_n/\sqrt{n+1}$，所以归一化后除整体相位外恰是 (35.1)。因此相干态不是随意挑选的一组波包，而是由一个明确的算子本征方程唯一确定。

## 35.2　全部位置与动量二次矩组成一个矩阵

取单位范数的态 $\psi$，要求 $q\psi\in L^2$、$\psi\in H^1(\mathbb R)$，其中包括 $\mathcal D$。定义 $q_0=\langle\psi,Q\psi\rangle$、$p_0=\langle\psi,P\psi\rangle$（皆为实数），中心化向量
$$
 v=(Q-q_0)\psi,\qquad w=(P-p_0)\psi .
$$
二次矩协方差矩阵定义为
$$
 \Gamma=
 \begin{pmatrix}
 V_Q&C\\ C&V_P
 \end{pmatrix}
 =\begin{pmatrix}
 \|v\|^2&\operatorname{Re}\langle v,w\rangle\\
 \operatorname{Re}\langle v,w\rangle&\|w\|^2
 \end{pmatrix}.
 \tag{35.3}
$$
这里直接用两个作用后的 $L^2$ 向量定义交叉项，不要求 $\psi$ 位于不必要的算子乘积 $QP$ 或 $PQ$ 的定义域。

**定理 35.2（Schrödinger 型不确定性等式及全部纯态等号情形）。** 对任意上述态，
$$
 \det\Gamma=V_QV_P-C^2\ge\frac14.
 \tag{35.4}
$$
等号成立，当且仅当 $\psi$ 除整体相位外具有归一化的高斯形式
$$
 \psi(q)=\frac{1}{(2\pi v_0)^{1/4}}
 \exp\left[-\frac{(q-q_0)^2}{4v_0}
       +ip_0(q-q_0)+\frac{i\kappa}{2}(q-q_0)^2\right],
 \qquad v_0>0,\quad \kappa\in\mathbb R.
 \tag{35.5}
$$
此时
$$
 V_Q=v_0,\qquad C=\kappa v_0,\qquad
 V_P=\frac1{4v_0}+\kappa^2 v_0.
 \tag{35.6}
$$

**证明。** 先证 $\operatorname{Im}\langle v,w\rangle=1/2$。中心化中的常数贡献均为实数，所以只需 $\operatorname{Im}\langle Q\psi,P\psi\rangle$。由 $P=-i\,d/dq$，该虚部等于 $-\operatorname{Re}\int q\bar\psi\psi'\,dq=-\frac12\int q(|\psi|^2)'\,dq$。为了在给定定义域下严格分部积分，取光滑截断 $\chi_R$，在 $|q|\le R$ 为 $1$，在 $|q|\ge2R$ 为零，且 $|q\chi_R'|\le C_0$。对 $q\chi_R$ 积分分部，得到
$$
 \int q\chi_R(|\psi|^2)'=-\int(\chi_R+q\chi_R')|\psi|^2 .
$$
左端由 $q\psi,\psi'\in L^2$ 及支配收敛趋于无截断积分；右端的额外导数项只支撑在远离原点的尾部，并由 $|\psi|^2\in L^1$ 知趋零，极限是 $-1$。所以虚部恰为 $1/2$。Cauchy–Schwarz 给
$$
 V_Q V_P=\|v\|^2\|w\|^2\ge|\langle v,w\rangle|^2=C^2+1/4.
$$
且 $V_Q>0$（否则 $\psi$ 几乎处处支撑于零测度单点，不能归一化）。

等号恰在 $w=\zeta v$ 成立，其中 $\zeta=\langle v,w\rangle/V_Q=C/V_Q+i/(2V_Q)$。设 $v_0=V_Q,\kappa=C/V_Q$，该等式成为弱的一阶微分方程
$$
 -i\psi'(q)-p_0\psi(q)=(\kappa+i/(2v_0))(q-q_0)\psi(q).
$$
在每个有限区间，$\psi$ 有绝对连续代表，乘上相应的光滑积分因子后导数几乎处处为零，故解只能是 (35.5) 乘一个常数。归一化确定该常数的模长。反过来对 (35.5) 直接求导，知中心化动量向量恰为 $(\kappa+i/(2v_0))v$，位置概率密度为均值 $q_0$、方差 $v_0$ 的正态分布，故得到 (35.6) 并满足等号。证毕。

标准 Heisenberg 乘积界为 $\sqrt{V_QV_P}\ge1/2$，只在 $C=0$ 且行列式取等时达到。带二次相位的高斯即使 $\det\Gamma=1/4$，其 $V_QV_P$ 也可能明显大于 $1/4$。因此只看位置与动量的各自宽度，会遗漏由二次相位引起的交叉协方差。

相干态由 $a\psi_z=z\psi_z$ 知 $(P-p_0)\psi_z=i(Q-q_0)\psi_z$，所以满足定理 35.2 的等号范围，且 $v_0=1/2,\kappa=0$。其协方差矩阵恰为 $I_2/2$；在相空间的对称二次矩意义上没有偏向任何一个坐标方向。

## 35.3　谐振子的演化让协方差矩阵整体旋转

记 $\theta=\omega t$，并令 $U(t)=e^{-iHt/\hbar}$。从升降关系 (34.4) 与各能级相位，有限 Hermite 组合上可直接核验
$$
 U(t)^*aU(t)=e^{-i\theta}a,\quad
 U(t)^*a^\dagger U(t)=e^{i\theta}a^\dagger.
$$
$\mathcal D$ 在 $U(t)$ 下保持，因为 Hermite 系数只改变相位；用有限截断及上述范数收敛证明，这两个关系对 $\mathcal D$ 仍成立。还原为位置、动量，
$$
 \begin{pmatrix}U(t)^*QU(t)\\ U(t)^*PU(t)\end{pmatrix}\psi
 =
 R_\theta\begin{pmatrix}Q\\P\end{pmatrix}\psi,
 \qquad
 R_\theta=\begin{pmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{pmatrix}.
 \tag{35.7}
$$

**定理 35.3（均值与协方差的精确旋转）。** 对归一化初态 $\psi\in\mathcal D$，演化态的均值向量与协方差矩阵分别为
$$
 \begin{pmatrix}\langle Q\rangle_t\\\langle P\rangle_t\end{pmatrix}
 =R_\theta\begin{pmatrix}\langle Q\rangle_0\\\langle P\rangle_0\end{pmatrix},
 \qquad
 \Gamma(t)=R_\theta\Gamma(0)R_\theta^{\mathsf T}.
 \tag{35.8}
$$
若初态为 (35.5) 的高斯，则任意时刻仍是定理 35.2 给出的高斯，并保持 $\det\Gamma=1/4$。协方差矩阵的两个本征值、迹及行列式都不随时间改变。

**证明。** 用 (35.7) 取内积即可得到均值旋转。对 (35.3)，演化态的中心化向量移回初态后，恰成为原来两中心化向量的实旋转组合，故它们的实 Gram 矩阵按 (35.8) 变换。$R_\theta$ 正交，保持矩阵谱。初始高斯属于 Schwartz 空间，因此在 $\mathcal D$。在任意时间行列式仍为 $1/4$，且演化态仍在 $\mathcal D$，由定理 35.2 的等号刻画可知它是同一形式族中的高斯。证毕。

对 $C=0$、$v_0\ne1/2$ 的初始最小不确定性高斯，$\Gamma(0)=\operatorname{diag}(v_0,1/(4v_0))$，两个本征值不相等。这种状态在一个方向上的方差小于 $1/2$，在另一方向上大于 $1/2$，称为压缩态的一种。它的均值仍按普通经典谐振子旋转，协方差的主轴也跟着旋转，而不是只把宽度压低且没有代价。若需要物理位置 $x$ 与物理动量 $p_x$ 的方差，应将 $Q,P$ 的方差分别乘 $\hbar/(m\omega)$ 和 $m\hbar\omega$，交叉项乘 $\hbar$；于是物理协方差行列式下界变为 $\hbar^2/4$。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　相干态的能量测量。** 利用 (35.2) 的 Poisson 分布求相干态的平均能量、能量方差和平均位置动量。若 $z=i$，初始平均位置与动量分别是什么，经过 $\omega t=\pi/2$ 后呢？

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　二次相位不改变位置概率，却改变动量。** 对 (35.5) 取 $v_0=1/2,\kappa=2,q_0=p_0=0$，求 $\Gamma$、$\det\Gamma$ 和 $V_QV_P$。判断哪一种不确定性等式成立。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　无交叉项的压缩态旋转一段时间。** 对初始 $\Gamma=\operatorname{diag}(1/4,1)$，求 $\omega t=\pi/4,\pi/2$ 时的完整协方差矩阵。核对两个时刻的行列式。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　固定均值时，哪种纯态有最低平均能量。** 在 $\mathcal D$ 中固定位置和动量均值 $q_0,p_0$，利用 (34.3) 的二次型及 (35.4) 证明平均能量至少为 $\hbar\omega(q_0^2+p_0^2+1)/2$。说明等号为何恰是相应均值的相干态（除相位）。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　态旋转与二次矩周期不同。** 对任意 $\mathcal D$ 初态，证明协方差矩阵在时间 $\pi/\omega$ 后已经恢复原值，而非零均值在此时一般变号。对于相干态证明全部时刻协方差都等于 $I_2/2$，但态向量的共同严格复原周期仍从 (34.6) 决定。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
