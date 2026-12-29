# #h-2f7a5dc34297e0ef Cantor 质量分布与维数

命题 #h-99200e68b62112ac（质量分布法，直线情形）：设 $E\subset\mathbb R$ 是 Borel 集，$\nu$ 是 $\mathbb R$ 上的 Borel 概率测度，且 $\nu(E)=1$。设 $t>0$、$A>0$、$r_0>0$。若每个长度 $r\le r_0$ 的闭有界区间 $J$ 都满足 $\nu(J)\le A r^t$，其中包括 $r=0$ 的单点区间，则
$$
\mathcal H^t(E)\ge A^{-1},\qquad \dim_H E\ge t.
$$

**证明。** 固定 $0<\delta\le r_0$。取第一章覆盖定义中的任意一个覆盖 $E\subset\bigcup_i U_i$，其中 $\operatorname{diam}U_i\le\delta$，并去掉空集。每个 $U_i$ 非空且有界，故可取
$$
J_i=[\inf U_i,\sup U_i].
$$
$U_i$ 内任意两点的距离不超过 $\sup U_i-\inf U_i$，而从 $U_i$ 中分别取逼近上、下确界的点，距离可以任意接近这个差。因此 $J_i$ 的长度正是 $\operatorname{diam}U_i$，这个结论也适用于单点。现在 $J_i$ 是 Borel 集，且仍然盖住 $E$。由单调性、可数次可加性和区间假设，
$$
1=\nu(E)\le \nu\Bigl(\bigcup_i J_i\Bigr)
   \le \sum_i\nu(J_i)
   \le A\sum_i(\operatorname{diam}U_i)^t.
$$
这对所有这样的覆盖都成立。取下确界得 $\mathcal H^t_\delta(E)\ge A^{-1}$，再令 $\delta\downarrow0$ 得测度下界。

为得到维数下界，回顾第一章的尺度比较：若 $0<v<t$，则对所有 $0\le d\le\delta$，有 $d^t\le\delta^{t-v}d^v$。将它用于同一个覆盖，就知道 $\mathcal H^v(E)=0$ 会推出 $\mathcal H^t(E)=0$：前者为零时，每个尺度的 $v$ 次幂费用下确界都为零，从而同尺度的 $t$ 次幂费用下确界也为零。这里 $\mathcal H^t(E)>0$，所以没有小于 $t$ 的正指数能使测度为零，故 $\dim_H E\ge t$。

定理 #h-79feb3a07273ec5c（三分 Cantor 集的维数）：设 $C$ 如定义 2.1，$s=\log 2/\log 3$。在本章按直径幂计费的约定下，
$$
\frac12\le\mathcal H^s(C)\le 1,\qquad
\dim_H C=\frac{\log 2}{\log 3}.
$$

**证明。** 由命题 2.2，$C$ 紧，因而是 Borel 集。命题 2.4 构造的概率测度满足 $\mu(C)=1$。命题 2.6 给出质量分布法所需的区间界，可在命题 2.8 中取 $t=s$、$A=2$、$r_0=1$，得到 $\mathcal H^s(C)\ge 1/2$ 和 $\dim_H C\ge s$。命题 2.3 给出相反方向的上界。
