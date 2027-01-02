# 第一百五十六章 带外力的扫掠过程、移动集合稳定性与显式追赶离散

上一章证明了无外力 Moreau 扫掠过程的适定性。本章考虑依赖时间和状态的外力。首先通过时变平移将给定外力的扫掠过程化为无外力问题，再应用外力稳定性估计与不动点定理处理状态依赖的情形。最后研究不同移动集合的稳定性及显式追赶投影法的误差，分别建立外力扰动与集合几何扰动的估计。

## 156.1 给定外力可以吸收进移动集合

沿用上一章的设定，即实 Hilbert 空间与 $L$-Lipschitz 的非空闭凸集合 $C(t)$。设 Bochner 可测且本质有界的外力 $g:[0,T]\to H$，$\|g(t)\|\le M$ 几乎处处。考虑

$$
u(t)\in C(t),\qquad g(t)-u'(t)\in N_{C(t)}(u(t)).
$$

令 $a(t)=\int_0^t g(s)ds$，引入平移集合 $D(t)=C(t)-a(t)$。平移保持集合的凸性与闭性，且

$$
d_H(D(t),D(s))\le d_H(C(t),C(s))+\|a(t)-a(s)\|
\le (L+M)|t-s|.
$$

由上一章的定理，移动集合 $D(t)$ 具有唯一无外力解 $z$，初值为 $z(0)=u_0$。取 $u=z+a$，则 $u\in C(t)$，且由平移不变性 $N_{D(t)}(z(t))=N_{C(t)}(u(t))$，故

$$
g(t)-u'(t)=-z'(t)\in N_{C(t)}(u(t)).
$$

反之，对任意受力解，减去 $a$ 即为无外力解。因而受力问题存在唯一解，并有 $\|u'\|\le L+2M$、$\|g-u'\|=\|z'\|\le L+M$ 的几乎处处估计，后一不等式给出法向作用力的上界。此构造无需假设 $g$ 关于时间连续。

若 $u,v$ 对应同一移动集合，分别受外力 $g,h$，由法锥的单调性得

$$
\tfrac12\frac d{dt}\|u-v\|^2
=\langle g-h,u-v\rangle-\langle(g-u')-(h-v'),u-v\rangle
\le\|g-h\|\,\|u-v\|.
$$

为避免在 $u=v$ 处除以零，对 $r_\varepsilon(t)=(\|u-v\|^2+\varepsilon^2)^{1/2}$ 求导，得到 $r_\varepsilon'\le\|g-h\|$。积分并令 $\varepsilon\downarrow0$，得稳定性估计

$$
\boxed{\|u(t)-v(t)\|\le\|u(0)-v(0)\|+\int_0^t\|g(s)-h(s)\|ds.}
$$

因此对于固定移动集合，解关于给定外力在 Bochner 积分范数下满足 Lipschitz 稳定性。

## 156.2 状态依赖的外力

设 $f:[0,T]\times H\to H$ 对每个固定 $x$ 在时间上 Bochner 可测，且存在 $M,\ell\ge0$ 使

$$
\|f(t,x)\|\le M,\qquad
\|f(t,x)-f(t,y)\|\le\ell\|x-y\|
$$

在同一满测度时间集合内，对 $t$ 及任意 $x,y$ 成立（亦可要求所有 $t$）。考虑

$$
f(t,u(t))-u'(t)\in N_{C(t)}(u(t)),\qquad u(0)=u_0\in C(0).
$$

**定理。** 此问题存在唯一 Lipschitz 解，且速度的范数不超过 $L+2M$、法向作用力的范数不超过 $L+M$ 几乎处处成立。对于同一方程的不同初值，

$$
\|u(t)-v(t)\|\le e^{\ell t}\|u(0)-v(0)\|.
$$

**证明。** 在连续函数空间 $C([0,\tau];H)$ 上，对任意 $w$ 将 $g_w(t)=f(t,w(t))$ 作为给定外力，定义 $\mathcal T w$ 为上一节对应的解。$g_w$ 强可测：由于连续 $w$ 可由时间上的简单函数一致近似，利用 $\ell$-Lipschitz 性，$f(t,w(t))$ 是在相应满测度集合上强可测函数的逐点极限；且其范数由 $M$ 控制。由第1节的稳定性，对任意 $w_1,w_2$，

$$
\|\mathcal T w_1-\mathcal T w_2\|_\infty
\le\ell\tau\|w_1-w_2\|_\infty .
$$

若 $\ell>0$ 取 $\ell\tau<1$，Banach 不动点定理保证存在唯一固定点；若 $\ell=0$ 任意 $\tau$ 均可。在有限个短时间子区间依次以已构造轨道的终点值为下一段初值，得到 $[0,T]$ 上的解。各子区间的速度具有统一上界，故连接后的轨道仍为 Lipschitz 连续。固定点的外力为 $f(t,u(t))$，因此第1节给出了速度与法向作用力的上界。对两个不同初值，应用第1节稳定性及外力的 Lipschitz 估计，再由积分 Gronwall 不等式得所述指数稳定性估计，特别地得到全时间区间上的唯一性。证毕。

## 156.3 不同移动集合的稳定性

设 $C(t),D(t)$ 均为非空闭凸的移动集合，关于 Hausdorff 距离的时间 Lipschitz 常数分别为 $L_C,L_D$，记 $\delta(t)=d_H(C(t),D(t))<\infty$。若相应状态为 $u(t)\in C(t),v(t)\in D(t)$，相应法向作用力 $n(t)\in N_{C(t)}u(t)$、$m(t)\in N_{D(t)}v(t)$，将另一集合中的状态投影至本集合，得到

$$
\langle n-m,u-v\rangle
\ge-\delta(t)(\|n\|+\|m\|).
$$

事实上，$\langle n,v-u\rangle\le\langle n,v-P_Cv\rangle\le\|n\|\delta$，同理 $\langle m,u-v\rangle\le\|m\|\delta$，将两式相加即可得到所述不等式。对不同集合的法锥，单调性内积未必非负，但其负部可由集合间距离控制。

特别地，无外力的两个解分别满足 $n=-u'$、$m=-v'$，范数上界为 $L_C,L_D$。于是

$$
\boxed{\|u(t)-v(t)\|^2\le\|u(0)-v(0)\|^2+2(L_C+L_D)\int_0^t\delta(s)ds.}
$$

由此得到移动集合几何扰动的一般平方根稳定性，无需在两集合边界间构造可微对应关系。

若两个解还分别具有状态依赖外力 $f(t,u)$ 和 $g(t,v)$，其中 $f,g$ 的范数上界为 $M_C,M_D$，$f$ 的空间 Lipschitz 常数为 $\ell$，且 $\|f(t,v(t))-g(t,v(t))\|\le\rho(t)$，假设 $\rho\in L^2(0,T)$。记 $E=\|u-v\|^2$、$V_C=L_C+M_C$、$V_D=L_D+M_D$。由上一节的法向作用力估计和 Young 不等式，

$$
\tfrac12 E'\le\ell E+\rho\sqrt E+\delta(V_C+V_D)
\le(\ell+\tfrac12)E+\tfrac12\rho^2+\delta(V_C+V_D).
$$

由 Gronwall 不等式得

$$
E(t)\le e^{(2\ell+1)t}
\left[E(0)+\int_0^t(\rho(s)^2+2\delta(s)(V_C+V_D))ds\right].
$$

上式中 $E$ 为平方距离；若仅扰动外力而保持移动集合不变，第1节的线性积分界通常给出更强的估计。

## 156.4 带外力的显式追赶投影

假设本节额外有时间 Lipschitz 界 $\|f(t,x)-f(s,x)\|\le B|t-s|$，并采用给定处处 Lipschitz 代表。取网格 $t_i$、步长 $h_i=t_{i+1}-t_i$、网格宽度 $h$，定义

$$
x_{i+1}=P_{C(t_{i+1})}(x_i+h_i f(t_i,x_i)),\qquad x_0=u_0 .
$$

记 $u_h$ 为分段线性插值，$\bar u_h(t)=x_{i+1}$、$\theta_h(t)=t_{i+1}$、$f_h(t)=f(t_i,x_i)$ 在 $(t_i,t_{i+1}]$。设 $V=L+M$。由投影非扩张性和 Hausdorff 距离条件得

$$
\|x_{i+1}-x_i\|\le h_iM+\operatorname{dist}(x_i,C(t_{i+1}))\le Vh_i .
$$

同时 $n_h=f_h-u_h'\in N_{C(\theta_h)}(\bar u_h)$，且

$$
\|n_h\|=h_i^{-1}\operatorname{dist}(x_i+h_i f(t_i,x_i),C(t_{i+1}))\le V .
$$

又有 $\|u_h-\bar u_h\|\le Vh$。设 $u$ 为第2节精确解，$n=f(t,u)-u'\in N_{C(t)}u$、$\|n\|\le V$。离散所用集合与精确集合间的 Hausdorff 距离至多 $Lh$。由第3节的投影比较估计得

$$
\begin{aligned}
\langle-n_h+n,u_h-u\rangle
&=\langle-n_h+n,\bar u_h-u\rangle
+\langle-n_h+n,u_h-\bar u_h\rangle\\
&\le 2VLh+2V^2h.
\end{aligned}
$$

另一方面，$\|f_h(t)-f(t,u(t))\|\le Bh+\ell Vh+\ell\|u_h(t)-u(t)\|$。令 $E_h=\|u_h-u\|^2$、$C_0=B+\ell V$，从而

$$
\tfrac12 E_h'\le\ell E_h+C_0h\sqrt{E_h}+2V(L+V)h
\le(\ell+\tfrac12)E_h+\tfrac12 C_0^2 h^2+2V(L+V)h .
$$

由初值差为零，应用 Gronwall 不等式得

$$
\sup_t E_h(t)\le e^{(2\ell+1)T}T[C_0^2h^2+4V(L+V)h].
$$

因此一般情况下线性插值以 $O(\sqrt h)$ 的统一范数误差趋向真实扫掠解。这里为保证显式使用 $f(t_i,x_i)$ 合法而加入时间 Lipschitz 性；第2节仅需 Bochner 可测性的存在定理并不因此变成必须时间连续的结论。若外力只有时间可测性，采用点值显式采样可能不一致，需要改用合适的时间平均并重新分析。

## 习题

<div data-mb-exercise="ch156-ex01">

证明给定有界 Bochner 外力的集合平移构造，推导平移后 Hausdorff 时间 Lipschitz 常数和法向作用力界。

</div>

<div data-mb-exercise="ch156-ex02">

对同一移动集合的两个给定外力解，使用正则化距离证明线性积分稳定性，再证明状态依赖外力下的短时间存在唯一性及初值稳定性。

</div>

<div data-mb-exercise="ch156-ex03">

证明不同移动集合的近似法锥单调性，并由此推导无外力时的平方距离稳定性上界。

</div>

<div data-mb-exercise="ch156-ex04">

对显式追赶投影证明节点位移与离散法向作用力的估计，说明为何两者可由同一常数 $V=L+M$ 控制。

</div>

<div data-mb-exercise="ch156-ex05">

在外力时间 Lipschitz 假设下比较显式追赶插值与真实解，推导平方距离微分不等式和相应的 $O(\sqrt h)$ 界。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十六章)
