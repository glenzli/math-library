# 第一百五十六章 带外力的扫掠过程、移动集合稳定性与显式追赶离散

上一章已构造无外力的 Moreau 扫掠解。本章加入依赖时间与状态的外力，通过平移移动集合把给定外力问题化为无外力问题，再由压缩估计和 Picard 不动点处理状态依赖。最后建立不同移动集合的稳定性和带外力追赶投影的误差，区分外力扰动与集合几何扰动的尺度。

## 156.1 给定外力可以吸收进移动集合

沿用上一章实 Hilbert 空间和 $L$-Lipschitz 的非空闭凸集合 $C(t)$。给定 Bochner 可测且本质有界的外力 $g:[0,T]\to H$，$\|g(t)\|\le M$ 几乎处处，考虑

$$
u(t)\in C(t),\qquad g(t)-u'(t)\in N_{C(t)}(u(t)).
$$

令 $a(t)=\int_0^t g(s)ds$，并将集合平移为 $D(t)=C(t)-a(t)$。平移保凸性闭性，且

$$
d_H(D(t),D(s))\le d_H(C(t),C(s))+\|a(t)-a(s)\|
\le (L+M)|t-s|.
$$

上一章给移动集合 $D(t)$ 的唯一无外力解 $z$，初值 $z(0)=u_0$。取 $u=z+a$，则 $u\in C(t)$，且由平移不变性 $N_{D(t)}(z(t))=N_{C(t)}(u(t))$，所以

$$
g(t)-u'(t)=-z'(t)\in N_{C(t)}(u(t)).
$$

反向给定任何受力解，减去 $a$ 即为无外力解。因此它存在且唯一，并有 $\|u'\|\le L+2M$、$\|g-u'\|=\|z'\|\le L+M$ 的几乎处处界（后一个法向作用力界更重要）。这条构造不要求 $g$ 关于时间连续。

若 $u,v$ 具有同一移动集合，分别受外力 $g,h$，用法锥单调性得

$$
\tfrac12\frac d{dt}\|u-v\|^2
=\langle g-h,u-v\rangle-\langle(g-u')-(h-v'),u-v\rangle
\le\|g-h\|\,\|u-v\|.
$$

为不在 $u=v$ 处除零，对 $r_\varepsilon(t)=(\|u-v\|^2+\varepsilon^2)^{1/2}$ 求导，得到 $r_\varepsilon'\le\|g-h\|$。积分并令 $\varepsilon\downarrow0$，得到稳定性

$$
\boxed{\|u(t)-v(t)\|\le\|u(0)-v(0)\|+\int_0^t\|g(s)-h(s)\|ds.}
$$

因此给定外力导致的误差在线性积分尺度上连续，而不是上一章跨网格比较中的平方根尺度。

## 156.2 状态依赖的外力

设 $f:[0,T]\times H\to H$ 对每个固定 $x$ 在时间上 Bochner 可测，且存在 $M,\ell\ge0$ 使

$$
\|f(t,x)\|\le M,\qquad
\|f(t,x)-f(t,y)\|\le\ell\|x-y\|
$$

对几乎处处 $t$ 的所有 $x,y$ 成立（也可直接要求全部 $t$）。考虑

$$
f(t,u(t))-u'(t)\in N_{C(t)}(u(t)),\qquad u(0)=u_0\in C(0).
$$

**定理。** 此问题存在唯一 Lipschitz 解，且速度至多 $L+2M$、法向作用力至多 $L+M$ 几乎处处成立。对于同一问题的不同初值，

$$
\|u(t)-v(t)\|\le e^{\ell t}\|u(0)-v(0)\|.
$$

**证明。** 在连续函数空间 $C([0,\tau];H)$ 上，对任意 $w$ 先把 $g_w(t)=f(t,w(t))$ 看作给定外力，定义 $\mathcal T w$ 为上一节对应的解。$g_w$ 强可测：连续 $w$ 可由时间简单函数一致近似，利用 $\ell$-Lipschitz 性，$f(t,w(t))$ 是可测函数在满测度集合上的极限；同时它由 $M$ 控制。第1节稳定性给对任意 $w_1,w_2$，

$$
\|\mathcal T w_1-\mathcal T w_2\|_\infty
\le\ell\tau\|w_1-w_2\|_\infty .
$$

若 $\ell>0$ 选择 $\ell\tau<1$，Banach 不动点定理给唯一固定点；若 $\ell=0$ 任意 $\tau$ 均可。沿有限多个短时间区间依次以已有末端值为新初值重复构造，即得到 $[0,T]$ 上的解。各段速度界相同，拼接保持 Lipschitz。固定点的外力恰为 $f(t,u(t))$，因此第1节已给两个速度和作用力界。对两个不同初值，使用第1节稳定性与 Lipschitz 外力，再由积分 Gronwall 不等式得所述压缩型指数估计。这也核对了全时间区间上的唯一性。证毕。

## 156.3 不同移动集合的稳定性

现在设 $C(t),D(t)$ 都为非空闭凸的移动集合，Hausdorff 时间 Lipschitz 常数分别为 $L_C,L_D$，记 $\delta(t)=d_H(C(t),D(t))<\infty$。若各自状态为 $u(t)\in C(t),v(t)\in D(t)$，各自法向作用力 $n(t)\in N_{C(t)}u(t)$、$m(t)\in N_{D(t)}v(t)$，则比较对方位置的投影可得

$$
\langle n-m,u-v\rangle
\ge-\delta(t)(\|n\|+\|m\|).
$$

细节是 $\langle n,v-u\rangle\le\langle n,v-P_Cv\rangle\le\|n\|\delta$，同理 $\langle m,u-v\rangle\le\|m\|\delta$，两式改写相加即可。在不同集合时法锥单调性不再精确得到非负值，但误差有明确界。

例如无外力的两个解分别满足 $n=-u'$、$m=-v'$，范数上界为 $L_C,L_D$。于是

$$
\boxed{\|u(t)-v(t)\|^2\le\|u(0)-v(0)\|^2+2(L_C+L_D)\int_0^t\delta(s)ds.}
$$

这给移动集合几何扰动的一般平方根稳定性，不需要在不同集合的边界间建立可微对应关系。

若两个解还分别具有状态依赖外力 $f(t,u)$ 和 $g(t,v)$，其中 $f,g$ 的范数界为 $M_C,M_D$，$f$ 的空间 Lipschitz 常数为 $\ell$，且 $\|f(t,v(t))-g(t,v(t))\|\le\rho(t)$，假设 $\rho\in L^2(0,T)$。记 $E=\|u-v\|^2$、$V_C=L_C+M_C$、$V_D=L_D+M_D$。由上一节作用力界及 Young 不等式，

$$
\tfrac12 E'\le\ell E+\rho\sqrt E+\delta(V_C+V_D)
\le(\ell+\tfrac12)E+\tfrac12\rho^2+\delta(V_C+V_D).
$$

所以 Gronwall 给

$$
E(t)\le e^{(2\ell+1)t}
\left[E(0)+\int_0^t(\rho(s)^2+2\delta(s)(V_C+V_D))ds\right].
$$

这里 $E$ 为平方距离；若只扰动外力而集合完全相同，第1节的线性积分界往往更精确。

## 156.4 带外力的显式追赶投影

假设本节额外有时间 Lipschitz 界 $\|f(t,x)-f(s,x)\|\le B|t-s|$，并采用给定处处 Lipschitz 代表。取网格 $t_i$、步长 $h_i=t_{i+1}-t_i$、网格宽度 $h$，定义

$$
x_{i+1}=P_{C(t_{i+1})}(x_i+h_i f(t_i,x_i)),\qquad x_0=u_0 .
$$

令 $u_h$ 线性插值，$\bar u_h(t)=x_{i+1}$、$\theta_h(t)=t_{i+1}$、$f_h(t)=f(t_i,x_i)$ 在 $(t_i,t_{i+1}]$。设 $V=L+M$。投影非扩张性与 Hausdorff 条件给

$$
\|x_{i+1}-x_i\|\le h_iM+\operatorname{dist}(x_i,C(t_{i+1}))\le Vh_i .
$$

同时 $n_h=f_h-u_h'\in N_{C(\theta_h)}(\bar u_h)$，且

$$
\|n_h\|=h_i^{-1}\operatorname{dist}(x_i+h_i f(t_i,x_i),C(t_{i+1}))\le V .
$$

另外 $\|u_h-\bar u_h\|\le Vh$。设 $u$ 为第2节精确解，$n=f(t,u)-u'\in N_{C(t)}u$、$\|n\|\le V$。两步集合之间的 Hausdorff 距离至多 $Lh$。因此利用第3节的投影比较，

$$
\begin{aligned}
\langle-n_h+n,u_h-u\rangle
&=\langle-n_h+n,\bar u_h-u\rangle
+\langle-n_h+n,u_h-\bar u_h\rangle\\
&\le 2VLh+2V^2h.
\end{aligned}
$$

而 $\|f_h(t)-f(t,u(t))\|\le Bh+\ell Vh+\ell\|u_h(t)-u(t)\|$。令 $E_h=\|u_h-u\|^2$、$C_0=B+\ell V$，于是

$$
\tfrac12 E_h'\le\ell E_h+C_0h\sqrt{E_h}+2V(L+V)h
\le(\ell+\tfrac12)E_h+\tfrac12 C_0^2 h^2+2V(L+V)h .
$$

初值差为零，Gronwall 给

$$
\sup_t E_h(t)\le e^{(2\ell+1)T}T[C_0^2h^2+4V(L+V)h].
$$

因此一般情况下线性插值以 $O(\sqrt h)$ 的统一范数误差趋向真实扫掠解。这里为保证显式使用 $f(t_i,x_i)$ 合法而加入时间 Lipschitz 性；第2节仅需 Bochner 可测性的存在定理并不因此变成必须时间连续的结论。若外力只有时间可测性，采用点值显式采样可能不一致，需要改用合适的时间平均并重新分析。

## 习题

<div data-mb-exercise="ch156-ex01">

证明给定有界 Bochner 外力的集合平移构造，核对平移后 Hausdorff 时间 Lipschitz 常数和法向作用力界。

</div>

<div data-mb-exercise="ch156-ex02">

对同一移动集合的两个给定外力解，使用正则化距离证明线性积分稳定性，再给出状态依赖外力的短时不动点与初值稳定性。

</div>

<div data-mb-exercise="ch156-ex03">

证明不同移动集合的近似法锥单调性，并由此推导无外力时的平方距离稳定性上界。

</div>

<div data-mb-exercise="ch156-ex04">

对显式追赶投影验证节点位移与离散法向作用力界，尤其解释为何两者都可由 $V=L+M$ 控制。

</div>

<div data-mb-exercise="ch156-ex05">

在外力时间 Lipschitz 假设下比较显式追赶插值与真实解，逐项得出平方距离微分不等式和最终的 $O(\sqrt h)$ 界。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十六章)
