# 第四十四章　彩色分拆的局部极限：把几何占位复制成几层

给整数分拆的每个部件再放一个颜色，若颜色种类固定且同大小同色不分顺序，看起来只是把生成函数升到整数次方。这个次方却同时改变了三个量：总和的均值、一个格点的概率，以及 Euler 乘积里温度的幂。漏算任一个，最终分拆数的前因子就会错。这个模型在固定大小的部件上还有一项近乎反直觉的性质：虽然给定总和后各颜色与大小不能完全独立，但在合适的缩放下，任意有限组指定重数的联合极限确实重新分离。

## 44.1 固定颜色数的局部极限

令 $d\ge1$ 是固定整数，$p_d(n)$ 为有 $d$ 种颜色的分拆数；同大小而异色的部件算不同种类。生成函数是 $P(q)^d$，故在 $q=\mathrm e^{-t}$ 时，总和 $S_d$ 是 $d$ 个独立普通[几何占位模型](40_integer_partition_boltzmann_geometric_occupancies.md)的总和。于是

$$
 Z_d(t)=Z(t)^d,\qquad
 \mathbb E_t S_d=d\mu(t),\quad \operatorname{Var}_tS_d=d v(t),
 \quad \phi_{d,t}(u)=\phi_t(u)^d.
$$

其中 $\phi_t$ 是单一颜色总和的特征函数。上一章的 [Fourier 估计](43_partition_local_limit_and_hardy_ramanujan_asymptotic.md)可直接用在其 $d$ 次幂上：在 $u=z t^{3/2}$ 的中心区，去掉均值相位后极限为 $\exp(-dAz^2)$；小角度的高斯上界和其余区间的 $\exp(-c/t)$ 上界也仍有效。于是若整数 $m$ 满足 $(m-d\mu(t))t^{3/2}\to z_0$，同样的 Fourier 反演和支配收敛给

$$
 t^{-3/2}\Pr_t(S_d=m)\longrightarrow
       \frac{1}{2\sqrt{\pi dA}}\exp\!\left(-\frac{z_0^2}{4dA}\right),
 \qquad A=\pi^2/6.
$$

这里 $d$ 是固定的：先取幂再通过极限没有制造额外差错项，若 $d$ 随 $n$ 变化，则需重新核对中心区和尾界，不能直接套下文。

## 44.2 指数和前因子各受一次颜色数影响

**定理。** 对每个固定 $d$，

$$
 p_d(n)\sim
 \frac{(dA)^{(d+1)/4}}{2\sqrt\pi\,(2\pi)^{d/2}}\,
 n^{-(d+3)/4}\exp(2\sqrt{dAn}).
$$

**证明。** 取 $t=\sqrt{dA/n}$。由 $\mu(t)=A/t^2-1/(2t)+O(1)$，有 $(n-d\mu(t))t^{3/2}\to0$，故 $\Pr_t(S_d=n)\sim t^{3/2}/(2\sqrt{\pi dA})$。由 [Euler 乘积前因子](42_euler_partition_product_singular_trapezoid_prefactor.md)，

$$
 Z_d(t)\sim (t/(2\pi))^{d/2}\exp(dA/t).
$$

再利用 $p_d(n)=\Pr_t(S_d=n)Z_d(t)\exp(tn)$，得到前因子 $t^{(d+3)/2}/(2\sqrt{\pi dA}(2\pi)^{d/2})$，换回 $n$ 就是所述。这里方差只让格点概率改变 $d^{-1/2}$，而整个乘积的温度幂变了 $d/2$，二者不可互相替代。代入 $d=1$ 会还原普通分拆的 $1/(4\sqrt3\,n)$。

## 44.3 固定部件重数的联合指数极限

给有限个互不相同的「大小、颜色」对 $(j_\ell,c_\ell)$，令 $X_\ell$ 表示它的重数。对任意非负整数 $a_\ell$，在均匀的彩色 $n$ 分拆中，精确满足

$$
 \Pr(X_\ell\ge a_\ell\text{ 对所有 }\ell)
 =\frac{p_d(n-\sum_\ell j_\ell a_\ell)}{p_d(n)}
$$

（总扣减超过 $n$ 时概率为零）。这是删去指定数量的各色部件的双射，未作任何条件独立近似。若 $a_\ell=\lceil y_\ell/t\rceil$、$t=\sqrt{dA/n}$，固定 $y_\ell\ge0$，则总扣减 $s=O(\sqrt n)$，且 $t s\to\sum_\ell j_\ell y_\ell$。两阶渐近式的前因子之比趋一，而指数之差为

$$
 2\sqrt{dA}\,(\sqrt{n-s}-\sqrt n)=-t s+o(1).
$$

故联合生存概率趋于 $\prod_\ell\exp(-j_\ell y_\ell)$。对任意子集使用同一公式再做有限容斥，即可恢复联合分布函数。于是 $(tX_\ell)_\ell$ 依分布趋于互相独立、速率分别为 $j_\ell$ 的指数变量。注意这是定量缩放的结果：未缩放的重数本身通常会长大，不应直接拿有限参数的 Poisson 去近似它。

## 习题

<div data-mb-exercise="ch44-ex01">

专门取两种颜色，写出 $p_2(n)$ 的渐近式（含前因子），再核对 $d=1$ 时的常数。

</div>

<div data-mb-exercise="ch44-ex02">

对固定 $d\ge2$，把 $\log(p_d(n)/p(n))$ 展开到常数项，写出 $\log n$ 项的系数，而不只给 $\sqrt n$ 级别。

</div>

<div data-mb-exercise="ch44-ex03">

取两种颜色且 $a,b$ 为非负整数。写出至少有 $a$ 个红色一、$b$ 个蓝色二的概率；若分别取 $a=\lceil x/t\rceil$、$b=\lceil y/t\rceil$，求联合极限。

</div>

<div data-mb-exercise="ch44-ex04">

令 $m=n+\lfloor y t^{-3/2}\rfloor$，其中 $t=\sqrt{dA/n}$ 且 $y$ 固定。求同一温度下 $\Pr_t(S_d=m)/\Pr_t(S_d=n)$ 的极限。

</div>

<div data-mb-exercise="ch44-ex05">

为什么两份下界事件若都对同一颜色的同一大小提出要求，不能把两次删去的数量加起来？给出正确的概率公式，并比较这种情形的联合极限与不同颜色时的联合极限。

</div>
