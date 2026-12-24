# 第四十六章　非线性积分比较：变化率越小，等到同样误差要多久

普通 Gronwall 不等式说明，若误差增长率至多与当前误差成正比，误差就只能指数增长。许多函数的局部变化却不是线性的：接近零时，平方根比线性函数大，而 $s\log(e/s)$ 只比线性函数多一个缓慢变化的因子。能否仍然控制误差，要看的是到达某个高度一共需积累多少「倒数变化率」，而不是只比较两个函数在零点的斜率。

## 46.1 把积分不等式换成能分离变量的函数

设 $u:[0,T]\to[0,\infty)$ 连续，$b\ge0$ 可积，$\omega:[0,\infty)\to[0,\infty)$ 连续、非减，并且 $\omega(s)>0$ 当 $s>0$。假定
$$
 u(t)\le a+\int_0^t b(s)\omega(u(s))\,ds,\qquad a\ge0.
 \tag{46.1}
$$
记 $B(t)=\int_0^t b(s)ds$。对 $a>0$ 定义严格递增的函数
$$
                  H_a(v)=\int_a^v\frac{dr}{\omega(r)}
                  \qquad(v\ge a).
$$

**定理 46.1（Bihari 型比较）。** 若 $a>0$、$B(t)<H_a(\infty)$，则
$$
                           u(t)\le H_a^{-1}(B(t)).
 \tag{46.2}
$$
若 $a=0$ 且 $\int_{0+}dr/\omega(r)=\infty$，则 $u$ 在全段上恒为零。

**证明。** 令 $v(t)$ 是式（46.1）右侧。它绝对连续、非减、$v(t)\ge u(t)$，从而 $v'(t)=b(t)\omega(u(t))\le b(t)\omega(v(t))$ 几乎处处成立。$a>0$ 时可除以 $\omega(v(t))$，再用绝对连续的链式法则，得到
$$
 H_a(v(t))-H_a(a)
      =\int_0^t \frac{v'(s)}{\omega(v(s))}\,ds\le B(t).
$$
反解 $v$ 即得第一条。如果 $B(t)\ge H_a(\infty)$，此证明没有给出有限的显式上界，而不表示 $u$ 一定发散。

若 $a=0$，原不等式也以任何 $\varepsilon>0$ 作为起点上界成立。假定某时刻 $u(t)\ge r>0$，则上述推导给 $H_\varepsilon(r)\le B(t)$ 对所有 $\varepsilon<r$ 成立。让 $\varepsilon$ 趋零，左侧按假设趋于无穷而右侧有限，矛盾。所以 $u$ 恒为零。整个论证没有在 $\omega(0)=0$ 时直接除以零。

## 46.2 线性、幂次与对数给出不同的界

若 $\omega(v)=\lambda v$，$\lambda>0$，则 $H_a(v)=\lambda^{-1}\log(v/a)$，恢复 Gronwall 界 $u(t)\le a e^{\lambda B(t)}$。当 $\omega(v)=v^\alpha$，$\alpha>0$ 且 $\alpha\ne1$，则
$$
 H_a(v)=\frac{v^{1-\alpha}-a^{1-\alpha}}{1-\alpha}.
$$
若 $0<\alpha<1$，反解出来的界随 $a\downarrow0$ 可保持为正；这不是计算误差，而是 $\int_0^r s^{-\alpha}ds$ 有限。若 $\alpha>1$，零点的倒数积分发散，但 $\int_a^\infty s^{-\alpha}ds$ 有限，所以对正起点只在相应时间预算内给出有限反解。零点与无穷远是两个不同的端点问题。

对 $\omega(v)=v\log(e/v)$，在 $0<v\le1$ 使用该式，规定 $\omega(0)=0$，并在 $v\ge1$ 取常数 $1$。这个延拓连续且非减。在反解仍落在 $[a,1]$ 时，
$$
 H_a(v)=\log\frac{\log(e/a)}{\log(e/v)},\qquad
 u(t)\le e^{\,1-e^{-B(t)}}a^{\,e^{-B(t)}} .
 \tag{46.3}
$$
这里 $0<a\le1$。固定 $B(t)$ 让 $a\downarrow0$，右侧仍趋零，不过正初值的依赖已不是线性。这解释了「零误差不会自己产生」与「正误差按常数倍放大」并非同一结论。

## 46.3 随时间加入的小误差

若初始项被一个非减函数 $a(t)$ 代替，即
$$
                 u(t)\le a(t)+\int_0^t b(s)\omega(u(s))\,ds ,
$$
在固定的终点 $\tau$ 之前，用 $a(\tau)$ 统一替换各时刻的 $a(t)$，仍可使用定理 46.1。这是只需要总误差预算的估计。若还知道注入误差随时间的分布，线性情形能够进一步按时间加权；靠近终点才注入的误差没有经过整个时间段的放大。

## 习题

<div data-mb-exercise="ch46-ex01">

**46.1** 当 $\omega(s)=\lambda s$、$b(t)=2t$、$a>0$ 时，求式（46.2）的显式界。找一个使原积分不等式和这个界都取等的函数。

</div>

<div data-mb-exercise="ch46-ex02">

**46.2** 令 $b(t)=1$、$a>0$，分别用 $\omega(s)=s^{1/2}$ 和 $\omega(s)=s^2$ 算反解界。指定各自的适用时间范围。若把初始项改成零，哪一个倒数积分判据保证 $u\equiv0$？

</div>

<div data-mb-exercise="ch46-ex03">

**46.3** 对小 $s>0$，令 $\omega_\gamma(s)=s(\log(e/s))^\gamma$，其中 $\gamma>0$。判定零点的倒数积分在哪些 $\gamma$ 上发散。再对 $\gamma=1$、$B(t)=\log2$、$0<a\le1/e$，用式（46.3）给出具体上界。

</div>

<div data-mb-exercise="ch46-ex04">

**46.4** 若 $u(t)\le t^2+\int_0^t u(s)\,ds$，先用冻结初始项的方法给出一个上界，再把此式右边记为 $v(t)$，用线性积分因子给出更小的上界。比较二者。

</div>

<div data-mb-exercise="ch46-ex05">

**46.5** 验证 $u(t)=t^2/4$ 在 $t\ge0$ 上满足式（46.1）的等号，参数取 $a=0$、$b=1$、$\omega(s)=\sqrt s$。为什么这不是定理 46.1 的反例？

</div>

[本章习题解答](SOLUTIONS.md#第四十六章)
