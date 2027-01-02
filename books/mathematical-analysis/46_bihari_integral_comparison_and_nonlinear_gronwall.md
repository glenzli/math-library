# 第四十六章　Bihari 不等式与非线性积分比较

Gronwall 不等式为线性增长条件下的非负函数提供指数型上界。Bihari 不等式将这一方法推广至非线性积分不等式，借助增长函数倒数的积分建立显式比较界，并在初始值为零时给出恒零的充分条件。

## 46.1　非线性积分比较定理

设 $u:[0,T]\to[0,\infty)$ 连续，非负函数 $b\in L^1([0,T])$，$\omega:[0,\infty)\to[0,\infty)$ 连续、非减，并且 $\omega(s)>0$ 当 $s>0$。假定
$$
 u(t)\le a+\int_0^t b(s)\omega(u(s))\,ds,\qquad a\ge0.
 \tag{46.1}
$$
记 $B(t)=\int_0^t b(s)ds$。记号 $\int_{0+}dr/\omega(r)=\infty$ 表示某个（因而任意）正上限 $r_0$ 下的反常积分在零端发散，即 $\lim_{\varepsilon\downarrow0}\int_\varepsilon^{r_0} dr/\omega(r)=+\infty$。对 $a>0$ 定义严格递增的函数
$$
                  H_a(v)=\int_a^v\frac{dr}{\omega(r)}
                  \qquad(v\ge a).
$$

**定理 46.1（Bihari 积分比较定理）。** 若 $a>0$、$t\in[0,T]$ 且 $B(t)<H_a(\infty):=\lim_{v\to\infty}H_a(v)$，则
$$
                           u(t)\le H_a^{-1}(B(t)).
 \tag{46.2}
$$
若 $a=0$ 且 $\int_{0+}dr/\omega(r)=\infty$，则 $u$ 在全段上恒为零。

**证明。** 令 $v(t)$ 等于式（46.1）的右侧。它绝对连续、非减、$v(t)\ge u(t)$，从而 $v'(t)=b(t)\omega(u(t))\le b(t)\omega(v(t))$ 几乎处处成立。当 $a>0$ 时，$v(t)\ge a$ 且其在紧时间区间上有界，$H_a$ 在包含 $v([0,T])$ 的正区间上具有连续有界的导数 $1/\omega$。由第39章绝对连续复合的链式法则，得到
$$
 H_a(v(t))-H_a(a)
      =\int_0^t \frac{v'(s)}{\omega(v(s))}\,ds\le B(t).
$$
利用 $H_a$ 在 $[a,\infty)$ 上的连续严格单调性，其像为 $[0,H_a(\infty))$，故在所给条件下可反解并由 $u\le v$ 得第一条结论。如果 $B(t)\ge H_a(\infty)$，该证明不能提供有限的反函数上界，但并不意味着 $u$ 必然发散。

若 $a=0$，原不等式也以任何 $\varepsilon>0$ 替代初始项成立。假定某时刻 $u(t)\ge r>0$，则用上述积分比较（无需先反解）给 $H_\varepsilon(r)\le B(t)$ 对所有 $\varepsilon<r$ 成立。令 $\varepsilon\downarrow0$，左侧按假设趋于无穷而右侧有限，矛盾。所以 $u$ 恒为零。这一极限论证避免了在 $\omega(0)=0$ 处作除法。

## 46.2　线性、幂次与对数型比较界

若 $\omega(v)=\lambda v$，$\lambda>0$，则 $H_a(v)=\lambda^{-1}\log(v/a)$，得到 Gronwall 不等式的上界 $u(t)\le a e^{\lambda B(t)}$。当 $\omega(v)=v^\alpha$，$\alpha>0$ 且 $\alpha\ne1$，则
$$
 H_a(v)=\frac{v^{1-\alpha}-a^{1-\alpha}}{1-\alpha}.
$$
反解为 $[a^{1-\alpha}+(1-\alpha)B(t)]^{1/(1-\alpha)}$，其中 $0<\alpha<1$ 时适用于整个给定时间区间，$\alpha>1$ 时要求 $B(t)<a^{1-\alpha}/(\alpha-1)$。若 $0<\alpha<1$，所得显式上界在 $a\downarrow0$ 时仍可为正，这是因为 $\int_0^r s^{-\alpha}ds$ 有限。若 $\alpha>1$，零点的倒数积分发散，但 $\int_a^\infty s^{-\alpha}ds$ 有限，所以对正起点只在相应的 $B(t)$ 范围内给出有限上界。零点处倒数积分的发散性与无穷远处倒数积分的收敛性须分别判断。

对 $\omega(v)=v\log(e/v)$，在 $0<v\le1$ 使用该式，规定 $\omega(0)=0$，并在 $v\ge1$ 取常数 $1$。所得延拓连续且非减。当 $0<a\le1$ 且 $B(t)\le H_a(1)=\log\log(e/a)$ 时，
$$
 H_a(v)=\log\frac{\log(e/a)}{\log(e/v)},\qquad
 u(t)\le e^{\,1-e^{-B(t)}}a^{\,e^{-B(t)}} .
 \tag{46.3}
$$
这里 $0<a\le1$。固定 $B(t)$ 并令 $a\downarrow0$，右侧仍趋于零，但关于初始项的估计通常不是线性的。因此恒零条件与关于初始值的 Lipschitz 稳定性并非等价。

## 46.3　含累计误差项的比较

若初始项被一个有限值非负非减函数 $a(t)$ 代替，即
$$
                 u(t)\le a(t)+\int_0^t b(s)\omega(u(s))\,ds ,
$$
对固定终点 $\tau$，在 $[0,\tau]$ 上，用 $a(\tau)$ 统一替换各时刻的 $a(t)$，仍可按 $a(\tau)>0$ 或为零的相应条件使用定理 46.1。该估计仅使用终点处累计误差的上界。若已知累积项关于时间的变化规律，在线性情形可由积分因子得到时间加权的更精确估计。

## 习题

<div data-mb-exercise="ch46-ex01">

**习题 46.1（线性积分比较取等）。** 当 $\omega(s)=\lambda s$、$b(t)=2t$、$a>0$ 时，求式（46.2）的显式界。找一个使原积分不等式和这个界都取等的函数。

</div>

<div data-mb-exercise="ch46-ex02">

**习题 46.2（幂次型比较界）。** 令 $b(t)=1$、$a>0$，分别用 $\omega(s)=s^{1/2}$ 和 $\omega(s)=s^2$ 算反解界。指定各自的适用时间范围。若把初始项改成零，哪一个倒数积分判据保证 $u\equiv0$？

</div>

<div data-mb-exercise="ch46-ex03">

**习题 46.3（对数型倒数积分）。** 对小 $s>0$，令 $\omega_\gamma(s)=s(\log(e/s))^\gamma$，其中 $\gamma>0$。判定零点的倒数积分在哪些 $\gamma$ 上发散。再对 $\gamma=1$、$B(t)=\log2$、$0<a\le1/e$，用式（46.3）给出具体上界。

</div>

<div data-mb-exercise="ch46-ex04">

**习题 46.4（累计误差的积分因子估计）。** 若 $u(t)\le t^2+\int_0^t u(s)\,ds$，先用冻结初始项的方法给出一个上界，再把此式右边记为 $v(t)$，用线性积分因子给出更小的上界。比较二者。

</div>

<div data-mb-exercise="ch46-ex05">

**习题 46.5（零初始项的非零函数）。** 验证 $u(t)=t^2/4$ 在 $t\ge0$ 上满足式（46.1）的等号，参数取 $a=0$、$b=1$、$\omega(s)=\sqrt s$。为什么这不是定理 46.1 的反例？

</div>

[本章习题解答](SOLUTIONS.md#第四十六章)
