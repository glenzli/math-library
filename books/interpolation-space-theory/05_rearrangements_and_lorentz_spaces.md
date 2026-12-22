# 第五章　递减重排与 Lorentz 空间

第一章把有限个坐标按绝对值从大到小排列，然后算出 $(\ell^1,\ell^\infty)$ 的最低拆分费用。若换成一整个区域上的函数，“最大的前 $t$ 个”要改成“最大的那 $t$ 份测度”。但区域里可能有不能再分的原子，无法真的从最大的一块里切出指定大小。这时有用的不是挑一个子集，而是保留每个高度以上究竟有多少质量，再用同一个高度截断函数。

## 5.1 用高度重建下降曲线

以下 $(X,\mathcal A,\mu)$ 是 $\sigma$-有限的测度空间，函数在几乎处处相等的意义下看待，取实或复值且几乎处处有限。两端 $L^1(\mu),L^\infty(\mu)$ 的范数沿用定义 3.5。它们相容：取有限测度的递增集合 $E_m$ 穷尽 $X$，在所有这样的可测函数空间上使用距离
$$
d(f,g)=\sum_{m\ge1}\frac{2^{-m}}{1+\mu(E_m)}
 \int_{E_m}\min(1,|f-g|)\,d\mu .
$$
它区分几乎处处相等的等价类，三角不等式来自 $\min(1,a+b)\le\min(1,a)+\min(1,b)$。对每个 $E_m$，积分趋零与在该集合上依测度收敛等价：一向由积分控制超过给定阈值的测度，另一向将积分在阈值两侧分开估计。再利用级数尾部的 $2^{-m}$ 上界，$d$ 收敛等价于在每个 $E_m$ 上依测度收敛。加法在这种收敛下连续；若 $c_n\to c$，则 $c_n(f_n-f)$ 依测度趋零（系数有界），$(c_n-c)f$ 几乎处处趋零并在每个有限测度的 $E_m$ 内依测度趋零，故数乘亦连续。两端嵌入连续，因为 $d(f,0)$ 分别不超过 $\|f\|_1$ 和 $\|f\|_\infty$。因此这里使用的 $K$ 泛函确为定义 2.1 的一个实例。

**定义 5.1（分布函数与递减重排）。** 对任一可测函数 $f$，其高度分布为 $d_f(\lambda)=\mu\{|f|>\lambda\}$，$\lambda\ge0$，允许取 $+\infty$。递减重排 $f^*:(0,\infty)\to[0,+\infty]$ 定义为
$$
f^*(s)=\inf\{\lambda\ge0:d_f(\lambda)\le s\},
$$
其中空集的下确界取 $+\infty$。若 $f$ 几乎处处为零，则 $f^*$ 恒为零；若 $\mu(X)<\infty$，在 $s\ge\mu(X)$ 处也为零。因为 $s$ 越大，右端取下确界的集合越大，$f^*$ 单调不增，因而可测。

**引理 5.2（两种次序下的层积分）。** 对每个 $s>0$ 和 $\lambda\ge0$，有 $f^*(s)>\lambda$ 当且仅当 $s<d_f(\lambda)$。因此对每个 $t>0$，
$$
\int_0^t f^*(s)\,ds=\int_0^\infty\min\{t,d_f(\lambda)\}\,d\lambda ,
\tag{5.1}
$$
两边可同时为无穷。若 $p>0$，则 $\int_0^\infty f^*(s)^p\,ds=\int_X |f|^p\,d\mu$，也允许无穷。

**证明。** $d_f$ 在右侧连续（取扩展实数极限）：当 $\lambda_k\downarrow\lambda$ 时，$\{|f|>\lambda_k\}$ 递增到 $\{|f|>\lambda\}$。若 $d_f(\lambda)\le s$，定义立即给 $f^*(s)\le\lambda$。若 $d_f(\lambda)>s$，右连续保证存在 $\delta>0$ 使 $d_f(\lambda+\delta)>s$；单调性排除所有不大于 $\lambda+\delta$ 的候选值，故 $f^*(s)>\lambda$。这样在长度轴上，$\{s>0:f^*(s)>\lambda\}$ 正是区间 $(0,d_f(\lambda))$。

对非负量 $v$，$v=\int_0^\infty\mathbf1_{\{\lambda<v\}}\,d\lambda$；同样 $v^p=\int_0^\infty p\lambda^{p-1}\mathbf1_{\{\lambda<v\}}\,d\lambda$。将前一式用于 $f^*$ 并在 $0<s<t$ 上积分，Tonelli 定理和刚得到的区间长度给出式（5.1）。将后一式分别用于 $f^*$ 和 $|f|$，两边的高度分布都等于 $d_f$，所以幂积分相同。

## 5.2 不用切原子也能达到最低费用

**定理 5.3（$(L^1,L^\infty)$ 的精确 $K$ 公式）。** 对任意 $f$ 和 $t>0$，$f\in L^1(\mu)+L^\infty(\mu)$ 当且仅当 $\int_0^t f^*(s)\,ds<\infty$。在此情形，
$$
K(t,f;L^1,L^\infty)=\int_0^t f^*(s)\,ds .
\tag{5.2}
$$
令 $c=f^*(t)$，令 $\operatorname{sgn} f=f/|f|$ 在 $f\ne0$ 时成立、在 $f=0$ 时取零。一个达到最低费用的拆分为
$$
v=(\operatorname{sgn} f)\min(|f|,c),\qquad u=f-v,\qquad f=u+v .
$$

**证明。** 对任意合法拆分 $f=u+v$，令 $b=\|v\|_\infty$。几乎处处有 $(|f|-b)_+\le|u|$，其中 $z_+=\max(z,0)$。另由层积分公式，
$$
\int_X(|f|-b)_+\,d\mu=\int_b^\infty d_f(\lambda)\,d\lambda .
$$
将式（5.1）的右端在 $b$ 处分开，低的一段用 $t$ 估计，高的一段用 $d_f$ 估计，得到
$$
\int_0^t f^*(s)\,ds\le tb+\int_b^\infty d_f(\lambda)\,d\lambda
\le t\|v\|_\infty+\|u\|_1 .
$$
这既证明了必要性，也给出了任何拆分的下界。

反过来设重排积分有限。若 $c=f^*(t)$ 为无穷，则引理 5.2 给出每个有限 $\lambda\ge0$ 都有 $d_f(\lambda)>t$，式（5.1）的右端便为无穷；故 $c$ 有限。对 $\lambda<c$ 有 $d_f(\lambda)>t$，对 $\lambda>c$ 有 $d_f(\lambda)\le t$。因此式（5.1）恰好等于
$$
tc+\int_c^\infty d_f(\lambda)\,d\lambda .
$$
按定理所给的截断构造，$\|v\|_\infty\le c$，且 $\|u\|_1=\int_c^\infty d_f(\lambda)\,d\lambda<\infty$。所以这是合法拆分，其费用不超过重排积分。和已证下界合并，公式和最优性同时得到。若 $c=0$，这给出 $v=0$，无需另加约定。

例如，一个测度为 $2$ 的原子上 $f=3$，别处为零。取 $t=1$，重排积分是 $3$，由把全部 $f$ 交给 $L^\infty$ 一端达到。若改成在测度不超过 $1$ 的集合上积分 $|f|$ 并取上确界，则只能得到零。原子阻挡的是那种选集公式，不是式（5.2）。

## 5.3 平均重排给出 Banach 范数

**定义 5.4（Lorentz 空间）。** 设 $1<p<\infty$、$1\le q\le\infty$。对可测函数 $f$ 记
$$
f^{**}(t)=\frac1t\int_0^t f^*(s)\,ds,\qquad
R_{p,q}(f)=\bigl\|t^{1/p}f^*(t)\bigr\|_{L^q((0,\infty),dt/t)} .
$$
$L^{p,q}(\mu)$ 为满足 $R_{p,q}(f)<\infty$ 的等价类，$q=\infty$ 时取本性上确界。$R_{p,q}$ 是用来识别成员的重排量，这里不直接将它当成 Banach 范数。

**定理 5.5（实插值与 Lorentz 空间）。** 设 $1<p<\infty$、$1\le q\le\infty$，$\theta=1-1/p$，$p'=p/(p-1)$。则
$$
(L^1(\mu),L^\infty(\mu))_{\theta,q}=L^{p,q}(\mu)
$$
作为函数集合相等。在此集合上，定义 2.3 的插值范数满足
$$
R_{p,q}(f)\le \|f\|_{(L^1,L^\infty)_{\theta,q}}
=\bigl\|t^{1/p}f^{**}(t)\bigr\|_{L^q(dt/t)}
\le p'R_{p,q}(f).
\tag{5.3}
$$
特别地，$L^{p,p}(\mu)=L^p(\mu)$，且 $R_{p,p}(f)=\|f\|_p$。

**证明。** 因为 $f^*$ 不增，所以 $f^*(t)\le f^{**}(t)$。为估计平均不超过原重排量多少，写 $g(t)=t^{1/p}f^*(t)$，并作换元 $s=tu$，得到
$$
t^{1/p}f^{**}(t)=\int_0^1 u^{-1/p}g(tu)\,du .
$$
权重 $u^{-1/p}$ 的积分为 $p'$。 取 $1\le q<\infty$，用概率权重 $(p')^{-1}u^{-1/p}\,du$ 的 Jensen 不等式，再用 Tonelli 和 $dt/t$ 在缩放下不变，得到
$$
\begin{aligned}
\int_0^\infty [t^{1/p}f^{**}(t)]^q\,\frac{dt}{t}
&\le(p')^{q-1}\int_0^1 u^{-1/p}\int_0^\infty g(tu)^q\,\frac{dt}{t}\,du\\
&=(p')^q\int_0^\infty g(t)^q\,\frac{dt}{t}.
\end{aligned}
$$
若被积函数有无穷值，可先把 Jensen 不等式中的非负函数截到有限高度，再用单调收敛。若 $q=\infty$ 且 $g$ 的本性上界为 $R<\infty$，在每个固定的 $t>0$ 下都有 $g(tu)\le R$ 对几乎所有 $u\in(0,1)$ 成立，从而 $t^{1/p}f^{**}(t)\le p'R$；$R=\infty$ 的估计不含进一步限制。

若 $R_{p,q}(f)$ 有限，以上估计保证对至少一个 $t>0$ 有 $\int_0^t f^*(s)\,ds<\infty$，于是定理 5.3 把 $f$ 放进和空间。式（5.2）给出 $t^{-\theta}K(t,f)=t^{1/p}f^{**}(t)$。这个函数对 $t>0$ 连续，所以 $q=\infty$ 时它的上确界和本性上确界相等。由已证的上界得到插值范数有限。反之，插值范数有限时，和空间中的式（5.2）和 $f^*\le f^{**}$ 给出 $R_{p,q}(f)<\infty$，并完成式（5.3）的验证。命题 4.1 给出插值范数的完备性。

最后，当 $q=p$ 时，$R_{p,p}(f)^p=\int_0^\infty f^*(t)^p\,dt=\int_X|f|^p\,d\mu$，最后一步正是引理 5.2。

**例题 5.6（同一个幂奇点，对不同 $q$ 有不同结果）。** 在带 Lebesgue 测度的 $(0,\infty)$ 上，固定 $1<p<\infty$，取 $f(s)=s^{-1/p}$ 当 $0<s<1$，其余处为零。判断 $f$ 属于哪些 $L^{p,q}$，并求相应的有限插值范数。

**解。** 对 $\lambda<1$（$\lambda\ge0$），有 $d_f(\lambda)=1$；对 $\lambda\ge1$，有 $d_f(\lambda)=\lambda^{-p}$。由定义 5.1，$f^*(t)=t^{-1/p}$ 当 $t<1$，在 $t\ge1$ 时为零。因此 $t^{1/p}f^*(t)$ 在 $(0,1)$ 上恒为 $1$。由于这段 $dt/t$ 测度为无穷，$f$ 不属于任何有限 $q$ 的 $L^{p,q}$；而 $R_{p,\infty}(f)=1$。又由式（5.2），
$$
K(t,f)=p'\min(t,1)^{1-1/p}.
$$
故 $t^{-\theta}K(t,f)=p'$ 当 $0<t\le1$，当 $t>1$ 时为 $p't^{-\theta}$，从而插值上确界范数为 $p'$。式（5.3）的上界在这个 $q=\infty$ 的例子中取等。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　在由两个原子组成的空间中，第一原子的测度为 $2$，函数值为 $3$；第二原子的测度为 $1$，函数值为 $-1$。写出 $f^*$ 与 $K(t,f)$ 的所有分段，并给出 $t=5/2$ 时定理 5.3 的最优拆分。比较 $K(1,f)$ 与在测度至多为 $1$ 的集合上积分 $|f|$ 所得的最大值。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　设 $f=a\mathbf1_E$，其中 $a$ 是标量且 $\mu(E)=m\in(0,\infty)$。对 $1<p<\infty$、$1\le q\le\infty$，分别求 $R_{p,q}(f)$ 和精确插值范数 $\|f\|_{(L^1,L^\infty)_{1-1/p,q}}$。说明 $a=0$ 如何包含在公式中。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　对 $1<p<\infty$，证明
$$
R_{p,\infty}(f)=\sup_{\lambda>0}\lambda\,d_f(\lambda)^{1/p}
$$
（允许为无穷）。因此即使没有显式求 $f^*$，也可以仅用高度分布判定弱 $L^p$ 成员。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　在带 Lebesgue 测度的 $(0,\infty)$ 上，固定 $1<p<\infty$ 及 $1\le q_0<q_1\le\infty$。证明 $L^{p,q_0}$ 是 $L^{p,q_1}$ 的真子集。可考虑在 $0<s<e^{-L}$ 上取 $f(s)=s^{-1/p}(1+\log(1/s))^{-\beta}$、别处取零，选择合适的 $\beta,L>0$ 使它在该区间单调。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　设 $f\in L^{p,\infty}(\mu)$。证明 $f$ 能在 $(L^1,L^\infty)_{1-1/p,\infty}$ 的范数下由 $L^1\cap L^\infty$ 逼近，当且仅当 $t^{1/p}f^*(t)$ 在 $t\downarrow0$ 与 $t\uparrow\infty$ 时都趋零。取 Lebesgue 测度下 $f(s)=s^{-1/p}\mathbf1_{(1,\infty)}(s)$，检验两个端点条件，说明只检查小刻度为什么不够。

</div>
