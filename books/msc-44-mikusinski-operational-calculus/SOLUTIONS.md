# 习题解答

## 第一章　卷积什么时候允许作分母

<div data-mb-solution="mikusinski-01-01-answer" data-mb-for="mikusinski-01-01">

**1.1** 第一项 $h^{*1}$ 为 $1$。若 $h^{*n}(t)=t^{n-1}/(n-1)!$，再卷积 $h$ 即从零积分，得到 $h^{*(n+1)}(t)=t^n/n!$。归纳给出所有 $n\ge1$ 的公式。若卷积环中有单位 $u$，则 $u*h=h$，但左端在 $t=0$ 为零、右端为一，因此不存在这样的连续函数 $u$。

</div>

<div data-mb-solution="mikusinski-01-02-answer" data-mb-for="mikusinski-01-02">

**1.2** $f$ 仅在 $0\le t<1$ 时为正，$g$ 仅在 $1<t<3$ 时为正，故 $f(t)g(t)=0$。在 $t=2$ 的卷积中，$g$ 用时间 $s$，而 $f$ 用时间 $2-s$。当 $1<s<2$ 时，两项分别为 $g(s)=s-1$ 与 $f(2-s)=s-1$，区间 $0\le s\le1$ 则 $g(s)=0$。所以

$$
(f*g)(2)=\int_1^2(s-1)^2\,ds=\tfrac13.
$$

</div>

<div data-mb-solution="mikusinski-01-03-answer" data-mb-for="mikusinski-01-03">

**1.3** 令 $u(t)=e^{-t}$。直接积分得到 $\widehat u(p)=(p+1)^{-1}$ 对 $p>0$ 成立。差 $f-u$ 满足 $|f(t)-u(t)|\le(C+1)e^t$，并在所有 $p=2+n$ 的读数为零。引理 1.1 可取 $a=1$、$\sigma=2$，所以 $f-u=0$，包含 $t=0$ 的取值。

</div>

<div data-mb-solution="mikusinski-01-04-answer" data-mb-for="mikusinski-01-04">

**1.4** 有 $h*h=e$，故 $[e:h]=[h*h:h]=\iota(h)$。非零分式的逆交换分子、分母，所以逆为 $[h:e]$。加法给出

$$
[e:h]+[h:e]=[e*e+h*h:h*e]
=\left[t^3/6+t:t^2/2\right],
$$

其中 $(e*e)(t)=\int_0^t (t-s)s\,ds=t^3/6$，且 $(h*e)(t)=t^2/2$。最后一个分母函数在 $t>0$ 非零，符合构造的要求。

</div>

<div data-mb-solution="mikusinski-01-05-answer" data-mb-for="mikusinski-01-05">

**1.5** 在给定开区间内交叉相乘，得到 $\widehat f\,\widehat v-\widehat u\,\widehat g=0$。由乘积公式，这正是 $\widehat{f*v-u*g}$。该函数在共同实半轴上实解析，因此在整个半轴为零。选 $\sigma$ 足够大，使它在该半轴上且超过 $f*v-u*g$ 的增长指数，在 $\sigma+n$ 处应用引理 1.1，得 $f*v=u*g$。这就是两个分式相等的关系。

</div>

## 第二章　积分的逆怎样带出微分初值

<div data-mb-solution="mikusinski-02-01-answer" data-mb-for="mikusinski-02-01">

**2.1** 由第 1.1 题，$h^{*(m+1)}=t^m/m!$，所以 $\iota(t^m)=m!S^{-(m+1)}$。若 $m\ge1$，初值为零，故

$$
\iota(f')=S\iota(f)=m!S^{-m}
=m\iota(t^{m-1}).
$$

若 $m=0$，则 $S\iota(f)=1$，需要减去 $f(0)=1$，才得到零导数。

</div>

<div data-mb-solution="mikusinski-02-02-answer" data-mb-for="mikusinski-02-02">

**2.2** 令 $Y=\iota(y)$。方程变为 $(S-2)Y-3=(S-2)^{-1}$，故

$$
Y=3(S-2)^{-1}+(S-2)^{-2},\qquad y(t)=(3+t)e^{2t}.
$$

求导给 $y'(t)=e^{2t}+2(3+t)e^{2t}$，因此 $y'-2y=e^{2t}$，且 $y(0)=3$。

</div>

<div data-mb-solution="mikusinski-02-03-answer" data-mb-for="mikusinski-02-03">

**2.3** 记 $Y=\iota(y)$，由 $\iota(h)=H$ 可写成 $Y=H+\lambda HY$。乘以 $S$ 得 $(S-\lambda)Y=1$，故 $Y=(S-\lambda)^{-1}=\iota(e_\lambda)$。因 $\iota$ 单射，至多只有 $y(t)=e^{\lambda t}$。对这个函数有 $\lambda\int_0^t e^{\lambda s}\,ds=e^{\lambda t}-1$，由对指数求导再积分可得，公式在 $\lambda=0$ 时仍成立。代回原积分方程即验证存在性。

</div>

<div data-mb-solution="mikusinski-02-04-answer" data-mb-for="mikusinski-02-04">

**2.4** 写 $Y=\iota(y)$。由初值公式与右端 $\iota(t e^{2t})=(S-2)^{-2}$，得到

$$
(S-2)^2 Y=(S-2)^{-2}+S-4,\qquad
Y=(S-2)^{-4}+(S-2)^{-1}-2(S-2)^{-2}.
$$

于是 $y(t)=e^{2t}w(t)$，其中 $w(t)=1-2t+t^3/6$。有 $w''(t)=t$，所以 $y''-4y'+4y=e^{2t}w''=t e^{2t}$。又 $w(0)=1$、$w'(0)=-2$，给 $y(0)=1$ 和 $y'(0)=2w(0)+w'(0)=0$。三次项来自右端已有的两个相同因子再和二阶方程的两个相同因子相乘。

</div>

<div data-mb-solution="mikusinski-02-05-answer" data-mb-for="mikusinski-02-05">

**2.5** 两个一次分式的差给出

$$
\frac1{(S-a)(S-b)}
=\frac1{a-b}\bigl((S-a)^{-1}-(S-b)^{-1}\bigr).
$$

所对应的函数是 $(e^{at}-e^{bt})/(a-b)$。作为两个指数函数的卷积，它也等于 $\int_0^t e^{a(t-s)+bs}\,ds$。在 $0\le s\le t\le T$ 上用 $|e^{(b-a)s}-1|\le |b-a|T e^{|b-a|T}$，得

$$
\left|\int_0^t e^{a(t-s)+bs}\,ds-t e^{at}\right|
\le T^2e^{|a|T}|b-a|e^{|b-a|T}.
$$

右端趋于零，故在 $[0,T]$ 上一致收敛到 $t e^{at}$，这也是 $(S-a)^{-2}$ 所对应的函数。

</div>
