# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 被积函数在 $(0,\infty)$ 上连续且为正，取分点 $1$。当 $0<x\le1$ 时，$1\le1+x\le2$，所以
$$
\frac12 x^{p-1}\le\frac{x^{p-1}}{1+x}\le x^{p-1}.
$$
由引理 1.3 和命题 1.2，零端收敛当且仅当 $p>0$。

当 $x\ge1$ 时，$x\le1+x\le2x$，所以
$$
\frac12 x^{p-2}\le\frac{x^{p-1}}{1+x}\le x^{p-2}.
$$
对 $R>1$，闭区间上的幂积分给出
$$
\int_1^R x^{p-2}\,dx=
\begin{cases}
\dfrac{R^{p-1}-1}{p-1},&p\ne1,\\[5pt]
\log R,&p=1.
\end{cases}
$$
当 $p<1$ 时，右侧趋于 $1/(1-p)$；当 $p>1$ 时，第一式趋于 $+\infty$；当 $p=1$ 时，对数也趋于 $+\infty$。由命题 1.2 的两侧比较，无穷端收敛当且仅当 $p<1$。

因此全积分恰在 $0<p<1$ 时收敛。$p=0$ 时只有零端发散；$p=1$ 时只有无穷端发散。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 对 $0<\varepsilon<R$，在闭区间 $[\varepsilon,R]$ 上作换元 $u=\lambda x$。由于 $\lambda>0$，新上下限依次是 $\lambda\varepsilon$、$\lambda R$，且 $dx=du/\lambda$，所以
$$
\int_\varepsilon^R x^{a-1}e^{-\lambda x}\,dx
=\lambda^{-a}\int_{\lambda\varepsilon}^{\lambda R}u^{a-1}e^{-u}\,du.
$$
当 $\varepsilon\downarrow0$、$R\to+\infty$ 时，$\lambda\varepsilon\downarrow0$、$\lambda R\to+\infty$。因为 $a>0$，由命题 1.5 和命题 1.2，右侧趋于有限值 $\lambda^{-a}\Gamma(a)$。左侧被积函数连续且非负，命题 1.2 说明，若任一端发散，双截断积分就会趋于 $+\infty$。因此左侧全积分收敛，且等于所求的 $\lambda^{-a}\Gamma(a)$。

取 $a=4$、$\lambda=2$，由例 1.9 得
$$
\int_0^\infty x^3e^{-2x}\,dx=2^{-4}\Gamma(4)=\frac{6}{16}=\frac38.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 当 $n=0$ 时，系数为 $0!/(4^0 0!)=1$，等式成立。当 $n\ge1$ 时，对 $k=1,\ldots,n$，命题 1.8 适用于参数 $a=k-\frac12>0$，给出
$$
\Gamma\left(k+\frac12\right)
=\left(k-\frac12\right)\Gamma\left(k-\frac12\right).
$$
逐次代入，得到
$$
\Gamma\left(n+\frac12\right)
=\frac{1\cdot3\cdots(2n-1)}{2^n}\,\Gamma\left(\frac12\right).
$$
将 $(2n)!$ 中的因子按奇偶分开，其中偶数因子的乘积为 $2\cdot4\cdots(2n)=2^n n!$。所以奇数因子的乘积为 $(2n)!/(2^n n!)$。代回上式，系数就是 $(2n)!/(4^n n!)$。

取 $n=3$，系数为 $\frac12\cdot\frac32\cdot\frac52=\frac{15}{8}$，故 $\Gamma(7/2)=\frac{15}{8}\Gamma(1/2)$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 由命题 1.5，参数 $a=3/2$ 的积分收敛。在有限截断区间上按 $\varepsilon,R$ 分段，再按定义 1.1 放开最外侧的两个截断点，得到误差
$$
\Gamma(3/2)-\int_\varepsilon^R \sqrt{x}\,e^{-x}\,dx
=\int_0^\varepsilon \sqrt{x}\,e^{-x}\,dx+\int_R^\infty \sqrt{x}\,e^{-x}\,dx.
$$
两项均非负。第一项利用 $e^{-x}\le1$，不超过 $\int_0^\varepsilon \sqrt{x}\,dx=\frac23\varepsilon^{3/2}$；这个等式由幂函数的原函数取零端极限得到。第二项取引理 1.4 中的 $b=1/2$，此时 $X_b=4$。题设的 $R\ge4$ 保证第二项不超过 $2e^{-R/2}$。

给定 $0<\eta<1$，可取
$$
\varepsilon=(\eta/2)^{2/3},\qquad R=\max\{4,\,2\log(4/\eta)\}.
$$
这组截断值满足 $0<\varepsilon<1$ 和 $R\ge4$。误差上界的第一项为 $\eta/3$，第二项不超过 $\eta/2$，故误差不超过 $5\eta/6$，严格小于 $\eta$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 不能。对每个 $a>0$，令
$$
h(a)=1+\sin^2(\pi a),\qquad G(a)=h(a)\Gamma(a).
$$
有 $h(a)\ge1$，而定义 1.6 中的 $\Gamma(a)>0$，所以 $G$ 取正值。又因为 $\sin(\pi(a+1))=-\sin(\pi a)$，所以 $h(a+1)=h(a)$。由命题 1.8，对每个 $a>0$，
$$
G(a+1)=h(a+1)\Gamma(a+1)=h(a)\,a\Gamma(a)=aG(a).
$$
对于每个正整数 $n$，$\sin(\pi n)=0$，故 $h(n)=1$，从而 $G(n)=\Gamma(n)$，特别是 $G(1)=1$。但 $h(1/2)=2$，所以 $G(1/2)=2\Gamma(1/2)\ne\Gamma(1/2)$。这说明初值、递推和整数处的取值仍不足以确定非整数处的值。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 指数 $2$ 和 $-1/2$ 分别对应正参数 $3$ 和 $1/2$，所以由定义 2.1 和命题 2.2，积分收敛且等于 $B(3,1/2)$。命题 2.4 将它改写为 $B(1/2,3)$。对第二个参数连续两次应用命题 2.6，再用命题 2.7 中的起始值 $B(1/2,1)=2$，得到
$$
B(1/2,3)
=\frac{2}{1/2+2}B(1/2,2)
=\frac{2}{1/2+2}\frac{1}{1/2+1}B(1/2,1)
=\frac{16}{15}.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 由命题 2.2，$B(p,q)$ 有限且为正，故 $w$ 有定义，且依定义 2.1，
$$
\int_0^1w(t)\,dt=\frac{B(p,q)}{B(p,q)}=1.
$$
$t$、$t^2$ 和 $(t-\mu)^2$ 在积分区间内有界，所以乘上非负可积的 $w$ 后，所需的积分均收敛。其中 $\mu$ 先由 $t$ 的有界性得到有限值。由命题 2.6，
$$
\mu=\frac{B(p+1,q)}{B(p,q)}=\frac{p}{p+q},
\qquad
\int_0^1t^2 w(t)\,dt
=\frac{B(p+2,q)}{B(p,q)}
=\frac{p(p+1)}{(p+q)(p+q+1)}.
$$
展开平方后，交叉项的积分为 $-2\mu^2$，常数项的积分为 $\mu^2$，从而
$$
V=\frac{p(p+1)}{(p+q)(p+q+1)}-\frac{p^2}{(p+q)^2}
=\frac{pq}{(p+q)^2(p+q+1)}.
$$
由 $\mu=p/(p+q)$ 且 $p+q>0$，$\mu=1/2$ 当且仅当 $p=q$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 先截断为 $0<a<1<b<\infty$。令 $t=u/(1+u)$，则 $u=t/(1-t)$，$du=dt/(1-t)^2$。代入可得
$$
\int_a^b\frac{u^{p-1}}{(1+u)^{p+q}}\,du
=\int_{a/(1+a)}^{b/(1+b)}t^{p-1}(1-t)^{q-1}\,dt.
$$
分点 $u=1$ 对应 $t=1/2$。当 $a\downarrow0$、$b\to\infty$ 时，右侧的下限趋于零、上限趋于一。由定义 2.1 和命题 2.2，右侧两个半区间的极限均有限，故左侧两端也分别收敛，总积分等于 $B(p,q)$。

再在 $x$ 的任意正的有限截断区间上令 $u=x^2$，则 $dx=\tfrac12u^{-1/2}\,du$。当 $x$ 的截断分别趋于零和无穷远时，$u$ 的截断也分别趋于这两端。应用刚证的等式，取 $p=1/2$、$q=3/2$，得
$$
\int_0^\infty\frac{dx}{(1+x^2)^2}
=\frac12 B(1/2,3/2).
$$
命题 2.6 给出 $B(1/2,3/2)=\tfrac12 B(1/2,1/2)$，而例题 2.5 给出 $B(1/2,1/2)=\pi$。所求为 $\pi/4$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 在 $[1/2,1]$ 上，$1-\log t\ge1$，所以因子 $1/[t(1-\log t)^\alpha]$ 连续且有界。右端只需比较 $(1-t)^{q-1}$；由于 $q>0$，按命题 2.2 证明中的右端幂积分估计，这一端对所有实数 $\alpha$ 都收敛。

在 $0<t\le1/2$ 上，有
$$
0<\min\{1,2^{1-q}\}\le(1-t)^{q-1}\le\max\{1,2^{1-q}\}.
$$
因此，左端收敛当且仅当 $\int_0^{1/2}dt/[t(1-\log t)^\alpha]$ 收敛。在截断区间上令 $u=1-\log t$，则 $du=-dt/t$，得到
$$
\int_\varepsilon^{1/2}\frac{dt}{t(1-\log t)^\alpha}
=\int_{1+\log 2}^{1-\log\varepsilon}u^{-\alpha}\,du.
$$
当 $\varepsilon\downarrow0$ 时，上限趋于无穷大。若 $\alpha\ne1$，原函数为 $u^{1-\alpha}/(1-\alpha)$，上限处有有限极限当且仅当 $\alpha>1$；若 $\alpha=1$，原函数为 $\log u$，积分发散。结合两端，原积分恰在 $\alpha>1$ 时收敛。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 固定 $r>0$，在 $[r\varepsilon,r(1-\delta)]$ 上令 $x=rt$，其中 $0<\varepsilon,\delta<1/2$。两个指数因子相乘为 $e^{-r}$，而 $dx=r\,dt$，故
$$
\int_{r\varepsilon}^{r(1-\delta)}g_p(x)g_q(r-x)\,dx
=\frac{e^{-r}r^{p+q-1}}{\Gamma(p)\Gamma(q)}
\int_\varepsilon^{1-\delta}t^{p-1}(1-t)^{q-1}\,dt.
$$
由于 $p,q>0$，命题 2.2 保证右侧的两个端点极限都有限。由定义 2.1 和定理 2.9，
$$
C_{p,q}(r)
=\frac{e^{-r}r^{p+q-1}}{\Gamma(p)\Gamma(q)}B(p,q)
=\frac{e^{-r}r^{p+q-1}}{\Gamma(p+q)}
=g_{p+q}(r).
$$
令 $s=p+q$。当 $r\downarrow0$ 时，$e^{-r}\to1$，而 $\Gamma(s)$ 是固定的有限正数。若 $s>1$，则 $r^{s-1}\to0$；若 $s=1$，则极限为 $1/\Gamma(1)=1$；若 $0<s<1$，则 $r^{s-1}\to+\infty$，故积分值趋于 $+\infty$。因此，只有在 $p+q>1$ 时，才能在 $r=0$ 连续补值为零。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。**　任取 $0<x<y$，令 $t=a/(y+a-x)$。因为 $a>0$、$y>x$，所以 $0<t<1$，且
$$
x+a=(1-t)x+t(y+a),\qquad
y=tx+(1-t)(y+a).
$$
两个端点 $x,y+a$ 都为正，且互不相同。由命题 3.3 的严格不等式，
$$
\begin{aligned}
\Gamma(x+a)&<\Gamma(x)^{1-t}\Gamma(y+a)^t,\\
\Gamma(y)&<\Gamma(x)^t\Gamma(y+a)^{1-t}.
\end{aligned}
$$
即使两个中间点恰好重合，权重仍在 $(0,1)$ 内，两式仍严格。相乘并除以正数 $\Gamma(x)\Gamma(y)$，得到
$$
\frac{\Gamma(x+a)}{\Gamma(x)}
<\frac{\Gamma(y+a)}{\Gamma(y)}.
$$
这就证明了严格递增。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。**　由第二章在 $x,a>0$ 时成立的 Beta–Gamma 关系，
$$
x^a B(x,a)=\Gamma(a)\left(\frac{\Gamma(x+a)}{x^a\Gamma(x)}\right)^{-1}.
$$
固定 $a>0$，定理 3.6 给出括号内的正比值趋于 $1$，其倒数也趋于 $1$，故所求极限为 $\Gamma(a)$。

若 $0<a<1$，则命题 3.5 给出
$$
\left(1+\frac ax\right)^{-(1-a)}
<\frac{\Gamma(x+a)}{x^a\Gamma(x)}<1.
$$
三项都为正，取倒数时两个不等号反向。再乘以 $\Gamma(a)>0$，即得所需有限界。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。**　由命题 3.5，对每个 $x>0$ 和 $s\in[0,1]$，
$$
0\le 1-\frac{\Gamma(x+s)}{x^s\Gamma(x)}
\le 1-(1+s/x)^{-(1-s)}.
$$
对 $b\in[0,1]$、$t\ge0$，微积分基本定理给出
$$
1-(1+t)^{-b}
=\int_0^t b(1+u)^{-b-1}\,du\le bt,
$$
因为 $1+u\ge1$，被积函数介于 $0$ 与 $b$ 之间。代入 $b=1-s$、$t=s/x$，即得所求误差上界 $s(1-s)/x$。又因为 $s(1-s)=\tfrac14-(s-\tfrac12)^2$，它至多为 $1/(4x)$。

这个最后的上界不依赖于 $s$。因此可以对每个充分大的 $x$ 代入 $s(x)$，归一化比值与 $1$ 的距离仍至多为 $1/(4x)$，所以趋于零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。**　令 $p(x)=1+\sin^2(\pi x)$。由 $\sin(\pi(x+1))=-\sin(\pi x)$，有 $p(x+1)=p(x)$；并且 $p(n)=1$、$p(n+\tfrac12)=2$，其中 $n$ 为正整数。因此 $F(n)=\Gamma(n)$。第一章的正参数递推给出
$$
F(x+1)=p(x+1)\Gamma(x+1)=p(x)x\Gamma(x)=xF(x).
$$
所求比值可拆成
$$
\frac{F(x+\tfrac12)}{\sqrt{x}F(x)}
=\frac{p(x+\tfrac12)}{p(x)}
 \frac{\Gamma(x+\tfrac12)}{\sqrt{x}\Gamma(x)}.
$$
命题 3.5 表明第二项趋于 $1$。沿 $x=n$，第一项恒为 $2$；沿 $x=n+\tfrac12$，第一项恒为 $1/2$。因此两列比值分别趋于 $2$ 和 $1/2$，不存在共同的极限。

若 $F$ 对数凸，则定义 3.1 在正端点 $x,x+1$ 的中点处给出
$$
F(x+\tfrac12)\le\sqrt{F(x)F(x+1)}=\sqrt{x}\,F(x).
$$
这要求归一化比值处处不超过 $1$，与它沿正整数趋于 $2$ 矛盾。故 $F$ 不是对数凸函数。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。**　记 $E_n=\prod_{k=1}^n 2k$，$O_n=\prod_{k=1}^n(2k-1)$。有 $E_n=2^n n!$、$E_nO_n=(2n)!$。此外，$\prod_{k=1}^n(2k+1)=(2n+1)O_n$，因为这两份奇数乘积只在端部相差因子 $2n+1$ 和 $1$。所以
$$
W_n=\frac1{2n+1}\left(\frac{E_n}{O_n}\right)^2
=\frac{16^n}{(2n+1)\binom{2n}{n}^2}.
$$
例题 3.8 的式（3.2）适用于 $n\ge1$。将该式平方、取倒数，再乘以 $16^n/(2n+1)$，得到
$$
\frac{\pi n}{2n+1}<W_n<
\frac{\pi(n+\tfrac12)}{2n+1}=\frac{\pi}{2}.
$$
下界趋于 $\pi/2$，上界就是 $\pi/2$，所以夹逼得到 $\lim_{n\to\infty}W_n=\pi/2$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 此时 $m=|-1|=1$，所以式 (4.2) 为 $(k^2-1)a_k+a_{k-2}=0$。先得 $a_0=0$，而 $a_1=y'(0)=1$；随后所有偶下标系数都为零。奇下标系数依次为
$$
a_3=-\frac1{8},\qquad
a_5=-\frac{a_3}{25-1}=\frac1{192},\qquad
a_7=-\frac{a_5}{49-1}=-\frac1{9216}.
$$
故
$$
y(x)=x-\frac{x^3}{8}+\frac{x^5}{192}-\frac{x^7}{9216}+O(x^9)
\qquad(x\to0).
$$
余项的最低可能次数为 $9$，提出 $x^9$ 后的级数在原点附近有界。命题 4.4 给出 $J_1'(0)=1/2$，且 $J_1$ 满足 $-1$ 阶方程，故 $2J_1$ 是满足数据的正则解。由命题 4.2，$a_1$ 一旦给定，全部系数随之确定，所以解唯一。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 记 $m=|n|$。由命题 4.4，每个正则解都是 $C J_m$，其中 $C\in\mathbb R$；反过来，每个这样的倍数都是正则解。

- 若 $m=0$，则 $J_0(0)=1$，且 $J_0$ 是偶函数，故 $J_0'(0)=0$。当 $B=0$ 时恰有一个解 $y=A J_0$；当 $B\ne0$ 时无解。
- 若 $m=1$，则 $J_1(0)=0$，$J_1'(0)=1/2$。当 $A=0$ 时恰有一个解 $y=2B J_1$；当 $A\ne0$ 时无解。
- 若 $m\ge2$，式 (4.4) 中没有常数项和一次项，因此每个解的两项数据都是零。当 $A=B=0$ 时，所有 $C J_m$ 都符合要求，且不同的 $C$ 给出不同的解，因为 $J_m^{(m)}(0)=2^{-m}\ne0$。若 $A,B$ 不全为零，则无解。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 由式 (4.4)，有 $F_m(x)=\sum_{j=0}^\infty(-1)^j u_j$，其中
$$
u_j=\frac{m!}{j!(m+j)!}\left(\frac{x^2}{4}\right)^j>0,\qquad
\frac{u_{j+1}}{u_j}=\frac{x^2}{4(j+1)(m+j+1)}.
$$
由 $x^2/4\le m+1$，有 $u_1\le u_0=1$，并且对 $j\ge1$ 有 $u_{j+1}<u_j$。命题 4.4 保证级数绝对收敛，因此可以把相邻余项分组：
$$
\begin{aligned}
F_m-(u_0-u_1)&=(u_2-u_3)+(u_4-u_5)+\cdots>0,\\
(u_0-u_1+u_2)-F_m&=(u_3-u_4)+(u_5-u_6)+\cdots>0.
\end{aligned}
$$
每行的第一组严格为正，其余各组也为正。代入 $u_1=x^2/[4(m+1)]$ 和 $u_2=x^4/[32(m+1)(m+2)]$，即得所求的两个严格不等式。在右端点，$u_0-u_1$ 恰为零，但余项分组仍严格为正，所以整个区间上都有 $F_m(x)>0$。乘回正因子 $x^m/(2^m m!)$，得到 $J_m(x)>0$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 对 $x\ne0$，由式 (4.4) 可提出 $x^m$，得到
$$
G_m(x)=\sum_{j=0}^\infty
\frac{(-1)^j x^{2j}}{2^{m+2j}j!(m+j)!}.
$$
这个级数对每个非零实数 $x$ 都绝对收敛，因为提出的只是一个非零常数因子；在 $x=0$ 则只保留常数项。因此它给出了收敛半径为无穷的幂级数延拓。连续性要求 $G_m(0)=1/(2^m m!)$，所以该值唯一。

在全实轴逐项求导，并在导数级数中令 $k=j-1$，可得
$$
G_m'(x)=\sum_{j=1}^\infty
\frac{(-1)^j 2j x^{2j-1}}{2^{m+2j}j!(m+j)!}
=-x\sum_{k=0}^\infty
\frac{(-1)^k x^{2k}}{2^{m+1+2k}k!(m+1+k)!}
=-xG_{m+1}(x).
$$
当 $m=0$ 时，$G_0=J_0$，且 $xG_1(x)=J_1(x)$ 对 $x\ne0$ 由定义成立，在 $x=0$ 两边也同为零。所以 $J_0'(x)=-J_1(x)$ 对全体实数 $x$ 成立。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 当 $t\ne0$ 时，作可逆换元 $z=tx$，写成 $y(x)=v(tx)$。由链式法则，新方程为
$$
z^2v''+zv'+(z^2-m^2)v=0.
$$
非零伸缩保持在原点有收敛幂级数这一性质，所以命题 4.4 给出 $y(x)=C J_m(tx)$。由命题 4.6 的首项公式，
$$
\lim_{\substack{x\to0\\x\ne0}}\frac{C J_m(tx)}{x^m}
=\frac{C t^m}{2^m m!}.
$$
这个极限等于 $1$ 恰好要求 $C=2^m m!/t^m$，于是 $Y_t(x)=2^m m! J_m(tx)/t^m$。当 $t=0$ 时，原方程的幂级数系数满足 $(k^2-m^2)a_k=0$，因此 $y=a_m x^m$；极限条件给出 $Y_0(x)=x^m$，其中 $m=0$ 时为常数 $1$。

为比较这些解，把式 (4.4) 代入 $Y_t$ 的表达式，可将两种情形统一写成
$$
Y_t(x)=x^m\left(1+\sum_{j=1}^\infty
\frac{(-1)^j m!}{4^j j!(m+j)!}(tx)^{2j}\right).
$$
对任意 $R>0$，当 $|x|\le R$ 且 $|t|\le1$ 时，
$$
|Y_t(x)-x^m|
\le |t|^2 R^m\sum_{j=1}^\infty
\frac{m!R^{2j}}{4^j j!(m+j)!}.
$$
数项级数由命题 4.4 中的比值估计可知收敛。右端与 $x$ 无关，且随 $t\to0$ 趋于零，所以收敛在每个有界闭区间上一致成立。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 展开定义 5.1 中的 $F_4$：
$$
F_4(x)=x^8-4x^6+6x^4-4x^2+1.
$$
四阶导数为 $1680x^4-1440x^2+144$。除以 $2^4\cdot4!=384$，得
$$
P_4(x)=\frac{35x^4-30x^2+3}{8}.
$$
在 $x=1$ 处，分子为 $35-30+3=8$，所以 $P_4(1)=1$。直接用幂函数的积分，有
$$
\int_{-1}^1 x^2P_4(x)\,dx
=\frac18\left(35\cdot\frac27-30\cdot\frac25+3\cdot\frac23\right)
=\frac{10-12+2}{8}=0.
$$

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 定义 5.1 中的 $F_n$ 满足 $F_n(-x)=F_n(x)$。对等式两边关于 $x$ 求 $n$ 次导数，链式法则给出
$$
(-1)^nF_n^{(n)}(-x)=F_n^{(n)}(x).
$$
乘上 Rodrigues 公式的常数并整理，得 $P_n(-x)=(-1)^nP_n(x)$。取 $x=1$，再用命题 5.7，得到 $P_n(-1)=(-1)^n$。取 $x=0$ 且令 $n=2k+1$，得到 $P_{2k+1}(0)=0$。

当 $n=2k$ 时，$F_{2k}=(x^2-1)^{2k}$ 中的 $x^{2k}$ 项来自选取 $k$ 个 $x^2$ 和 $k$ 个 $-1$，系数为 $(-1)^k\binom{2k}{k}$。求 $2k$ 次导数后在零点取值，只有这一项有贡献，且贡献等于该系数乘以 $(2k)!$。因此
$$
P_{2k}(0)=\frac{(-1)^k}{2^{2k}}\binom{2k}{k}.
$$
当 $k=0$ 时，此式给出 $P_0(0)=1$，与定义一致。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 因 $a>0$，可写 $(x^2-a^2)^n=a^{2n}F_n(x/a)$。对右端关于 $x$ 求 $n$ 次导数，每次带出一个 $1/a$，故所得为 $a^n F_n^{(n)}(x/a)$。比较题设和定义 5.1，得 $T_{n,a}(x)=P_n(x/a)$。在 $x=a$ 处，由命题 5.7 得 $T_{n,a}(a)=1$。

令 $x=at$，则 $t$ 从 $-1$ 变到 $1$，且 $dx=a\,dt$。命题 5.5 和命题 5.9 分别给出下标不等和相等时的积分：
$$
\int_{-a}^a T_{m,a}(x)T_{n,a}(x)\,dx
=a\int_{-1}^1 P_m(t)P_n(t)\,dt
=\begin{cases}
0,&m\ne n,\\[2pt]
\dfrac{2a}{2n+1},&m=n.
\end{cases}
$$
若积分区间仍取 $[-1,1]$，由例题 5.3 有 $T_{2,a}(x)=(3x^2/a^2-1)/2$，所以
$$
\int_{-1}^1 T_{2,a}(x)\,dx=\frac{1}{a^2}-1.
$$
对 $a>0$，这个值仅在 $a=1$ 时为零。因此当 $a\ne1$ 时，所要求的正交关系不成立。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 由例题 5.3，$x^2=\frac13P_0+\frac23P_2$；由例题 5.11，$x^3=\frac35P_1+\frac25P_3$。于是
$$
x^2+x^3-a-bx
=\left(\frac13-a\right)P_0
+\left(\frac35-b\right)P_1
+\frac23P_2+\frac25P_3.
$$
平方后积分，命题 5.5 使所有混合项的积分为零。再由命题 5.9 代入各个平方积分，得到
$$
2\left(\frac13-a\right)^2
+\frac23\left(\frac35-b\right)^2
+\frac25\left(\frac23\right)^2
+\frac27\left(\frac25\right)^2.
$$
末两项不随 $(a,b)$ 改变，前两项非负，且仅在 $a=1/3$、$b=3/5$ 时同时为零。这就是唯一的最小点，最小值为
$$
\frac{8}{45}+\frac{8}{175}=\frac{352}{1575}.
$$

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 设 $n\ge1$。由命题 5.2，$xP_n$ 的次数为 $n+1$，故可按命题 5.10 展开到 $P_{n+1}$。对每个 $0\le k\le n-2$，有
$$
\langle xP_n,P_k\rangle=\langle P_n,xP_k\rangle=0.
$$
这是因为 $xP_k$ 的次数为 $k+1<n$，可用命题 5.5。当 $n=1$ 时，这一范围为空。对于 $k=n$，练习 5.2 的奇偶性说明 $P_n^2$ 是偶函数，因此 $xP_n^2$ 是奇函数，积分也为零。由系数公式，展开只剩
$$
xP_n=A P_{n+1}+B P_{n-1}.
$$
用命题 5.2 比较两端的 $x^{n+1}$ 项，得
$$
A=\frac{\ell_n}{\ell_{n+1}}
=\frac{2(n+1)^2}{(2n+2)(2n+1)}
=\frac{n+1}{2n+1}.
$$
再令 $x=1$，命题 5.7 给出 $1=A+B$，所以 $B=n/(2n+1)$。乘去分母并移项，即得所求等式。对于 $n=0$，例题 5.3 给出相应关系 $P_1=xP_0$。

</div>
