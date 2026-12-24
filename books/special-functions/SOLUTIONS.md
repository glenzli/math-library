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

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 对 $n=5$，方程是 $(1-x^2)y''-2xy'+30y=0$。令 $a_6=a_7=0$，对 $0\le j\le5$ 比较 $x^j$ 的系数，得
$$
(j+2)(j+1)a_{j+2}+[30-j(j+1)]a_j=0 .
$$
从 $j=4,2,0$ 依次得 $a_4=a_2=a_0=0$，从 $j=3,1$ 得 $a_3=-10a_5/9$、$a_1=5a_5/21$。$j=5$ 的方程自动成立。现在 $y(1)=(8/63)a_5=1$，所以
$$
y(x)=\frac{63x^5-70x^3+15x}{8}.
$$
它由上述系数方程确实满足微分方程，并由定理 6.2 的有界解唯一性等于 $P_5$。直接求导得 $P_5'(1)=(315-210+15)/8=15$，与 $5\cdot6/2$ 相同。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 式（6.2）给
$$
\int_{-1}^1 (1-x^2)P_n'P_m'\,dx=\langle\mathcal L P_n,P_m\rangle
=n(n+1)\langle P_n,P_m\rangle .
$$
当 $m\ne n$，最后的内积由命题 5.5 为零；当 $m=n$，命题 5.9 给出结果 $2n(n+1)/(2n+1)$。该式在 $n=m=0$ 时也是零，且 $n=0$ 时可直接从 $P_0'=0$ 看出全部积分为零。$\{P_n':n\ge1\}$ 是带权 $1-x^2$ 的一组非零正交函数，不能把零导数 $P_0'$ 当成其中一个有正平方范数的元素。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** $\mathcal L y=0$ 即 $\bigl((1-x^2)y'\bigr)'=0$，所以在 $(-1,1)$ 上 $y'=C/(1-x^2)$。将分母作部分分式或直接积分，得到
$$
y(x)=D+\frac C2\log\!\left(\frac{1+x}{1-x}\right),
\qquad C,D\in\mathbb R .
$$
对这些函数直接求导，确实得到常量 $(1-x^2)y'$，所以没有漏掉解。当 $x\downarrow-1$ 时，对数趋于负无穷；当 $x\uparrow1$ 时趋于正无穷。因此只要求在任一端附近有界，就已经迫使 $C=0$。进一步要求右端极限为 $1$，使 $D=1$，得到唯一的 $P_0=1$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 固定 $x\in[-1,1]$，令 $F(t)=(1-2xt+t^2)^{-1/2}$。在实数 $|t|<1$ 时，式（6.6）可逐项求导，且多出 $(2n+1)$ 的级数仍在每条 $|t|\le\rho<1$ 的闭条带上一致绝对收敛。故
$$
\sum_{n=0}^\infty(2n+1)P_n(x)t^n
=2tF'(t)+F(t)
=\frac{1-t^2}{(1-2xt+t^2)^{3/2}} .
$$
在 $x=0,t=1/2$，该值为 $(3/4)/(5/4)^{3/2}=6/(5\sqrt5)$。不能直接取 $t=1$：甚至保持 $x=0$，右端表达式在 $t=1$ 并无分母奇点，但级数的偶数项绝对值为 $(4k+1)\binom{2k}{k}/4^k$，这里用了练习 5.2 的 $P_{2k}(0)$。因为 $\binom{2k}{k}$ 是 $2k+1$ 个二项式系数的最大值，而它们的和为 $4^k$，此绝对值至少是 $(4k+1)/(2k+1)\ge1$。项不趋于零，所以该点的级数发散。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 记 $H=(1-x^2)P_n'+nxP_n$。两项的 $x^{n+1}$ 首项系数互为相反数，故次数至多 $n$。由练习 5.2，$P_n$ 有奇偶性 $(-1)^n$，于是 $H$ 的奇偶性是 $(-1)^{n-1}$，不会出现 $x^n$ 项。因此 $\deg H\le n-1$。设 $\deg q\le n-2$，因 $1-x^2$ 在两端为零，分部积分给出
$$
\langle H,q\rangle=\big\langle P_n,(n+2)xq-(1-x^2)q'\big\rangle=0 .
$$
内积中第二个多项式的次数至多 $n-1$，最后一步用了命题 5.5；当 $n=1$，没有需要检验的非零 $q$。又 $H(1)=n$，由命题 5.8，$H/n=P_{n-1}$，即得恒等式。对 $|x|<1$ 用命题 6.3，
$$
|P_n'(x)|\le\frac{n(1+|x|)}{1-x^2}=\frac{n}{1-|x|}.
$$
该上界到端点时变松；实际的端点导数由式（6.4）给出，并没有发散。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** $x^4$ 是偶函数，所有奇数次的系数都为零，因为奇偶相乘得到奇函数。在次数至多 $4$ 的空间，比较 $P_4=(35x^4-30x^2+3)/8$、$P_2=(3x^2-1)/2$ 的各次项得
$$
x^4=\frac15P_0+\frac47P_2+\frac8{35}P_4 .
$$
因此 $S_2f=\frac15P_0+\frac47P_2=6x^2/7-3/35$。由式（7.1），平方误差只有被删去的四次分量，
$$
\|f-S_2 f\|_2^2
=\left(\frac8{35}\right)^2\frac29=\frac{128}{11025}.
$$
对任何二次候选，通过正交最优性，添加非零 $P_1$ 分量只会多出这一分量的平方范数，而不会消去原误差。这也是最优配方为偶函数的直接理由。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 从 $P_0(1)=P_1(1)=P_2(1)=1$ 与定义得
$$
K_2(1,y)=\tfrac12+\tfrac32 y+\tfrac52 P_2(y)
=\frac{15y^2+6y-3}{4},
\qquad K_2(1,1)=\frac92.
$$
所以可取 $q(y)=\tfrac{\sqrt2}{3} K_2(1,y)$，这时 $q(1)=3/\sqrt2$。为独立验算范数，将核平方：
$$
K_2(1,y)^2=\tfrac1{16}(225y^4+180y^3-54y^2-36y+9).
$$
奇项积分为零，余下 $\tfrac1{16}(90-36+18)=9/2$，故 $\|q\|_2^2=(2/9)(9/2)=1$。于是 $q(1)$ 确为 $N=2$ 时式（7.4）的取等值。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 用 $f'=-\pi\sin(\pi x)$、$f''=-\pi^2\cos(\pi x)$ 得
$$
\mathcal L f=-2\pi x\sin(\pi x)+\pi^2(1-x^2)\cos(\pi x).
$$
在 $[-1,1]$ 上，$|x|$ 和 $1-x^2$ 均不超过 $1$，所以 $|\mathcal L f|\le2\pi+\pi^2$，从而 $\|\mathcal L f\|_2\le\sqrt2(2\pi+\pi^2)$。式（7.5）给
$$
\|f-S_N f\|_\infty\le\frac{2\pi+\pi^2}{N+1}.
$$
因此取 $N=\lceil100(2\pi+\pi^2)\rceil-1$，上界不超过 $1/100$。这是从导数界算出的充分阶数，并不要求它是实际误差允许的最小阶数；这里没有用到任何一个 Legendre 系数的数值。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 因 $f\in C^4[-1,1]$，式（6.1）给 $\mathcal L f\in C^2[-1,1]$。对 $n\ge1$，两次用式（6.2）与 $\mathcal L e_n=\lambda_n e_n$，其中 $\lambda_n=n(n+1)$，得到
$$
c_n(f)=\sqrt{\frac{2n+1}{2}}\,
\frac{\langle\mathcal L^2 f,e_n\rangle}{\lambda_n^2}.
$$
由定理 7.2 对 $\mathcal L^2 f$ 的平方和恒等式以及 Cauchy–Schwarz，$\sum_{n>N}|c_n(f)|$ 不超过
$$
\|\mathcal L^2 f\|_2\left(\sum_{n>N}\frac{2n+1}{2\lambda_n^4}\right)^{1/2}
\le \frac{\|\mathcal L^2 f\|_2}{\lambda_{N+1}}
\left(\sum_{n>N}\frac{2n+1}{2\lambda_n^2}\right)^{1/2}
=\frac{\|\mathcal L^2 f\|_2}{\sqrt2\,(N+1)^2(N+2)} .
$$
中间不等式用 $\lambda_n\ge\lambda_{N+1}=(N+1)(N+2)$，最后一个和如定理 7.5 证明中可抵消。定理 7.5 已给一致展开，且 $|P_n|\le1$，故绝对系数尾和控制一致截断误差。两次分部积分分别应用于 $f$ 和 $\mathcal L f$；它们的一阶导数都在端点有限，端项乘上 $1-x^2$ 自动为零，所以不必另加端点条件。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** $f$ 几乎处处为奇函数，故每个偶数次 $P_{2k}$ 的系数都为零。奇数次 $P_{2k+1}$ 本身在 $0$ 等于零，故所有 $S_Nf$ 在 $0$ 都为零。改变 $f(0)$ 不会改变任何一个系数。

对连续函数 $g$，记 $b=g(0)$。在 $0$ 左侧的某个小区间上，$|g(x)-f(x)|=|g(x)+1|$ 与 $|b+1|$ 的差可以统一控制在任意给定的正数以内，右侧对 $|b-1|$ 亦然。这些区间有正长度，所以本质上确界至少为 $\max(|b+1|,|b-1|)\ge1$，最后一步来自 $|b+1|+|b-1|\ge2$。因此连续多项式不能在本质一致范数下逼近 $f$，但定理 7.2 仍保证 $S_N f$ 在平方积分范数下逼近 $f$。两种范数控制的并不是同一件事。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 第一条式 (8.2) 展开为 $J_m'-(m/x)J_m=-J_{m+1}$。对第二条式 (8.2) 将指标 $m$ 换为 $m-1$，展开得 $J_m'+(m/x)J_m=J_{m-1}$。把两个等式相加得 $2J_m'=J_{m-1}-J_{m+1}$，相减得 $2mJ_m/x=J_{m-1}+J_{m+1}$。在正零点 $j$，两个原等式分别给出 $J_m'(j)=-J_{m+1}(j)$ 和 $J_m'(j)=J_{m-1}(j)$，而且这两个数都非零。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 令 $y=J_m$、$F(x)=((x^2-m^2)y^2+x^2(y')^2)/2$。求导得
$$
F'(x)=xy^2+y'\bigl[(x^2-m^2)y+xy'+x^2y''\bigr]=xy^2,
$$
括号由 Bessel 方程为零。在 $x\downarrow0$ 时，$m\ge1$ 有 $y=O(x^m)$、$y'=O(x^{m-1})$，所以两项都趋零；$m=0$ 时 $y=O(1),y'=O(x)$，第一项也有 $x^2$ 因子。故 $F(0^+)=0$，积分得所求公式。若 $y'(x)=0$，由于非零零点简单，必有 $y(x)\ne0$，并且积分严格为正（原点附近 $J_m>0$）。故 $(x^2-m^2)y(x)^2/2>0$，推出 $x>m$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** $J_m$ 在第一正零点之前为正，每过一个简单零点改变一次符号；所以在第 $k$ 个零点处，其导数符号是 $(-1)^k$。由式 (8.3)，$J_{m+1}(j_{m,k})=-J_m'(j_{m,k})$，其符号为 $(-1)^{k+1}$。把交错不等式连用，得到
$$
j_{m,k}<j_{m+1,k}<j_{m+2,k}<j_{m+1,k+1}<j_{m,k+2}.
$$
正交关系在把任一函数乘以 $-1$ 后依然成立，无法单独决定这样的符号。符号是由原点的正归一化、简单性和导数恒等式一同确定的。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 式 (8.6) 给出积分 $C^2R^2J_{m+1}(j)^2/2$。由式 (8.3)，$u'(R)=(Cj/R)J_m'(j)=-(Cj/R)J_{m+1}(j)$，因此积分也等于 $R^4u'(R)^2/(2j^2)$。$J_{m+1}(j)$ 非零，令积分为 $1$ 恰给
$$
C=\pm\frac{\sqrt2}{R|J_{m+1}(j)|}.
$$
绝对值只用来把正负两个常数写清楚；标准正交对两种符号都成立。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** $v(r)=r^m$ 满足 $(rv')'=m^2v/r$，正好是零频率式。令 $u(r)=J_m(ar)$，则式 (8.4) 的右边为 $a^2r^{m+1}u$。下端通量差趋零：$m\ge1$ 时各项为 $O(r^{2m})$，$m=0$ 时 $v'=0$ 且 $ru'=O(r^2)$。上端因 $u(R)=0$，留下 $-R^{m+1}u'(R)=-aR^{m+1}J_m'(aR)$。除以 $a^2$ 再用式 (8.3) 即得结果。

对 $m>0$，固定 $r$ 时 $J_m(br)$ 随 $b\to0$ 趋于零，直接替换只给恒为零的第二解。由式 (4.5)，$b^{-m}J_m(br)\to r^m/(2^m m!)$，所以要先恢复非零首项的大小，才得到零频率的非平凡比较函数。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 用命题 9.1 的 $U,V,D$ 写核：$r\le s$ 时 $K_m(r,s)=U(r)V(s)/D$，$r\ge s$ 时 $K_m(r,s)=U(s)V(r)/D$。两者在 $r=s$ 取同一个值，通量的右极限减左极限为
$$
\frac{s(U(s)V'(s)-U'(s)V(s))}{D}=-1.
$$
其中 $D=2m$（$m\ge1$）或 $D=1$（$m=0$），两种都非零。靠近中心时 $r<s$，左支中的 $U(r)$ 是 $r^m$ 或 $1$，有界；在 $r=R$ 用右支的 $V(R)=0$。因此跳变出现在通量而不是函数值里。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 对幂函数 $\mathcal L_m r^p=(m^2-p^2)r^{p-2}$，故 $\mathcal L_m r^m=0$，$\mathcal L_m r^{m+2}=-4(m+1)r^m$。因此
$$
(G_m h)(r)=\frac{r^m(R^2-r^2)}{4(m+1)}.
$$
它满足中心有界和外边为零，且微分表达式确实等于 $h$；由命题 9.1 的唯一性认定。另有 $\|h\|_H^2=\int_0^R r^{2m+1}\,dr=R^{2m+2}/(2m+2)$。式 (9.5) 给出
$$
\|(I-P_N)G_m h\|_H\le
\frac{R^{m+3}}{j_{m,N+1}^2\sqrt{2m+2}}.
$$

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 将练习 8.5 用在 $a=j_{m,k}/R$，得内积 $\langle r^m,u_k\rangle=R^{m+2}J_{m+1}(j_{m,k})/j_{m,k}$。除以 $\|u_k\|_H^2=R^2J_{m+1}(j_{m,k})^2/2$，系数为
$$
c_k=\frac{2R^m}{j_{m,k}J_{m+1}(j_{m,k})}.
$$
Parseval 给出
$$
\frac{R^{2m+2}}{2m+2}
=\sum_{k\ge1}c_k^2\|u_k\|_H^2
=2R^{2m+2}\sum_{k\ge1}j_{m,k}^{-2},
$$
于是所求和为 $1/[4(m+1)]$。这个求和用到了完备性；若只有正交性，只能从 Bessel 不等式得到一个上界。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 以 $e_k=u_k/\|u_k\|_H$ 表示标准正交基，令 $\mu_k=R^2/j_{0,k}^2$。对固定 $0<r<R$，$K_0(r,\cdot)$ 在 $H$ 中，系数为 $\langle K_0(r,\cdot),e_k\rangle=(G_0 e_k)(r)=\mu_ke_k(r)$。由 Parseval，再对 $r$ 积分（平方项非负，可交换和与积分），得
$$
\iint_{(0,R)^2}K_0(r,s)^2r\,dr\,s\,ds
=\sum_{k\ge1}\mu_k^2.
$$
核对称，在 $0<r<s<R$ 上等于 $\log(R/s)$。左边因此为
$$
\int_0^R s^3\log^2(R/s)\,ds
=R^4\int_0^\infty e^{-4t}t^2dt=\frac{R^4}{32}.
$$
换元为 $s=Re^{-t}$，最后一式由两次分部积分得到。除以 $R^4$，即得 $\sum_k j_{0,k}^{-4}=1/32$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 在维数 $N+1$ 的 $E=\mathrm{span}\{u_1,\ldots,u_{N+1}\}$ 上，$A$ 的秩至多 $N$，故有单位向量 $f\in E$ 满足 $Af=0$。以标准正交特征向量展开 $f$，由 $\mu_1\ge\dots\ge\mu_{N+1}>0$ 得 $\|G_m f\|_H\ge\mu_{N+1}$，因此 $\|G_m-A\|\ge\mu_{N+1}$。对 $A=P_N G_m$，式 (9.5) 正给上界 $\mu_{N+1}$，单位化的 $u_{N+1}$ 又达到它。这也覆盖 $N=0$，此时最优近似是零算子，其误差是 $\|G_m\|$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $(1)_n=n!$，$(2)_n=(n+1)!$，故系数为 $1/(n+1)$。由几何级数在圆盘内逐项积分，$-\log(1-z)=\sum_{n=1}^\infty z^n/n$，对数取在 $z=0$ 值为零的解析分支。除以 $z$ 恰得到原级数；在零点常数项为一，相应的商有可去奇点且延伸值为一。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 递推中的比值为 $(n-3)(n+4)/(n+1)^2$。从 $u_0=1$ 起，得 $u_1=-12$、$u_2=30$、$u_3=-20$；在 $n=3$ 首次得到零，即 $u_4=0$。于是
$$
F(-3,4;1;z)=1-12z+30z^2-20z^3.
$$
代 $z=(1-x)/2$ 并展开后，常数项和二次项抵消，剩下 $(5x^3-3x)/2=P_3(x)$。这与多项式在 $x=1$ 的归一化值一也一致。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 此时 $1-c=-1/2$，移位后的第一个上参数是零，故 (10.4) 中的超几何函数恒等于一，第二支是 $z^{-1/2}$。它的导数是 $-\tfrac12 z^{-3/2}$、$\tfrac34 z^{-5/2}$。代入
$$
z(1-z)y''+(\tfrac32-\tfrac72 z)y'-y
$$
并提出 $z^{-3/2}$，括号为 $\tfrac34(1-z)-\tfrac12(\tfrac32-\tfrac72 z)-z=0$。但 $z^{-1/2}$ 沿正实轴在零点无界，不能解析延伸到零。因此它并不违反定理 10.1 的唯一性。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 方程为 $(1-z)(zy''+y')=0$，在 $(0,1)$ 上等价于 $(zy')'=0$。积分得 $y(z)=C_1+C_2\log z$，其中 $C_1,C_2$ 是常数。只有 $C_2=0$ 的解解析延伸到零。若直接把 $c=1$ 代入 (10.4) 的公式，幂因子变为一，移位参数恰回到原参数，所以得到的仍是第一支常数解；由非整数参数证明的线性独立性此时失效。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 在圆盘内逐项求导 $m$ 次后，$z^n$ 的系数为 $(a)_{n+m}(b)_{n+m}/[(c)_{n+m}n!]$。用 $(a)_{n+m}=(a)_m(a+m)_n$ 等三条分解，提出常数 $(a)_m(b)_m/(c)_m$，余下就是移位级数。对原假设下的 $c$，新参数 $c+m$ 也不是非正整数，故右侧总有定义。若原次数小于 $m$，则至少一个上参数是 $0,-1,\ldots,-(m-1)$，相应的初段上升阶乘为零，右端为零，与多项式求导结果一致；推导只分解分子，没有除掉这两个因子。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $N_{1,2}=1$，因此 $F(1,1;2;-1)=\int_0^1(1+t)^{-1}\,dt=\log2$。Pfaff 变换把 $-1$ 送到 $1/2$，并带前因子 $1/2$，故
$$
F(1,1;2;-1)=\tfrac12 F(1,1;2;1/2)=\tfrac12\cdot2\log2 .
$$
$z=-1$ 不在 $|z|<1$ 内，所以圆盘内的逐项操作不能直接证明边界的级数表示。这一特例的边界级数另可用交错级数判别证收敛；这里的积分与变换证明不需要先做该步。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 原参数差量 $4-1-2=1$，Gauss 公式给 $\Gamma(4)\Gamma(1)/[\Gamma(3)\Gamma(2)]=3$。导数是 $\tfrac12F(2,3;5;z)$，其差量为零，且 $N_{3,5}=\Gamma(5)/[\Gamma(3)\Gamma(2)]=12$，故
$$
\frac{d}{dz}F(1,2;4;z)=6\log\frac{1}{1-z}+O(1).
$$
函数本身可连续延伸到 $1$。对区间 $[z,1]$ 应用均值定理，左差商等于某个 $\zeta\in(z,1)$ 处的导数。随 $z\uparrow1$，$\zeta$ 也趋于一，导数趋于正无穷，故没有有限左导数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** Euler 变换给 $F(3,1;2;z)=(1-z)^{-2}F(-1,1;2;z)$。后者的级数仅两项，等于 $1-z/2$，所以形式是 $(1-z/2)/(1-z)^2$。另一方面，原参数差量 $\Delta=-2$，定理 11.2 给发散阶 $(1-z)^{-2}$，系数 $\Gamma(2)\Gamma(2)/[\Gamma(3)\Gamma(1)]=1/2$。有理式的分子在 $z=1$ 正好趋于 $1/2$，两种计算一致。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 这里 Beta 权恒为一，故
$$
F(-\tfrac12,1;2;z)=\int_0^1\sqrt{1-zt}\,dt
=\frac{2}{3z}\bigl(1-(1-z)^{3/2}\bigr)\quad(z<1,\ z\ne0).
$$
在 $z=0$，积分直接给一；右边也因分子的导数趋于 $3/2$ 给同一个可去值。$z\uparrow1$ 时所得极限为 $2/3$。Gauss 公式用 $\Delta=3/2$ 得 $\Gamma(2)\Gamma(3/2)/[\Gamma(5/2)\Gamma(1)]=2/3$；两个计算都允许上参数 $a$ 是负的非整数。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 令 $T_\eta$ 具有归一化权 $t^{b-1}(1-t)^{\eta-1}/B(b,\eta)$。由 Beta 矩式，$\mathbb E(1-T_\eta)=1-b/(b+\eta)=\eta/(b+\eta)$。于是对每个 $\delta>0$，
$$
\mathbb P(T_\eta\le1-\delta)\le \frac{\eta}{(b+\eta)\delta}.
$$
固定的 $f(t)=(1-zt)^{-a}$ 在 $[0,1]$ 上连续有界。在 $1-\delta\le t\le1$ 上它与 $f(1)$ 相差至多其连续模量，在其余部分的平均误差不超过 $2\|f\|_\infty\eta/((b+\eta)\delta)$。先令 $\eta\downarrow0$ 再令 $\delta\downarrow0$，即得积分极限 $f(1)=(1-z)^{-a}$。当 $c=b>0$，圆盘内级数中的 $(b)_n/(c)_n$ 可直接消掉，余下的二项级数在 $-1<z<1$ 正是同一个函数。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

在 (12.3) 中保留两项，得
$$
P_1^{(\alpha,\beta)}(x)
=\tfrac12\bigl[(1+\alpha)(x+1)+(1+\beta)(x-1)\bigr]
=\tfrac12\bigl[(\alpha-\beta)+(\alpha+\beta+2)x\bigr].
$$
因 $\alpha+\beta+2>0$，它只有一个零点 $(\beta-\alpha)/(\alpha+\beta+2)$。对常数 $1$ 的正交性说明 $\int wP_1=0$；将上面的表达式代入，除以 $\int w>0$，可得 $\int xw/\int w$ 就是该零点。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

在 (12.1) 中先把求导变量写作 $y$，再令 $y=-x$。分母 $w(-x)$ 交换 $\alpha,\beta$；$w_n(-x)=(1-x)^{n+\beta}(1+x)^{n+\alpha}$ 也交换两者。因 $\left.\mathrm d^n/\mathrm dy^n\right|_{y=-x}$ 作用在 $w_n$ 上相当于对 $w_n(-x)$ 作 $(-1)^n\mathrm d^n/\mathrm dx^n$，得到
$$
P_n^{(\alpha,\beta)}(-x)=(-1)^nP_n^{(\beta,\alpha)}(x).
$$
$\alpha=\beta$ 时，偶数 $n$ 给偶多项式，奇数 $n$ 给奇多项式。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

(12.3) 的三项为
$$
P_2(x)=\tfrac14\bigl[3(x+1)^2+6(x-1)(x+1)+(x-1)^2\bigr]
      =\tfrac12(5x^2+2x-1).
$$
由 (12.4)，$h_2=2^2\binom 52 B(4,3)=4\cdot10/60=2/3$。不借正交性而直接展开，有
$$
(1-x)P_2(x)=\tfrac12(-5x^3+3x^2+3x-1),
$$
其中奇次项积分为零，偶次项给 $\frac12(3\cdot 2/3-2)=0$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

比较有限级数的系数有
$$
\frac{\mathrm d}{\mathrm dz} {}_2F_1(a,b;c;z)
=\frac{ab}{c}{}_2F_1(a+1,b+1;c+1;z)
$$
（这里 $a=-n$，且分母参数均为正）。在 (12.6) 中用 $\mathrm dz/\mathrm dx=-1/2$，可得
$$
\frac{\mathrm d}{\mathrm dx}P_n^{(\alpha,\beta)}
=\binom{n+\alpha}{n}
  \frac{n(n+\alpha+\beta+1)}{2(\alpha+1)}
  {}_2F_1(1-n,n+\alpha+\beta+2;\alpha+2;z).
$$
右端的有限级数正是 $P_{n-1}^{(\alpha+1,\beta+1)}$ 所用的级数，其端点因子为 $\binom{n+\alpha}{n-1}$。代入
$\binom{n+\alpha}{n}/\binom{n+\alpha}{n-1}=(\alpha+1)/n$，即得题设公式。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

$P_0=1$，(12.4) 直接给 $h_0=B(1/2,1/2)$。另一方面，$x=\cos\theta$ 把积分变成
$$
\int_{-1}^1\frac{\mathrm dx}{\sqrt{1-x^2}}
=\int_0^\pi\mathrm d\theta=\pi .
$$
若把下降积改写为 Gamma 比值并化简，常见分母含 $(2n+\alpha+\beta+1)\Gamma(n+\alpha+\beta+1)$。此处它形式上是 $0\cdot\Gamma(0)$，并非一个可代数值；直接代入失去意义。先约成 $\Gamma(n+\alpha+\beta+2)$ 才找回这个值；Beta 与有限下降积的式 (12.4) 在这里可直接使用。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

均匀权下 $p_2=x^2-1/3$，因为它与 $1,x$ 的两个内积均为零。节点为 $\pm1/\sqrt3$，因精确积分 $x$，两权相同；再积分 $1$，得两权均为 $1$。取 $f=x^4$，实际误差为 $2/5-2/9=8/45$。由于 $f^{(4)}=4!$，(13.2) 给
$$
\int_{-1}^1(x^2-1/3)^2\,\mathrm dx=2/5-4/9+2/9=8/45 .
$$

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

$\ell_i$ 次数小于 $n$，故可写 $\ell_i=\sum_{j=0}^{n-1}c_jP_j$。正交性给
$$
c_jh_j=\int w\ell_iP_j=W_iP_j(x_i),
$$
其中第二步用 $\ell_iP_j$ 次数至多 $2n-2$ 和 $\ell_i(x_k)=0$（$k\ne i$）。在 $x_i$ 处代入 $\ell_i(x_i)=1$ 得 $1=W_i\sum_{j<n}P_j(x_i)^2/h_j$。因 $W_i>0$，可除以它。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

节点是 $P_1$ 的零点 $(\beta-\alpha)/(\alpha+\beta+2)$，权等于 $\int w=2^{\alpha+\beta+1}B(\alpha+1,\beta+1)$（在积分中令 $x=1-2t$）。当 $\alpha=1,\beta=0$，节点为 $-1/3$，权为 $2$，所以公式对 $1,x$ 分别给 $2,-2/3$。直接比较，
$$
\int_{-1}^1(1-x)\,\mathrm dx=2,\qquad
\int_{-1}^1x(1-x)\,\mathrm dx=-2/3,
$$
与公式一致。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

由 Rodrigues 式（或 (12.3) 展开）得 $P_3=(5x^3-3x)/2$，节点为 $0,\pm\sqrt{3/5}$。权和节点反射后仍是同一个 Gauss 公式（定理 13.2 的唯一性），故两侧权相同，记为 $W$，中心权记为 $W_0$。对 $x^2$ 精确给 $2W(3/5)=2/3$，故 $W=5/9$；对 $1$ 精确给 $W_0=2-2W=8/9$。对 $x^4$，求积给 $2(5/9)(3/5)^2=2/5$，正是积分。任意奇次幂的积分为零；节点的两侧值相反且权相同，中心为零，故求积也为零。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

由于 $p_n$ 首一，$R=x^{2n}-p_n^2$ 的次数至多 $2n-1$，故它被公式精确积分；也因 $p_n(x_i)=0$，$p_n^2$ 的求积和为零。因此 $x^{2n}$ 的误差等于 $p_n^2$ 的误差，即 $\int p_n^2w$。若首项为 $ax^{2n}$，其与 $ax^{2n}$ 的差是低次多项式，故误差乘以 $a$；当 $a<0$ 时误差相应变号。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解 14.1。** 确定内点时用新权 $(1-x^2)(1+x)$。它的零阶矩是 $4/3$；一阶矩等于 $\int_{-1}^1 (x^2-x^4)\,\mathrm dx=4/15$，故内点为 $1/5$。设左、中、右权分别为 $u,v,z$。按实际权 $w=1+x$，前三个矩依次为 $2,2/3,2/3$，所以
$$
u+v+z=2,\qquad -u+\tfrac15v+z=\tfrac23,\qquad u+\tfrac1{25}v+z=\tfrac23.
$$
第一式减第三式得 $v=25/18$，由第二式得 $z-u=7/18$，故 $u=1/9,\ z=1/2$。三次项给 $Q(x^3)=7/18+(25/18)\cdot1/125=2/5=I(x^3)$。四次项则给 $Q(x^4)=11/18+(25/18)\cdot1/625=46/75$，而 $I(x^4)=2/5$，故误差是 $-16/75$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解 14.2。** 用新权 $(1+x)(1-x)=1-x^2$ 选点，均值坐标是 $0$，故节点为 $-1,0$。实际权 $w=1-x$ 的零阶和一阶矩为 $2,-2/3$，所以两个权分别为 $2/3,4/3$。容易核对 $Q(x^2)=2/3=I(x^2)$。现在 $Q(x^3)=-2/3$，而 $I(x^3)=-2/5$，故 $I(x^3)-Q(x^3)=4/15$。用 (14.2) 核对：$M=3$，左端的 $\varepsilon_B=1$，$f^{(3)}/3!=1$ 且 $p_1=x$，于是误差为 $\int_{-1}^1 (1-x^2)x^2\,\mathrm dx=2/3-2/5=4/15$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解 14.3。** 均匀权的三点 Gauss 节点为 $0,\pm\sqrt{3/5}$，权重分别为 $8/9,5/9,5/9$；三点 Lobatto 节点为 $0,\pm1$，权重分别为 $4/3,1/3,1/3$。Gauss 误差由 $f^{(6)}>0$ 乘一个正系数，Lobatto 的误差由 $f^{(4)}>0$ 乘一个负系数。因此
$$
\frac89+\frac{10}{9}\cosh\sqrt{\frac35}
\;<\; e-e^{-1}\;<\; \frac43+\frac23\cosh(1).
$$
正权重仅说明各个节点值增大时求积值也增大；它没有比较离开节点后真实函数与插值余项的符号。事实上换成 $-e^x$，权重不变，但上述两种方法作为下、上界的方向对换。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解 14.4。** 设 $c=(A+B)/2,\ J=(B-A)/2$，取 $g(t)=f(c+Jt)$。有 $\int_A^Bf=J\int_{-1}^1g$，相应求积为 $(B-A)(f(A)+4f(c)+f(B))/6$。在 (14.2) 中取 $M=4,p_1(t)=t$，则 $\int (1-t^2)t^2\,\mathrm dt=4/15$、$\varepsilon_B=-1$，故真实积分减求积为
$$
-J\frac{g^{(4)}(\xi)}{4!}\frac4{15}
=-\frac{(B-A)^5}{2880} f^{(4)}(c+J\xi).
$$
在 $[0,2]$ 上用 $f(x)=x^4$，精确积分为 $32/5$，求积为 $20/3$，差为 $-4/15$；误差式给 $-2^5\cdot24/2880=-4/15$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解 14.5。** 设权为 $u,v,z$。按 $1,x,x^2$ 的积分，
$$
u+v+z=2,\quad z-u=-rv,\quad u+r^2v+z=2/3 .
$$
消去 $u+z$ 得 $v=4/[3(1-r^2)]$；其余两个权为
$$
u=1-\tfrac12(1-r)v=\frac{1+3r}{3(1+r)},\qquad
z=1-\tfrac12(1+r)v=\frac{1-3r}{3(1-r)} .
$$
中间权始终正，两个端点权都严格正恰当且仅当 $-1/3<r<1/3$，等号会令一个端点的权为零。三次项的求积为 $z-u+r^3v=(r^3-r)v=-4r/3$，而积分为零，故误差 $4r/3$。所有二次及以下已精确，能再准确一阶当且仅当 $r=0$。这也给出了“权重全正，却错过最佳次数”的例子，如 $r=1/4$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** $P_3=(5x^3-3x)/2$，内点为 $\pm1/\sqrt5$，在内点 $P_3(x)=-x$，在两端的平方为 $1$。按 (15.2)，两内点各权 $5/6$，两个端点各权 $1/6$。因此
$$
Q(x^{2j})=\tfrac13+\tfrac53\cdot5^{-j}.
$$
取 $j=1,2,3$ 得 $2/3,2/5,26/75$。前两项等于精确值；第三项的精确值为 $2/7$，误差 $2/7-26/75=-32/525$，说明这个公式不做到第六次。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** 节点基为 $\ell_0=x(x-1)/2,\ \ell_1=1-x^2,\ \ell_2=x(x+1)/2$。求导后在 $-1,0,1$ 处依次取值，并将基函数的乘积积分，得到
$$
D=
\begin{pmatrix}
-3/2&2&-1/2\\
-1/2&0&1/2\\
1/2&-2&3/2
\end{pmatrix},
\qquad
M=\frac1{15}
\begin{pmatrix}
4&2&-1\\
2&16&2\\
-1&2&4
\end{pmatrix}.
$$
例如 $M_{01}=\tfrac12\int_{-1}^1(x^2-x)(1-x^2)\,\mathrm dx=2/15$，$M_{02}=\tfrac14\int_{-1}^1(x^4-x^2)\,\mathrm dx=-1/15$；对称与同样的幂积分给出其余项。刚度的条目用 $\ell_i'\ell_j'$ 计算，例如 $K_{00}=\int(x-1/2)^2=7/6$，$K_{01}=\int(x-1/2)(-2x)=-4/3$，$K_{02}=\int(x^2-1/4)=1/6$，$K_{11}=\int4x^2=8/3$。最后
$$
K=\frac16
\begin{pmatrix}
7&-8&1\\
-8&16&-8\\
1&-8&7
\end{pmatrix}
=D^\mathsf T\operatorname{diag}(1/3,4/3,1/3)D .
$$
末式也可不靠逐项乘法：每个 $\ell_i'\ell_j'$ 至多二次，节点求积逐项给出同一个积分。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 由 (15.3)，两种内积的差是 $(h_N-\gamma_N)a_Nb_N$，前因子非零。因此两种内积相等恰当且仅当 $a_N b_N=0$，也就是至少一个多项式次数低于 $N$（零多项式也满足）。对 $u=v\ne0$，上界取等恰当且仅当 $a_N=0$。若比较下界，把精确平方范数减去 $r=N/(2N+1)$ 倍节点平方范数，所得是 $(1-r)\sum_{k<N} h_k a_k^2$，因为最高模态的差已经抵消。故下界取等恰当且仅当其余模态全为零，即 $u$ 是 $P_N$ 的一个非零倍数。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 此时 $a u v'=2x^3+x^4$，奇次项在精确积分与对称节点求积下都消失；剩下 $x^4$ 给出精确积分 $2/5$、求积 $2/3$。另一个乘积是 $a u'v'=4x^2+2x^3$，两种算法都得到 $8/3$。区分它们的是次数：前者到了四次而规则只保证精确到三次；后者没有超过三次。对一般 $N\ge1$，当 $u,v$ 至多 $N$ 次、$a$ 至多一次时，$a u'v'$ 至多 $1+(N-1)+(N-1)=2N-1$ 次，必定精确。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** 置 $\alpha=(h_N-\gamma_N)/\gamma_N^2$。因为 $z=Wp$、$z^\mathsf T p=\gamma_N$，有
$$
MW^{-1}=I+\alpha zp^\mathsf T,\qquad Mp=(1+\alpha\gamma_N)z.
$$
故 $M(W^{-1}+c pp^\mathsf T)=I$ 的系数条件是 $\alpha+c(1+\alpha\gamma_N)=0$。而 $1+\alpha\gamma_N=h_N/\gamma_N>0$，从而 $c=1/h_N-1/\gamma_N=(N+1)/2$。在 $N=1$ 时 $p=(-1,1)^\mathsf T$、$W=I$，代入得
$$
M=\frac13\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
M^{-1}=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
直接相乘，两条对角线条目都是 $(4-1)/3=1$，其余均为 $0$。

</div>


## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 分别对 $x^\alpha e^{-x}$ 不求导、对 $x^{\alpha+1}e^{-x}$ 求一次导、对 $x^{\alpha+2}e^{-x}$ 求两次导，再乘前置因子，得
$$
L_0^\alpha=1,\qquad L_1^\alpha=\alpha+1-x,\qquad
L_2^\alpha=\tfrac12[x^2-2(\alpha+2)x+(\alpha+2)(\alpha+1)] .
$$
由 Gamma 递推，最后的常数正是 $\Gamma(\alpha+3)/(2\Gamma(\alpha+1))$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 对 $\deg p\le n-2$，用 $w_{\alpha+1}=xw_\alpha$ 分部一次，得
$$
\int (L_n^\alpha)'p w_{\alpha+1}
=-\int L_n^\alpha[x p'+(\alpha+1-x)p]w_\alpha=0 .
$$
边界项因 $x w_\alpha$ 消失；括号次数小于 $n$。因此导数是参数 $\alpha+1$ 的 $n-1$ 次正交多项式的倍数。比较最高项 $(-1)^n/(n-1)!$ 和 $(-1)^{n-1}/(n-1)!$ 得倍数 $-1$；$n=1$ 时只需比较常数。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 将 $n$ 次导数在积分内移到 $e^{-s x}$ 上，分部符号与 $(-s)^n$ 相消；和正文相同的端点估计保证无边界项。再令 $y=(1+s)x$，得到
$$
\frac{\Gamma(n+\alpha+1)}{n!}\frac{s^n}{(1+s)^{n+\alpha+1}}.
$$
$s=0$ 时，$n=0$ 给 $\Gamma(\alpha+1)$；$n>0$ 给零，亦可由与常数正交得到。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 除以范数平方后，级数 $e^{-sx}=\sum_{n\ge0}c_nL_n^\alpha(x)$ 在加权 $L^2$ 意义下的系数为 $c_n=s^n/(1+s)^{n+\alpha+1}$。记 $q=s^2/(1+s)^2<1$，由广义二项式级数，
$$
\sum_{n\ge0}|c_n|^2\frac{\Gamma(n+\alpha+1)}{n!}
=\frac{\Gamma(\alpha+1)}{(1+s)^{2\alpha+2}}(1-q)^{-\alpha-1}
=\frac{\Gamma(\alpha+1)}{(1+2s)^{\alpha+1}} .
$$
这等于换元 $(1+2s)x=y$ 算得的 $\int_0^\infty e^{-2sx}w_\alpha(x)\,dx$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 与 $L_j^\alpha$（$j\le n-2$）的内积为零，因为可把 $x$ 移到 $L_j^\alpha$ 一侧。于是只可能出现阶数 $n+1,n,n-1$。最高项比较给 $L_{n+1}^\alpha$ 的系数 $-(n+1)$；再用 Leibniz 展开中 $L_n^\alpha$ 的次高系数 $(-1)^{n-1}(n+\alpha)/(n-1)!$，得到本阶系数 $2n+\alpha+1$。最后用 $\langle xL_n,L_{n-1}\rangle=\langle L_n,xL_{n-1}\rangle=-n\|L_n\|^2$，除以 $\|L_{n-1}\|^2$ 得系数 $-(n+\alpha)$。$n=0$ 时由 $L_1^\alpha=\alpha+1-x$ 直接核对（无 $L_{-1}$ 项）。因此所求积分为 $(2n+\alpha+1)\Gamma(n+\alpha+1)/n!$。

</div>


## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** $h_0'=-xh_0$，故 $h_1=a^*h_0=\sqrt2 xh_0$。作用第二次再除以 $\sqrt2$，得 $h_2=(2x^2-1)h_0/\sqrt2$。直接算 $(x+\partial_x)h_2/\sqrt2=2x h_0=\sqrt2\,h_1$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** $L_2^{-1/2}(y)=\tfrac12(y^2-3y+3/4)$，定理 17.2 给 $H_4(x)=32L_2^{-1/2}(x^2)=16x^4-48x^2+12$。用 $y=x^2$ 将全线平方积分变成 $32^2$ 倍 Laguerre 范数平方，即
$$
32^2\frac{\Gamma(5/2)}{2!}=384\sqrt\pi=2^4\,4!\sqrt\pi .
$$

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 各阶系数一次乘 $(-i)^n$，得 $\mathcal Ff=h_0-2i h_1+h_2$。再乘一次得 $\mathcal F^2 f=h_0-2h_1-h_2$，这正是按 $h_n(-x)=(-1)^n h_n(x)$ 代入的结果。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** $x=(a+a^*)/\sqrt2$，所以 $x h_n=(\sqrt n\,h_{n-1}+\sqrt{n+1}\,h_{n+1})/\sqrt2$，在零阶忽略第一项。两项正交，故 $\|x h_n\|_2^2=[n+(n+1)]/2=n+1/2$，正是所求积分。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 分部积分给积分等于 $\langle\mathcal A f,f\rangle$，再以 $\mathcal A=2a^*a+I$ 写成 $2\|af\|_2^2+\|f\|_2^2$。等号当且仅当 $af=0$，即 $f'+xf=0$。此方程全部解是 $f(x)=c e^{-x^2/2}$，含 $c=0$，它们都在 Schwartz 类，故等号条件完备。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解答 18.1。** 将 $x^{-\nu}$ 乘入 Poisson 公式，由可积权控制指数，令 $x\downarrow0$。积分值趋于 $B(1/2,\lambda)=\sqrt\pi\Gamma(\lambda)/\Gamma(\nu+1)$，所以所求极限为 $2^{-\nu}/\Gamma(\nu+1)>0$。当 $\nu<0$，$x^\nu$ 随 $x\downarrow0$ 发散，因此 $J_\nu(x)$ 本身也发散；归一化的量有限不能代替原函数有限。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 由 Gamma 积分，精确值为 $\Gamma(\lambda)(1+ix)^{-\lambda}+c\Gamma(\lambda+1)(1+ix)^{-\lambda-1}$。按 $(ix)^{-1}$ 展开得
$$
\Gamma(\lambda)(ix)^{-\lambda}
+(c-1)\Gamma(\lambda+1)(ix)^{-\lambda-1}+O(x^{-\lambda-2}).
$$
$(1+cs)e^{-s}$ 的首两项为 $1+(c-1)s$，且 $(ix)^{-a}=e^{-i\pi a/2}x^{-a}$，与引理相同。引理虽对紧支撑写作，而这个模型指数衰减，其分部积分的远端估计同样成立，或者可直接用精确值完成核验。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** 将 $\nu=1/2$ 和 $J_{1/2}=\sqrt{2/(\pi x)}\sin x$ 代入 $J_{\nu+1}=\nu J_\nu/x-J_\nu'$，得到
$$
J_{3/2}(x)=\sqrt{\frac2{\pi x}}\left(\frac{\sin x}{x}-\cos x\right).
$$
此阶的 $\omega=x-\pi$，余弦为 $-\cos x$，正弦为 $-\sin x$；$A_1=1$、$A_2=0$，故完全相同。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解答 18.4。** 记 $H_{3/2}=\sin x/x-\cos x$，取 $H_{5/2}=(2/x)H_{3/2}-H_{3/2}'$，从而
$$
H_{5/2}(x)=\left(3/x^2-1\right)\sin x-\frac3x\cos x.
$$
在 $\omega=x-3\pi/2$ 时，$\cos\omega=-\sin x$、$\sin\omega=\cos x$。且 $A_1=A_2=3$，正好重现三个项。这个等式对所有正 $x$ 精确成立，故余项不是只比 $x^{-3}$ 小，而是该阶的这组项覆盖了全部函数。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解答 18.5。** 定理给 $H_\nu=\cos\omega_\nu+O(x^{-1})$ 和 $H_\nu'=-\sin\omega_\nu+O(x^{-1})$，平方后各交叉余项为 $O(x^{-1})$，两主项平方和为 $1$。这个绝对误差不能均匀除以接近零的余弦。举 $\nu=3/2$：$H_{3/2}/\cos(x-\pi)=1-\tan x/x$，在 $x_k=\pi/2+k\pi+(\pi/2+k\pi)^{-2}$ 处，$\tan x_k$ 的模按 $x_k^2$ 长，比例不趋于 $1$。这不与绝对误差结论冲突。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** $m=0$ 有 $b_{0,k}=(k-1/4)\pi$、$A_1(0)=-1/8$，所以 $j_{0,k}=b_{0,k}+1/(8b_{0,k})+O(k^{-3})$，对充分大 $k$ 位于右侧。$m=1$ 有 $b_{1,k}=(k+1/4)\pi$、$A_1(1)=3/8$，所以 $j_{1,k}=b_{1,k}-3/(8b_{1,k})+O(k^{-3})$，对充分大 $k$ 位于左侧。余项比第一修正小两阶，故这些偏移方向最终明确。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** $\cos x=0$ 时 $H_{3/2}$ 不为零，其他正根满足 $\tan x=x$。在 $(0,\pi/2)$ 中 $\tan x-x$ 自零严格增大，因导数为 $\tan^2x$，所以没有正根。$\tan x$ 为负的半格也没有正根。对每个整数 $k\ge1$，在 $(k\pi,k\pi+\pi/2)$ 上左端 $\tan x-x$ 为负、右侧趋无穷且严格增大，故恰一根，第 $k$ 根就在此格。设 $b=k\pi+\pi/2$，$d=b-j>0$，方程为 $\cot d=b-d$。当 $k$ 大，$\cot d$ 必大而 $d=O(1/b)$；代入 $\cot d=d^{-1}+O(d)$ 得 $bd=1+O(b^{-2})$，故 $j=b-1/b+O(b^{-3})$。和定理的 $A_1(3/2)=1$ 一致。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 定理给 $j_{\nu,k}=k\pi+O_\nu(1)$，所以 $j_{\nu,k}\le X<j_{\nu,k+1}$ 时，$k=X/\pi+O_\nu(1)$。若 $X$ 总离各个 $b_{\nu,k}$ 至少 $\eta_0>0$，则足够大后随 $X$ 比较的远处各根偏移都小于 $\eta_0$，不可能跨过 $X$；较低的有限根和其中心也都已小于 $X$。因此这时真根数等于正下标中心中不超过 $X$ 的数目，即 $\lfloor X/\pi-\nu/2+1/4\rfloor$。贴着中心取值时不能不核对根的偏侧。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** 常数校正为 $-2A_1(m)/R^2$。在 $m=0$ 时是 $1/(4R^2)$，在 $m=1$ 时是 $-3/(4R^2)$，各有 $O(k^{-2})/R^2$ 的后续误差。因为首项 $b_{m,k}^2/R^2$ 按 $k^2/R^2$ 增长，拿它作分母，所问相对误差是 $O(k^{-2})$。这和绝对误差的常数校正并不矛盾。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** $j=b+O(b^{-1})$ 蕴含 $j/b=1+O(b^{-2})$，所以 $j^{-1}=b^{-1}(1+O(b^{-2}))$。乘上原范数中的 $1+O(k^{-2})$ 不改变相对误差阶，因此所述替换成立。令归一倍数为平方范数的逆平方根，就得到
$$
\frac{\sqrt{\pi b_{m,k}}}{R}\bigl(1+O(k^{-2})\bigr).
$$
这只归一了径向积分，若还给二维模态乘角向函数，完整归一需再纳入角积分。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解答 20.1。** 比较 $x^n$ 的系数，得到 $(n+2)(n+1)a_{n+2}=a_{n-1}$（定义 $a_{-1}=0$）。所以 $a_2=0$，相距三阶的递推又使 $a_5,a_8,\ldots$ 都为零。逐项得到
$$
\operatorname{Ai}(x)=a_0+a_1x+\frac{a_0}{6}x^3
   +\frac{a_1}{12}x^4+\frac{a_0}{180}x^6+O(x^7).
$$
另外两条次数链分别从 $a_0,a_1$ 开始，说明仅求递推不能选择哪一个解在右端衰减。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解答 20.2。** 对 $t^p$、$p=0,1$，上下两条射线相反的方向使积分的系数差为 $2i\sin((p+1)\pi/3)$，实径向积分为
$$
\int_0^\infty r^p e^{-r^3/3}dr
=3^{(p-2)/3}\Gamma((p+1)/3)
$$
（令 $s=r^3/3$）。求一阶导数另有符号 $-$。因此
$$
\operatorname{Ai}(0)=\frac{\sqrt3\,3^{-2/3}}{2\pi}\Gamma(1/3)>0,\qquad
\operatorname{Ai}'(0)=-\frac{\sqrt3\,3^{-1/3}}{2\pi}\Gamma(2/3)<0 .
$$
两个 Gamma 值由正实积分定义均为正。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解答 20.3。** 以 $D(x)=x^{-1/4}e^{-2x^{3/2}/3}/(2\sqrt\pi)>0$ 表示正鞍点的首项。上界 $\cos v\le1$ 直接给 $\operatorname{Ai}(x)\le D(x)$。在下界中将 $v=x^{-3/4}u^3/3$ 代入，二次项的高斯平均是 $5/(48x^{3/2})$，所以
$$
 D(x)\left(1-\frac5{48x^{3/2}}\right)\le\operatorname{Ai}(x)\le D(x),
 \qquad x>0 .
$$
左侧界在 $x>(5/48)^{2/3}$ 时严格为正，不能仅靠这一正下界覆盖更靠近零的范围；整个半轴的正性要用推论 20.3 的能量积分。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解答 20.4。** 令 $h=x^{-3/4}$，把积分除以 $\sqrt\pi$ 后看成高斯加权平均。余弦余项的模由 $h^4|u|^{12}/(24\cdot3^4)$ 控制；$hu\sin(hu^3/3)$ 减主项后的模由 $h^4|u|^{10}/(6\cdot3^3)$ 控制。利用递推平均 $\mathbb E u^{2j}=(2j-1)\mathbb E u^{2j-2}/2$，两条件的积分常数分别是
$$
\frac{10395}{64\cdot1944}=\frac{385}{4608},\qquad
\frac{945}{32\cdot162}=\frac{35}{192}.
$$
故一个绝对误差上界为 $(1225/4608)x^{-3}$；由全轴的 Taylor 界推出，对 $x>0$ 都有效，只是在小 $x$ 不紧。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解答 20.5。** 首项之比是 $-\sqrt x$。设 $h=x^{-3/2}$，括号之比为
$$
\frac{1+7h/48+O(h^2)}{1-5h/48+O(h^2)}
=1+h/4+O(h^2),
$$
因为分母趋一，可按倒数展开，乘回得到 $-\sqrt x-1/(4x)+O(x^{-5/2})$。一个函数的大小余项不控制其导数，例如 $x^{-3}\sin(x^5)=O(x^{-3})$，但导数中有 $5x\cos(x^5)$。因此此处导数的界来自对原积分求导后重新估计，而非对第一式的误差猜测。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解答 21.1。** 展开 $(u-1)^2(u+2)=u^3-3u+2$ 与 $(u+1)^2(u-2)=u^3-3u-2$，即对 $\phi(1)=-2/3$ 与 $\phi(-1)=2/3$ 的二次化。令 $v$ 为正文相应的带符号平方根，两处都有 $dv/du=1$ 在驻点取到，因此 $du/dv=1$。振幅 $1$ 给两处均为一，振幅 $u$ 给两处分别为 $+1,-1$。两边的相位互为共轭，所以前者相加给余弦，后者相减给 $2i$ 倍正弦；乘导数的 $-i$ 后才成为实量。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解答 21.2。** 由于 $d\theta/dX=\sqrt X$ 且 $d\,\operatorname{Ai}(-X)/dX=-\operatorname{Ai}'(-X)$，
$$
\frac{dF}{d\theta}=\frac{F}{4X^{3/2}}
 -\sqrt\pi X^{-1/4}\operatorname{Ai}'(-X)
=\cos\theta+O(X^{-3/2}).
$$
另有 $F=\sin\theta+O(X^{-3/2})$。在两个边端 $k\pi\pm\pi/4$，正弦符号相反且绝对值为 $1/\sqrt2$，所以充分大时有零点。整个窗口的余弦具有固定符号且模至少 $1/\sqrt2$，导数同号，故零点唯一。在该点 $|\sin\theta|=O(X^{-3/2})$，而窗口内 $|\sin\theta|\ge 2|\theta-k\pi|/\pi$，从而相位误差为 $O(X^{-3/2})$。令 $\widehat X_k=(3\pi(k-1/4)/2)^{2/3}$，它满足 $\theta(\widehat X_k)=k\pi$ 且与零点 $X$ 可比；由 $d\theta/dX=\sqrt X$ 和中值定理得 $|X-\widehat X_k|=O(\widehat X_k^{-2})$。这只按充分远处的相位窗标号，不声称从第一个零点开始全局编号。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解答 21.3。** 置 $s=\alpha^{1/3}(x-x_*)/\varepsilon^{2/3}$，消去两侧共同尺度后得 Airy 方程，所以选 $y=\operatorname{Ai}(s)$。右侧首个振幅因子是 $\varepsilon^{1/6}\alpha^{-1/12}(x-x_*)^{-1/4}/(2\sqrt\pi)$，乘指数 $\exp(-2\sqrt\alpha(x-x_*)^{3/2}/(3\varepsilon))$；左侧振幅因子为 $\varepsilon^{1/6}\alpha^{-1/12}|x-x_*|^{-1/4}/\sqrt\pi$，乘正弦，其相位为 $2\sqrt\alpha|x-x_*|^{3/2}/(3\varepsilon)+\pi/4$。适用尺度是 $|x-x_*|\gg\varepsilon^{2/3}\alpha^{-1/3}$，不要在转折点把发散的 $|x-x_*|^{-1/4}$ 当作真实解的大小。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解答 21.4。** 归一后 $y(x)=\operatorname{Ai}(x/\varepsilon^{2/3})/\operatorname{Ai}(0)$。由练习 20.2 的 Gamma 值，链式法则给
$$
y'(0)=\varepsilon^{-2/3}\frac{\operatorname{Ai}'(0)}{\operatorname{Ai}(0)}
=-3^{1/3}\frac{\Gamma(2/3)}{\Gamma(1/3)}\,\varepsilon^{-2/3}.
$$
比例常数独立于 $\varepsilon$，所以斜率为负，绝对值按 $\varepsilon^{-2/3}$ 增大，而解值在原点一直为一。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解答 21.5。** 相邻零点之间 $u$ 不为零且符号固定。方程 $u''(X)=-Xu(X)$ 在该开区间内处处严格同号（与 $u$ 反号），故 $u'$ 严格单调。端点的值都为零，Rolle 定理保证至少一个临界点，单调性保证至多一个。充分远时，练习 21.2 给相邻相位窗各一个零点，而窗外 $|\sin\theta|\ge1/\sqrt2$、误差趋零，故没有其它夹在中间的零点。临界点处由导数式有 $\cos\theta=O(X^{-3/2})$；在两相邻零点间只能靠近中间的余弦零点，故 $\theta=(k+1/2)\pi+O(X^{-3/2})$，其中两零点分别靠近 $k\pi,(k+1)\pi$。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 设前、后指数的级数下标为 $r,j$，相位为 $e^{i(r-j)\theta}$，故第 $n$ 格需 $r=n+j$。所得系数为
$$
\sum_{j=0}^{\infty}\frac{(-1)^j(x/2)^{n+2j}}{(n+j)!j!}
=\frac{(x/2)^n}{n!}-\frac{(x/2)^{n+2}}{(n+1)!}+O(x^{n+4}).
$$
在积分里 $e^{i(x\sin\theta-n\theta)}$ 与将 $\theta$ 换成 $-\theta$ 后的表达互为共轭，所以虚部抵消、实部两半相同。原来的 $1/(2\pi)$ 乘二，即为 (22.1) 的 $1/\pi$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 对 $\theta\ge U n^{-1/3}$，有 $n\theta^2/\pi^2\ge U^2 n^{1/3}/\pi^2>2n^{1/3}$。因此
$$
\Phi'\ge 2n\theta^2/\pi^2-2n^{1/3}
>n\theta^2/\pi^2 .
$$
而所给比值导数的分子 $n\cos\theta-(n+s n^{1/3})\le -2n\theta^2/\pi^2+2n^{1/3}<0$。单调性令其总变差不超过起点值，分部积分只需估这一个值；下界 $\Phi'\ge n\theta^2/\pi^2$ 再与 $\sin\theta_0\le\theta_0$ 合并，得 $n^{2/3}\sin\theta_0/\Phi'(\theta_0)\le\pi^2/U$，即导数尾界的阶。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 函数的内段界是 $n^{-2/3}U^6=n^{-7/24}$，尾是 $U^{-2}=n^{-1/8}$；所以总界是 $O(n^{-1/8})$。导数的内段界是 $n^{-2/3}U^7=n^{-11/48}$，尾是 $U^{-1}=n^{-1/16}$，所以总界是 $O(n^{-1/16})$。二者都受窗口太短留下的尾项支配，故这种取法的阶比分别 $n^{-1/6}$、$n^{-1/12}$ 慢。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** (22.2) 给
$$
\lim n^{1/3}J_n(n)=2^{1/3}\operatorname{Ai}(0),\qquad
\lim n^{2/3}J_n'(n)=-2^{2/3}\operatorname{Ai}'(0).
$$
第二十章的射线积分给 $\operatorname{Ai}(0)=\Gamma(1/3)/(2\pi3^{1/6})>0$、$\operatorname{Ai}'(0)=-3^{1/6}\Gamma(2/3)/(2\pi)<0$，故两个极限均正。第二个式子负号来自 Airy 自变量 $-2^{1/3}s$，若只看 $\operatorname{Ai}'(0)$ 的符号会得出相反的斜率。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 在有限截断下，$\partial_s\cos(u^3/6-su)=u\sin(u^3/6-su)$，因为对余弦的负号与相位导数 $-u$ 抵消；定理 22.1 的 $u$ 振幅尾在任意紧参数区间一致可控，因此导数是 $\pi^{-1}\int_0^\infty u\sin(u^3/6-su)\,du$。另一方面 $F_n(s)=n^{1/3}J_n(n+s n^{1/3})$ 的内变量对 $s$ 的导数为 $n^{1/3}$，两因子相乘才是 $n^{2/3}$。这也是改变参数尺度后斜率要随之重标的原因。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 由 (23.1)，首根参数极限为 $2^{-1/3}a_1$，相邻两条重新标度的根差极限为 $2^{-1/3}(a_2-a_1)$（约为 $1.856$ 与 $1.389$）。这里只固定根编号并增大阶 $n$，所以原坐标内的间距随 $n^{1/3}$ 变大。固定阶的远处零点比较则将根号增大、阶数不动，前者的转折区假设不能用于后者。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 展开 $x^{-n}J_n(x)=\sum_{j\ge0}(-1)^j x^{2j}/[2^{n+2j}j!(n+j)!]$。微分后常项消失，令 $j=m+1$ 得
$$
\sum_{m\ge0}\frac{(-1)^{m+1}x^{2m+1}}{2^{n+2m+1}m!(n+m+1)!}
=-x^{-n}J_{n+1}(x).
$$
故 $J_n'(x)-(n/x)J_n(x)=-J_{n+1}(x)$，在零点 $j$ 有 $J_n'(j)=-J_{n+1}(j)$。于是 (23.2) 右端等于 $\tfrac12J_{n+1}(j)^2$。负号不会改变归一化，却不能在单独报告斜率时随意丢掉。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $g_n(0)=0$ 对每个 $n$ 都成立。由链式法则
$$
g_n'(0)=-j_{n,k}n^{-1/3}J_n'(j_{n,k})
=-\frac{j_{n,k}}n\,[n^{2/3}J_n'(j_{n,k})].
$$
第一因子中的比例趋于一，(23.1) 给极限 $2^{2/3}\operatorname{Ai}'(-a_k)$。极限剖面在边界为 $2^{1/3}\operatorname{Ai}(-a_k)=0$，其对 $y$ 的导数相乘又添 $2^{1/3}$，与之吻合。这里径向坐标的减号与 (23.1) 的波数斜率的减号相消。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 由 (23.4) 的平方匹配，换元到 $x$ 后，质量极限为
$$
\frac{\int_{-a_k}^X \operatorname{Ai}(x)^2\,dx}{\operatorname{Ai}'(-a_k)^2}
=1+\frac{X\operatorname{Ai}(X)^2-\operatorname{Ai}'(X)^2}{\operatorname{Ai}'(-a_k)^2}.
$$
在 $Y=0$，$X=-a_k$，分子第二项为 $-\operatorname{Ai}'(-a_k)^2$，故质量为零；在 $Y\to\infty$，第二项趋零，所以质量趋一。两结论分别对应零宽边缘带与越过整个归一剖面的外圈。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 一致误差至多 $1/n$。除恒有的根 $s=0$，考察 $t_1=\pi/(2n^2),t_2=3\pi/(2n^2),t_3=5\pi/(2n^2)$。正弦值依次为 $1,-1,1$，足够大 $n$ 时 $t_2<1/n$，故 $f_n$ 在三点符号依次为正、负、正。介值定理在两相邻间隔各给一根，且这些点均趋于零，故任何固定零窗最终至少含三根。一致函数值足以给这些小间隔的符号，却不限制里面的回摆；若在窗内还有和非零 $A'$ 同号的导数界，就能排除这样的重复根。

</div>

## 第二十四章　Airy 半直线本征基

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 因 $u(x)=\int_0^x u'(t)\,\mathrm dt$，由 Cauchy–Schwarz 有 $|u(x)|^2\le x\|u'\|_2^2$。在 $[0,R]$ 积分给出第一项；在 $[R,\infty)$ 用 $1\le x/R$ 得到第二项。取 $R=1$，右端不超过 $q(u,u)$，故对单位本征函数有 $\lambda_n=q(e_n,e_n)\ge1$，特别 $\lambda_1\ge1$。此下界不必精确到零点的实际数值。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 在 (24.5) 取 $\lambda=\lambda_n$，用 $a_{\lambda_n}(0)=0$，再除以 $a_{\lambda_n}'(0)$，得到
$$
 \int_0^\infty e_n(x)a_\mu(x)\,\mathrm dx
            =\frac{\operatorname{Ai}(-\mu)}{\lambda_n-\mu}.
$$
当 $\mu\to\lambda_n$，分子为 $(\lambda_n-\mu)\operatorname{Ai}'(-\lambda_n)+o(|\lambda_n-\mu|)$，极限即 $\operatorname{Ai}'(-\lambda_n)$。直接在积分中取该参数也得到这个结果，因为 $a_{\lambda_n}=\operatorname{Ai}'(-\lambda_n)e_n$ 且 $\|e_n\|_2=1$；对附近参数，Airy 的正轴尾部有共同的指数主导，极限可以在积分内取。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 设 $t=c^{1/3}x$，则 $-\mathrm d^2/\mathrm dx^2+cx=c^{2/3}(-\mathrm d^2/\mathrm dt^2+t)$。设 $e_{c,n}(x)=c^{1/6}e_n(c^{1/3}x)$，乘子平方正好抵消 $\mathrm dx=c^{-1/3}\mathrm dt$，故候选已归一化。它在左端仍为零，本征值为 $c^{2/3}\lambda_n$。相同变换是整个区间上的等距同构，并不只给出其中部分本征值。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 解的谱式为 $u(t)=\sum_{n\ge1}e^{-t\lambda_n}f_n e_n$。不同本征函数也关于 $q+\langle\cdot,\cdot\rangle$ 正交，平方 $V$ 范数的和为 $\sum_n(1+\lambda_n)e^{-2t\lambda_n}|f_n|^2$。当 $t>0$，函数 $(1+s)e^{-2ts}$ 在 $s\ge0$ 有界，而 $\sum_n|f_n|^2=\|f\|_2^2$，所以部分和在完备的 $V$ 中 Cauchy。普通 $L^2$ 范数平方则由 $\sum_n e^{-2t\lambda_n}|f_n|^2\le e^{-2t\lambda_1}\|f\|_2^2$ 得出。若 $f=e_1$，这个衰减界取得等号。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 记 $f_n=\langle f,e_n\rangle$。测试 (24.2) 得 $Kf$ 的系数为 $f_n/(1+\lambda_n)$。设 $F_N=(\sum_{n>N}|f_n|^2)^{1/2}$，则由 Parseval 和能量正交性，
$$
 \|Kf-u_N\|_2\le \frac{F_N}{1+\lambda_{N+1}},\qquad
 \|Kf-u_N\|_V\le \frac{F_N}{\sqrt{1+\lambda_{N+1}}}.
$$
右式中每个能量平方贡献为 $|f_n|^2/(1+\lambda_n)$。此能量级数有界，所以尾和可先按有限和计算，再在 $V$ 中取极限，与 $L^2$ 中的同一个尾向量一致。

</div>

## 第二十五章　Airy Green 核与 Robin 交错

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 令 $\beta=0$。右端的平方可积方向为 $a_\lambda$，Neumann 左端要求 $a_\lambda'(0)=0$，即 $\operatorname{Ai}'(-\lambda)=0$。由于 $\operatorname{Ai}'(0)<0<\operatorname{Ai}(0)$，$m(0)<0$；第一个间隙中 $m$ 增至正无穷，所以其中的根位于 $(0,\lambda_1)$。其后每个 $(\lambda_n,\lambda_{n+1})$ 内恰有一个 Neumann 根，直接由 (25.5)。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 在 $x=0$，新增后的核值是 $Cw_\lambda(y)$，导数是 $(1+Cm(\lambda))w_\lambda(y)$。让导数等于 $\beta$ 倍核值，对所有 $y$ 成立（$w_\lambda$ 并不恒为零），须有 $1+Cm(\lambda)=\beta C$，故 $C=1/(\beta-m(\lambda))$。新增项关于 $x$ 是在整个半直线光滑的齐次解倍数，跨过 $y$ 时没有导数跳跃；原有的 $-1$ 导数跳以及正单位点源保持。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** Robin 本征函数是 $a_{\lambda(\beta)}$ 的倍数，且 $a_\lambda'(0)=\beta a_\lambda(0)$。由 (24.4) 归一化后
$$
 |u_\beta(0)|^2=\frac{a_\lambda(0)^2}
   {a_\lambda'(0)^2+\lambda a_\lambda(0)^2}
   =\frac1{\lambda+\beta^2}.
$$
这和 (25.6) 相符；在同样归一化下，边界振幅较大的模态的本征值对 $\beta$ 的小变化更敏感。若把“频率”定义为非负本征值的平方根，对 $\lambda>0$ 还要另乘 $1/(2\sqrt\lambda)$；这里直接比较的是本征值移动。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 当 $\beta\to-\infty$，第一个间隙的根趋于负无穷。令 $B=|\beta|$、$s=\sqrt{-\lambda_{\beta,1}}$，则 $m(\lambda_{\beta,1})=\beta$ 给
$$
 B=s+\frac{1}{4s^2}+O(s^{-5}).
$$
先知 $s\sim B$，再得到 $s=B+O(B^{-2})$。平方等式得 $B^2=s^2+\frac1{2s}+O(s^{-4})$，并且 $s^{-1}=B^{-1}+O(B^{-4})$。移项取负， $\lambda_{\beta,1}=-s^2=-B^2+1/(2B)+O(B^{-4})$，即所求。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 令 $t=c^{1/3}x$、$u(x)=c^{1/6}v(t)$，归一化乘子与上一章相同。在零处 $u'(0)=c^{1/6+1/3}v'(0)$、$u(0)=c^{1/6}v(0)$，所以 $v'(0)=c^{-1/3}\beta v(0)$。微分式整体乘 $c^{2/3}$，因此斜率 $c$、边界参数 $\beta$ 下的第 $n$ 本征值是单位斜率、参数 $c^{-1/3}\beta$ 的第 $n$ 本征值乘 $c^{2/3}$。缩放保持 Dirichlet 或 Neumann 条件，但一般不保持有限的非零 Robin 参数。

</div>

## 第二十六章　Watson–Laplace 积分

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 两个振幅系数分别是一与 $b$；把每个积分延伸到全半直线，按 $s=\lambda t$ 换元得
$$
 \Gamma(\beta)\lambda^{-\beta}
 +b\Gamma(\beta+1)\lambda^{-\beta-1}.
$$
延伸引入的尾项绝对值不超过 $e^{-\lambda/2}\int_1^\infty e^{-\lambda t/2}t^{\beta-1}(1+|b|t)\,\mathrm dt$，当 $\lambda\ge2$ 时积分由一个常数控制。所以本题误差甚至是 $O(e^{-\lambda/2})$，比任意固定幂次都小。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 在端点取 $y=t+ct^2$。反函数有 $t=y-cy^2+O(y^3)$、$\mathrm dt/\mathrm dy=1-2cy+O(y^2)$，于是
$$
 t^{\beta-1}(1+bt)\frac{\mathrm dt}{\mathrm dy}
 =y^{\beta-1}\{1+[b-(\beta+1)c]y+O(y^2)\}.
$$
改变量后区间上端固定且为正，应用 Watson 引理得
$$
 \Gamma(\beta)\lambda^{-\beta}+
 [b-(\beta+1)c]\Gamma(\beta+1)\lambda^{-\beta-1}
 +O(\lambda^{-\beta-2}) .
$$
$c=0$ 时两项退化到上一题；不改相位坐标就复用原振幅系数，会丢失 Jacobian 和代数幂各自给出的修正。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 固定 $\lambda>\lambda_0$，额外因子 $t^m$ 可用一小部分剩余指数衰减吸收，端点则因 $\beta+m>0$ 可积。因此能在积分号下取 $m$ 次导数，得到
$$
 I^{(m)}(\lambda)=(-1)^m\int_0^\infty e^{-\lambda t}t^{\beta+m-1}a(t)\,\mathrm dt .
$$
再应用定理于 $\beta+m$（例如把尾权参数稍提高），得
$$
 I^{(m)}(\lambda)=(-1)^m\sum_{j=0}^{N-1}a_j
         \Gamma(\beta+j+m)\lambda^{-\beta-j-m}
      +O(\lambda^{-\beta-N-m}).
$$
这与对主项正式求导相同，但余项变小的理由是重新估计积分，而不是原 $O$ 记号自带可微性和更高次衰减。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 每个固定正整数 $k$ 都有 $e^{-1/t}\le C_k t^k$，因为取 $s=1/t$ 后 $s^k e^{-s}$ 有界。任取 $N$，在 Watson 引理中令全部前 $N$ 个系数为零，得到 $I(\lambda)=O(\lambda^{-\beta-N})$。$N$ 可大于任意给定 $M-\beta$，故所说的超代数小成立。但振幅在一段正长度的小区间上严格正且处处非负，$I(\lambda)$ 对任何正 $\lambda$ 严格大于零。渐近级数全零不是函数恒零。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 全局最低点为 $t=\pm1$，相位值为零；在每个点 $a=8$、$\phi_3=\pm24$、$\phi_4=24$。振幅一使 $\psi_1=\psi_2=0$，两处的修正都为
$$
 \frac{5\cdot24^2}{24\cdot 8^3}-\frac{24}{8\cdot8^2}=\frac3{16}.
$$
两峰相加得到 $\sqrt{\pi/\lambda}[1+3/(16\lambda)+O(\lambda^{-2})]$。若振幅改为 $t$，由于相位偶而振幅奇，积分对所有 $\lambda$ 都是零；两处贡献必须一起计数。

</div>

## 第二十七章　峰与端点的误差函数过渡

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 用 $x=\sqrt\lambda(t-a)$，写 $1+bt=1+ba+b x/\sqrt\lambda$，下限为 $-s$、$s=\sqrt\lambda a$。因此精确结果为
$$
 \lambda^{-1/2}(1+ba)H_0(s)+b\lambda^{-1}H_1(s).
$$
即使峰心恰位于端点，一次项的积分也不为零，因为半轴不具内部峰左右对称的相消。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 对 $H_2=\int_{-s}^\infty x(xe^{-x^2/2})\,\mathrm dx$ 分部积分，得
$$
 H_2(s)=H_0(s)-s e^{-s^2/2}.
$$
在 $s=0$，$H_0(0)=H_2(0)=\sqrt{\pi/2}$，$H_1(0)=1$。实际上所有有限 $s$ 都有 $H_1(s)=e^{-s^2/2}>0$。与整条实线上奇函数积分为零不同，下限是 $-s$ 的截断破坏了奇对称，故一般要保留一次项。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 令 $c=|a|>0$，则 $(t-a)^2/2=a^2/2+ct+t^2/2$。以 $y=ct+t^2/2$ 换元后，
$$
 I=e^{-\lambda a^2/2}\int_0^\infty e^{-\lambda y}
                      (c^2+2y)^{-1/2}\,\mathrm dy .
$$
端点振幅为 $c^{-1}-c^{-3}y+O(y^2)$。取 $\beta=1$，Watson 引理给
$$
 I=e^{-\lambda a^2/2}
       \left[\frac1{\lambda c}-\frac1{\lambda^2 c^3}+O(\lambda^{-3})\right].
$$
首项与 (27.3) 一致。这个公式的余项常数可以依赖 $a$，当 $c\to0$ 时不能替代过渡公式。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 取 $u=t-a$，标准坐标恰为 $y=u+cu^2$，故 $\mathrm dt/\mathrm dy=1-2cy+O(y^2)$。下限给 $s=-\sqrt\lambda(-a+ca^2)=A-cA^2/\sqrt\lambda$。由 (27.6) 保留两项，先得到 $\lambda^{-1/2}H_0(s)-2c\lambda^{-1}H_1(s)+O(\lambda^{-3/2})$；相位在 $a$ 处的值为零。用 $H_0'=H_1$ 再把 $s$ 展开于 $A$，最后为
$$
 I_a=\lambda^{-1/2} H_0(A)-
        c\lambda^{-1}(A^2+2)e^{-A^2/2}+O(\lambda^{-3/2}).
$$
当 $A$ 有界时这些余项统一。漏掉正常坐标对端点下限的移动，会让 $\lambda^{-1}$ 的系数少掉 $-cA^2 e^{-A^2/2}$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 设 $s=\sqrt\lambda a$。正常坐标 $y=t-a$ 下的振幅是 $1+y$，因此真实积分是 $\lambda^{-1/2}H_0(s)+\lambda^{-1}H_1(s)$。相对于只取第一项，二者的比为
$$
 1+\frac{H_1(s)}{\sqrt\lambda H_0(s)}
       \longrightarrow 1+|a|,
$$
因为 $H_1(s)=e^{-s^2/2}$，且 (27.3) 给 $H_1/H_0\sim |s|$。原先的统一余项是括号内的绝对误差；固定外侧的首项自己已指数小，故该绝对界并不给足够小的相对界。

</div>

## 第二十八章

[返回本章](28_incomplete_gamma_uniform_gaussian_tail.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 全轴积分写成 $G_a=1+\int vg(v)w_a(v)\,dv$。用 $vw_a=-w_a'/a$ 积分分部，无穷两端的 $g w_a$ 都趋零，得 $G_a=1+a^{-1}\int g'w_a$，由 $g'$ 有界得到第一结论。再用 $|g'(v)-1/12|\le\|g''\|_\infty|v|$，并注意 $\int_{\mathbb R}|v|w_a(v)\,dv=\sqrt{2/(\pi a)}$，所以
$$
                  G_a=1+\frac{1}{12a}+O(a^{-3/2}).
$$
这里只用这一阶的 Lipschitz 界；进一步的改进需要利用下一阶的平滑性和中心对称抵消。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 此时 $\lambda=1,\eta=0$，正态尾是 $1/2$，而 $g(0)=-1/3$，故由 (28.4)
$$
 Q(a,a)=\frac12-\frac{1}{3\sqrt{2\pi a}}+O(a^{-3/2}),\qquad
 P(a,a)=\frac12+\frac{1}{3\sqrt{2\pi a}}+O(a^{-3/2}) .
$$
因此当 $a$ 充分大时，平均值左边的概率较大。判断用的是校正项的符号，不是用「某边拉得更长」直接推出概率大小。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 把 Gamma 密度乘以 $e^{t x}$，再换元 $u=(1-t)x$，即得 $(1-t)^{-a}$。对右尾用 $t>0$，对左尾用 $t<0$；后一情形 $X\le a\lambda$ 蕴含 $e^{tX}\ge e^{ta\lambda}$，故两者都得到指数形式 $\exp[-a(t\lambda+\log(1-t))]$。最小化该上界等价于最大化括号，驻点 $t=1-1/\lambda$ 满足所需符号，二阶导数为负。代入即得 $e^{-aI(\lambda)}$。这个界抓住指数，但漏掉了真实尾概率首项的 $\bigl(\sqrt{2\pi a}\,|\lambda-1|\bigr)^{-1}$，也就是小一个平方根量级并带有与截点相关的常数。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** $I(2)=1-\log2$。由 Gaussian 尾公式，
$$
 \overline\Phi(\sqrt a)
  \sim\frac{e^{-a/2}}{\sqrt{2\pi a}},\qquad
 Q(a,2a)\sim\frac{e^{-a(1-\log2)}}{\sqrt{2\pi a}} .
$$
所以二者之比（Gaussian 除以 Gamma）约为 $e^{-a(\log2-1/2)}$，趋近零。普通标准化在中心窗是对的，但在这里不只错常数，而是把尾概率压低了一个指数因子。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 设 $s=|\eta|$，$\eta$ 在固定紧区间里，令 $\ell=[\sqrt a(1+\sqrt a s)]^{-1}$。当 $\eta\ge0$ 取 $[\eta,\eta+\ell]$，当 $\eta\le0$ 取 $[\eta-\ell,\eta]$；在这段上，$|v|\le s+\ell$。指数与端点相比多出的衰减指数至多 $as\ell+a\ell^2/2\le3/2$。振幅 $f$ 在包含这些点的固定紧区间内有正下界，且 $G_a$ 有上界，所以由 (28.2) 和左尾对应式，两个方向的真尾都至少是 $C e^{-a\eta^2/2}/(1+\sqrt a\,s)$。将 (28.4) 的余项除以上述下界，得到 $O(a^{-3/2}(1+\sqrt a\,s))=O(a^{-1})$。这是紧区间上的相对结论，不把它冒用到 $\lambda$ 趋向零或无穷的情形。

</div>

## 第二十九章

[返回本章](29_incomplete_gamma_central_and_rare_quantiles.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** $p=1/2$ 时 $z_p=0$，分位数为 $a-1/3+O(a^{-1/2})$。若 $p=\Phi(1)$ 或 $\Phi(-1)$，$z_p$ 分别为 $1$、$-1$，所以分位数分别为 $a+\sqrt a+O(a^{-1/2})$、$a-\sqrt a+O(a^{-1/2})$。常数项由 $(z_p^2-1)/3$ 给出；在两个特殊点恰为零，来自中心偏度修正的系数消失，不表示其余误差也为零。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** $I(2)=1-\log2$，故 $\lambda_*=2$，分母 $I'(2)=1/2$。这里 $c=1,\beta=0$，代入即得
$$
                 x=2a-\log a-\log(2\pi)+O((\log a)^2/a).
$$
位移向左，符合原截点 $2a$ 的概率比目标还低一个平方根因子的事实。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** $I(1/2)=\log2-1/2$，左侧严格单调给出 $\lambda_*=1/2$，且 $I'(1/2)=-1$。目标的 $\beta=1/2$ 恰和尾部首项的幂匹配，故 $\log a$ 系数为零。常数位移是 $\log(\sqrt{2\pi}/2)$，于是
$$
                           x=a/2+\log(\sqrt{2\pi}/2)+o(1).
$$
甚至可从 (29.4) 直接得到 $O(a^{-1})$ 余项：匹配 $\log a$ 后先有 $\lambda_a-\lambda_*=O(a^{-1})$，其平方乘 $a$ 和振幅变化都为 $O(a^{-1})$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 设 $x_2>x_1$，则 $Q(a,x_1)/Q(a,x_2)=2$。由 (29.5) 与中值定理，存在 $\xi\in(x_1,x_2)$，使
$$
                 \log 2=(x_2-x_1)[I'(\xi/a)+O(a^{-1})].
$$
紧区间上 $I'$ 有正下界；误差统一，故得到有界性。若两端比例趋于 $\lambda_*$，夹在中间的 $\xi/a$ 也趋于 $\lambda_*$，于是 $x_2-x_1\to\log2/I'(\lambda_*)$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 由分部积分得
$$
 \int_x^\infty t^ne^{-t}\,dt
 =x^n e^{-x}+n\int_x^\infty t^{n-1}e^{-t}\,dt ,
$$
从 $\int_x^\infty e^{-t}\,dt=e^{-x}$ 递推，再除以 $\Gamma(n)=(n-1)!$ 就得到所写有限和。它是 $Y\sim\operatorname{Poisson}(x)$ 的 $\mathbb P(Y\le n-1)$，也就是 Poisson 的下侧，虽在 Gamma 记号里是上尾。令 $x=2n$，用 (28.7) 得
$$
 \mathbb P\{\operatorname{Poisson}(2n)\le n-1\}
        =\frac{e^{-n(1-\log2)}}{\sqrt{2\pi n}}\,[1+O(n^{-1})].
$$

</div>

## 第三十章

[返回本章](30_kummer_confluence_and_beta_integrals.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 第一个 Beta 密度恒为一，第二个为 $2(1-t)$，所以当 $z\ne0$，
$$
               M(1,2,z)=\frac{e^z-1}{z},\qquad
               M(1,3,z)=2\frac{e^z-1-z}{z^2}.
$$
第二式可对 $\int_0^1 e^{zt}(1-t)\,dt$ 分部积分得到。指数级数说明两者在零点的表面奇点均可去，补上的值都是一，也与 (30.1) 一致。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 写 $Q_{\beta,k}=(\beta)_k/\beta^k$。固定 $k$ 时，
$\beta(Q_{\beta,k}-1)\to\sum_{j=0}^{k-1}j=k(k-1)/2$。对 $\beta\ge\beta_0>R$，又有 $\log Q_{\beta,k}\le k(k-1)/(2\beta)$，且
$Q_{\beta,k}-1\le Q_{\beta,k}\log Q_{\beta,k}$，所以
$$
              \beta(Q_{\beta,k}-1)
                 \le Q_{\beta_0,k}\,k(k-1)/2 .
$$
将定理 30.1 的绝对级数支配项乘 $k(k-1)/2$，仍在 $|z|\le R$ 可求和，因为几何比极限 $R/\beta_0<1$ 不变。故逐项极限在紧集上一致；极限系数乘上 $k(k-1)/2$ 正好给出 $z^2M''/2$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 用 $M(a,b,-x)=e^{-x}M(b-a,b,x)$。正向首项中的 Gamma 参数 $a$ 换成 $b-a$，幂次由 $a-b$ 变成 $-a$；原来的修正 $(1-a)(b-a)$ 变成 $(1-b+a)a$。乘外部 $e^{-x}$ 后
$$
      M(a,b,-x)=\frac{\Gamma(b)}{\Gamma(b-a)} x^{-a}
                       [1+a(1+a-b)/x+O(x^{-2})].
$$
修正未必总是正：它由 $1+a-b$ 的符号决定。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 因 $(-n)_k=0$ 对 $k>n$，且最高项系数 $(-n)_n/[(b)_n n!]=(-1)^n/(b)_n\ne0$，次数恰为 $n$。方程化成
$$
             (x^b e^{-x}P_n')'+n x^{b-1}e^{-x}P_n=0 .
$$
与另一阶 $P_m$ 的式子分别乘 $P_m,P_n$ 后积分相减；分部积分在两端都没有边界项，零端用 $b>0$ 与多项式有界，远端由指数衰减压过幂次。于是 $(n-m)\int_0^\infty P_nP_m x^{b-1}e^{-x}\,dx=0$。$n\ne m$ 即得正交。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 在 $(0,1)$ 上给随机变量 $T$ 的概率密度取成与 $e^{xt}t^{a-1}(1-t)^{b-a-1}$ 成正比。由积分微分，
$$
       (\log M)'=\mathbb E_x T,\qquad
       (\log M)''=\mathbb E_x(T^2)-(\mathbb E_x T)^2=\operatorname{Var}_x(T).
$$
因为 $T$ 几乎处处在 $(0,1)$ 且密度不集中于单点，均值严格在零与一之间、方差严格为正。Beta 积分前面的归一化常数不依赖 $x$，因此对这些导数没有影响。

</div>

## 第三十一章

[返回本章](31_tricomi_decay_wronskians_and_endpoint_connections.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 在 (31.1) 中 $a=b=1$，权重成为 $(1+t)^{-1}$。令 $s=x(1+t)$，则 $e^{-xt}=e^xe^{-s}$；换元立即给 $U(1,1,x)=e^x E_1(x)$。将 $E_1(x)$ 的积分分为 $[x,1]$ 和 $[1,\infty)$，在第一段以 $e^{-s}=1+O(s)$ 取出 $\log(1/x)$，其余保持有界。乘 $e^x=1+O(x)$ 不改变对数系数。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** $b=a+1$ 时，(31.1) 的 $(1+t)$ 幂次为零；令 $s=xt$，精确得到 $U(a,a+1,x)=x^{-a}$。无穷远展开的一阶修正 $a(b-a-1)$ 正好为零。又 $b>1$，近零归一化因子是 $x^{b-1}=x^a$，故极限一与 $\Gamma(b-1)/\Gamma(a)=1$ 完全相符。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 自伴算子在 $x\ne s$ 处的齐次方程等价于 Kummer 方程。用 $M$ 做零端支（$pM'\to0$），用 $U$ 做远端支，于是令
$$
        G(x,s)=\frac{\Gamma(a)}{\Gamma(b)}
                  M(a,b,\min(x,s))\,U(a,b,\max(x,s)).
$$
它在 $s$ 处连续，两侧导数跳跃是 $\Gamma(a)W(s)/\Gamma(b)$。由 (31.3)，$-p(s)$ 乘该跳跃恰为一，故在分布意义下 $\mathcal L G(\cdot,s)=\delta_s$。左端加权通量趋零，右端函数趋零。若再要求唯一性，可用 (31.4) 和导数式得 $pU'\to-\Gamma(b)/\Gamma(a)$：任何两份 Green 函数的差是全轴齐次解，零端条件去掉 $U$，远端衰减再去掉 $M$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 第一支为常数加 $O(x)$，第二支为 $x^{1-b}[1+O(x)]$。由于 $0<1-b<1$，扣去零点极限后
$$
           U(a,b,x)-U(a,b,0^+)
                    \sim\frac{\Gamma(b-1)}{\Gamma(a)}x^{1-b}.
$$
系数为负：$\Gamma(b)>0$ 且 $\Gamma(b-1)=\Gamma(b)/(b-1)<0$。差商首项是负常数乘 $x^{-b}$，故趋于负无穷，右导数不是有限数。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 每对 $x$ 微分一次，积分只多乘一个 $-t$，而指数衰减保证对固定正 $x$ 可逐次微分。所以
$$
 (-1)^k\partial_x^kU(a,b,x)
   =\frac1{\Gamma(a)}
         \int_0^\infty e^{-xt}t^{a+k-1}(1+t)^{b-a-1}\,dt
   =(a)_k U(a+k,b+k,x)>0 .
$$
这里两个参数都加 $k$，使 $(1+t)$ 的指数保持不变；只移动第一个参数会改错权重。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1 解。** 直接代入级数 (32.2)，
$$
 I_0(x)=1+\frac{x^2}{4}+\frac{x^4}{64}+O(x^6),
 \qquad
 I_1(x)=\frac x2+\frac{x^3}{16}+\frac{x^5}{384}+O(x^7).
$$
已列出的 $I_0$ 项求导给 $x/2+x^3/16$，与 $I_1$ 的前两项一致。若要核对 $I_1$ 的第三非零项，还须从 $I_0$ 级数取下一项 $x^6/2304$，其导数为 $x^5/384$，也正好一致。这里求导是对收敛幂级数合法的逐项求导。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2 解。** 邻阶递推 (32.7) 在 $n=1$ 时给 $I_2=I_0-2I_1/x$，代入 (32.6)：
$$
         I_1'=I_0-\frac{I_1}{x},\qquad
         I_2=I_0-\frac{2I_1}{x}.
$$
类似地，(32.9) 给 $K_2=K_0+2K_1/x$，再由 (32.8) 得
$$
         K_1'=-K_0-\frac{K_1}{x},\qquad
         K_2=K_0+\frac{2K_1}{x}.
$$
两类递推的符号不同，不能因两类函数满足同一阶的微分方程而忽略所选解的归一及符号差别。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3 解。** 对固定整数阶，由 (32.10) 的正、负指数主项相乘，
$$
 x I_n(x)K_n(x)\sim x\frac{e^x}{\sqrt{2\pi x}}
                         \sqrt{\frac{\pi}{2x}}e^{-x}
                         =\frac12.
$$
因此其极限为 $1/2$。又 $I_n'$ 与 $I_n$ 有相同的正主项，$K_n'$ 与 $K_n$ 的主项相差负号，所以
$$
 \lim_{x\to\infty}\frac{I_n'}{I_n}=1,\qquad
 \lim_{x\to\infty}\frac{K_n'}{K_n}=-1 .
$$
这些比值的极限使用了对导数本身的渐近证明，而不是对未受控制的渐近等价式擅自求导。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4 解。** 由 (32.2)，$I_n(x)>0$ 对所有 $x>0$ 成立，因此可以用商法则。结合 Wronskian，
$$
 \left(\frac{K_n}{I_n}\right)'
     =\frac{I_nK_n'-I_n'K_n}{I_n^2}
     =-\frac1{x I_n^2}.
$$
分母严格为正，所以导数在全正轴严格为负，得到严格递减性。注意仅知 $I_n$ 与 $K_n$ 都为正还不能计算这个导数的精确值，必须利用经过实积分归一的 Wronskian。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5 解。** 由 (32.11)，Wronskian 在正轴非零，所以所有解都可写成 $u=A I_n+B K_n$，其中 $A,B$ 为常数。如果 $A\ne0$，由 (32.10)，$K_n/I_n\to0$，所以 $u/I_n\to A\ne0$。由于 $I_n\to+\infty$，这迫使 $|u|\to\infty$，与题设 $u\to0$ 矛盾。故 $A=0$，即 $u=B K_n$，也确实趋于零。若只构造了一种衰减解，却没有验证与第二种增长解的线性独立性以及解空间被二者张满，就不能排除另有不在其张成空间中的独立衰减解；本题正是通过精确 Wronskian 补上这一步。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1 解。** 对正整数阶，分别使用 $I_n$ 的原点主项和 $K_n$ 的小变量主项，
$$
 I_n(x)K_n(x)\sim
 \frac{x^n}{2^n n!}2^{n-1}(n-1)!x^{-n}
 =\frac1{2n}.
$$
所以极限为 $1/(2n)$。当 $n=1$ 时为 $1/2$，当 $n=2$ 时为 $1/4$。这里要求 $n\ge1$；零阶 $I_0\to1$、$K_0\to+\infty$，不能代入 $1/(2n)$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2 解。** 因 $a,b$ 固定为正，(33.4) 给
$$
 K_0(ax)=-\log x-\log a+C_0+o(1),\qquad
 K_0(bx)=-\log x-\log b+C_0+o(1).
$$
两式相减，得到 $K_0(ax)-K_0(bx)\to\log(b/a)$。若仅有 $K_0(x)\sim-\log x$，等价关系只说明余项是 $o(|\log x|)$，该余项仍可能无界，且两个不同自变量的余项相减未必趋零。例如一般函数 $H(x)=-\log x+\sin(\log x)$ 也满足 $H(x)\sim-\log x$，但对多数固定 $a,b$，其差会带一个不趋限的振荡项。 (33.4) 额外明确了相同有限常数和趋零余项，正好保证抵消。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3 解。** 令 $A(r)=I_n(\kappa r),B(r)=K_n(\kappa r)$。对固定 $s>0$，核在 $r<s$ 等于 $A(r)B(s)$，在 $r>s$ 为 $A(s)B(r)$。所以
$$
 \partial_r G(s+,s)-\partial_r G(s-,s)
  =A(s)B'(s)-A'(s)B(s)=-1/s .
$$
由于核连续，二阶分布导数的奇异部分是 $-s^{-1}\delta_s$，径向算子包含 $-\partial_r^2$，所以 $\mathcal L^{(r)} G=s^{-1}\delta_s(r)$。若以 $f(s)s\,ds$ 积分，源点系数乘权重后恰为一，给 $\mathcal L u=f$。若误用 $ds$，则同一个核会对应 $f(r)/r$，而非目标外力。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4 解。** $r_<=1,r_>=2$。无限半径由 (33.10) 得
$$
 G_{2,0}(1,2)=\frac14(1/2)^2=\frac1{16}
$$
作为固定点低质量极限。有限半径 $R=4$ 时，(33.12) 给
$$
 \frac14\left[(1/2)^2-(2/16)^2\right]
 =\frac1{16}-\frac1{256}=\frac{15}{256}.
$$
后者严格较小，差为 $1/256$。固定外端零值减少了核的响应，且该差值正来自有限半径的正则解修正，而不是 Wronskian 系数变化。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5 解。** 无限半径核在 $r=1,s=2$ 时按 (33.11) 满足
$$
 G_{0,\kappa}(1,2)=-\log\kappa-\log2+C_0+o(1),
$$
所以发散主项是 $-\log\kappa$，趋于正无穷。外半径固定为 $R=4$ 的 Dirichlet 核却与另一个同样发散的修正项相减，其中 $-\log\kappa$ 以及 $C_0$ 都抵消。由 (33.12) 其极限正是
$$
             \log(4/2)=\log2 .
$$
两种核满足的远端边界条件不同；后者在固定有限区间上有外端零值约束，不能把前者的发散直接应用给后者。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 直接消去有限乘积中的阶乘，
$$
 G_n(1)=\frac n{n+1},\qquad G_n(2)=\frac{n^2}{(n+1)(n+2)}.
$$
因 $\Gamma(1)=\Gamma(2)=1$，两个对数误差分别是 $\log(1+1/n)$ 与 $\log(1+1/n)+\log(1+2/n)$。利用 $\log(1+t)/t\to1$，乘 $n$ 后的极限分别为 $1$ 与 $3$。式（34.5）的相应上界常数是 $3/2$ 和 $4$，确实控制了误差的阶，但未给这两个点上的精确首项常数。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 指数因子始终正，在整数处等于 $1$，故 $f(1)=1$。该因子以 $1$ 为周期，因此
$$
 f(x+1)=x\Gamma(x)e^{\varepsilon\sin(2\pi x)}=x f(x).
$$
但是在 $x=1/4$，$f(x)/\Gamma(x)=e^\varepsilon\ne1$。若 $f$ 对数凸，定理 34.1 就会推出 $f=\Gamma$，矛盾。所以任何非零的这类周期扰动都会破坏全半直线上的对数凸性。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** 由公式，$U_4(1/2)=2\cdot 3!/((1/2)(3/2)(5/2)(7/2))=64/35$。左端比右端再乘 $\sqrt3/2$，故
$$
 \frac{32\sqrt3}{35}\le\Gamma(1/2)\le\frac{64}{35}.
$$
例如将 $\Gamma(x)$ 乘上 $\exp(c(1-\cos 2\pi x))$，所有正整数处的值及递推不变，但在 $1/2$ 处会乘上 $e^{2c}$。因此仅靠整数值和递推无法选定半步值，甚至不能推出这个区间；夹逼来自额外的对数凸性。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 直接算得
$$
 \frac{G_{n+1}(x)}{G_n(x)}
 =\frac{(1+1/n)^x}{1+x/(n+1)}.
$$
分子对数 $x\log(1+1/n)> x/(n+1)$，因为 $\log(1+1/n)=\int_n^{n+1}dt/t>1/(n+1)$。分母对数 $\log(1+x/(n+1))<x/(n+1)$。故比值对数为正，即 $G_{n+1}(x)>G_n(x)$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 在给定区间内 $x+x^2/2\le4$，故对数误差不超过 $4/n$。又
$$
 \log(1.01)=\int_1^{101/100}\frac{dt}{t}\ge
 (1/100)\,(100/101)=1/101.
$$
取 $n=404$ 就使 $4/n\le\log(1.01)$。连同式（34.5）的非负性，对不等式取指数得到 $1\le\Gamma(x)/G_n(x)\le1.01$，而且这一证书同时覆盖所有区间内的 $x$。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 由式（35.1）在 $x=1$ 的所有级数项均为零，得 $\psi(1)=-\gamma_{\mathrm E}$。利用 $\psi(x+1)=\psi(x)+1/x$，得到 $\psi(n)=H_{n-1}-\gamma_{\mathrm E}$，其中 $H_0=0$。式（35.2）给 $\psi'(1)=\sum_{j=1}^\infty j^{-2}$，首项为 $1$，其余为正，故严格大于 $1$。又 $t^{-2}$ 严格递减，所以 $\sum_{j=2}^\infty j^{-2}<\int_1^\infty t^{-2}dt=1$，得到严格上界 $2$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 对 $n$ 项截断有
$$
 \begin{aligned}
 \sum_{k=0}^{n-1}\left(\frac1{k+1/2}-\frac1{k+1}\right)
 &=2\sum_{j=1}^{n}\frac1{2j-1}-H_n\\
 &=2(H_{2n}-\tfrac12 H_n)-H_n
 =2(H_{2n}-H_n).
 \end{aligned}
$$
$H_{2n}-H_n\to\log2$，因为两个调和数减掉各自的对数后趋向同一常数。于是 $\psi(1)-\psi(1/2)=2\log2$，所以 $\psi(1/2)=-\gamma_{\mathrm E}-2\log2$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 函数 $t\mapsto(x+t)^{-2}$ 在 $t\ge0$ 上为正且严格递减。每个整步区间的积分小于左端值；对于从 $k=1$ 开始求和，右端值又小于前一个整步区间的积分。因此
$$
 \int_0^\infty(x+t)^{-2}\,dt
 <\sum_{k=0}^\infty(x+k)^{-2}
 <\frac1{x^2}+\int_0^\infty(x+t)^{-2}\,dt .
$$
积分等于 $1/x$，中间正是 $\psi'(x)$。乘 $x$ 后，两边趋于 $1$，故 $x\psi'(x)\to1$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 代 $s=1/2$，系数 $s(1-s)/2=1/8$，故 $x(1-r_{1/2}(x))\to1/8$。对正整数 $n$，递推给
$$
 \Gamma(n+1/2)=\sqrt\pi\,\frac{(2n)!}{4^n n!},
 \qquad
 r_{1/2}(n)=\frac{\sqrt{\pi n}}{4^n}\binom{2n}{n}.
$$
因此
$$
 \binom{2n}{n}=\frac{4^n}{\sqrt{\pi n}}\left(1-\frac1{8n}+O(n^{-2})\right).
$$
主因子与第三章的半步估计一致，本章给出了它的第一项相对修正。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 令 $v=xt$，式（35.3）给
$$
 x^2(\log r_s)'(x)=\int_0^\infty e^{-v}\,x\bigl(R_s(v/x)-s\bigr)\,dv.
$$
对固定 $v$，Taylor 公式表明括号乘 $x$ 后趋于 $s(1-s)v/2$。若 $v/x\le1$，由 $R_s(t)-s=O(t)$（在 $0\le t\le1$ 上放大常数即可）得其绝对值不超过 $Cv$；若 $v/x>1$，则 $0<R_s-s<1$ 给它小于 $x<v$。于是由 $C'v e^{-v}$ 作共同的可积控制，支配收敛给极限
$$
 \frac{s(1-s)}2\int_0^\infty ve^{-v}\,dv=\frac{s(1-s)}2 .
$$
这一步求的是导数本身的积分渐近，没有调用余项的可微性。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

此时 $n=4$，式（36.4）给
$$
 I_x(2,3)=6x^2(1-x)^2+4x^3(1-x)+x^4
         =6x^2-8x^3+3x^4.
$$
$x=1/2$ 时等于 $11/16$；由式（36.2），$I_{1/2}(3,2)=1-11/16=5/16$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

取 $t=\sin^2\theta$，$0\le\theta\le\arcsin\sqrt x$，则 $dt/\sqrt{t(1-t)}=2\,d\theta$。令 $x=1$ 可得 $B(1/2,1/2)=\pi$，故
$$
        I_x(1/2,1/2)=\frac2\pi\arcsin\sqrt x,\qquad
        I_{1/4}(1/2,1/2)=\frac13 .
$$
两个参数不是正整数，不存在式（36.4）中按这些参数计数的二项试验。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

令 $T=x^a(1-x)^b$。先移 $a$ 使值改变 $-T/(aB(a,b))$；再把 $b$ 移一次，使值改变 $xT/(bB(a+1,b))$。用 $B(a+1,b)=aB(a,b)/(a+b)$，相加得
$$
 I_x(a+1,b+1)-I_x(a,b)
 =\frac{T}{aB(a,b)}\left(\frac{(a+b)x}{b}-1\right).
$$
当 $0<x<1$ 时前因子为正，故差在 $x=b/(a+b)$ 处由负变正。端点 $0,1$ 的差都为零，此处不在开放区间的换号判断之内。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

前两阶矩分别是 $\mathbb E X=a/(a+b)$ 和 $\mathbb E X^2=a(a+1)/((a+b)(a+b+1))$。以第二个数减去第一个数的平方，整理得
$$
 \operatorname{Var}X=\frac{ab}{(a+b)^2(a+b+1)}.
$$
若 $a=np,b=n(1-p)$，则均值为 $p$，方差为 $p(1-p)/(n+1)$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

样本独立，所以最大值不超过 $1-\varepsilon$ 的概率为 $(1-\varepsilon)^m$。所求概率可用有限几何和写成
$$
 1-(1-\varepsilon)^m=\varepsilon\sum_{j=0}^{m-1}(1-\varepsilon)^j .
$$
每项都在 $(1-\varepsilon)^{m-1}$ 与 $1$ 之间，故得到所求上下界。右式没有对两个接近 $1$ 的浮点数做减法。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

由互补对称，$I_{1/2}(n/2,n/2)=1-I_{1/2}(n/2,n/2)$，所以恒为 $1/2$。精确方差为 $1/(4(n+1))$，而 $\sigma_n^2=1/(4n)$。两种标准差的比为 $\sqrt{n/(n+1)}\to1$，故改变这一尺度只会令任何固定的标准化横坐标乘一个趋于一的数。由正态分布函数连续及式（37.3）的一致收敛，极限不变。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

这里
$$
 D(1/2\|1/4)=\tfrac12\log 2+\tfrac12\log(2/3)
             =\tfrac12\log(4/3).
$$
而 $\sqrt{pq}/(p-x)=(1/2)/(1/4)=2$。所以
$$
 I_{1/4}(n/2,n/2)
 =\frac{2}{\sqrt{2\pi n}}\left(\frac34\right)^{n/2}
       (1+O(n^{-1})).
$$

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

对数密度的导数为 $(np-1)/t-(nq-1)/(1-t)$，由两个参数大于一，对数密度严格凹，故唯一使导数为零的点就是众数：
$$
 x_{\rm mode}=\frac{np-1}{n-2},\qquad x_{\rm mode}-p=\frac{2p-1}{n-2}.
$$
差值为 $O(n^{-1})$，小于正态过渡宽度 $O(n^{-1/2})$；若 $p=1/2$，差值精确为零。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

标准化位置为 $(1/4-1/2)/\sigma_n=-\sqrt n/2$。当 $A\to\infty$，$\int_A^\infty\varphi(t)dt$ 上界为 $\varphi(A)/A$，下界可积分仅在 $[A,A+1/A]$ 上，得到 $\varphi(A+1/A)/A$。取 $A=\sqrt n/2$ 得高斯指数率 $1/8$。而
$$
     \log(4/3)=\int_1^{4/3}\frac{dt}{t}>\frac13\cdot\frac34=\frac14,
$$
故真实指数率 $\frac12\log(4/3)>1/8$。于是高斯尾衰减得更慢，在该固定位置把真实概率按指数比例高估。式（37.3）的统一绝对误差不保证这么小的概率有相对精度。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

总数为 $n_{\rm sample}=3m-1$，式（36.4）中的 $a=m$，故 $b=2m$。在定理 37.1 的记号下，规模为 $n=a+b=3m$，比例 $p=1/3$、$q=2/3$。标准化尺度为 $\sqrt{2/(27m)}$，故
$$
           \sqrt m\,(Y_m-1/3)\ \Longrightarrow\ N(0,2/27).
$$
注意试验个数和 Beta 参数总和差一，但不能把它们混为同一个定义。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

记 $C_k=\pi^{-1}\int_0^\pi\cos^{2k}u\,du$。将一个 $\cos u$ 积成 $\sin u$，端点项为零，其余给 $C_k=(2k-1)(C_{k-1}-C_k)$，故 $C_k=(2k-1)C_{k-1}/(2k)$。由 $C_0=1$ 得 $C_k=\binom{2k}{k}/4^k$。对 $x=\cos\theta$，Laplace 积分先后给 $P_0=1$、$P_1=x$，以及 $P_2=x^2-(1-x^2)/2=(3x^2-1)/2$；线性余弦项因对称消失。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

用 $\theta\mapsto\pi-\theta$ 使 $\cos\theta$ 变号，而 $\sin\theta$ 不变。再用 $u\mapsto\pi-u$ 使 $\cos u$ 变号，新的幂底数便是原底数的负值，积分得到 $P_n(-x)=(-1)^nP_n(x)$。内部角度满足 $\sin\theta>0$，对 $0<u<\pi$，$|w_\theta(u)|^2=1-\sin^2\theta\sin^2u<1$。所以对 $n\ge1$，$\pi^{-1}\int|w_\theta|^n\,du<1$。在 $x=1$ 与 $x=-1$ 时底数恒为 $1$ 与 $-1$，分别达到模一。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

$\theta=\pi/3$ 时 $\sin\theta=\sqrt3/2$，所以

$$
P_n(1/2)=\sqrt{\frac{4}{\pi n\sqrt3}}\,
          \cos(n\pi/3-\pi/12)+O(n^{-3/2}).
$$

若删掉 $-\pi/12$，沿 $n=6j$，余弦的差恒为 $\cos(\pi/12)-1\ne0$。乘振幅后为非零的 $n^{-1/2}$ 量级，故不再是 $O(n^{-3/2})$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$x=0$ 的生成函数是 $(1+z^2)^{-1/2}$，展开得到 $P_{2m}(0)=(-1)^m\binom{2m}{m}/4^m$，所有奇次项为零。Stirling 公式给 $\binom{2m}{m}/4^m=(\pi m)^{-1/2}(1+O(m^{-1}))$。正文在 $\theta=\pi/2$ 的振幅是 $\sqrt{2/(\pi n)}$，相位余弦是 $\cos(n\pi/2)$。对 $n=2m$ 正好是 $(-1)^m/\sqrt{\pi m}$，误差阶为 $m^{-3/2}$；对奇数主项本身为零。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

选一个略大的闭子区间 $J'$ 将 $J$ 包在其内部，统一估计仍适用。以 $\theta_{n,k}\pm K/n^2$ 为测试点，两者的余弦相位为 $(k+1/2)\pi\pm (n+1/2)K/n^2$，所以主项异号。其绝对值除去正振幅后至少为 $K/(2n)$（取固定 $K$、充分大 $n$）。余项除去振幅后至多 $C_{J'}/n$，因振幅在 $J'$ 上有 $n^{-1/2}$ 量级的正下界。选 $K>2C_{J'}$ 后，两端的实际值仍异号。连续性保证区间内有零点；此法没有凭主项擅自断言该小区间内的零点唯一。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

指数在每个紧圆盘上一致绝对收敛，可逐项积分。奇次余弦矩为零，偶次矩给出

$$
\frac1\pi\int_0^\pi e^{iz\cos u}\,du
=\sum_{m=0}^\infty \frac{(-1)^m}{(m!)^2}(z/2)^{2m}.
$$

逐项微分并把指标 $m\ge1$ 换成 $k=m-1$，系数变为 $-(-1)^k/(k!(k+1)!)$ 乘 $(z/2)^{2k+1}$，所以导数恰为 $-J_1(z)$。两条级数都有无穷收敛半径。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

令 $\zeta=z\ell_n/(n+a)$，则 $\cos(z/(n+a))=\cos(\zeta/\ell_n)$。在固定圆盘内，$\zeta=z+(1/2-a)z/n+O_R(n^{-2})$，且 $\zeta$ 都留在某个稍大的圆盘上。因此用半阶版本，再展开 $J_0(\zeta)$：

$$
P_n(\cos(z/(n+a)))
=J_0(z)+\frac{(1/2-a)z J_0'(z)}{n}+O_R(n^{-2}).
$$

若想让一阶修正在整个圆盘上恒消，因 $zJ_0'(z)$ 不恒为零，只能取 $a=1/2$；个别 $z$ 恰使导数项为零不是整个近似的阶数改善。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

对 $|z|\le R$，在以 $z$ 为中心、半径一的圆周上应用 Cauchy 导数公式。整个圆周包含于 $|w|\le R+1$，故

$$
|F_n'(z)-J_0'(z)|
\le \max_{|w-z|=1}|F_n(w)-J_0(w)|
\le C_{R+1}\ell_n^{-2}.
$$

这给的是在整个较小圆盘上的一致导数精度，不需要对一个只知道大小的余项直接微分。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

由奇偶关系，根集关于零对称。从左端的第 $k$ 个根等于 $-x_{n,k}$，所以为 $-1+j_{0,k}^2/(2\ell_n^2)+O_k(\ell_n^{-4})$。由右端两个展开直接相减，

$$
\ell_n^2(x_{n,k}-x_{n,k+1})
=\frac{j_{0,k+1}^2-j_{0,k}^2}{2}+O_k(\ell_n^{-2}).
$$

零点简单且正编号递增，因此间距极限为正。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

链式法则给 $F_n'(z)=-(1/\ell_n)\sin(z/\ell_n)P_n'(\cos(z/\ell_n))$。在 $z_{n,k}=\ell_n\arccos x_{n,k}$ 处，$\sin^2(z_{n,k}/\ell_n)=1-x_{n,k}^2$，于是

$$
\ell_n^2 w_{n,k}=\frac{2}{F_n'(z_{n,k})^2}
=\frac{2}{J_0'(j_{0,k})^2}+O_k(\ell_n^{-2}).
$$

最后一步用一致导数界和 $z_{n,k}-j_{0,k}=O_k(\ell_n^{-2})$。$J_0'(j_{0,k})$ 非零，故取倒数不会放大误差阶，极限也可写成 $2/J_1(j_{0,k})^2$。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

在 $t$ 展开 $e^{tx}e^{-t^2/2}$ 得 $\mathrm{He}_0=1,\mathrm{He}_1=x,\mathrm{He}_2=x^2-1,\mathrm{He}_3=x^3-3x$。若 $X\sim\gamma$，偶次矩 $2,4,6$ 阶依次为 $1,3,15$，奇次矩为零。因此 $\mathbb E e_1(X)^2=1$，$\mathbb E e_3(X)^2=(15-6\cdot3+9)/6=1$，而 $\mathbb E e_1(X)e_3(X)=(3-3)/\sqrt6=0$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

以独立 $Z_1,Z_2\sim\gamma$ 表示两步过渡，则 $T_rT_s f(x)$ 是 $f$ 在 $srx+s\sqrt{1-r^2}Z_1+\sqrt{1-s^2}Z_2$ 的期望。噪声部分仍为中心 Gaussian，方差 $s^2(1-r^2)+1-s^2=1-r^2s^2$。因此分布就是参数 $rs$ 的一步，给 $T_rT_s=T_{rs}$。这个论证也适用于负相关参数。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

由对称性和合成，$\int K_r(x,y)K_r(y,x)\,d\gamma(y)=K_{r^2}(x,x)$。记 $s=r^2$，显式核给 $K_s(x,x)=(1-s^2)^{-1/2}\exp(sx^2/(1+s))$。乘 Gaussian 密度以后，指数变成 $-(1-s)x^2/(2(1+s))$，故

$$
\|K_r\|_2^2
=\frac1{\sqrt{1-s^2}}\sqrt{\frac{1+s}{1-s}}
=\frac1{1-r^2}.
$$

这也与所有平方谱系数之和 $\sum_{n\ge0}r^{2n}$ 核对一致。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

设 $Y=rx+\sqrt{1-r^2}Z$。由 $\mathbb E Y=rx$ 和 $\mathbb E Y^3=r^3x^3+3rx(1-r^2)$，得到 $T_r(y^3+2y)(x)=r^3x^3+[3r(1-r^2)+2r]x$。另一方面 $y^3+2y=\mathrm{He}_3(y)+5\mathrm{He}_1(y)$，故像为 $r^3(x^3-3x)+5rx$，恰为同一式子。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

对尾部提出 $(|r|/R)^{N+1}$，然后用 Cauchy–Schwarz 和正参数 $R$ 的对角 Mehler 展开，得

$$
\sum_{n>N}|r|^n|e_n(x)e_n(y)|
\le (|r|/R)^{N+1}\sqrt{K_R(x,x)K_R(y,y)}.
$$

显式对角核在有界的 $x,y$ 上有共同上界，且几何因子趋零，因此绝对尾和一致趋零。$r=0$ 时所有正次项都消失，也符合这个估计。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

因为 $x^2=\mathrm{He}_2(x)+1$，由对角作用得到 $P_t(x^2)=e^{-2t}(x^2-1)+1$。标准 Gaussian 方差为 $\operatorname{Var}(X^2)=\mathbb E X^4-(\mathbb E X^2)^2=3-1=2$，而 $\mathbb E|(x^2)'(X)|^2=4\mathbb E X^2=4$。平方系数都在二阶模式而不是一阶，Poincaré 比较因而严格。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

在指数中令 $C=\cosh(2t),S=\sinh(2t)$。分子二次型满足

$$
C(x^2+y^2)-2xy=C(y-x/C)^2+x^2(C-1/C).
$$

由 $C^2-1=S^2$，积分一个方差 $S/C$ 的 Gaussian 后得到

$$
\int_{\mathbb R}M_t(x,y)\,dy
=(\cosh(2t))^{-1/2}
    \exp\!\left(-\tfrac12x^2\tanh(2t)\right).
$$

对每个 $t>0$，前因子严格小于一，指数因子又不超过一；所以这个正核并不保持常数函数为一。这一积分与 $L^2$ 空间里常函数是否属于定义域无关，是直接的核行和计算。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

在 $x=y$ 代入核，指数成为 $-x^2(\cosh(2t)-1)/\sinh(2t)=-x^2\tanh t$。于是

$$
\int_{\mathbb R} M_t(x,x)\,dx
=(2\pi\sinh(2t))^{-1/2}\sqrt{\pi/\tanh t}
=\frac1{2\sinh t},
$$

因为 $2\sinh(2t)\tanh t=4\sinh^2 t$。它等于按 Hermite 基求和的迹。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

正交假设给 $c_0=\cdots=c_{m-1}=0$。于是

$$
\|P_t f\|_2^2=\sum_{n\ge m}e^{-2nt}|c_n|^2
\le e^{-2mt}\sum_{n\ge m}|c_n|^2 .
$$

当 $t>0$，对所有 $n>m$ 指数因子严格小于 $e^{-2mt}$，故等号当且仅当这些系数全为零，也就是 $f$ 是 $e_m$ 的倍数（包括零）。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

利用 $\sinh(2t)=2t(1+\frac23t^2+O(t^4))$ 和 $\cosh(2t)=1+2t^2+O(t^4)$，对数比值的归一化常数只产生 $O(t^2)$。指数差的一次项为

$$
t\left(\frac{(x-y)^2}{6}-\frac{x^2+y^2}{2}\right)
=-\frac t3(x^2+xy+y^2).
$$

在固定有界区域内，余项一致；再指数化得到 $M_t/G_t=1-\frac t3(x^2+xy+y^2)+O(t^2)$，其中常数可依赖所取的有界区域。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

代入 $u'=t^\delta v'+\delta t^{\delta-1}v$ 与 $u''=t^\delta v''+2\delta t^{\delta-1}v'+\delta(\delta-1)t^{\delta-2}v$。除 $t^\delta$ 后，$t^{-1}v$ 项相消，留下

$$
t(1-t)v''+[1+\delta-(a+b+2\delta+1)t]v'
                   -(a+\delta)(b+\delta)v=0 .
$$

故三个参数是 $a+\delta,b+\delta;1+\delta$。因 $U_\delta=1+O(t)$、$W_\delta=1+O(t)$，以及两者的导数在零附近有界，$U_\delta V_\delta'-U_\delta'V_\delta=t^{\delta-1}(\delta+O(t))$。非整数条件尤其保证 $\delta\ne0$，于是这两条模式线性独立。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

$\delta=1/2$，且 $\Gamma(5/2)=3\sqrt\pi/4$、$\Gamma(3/2)=\sqrt\pi/2$、$\Gamma(-1/2)=-2\sqrt\pi$。代入连接公式得 $A=3$、$B=-3\pi/2$。由两个规则因子都为 $1+O(t)$，

$$
F(1,1;5/2;1-t)=3-\frac{3\pi}{2}\sqrt t+O(t).
$$

根号项比规则支的线性项更大；只知道端点极限三读不到这条修正。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$\delta=-1/2$，连接系数为 $A=-1$、$B=\pi/2$，所以 $F(1,1;3/2;1-t)=\frac\pi2t^{-1/2}-1+O(\sqrt t)$。独立地，在 Euler 积分中把积分变量写成 $1-u^2$，归一化前因子 $1/2$ 与换元因子二抵消，给出

$$
F(1,1;3/2;z)=\int_0^1\frac{du}{1-z+zu^2}
=\frac{\arctan\sqrt{z/(1-z)}}{\sqrt{z(1-z)}} .
$$

代 $z=1-t$，分子为 $\pi/2-\sqrt t+O(t^{3/2})$，分母为 $\sqrt t(1+O(t))$，同样得到平方根发散以及常数 $-1$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

新参数的差量为 $-\delta$，新的规则模式恰为原来的 $W_\delta(t)$，新的幂次模式为 $t^{-\delta}U_\delta(t)$。因此乘 $t^\delta$ 后，原新规则模式变成 $V_\delta$，原新幂次模式变成 $U_\delta$。代入 Gamma 表达式得到 $A_{\rm new}=B_{\rm old}$、$B_{\rm new}=A_{\rm old}$。所以 Euler 变换在连接层面正好交换两支的角色。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

规则支 $A U_\delta$ 的导数有界。另一支对 $z$ 微分等于对 $t$ 的负微分，给

$$
\frac{d}{dz}F(a,b;c;z)
=-\delta B\,t^{\delta-1}+O(1).
$$

这里 $W_\delta=1+O(t)$、$W_\delta'$ 有界，故其余幂次项为 $O(t^\delta)$。当 $0<\delta<1$，$\Gamma(-\delta)=\Gamma(1-\delta)/(-\delta)<0$，所以 $B<0$、$-\delta B>0$。导数向正无穷发散，尽管函数本身在端点有有限值。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

Euler 积分的归一化常数是一，给

$$
F(1,1;2;1-t)=\int_0^1\frac{du}{1-(1-t)u}
=\frac{-\log t}{1-t}.
$$

当 $t\downarrow0$，它等于 $-\log t+O(t|\log t|)$。通式中 $C=\Gamma(2)/\Gamma(1)^2=1$，有限部分 $2\psi(1)-\psi(1)-\psi(1)=0$，恰好一致。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

取 $C=\Gamma(3/2)/[\Gamma(1)\Gamma(1/2)]=1/2$，又由倍增关系 $\psi(1)-\psi(1/2)=2\log2$，故

$$
F(1,\tfrac12;\tfrac32;1-t)=-\tfrac12\log t+\log2+O(t|\log t|).
$$

Euler 积分中令变量为 $u^2$，给 $\int_0^1(1-zu^2)^{-1}\,du=\log((1+\sqrt z)/(1-\sqrt z))/(2\sqrt z)$。利用 $1-\sqrt z=t/(1+\sqrt z)$ 后，分子变为 $-\log t+2\log(1+\sqrt z)$。再用 $\sqrt z=1+O(t)$，便核对两个系数。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

设 $t=1-k^2=(1-k)(1+k)$。代入参数形式给

$$
\mathcal K(k)=-\tfrac12\log(1-k)+\log4-\tfrac12\log(1+k)
                  +O((1-k)|\log(1-k)|).
$$

令 $k\uparrow1$，$\log(1+k)$ 的差为 $O(1-k)$，所以有限常数为 $\log4-\tfrac12\log2=\frac32\log2$。对数系数未变，有限常数却因参数尺度不同而改变。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

令 $\delta=-\eta$。由 Laurent 展开，$\eta A_{-\eta}\to-C$，$\eta B_{-\eta}\to C$。现在 $t^\delta=e^u$，而两个规则因子都趋一。因此

$$
\lim_{\eta\downarrow0}\eta F(a,b;a+b-\eta;1-e^{-u/\eta})
=C(e^u-1).
$$

这一侧与正参数侧的 $C(1-e^{-u})$ 不同；差别正来自幂型模式在参数两侧变成了放大因子或衰减因子。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

因为 $z=1-t$，实际微分的是已知的解析因子与 $\log t$，

$$
\frac{d}{dz}F(a,b;a+b;z)
=C\left[H'(t)\log t+\frac{H(t)}{t}-D'(t)\right].
$$

$H(t)=1+O(t)$，两个解析导数在零附近有界，因而结果为 $C/t+O(\log(1/t))$。若只知道一个余项是 $O(t|\log t|)$，仍可以额外带有快速振荡；大小的上界本身不控制其导数。这里正是保留了解析结构，才允许给导数下结论。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

$\phi_z'(t)=1-z\sinh t$，所以 $z\sinh t_0=1$；因 $\sinh$ 严格递增，解唯一。利用 $\cosh^2-\sinh^2=1$ 得 $z\cosh t_0=s$，且 $e^{t_0}=\sinh t_0+\cosh t_0=(1+s)/z$。因此 $\phi_z(t_0)=\log((1+s)/z)-s=-\eta(z)$。第二、三、四阶导数依次为 $-z\cosh t$、$-z\sinh t$、$-z\cosh t$，在 $t_0$ 恰为 $-s,-1,-s$。三阶导数的常数值就是鞍点方程本身。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$s'=z/s$，所以

$$
\eta'(z)=z/s+1/z-z/(s(1+s))=1/z+z/(1+s)=s/z.
$$

在 $z\downarrow0$ 时，$s=1+z^2/2+O(z^4)$，$\log(1+s)=\log2+z^2/4+O(z^4)$，故 $\eta(z)=1+\log(z/2)+z^2/4+O(z^4)$。但在大阶公式中 $\eta$ 还乘以 $\nu$，在指数内丢掉的 $O(z^4)$ 不一定是小量；同时原大阶积分余项只在固定正实紧区间一致。这两点都需要另行估计，才能处理双参数极限。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

令 $E(t)=e^{-x\cosh t}$。直接有 $E''=(x^2\sinh^2 t-x\cosh t)E$。在积分内按 $x$ 求导，从而

$$
x^2K_\nu''+xK_\nu'-x^2K_\nu
=\int_0^\infty E''(t)\cosh(\nu t)\,dt.
$$

右侧两次分部积分后留下 $\nu^2\int_0^\infty E(t)\cosh(\nu t)\,dt$。边界项是 $E'\cosh(\nu t)$ 与 $E\,\nu\sinh(\nu t)$ 在两端的差；在零点，$E'(0)=0$ 且 $\sinh0=0$；在无穷处，$e^{-x\cosh t}$ 压住所有出现的指数增长项。对固定正 $x$ 附近的求导，也可用同样的衰减统一支配。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$p\in(0,1)$，所以 $p(3-5p^2)=0$ 的唯一可用解是 $p=\sqrt{3/5}$，即 $s^2=5/3$ 与 $z=\sqrt{2/3}$。在这个点，相对展开的 $1/\nu$ 项正好消失，首项的相对误差从通用的 $O(\nu^{-1})$ 改善为 $O(\nu^{-2})$。这并不保证下一项非零，也不保证邻域里的一阶系数恒等于零。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

设 $b(t)=\cosh t$、$A=s$。求导与未求导积分的比值去掉共同的 Gaussian 因子后，为带 $b$ 的期望再乘负号。带振幅的首项系数等于 $b''(t_0)/(2A)+b'(t_0)\phi'''(t_0)/(2A^2)+b(t_0)c_1$，其中 $c_1$ 是振幅为一时的修正。做商时，后面 $b(t_0)c_1$ 与分母的一阶项抵消。利用 $b(t_0)=b''(t_0)=s/z$、$b'(t_0)=1/z$ 和 $\phi'''(t_0)=-1$，剩下

$$
\frac{b''(t_0)}{2s}+\frac{b'(t_0)\phi'''(t_0)}{2s^2}
=\frac1{2z}-\frac1{2zs^2}=\frac{z}{2s^2}.
$$

所以比值为 $-s/z-z/(2\nu s^2)+O(\nu^{-2})$，一致性与 44.3 的尾部估计相同。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

展开 $e^{xt}=\sum_{k\ge0}(xt)^k/k!$，在 $[-1,1]$ 上绝对一致收敛，乘上可积权允许逐项积分。奇次项消失；偶次项用 $u=t^2$ 得 $\int_{-1}^1 t^{2m}(1-t^2)^{\nu-1/2}dt=B(m+\tfrac12,\nu+\tfrac12)$。因此只需将它写成两个 Gamma 因子的商，再用 $\Gamma(m+\tfrac12)=\sqrt\pi(2m)!/(4^m m!)$，立刻得到

$$
I_\nu(x)=\sum_{m=0}^\infty\frac{(x/2)^{2m+\nu}}{m!\,\Gamma(m+\nu+1)}.
$$

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

$a'/a=t/(1-t^2)$，再求导并加平方，得到 $a''/a=(1+2t^2)/(1-t^2)^2$。另一方面 $\phi''=-2(1+t^2)/(1-t^2)^2$，继续求两次导数，分别是 $-4t(3+t^2)/(1-t^2)^3$ 与 $-12(1+6t^2+t^4)/(1-t^2)^4$，在 $v$ 代入即是列式。以 $24e^3$ 作公分母，$L+1/24$ 的分子为

$$
6(1+2r)e^2-12r(3+r)e-9(1+6r+r^2)e+10r(3+r)^2+e^3
=3de^2-5d^3.
$$

除回去得到 $u_1(d/e)$。令 $r=0$ 得 $-2/24=-1/12$，与 $p=1$ 一致。但这是系数多项式的代数延拓；定理采用 $z>0$ 的正实紧区间，而且指数含 $\log z$，不能把 $z=0$ 当成公式已经控制的参数点。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

记 $U=u_1(p)$。乘积的相对系数是 $(1+U/\nu+O(\nu^{-2}))(1-U/\nu+O(\nu^{-2}))=1+O(\nu^{-2})$；再乘公共首项 $1/(2\nu s)$，故绝对误差为 $O(\nu^{-3})$。做商时分母的倒数又把 $+U/\nu$ 变为 $-U/\nu$，与分子的修正叠加，得到 $\pi e^{-2\nu\eta(z)}(1-2U/\nu+O(\nu^{-2}))$。商的误差仍需乘其指数尺度才能写成绝对误差。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

带 $ta(t)$ 的积分除以带 $a(t)$ 的积分，首项是 $v$。做商时，乘以 $v$ 的公共项抵消；因 $(ta)'=a+ta'$、$(ta)''=2a'+ta''$，一阶修正只剩

$$
\frac{a'(v)}{A a(v)}+\frac{\phi'''(v)}{2A^2}
=\frac{v d}{2e}-\frac{v(3+r)d}{2e^2}
=-\frac{vd}{e^2}=-\frac{z}{2s^2}.
$$

最后加上 $x^\nu$ 对数导数的 $1/z$，且 $1/z+v=s/z$，得到所求。这里没有对带 $O$ 的函数值直接求导。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

两参数都落在同一个正实紧区间，故可以用一致展开。指数差满足 $\nu(\eta(z+h/\nu)-\eta(z))\to h\eta'(z)=hs/z$；两份 Gaussian 首项相乘后乘 $2\nu s$，结果趋于一。因此极限是 $e^{-hs/z}$；$h=0$ 给同点极限一。若 $z_+>z_-$ 是固定的两个参数，$\eta(z_+)-\eta(z_-)>0$ 不再随 $\nu$ 缩小，乘一个 $2\nu s$ 型因子后的值仍趋于零。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

两份级数相加，奇次项消失，偶次项为

$$
2\sum_{k\ge1}\frac{z^{2k}}{(2k)^2}
=\frac12\operatorname{Li}_2(z^2).
$$

令 $z\uparrow1$，两边各项的绝对值都由 $\sum_{n\ge1}1/n^2$ 控制，因此允许取端点极限，得 $\zeta(2)+\operatorname{Li}_2(-1)=\zeta(2)/2$，即 $\operatorname{Li}_2(-1)=-\zeta(2)/2$。交错或正号都适用这个统一绝对收敛界。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

反射式左侧两项都为 $\operatorname{Li}_2(1/2)$，而 $\log(1/2)^2=(\log2)^2$，所以 $2\operatorname{Li}_2(1/2)=\zeta(2)-(\log2)^2$，再除以二。求导相等只能说明两边相差一个常数；必须在一个点检查值，或取合法的端点极限，才能确定该常数。本章利用 $x\downarrow0$ 得到它。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

$w=x/(x-1)$ 的导数为 $-1/(x-1)^2$。又 $1-w=1/(1-x)$，故

$$
-\log(1-w)\frac{w'}w
=-\frac{\log(1-x)}{x(x-1)}
=\frac{\log(1-x)}{x(1-x)}.
$$

这和 $-\operatorname{Li}_2(x)-\frac12\log^2(1-x)$ 的导数一致，零点归一值也一致。令 $x=1/2$，$w=-1$，得到

$$
\operatorname{Li}_2(-1)
=-\tfrac12(\zeta(2)-(\log2)^2)-\tfrac12(\log2)^2=-\tfrac12\zeta(2).
$$

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

在 $0<x<1$ 展开 $-\log(1-x)/x=\sum_{n\ge1}x^{n-1}/n$。所有项非负，部分和单调增加，故由单调收敛，

$$
\int_0^1\frac{-\log(1-x)}x\,dx
=\sum_{n\ge1}\frac1n\int_0^1x^{n-1}\,dx
=\sum_{n\ge1}\frac1{n^2}=\zeta(2).
$$

结果有限已说明端点奇性可积；不需要先假设在闭区间上有一致收敛。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

在上侧 $\log(1-(x+i0))=\log(x-1)-i\pi$，所以导数虚部为 $+\pi/x$。从 $1$ 积分到 $2$，初始虚部为零，得上侧虚部 $+\pi\log2$；下侧由共轭为 $-\pi\log2$，二者差是 $2\pi i\log2$。若上侧对数的虚部误写为 $+\pi$，代入 $-\log(1-z)/z$ 就会把导数虚部写成负数，继而把切线差整体写成 $-2\pi i\log2$。错误来自 $1-z$ 改变接近方向。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

$H_2=3/2$，所以

$$
F_3(t)=\zeta(3)-\zeta(2)t+
\frac{t^2}{2}(3/2-\log t)+\frac{t^3}{12}-\frac{t^4}{288}+O(t^6).
$$

从原始积分关系 $F_3(t)=\zeta(3)-\int_0^tF_2(u)\,du$ 再独立核对：$F_2(u)=\zeta(2)+u\log u-u-u^2/4+u^3/72+O(u^5)$。积分常数项给 $-\zeta(2)t$，对数与线性积分合成为 $t^2(3/2-\log t)/2$；后两次幂分别给 $t^3/12$ 与 $-t^4/288$。因此无需对未知余项直接求导也能验证这些系数。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

$m=2$ 时，$\zeta(2)-F_2(t)=t\log(1/t)+t+O(t^2)$，除以主项后极限为一。换回 $z=e^{-t}$，有 $t=-\log z\sim1-z$ 当 $z\uparrow1$，且 $\log(1/t)/\log(1/(1-z))\to1$。所以

$$
\zeta(2)-\operatorname{Li}_2(z)\sim(1-z)\log\frac1{1-z}.
$$

虽然两端函数值都有限，其差却并非普通的一次线性项。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

由微分关系，$F_4'=-F_3$、$F_4''=F_2$、$F_4'''=-F_1$。前面三者分别趋向 $\zeta(4),-\zeta(3),\zeta(2)$。而 $F_1(t)=-\log t+O(t)\to+\infty$，故 $F_4'''(0+)=-\infty$，没有有限的右极限。这与展开中三次对数项相符。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

由 $J_3(1+)=0$，积分 $J_3'=2\pi i(\log x)/x$ 得 $J_3(x)=\pi i(\log x)^2$。再用 $J_4'=J_3/x$ 和零阈值，得到

$$
J_4(x)=\frac{\pi i}{3}(\log x)^3
=\frac{2\pi i}{3!}(\log x)^3.
$$

若方向改为从下侧减上侧，则整条差变号。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

余项满足

$$
\left|\sum_{n>N}\frac{z^n}{n^m}\right|
\le\sum_{n=N+1}^\infty\frac{r^n}{n^m}
\le\frac{r^{N+1}}{(N+1)^m}\sum_{j=0}^\infty r^j
=\frac{r^{N+1}}{(N+1)^m(1-r)}.
$$

在固定 $r<1$ 时，它给一个直接可核对的几何截断证书。但 $r\uparrow1$ 时分母退化，级数的有效项数可能显著增长；即使 $m\ge2$ 时实际函数值有限，这个估计也不再准确。阈值展开专门描述靠近一时的对数与低阶项；应用时应按距离一的位置选择证据，而不是把远离阈值的几何误差界硬套过去。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**解答。** 换元 $\theta\mapsto\pi/2-\theta$ 交换正弦与余弦的平方，给出对称性。正数 $c$ 从分母提取后即有 $I(ca,cb)=I(a,b)/c$。又有 $a^2\cos^2\theta+a^2\sin^2\theta=a^2$，故 $I(a,a)=\pi/(2a)$。平均迭代的两种平均都对称、正齐次，并保持已经相等的两个参数不变。取极限得到 $\operatorname{AGM}(b,a)=\operatorname{AGM}(a,b)$、$\operatorname{AGM}(ca,cb)=c\operatorname{AGM}(a,b)$ 及 $\operatorname{AGM}(a,a)=a$，因而公式保留三个关系。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**解答。** 展开 $y^2=x^2-2ab+a^2b^2/x^2$，于是

$$
x^2(y^2+(a+b)^2)=x^4+(a^2+b^2)x^2+a^2b^2.
$$

同时 $y^2+4ab=(x+ab/x)^2$。由于 $x+ab/x>0$，得到 $\sqrt{y^2+4ab}/x=1+ab/x^2=dy/dx$。此外 $x$ 趋零时 $y\to-\infty$，$x$ 趋无穷时 $y\to+\infty$，导数为正，故换元合法。偶性将全轴积分化为正半轴积分的两倍；再令 $y=2t$，分子变成 $2dt$，分母为

$$
4\sqrt{\bigl(t^2+((a+b)/2)^2\bigr)(t^2+ab)}.
$$

两个因子 $2$ 与分母的 $4$ 抵消。若有参数为零，换元不再把正半轴映到全轴，且原积分会出现发散，因此不能直接套用此证明。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**解答。** 记 $\delta_n=a_n-b_n$。由差的平方恒等式与 $a_n,b_n\ge b_0$，

$$
\delta_{n+1}=\frac{\delta_n^2}{2(\sqrt{a_n}+\sqrt{b_n})^2}
\le \frac{\delta_n^2}{8b_0}.
$$

另一方面，$\sqrt{a_nb_n}\ge b_n$，故 $\delta_{n+1}\le(a_n+b_n)/2-b_n=\delta_n/2$。后一估计没有要求初始差已经小，因此保证全程至少线性收敛；当 $\delta_n<4b_0$，前者强于后者，且 $\delta_n/b_0$ 趋零时体现二次误差收缩。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**解答。** 第一次为 $a_1=(4+1)/2=5/2,\ b_1=\sqrt{4}=2$；第二次为 $a_2=(5/2+2)/2=9/4,\ b_2=\sqrt{5}$。于是

$$
\frac{2\pi}{9}\le I(4,1)\le\frac{\pi}{2\sqrt5}.
$$

这里使用的是一致保持的积分值，而不是用第二次参数直接代替其极限。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**解答。** 若 $m_2>m_1$，则当 $\sin\theta\ne0$ 时 $1-m_2\sin^2\theta<1-m_1\sin^2\theta$，两者均正，所以取倒平方根后严格增大。这在正测度的角度集合上成立，积分严格增大。令 $m\uparrow1$，被积函数单调趋于 $1/\cos\theta$，且令 $u=\pi/2-\theta$ 时 $1/\cos\theta=1/\sin u\ge1/u$。故极限积分发散，单调收敛给 $K(m)\to+\infty$。完全不必把正参数公式延拓到零参数。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**解答。** 对 $0\le m\le1/2$，令 $z=m\sin^2\theta$，则二项展开具有一致的三阶余项：

$$
(1-z)^{-1/2}=1+\tfrac12 z+\tfrac38z^2+O(z^3),\qquad
(1-z)^{1/2}=1-\tfrac12 z-\tfrac18z^2+O(z^3).
$$

由 $\int_0^{\pi/2}\sin^2\theta\,d\theta=\pi/4$、$\int_0^{\pi/2}\sin^4\theta\,d\theta=3\pi/16$，得

$$
K(m)=\frac\pi2(1+m/4+9m^2/64+O(m^3)),\qquad
E(m)=\frac\pi2(1-m/4-3m^2/64+O(m^3)).
$$

积分微分公式在零点邻域同样可以用统一正下界证明，$E'(m)=-\pi/8+O(m)$。而 $(E-K)/(2m)=-\pi/8+O(m)$，两者吻合。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**解答。** 设 $s=\sin^2\theta$，$D=1-ms$。乘积求导给

$$
G'=\frac{1-2s}{\sqrt D}+\frac{ms(1-s)}{D^{3/2}}
=\frac{(1-2s)D+ms(1-s)}{D^{3/2}}
=\frac{1-2s+ms^2}{D^{3/2}}.
$$

另有 $(1-s)D-(1-m)s=1-2s+ms^2$。由于 $G$ 的两端都为零，积分

$$
\int_0^{\pi/2}(1-s)D^{-1/2}\,d\theta
=(1-m)\int_0^{\pi/2}sD^{-3/2}\,d\theta.
$$

左边乘 $m$ 正是 $E-(1-m)K$，右边乘 $m$ 是 $2m(1-m)K'$；约去正因子即得所求公式。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**解答。** 由第二式 $E=2m(1-m)K'+(1-m)K$，求导得

$$
E'=2m(1-m)K''+(3-5m)K'-K.
$$

但第一式另给 $E'=(E-K)/(2m)=(1-m)K'-K/2$。将两个表达式相等并移项，

$$
2m(1-m)K''+(2-4m)K'-K/2=0.
$$

除以二得 $m(1-m)K''+(1-2m)K'-K/4=0$。第一公式用到 $2m$ 的除法，第二公式用到 $2m(1-m)$ 的除法，因此本推导在 $0<m<1$ 有效；端点不能靠这些除法直接处理。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**解答。** 若 $0<m\le1/2$，则 $1-m\sin^2\theta\ge1/2$。故

$$
|E(m)-K(m)|=m\int_0^{\pi/2}\frac{\sin^2\theta}{\sqrt{1-m\sin^2\theta}}\,d\theta
\le \frac{\pi\sqrt2}4m.
$$

又有 $1-(1-m)\sin^2\theta\ge m$，得 $K(1-m)\le\pi/(2\sqrt m)$。相乘得到

$$
|(E(m)-K(m))K(1-m)|\le \frac{\pi^2\sqrt2}8\sqrt m\longrightarrow0.
$$

这一量级足以取极限，无须知道第一类函数的对数发散的精确首项。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**解答。** 此时互补参数等于原参数，令 $k=K(1/2)>0,e=E(1/2)$，关系变成 $2ke-k^2=\pi/2$，于是 $e=k/2+\pi/(4k)$。若计算出的两值为 $\widehat{k},\widehat{e}$，可检查残差

$$
R=2\widehat{k}\widehat{e}-\widehat{k}^{\,2}-\pi/2.
$$

如果程序在相同参数约定下算得准确，残差应很小。不过零残差只说明两者符合这条关系，不能独立保证两个值都正确，故最好与有独立误差控制的 AGM 夹界或积分计算合用。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**解答。** 对 $0\le m<1$，积分被积式满足 $1\le(1-m\sin^2\theta)^{-1/2}\le(1-m)^{-1/2}$。所以 $F$ 的导数严格正，$F(\phi)\ge\phi$ 当 $\phi\ge0$，$F(\phi)\le\phi$ 当 $\phi\le0$。因连续性与两端极限，$F$ 严格递增且覆盖全实轴。有反函数 $\phi=\operatorname{am}(u\mid m)$，微分得

$$
\phi'=1/F'(\phi)=\sqrt{1-m\sin^2\phi}=d.
$$

于是 $s'=\cos\phi\cdot\phi'=cd$，$c'=-\sin\phi\cdot\phi'=-sd$。又 $d^2=1-m\sin^2\phi$、$d>0$，微分并除以 $2d$ 得 $d'=-msc$。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**解答。** 对三元系统计算

$$
(s^2+c^2)'=2scd-2csd=0,\qquad
(d^2+ms^2)'=-2mdsc+2mscd=0.
$$

初值 $(0,1,1)$ 令常数均为一。由 $s'=cd$ 再求导，

$$
s''=c'd+cd'=-sd^2-ms c^2=-s(1-ms^2)-ms(1-s^2)
=-(1+m)s+2ms^3.
$$

另外平方一阶式得 $(s')^2=c^2d^2=(1-s^2)(1-ms^2)$。二阶式中并未在 $s'$ 为零处作除法，因此包含各转折点。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**解答。** 被积式 $q(\theta)=(1-m\sin^2\theta)^{-1/2}$ 是 $\pi$ 周期函数且 $q(\pi-\theta)=q(\theta)$，所以 $\int_0^\pi q=2K$。任意 $\phi$ 都有 $\int_\phi^{\phi+\pi}q=2K$，得 $F(\phi+\pi)=F(\phi)+2K$。从逆函数唯一性推出振幅增加 $\pi$，故 $s,c$ 反号而 $d$ 不变。在 $u=3K=K+2K$，由 $s(K)=1,c(K)=0,d(K)=\sqrt{1-m}$ 得

$$
s(3K)=-1,\qquad c(3K)=0,\qquad d(3K)=\sqrt{1-m}.
$$

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**解答。** 在 $-\pi/2<\phi<\pi/2$ 内，令 $t=\sin\theta$，则 $dt=\cos\theta\,d\theta$，$\cos\theta>0$：

$$
\int_0^\phi\sec\theta\,d\theta=\int_0^{\sin\phi}\frac{dt}{1-t^2}
=\operatorname{artanh}(\sin\phi).
$$

由 $u$ 的定义得 $\sin\phi=\tanh u$，且正的 $\cos\phi=\sqrt{1-\tanh^2u}=\operatorname{sech}u$，$d$ 也等于该正平方根。双曲函数导数 $\tanh' u=\operatorname{sech}^2u$、$\operatorname{sech}'u=-\operatorname{sech}u\tanh u$ 表明它们满足 $s'=cd$、$c'=-sd$、$d'=-sc$；初值也是 $(0,1,1)$。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**解答。** 取随参数变化的 $u_m=3K(m)$。由半周期或振幅公式，$s(u_m\mid m)=-1$。第四十八章已证 $K(m)\to+\infty$，于是 $\tanh u_m\to1$。所以

$$
\sup_{u\in\mathbb R}|\operatorname{sn}(u\mid m)-\tanh u|
\ge|-1-\tanh(3K(m))|\longrightarrow2.
$$

由两函数绝对值不超过一，实际上该上确界的极限为二。这与固定紧区间的一致收敛不矛盾，因为这里用于比较的自变量 $3K(m)$ 并未被固定在任何有界区间内。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**解答。** 展开两个平方，$A^2$ 中的交叉项 $2sbe\,acd$ 与 $B^2$ 中的交叉项 $-2cb\,sade$ 抵消。剩下

$$
A^2+B^2=b^2(c^2+s^2e^2)+a^2d^2(c^2+s^2e^2)
=(c^2+s^2e^2)(b^2+a^2d^2).
$$

由 $c^2=1-s^2,e^2=1-ma^2$，第一括号为 $1-ms^2a^2$；第二括号同样为该值。另有 $mA^2$ 与 $C^2$ 的交叉项相消，余项为

$$
C^2+mA^2=(d^2+ms^2b^2)(e^2+ma^2c^2).
$$

第一括号等于 $1-ms^2+m s^2(1-a^2)=\Delta$，第二括号也等于 $\Delta$。因此两个等式成立。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**解答。** $a,b,e$ 固定，故 $A'=s'be+a(c'd+cd')=cdbe-as(d^2+mc^2)$，$\Delta'=-2ms s'a^2=-2mscda^2$。将 $A'\Delta-A\Delta'$ 展开，第一组为 $cdbe(1+ms^2a^2)$，剩下为 $-as$ 乘上

$$
\begin{aligned}
(d^2+mc^2)\Delta-2ma^2c^2d^2
&=d^2+mc^2-ma^2(s^2d^2+ms^2c^2+2c^2d^2)\\
&=d^2+mc^2-ma^2(d^2+c^2)\\
&=d^2e^2+mc^2b^2.
\end{aligned}
$$

中间使用 $s^2+c^2=1$ 与 $d^2+ms^2=1$。另一方面展开 $(cb-sade)(de-msacb)$ 得同一个第一组与剩余组，故等于 $BC$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**解答。** 两个守恒式微分得

$$
\tilde c(\tilde c'+\tilde s\tilde d)=0,\qquad
\tilde d(\tilde d'+m\tilde s\tilde c)=0.
$$

因 $\tilde d^2=1-m\tilde s^2\ge1-m>0$，每点都可除以 $\tilde d$ 得第二关系。第一关系只在 $\tilde c\ne0$ 处可直接除法。由原函数及分母的实解析性，$\tilde c$ 也实解析。它不恒为零：若 $b\ne0$，在 $u=0$ 值非零；若 $b=0$，则 $a=\pm1$，分子导数 $B'(0)=-ae\ne0$。故零点离散，非零点稠密，由两边连续性将第一导数关系延至全部实点。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**解答。** 当 $v=K$，$(a,b,e)=(1,0,k')$、$\Delta=d^2$，故

$$
s(u+K)=c/d,\quad c(u+K)=-k's/d,\quad d(u+K)=k'/d.
$$

再以 $u+K$ 作出发点应用一次，三个结果分别为 $(-k's/d)/(k'/d)=-s$、$-k'(c/d)/(k'/d)=-c$、$k'/(k'/d)=d$。由于 $k'>0,d>0$，除法合法。若 $m=0$，$d=k'=1$、$K=\pi/2$，上述公式恰是 $\sin$ 与 $\cos$ 的 $\pi/2$ 和 $\pi$ 平移式。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**解答。** 取 $a=s,b=c,e=d$，分母为 $1-ms^4$，三个分子分别 $2scd,c^2-s^2d^2,d^2-ms^2c^2$，正是二倍角公式。指定 $m=1/2,s=c=1/\sqrt2$ 时，$d=\sqrt3/2$。于是分母 $7/8$，三个分子分别为 $\sqrt3/2,1/8,5/8$，故

$$
s(2u)=4\sqrt3/7,\qquad c(2u)=1/7,\qquad d(2u)=5/7.
$$

平方核对给 $48/49+1/49=1$ 以及 $25/49+(1/2)(48/49)=1$，与两个守恒量一致。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**解答。** 令 $\phi=\operatorname{am}(u)$，$\phi'=d(u)=\sqrt{1-m\sin^2\phi}$，则

$$
\mathcal E'(u)=\sqrt{1-m\sin^2\phi}\,\phi'=d(u)^2.
$$

因 $\mathcal E(0)=0$，得到 $\mathcal E(u)=\int_0^u d(t)^2\,dt$。由 $d$ 的半周期关系，$\mathcal E(u+2K)-\mathcal E(u)=\int_u^{u+2K}d(t)^2dt$ 与 $u$ 无关。同时 $\operatorname{am}(2K)=\pi$，角度积分被积式关于 $\pi/2$ 对称，因此 $\mathcal E(2K)=2E$，即所求漂移。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**解答。** 在 $0<u<K$，振幅严格位于 $(0,\pi/2)$，故 $s,c,d>0$。因为 $m>0$，导数 $(d^2)'=-2mdsc<0$。函数 $d^2$ 从值一连续且严格降到 $1-m$，其区间平均为 $K^{-1}\int_0^Kd(t)^2dt=E/K$，严格位于这两个端点之间。因 $Z'(u)=d^2-E/K$，恰有一个点使导数零，且由正变负。又 $Z(0)=Z(K)=0$，严格增加至该点后严格减少到零，所以区间内部恒正，而且最大点唯一。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**解答。** $a=(S c d-s C D)/(1-ms^2S^2)$，乘以 $cdS+sCD$ 时出现平方差。展开得

$$
\begin{aligned}
S^2 c^2 d^2-s^2 C^2D^2
&= S^2(1-s^2)(1-ms^2)-s^2(1-S^2)(1-mS^2)\\
&= S^2-s^2+ms^2 S^2(s^2-S^2)\\
&=(S^2-s^2)(1-ms^2S^2).
\end{aligned}
$$

因为实轴上 $|s|,|S|\le1$ 且 $m<1$，分母至少为 $1-m>0$，故约去后得到 $a(cdS+sCD)=S^2-s^2$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**解答。** 取 $v=K$，有 $Z(K)=0,s(K)=1$。加法公式给

$$
Z(u+K)=Z(u)-m s(u)s(u+K).
$$

由第五十一章的四分之一周期公式 $s(u+K)=c(u)/d(u)$，得

$$
Z(u+K)=Z(u)-\frac{m s(u)c(u)}{d(u)}.
$$

这里 $d$ 在实轴严格正。当 $m=0$ 时两边均为零，符合退化情形。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**解答。** 由 $Z$ 的奇性，$L(-u)=\int_0^{-u}Z(t)dt=-\int_0^uZ(-v)dv=L(u)$，故 $L$ 为偶函数。周期 $2K$ 内的 $Z$ 积分为零，可在对称区间 $[-K,K]$ 直接计算。因此 $L(u+2K)-L(u)=\int_u^{u+2K}Z=0$，所以 $L$ 周期为 $2K$。于是 $L(K+v)=L(v-K)$（减去周期），再由偶性等于 $L(K-v)$。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**解答。** 写 $\phi=\operatorname{am}(u)$，有 $d\phi/du=\sqrt{1-m\sin^2\phi}$. 链式法则给

$$
\frac{d}{du}\Pi(\nu;\phi\mid m)
=\frac{\sqrt{1-m\sin^2\phi}}{(1-\nu\sin^2\phi)\sqrt{1-m\sin^2\phi}}
=\frac1{1-\nu s(u)^2}.
$$

这在实轴因 $m<1,\nu<1$ 均无除零困难。若 $\nu=0$，导数恒为一，且在 $u=0$ 初值为零，故不完全积分恰等于 $u$；也可以直接认出它就是振幅的反定义积分。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**解答。** 令 $a=s(v),b=c(v),e=d(v)$。由于 $Z(-v)=-Z(v)$ 与 $s(-v)=-a$，

$$
\begin{aligned}
Z(u+v)&=Z(u)+Z(v)-ms(u)a s(u+v),\\
Z(u-v)&=Z(u)-Z(v)+ms(u)a s(u-v).
\end{aligned}
$$

相减再减 $2Z(v)$，得到 $-ms(u)a(s(u+v)+s(u-v))$。加法分子中的第二项 $a c(u)d(u)$ 在两式相加时抵消，剩 $2s(u)be/(1-ms(u)^2a^2)$。代入 $\nu=ma^2$，

$$
-\frac a{2be}\bigl(Z(u+v)-Z(u-v)-2Z(v)\bigr)
=\frac{\nu s(u)^2}{1-\nu s(u)^2}.
$$

加一即得到 $1/(1-\nu s(u)^2)$。由于所选 $0<v<K$，$b,e$ 均正，所以除法均有效。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**解答。** 将权重恒等式从零积分至 $u$，由 $L'=Z$，

$$
\begin{aligned}
\int_0^u \bigl(Z(t+v)-Z(t-v)\bigr)dt
&=L(u+v)-L(v)-L(u-v)+L(-v)\\
&=L(u+v)-L(u-v).
\end{aligned}
$$

故得到

$$
\Pi(\nu;\operatorname{am}(u)\mid m)
=u+\frac a{be}\left(u Z(v)-\frac{L(u+v)-L(u-v)}2\right).
$$

当 $u=K$ 时，振幅为 $\pi/2$，又 $L(K+v)=L(K-v)$ 由偶性和周期性给出，故 $\Pi(\nu\mid m)=K(1+aZ(v)/(be))$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**解答。** 令 $D=1-m\sin^2\theta$。当 $\nu=m$ 时，

$$
\Pi(m\mid m)=\int_0^{\pi/2}D^{-3/2}\,d\theta
=\int_0^{\pi/2}D^{-1/2}\,d\theta+m\int_0^{\pi/2}\frac{\sin^2\theta}{D^{3/2}}\,d\theta
=K(m)+2mK'(m).
$$

在 $0<m<1$，由第四十九章 $K'=(E-(1-m)K)/(2m(1-m))$，得到 $\Pi(m\mid m)=E/(1-m)$。若 $m=0$，两边均为 $\pi/2$，无需在零处使用带 $m$ 分母的导数公式。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**解答。** 当 $m=0$，取 $x=\tan\theta$，则 $d\theta=dx/(1+x^2)$，$\sin^2\theta=x^2/(1+x^2)$。故

$$
\Pi(\nu\mid0)=\int_0^\infty\frac{dx}{1+(1-\nu)x^2}
=\frac1{\sqrt{1-\nu}}\int_0^\infty\frac{dt}{1+t^2}
=\frac{\pi}{2\sqrt{1-\nu}},
$$

其中 $t=\sqrt{1-\nu}\,x$。从而 $\sqrt{1-\nu}\,\Pi(\nu\mid0)=\pi/2$ 对每个 $\nu<1$ 都成立，与一般首项在 $m=0$ 的情形完全一致。不过一般证明的控制函数含 $(1-m)^{-1/2}$，$m\uparrow1$ 时该常数发散，且根号分母在边界附近的尺度也可能随 $m$ 改变。因此固定参数的极限不能代替联合极限分析。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**解答。** 在 $R_F(\lambda x,\lambda y,\lambda z)$ 中取 $t=\lambda u$，$dt=\lambda du$，根号因子合计贡献 $\lambda^{3/2}$，因此剩余因子 $\lambda^{-1/2}$。$R_J$ 除此以外还有因子 $t+\lambda q=\lambda(u+q)$，故齐次次幂为 $-3/2$。$R_D$ 为第四参数等于第三参数的特例，所以同样为 $-3/2$ 次齐次。等参数时，

$$
R_F(a,a,a)=\frac12\int_0^\infty(t+a)^{-3/2}dt
=\frac12(2a^{-1/2})=a^{-1/2},
$$

$$
R_J(a,a,a,a)=\frac32\int_0^\infty(t+a)^{-5/2}dt
=\frac32\left(\frac23a^{-3/2}\right)=a^{-3/2}.
$$

后式即 $R_D(a,a,a)$。这些直接积分也核对了定义中的归一化因子。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**解答。** 令 $s=\sin\phi>0$，在 $0<\theta<\phi$ 先取 $u=\sin\theta$，然后令 $t=s^2/u^2-1$。则

$$
d\theta=\frac{du}{\sqrt{1-u^2}},\quad
du=-\frac{s\,dt}{2(t+1)^{3/2}},
$$

且两个平方根分别为 $\sqrt{t+x}/\sqrt{t+1}$、$\sqrt{t+y}/\sqrt{t+1}$，其中 $x=1-s^2,y=1-ms^2$。积分端点 $u=0$、$u=s$ 分别对应 $t=\infty$、$t=0$，因而

$$
F(\phi\mid m)=\frac s2\int_0^\infty\frac{dt}{\sqrt{(t+x)(t+y)(t+1)}}=sR_F(x,y,1).
$$

$\phi=\pi/2$ 时 $x=0$，$y=1-m>0$。在开区间内换元导数正常，端点的新核至多为 $t^{-1/2}$，故用紧子区间换元后取极限即可，并不要求端点处导数非零。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**解答。** 第二类的被积函数是第一类乘以 $1-mu^2$，代入 $u^2=s^2/(t+1)$ 得

$$
E(\phi\mid m)
=F(\phi\mid m)-\frac{ms^3}{2}\int_0^\infty
\frac{dt}{(t+1)\sqrt{(t+x)(t+y)(t+1)}}
=sR_F-\frac{ms^3}{3}R_D(x,y,1).
$$

第三类额外因子为 $(1-\nu s^2/(t+1))^{-1}=(t+1)/(t+q)=1+\nu s^2/(t+q)$，其中 $q=1-\nu s^2>0$。因此

$$
\Pi(\nu;\phi\mid m)
=sR_F(x,y,1)+\frac{\nu s^3}{3}R_J(x,y,1,q).
$$

当 $\nu=0$ 时第二项为零，故 $\Pi(0;\phi\mid m)=F(\phi\mid m)$，也可从原积分定义直接得到。两类新积分的 $1/3$ 来自换元中的 $1/2$ 与 $R_D,R_J$ 定义中的 $3/2$ 之比。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**解答。** 对正参数，把 $x$ 限在紧的正邻域内，则对 $x$ 的被积函数导数在零点附近一致有界，无穷远以常数倍 $t^{-5/2}$ 控制，故可在积分内求导：

$$
\partial_xR_F=-\frac14\int_0^\infty
\frac{dt}{(t+x)\sqrt{(t+x)(t+y)(t+z)}}
=-\frac16R_J(x,y,z,x).
$$

齐次关系 $R_F(\lambda x,\lambda y,\lambda z)=\lambda^{-1/2}R_F(x,y,z)$ 对 $\lambda$ 在一处求导，得到 $x\partial_xR_F+y\partial_yR_F+z\partial_zR_F=-R_F/2$。代入三条对称的导数式并乘以 $-6$，即得

$$
xR_J(x,y,z,x)+yR_J(x,y,z,y)+zR_J(x,y,z,z)=3R_F(x,y,z).
$$

边界参数为零时不应未经新的可积性证明使用这些微分等式。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**解答。** 在充分小 $|h|$ 下三参数加 $h$ 后仍为正，换 $u=t+h$ 得

$$
R_F(x+h,y+h,z+h)=\frac12\int_h^\infty
\frac{du}{\sqrt{(u+x)(u+y)(u+z)}}.
$$

对 $h$ 在零处求导，由积分基本定理得 $-(2\sqrt{xyz})^{-1}$。左端为 $(\partial_x+\partial_y+\partial_z)R_F$，代入前题的三个微分式给 $\sum_{q\in\{x,y,z\}}R_J(x,y,z,q)=3/\sqrt{xyz}$，其中重复参数按三项重数计入。若 $x=y=z=a$，左端为 $3a^{-3/2}$ 与右端 $3/\sqrt{a^3}$ 一致；共同平移导数也可直接从 $(a+h)^{-1/2}$ 求得 $-a^{-3/2}/2$。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**解答。** 有 $u+x=a^2+ab+bc+ca=(a+b)(a+c)$，其余两项循环得到。由于 $da/dt=1/(2a)$ 等，

$$
\frac{du}{dt}=1+\frac12(a/b+b/a+b/c+c/b+c/a+a/c)
=\frac{(a+b)(b+c)(c+a)}{2abc}.
$$

后一等式由把三个和相乘检验：分子展开为六项形如 $a^2b$ 的项与 $2abc$。另一方面平方根 $\sqrt{(u+x)(u+y)(u+z)}=(a+b)(b+c)(c+a)>0$，因此换元后 $du/\sqrt{(u+x)(u+y)(u+z)}=dt/(2abc)$。积分范围从 $u=\lambda$ 到无穷远，给 $R_F(x,y,z)=2R_F(x+\lambda,y+\lambda,z+\lambda)$。最后用齐次性

$$
R_F\left(\frac{x+\lambda}{4},\frac{y+\lambda}{4},\frac{z+\lambda}{4}\right)=2R_F(x+\lambda,y+\lambda,z+\lambda)
$$

即得到倍换公式。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**解答。** 每对参数几何平均介于最小值 $l_j$ 和最大值 $u_j$，故 $3l_j\le\lambda_j\le3u_j$。所有参数都经过同一平移及同一正缩放，顺序不变，因此

$$
l_{j+1}=(l_j+\lambda_j)/4\ge l_j,\qquad
u_{j+1}=(u_j+\lambda_j)/4\le u_j,
$$

$$
u_{j+1}-l_{j+1}=(u_j-l_j)/4.
$$

由迭代极差趋零和夹逼，得共同极限。若最初最小值为零，另外两参数正，第一轮的 $\lambda_0>0$ 保证 $l_1>0$，故极限也是正。积分定义给 $R_F(u_j,u_j,u_j)\le R_F(x_j,y_j,z_j)\le R_F(l_j,l_j,l_j)$；由倍换及等参数值，即得所需区间。区间宽度通过有理化或均值定理可界为 $(u_j-l_j)/(2l_j^{3/2})=4^{-j}d_0/(2l_j^{3/2})$。这一界随迭代趋零，可作为精确算术的误差证书。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**解答。** 由 $\lambda=\sqrt{1\cdot4}+\sqrt{4\cdot9}+\sqrt{9\cdot1}=2+6+3=11$，新参数为

$$
(x_1,y_1,z_1)=\left(3,\frac{15}{4},5\right).
$$

最小与最大值分别三、五，由积分夹逼得到 $1/\sqrt5\le R_F(1,4,9)\le1/\sqrt3$。新参数的算术平均为 $(3+15/4+5)/3=47/12$，用平均值下界改善为

$$
\sqrt{\frac{12}{47}}\le R_F(1,4,9)\le\frac1{\sqrt3}.
$$

因为 $47/12<5$，新的下界确实严格强于原来的下界。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**解答。** 相对误差是 $\delta,-\delta,0$，积分乘积直接化为 $(1-\delta^2/(1+v)^2)^{-1/2}$。对 $|\delta|\le1/2$，用实变量 Taylor 公式及其在 $[0,1/4]$ 上统一有界的二阶导数：

$$
(1-\delta^2/(1+v)^2)^{-1/2}
=1+\frac{\delta^2}{2(1+v)^2}+O\left(\frac{\delta^4}{(1+v)^4}\right).
$$

乘以 $(1+v)^{-3/2}/2$ 积分，有界余项的包围函数可积，故

$$
R_F=A^{-1/2}\left(1+\frac{\delta^2}{4}\int_0^\infty(1+v)^{-7/2}dv+O(\delta^4)\right)
=A^{-1/2}(1+\delta^2/10+O(\delta^4)).
$$

这与一般二阶公式中 $S=2\delta^2$ 一致，且对称性消去了三次项。这里的四阶余项是由上述直接的二阶 Taylor 余项控制得出的，而不是仅凭函数偶性就断言光滑阶数。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**解答。** 初始三元组为 $(0,1/4,1)$，$\lambda_0=1/2$，第一轮为 $(1/8,3/16,3/8)$，故 $l_1=1/8$、$u_1=3/8$，原极差 $d_0=1$，新极差 $d_1=1/4$。对 $j\ge1$，$l_j\ge1/8$，所以宽度上界

$$
\frac{4^{-j}}{2l_j^{3/2}}\le8\sqrt2\,4^{-j}<12\,4^{-j}.
$$

取 $j=12$，$4^{12}=16\,777\,216>12\,000\,000$，由此宽度小于 $10^{-6}$。这是从原三元组开始计数的十二轮总迭代次数；第一轮已用于取得正的最小值。这一选择只是一个保证，实际可根据更紧的当轮参数区间提前结束。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**解答。** 写 $a=\sqrt x,b=\sqrt y,c=\sqrt z$，$\lambda=ab+bc+ca$。因为 $z>0$，$\partial_z\lambda=(a+b)/(2c)$。设 $X=x+\lambda,Y=y+\lambda,Z=z+\lambda$，需注意三个新参数都随 $z$ 变化，第三个额外有导数一。对 $R_F(x,y,z)=2R_F(X,Y,Z)$ 使用链式法则，

$$
-\frac16 R_D(x,y,z)
=2\left[-\frac{\lambda_z}{2\sqrt{XYZ}}-\frac{R_D(X,Y,Z)}6\right].
$$

乘以负六得 $R_D(x,y,z)=6\lambda_z/\sqrt{XYZ}+2R_D(X,Y,Z)$。而 $\sqrt{XYZ}=(a+b)(b+c)(c+a)$，所以

$$
\frac{6\lambda_z}{\sqrt{XYZ}}=\frac3{c(b+c)(c+a)}
=\frac3{\sqrt z(z+\lambda)}.
$$

最后由 $R_D(X/4,Y/4,Z/4)=8R_D(X,Y,Z)$，第二项等于 $(1/4)R_D(X/4,Y/4,Z/4)$，得所需倍换公式。即使 $x$ 或 $y$ 为零，因求导变量为严格正的 $z$，原积分内参数微分仍由可积的根号奇性界保证合法。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**解答。** 等参数 $a>0$ 时，$\lambda=3a$，更新后仍为 $(a,a,a)$，左端为 $R_D(a,a,a)=a^{-3/2}$。右端两部分之和

$$
\frac3{\sqrt a(4a)}+\frac14a^{-3/2}
=\frac34a^{-3/2}+\frac14a^{-3/2}=a^{-3/2}.
$$

若漏掉修正项却保留余量缩放，只会得到 $a^{-3/2}/4$，与积分值矛盾。若保留修正项却把余量缩放误写为一，则右端为 $7a^{-3/2}/4$，也与左端矛盾。因此第二类公式相对于第一类不变式的两个改变都是真实需要的。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**解答。** $\lambda=\sqrt{1\cdot4}+\sqrt{4\cdot9}+\sqrt{9\cdot1}=11$。故第一轮修正为 $3/(\sqrt9(9+11))=1/20$，新参数为 $(3,15/4,5)$。其最小、最大参数分别为三和五，所以

$$
\frac1{20}+\frac1{4\cdot5^{3/2}}
\le R_D(1,4,9)\le
\frac1{20}+\frac1{4\cdot3^{3/2}}.
$$

两端均来自同一轮精确倍换之后的单调性，不需要对原积分做数值求积。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**解答。** 单轮递推为 $R_D(x_j,y_j,z_j)=3/(\sqrt{z_j}(z_j+\lambda_j))+4^{-1}R_D(x_{j+1},y_{j+1},z_{j+1})$。从 $j=0$ 连续代入，归纳有

$$
R_D(x_0,y_0,z_0)=\sum_{j=0}^{n-1}\frac{3\cdot4^{-j}}{\sqrt{z_j}(z_j+\lambda_j)}
+4^{-n}R_D(x_n,y_n,z_n).
$$

若 $l_n>0$，积分单调性使最后的积分介于 $u_n^{-3/2}$ 和 $l_n^{-3/2}$。用均值定理及 $u_n-l_n=4^{-n}(u_0-l_0)$，

$$
4^{-n}(l_n^{-3/2}-u_n^{-3/2})
\le4^{-n}\frac32 l_n^{-5/2}(u_n-l_n)
=\frac{3(u_0-l_0)}{2l_n^{5/2}}16^{-n}.
$$

若初始参数之一为零，则按定义 $z_0>0$，另外两项中也有一项正；所以 $\lambda_0>0$，第一个倍换后的最小参数严格正，从 $n=1$ 起该宽度界合法。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**解答。** 因为 $m/3\ge0$，$E=R_F-(m/3)R_D$ 最小时取第一类的下界与第二类的上界，最大时反向取端点。故

$$
L:=F_l-(m/3)D_u\le E\le U:=F_u-(m/3)D_l,
$$

$$
U-L=F_u-F_l+(m/3)(D_u-D_l).
$$

若 $L>0$，取区间中点 $\widehat E=(L+U)/2$，则 $|\widehat E-E|\le(U-L)/2$，因而相对误差不超过 $(U-L)/(2L)$。例如要求相对误差 $\varepsilon$，可检查 $(U-L)/(2L)\le\varepsilon$。若计算只得到 $L\le0$，不能用此比值作相对误差界，应进一步缩紧区间或另行证明可靠的正下界。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**解答。** 取 $u=\sqrt{t+x}$，$dt=2u\,du$，故

$$
R_C(x,y)=\int_{\sqrt x}^{\infty}\frac{du}{u^2+y-x}.
$$

若 $d=y-x>0$，原函数为 $d^{-1/2}\arctan(u/\sqrt d)$，上下限之差给 $d^{-1/2}(\pi/2-\arctan(\sqrt{x/d}))$。若 $d=0$（故 $x=y>0$），积分为 $\int_{\sqrt x}^\infty u^{-2}du=x^{-1/2}$。若 $d'=x-y>0$，在积分范围内 $u>\sqrt{d'}$，原函数为

$$
\frac1{2\sqrt{d'}}\log\frac{u-\sqrt{d'}}{u+\sqrt{d'}}.
$$

其无穷远极限零，减去下限得到 $\log((\sqrt x+\sqrt{d'})/(\sqrt x-\sqrt{d'}))/(2\sqrt{d'})$。当 $x=0$，必属第一情形且 $\sqrt{x/d}=0$，所以 $R_C(0,y)=\pi/(2\sqrt y)$，与初等积分 $\int_0^\infty (u^2+y)^{-1}du$ 一致。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**解答。** 对 $y$ 取紧的正邻域，在零附近导数核至多为常数倍 $t^{-1/2}$，无穷远为常数倍 $t^{-5/2}$，所以积分内微分合法。得到

$$
\partial_yR_C=-\frac12\int_0^\infty \frac{dt}{(t+y)^2\sqrt{t+x}}
=-\frac13R_D(x,y,y).
$$

令 $a=\sqrt x,d=y-x\ne0$。从 $a$ 至无穷远积分 $\frac d{du}(u/(u^2+d))=2d/(u^2+d)^2-1/(u^2+d)$，有

$$
-a/y=2d\int_a^\infty\frac{du}{(u^2+d)^2}-R_C(x,y).
$$

而 $u$ 换元给 $R_D(x,y,y)=3\int_a^\infty (u^2+d)^{-2}du$，故所需公式为 $3(R_C-a/y)/(2d)$。当 $x=0$，代入 $R_C(0,y)=\pi/(2\sqrt y)$，得到 $R_D(0,y,y)=3\pi/(4y^{3/2})$。当 $x=y$ 时应从等参数积分或连续性取值，而非直接代入含零分母的式子。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**解答。** 当 $q\ne y$，

$$
\frac1{(t+y)(t+q)}=\frac1{q-y}\left(\frac1{t+y}-\frac1{t+q}\right).
$$

乘以 $3/(2\sqrt{t+x})$ 并积分，两项各以 $R_C$ 表达，得到

$$
R_J(x,y,y,q)=\frac3{q-y}(R_C(x,y)-R_C(x,q)).
$$

令 $q\to y$，括号的差商趋于 $-\partial_yR_C(x,y)$，故极限为 $-3\partial_y R_C(x,y)=R_D(x,y,y)>0$。符号为负导数的三倍，而不是正导数，因为差商分子采用了 $R_C(x,y)-R_C(x,q)$ 的顺序。直接代入原 $R_J$ 定义的等参数也给 $R_D(x,y,y)$，二者吻合。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**解答。** 因 $|\epsilon|\le1/10$，$q=y(1+\epsilon)>0$。由正核的差分公式，

$$
\frac{|R_J(x,y,y,q)-R_D(x,y,y)|}{R_D(x,y,y)}
\le\frac{|q-y|}{q}=\frac{|\epsilon|}{1+\epsilon}
\le\frac{|\epsilon|}{1-|\epsilon|}.
$$

若 $\epsilon>0$，$t+q$ 大于 $t+y$，故 $R_J<R_D$，用 $R_D$ 近似时偏高；若 $\epsilon<0$，则 $R_J>R_D$，近似偏低；若 $\epsilon=0$ 则精确。这是直接相对于 $R_D$ 的误差界，而非对未知的 $R_J$ 相对误差作无条件同值断言。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**解答。** 此时 $\delta=1/10$。前三项近似为

$$
1-\frac{1/10}{3}+\frac{(1/10)^2}{5}
=1-\frac1{30}+\frac1{500}=\frac{1453}{1500}.
$$

取 $K=3$，严格尾界为

$$
\frac{(1/10)^3}{7(1-1/10)}=\frac1{6300}.
$$

因 $x=1$，无需另外缩放。第二类近重合式的前两项为 $3\left(\frac13-\frac{2\delta}{5}\right)=1-6\delta/5$，在该 $\delta$ 下为 $22/25$。如果还需要保证其尾误差，第二类级数的余项绝对值不超过 $3\sum_{k\ge2}(k+1)|\delta|^k/(2k+3)$，并可进一步用 $3|\delta|^2/[2(1-|\delta|)]$ 上界（因 $(k+1)/(2k+3)<1/2$）。这与第一类的三项误差界是不同的两个估算，不能相互替代。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**解答。** 令 $a=\sqrt{t+x},b=\sqrt{t+y},c=\sqrt{t+z}$，$L=ab+bc+ca$，$u=t+L$。计算 $u+x=(a+b)(a+c)$，其他两个式同理；且 $u'=(a+b)(b+c)(c+a)/(2abc)$，所以

$$
\frac{du}{\sqrt{(u+x)(u+y)(u+z)}}=\frac{dt}{2abc}.
$$

$u$ 将 $(0,\infty)$ 单调映到 $(\lambda,\infty)$。令 $(X,Y,Z,P)=(x+\lambda,y+\lambda,z+\lambda,p+\lambda)$。对 $2R_J(X,Y,Z,P)$ 的积分平移后应用上式，得到

$$
2R_J(X,Y,Z,P)=3\int_\lambda^\infty\frac{du}{(u+p)\sqrt{(u+x)(u+y)(u+z)}}
=\frac32\int_0^\infty\frac{dt}{(u+p)abc}.
$$

因此差为 $\tfrac32\int_0^\infty [(t+p)^{-1}-(u+p)^{-1}]/(abc)\,dt$。因 $u=t+L$、$r=t+p$，该差等于 $\tfrac32\int_0^\infty L/[r(r+L)abc]\,dt$，显然非负。若原参数之一为零，仍可对截断积分换元，然后利用非负核与收敛性通过端点极限。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**解答。** 设 $s=a+b+c$，则 $U=rs+abc$、$V=r(r+L)^2$。使用 $s^2=a^2+b^2+c^2+2L$ 与 $L^2-2sabc=a^2b^2+b^2c^2+c^2a^2$，直接展开得到

$$
\begin{aligned}
V-U^2&=r^3+r^2(2L-s^2)+r(L^2-2sabc)-a^2b^2c^2\\
&=(r-a^2)(r-b^2)(r-c^2)\\
&=(p-x)(p-y)(p-z).
\end{aligned}
$$

对 $U$ 求导，利用 $r'=1,s'=\tfrac12(a^{-1}+b^{-1}+c^{-1})$，以及 $(abc)'=\tfrac12(bc/a+ca/b+ab/c)$，可得

$$
2abc\,U'=2abcs+rL+a^2b^2+b^2c^2+c^2a^2=L(r+L).
$$

因此 $U'=L(r+L)/(2abc)>0$ 在 $t>0$ 时成立，且平方差确实是与 $t$ 无关的常数。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**解答。** 由前两题差积分的核满足

$$
\frac32\frac{L}{r(r+L)abc}
=3\,\frac{U'}{r(r+L)^2}
=3\,\frac{U'}{U^2+\kappa}.
$$

$U(t)$ 严格递增，从 $U_0=p(\sqrt{x}+\sqrt{y}+\sqrt{z})+\sqrt{xyz}>0$ 到无穷。令 $V_0=p(p+\lambda)^2$，有 $\kappa=V_0-U_0^2$，故

$$
R_J(x,y,z,p)-2R_J(X,Y,Z,P)
=3\int_{U_0}^\infty\frac{dw}{w^2+V_0-U_0^2}
=3R_C(U_0^2,V_0).
$$

即使 $\kappa<0$，积分分母在 $w=U_0$ 时为严格正的 $V_0$，且在 $w\ge U_0>0$ 时非减，因此不经过任何极点。再使用 $R_J$ 的 $-3/2$ 次齐次性，有 $2R_J(X,Y,Z,P)=\tfrac14R_J(X/4,Y/4,Z/4,P/4)$；即得到第三类倍换式。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**解答。** 当 $p=z$，写 $a=\sqrt x,b=\sqrt y,c=\sqrt z$，则

$$
U_0=c^2(a+b+c)+abc=c(a+c)(b+c)=c(z+\lambda).
$$

且 $V_0=z(z+\lambda)^2=U_0^2$，所以 $R_C(U_0^2,V_0)=1/U_0$。又 $p_+=z_+$，一般 $R_J$ 变为 $R_D$，所得公式为

$$
R_D(x,y,z)=\frac3{\sqrt z(z+\lambda)}+\frac14R_D(x_+,y_+,z_+).
$$

若四参数均为 $a_0>0$，由 $\lambda=3a_0$ 知新参数不变，并且修正项 $3/(4a_0^{3/2})$。因此若记等参数的第三类积分为 $I$，递推给 $I=3/(4a_0^{3/2})+I/4$，解得 $I=a_0^{-3/2}$，也等于直接积分 $\tfrac32\int_0^\infty(t+a_0)^{-5/2}dt$。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**解答。** 根号三参数分别为 $0,1,2$，故 $\lambda=2$，当 $p=5$ 时 $U_0=15$、$U_0^2=225$、$V_0=5(5+2)^2=245$。平方差 $\kappa=20$，与因子形式 $(5-0)(5-1)(5-4)=20$ 一致。第一轮的新参数为

$$
(x_+,y_+,z_+,p_+)=(1/2,3/4,3/2,7/4).
$$

由于 $\kappa>0$，可用第57章的初等公式写修正项

$$
3R_C(225,245)=\frac3{\sqrt{20}}\left(\frac\pi2-\arctan\frac{15}{\sqrt{20}}\right).
$$

因此原积分等于此修正项加 $\tfrac14R_J(1/2,3/4,3/2,7/4)$。零参数经过这一轮已严格变正。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**解答。** 全部四参数均非负，所以三项几何平均分别介于四参数的最小值 $l_j$ 与最大值 $u_j$ 之间，即 $3l_j\le\lambda_j\le3u_j$。每个参数都加上同一个 $\lambda_j$ 再除以四，故最小和最大的新参数分别是 $(l_j+\lambda_j)/4,(u_j+\lambda_j)/4$。由此 $l_{j+1}\ge l_j$、$u_{j+1}\le u_j$，且相减得 $u_{j+1}-l_{j+1}=(u_j-l_j)/4$。归纳得极差 $4^{-j}(u_0-l_0)\to0$。若 $l_0>0$，单调性给出全部下界不低于 $l_0$；若 $l_0=0$，前三参数至多有一个零，至少有一项两正根号的乘积，故 $\lambda_0>0$，$l_1=\lambda_0/4>0$。两端点均单调有界且间距趋零，因而有相同正极限，四参数被夹在其间，也趋于此极限。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**解答。** 记 $J_j=R_J(x_j,y_j,z_j,p_j)$。上一章给 $J_j=3R_C(A_j,B_j)+J_{j+1}/4$。连续代入 $n$ 次得到 $J_0=3\sum_{j=0}^{n-1}4^{-j}R_C(A_j,B_j)+4^{-n}J_n=Q_n+4^{-n}J_n$；也可直接以 $n$ 归纳证明。各参数都处于 $[l_n,u_n]$，第三类积分单调不增且等参数积分值 $a^{-3/2}$，于是当 $l_n>0$，

$$
Q_n+4^{-n}u_n^{-3/2}\le J_0\le Q_n+4^{-n}l_n^{-3/2}.
$$

所有修正项正，且余量至多 $4^{-n}l_n^{-3/2}$ 随 $n$ 趋零（后者的 $l_n$ 具有严格正下界）。故 $Q_n$ 单调趋近真实值。区间宽度使用导数界

$$
l_n^{-3/2}-u_n^{-3/2}\le\tfrac32 l_n^{-5/2}(u_n-l_n)
$$

以及 $u_n-l_n=4^{-n}(u_0-l_0)$，即不超过 $3(u_0-l_0)16^{-n}/(2l_n^{5/2})$。若起始零参数存在，则从 $n=1$ 才可用该有限界。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**解答。** 由上一章例子，第一轮 $A_0=324,B_0=338,\lambda_0=11$，新参数为 $(3,15/4,5,13/4)$，故 $l_1=3,u_1=5$。正修正项为

$$
Q_1=3R_C(324,338)=\frac3{\sqrt{14}}\left(\frac\pi2-\arctan\frac{18}{\sqrt{14}}\right).
$$

直接区间为 $[Q_1+\tfrac14 5^{-3/2},\ Q_1+\tfrac14 3^{-3/2}]$。对于新参数的加权均值，

$$
H_1=\frac{3+15/4+5+2(13/4)}5=\frac{73}{20}.
$$

由于 $H_1<5$，由加权均值下界将下端增强为 $Q_1+\tfrac14(73/20)^{-3/2}$，上端仍不变。这些都是精确的表达式，不必对反三角函数作低精度近似。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**解答。** 写 $i=H(1+\delta_i)$（$i=x,y,z,p$）及权重 $w_x=w_y=w_z=1/2,w_p=1$。中心定义给 $\sum_i w_i\delta_i=0$。以 $t=Hv$ 换元，对乘积 $\prod_i(1+\delta_i/(1+v))^{-w_i}$ 取对数，用 $\log(1+r)=r-r^2/2+O(|r|^3)$，得到

$$
\log\prod_i(1+\delta_i/(1+v))^{-w_i}
=\frac{\sum_i w_i\delta_i^2}{2(1+v)^2}
+O(\eta^3/(1+v)^3).
$$

其中 $\eta\le1/2$ 时余项常数对 $v\ge0$ 统一。指数复原后乘积为一加上述二阶项与同阶三次余项，因为对数为 $O(\eta^2/(1+v)^2)$。乘以归一化核 $(3/2)(1+v)^{-5/2}$ 后积分，二次系数为

$$
\frac34\int_0^\infty (1+v)^{-9/2}dv=\frac34\cdot\frac27=\frac3{14}.
$$

故 $H^{3/2}R_J=1+(3/14)\sum_i w_i\delta_i^2+O(\eta^3)$。对于全局下界，按权重 $w_i/(5/2)$ 对正数 $t+i$ 使用加权算术几何平均，得 $\prod_i(t+i)^{w_i}\le(t+H)^{5/2}$。取倒数后积分，$R_J\ge(3/2)\int_0^\infty(t+H)^{-5/2}dt=H^{-3/2}$。该界不要求近平衡；参数含一个零时，对 $t>0$ 同样使用并取积分极限。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**解答。** $s=1/2$、$\nu=-3$ 给 $\nu s^3/3=-1/8$，所以必须取 $R_F$ 下端配 $R_J$ 上端得到下界，反之得到上界：

$$
\Pi\in\left[\frac12-\frac18\frac{21}{10},\frac12\frac{11}{10}-\frac18\cdot2\right]
=\left[\frac{19}{80},\frac3{10}\right].
$$

宽度为 $3/10-19/80=1/16$，亦等于 $s(11/10-1)+|\nu s^3/3|(21/10-2)$。对于 $\nu=3$ 时，系数变为 $1/8>0$，若新参数的两个对称积分确已分别具有题设区间，则

$$
\Pi\in\left[\frac12+\frac18\cdot2,\frac12\frac{11}{10}+\frac18\frac{21}{10}\right]
=\left[\frac34,\frac{13}{16}\right],
$$

宽度仍为 $1/16$。这里改变 $\nu$ 会改变 $R_J$ 的第四个参数，不能从旧认证直接断言新积分区间也成立；题目明示了新认证这个前提。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**解答。** 在定义 $H_{\boldsymbol\beta}(\boldsymbol x)=(B-1)\int_0^\infty\prod_i(t+x_i)^{-\beta_i}dt$ 中，若全部参数乘 $a>0$ 后换元 $t=av$，则积分核提供 $a^{-B}$、微分提供 $a$，所以 $H(a\boldsymbol x)=a^{1-B}H(\boldsymbol x)$。设 $x_i=A(1+\delta_i)$，换元 $t=Av$ 得

$$
A^{B-1}H(\boldsymbol x)=(B-1)\int_0^\infty (1+v)^{-B}\prod_i(1+\delta_i/(1+v))^{-\beta_i}dv.
$$

再取 $u=(1+v)^{-1}$，则 $dv=-u^{-2}du$、$(1+v)^{-B}=u^B$，交换积分边界得到 $(B-1)\int_0^1u^{B-2}\prod_i(1+\delta_i u)^{-\beta_i}du$。 Carlson 三类分别对应指数 $(1/2,1/2,1/2)$、$(1/2,1/2,3/2)$、$(1/2,1/2,1/2,1)$，归一化因子 $B-1$ 分别正是 $1/2,3/2,3/2$，和各定义吻合。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**解答。** 每个因子具有展开 $(1+\delta_i u)^{-\beta_i}=\sum_{k\ge0}(-1)^k(\beta_i)_k\delta_i^k u^k/k!$，因 $\eta<1$，它在整个 $|u|\le1$ 上绝对一致收敛。有限乘积的第 $m$ 项就是

$$
c_m=(-1)^m\sum_{k_1+\cdots+k_r=m}\prod_i\frac{(\beta_i)_{k_i}}{k_i!}\delta_i^{k_i}.
$$

以 $\eta$ 替换每个 $|\delta_i|$，得到正系数主控级数 $\prod_i(1-\eta u)^{-\beta_i}=(1-\eta u)^{-B}$，故 $|c_m|\le (B)_m\eta^m/m!$，而其在 $u=1$ 的和为 $(1-\eta)^{-B}<\infty$。同时 $u^{B-2}$ 在 $[0,1]$ 上可积。因此可按一致绝对收敛（或支配收敛）逐项积分，且 $\int_0^1u^{B+m-2}du=1/(B-1+m)$。由此获得归一化级数 $(B-1)\sum_m c_m/(B-1+m)$。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**解答。** 由 $C(u)=\prod_i(1+\delta_i u)^{-\beta_i}$，

$$
C'(u)/C(u)=-\sum_i\frac{\beta_i\delta_i}{1+\delta_i u}
=\sum_{j\ge1}(-1)^j p_j u^{j-1}
$$

在收敛圆盘内成立。乘以 $C(u)=\sum_{m\ge0}c_m u^m$，比较 $u^{m-1}$ 的系数得 $m c_m=\sum_{j=1}^m(-1)^j p_j c_{m-j}$。常数项 $c_0=C(0)=1$。在加权中心 $A=\sum_i\beta_i x_i/B$ 时，$p_1=\sum_i\beta_i(x_i/A-1)=0$；故递推依次给

$$
c_1=0,\quad 2c_2=p_2,\quad 3c_3=-p_3,\quad
4c_4=p_2c_2+p_4=p_2^2/2+p_4.
$$

因此 $c_2=p_2/2,c_3=-p_3/3,c_4=p_4/4+p_2^2/8$，完全由权重偏差的幂和决定。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**解答。** 对舍弃的第 $m$ 项，归一化绝对值由 $(B-1)(B)_m\eta^m/((B+m-1)m!)=(B-1)_m\eta^m/m!$ 控制，记为 $T_m$。若 $\eta=0$ 则全部 $m\ge1$ 的项消失，误差零。否则 $T_{m+1}/T_m=\eta(B-1+m)/(m+1)=\eta(1+(B-2)/(m+1))$。若 $1<B\le2$，比值不超过 $\eta$；若 $B>2$，比值随 $m$ 递减，故在 $m\ge M+1$ 时不超过 $\eta(B+M)/(M+2)$。令 $q=\eta\max(1,(B+M)/(M+2))$，当 $q<1$ 时

$$
\sum_{m=M+1}^\infty T_m\le T_{M+1}\sum_{k=0}^\infty q^k=\frac{T_{M+1}}{1-q}.
$$

乘恢复尺度的 $A^{1-B}$ 即得严格尾界。因 $(B+M)/(M+2)\to1$，故 $q\to\eta<1$，总有足够大的 $M$ 满足收缩条件。这里尾界仅来自绝对系数估计，不假定系数本身交错或具有任何特殊相消。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**解答。** $R_D$ 指数为 $(1/2,1/2,3/2)$，$B=5/2$，加权平均 $A=1$，偏差为 $-1/10,1/10,0$，因此 $\eta=1/10,p_1=0,p_2=1/100,c_2=1/200$。归一化截断值为

$$
S_2=1+\frac{3/2}{7/2}\frac1{200}=1+\frac3{1400}.
$$

首个尾项上界为 $T_3=(3/2)_3(1/10)^3/3!=7/3200$；尾比值上界为 $q=(1/10)(5/2+2)/(2+2)=9/80$。因此

$$
\left|R_D(9/10,11/10,1)-\left(1+\frac3{1400}\right)\right|
\le\frac{7/3200}{1-9/80}=\frac7{2840}.
$$

这里 $A=1$，没有进一步尺度因子。由于偏差关于前两个指数对称，真实奇数阶项实际上为零；所求界没有使用该额外对称性，仍为有效的严格证书。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**解答。** 在任意严格正参数点的一个紧正邻域内，取统一正下界 $\ell$，则固定阶混合偏导的积分核绝对值可由常数倍 $(t+\ell)^{-B-m}$ 控制。这一函数可积，因此反复在积分号内微分合法。对第 $i$ 个因子微分 $\alpha_i$ 次，结果为 $(-1)^{\alpha_i}(\beta_i)_{\alpha_i}(t+x_i)^{-\beta_i-\alpha_i}$。相乘并在积分中保留原归一化因子 $B-1$，而指数增加后 $H_{\boldsymbol\beta+\boldsymbol\alpha}$ 的归一化为 $B+m-1$，故

$$
\partial^{\boldsymbol\alpha}H_{\boldsymbol\beta}
=(-1)^m\frac{B-1}{B+m-1}
\prod_i(\beta_i)_{\alpha_i}H_{\boldsymbol\beta+\boldsymbol\alpha}.
$$

对 $R_F$ 有 $B=3/2$，二阶 $z$ 导数的新指数为 $(1/2,1/2,5/2)$，系数 $(1/2)/(5/2)\cdot(1/2)_2=3/20$，所以

$$
\partial_z^2R_F=\frac3{20}H_{(1/2,1/2,5/2)}(x,y,z)
=\frac38\int_0^\infty\frac{dt}{(t+z)^2\sqrt{(t+x)(t+y)(t+z)}}.
$$

最后式的系数 $3/8$ 也可直接对原核 $(t+z)^{-1/2}$ 求二阶导数后乘 $1/2$ 得到。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**解答。** 因每个因子依赖 $t+x_i$，对乘积核 $G$ 作 $t$ 微分等于对各个 $x_i$ 分别微分的和。因此

$$
\sum_i\partial_i H_{\boldsymbol\beta}
=(B-1)\int_0^\infty\partial_tG\,dt
=-(B-1)\prod_i x_i^{-\beta_i},
$$

其中严格正参数保证零端核有限，而无穷远核趋零。另一方面齐次性 $H(a\boldsymbol x)=a^{1-B}H(\boldsymbol x)$ 对 $a$ 在一点求导得 $\sum_i x_i\partial_i H=(1-B)H$。在等参数 $\boldsymbol x=(a,\ldots,a)$，单独求一阶导数为 $-\beta_i(B-1)\int_0^\infty(t+a)^{-B-1}dt=-\beta_i(B-1)a^{-B}/B$。所以这些导数之和为 $-(B-1)a^{-B}$，与公共平移式一致；再全部乘以 $a$，得到 $(1-B)a^{1-B}$，也与 $H(a,\ldots,a)=a^{1-B}$ 的 Euler 关系一致。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**解答。** 令 $q_i(t)=(t+x_i)^{-1}$，将原核归一化为概率密度 $G/Z$。由积分微分，$H_i/H=-\beta_i\mathbb E q_i$；当 $i\ne j$，$H_{ij}/H=\beta_i\beta_j\mathbb E(q_iq_j)$；当 $i=j$，$H_{ii}/H=\beta_i(\beta_i+1)\mathbb E q_i^2$。代入 $\partial_{ij}\log H=H_{ij}/H-(H_i/H)(H_j/H)$，统一得

$$
\partial_{ij}\log H=\mathbf1_{i=j}\beta_i\mathbb E q_i^2+\beta_i\beta_j\operatorname{Cov}(q_i,q_j).
$$

对任意非零实向量 $v$，所对应的二次型为 $\sum_i\beta_i v_i^2\mathbb E q_i^2+\operatorname{Var}(\sum_i\beta_i v_i q_i)>0$，因为第一项严格为正、方差非负。因此 Hessian 正定。对于非对角元素，取独立同分布的 $T,T'$，则 $2\operatorname{Cov}(q_i,q_j)=\mathbb E[(q_i(T)-q_i(T'))(q_j(T)-q_j(T'))]$。两个函数对同一变量 $t$ 都递减，所以两个差总同号，协方差非负。由 $\beta_i\beta_j>0$，得所有这些非对角元素非负。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**解答。** 对正参数线段令 $g(\theta)=\log H((1-\theta)\boldsymbol x+\theta\boldsymbol y)$。若 $\boldsymbol y\ne\boldsymbol x$，上题 Hessian 正定推出 $g''(\theta)=(\boldsymbol y-\boldsymbol x)^\top\nabla^2\log H(\boldsymbol y-\boldsymbol x)>0$。故 $g$ 严格凸，指数化严格不等式 $g(\theta)<(1-\theta)g(0)+\theta g(1)$ 得所述联合严格对数凸性。由凸函数的支撑平面性质，在任意正等参数点 $\boldsymbol x=(a,\ldots,a)$，

$$
\log H(\boldsymbol y)\ge \log H(\boldsymbol x)+\sum_i\partial_i\log H(\boldsymbol x)(y_i-a).
$$

由上一题或直接积分，$\partial_i\log H(\boldsymbol x)=-\beta_i(B-1)/(Ba)$，$H(\boldsymbol x)=a^{1-B}$。选择 $a=\sum_i\beta_i y_i/B$ 使得斜率项恰好为零，故 $\log H(\boldsymbol y)\ge(1-B)\log a$，得 $H(\boldsymbol y)\ge a^{1-B}$。当 $\boldsymbol y$ 不为等参数向量时严格凸性使支撑平面不等式严格。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**解答。** 等参数下所有 $q_i=q=(t+a)^{-1}$，概率密度正比于 $(t+a)^{-B}$。直接积分给

$$
\mathbb E q=\frac{B-1}{Ba},\qquad
\mathbb E q^2=\frac{B-1}{(B+1)a^2},\qquad
\operatorname{Var}(q)=\frac{B-1}{B^2(B+1)a^2}.
$$

因此

$$
\partial_i\log H=-\frac{\beta_i(B-1)}{Ba},\qquad
\partial_{ij}\log H=
\mathbf1_{i=j}\frac{\beta_i(B-1)}{(B+1)a^2}
+\frac{\beta_i\beta_j(B-1)}{B^2(B+1)a^2}.
$$

沿全一向量 $\mathbf1$ 的二次型等于 $B(B-1)/((B+1)a^2)+B^2(B-1)/(B^2(B+1)a^2)=(B-1)/a^2$。这也可从共同平移曲线 $\log H(a+c,\ldots,a+c)=(1-B)\log(a+c)$ 在 $c=0$ 的二阶导数 $(B-1)/a^2$ 独立核对。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

设 $S=\sum_iG_i$、$U_i=G_i/S$。在正象限中作代换 $g_i=su_i$，其中 $u_r=1-\sum_{i<r}u_i$。导数矩阵的后 $r-1$ 列各带因子 $s$；提出这些因子后，把前 $r-1$ 行加到最后一行，使其变为 $(1,0,\ldots,0)$，沿首项展开得到绝对行列式一，故 Jacobian 为 $s^{r-1}$。乘独立 Gamma 密度后有

$$
\prod_i\frac{(su_i)^{\beta_i-1}e^{-su_i}}{\Gamma(\beta_i)}s^{r-1}
=\frac{s^{B-1}e^{-s}}{\Gamma(B)}
\cdot\frac{\Gamma(B)}{\prod_i\Gamma(\beta_i)}\prod_i u_i^{\beta_i-1}.
$$

第一项在半轴的积分为一，原密度的联合积分为一，故第二项也归一化，两个变量独立且分别具有 Gamma 和 Dirichlet 密度。对 $\beta_i+c_i>0$，将第二项乘以 $\prod_i u_i^{c_i}$，比较参数替换成 $\beta_i+c_i$ 后的归一化因子，得到

$$
\mathbb E\prod_iU_i^{c_i}
=\frac{\Gamma(B)}{\Gamma(B+\sum_i c_i)}\prod_i\frac{\Gamma(\beta_i+c_i)}{\Gamma(\beta_i)}.
$$

$r=1$ 的情况由 $U_1=1$ 直接成立。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

对任意 $a_i>0$，

$$
\mathbb E e^{-(a_i-1)G_i}
=\frac1{\Gamma(\beta_i)}\int_0^\infty g^{\beta_i-1}e^{-a_i g}dg
=a_i^{-\beta_i}.
$$

独立性使乘积等于 $\mathbb E\exp[-\sum_i(a_i-1)G_i]$。又 $G_i=SU_i$，$S$ 独立于 $\boldsymbol U$ 且为形状 $B$ 的 Gamma 变量。条件于 $\boldsymbol U$，应用相同积分公式，其形状参数现在为 $B$、尺度系数为 $\sum_iU_i a_i>0$，得到 $\prod_i a_i^{-\beta_i}=\mathbb E(\sum_iU_i a_i)^{-B}$。取 $a_i=t+x_i$，$M=\sum_iU_ix_i$；当 $B>1$ 时由 Tonelli 定理，

$$
H_{\boldsymbol\beta}=(B-1)\mathbb E\int_0^\infty(t+M)^{-B}dt
=\mathbb E M^{1-B}=F_{\boldsymbol\beta,B-1}.
$$

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

两个独立 Gamma 变量的和在 $s>0$ 的密度为

$$
\int_0^s\frac{t^{\alpha-1}e^{-t}(s-t)^{\beta-1}e^{-(s-t)}}{\Gamma(\alpha)\Gamma(\beta)}dt.
$$

取 $t=sv$，积分变成 $s^{\alpha+\beta-1}e^{-s}\mathrm B(\alpha,\beta)/(\Gamma(\alpha)\Gamma(\beta))$，即参数 $\alpha+\beta$ 的 Gamma 密度。其和与其余独立 Gamma 变量仍相互独立，因为它是原两个变量的可测函数。当 $x_i=x_j$，随机和中的 $x_iU_i+x_jU_j=x_i(U_i+U_j)$。只要把原 Gamma 变量 $G_i,G_j$ 相加再归一化，新的权重组就是合并参数的 Dirichlet 分布；总和 $S$ 未变，所以 $M$ 也不变。对任意实 $q$ 的 $F$ 取相同负幂期望便不变。反复两两合并处理任意一组相等坐标。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

令 $w_i=\beta_i/B$。第一题取对应的一阶、二阶指数可得

$$
\mathbb EU_i=w_i,\quad
\mathbb EU_i^2=\frac{\beta_i(\beta_i+1)}{B(B+1)},\quad
\mathbb EU_iU_j=\frac{\beta_i\beta_j}{B(B+1)}\ (i\ne j).
$$

因此 $\mathbb EM=\bar x$，并且

$$
\mathbb EM^2=\frac{(\sum_i\beta_i x_i)^2+\sum_i\beta_i x_i^2}{B(B+1)}
=\frac{B\bar x^2+\sum_i w_ix_i^2}{B+1}.
$$

减去 $\bar x^2$ 得 $\operatorname{Var}(M)=\sum_iw_i(x_i-\bar x)^2/(B+1)$。因为每个 $w_i>0$，方差等于零恰在每个 $x_i=\bar x$，即所有 $x_i$ 相等时成立。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

此时 $B=3/2,q=B-1=1/2$，权重均值 $w_i=1/3$，$\bar x=2$。由 Jensen 和上一题公式，

$$
\frac1{\sqrt2}<R_F(1,2,3)
<\frac13\left(1+\frac1{\sqrt2}+\frac1{\sqrt3}\right),\qquad
\operatorname{Var}(M)=\frac{(1^2+0^2+1^2)/3}{5/2}=\frac4{15}.
$$

两端不等式均严格，因为 $x_i$ 并非全相等，且随机权重各自几乎处处为正；$t^{-1/2}$ 在正半轴严格凸，$M$ 的正方差也直接说明左边 Jensen 严格。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

令 $M>0$。以 $t=Mv$ 换元，

$$
\int_0^\infty t^{B-q-1}(t+M)^{-B}dt
=M^{-q}\int_0^\infty v^{B-q-1}(1+v)^{-B}dv
=M^{-q}\mathrm B(B-q,q).
$$

最后一步使用 $u=v/(1+v)$，要求两个 Beta 参数均正，即 $0<q<B$；同样的条件也正是原积分零点与无穷远处收敛的条件。取 $M=\sum_iU_ix_i$，由 Tonelli 交换非负期望和积分，再利用 $\mathbb E(t+M)^{-B}=\prod_i(t+x_i)^{-\beta_i}$，得到

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)
=\frac{\Gamma(B)}{\Gamma(q)\Gamma(B-q)}\int_0^\infty t^{B-q-1}\prod_i(t+x_i)^{-\beta_i}dt.
$$

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

在 $0<q<B$ 时，将半轴积分取 $t=1/s$。由 $dt=-s^{-2}ds$ 和 $(t+x_i)^{-\beta_i}=s^{\beta_i}x_i^{-\beta_i}(s+x_i^{-1})^{-\beta_i}$，倒转上下限后得到

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)
=\left(\prod_i x_i^{-\beta_i}\right)
\frac{\Gamma(B)}{\Gamma(q)\Gamma(B-q)}
\int_0^\infty s^{q-1}\prod_i(s+x_i^{-1})^{-\beta_i}ds.
$$

指数 $q-1=B-(B-q)-1$，故后部为 $F_{\boldsymbol\beta,B-q}(\boldsymbol x^{-1})$。因随机均值被固定正上下界控制，其负幂期望关于实指数连续，关系可取 $q\downarrow0$ 或 $q\uparrow B$ 的极限。若 $B>1$，取 $q=B-1$，结合 $H=F_{\boldsymbol\beta,B-1}$ 得 $H=(\prod_i x_i^{-\beta_i})F_{\boldsymbol\beta,1}(\boldsymbol x^{-1})$。对后者使用上一章 $q=1$ 的 Jensen 夹逼，即

$$
\frac{\prod_i x_i^{-\beta_i}}{\sum_i w_i/x_i}\le H
\le\left(\prod_i x_i^{-\beta_i}\right)\sum_i w_ix_i,\qquad w_i=\beta_i/B.
$$

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

合并各组相等参数后，第一权重 $U$ 服从 Beta$(\alpha,\beta)$，第二权重为 $1-U$。设 $z=1-a/b$，则 $M=b(1-zU)$。所以

$$
F_{(\alpha,\beta),q}(a,b)=\frac{b^{-q}}{\mathrm B(\alpha,\beta)}
\int_0^1u^{\alpha-1}(1-u)^{\beta-1}(1-zu)^{-q}du.
$$

当 $|z|<1$，二项级数 $(1-zu)^{-q}=\sum_{k\ge0}(q)_k z^ku^k/k!$ 在 $[0,1]$ 上一致绝对收敛（当 $q$ 为非正整数时是有限和）。乘 Beta 密度逐项积分，因 $\mathbb E U^k=(\alpha)_k/(\alpha+\beta)_k$，得

$$
b^qF_{(\alpha,\beta),q}(a,b)=\sum_{k=0}^\infty\frac{(q)_k(\alpha)_k}{(\alpha+\beta)_k\,k!}z^k
={}_2F_1(q,\alpha;\alpha+\beta;z).
$$

对实数 $z<1$，积分始终收敛，因为 $1-zu$ 在 $[0,1]$ 上有正下界，两个 Beta 端点也可积。若 $|z|\ge1$，将等式解释为 Gauss 函数的 Euler 积分表示（或交换两个参数的角色得到 $0\le z<1$），并非把不收敛的原幂级数照搬过去。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

此时 $B=2$，$H=F_{(1,1),1}$。均匀权重 $U$ 给出

$$
H_{(1,1)}(1,4)=\int_0^1\frac{du}{4-3u}=\frac{\log4}{3}.
$$

原半轴积分的归一化系数为一，而部分分式为

$$
\int_0^\infty\frac{dt}{(t+1)(t+4)}
=\frac13\lim_{T\to\infty}\bigl[\log(T+1)-\log(T+4)+\log4\bigr]
=\frac{\log4}3.
$$

一般 $a\ne b$ 时，均匀权重积分为 $(\log a-\log b)/(a-b)$。若两参数都趋于某个 $c>0$，由中值定理它等于 $1/\xi$，其中 $\xi$ 位于二者之间，所以趋于 $1/c$。在重合参数 $a=b$ 时，随机均值恒为 $a$，直接得到 $1/a$。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

在 Mellin–Beta 表示中，局部参数有正下界，求导后的核以常数乘 $t^{B-q-1}(t+\ell)^{-B-m}$ 控制（$m\ge0$ 为导数阶数），所以可以对一、二阶偏导交换积分。令积分的共同前置常数为 $c$，核为 $G$。则 $\partial_iF=-c\beta_i\int t^{B-q-1}G/(t+x_i)\,dt$，而对 $i\ne j$，

$$
\partial_i\partial_jF=c\beta_i\beta_j\int_0^\infty\frac{t^{B-q-1}G}{(t+x_i)(t+x_j)}dt.
$$

于是利用分式相减恒等式，就有 $(x_i-x_j)\partial_i\partial_jF=\beta_j\partial_iF-\beta_i\partial_jF$。若 $x_i=x_j$，它只变成右边为零，不能除以 $x_i-x_j$。直接对有统一正下界的 Dirichlet 期望微分，得到 $\partial_i\partial_jF=q(q+1)\mathbb E(U_iU_jM^{-q-2})$。在所有参数等于 $a$ 时，$M=a$ 且 $\mathbb EU_iU_j=\beta_i\beta_j/[B(B+1)]$，故

$$
\partial_i\partial_jF(a,\ldots,a)=\frac{q(q+1)\beta_i\beta_j}{B(B+1)}a^{-q-2}.
$$

这给出了重合处的有限导数值，而非未定义的差商。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

令 $W=\sum_{i<r}U_i z_i$，则 $|W|\le\eta<1$。二项级数在此紧区间内一致绝对收敛，所以

$$
b^qF_{\boldsymbol\beta,q}=\sum_{n\ge0}\frac{(q)_n}{n!}\mathbb E W^n.
$$

展开 $W^n$，总次数为 $n$ 的单项式系数为 $n!/\prod_i k_i!$，再乘 Dirichlet 矩 $\mathbb E\prod_{i<r}U_i^{k_i}=\prod_{i<r}(\beta_i)_{k_i}/(B)_n$，即得

$$
b^qF_{\boldsymbol\beta,q}
=\sum_{\boldsymbol k\ge0}\frac{(q)_{|\boldsymbol k|}}{(B)_{|\boldsymbol k|}}
\prod_{i<r}\frac{(\beta_i)_{k_i}z_i^{k_i}}{k_i!}.
$$

固定总次数 $n$ 并对各项取绝对值相加，至多为 $\frac{|(q)_n|}{n!}\mathbb E(\sum_{i<r}U_i|z_i|)^n\le (|q|)_n\eta^n/n!$。当 $q\ne0$ 且 $\eta>0$ 时，此主控级数的相邻比值趋于 $\eta<1$，故绝对收敛；$q=0$ 或 $\eta=0$ 时只有常数项。因此多指标级数也绝对收敛。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

设 $Q=|q|>0$，$a_n=(Q)_n\eta^n/n!$，则对于 $\eta>0$，

$$
a_{n+1}/a_n=\eta\left(1+\frac{Q-1}{n+1}\right).
$$

在 $n\ge N+1$ 时，此比值至多 $\lambda_N=\eta\max\{1,(Q+N+1)/(N+2)\}$。若 $\lambda_N<1$，则 $a_{N+1+j}\le a_{N+1}\lambda_N^j$，对 $j\ge0$ 求和并使用第一题逐阶主控，得余项不超过 $a_{N+1}/(1-\lambda_N)$。对 $q=1/2,\eta=1/4,N=2$，有 $Q=1/2$、$\lambda_N=1/4$，且

$$
a_3=\frac{(1/2)(3/2)(5/2)}6\left(\frac14\right)^3=\frac5{1024}.
$$

所以 $b^{1/2}F$ 的总次数二截断误差至多 $(5/1024)/(3/4)=5/768$。若要求原 $F$ 的误差，须再乘 $b^{-1/2}$。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

在 $0<q<B$ 时，由 Mellin–Beta 积分取 $t=b(1-u)/u$，有 $dt=-b u^{-2}du$，$t+x_i=b(1-z_iu)/u$，$t+x_r=b/u$。合并幂次后 $b$ 的次数为 $-q$、$u$ 的次数为 $q-1$，并有因子 $(1-u)^{B-q-1}$。倒转上下限得到

$$
b^qF_{\boldsymbol\beta,q}
=\frac1{\mathrm B(q,B-q)}\int_0^1u^{q-1}(1-u)^{B-q-1}
\prod_{i<r}(1-z_i u)^{-\beta_i}du.
$$

对于 $\max_i |z_i|<1$，每个因子展开为一致绝对收敛的二项级数，有限乘积也可逐项积分。多指标 $\boldsymbol k$ 的系数包含积分

$$
\frac{\mathrm B(q+|\boldsymbol k|,B-q)}{\mathrm B(q,B-q)}
=\frac{(q)_{|\boldsymbol k|}}{(B)_{|\boldsymbol k|}}.
$$

乘上各二项级数来的 $\prod_i(\beta_i)_{k_i}z_i^{k_i}/k_i!$，得到与第一题完全相同的系数。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

若 $z_i=z_j=z$，固定 $k_i+k_j=m$，两个变量的贡献合并为

$$
z^m\sum_{\ell=0}^m\frac{(\beta_i)_\ell(\beta_j)_{m-\ell}}{\ell!(m-\ell)!}
=z^m\frac{(\beta_i+\beta_j)_m}{m!}.
$$

等式通过比较 $(1-v)^{-\beta_i}(1-v)^{-\beta_j}=(1-v)^{-(\beta_i+\beta_j)}$ 的第 $m$ 次系数获得。这正是把两个相等变量合并成一个新变量且形状参数相加；总形状 $B$ 不变。绝对收敛保证可按此方式合并。若 $z_i=0$，只有 $k_i=0$ 的项保留，全部作用只剩总形状 $B$；删去这一显式变量而将 $\beta_i$ 加到基准形状 $\beta_r$ 保持 $B$ 不变，得到相同级数。特别 $F_D^{(2)}(q;\beta_1,\beta_2;B;z,z)$ 约化为 $\;{}_2F_1(q,\beta_1+\beta_2;B;z)$。同样结论也由 Dirichlet 权重直接合并得到，因而在实际正参数的期望表示中仍成立。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

这里 $q=1/2,B=3/2$，一次 Pochhammer 比为 $1/3$，二次比为 $(1/2)(3/2)/[(3/2)(5/2)]=1/5$。常数项为一，每个一次项系数为 $(1/3)(1/2)=1/6$；每个平方项系数为 $(1/5)(1/2)(3/2)/2=3/40$；混合项系数为 $(1/5)(1/2)(1/2)=1/20$。因此

$$
b^{1/2}H=1+\frac16(z_1+z_2)+\frac{3}{40}(z_1^2+z_2^2)+\frac1{20}z_1z_2+\text{高次项}.
$$

取 $z_1=z_2=z$，一次系数合为 $1/3$，二次系数为 $2(3/40)+1/20=1/5$。合并形状参数 $\beta_1+\beta_2=1$，对应 Gauss 级数 $\;{}_2F_1(1/2,1;3/2;z)$ 的一次、二次系数分别为 $(1/3)(1)=1/3$ 和 $(1/5)(1)_2/2!=1/5$，核对一致。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

因为各 $a_i>0$、$v_i>0$，$S=\sum_i a_iv_i>0$，$u_i=a_iv_i/S$ 全为正且和为一。反解 $u_i/a_i=v_i/S$，求和后 $\sum_i u_i/a_i=1/S$，得到 $v_i=(u_i/a_i)/\sum_j u_j/a_j$。正分母保证两向光滑，故光滑双射。

用前 $r-1$ 个自由坐标，$v_r=1-\sum_{i<r}v_i$，有 $\partial_jS=a_j-a_r$。其导数矩阵的 $(i,j)$ 元为 $(a_i/S)[\delta_{ij}-v_i(a_j-a_r)/S]$。提取行因子后，矩阵 $I-\boldsymbol v'\boldsymbol d^{\mathsf T}/S$ 的行列式为 $1-(\sum_{i<r}v_i(a_i-a_r))/S=a_r/S$，其中用秩一行列式公式。该公式可由行列式多线性证明：展开时二列以上取自秩一项则行列式为零，余项只有单位矩阵与各单列修正，后者相加为负迹。故 Jacobian 绝对值为 $(\prod_{i<r}a_i/S^{r-1})(a_r/S)=(\prod_i a_i)/S^r$。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

代入 $u_i=a_iv_i/S$，乘上一题的 Jacobian，

$$
D_{\boldsymbol\beta}(\boldsymbol u)d\boldsymbol u
=C_{\boldsymbol\beta}\prod_i(a_iv_i/S)^{\beta_i-1}
\frac{\prod_i a_i}{S^r}d\boldsymbol v
=\left(\prod_i a_i^{\beta_i}\right)S^{-B}D_{\boldsymbol\beta}(\boldsymbol v)d\boldsymbol v.
$$

令 $a_i=x_i^{-1}$，则 $S=\sum_i v_i/x_i$，$M(\boldsymbol u)=\sum_i x_i u_i=1/S$。故原积分中的 $M^{-q}=S^q$，于是

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)=
\left(\prod_i x_i^{-\beta_i}\right)
\mathbb E\left(\sum_i U_i/x_i\right)^{q-B}
=\left(\prod_i x_i^{-\beta_i}\right)F_{\boldsymbol\beta,B-q}(\boldsymbol x^{-1}).
$$

两加权均值均有固定的严格正上下界，因此所有实指数都可积分，不需半轴表示所要求的 $0<q<B$。当 $r=1$，$U_1=1$，同一恒等式直接成立。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

上一题取 $q=B$，原测度乘以 $M^{-B}=S^B$ 恰好消掉密度变换中的 $S^{-B}$。逆变换给 $v_i=x_iu_i/M$，所以对有界可测 $h$，

$$
\mathbb E\left[M^{-B}h((x_iU_i/M)_i)\right]
=\left(\prod_i x_i^{-\beta_i}\right)\mathbb E h(\boldsymbol U).
$$

取 $h=1$ 表明以 $\prod_i x_i^{-\beta_i}$ 归一化后的倾斜确实是概率，且 $V_i=x_iU_i/M$ 在它下的分布与原 Dirichlet 权重相同。由第62章的矩公式，

$$
\mathbb E_x V_i^2=\frac{\beta_i(\beta_i+1)}{B(B+1)},\qquad
\mathbb E_x V_iV_j=\frac{\beta_i\beta_j}{B(B+1)}\ (i\ne j).
$$

又 $\mathbb E_xV_i=\beta_i/B$，故对 $i\ne j$，

$$
\operatorname{Cov}_x(V_i,V_j)=\frac{\beta_i\beta_j}{B(B+1)}-\frac{\beta_i\beta_j}{B^2}
=-\frac{\beta_i\beta_j}{B^2(B+1)}.
$$

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

把 Dirichlet 密度乘以 $\prod_i u_i^{k_i}$，其核恰是参数 $\boldsymbol\beta+\boldsymbol k$ 的密度核；原归一化常数与新常数之比为

$$
\frac{\Gamma(B)}{\Gamma(B+n)}
\prod_i\frac{\Gamma(\beta_i+k_i)}{\Gamma(\beta_i)}
=\frac{\prod_i(\beta_i)_{k_i}}{(B)_n}.
$$

因此 $\mathbb E[M^{-q}\prod_iU_i^{k_i}]=(\prod_i(\beta_i)_{k_i}/(B)_n)F_{\boldsymbol\beta+\boldsymbol k,q}$。对严格正参数，$M$ 有局部统一正下界，$0\le U_i\le1$；任一固定阶的负幂导数具有可积的常数界。故逐参数求导后

$$
\partial_{\boldsymbol x}^{\boldsymbol k}F_{\boldsymbol\beta,q}
=(-1)^n(q)_n\mathbb E[M^{-q-n}\prod_iU_i^{k_i}]
=(-1)^n(q)_n\frac{\prod_i(\beta_i)_{k_i}}{(B)_n}F_{\boldsymbol\beta+\boldsymbol k,q+n}.
$$

当 $q=B-1$ 时，新参数的和为 $B+n$，恰有 $q+n=B+n-1$，所以 $F_{\boldsymbol\beta+\boldsymbol k,q+n}=H_{\boldsymbol\beta+\boldsymbol k}$。再用 $(B-1)_n/(B)_n=(B-1)/(B+n-1)$，得到 Carlson 的相应混合导数公式。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

参数 $(1,1)$ 的第一权重 $U$ 为均匀变量，$B=2$。由于 $q=-1$，$F_{(1,1),-1}(2,5)=\mathbb E(2U+5(1-U))=7/2$。倒数关系右端为 $(2^{-1}5^{-1})F_{(1,1),3}(1/2,1/5)$。直接积分，

$$
F_{(1,1),3}(1/2,1/5)=\int_0^1 (1/5+(3/10)u)^{-3}du
=\frac{(1/5)^{-2}-(1/2)^{-2}}{2(3/10)}
=\frac{25-4}{3/5}=35.
$$

乘以 $1/10$ 后得到 $7/2$，和左端相等。这一例子确实处于 $q<0$、互补指数 $B-q>B$ 的范围，正体现一般射影证明的推广。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

用 $(a)_{k+1}=(a+k)(a)_k$、$(k+1)!=(k+1)k!$ 及 $|\boldsymbol k+\boldsymbol e_i|=|\boldsymbol k|+1$，由显式系数得到

$$
(k_i+1)(B+|\boldsymbol k|)A_{\boldsymbol k+\boldsymbol e_i}
=(q+|\boldsymbol k|)(\beta_i+k_i)A_{\boldsymbol k}.
$$

注意 $B>0$，但 $A_{\boldsymbol k}$ 可能为零，故应写成乘法恒等式，不使用系数比作为除法。$\theta_i$ 和 $\theta$ 在单项式上的乘子分别为 $k_i,|\boldsymbol k|$。因此 $\theta_i(\theta+B-1)F$ 的 $\boldsymbol z^{\boldsymbol k}$ 系数为 $k_i(|\boldsymbol k|+B-1)A_{\boldsymbol k}$；当 $k_i\ge1$ 时，$z_i(\theta+q)(\theta_i+\beta_i)F$ 的相应系数为 $(|\boldsymbol k|-1+q)(k_i-1+\beta_i)A_{\boldsymbol k-\boldsymbol e_i}$。由上述递推，两者相等。$k_i=0$ 时均为零。绝对局部一致收敛许可逐项微分，于是得到方程。

当 $q=-h$，$h$ 为非负整数，$(q)_n$ 在 $n>h$ 时为零。递推中的 $(q+n)$ 在 $n=h$ 正好为零，因此截断处也满足乘法恒等式，其后的零系数满足同一方程。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

有 $\theta_i\theta F=z_iF_i+z_i^2F_{ii}+\sum_{j\ne i}z_i z_jF_{ij}$，故 Euler 方程左侧除以 $z_i$ 后为 $BF_i+z_iF_{ii}+\sum_{j\ne i}z_jF_{ij}$。右侧除以 $z_i$ 后为

$$
z_iF_i+z_i^2F_{ii}+\sum_{j\ne i}z_i z_jF_{ij}
+\beta_i\sum_jz_jF_j+qz_iF_i+q\beta_iF.
$$

将右侧移至左侧，并合并 $F_i$ 项，可得

$$
z_i(1-z_i)F_{ii}+
(1-z_i)\sum_{j\ne i}z_jF_{ij}+
[B-(1+q+\beta_i)z_i]F_i
-\beta_i\sum_{j\ne i}z_jF_j-q\beta_iF=0.
$$

先在 $z_i\ne0$ 消去因子，再由连续性推广至零坐标。对单变量，两个涉及 $j\ne i$ 的和为空，余下正是 $z(1-z)F''+[B-(1+q+\beta_1)z]F'-q\beta_1F=0$。

任一归一化解析解 $G=\sum_{\boldsymbol k}g_{\boldsymbol k}\boldsymbol z^{\boldsymbol k}$ 都满足第一题递推且 $g_{\boldsymbol 0}=1$。对总次数作归纳，设 $|\boldsymbol k|>0$，总可以选取 $k_i>0$，其递推左端系数 $k_i(B+|\boldsymbol k|-1)>0$，因此 $g_{\boldsymbol k}$ 唯一由上一总次数确定。已知 $F$ 的系数满足所有方程，故逐项为 $g_{\boldsymbol k}$，由解析性得到局部唯一。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

令 $n=|\boldsymbol k|$、$C_{\boldsymbol k}=(q+n)A_{\boldsymbol k}/(B+n)$。第一题递推给 $(k_i+1)A_{\boldsymbol k+\boldsymbol e_i}=(\beta_i+k_i)C_{\boldsymbol k}$，对 $j$ 同理。左侧 $(z_i-z_j)F_{ij}$ 的第 $\boldsymbol k$ 项为

$$
k_i(k_j+1)A_{\boldsymbol k+\boldsymbol e_j}
-k_j(k_i+1)A_{\boldsymbol k+\boldsymbol e_i}
=(k_i\beta_j-k_j\beta_i)C_{\boldsymbol k}.
$$

若任一个 $k$ 分量为零，相应的带零因子项仍适用。右侧 $\beta_jF_i-\beta_iF_j$ 的系数为

$$
[\beta_j(\beta_i+k_i)-\beta_i(\beta_j+k_j)]C_{\boldsymbol k}
=(k_i\beta_j-k_j\beta_i)C_{\boldsymbol k}.
$$

因此恒等式成立。在 $z_i=z_j$ 上，不应除以 $z_i-z_j$，而应得到 $\beta_jF_i=\beta_iF_j$，也就是两个坐标的首阶变化按形状参数成比例。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

逐项求导并重编号，$\boldsymbol z^{\boldsymbol k}$ 的新系数是

$$
A_{\boldsymbol k+\boldsymbol\ell}
\prod_i\frac{(k_i+\ell_i)!}{k_i!}.
$$

设 $s=|\boldsymbol\ell|$、$n=|\boldsymbol k|$。利用 $(a)_{s+n}=(a)_s(a+s)_n$，展开为

$$
\frac{(q)_s}{(B)_s}\prod_i(\beta_i)_{\ell_i}\,
\frac{(q+s)_n}{(B+s)_n}
\prod_i\frac{(\beta_i+\ell_i)_{k_i}}{k_i!}.
$$

因此导数公式如题。它在原点尤其给出所有 Taylor 系数。指定形状总和为 $B=3$，$q=2$，$\beta_1=\beta_2=1$。所以

$$
F_1(0)=\frac{2}{3},\qquad
F_{11}(0)=\frac{(2)_2(1)_2}{(3)_2}=\frac{6\cdot2}{12}=1,\qquad
F_{12}(0)=\frac{(2)_2(1)_1(1)_1}{(3)_2}=\frac12.
$$

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

令 $x_i=1-z_i$（$i\le m$），基准参数 $x_{m+1}=1$。则 $F_D^{(m)}$ 的 Dirichlet 期望为 $F_{\boldsymbol\beta,q}(\boldsymbol x)$。第六十五章的互补指数关系给

$$
F_{\boldsymbol\beta,q}(\boldsymbol x)
=\left(\prod_{i=1}^m(1-z_i)^{-\beta_i}\right)
F_{\boldsymbol\beta,B-q}(\boldsymbol x^{-1}).
$$

倒数参数 $x_i^{-1}=1/(1-z_i)=1-z_i/(z_i-1)$，故右侧是带变换变量 $w_i=z_i/(z_i-1)$ 的 同一定义的 Lauricella $F_D^{(m)}$（指数改为 $B-q$）。由于 $1-w_i>0$，真实变量处的 Dirichlet 定义始终可用。

当 $(z_1,z_2)=(-3,-7)$，原模长最大为七，不满足原级数的充分收敛条件；变换后为 $(3/4,7/8)$，其最大模为 $7/8<1$，于是变换后的级数和严格尾项界可以使用。$q=B$ 时新指数 $B-q=0$，对应任意正均值的零次幂期望为一，故 $F_D^{(m)}(B;\boldsymbol\beta';B;\boldsymbol z)=\prod_i(1-z_i)^{-\beta_i}$，与直接二项乘积展开一致。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

对 $r=2$，可重新编号使 $x_1<x_2$。因 $U_2$ 均匀于 $(0,1)$，$M=x_1+(x_2-x_1)U_2$ 均匀于两节点之间，其尾概率按 $t<x_1$、$x_1\le t<x_2$ 及 $t\ge x_2$ 三段分别为一、$(x_2-t)/(x_2-x_1)$、零。统一写成 $[(x_2-t)_+-(x_1-t)_+]/(x_2-x_1)$，这正是所求的两个截断幂项。

对于 $r\ge3$，令 $S=U_r$，$V_i=U_i/(1-S)$（$i<r$），则 $S$ 的密度为 $(r-1)(1-s)^{r-2}$，$V$ 独立为 $r-1$ 维均匀 Dirichlet 权重。可由自由坐标的缩放 Jacobian $(1-s)^{r-2}$ 直接验证。分解为 $M=(1-S)\sum_{i<r}x_iV_i+Sx_r$，设后者较小节点集的尾函数为 $G_{r-1}$，便得

$$
\mathbb P(M>t\mid S=s)=G_{r-1}\left(\frac{t-sx_r}{1-s}\right),
\qquad 0<s<1.
$$

这给出所需递推起点。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

归纳假设 $G_{r-1}(u)=\sum_{i<r}(x_i-u)_+^{r-2}/d'_i$，其中 $d'_i=\prod_{j<r,j\ne i}(x_i-x_j)$。代入上一题条件尾概率并乘以密度，分母中的 $(1-s)^{r-2}$ 抵消，故

$$
\mathbb P(M>t)=\sum_{i<r}\frac{r-1}{d'_i}
\int_0^1((1-s)x_i+sx_r-t)_+^{r-2}\,ds.
$$

对 $r\ge3$，截断幂的原函数是相应的 $(r-1)$ 次幂除以 $r-1$，因此每个积分乘 $r-1$ 后为 $[(x_r-t)_+^{r-1}-(x_i-t)_+^{r-1}]/(x_r-x_i)$。节点两两不同保证分母不为零。相应的 $x_i$ 项系数为 $1/[(x_i-x_r)d'_i]=1/d_i$。

取 $P(X)=\prod_{i<r}(X-x_i)$，多项式

$$
Q(X)=\sum_{i<r}\frac{1}{d'_i}\prod_{j<r,j\ne i}(X-x_j)
$$

次数至多 $r-2$，且在 $r-1$ 个不同节点 $x_i$ 都等于一，故 $Q=1$。在 $X=x_r$ 时除以 $P(x_r)\ne0$，即得 $\sum_{i<r}1/[(x_r-x_i)d'_i]=1/P(x_r)=1/d_r$。这正是 $x_r$ 项系数，归纳完成。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

尾函数在每个有界区间内绝对连续，其负导数即密度。在非节点处，求导得到

$$
p_M(t)=(r-1)\sum_i\frac{(x_i-t)_+^{r-2}}{d_i}.
$$

对于 $r=2$，零次截断幂作指标处理。随机均值为凸组合，故支撑在节点区间内；尾函数非增且端点分别为一、零，保证密度非负且积分为一。对 $r\ge3$，单项截断幂次数为 $r-2$，在截断处两侧直到 $r-3$ 次导数一致（其值为零），故总密度属于 $C^{r-3}$，各节点之间为多项式。

对节点 $(0,1,3)$，分母依次为 $3,-2,6$，从而密度在 $0<t<1$ 时为 $2t/3$，在 $1<t<3$ 时为 $(3-t)/3$，外部为零。积分求均值：

$$
\mathbb EM=\frac{2}{3}\int_0^1t^2dt+
\frac13\int_1^3t(3-t)dt
=\frac29+\left[\frac{t^2}{2}-\frac{t^3}{9}\right]_1^3
=\frac29+\frac{10}{9}=\frac43.
$$

这与 $\mathbb EU_i=1/3$ 所给的节点平均 $(0+1+3)/3=4/3$ 一致。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

若 $s>0$，将密度的有限和逐项乘 $e^{st}$ 后积分，换元 $u=x_i-t$ 得

$$
\mathbb E e^{sM}
=(r-1)\sum_i\frac{e^{sx_i}}{d_i}
\int_0^\infty e^{-su}u^{r-2}du
=\frac{(r-1)!}{s^{r-1}}\sum_i\frac{e^{sx_i}}{d_i}.
$$

每个积分有限，故各项虽可带符号也可线性相加。若 $s<0$，令 $v=-s>0$，则 $sM=v(-M)$，而 $-M$ 是节点 $-x_i$ 的随机均值，相应分母 $d_i^-=(-1)^{r-1}d_i$。将正参数公式用于 $v,-M$，可恢复原式中的 $s^{r-1}$ 和 $e^{sx_i}$。

最后，对 $0\le k\le r-1$，Lagrange 插值恒等式为

$$
X^k=\sum_i x_i^k\frac{\prod_{j\ne i}(X-x_j)}{d_i}.
$$

比较 $X^{r-1}$ 的系数，得 $k<r-1$ 时 $\sum_i x_i^k/d_i=0$，而 $k=r-1$ 时该和为一。展开 $\sum_i e^{sx_i}/d_i$，因此等于 $s^{r-1}/(r-1)!+O(s^r)$。乘外部因子后趋于一，与 $s=0$ 的真实指数矩一致。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

设三节点列 $x^{(n)}$ 两两不同且趋于 $(0,0,1)$。用同一个均匀 Dirichlet 权重 $U$ 定义 $M_n=\sum_i x_i^{(n)}U_i$，则

$$
|M_n-U_3|\le\max_i|x_i^{(n)}-x_i|
\quad\text{其中 }x=(0,0,1).
$$

右侧趋于零，故一致于权重的点值收敛蕴含弱收敛（对任意有界连续测试函数使用支配收敛）。极限变量 $U_3$ 的分布为 $\operatorname{Beta}(1,2)$，密度 $2(1-t)\mathbf1_{(0,1)}(t)$，均值 $2\int_0^1t(1-t)\,dt=1/3$。这也等于目标节点平均。

若所有节点都趋于同一个实点 $c$，同一误差估计使 $M_n\to c$，弱极限为 $\delta_c$ 点质量，无通常 Lebesgue 密度。由于前两节点重合时相关 $d_i$ 已为零，不可将它们的数值直接代进带分母的公式；这种极限只能先合并同值形状参数，或在整体和中处理抵消然后取极限。上述共同权重的收敛给出了分布层面直接可靠的结论。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

$m=0$ 时显式式子即 $f[x_0]=f(x_0)$，空乘积为一。假设低阶公式成立。将它代入递推，对中间指标 $1\le i<m$，$f(x_i)$ 的系数为

$$
\frac1{x_m-x_0}\left[
\frac1{(x_i-x_m)\prod_{1\le j<m,j\ne i}(x_i-x_j)}
-\frac1{(x_i-x_0)\prod_{1\le j<m,j\ne i}(x_i-x_j)}
\right].
$$

通分后分子出现 $(x_i-x_0)-(x_i-x_m)=x_m-x_0$，故系数恰为 $1/\prod_{j\ne i}(x_i-x_j)$。对于 $i=m$ 只有第一项，除以 $x_m-x_0$ 正好补上缺失因子；对于 $i=0$ 只有负的第二项，其除以 $x_m-x_0$ 等价于除以 $x_0-x_m$，亦补上缺失因子。因此得到

$$
f[x_0,\ldots,x_m]=\sum_i\frac{f(x_i)}{\prod_{j\ne i}(x_i-x_j)}.
$$

它是所有节点的同型项的和，不依赖排列，所以对称；与 Lagrange 插值多项式比较亦可知它就是 $m$ 次项系数。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

定义 $J_m$ 为高阶导数的单纯形积分，$J_0=f$。固定公共中间权重 $u_1,\ldots,u_{m-1}$，令 $s=1-\sum_{i=1}^{m-1}u_i,\ Y=\sum_{i=1}^{m-1}u_i x_i$。两份低阶积分都可选这些作为自由权重、剩余权重为 $s$，只是剩余节点分别取 $x_m$ 和 $x_0$。不同自由坐标之间只是将一个坐标替为一减其他坐标之和并重排行列，绝对 Jacobian 为一。

故低阶积分差除以 $x_m-x_0$ 后，其被积函数为

$$
\frac{f^{(m-1)}(Y+sx_m)-f^{(m-1)}(Y+sx_0)}
{x_m-x_0}
=s\int_0^1 f^{(m)}(Y+s[(1-v)x_0+vx_m])\,dv.
$$

这是微积分基本定理；当 $s=0$ 时直接为零。对于 $s>0$，令 $u_m=sv$，固定其余坐标时 $du_m=s\,dv$，$0\le u_m\le s$，原中间权重与新坐标恰遍历 $\Delta_m$。此时剩余权重为 $u_0=s-u_m$，被积函数变成 $f^{(m)}(\sum_{i=0}^m u_ix_i)$。于是低阶递推正好等于 $J_m$。用 $J_0=f$ 归纳得到 Hermite–Genocchi 公式。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

$\Delta_m$ 的体积 $1/m!$，故均匀 Dirichlet 权重的自由坐标概率密度为 $m!$。第二题因此给

$$
f[x_0,\ldots,x_m]=\frac1{m!}\mathbb E f^{(m)}\left(\sum_iU_ix_i\right).
$$

由于权重非负且和为一，均值位于节点凸包，因此对该凸包上的导数最小值、最大值取期望就得到相应的差商上下界。

若节点组 $x_i^{(n)}\to x_i$，则用同一 $U$ 耦合，均值之差绝对值至多 $\max_i|x_i^{(n)}-x_i|\to0$。导数在共同紧区间内一致连续，故平均也收敛，说明差商可对重复节点连续延拓；全部节点相等于 $x$ 时均值恒为 $x$，差商为 $f^{(m)}(x)/m!$。

对两组同阶节点，设 $\delta=\max_i|x_i-y_i|$，则 $|\sum U_ix_i-\sum U_iy_i|\le\delta$。由导数在共同凸包的连续模 $\omega$，同权重下被积值差至多 $\omega(\delta)$。取期望并除以 $m!$，即得到所求的差商差值估计。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

对 $f(x)=x^{m+k}$，$f^{(m)}(x)=(m+k)!x^k/k!$。用多项式展开与均匀 Dirichlet 矩公式，

$$
\begin{aligned}
\mathbb E\left(\sum_iU_ix_i\right)^k
&=\sum_{|\boldsymbol j|=k}\frac{k!}{\prod_i j_i!}
\frac{\prod_i j_i!}{(m+1)_k}\prod_i x_i^{j_i}\\
&=\frac{k!}{(m+1)_k}\sum_{|\boldsymbol j|=k}\prod_i x_i^{j_i}.
\end{aligned}
$$

再乘导数系数并除以 $m!$，利用 $(m+1)_k=(m+k)!/m!$，得到差商等于上述齐次对称多项式。所有节点重合情况已由连续延拓保证。

对于 $m=2,k=2$ 和 $(1,2,2)$，需计算 $x^4$ 二阶差商，对称多项式为 $1^2+2^2+2^2+1\cdot2+1\cdot2+2\cdot2=17$。直接计算令 $f=x^4$，则 $f[1,2]=(16-1)/(2-1)=15$，$f[2,2]=f'(2)=32$，故 $f[1,2,2]=(32-15)/(2-1)=17$，一致。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

令 $M=\sum_iU_ix_i$。若每个节点距 $x$ 至多 $\delta$，则 $|M-x|\le\sum_iU_i|x_i-x|\le\delta$。假定 $f^{(m)}$ 在包含两者的共同凸包上为 $L$-Lipschitz，得 $|f^{(m)}(M)-f^{(m)}(x)|\le L\delta$。由 Dirichlet 差商公式，

$$
\left|f[x_0,\ldots,x_m]-\frac{f^{(m)}(x)}{m!}\right|
\le\frac{L\delta}{m!}.
$$

当节点凸包上的 $f^{(m)}$ 非负时，该公式又给 $f[x_0,\ldots,x_m]\ge0$，无需区分节点是否重复或其排列顺序。如果导数在凸包上严格正（连续），其在紧凸包的最小值严格正，故差商亦严格正。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

均匀 Dirichlet 权重 $V_j$ 可由独立 Gamma$(1,1)$ 变量 $G_j$ 除以共同总和得到（第62章的 Gamma 变量构造）。将这些独立变量分成大小为 $\beta_i$ 的组，则每组和服从 Gamma$(\beta_i,1)$（相同率参数的 Gamma 变量相加使形状相加），各组和相互独立，再除以共同总和就给出形状参数 $\boldsymbol\beta$ 的 Dirichlet 权重 $U_i$。对应的节点列表将 $x_i$ 重复 $\beta_i$ 次，所以加权均值逐点满足 $\sum_j V_j y_j=\sum_i U_ix_i$。

对 $H^{(m)}(x)=x^{-q}$、$m=N-1$ 用第68章的均匀 Dirichlet 公式得

$$
H[y_1,\ldots,y_N]=\frac1{m!}\mathbb E H^{(m)}\left(\sum_jV_jy_j\right)
=\frac1{m!}F_{\boldsymbol\beta,q}.
$$

由于递推或积分公式，$m$ 次导数为零的函数具有零 $m$ 阶差商。因此任何两份相同 $m$ 次导数的原函数给相同差商；$m=0$ 时原函数已唯一指定，也符合结论。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

若 $q\notin\{1,\ldots,m\}$，乘积 $\prod_{j=1}^m(j-q)$ 非零，而逐次微分给

$$
\frac{d^m}{dx^m}x^{m-q}=\left(\prod_{j=1}^m(j-q)\right)x^{-q}.
$$

（$m=0$ 时空乘积为一）。故选择 $H(x)=x^{m-q}/\prod_{j=1}^m(j-q)$，由第一题得到一般幂公式。

当 $q=-1$ 时，分母积为 $\prod_{j=1}^m(j+1)=(m+1)!$，因此 $F_{\boldsymbol\beta,-1}$ 是 $(x^{m+1})$ 的 $m$ 阶差商乘 $1/(m+1)$。第68章的齐次对称多项式结论在 $k=1$ 时给差商为 $\sum_{j=1}^{N}y_j$，所以

$$
F_{\boldsymbol\beta,-1}(\boldsymbol x)
=\frac{\sum_j y_j}{N}
=\frac{\sum_i\beta_i x_i}{N}.
$$

这与 Dirichlet 均值 $\mathbb EU_i=\beta_i/N$ 所得结果相同。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

令 $k\in\{1,\ldots,m\}$，$n=m-k\ge0$。由 Leibniz 公式计算 $x^n\log x$ 的 $n$ 次导数：全微分 $x^n$ 的项为 $n!\log x$，其余项将 $x^n$ 微分若干次、$\log x$ 微分剩余次数，幂次相互抵消，因而每项是常数。再微分一次，

$$
\frac{d^{n+1}}{dx^{n+1}}(x^n\log x)=\frac{n!}{x}.
$$

再对右侧微分 $k-1$ 次，得到 $(-1)^{k-1} n!(k-1)!x^{-k}$。所以除以该非零系数后的函数满足 $H^{(m)}(x)=x^{-k}$。由第一题得

$$
F_{\boldsymbol\beta,k}=
\frac{m!(-1)^{k-1}}{(m-k)!(k-1)!}(x^{m-k}\log x)[y_1,\ldots,y_N].
$$

若直接把 $q=k$ 代入一般幂公式，分母 $\prod_j(j-q)$ 有一项为零，同时 $x^{m-k}$ 的次数严格小于 $m$，其 $m$ 阶差商为零，得到未定义的 $0/0$，并不能得出零或无穷的结论。对数原函数避免了这个除零问题。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

取 $(2,1)$ 时，重复节点 $(a,a,b)$，$m=2$。$q=1$ 的原函数是 $H(x)=x\log x$，二阶导数 $1/x$。合流差商递推为

$$
2H[a,a,b]=2\frac{H[a,b]-H'(a)}{b-a}
=\frac{2[b\log(b/a)-(b-a)]}{(b-a)^2}.
$$

另用 $U\sim\operatorname{Beta}(2,1)$，密度为 $2u$，加权均值 $au+b(1-u)$。令 $t=b-(b-a)u$（若 $b<a$ 则按有向积分处理，换元结论相同），得

$$
\int_0^1\frac{2u}{au+b(1-u)}du
=\frac{2}{(b-a)^2}\int_a^b\frac{b-t}{t}dt
=\frac{2[b\log(b/a)-(b-a)]}{(b-a)^2}.
$$

当 $b\to a$，正均值在充分小的参数邻域内有统一正下界，并趋向常数 $a$。支配收敛给 $F\to1/a$；或者令 $\delta=(b-a)/a$，用 $(1+\delta)\log(1+\delta)-\delta=\delta^2/2+O(\delta^3)$ 直接得同极限。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

当 $q=2=m$ 时，可取 $H(x)=-\log x$，其二阶导数为 $1/x^2$。若 $a\ne b$，有 $H[a,b]=-\log(b/a)/(b-a)$、$H[a,a]=-1/a$，故

$$
F_{(2,1),2}(a,b)=2H[a,a,b]
=\frac{2[(b-a)/a-\log(b/a)]}{(b-a)^2}.
$$

对 Beta$(2,1)$ 密度积分，同样换元 $t=b-(b-a)u$，

$$
\begin{aligned}
\int_0^1\frac{2u}{(au+b(1-u))^2}du
&=\frac{2}{(b-a)^2}\int_a^b\frac{b-t}{t^2}dt\\
&=\frac{2[b/a-1-\log(b/a)]}{(b-a)^2},
\end{aligned}
$$

与差商公式相同。若全部节点为 $a>0$，对任意实 $q$ 都有加权均值为常数 $a$，故 $F=a^{-q}$。合流公式对此同样适用，因为 $m!H[a,\ldots,a]=H^{(m)}(a)=a^{-q}$。所以全重合点不是积分的奇性，只是某些直接求和表达的零分母。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

令 $\Omega=\mathbb C\setminus(-\infty,x_r]$。对 $z$ 属于其紧子集、$x$ 属于紧支撑 $[x_1,x_r]$，主值幂 $(z-x)^{-B}$ 与其 $z$ 导数一致有界，故积分定义解析函数；有限乘积也是解析函数。对所有 $z>x_r$，取 $a_i=z-x_i$ 应用第62章的正实恒等式，它们的值相同。因此依恒等定理在连通的 $\Omega$ 中处处相等。对非节点 $t$，若 $t<x_i$ 则主值辐角从上方趋于 $\pi$，因子趋于 $|t-x_i|^{-\beta_i}e^{-i\pi\beta_i}$；若 $t>x_i$ 则辐角趋于零。相乘可得

$$
G_B(t+i0)=\exp(-i\pi b(t))\prod_i|t-x_i|^{-\beta_i},
\qquad \operatorname{Im}G_B(t+i0)=-\sin(\pi b(t))P(t).
$$

在不含节点的紧实区间上因距离节点有统一正下界，所以收敛一致。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

在自由坐标 $u_1,\ldots,u_{r-1}$ 中，$X=x_r+\sum_{i<r}(x_i-x_r)u_i$，且 $x_1-x_r\ne0$。取任意一维 Lebesgue 零集 $A$，固定 $u_2,\ldots,u_{r-1}$ 后，$X\in A$ 的 $u_1$ 集合是零集，因为非零仿射变换保留零集。权重联合密度在单纯形外延为零，对指标函数乘此非负密度用 Tonelli，得 $\mathbb P(X\in A)=0$。所以均值分布绝对连续，节点没有原子。若所有节点等于 $c$，则各权重和一使 $X=c$，得到 $\delta_c$，这时上述非零仿射系数不存在。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

假设总形状一。因为 $(t+i\eta-x)^{-1}=(t-x-i\eta)/[(t-x)^2+\eta^2]$，所以负虚部除以 $\pi$ 恰为 $\eta/[\pi((t-x)^2+\eta^2)]$ 的 $\mu$ 积分。对不含节点的闭区间 $[l,h]$，先用 Tonelli 对 $t$ 积分，得

$$
\int\frac{\arctan((h-x)/\eta)-\arctan((l-x)/\eta)}{\pi}\,d\mu(x).
$$

积分内在端点外趋于 $(l,h)$ 的指示函数，在端点为 $1/2$；绝对值不超过一，且端点无原子，所以其极限为 $\mu((l,h))$。另一方面乘积边界值在此区间一致收敛，给相同极限 $\int_l^h \sin(\pi b(t))P(t)/\pi\,dt$。因此在每个开节点间隙上两测度一致（由区间生成 Borel 集），节点处原测度无质量。因为形状 $\beta_i\in(0,1)$，节点附近的 $P(t)$ 最多是常数倍 $|t-x_i|^{-\beta_i}$，所以候选密度可积。区间外尾和为零或一，正弦为零；各内部间隙正弦为正。合并间隙并排除无原子有限节点，全部密度积分等于一。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

若形状 $\alpha+\beta=1$，对应节点 $a,b$，则 $U_2\sim\operatorname{Beta}(\beta,\alpha)$、$X=a+(b-a)U_2$。变量变换后所得密度为 $(t-a)^{\beta-1}(b-t)^{\alpha-1}/\mathrm B(\beta,\alpha)$，因为 $b-a$ 的总指数 $\alpha+\beta-1$ 为零。利用 $\mathrm B(\beta,\alpha)=\pi/\sin(\pi\beta)$ 与 $\beta-1=-\alpha,\alpha-1=-\beta$，恰为所求反演式。当两形状各 $1/2$，密度为 $1/[\pi\sqrt{(t-a)(b-t)}]$。置 $v=(t-a)/(b-a)$，继而置 $v=\sin^2\theta$，分布函数为

$$
F(t)=\frac2\pi\arcsin\sqrt{\frac{t-a}{b-a}},\qquad a<t<b.
$$

端点外值分别为零和一。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

尾形状在 $(0,1)$ 为 $2/3$，在 $(1,2)$ 为 $1/3$，相应正弦均为 $\sqrt3/2$，所以密度为 $\sqrt3|t(t-1)(t-2)|^{-1/3}/(2\pi)$，支撑外零。变换 $t\mapsto2-t$ 不改变它，且节点处无原子，因此左右区间质量各为一半，均值为一。第62章矩公式给

$$
\operatorname{Var}(X)=\frac{1}{B+1}\sum_i\frac{\beta_i}{B}(x_i-1)^2
=\frac12\left(\frac13+0+\frac13\right)=\frac13.
$$

中间节点的 $|t-1|^{-1/3}$ 发散是可积的密度奇性，并不代表点质量。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

取有限区间 $J$，可选 $L>0$ 使 $|t-x|\le L$ 对所有 $t\in J,x\in[a,b]$ 成立。于是对每个 $x$，$\int_J|t-x|^{-B}dt\le2L^{1-B}/(1-B)$。对 $\mu$ 积分并用 Tonelli，二重积分有限。故几乎每个 $t$ 对 $x$ 的内层积分有限，此时 $\mu(\{t\})=0$。因 $|(t+i\eta-x)^{-B}|\le|t-x|^{-B}$，可按支配收敛取边界；当 $x<t$ 因子趋正实值，$x>t$ 时因子趋于 $e^{-i\pi B}(x-t)^{-B}$。于是

$$
-\operatorname{Im}G_B(t+i0)=\sin(\pi B)\int_{(t,b]}(x-t)^{-B}\,d\mu(x)
$$

对几乎每个 $t$ 成立。这一证明没有假设 $\mu$ 对 Lebesgue 测度绝对连续。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

令 $H_B(t)=\int_{(t,b]}(x-t)^{-B}d\mu(x)$，对 $a\le y<b$ 积分 $(t-y)^{B-1}H_B(t)$，由 Tonelli 可先对 $x>y$ 积分，再对 $y<t<x$ 积分。令 $u=(t-y)/(x-y)$，内层变为

$$
\int_0^1u^{B-1}(1-u)^{-B}du=\mathrm B(B,1-B)=\frac{\pi}{\sin(\pi B)}.
$$

因为常数有限，其外层乘上 $\mu((y,b])$。故

$$
\mu((y,b])=-\frac1\pi\int_y^b(t-y)^{B-1}\operatorname{Im}G_B(t+i0)\,dt.
$$

$b$ 处的原子若存在，会参与所有 $y<b$ 的积分并恰好贡献其质量；$y$ 处原子不会进入 $x>y$ 的内积分，因此排除。这是严格右尾公式，而非左闭右闭区间公式。即使某些 $t$ 处的边界发散，积分中相应的零测集也不影响等式。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

对于 Dirichlet 均值，上一章的解析恒等式给非节点处 $-\operatorname{Im}G_B(t+i0)=\sin(\pi b(t))P(t)$；代入第二题即有书中的尾公式。每个形状均小于 $B<1$，因此当 $t$ 接近非下限的某节点时，核 $(t-y)^{B-1}$ 有界，乘积最多为常数倍 $|t-x_i|^{-\beta_i}$，可积。下限若不在节点仅有指数 $B-1>-1$，若恰为某节点，则指数为 $B-1-\beta_i>-1$，因为另有正形状。所有正弦因子非负，且有界。相异节点使均值分布连续，无节点原子，故 $y=x_1$ 时右尾为一；$y=x_r$ 时为空积分，右尾为零。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

记 $L=b-a$、$s=(b-y)/L$。将 $t=b-Lsu$ 代入反演积分，有 $t-y=Ls(1-u)$、$t-a=L(1-su)$、$b-t=Lsu$，$|dt|=Lsdu$。由于 $B-\alpha-\beta=0$，$L$ 的幂次抵消，$s$ 的剩余指数为 $B-\beta=\alpha$：

$$
\frac{\sin(\pi\beta)}{\pi}s^\alpha\int_0^1(1-u)^{B-1}u^{-\beta}(1-su)^{-\alpha}du.
$$

用正项级数展开 $(1-su)^{-\alpha}$，每项积分为 $\mathrm B(1-\beta+k,B)=\mathrm B(1-\beta,B)(1-\beta)_k/(1+\alpha)_k$。归一化常数满足

$$
\frac{\sin(\pi\beta)}{\pi}\mathrm B(1-\beta,B)
=\frac{\Gamma(B)}{\Gamma(\beta)\Gamma(1+\alpha)}
=\frac1{\alpha\mathrm B(\alpha,\beta)}.
$$

用 $(\alpha)_k/(1+\alpha)_k=\alpha/(\alpha+k)$ 化简全式，得到 $\sum_{k\ge0}(1-\beta)_ks^{k+\alpha}/[k!(k+\alpha)\mathrm B(\alpha,\beta)]$。而该级数正是将 Beta 尾积分 $\mathrm B(\alpha,\beta)^{-1}\int_0^sv^{\alpha-1}(1-v)^{\beta-1}dv$ 的 $(1-v)^{\beta-1}$ 展开并逐项积分的结果，故两式一致。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

对 $\delta_c$，有 $G_B(z)=(z-c)^{-B}$。其上侧边界的负虚部为 $\sin(\pi B)(c-t)^{-B}$ 对 $t<c$ 成立，$t>c$ 则为零；$t=c$ 可能发散，但单点不影响积分。若 $y<c$，反演右端为

$$
\frac{\sin(\pi B)}{\pi}\int_y^c(t-y)^{B-1}(c-t)^{-B}dt
=\frac{\sin(\pi B)}{\pi}\mathrm B(B,1-B)=1.
$$

若 $y\ge c$，积分区间没有 $t<c$ 的部分，结果为零。特别当 $y=c$ 时为零，恰好排除 $y$ 处的原子。一般反演证明只用非负函数积分换序和对几乎处处的边界值取积分，完全允许原测度有有限或可数原子、奇异连续部分等。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

对任意紧集 $K\subset\Omega=\mathbb C\setminus(-\infty,b]$，和 $x\in[a,b]$，$z-x$ 处于去掉非正实轴的一个紧集，特别其模有正下界。主值幂及任意固定阶的 $z$ 导数在该紧集上一致有界，所以可在概率积分内微分。由于

$$
\frac{d^n}{dz^n}(z-x)^{-c}=(-1)^n(c)_n(z-x)^{-c-n},
$$

积分后即得 $G_c^{(n)}=(-1)^n(c)_nG_{c+n}$，并且 $G_c$ 解析。这里不需要概率具有密度；主控关于所有支撑点同样成立，原子亦可直接积分。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

对于实 $z>b$，将 $y=z-x>0$ 代入

$$
\int_0^\infty t^{B-c-1}(y+t)^{-B}dt=y^{-c}\mathrm B(B-c,c)
$$

（由 $t=yu$ 得），由于 $B-c,c>0$ 两端收敛。对 $x$ 积分，Tonelli 允许交换非负积分，得到 $G_c(z)=\mathrm B(B-c,c)^{-1}\int_0^\infty t^{B-c-1}G_B(z+t)dt$。对一般紧 $K\subset\Omega$，所有 $z+t$ 仍在 $\Omega$；当 $t$ 有界时在同一紧解析区域内，$G_B$ 和导数有界，乘 $t^{B-c-1}$ 在零端可积。当 $t$ 足够大，$|z+t-x|\ge t/2$ 一致成立，故变换项模最多 $O(t^{-B})$，一阶导数最多 $O(t^{-B-1})$，乘权重均在无穷端可积。这样半轴积分绝对收敛并可局部积分微分，定义解析函数。由连通区域内恒等定理，其与 $G_c$ 在实区间上的恒等关系延伸到整个 $\Omega$，Beta 常数展开为 $\Gamma(B-c)\Gamma(c)/\Gamma(B)$。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

固定 $B>c>a_0>0$。连续两次降阶所含二重积分在取绝对值后，以 $u=s+t$、$s=uv$ 换元，非负换序给

$$
\int_{s,t>0}s^{c-a_0-1}t^{B-c-1}|G_B(z+s+t)|dsdt
=\mathrm B(c-a_0,B-c)\int_0^\infty u^{B-a_0-1}|G_B(z+u)|du<\infty.
$$

最后积分是直接降阶的绝对收敛式。由 Fubini，对未取绝对值的双积分相同合并亦成立。将两次归一化常数及 Beta 积分相乘：

$$
\frac{\Gamma(c)\Gamma(B)}{\Gamma(c-a_0)\Gamma(a_0)\Gamma(B-c)\Gamma(c)}
\frac{\Gamma(c-a_0)\Gamma(B-c)}{\Gamma(B-a_0)}
=\frac{\Gamma(B)}{\Gamma(B-a_0)\Gamma(a_0)}.
$$

即与一次直接降到 $a_0$ 完全相同。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

$\mu=\delta_a$ 给 $G_B(z)=(z-a)^{-B}$。先对实 $z>a$，用直接 Beta 积分

$$
(B-1)\int_0^\infty t^{B-2}(z-a+t)^{-B}dt
=(B-1)\mathrm B(B-1,1)/(z-a)=\frac1{z-a}.
$$

解析延拓给所有 $z\notin(-\infty,a]$ 上的 Cauchy 变换。对 $x_0\in\mathbb R$，

$$
-\eta\operatorname{Im}(x_0-a+i\eta)^{-1}
=\frac{\eta^2}{(x_0-a)^2+\eta^2}.
$$

当 $x_0=a$ 时恒为一，其他位置趋零，所以点态原子反演确定唯一的单位质量确在 $a$。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

由普通变换 $-\operatorname{Im}G_1(y+i\eta)/\pi=\int\eta/[\pi((y-x)^2+\eta^2)]d\mu(x)$。非负核可用 Tonelli，积分在 $[l,h]$ 上变成

$$
\int\frac{\arctan((h-x)/\eta)-\arctan((l-x)/\eta)}{\pi}d\mu(x).
$$

该含参函数在零与一之间，逐点极限是内部点的一、外部点的零和端点的二分之一，故由支配收敛得到 $\mu((l,h))+\frac12[\mu(\{l\})+\mu(\{h\})]$。此外 $-\eta\operatorname{Im}G_1(t+i\eta)$ 的积分核 $\eta^2/((t-x)^2+\eta^2)$ 逐点趋于 $\mathbf1_{\{t\}}$ 且被一控制，故恢复任一点的原子质量。若已知 $G_B$（$B>1$），可先降阶到 $G_1$，然后用此方法恢复全部开区间质量并核对端点原子；开区间决定实线 Borel 概率，因此整个测度唯一确定。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

对 $B>1$，由上一章降阶公式，$G_1(y+i\eta)=(B-1)\int_0^\infty t^{B-2}G_B(y+t+i\eta)dt$。当 $y$ 不是节点，$t\downarrow0$ 时 $P(y+t)$ 有界；$t^{B-2}$ 因 $B>1$ 在零处可积。当 $t_0>0$ 且 $y+t_0=x_i$，除了这一节点因子外其他因子及 $t^{B-2}$ 均局部有界，奇性 $|t-t_0|^{-\beta_i}$ 因 $\beta_i<1$ 可积。无穷端 $P(y+t)=O(t^{-B})$，乘权重为 $O(t^{-2})$。对非节点 $y+t$，

$$
|G_B(y+t+i\eta)|\le\prod_i|y+t-x_i|^{-\beta_i}=P(y+t).
$$

因此用上述可积主控，在 $\eta\downarrow0$ 时取边界并移进积分，得到 $-\operatorname{Im}G_1(y+i0)=(B-1)\int_0^\infty t^{B-2}H(y+t)dt$。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

设紧实区间 $J$ 不交任一节点。选 $\epsilon>0$ 小于 $J$ 到节点距离的一半，$0<t<\epsilon$ 时所有 $P(y+t)$ 对 $y\in J$ 一致有界，故该段二重积分由 $t^{B-2}$ 控制。充分大的 $t$ 段由 $t^{-2}$ 一致控制；剩余 $\epsilon\le t\le T$ 时 $t^{B-2}$ 有界，而对于每个 $y\in J$，$\int_\epsilon^T P(y+t)dt$ 由 $P$ 在共同紧区间的积分统一控制（所有 $\beta_i<1$）。由支配收敛，Poisson 核关于 $y$ 的积分极限等于 $(B-1)/\pi$ 乘上述边界积分之区间积分。又 Dirichlet 均值无原子，上一章反演使这一极限为 $J$ 内概率。故每个节点间的 Borel 测度均由密度

$$
f_\mu(y)=\frac{B-1}{\pi}\int_y^{x_r}(v-y)^{B-2}H(v)dv
$$

给出（利用 $H(v)=0$ 在 $v>x_r$），并且节点无原子、支撑外质量零。若 $\beta_i\ge1$，$|v-x_i|^{-\beta_i}$ 一般不可积，所以支配收敛的论证失效，即使最终概率仍有良好密度，也需要保留复正则化或另作分析。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

记 $x=y-a,D=b-a$。将 $v=y+(D-x)u$ 代入密度积分，因尾形状为 $\beta$，得到

$$
f_\mu(y)=\frac{(B-1)\sin(\pi\beta)}\pi (D-x)^{\alpha-1}x^{-\alpha}
\int_0^1u^{B-2}(1-u)^{-\beta}(1+ku)^{-\alpha}du,
\qquad k=(D-x)/x.
$$

其中两个 Beta 形状为 $B-1$ 和 $1-\beta$，和为 $\alpha$。由第62章的 Dirichlet 总形状负幂乘积恒等式，用节点 $1+k,1$，得此积分为 $\mathrm B(B-1,1-\beta)(1+k)^{-(B-1)}$。可直接由分式换元 $w=(1+k)u/(1+ku)$ 独立核对。反射及递推公式化简归一化常数：

$$
\frac{(B-1)\sin(\pi\beta)}\pi
\frac{\Gamma(B-1)\Gamma(1-\beta)}{\Gamma(\alpha)}
=\frac{\Gamma(B)}{\Gamma(\alpha)\Gamma(\beta)}.
$$

再用 $1+k=D/x$，原幂因子合并为 $D^{1-B}x^{\beta-1}(D-x)^{\alpha-1}$。故密度恰为 $(y-a)^{\beta-1}(b-y)^{\alpha-1}/[(b-a)^{B-1}\mathrm B(\alpha,\beta)]$，即 Beta$(\beta,\alpha)$ 经线性变换的密度。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

总形状 $k\ge2$ 时令 $J_\ell(y)=\int_y^{x_r}(v-y)^\ell H(v)dv$，$\ell\ge0$ 为整数。$H$ 绝对可积，各 $J_\ell$ 连续：把积分核扩展为 $(v-y)^\ell\mathbf1_{v>y}$ 后，关于 $y$ 的逐点收敛（至多单点例外）可由紧区间上常数倍 $|H|$ 支配。对 $\ell\ge1$，由 Fubini

$$
J_\ell(y)=\ell\int_y^{x_r}J_{\ell-1}(s)ds
$$

（内积分 $\int_y^v (v-s)^{\ell-1}ds=(v-y)^\ell/\ell$），因为紧区间内有统一可积主控，故成立。由连续性，求导得 $J_\ell'(y)=-\ell J_{\ell-1}(y)$。重复到 $J_0$，即 $(k-2)$ 阶导数连续；在非节点处 $H$ 连续，$J_0'(y)=-H(y)$。密度为 $(k-1)J_{k-2}/\pi$，故非节点的 $(k-1)$ 阶导数为 $(-1)^{k-1}(k-1)!H(y)/\pi$。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

总形状 $B=2$，所以 $f_\mu'(y)=-H(y)/\pi$ 在非节点成立。两区间 $(0,1),(1,2)$ 的尾形状分别为 $4/3,2/3$，正弦分别为 $-\sqrt3/2,\sqrt3/2$。故

$$
f_\mu'(y)=\begin{cases}
\frac{\sqrt3}{2\pi}|y(y-1)(y-2)|^{-2/3},&0<y<1,\\
-\frac{\sqrt3}{2\pi}|y(y-1)(y-2)|^{-2/3},&1<y<2.
\end{cases}
$$

密度连续，先严格增加后严格减少，唯一峰值在一。设 $y=1\pm s$，则 $|y(y-2)|^{-2/3}=|1-s^2|^{-2/3}\to1$。积分可积奇性 $s^{-2/3}$ 得

$$
f_\mu(1)-f_\mu(1\pm h)\sim\frac{\sqrt3}{2\pi}\int_0^h s^{-2/3}ds
=\frac{3\sqrt3}{2\pi}h^{1/3}.
$$

由第62章矩公式，平均权重均为 $1/3$、总形状二，故均值一，方差 $\sum_i (x_i-1)^2/(3(B+1))=(1+0+1)/9=2/9$。中点尖峰不产生原子。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

记 $d=b-a>0$。仅有一个剩余不同节点时 $U=d$ 恒定，$T=M-a=dS$，$S\sim\operatorname{Beta}(B,A)$。因此

$$
f_M(a+t)=\frac{t^{B-1}(d-t)^{A-1}}{\mathrm B(B,A)d^{A+B-1}},\qquad 0<t<d.
$$

当 $t\downarrow0$，$(d-t)^{A-1}\sim d^{A-1}$，常数为 $d^{-B}/\mathrm B(B,A)$。令 $s=b-M=d-t$；右端式为 $f_M(b-s)\sim d^{-A}s^{A-1}/\mathrm B(A,B)$，与最大端点公式一致。两端均无原子，密度由 Beta 变量的缩放给出，积分为一。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

左端 $A=2,B=2$，距离为 $2,5$，有

$$
C_0=2^{-1/2}5^{-3/2}=\frac1{5\sqrt{10}},
\qquad \mathrm B(2,2)=\frac16.
$$

所以 $f_M(t)\sim6t/(5\sqrt{10})$，$\mathbb P(M\le t)\sim3t^2/(5\sqrt{10})$。右端 $A_+=3/2,B_+=5/2$，其余距离 $5,3$。由 Gamma 函数 $\mathrm B(5/2,3/2)=\pi/16$，乘积常数为 $5^{-2}3^{-1/2}=1/(25\sqrt3)$，故

$$
f_M(5-t)\sim\frac{16}{25\pi\sqrt3}t^{3/2}.
$$

两端密度均趋零，但幂次数不同。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

用独立同尺度 Gamma 变量 $G_j$ 表示各权重。若若干节点全等于 $a$，则均值分子中对应贡献为 $a\sum_{j:x_j=a}G_j$。该和独立于其余 Gamma 变量，且由 Gamma 卷积律服从形状为 $A=\sum_{j:x_j=a}\alpha_j$ 的同尺度 Gamma 分布。分母也只通过此和依赖这些分量。因此均值与合并后的 Dirichlet 均值同分布，改变这组参数的内部拆分、只保持总形状不变，不影响整个均值分布，更不影响密度端点。其余相同节点同理。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

有 $A=1,B=3,d_1=1,d_2=3$，$C_0=1^{-2}3^{-1}=1/3$，而 $\mathrm B(3,1)=1/3$。当 $0<t<1$，$U\ge1>t$，且 $(1-t/U)^{A-1}=1$，故

$$
f_M(t)=\frac{t^2}{1/3}\frac13=t^2.
$$

端点没有原子，积分得到 $\mathbb P(M\le t)=t^3/3$。于第一段内没有被省略的后续项，渐近式本身即精确表达式。该式不能推广过节点 $1$，因为之后条件密度中的事件 $U>t$ 不再恒成立。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

形状不变，故 $A,B$ 不变；新距离 $d'_j=rd_j$，从而

$$
C'_0=\prod_j(rd_j)^{-\alpha_j}=r^{-B}C_0.
$$

Beta 常数保持，故密度首项常数乘以 $r^{-B}$。第一相对修正系数为 $\frac{1-A}{B}\sum_j\alpha_j/d_j$，在新距离下乘以 $r^{-1}$。亦可直接从 $M'=rM+s$ 得 $f_{M'}(rx_0+s+t)=r^{-1}f_M(x_0+t/r)$，同样得到两个比例。若 $r<0$，原最大端点变为新最小端点，距离按 $|r|$ 缩放，并交换参与渐近的端点形状。因此不能直接在左端的公式里代入负的 $r$。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

有 $A=1/2,B=2$，且

$$
P(z)=\frac1{(1-z)(2-z)}
=\frac12+\frac34z+\frac78z^2+O(z^3).
$$

逐项转换给

$$
h_0=\frac12,\quad h_1=\frac{1/2}{2}\frac34=\frac3{16},\quad
h_2=\frac{(1/2)(3/2)}{2\cdot3}\frac78=\frac7{64}.
$$

再乘 $t^{B-1}/\mathrm B(B,A)=3t/4$，得到

$$
f_M(t)=\frac38t+\frac9{64}t^2+\frac{21}{256}t^3+O(t^4).
$$

该展开由收敛级数给出，不只是形式求导。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

当 $A=3$ 时，$(1-t/U)^{A-1}=(1-t/U)^2$ 本身是二次多项式。故

$$
H(t)=\mathbb E U^{-B}-2t\mathbb E U^{-B-1}
+t^2\mathbb E U^{-B-2}.
$$

二次项系数严格正，因为 $U$ 在正的有界区间上取值。零点邻域内该展开精确，第一段内也成立。推导只使用最小节点的 Beta 条件密度和剩余节点之间的独立分裂，所有其余形状仅需正值，是否为整数不影响多项式截断。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

令 $Q(q)=q^2+a_1q+a_0$。Hankel 系统为

$$
2a_0+\frac32a_1=-\frac54,\qquad
\frac32a_0+\frac54a_1=-\frac98.
$$

矩阵行列式 $5/2-9/4=1/4>0$，解为 $a_0=1/2,a_1=-3/2$，故 $Q=(q-1)(q-1/2)$，恢复距离 $1,2$。设权重 $w_j=\alpha_jq_j$，前两矩给 $w_1+w_2=2$，$w_1+\tfrac12w_2=3/2$，故 $w_1=w_2=1$，形状分别为 $1,2$。高阶两矩直接核对为 $1+1/4=5/4$、$1+1/8=9/8$，与输入一致。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

已证明 $P$ 在 $|z|<d_1$ 内解析，而沿实轴 $z\uparrow d_1$ 时，因 $\alpha_1>0$ 且其余因子趋于有限正数，$P(z)\to+\infty$。故其 Taylor 级数半径恰为 $d_1$（只一个节点也同样）。因 $A$ 非正整数，Gamma 函数表达式给

$$
\frac{(1-A)_k}{(B)_k}
=\frac{\Gamma(B)}{\Gamma(1-A)}\frac{\Gamma(k+1-A)}{\Gamma(k+B)}
\sim\frac{\Gamma(B)}{\Gamma(1-A)}k^{1-A-B}.
$$

常数非零，故此转换因子的绝对值的 $k$ 次方根趋于一。由于 $h_k$ 等于 $p_k$ 乘以这个因子，Cauchy–Hadamard 公式给 $H$ 和 $P$ 完全相同的收敛半径。若 $A$ 为正整数，转换因子截断，$H$ 为多项式，半径无穷。这也是关键假设的另一体现。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

若仅剩一个不同节点，记距离 $d>0$、形状 $B$。已知 $A=1$，在 $0<t<d$ 上

$$
f_M(t+x_0)=Bd^{-B}t^{B-1},
$$

因为 $\mathrm B(B,1)=1/B$。从局部对数斜率恢复 $B$，并读出首项系数 $C=Bd^{-B}>0$，则 $d=(B/C)^{1/B}$ 唯一。因此在指定仅余一个节点的参数类里仍有可识别性。反例比较了未知节点个数的两组不同参数，一组有两个节点，另一组有一个节点；它不满足此题对两种候选模型都要求一个剩余节点的条件，故不存在矛盾。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

对 $1\le k\le n$，令共同分母 $D=(q;q)_k(q;q)_{n+1-k}$。第一种右侧的分子为

$$
(q;q)_n[(1-q^{n+1-k})+q^{n+1-k}(1-q^k)]
=(q;q)_n(1-q^{n+1})=(q;q)_{n+1}.
$$

第二种右侧的分子为

$$
(q;q)_n[q^k(1-q^{n+1-k})+(1-q^k)]
=(q;q)_{n+1}.
$$

故两递推式均成立。对于 $k=0$，仅零阶系数为一的相应项不为零；对于 $k=n+1$，仅最高阶系数为一的相应项不为零，且该项的权重是 $q^0=1$ 或一。故按零外延约定，边界也成立。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

直接展开，

$$
(z;q)_3=(1-z)(1-zq)(1-zq^2)
=1-(1+q+q^2)z+(q+q^2+q^3)z^2-q^3z^3.
$$

由定义，

$$
{3\brack0}_q={3\brack3}_q=1,\qquad
{3\brack1}_q={3\brack2}_q=1+q+q^2,
$$

而 $q^{k(k-1)/2}$ 在 $k=0,1,2,3$ 时分别为 $1,1,q,q^3$，与直接展开一致。令 $q\uparrow1$，所得 $1-3z+3z^2-z^3=(1-z)^3$，是普通二项式公式。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

取 $a=q^{-m}$，则 $(q^{-m};q)_n$ 在 $n\ge m+1$ 时含因子 $1-q^{-m}q^m=0$，而第 $m$ 项不为零。由无限 $q$-二项式定理，

$$
\sum_{n=0}^m\frac{(q^{-m};q)_n}{(q;q)_n}z^n
=\frac{(zq^{-m};q)_\infty}{(z;q)_\infty}
=\prod_{j=1}^m(1-zq^{-j}).
$$

在单位圆盘内分母不为零，后一个等式直接消去共同无限尾积。两边均为多项式，因此等式延伸至任意复 $z$。右侧最高次系数 $(-1)^m q^{-m(m+1)/2}$。左侧对应系数为

$$
\frac{\prod_{j=1}^m(1-q^{-j})}{(q;q)_m}
=\frac{(-1)^m q^{-m(m+1)/2}\prod_{j=1}^m(1-q^j)}{(q;q)_m},
$$

恰为同一值。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

令 $E(z)=\sum_{n\ge0}e_nz^n$，由无限乘积 $E(0)=1$，且 $E(z)=(1-z)E(qz)$。比较 $z^n$ 的系数（$n\ge1$）得 $e_n=q^ne_n-q^{n-1}e_{n-1}$，即

$$
e_n=-\frac{q^{n-1}}{1-q^n}e_{n-1}.
$$

从 $e_0=1$ 归纳得 $e_n=(-1)^nq^{n(n-1)/2}/(q;q)_n$。任意固定 $z$ 的级数项绝对值比为 $|z|q^n/(1-q^{n+1})\to0$，故绝对收敛；在任意 $|z|\le R$ 上这一比值趋零一致，所以局部一致收敛，定义整函数，与乘积的 Taylor 展开相符。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

设 $N$ 具有给定权重，令 $G(s)=\mathbb Es^N$。由 Euler 第一个级数，

$$
G(s)=\prod_{j\ge0}\frac{1-zq^j}{1-zs q^j}.
$$

对于 $s$ 在一附近，分母远离零且各对数导数按 $q^j$ 或更快衰减，可以逐项微分。记 $\ell(s)=\log G(s)$，则

$$
\ell'(1)=\sum_{j\ge0}\frac{zq^j}{1-zq^j},\qquad
\ell''(1)=\sum_{j\ge0}\frac{z^2q^{2j}}{(1-zq^j)^2}.
$$

因 $G(1)=1$，$\mathbb EN=G'(1)=\ell'(1)$，且 $\operatorname{Var}(N)=G''(1)+G'(1)-G'(1)^2=\ell''(1)+\ell'(1)$。最后合并每项得

$$
\operatorname{Var}(N)=\sum_{j\ge0}\frac{zq^j}{(1-zq^j)^2}.
$$

在固定 $z<1$ 下两级数均收敛，故均值方差有限。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

乘积移位公式给 $\Gamma_q(x+1)=(1-q^x)/(1-q)\,\Gamma_q(x)$，定义在 $x=1$ 的值是一。因此逐次递推 $\Gamma_q(n)=\prod_{j=1}^{n-1}[j]_q$。对数取实值，

$$
\log\Gamma_q(x)=(1-x)\log(1-q)+\log(q;q)_\infty-\sum_{j\ge0}\log(1-q^{x+j}).
$$

令 $a=q^{x+j}$，第一导数中每个负对数项的贡献为 $(\log q)a/(1-a)$，再次求导为 $(\log q)^2a/(1-a)^2$。若 $x\in[\varepsilon,R]$，有 $0<a\le q^\varepsilon q^j$ 且 $1-a\ge1-q^\varepsilon>0$，故原项及导数均被常数倍 $q^j$ 控制。在该紧区间一致收敛并合法微分，得到

$$
(\log\Gamma_q)''(x)=(\log q)^2\sum_{j\ge0}\frac{q^{x+j}}{(1-q^{x+j})^2}>0.
$$

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

设 $g=\log F$。由凸性，$g(n+x)\le(1-x)g(n)+xg(n+1)$；又由割线斜率的单调性，

$$
g(n+x)-g(n)\ge x[g(n)-g(n-1)].
$$

递推将后两个差写成 $\log[n]_q$ 和 $\log[n-1]_q$，故指数化后

$$
[n-1]_q^x F(n)\le F(n+x)\le[n]_q^x F(n).
$$

而 $F(n+x)=F(x)\prod_{j=0}^{n-1}[x+j]_q$ 与 $F(n)=\prod_{j=1}^{n-1}[j]_q$，正好给正文两端 $L_{n,q},U_{n,q}$。若两个函数 $F,G$ 都满足条件，则 $L_{n,q}/U_{n,q}\le F(x)/G(x)\le U_{n,q}/L_{n,q}$。固定 $q$、$n\to\infty$，比值 $U_{n,q}/L_{n,q}=([n]_q/[n-1]_q)^x\to1$，所以 $F(x)=G(x)$；递推推广至所有正实数。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

固定 $n,x$，令 $q\uparrow1$，有限乘积中的 $[s]_q\to s$。于是 $\liminf_q\Gamma_q(x)\ge L_n(x)$、$\limsup_q\Gamma_q(x)\le U_n(x)$。普通 $\Gamma(x)$ 也位于该区间，而 $U_n/L_n=(n/(n-1))^x\to1$，故任意 $0<x\le1$ 的逐点极限为 $\Gamma(x)$。递推有限次推广至所有 $x>0$。

为得紧区间上一致收敛，设 $[a,b]\Subset(0,\infty)$，取 $0<c<a<b<d$。对凸函数 $g_q=\log\Gamma_q$，其 $[a,b]$ 内任意割线斜率夹在 $(g_q(a)-g_q(c))/(a-c)$ 与 $(g_q(d)-g_q(b))/(d-b)$ 之间。由于端点函数值逐点收敛，割线斜率在 $q$ 足够接近一时一致有界，因此 $g_q$ 在 $[a,b]$ 上一致 Lipschitz。对 $[a,b]$ 用有限网及逐点收敛得 $g_q\to\log\Gamma$ 一致；指数函数在这些统一有界的值域上 Lipschitz，故 $\Gamma_q\to\Gamma$ 也一致。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

当 $y=1$，乘积阶数为零，故

$$
B_q(x,1)=(1-q)\sum_{k\ge0}q^{kx}=\frac{1-q}{1-q^x}=\frac1{[x]_q}.
$$

当 $y=2$，$(qt;q)_1=1-qt$，直接求和得

$$
\begin{aligned}
B_q(x,2)&=(1-q)\sum_{k\ge0}q^{kx}(1-q^{k+1})\\
&=(1-q)\left(\frac1{1-q^x}-\frac q{1-q^{x+1}}\right)
=\frac{(1-q)^2}{(1-q^x)(1-q^{x+1})}
=\frac1{[x]_q[x+1]_q}.
\end{aligned}
$$

Gamma 比值给 $\Gamma_q(1)=1,\Gamma_q(2)=[1]_q=1$，而 $\Gamma_q(x+1)=[x]_q\Gamma_q(x)$、$\Gamma_q(x+2)=[x+1]_q[x]_q\Gamma_q(x)$，核对完全一致。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

由 Gamma 比值及递推，

$$
B_q(x+1,y)=\frac{\Gamma_q(x+1)\Gamma_q(y)}{\Gamma_q(x+y+1)}
=\frac{[x]_q}{[x+y]_q}B_q(x,y).
$$

同理 $B_q(x,y+1)=[y]_qB_q(x,y)/[x+y]_q$。当 $q\uparrow1$，$[s]_q\to s$，且 $B_q(x,y)$ 的 Gamma 比值收敛于 $B(x,y)$，故得到

$$
B(x+1,y)=\frac{x}{x+y}B(x,y),\qquad
B(x,y+1)=\frac{y}{x+y}B(x,y).
$$

这与经典 Beta 积分递推一致。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

写 $F(z)=\sum_{n\in\mathbb Z}c_nz^n$，则 $F(qz)=\sum_nq^nc_nz^n$，$-z^{-1}F(z)=-\sum_nc_{n+1}z^n$。比较得 $c_{n+1}=-q^nc_n$，正向归纳可得 $c_n=c_0(-1)^n q^{n(n-1)/2}$ 当 $n\ge0$；当 $n<0$，反向递推 $c_n=-q^{-n}c_{n+1}$ 给同一公式。

在任意 $0<r\le |z|\le R<\infty$ 内，正指标项的绝对值至多 $|c_0|q^{n(n-1)/2}R^n$，其比值 $q^nR\to0$。负指标写 $n=-m$、$m\ge1$，绝对值至多 $|c_0|q^{m(m+1)/2}r^{-m}$，比值 $q^{m+1}/r\to0$。两正项级数收敛，故 Laurent 级数在紧环带一致绝对收敛。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

若分拆的 Ferrers 图中最大左上方阵边长为 $n$，则前 $n$ 行至少有 $n$ 个格子，第 $n+1$ 行至多有 $n$ 个格子。移除 $n\times n$ 方阵，右侧各行剩余格数构成最多 $n$ 行的分拆，下方构成最大部分至多 $n$ 的分拆。反之将任意这样两分拆分别放在方阵右侧、下方，合并后各行仍非增，且第 $n+1$ 行不会超过 $n$，因此恰有 Durfee 边长 $n$。这给一一对应。

最大部分不超过 $n$ 的分拆生成函数为 $\prod_{j=1}^n(1-q^j)^{-1}$（每种部分的出现次数独立取非负整数）。最多 $n$ 行的分拆由图形转置与前者一一对应且保持方格总数。因此两部分权重生成函数相乘，再乘方阵的 $q^{n^2}$，得到 $q^{n^2}/(q;q)_n^2$。对全部 $n\ge0$ 求和即为所有整数分拆的生成函数，含 $n=0$ 的空图。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

把三重积基数替换为 $q^2$、变量替换为 $-qe^{2iz}$，右侧每项为

$$
(-1)^n(q^2)^{n(n-1)/2}(-qe^{2iz})^n=q^{n^2}e^{2inz},
$$

故右侧就是 $\theta_3(z;q)$。左侧三个积为 $(q^2;q^2)_\infty$、$(-qe^{2iz};q^2)_\infty$、$(-qe^{-2iz};q^2)_\infty$。配对后者的每个共轭形式因子（对复 $z$ 是代数恒等式而非字面共轭），得

$$
\theta_3(z;q)=\prod_{n\ge1}(1-q^{2n})
(1+2q^{2n-1}\cos2z+q^{4n-2}).
$$

令 $z=\pi/2$，级数中 $e^{2inz}=(-1)^n$，而乘积内 $\cos2z=-1$，故

$$
\theta_4(0;q)=\theta_3(\pi/2;q)
=\prod_{n\ge1}(1-q^{2n})(1-q^{2n-1})^2.
$$

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

令 $S=\sum_{n\in\mathbb Z}(-1)^nq^{(n+1/2)^2}e^{i(2n+1)z}$。将项 $n\ge0$ 与项 $-n-1$ 配对，后者符号为 $-(-1)^n$，$q$ 幂相同，而指数角度相反。两项和为

$$
2i(-1)^nq^{(n+1/2)^2}\sin((2n+1)z).
$$

故双边和等于 $i\theta_1(z;q)$，绝对收敛使配对合法。另一方面

$$
S=q^{1/4}e^{iz}\sum_{n\in\mathbb Z}(-1)^n(q^2)^{n(n-1)/2}(q^2e^{2iz})^n.
$$

三重积给 $S=q^{1/4}e^{iz}(q^2;q^2)_\infty(q^2e^{2iz};q^2)_\infty(e^{-2iz};q^2)_\infty$。将最后一个积的首因子 $1-e^{-2iz}$ 提出并用 $e^{iz}(1-e^{-2iz})=2i\sin z$，整理并除以 $i$ 得正文乘积。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

写 $q=e^{i\pi\tau}$，$\operatorname{Im}\tau>0$。正实因子 $1-q^{2n}$ 不为零。$\sin z=0$ 给 $z=k\pi$。另一类因子为 $1-q^{2n}e^{2iz}$ 和 $1-q^{2n}e^{-2iz}$，分别求零点，得 $z=k\pi-n\pi\tau$ 与 $z=k\pi+n\pi\tau$。除这些点之外，尾部因子偏离一的绝对值之和在紧集上有限，全部非零因子积非零，因此没有其他零点。由于 $\operatorname{Im}\tau>0$，不同的虚向指标不能重合，所以每点恰有一个零因子；其导数非零，故均为单零点。

将乘积除以 $z$ 再令 $z\to0$，$\sin z/z\to1$，其余因子由局部一致收敛直接取值：

$$
\theta_1'(0;q)=2q^{1/4}\prod_{n=1}^\infty
(1-q^{2n})(1-q^{2n})^2
=2q^{1/4}(q^2;q^2)_\infty^3.
$$

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

令 $G_t(y)=t^{-1/2}e^{-\pi y^2/t}$。其 Fourier 变换为 $e^{-\pi t\xi^2}$。周期化 $H(y)=\sum_{k\in\mathbb Z}G_t(y-k)$；在 $[0,1]$ 上尾项由 Gaussian 二次衰减控制，故一致绝对收敛，可逐项积分。对整数 $n$，

$$
\begin{aligned}
\int_0^1 H(y)e^{-2\pi i n y}dy
&=\sum_k\int_0^1G_t(y-k)e^{-2\pi i n y}dy\\
&=\sum_k\int_{-k}^{1-k}G_t(u)e^{-2\pi i n u}du\\
&=\int_{\mathbb R}G_t(u)e^{-2\pi i n u}du
=e^{-\pi t n^2}.
\end{aligned}
$$

第二式利用 $e^{-2\pi i nk}=1$，第三式因平移区间不交地覆盖实轴（端点零测）。所得系数绝对可和，故相应 Fourier 级数一致收敛至连续周期函数；因它与 $H$ 有同一组 Fourier 系数，连续函数的唯一性给相等。这就是正文 Poisson 公式。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

取 $y=0$ 时，左侧为 $T_3(t)$、右侧 $t^{-1/2}T_3(1/t)$，故第一式成立。取 $y=1/2$，左侧相位 $e^{\pi i n}=(-1)^n$，为 $T_4(t)$；右侧为 $t^{-1/2}\sum_ke^{-\pi(k-1/2)^2/t}=t^{-1/2}T_2(1/t)$。将这式中 $t$ 与 $1/t$ 交换并整理，即 $T_2(t)=t^{-1/2}T_4(1/t)$。特别 $t=1$ 是倒数变换不动参数，后一式立刻给 $T_2(1)=T_4(1)$。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

由倒数变换，

$$
T_2(t)=t^{-1/2}\left[1-2e^{-\pi/t}
+2\sum_{n\ge2}(-1)^n e^{-\pi n^2/t}\right].
$$

利用 $n^2\ge4+(n-2)$ 对 $n\ge2$，余项模至多 $2e^{-4\pi/t}/(1-e^{-\pi/t})=O(e^{-4\pi/t})$。所以正文 $T_2$ 的首两项成立。

同样 $T_4(t)=t^{-1/2}T_2(1/t)=2t^{-1/2}\sum_{n\ge0}e^{-\pi(n+1/2)^2/t}$，把 $n=0,1$ 的项提出得

$$
T_4(t)=2t^{-1/2}e^{-\pi/(4t)}
[1+e^{-2\pi/t}+O(e^{-6\pi/t})].
$$

核对余项时 $(n+1/2)^2-1/4=n(n+1)$，当 $n\ge2$ 至少为 $6+(n-2)$，故归一化余项的和至多 $e^{-6\pi/t}/(1-e^{-\pi/t})$。因此两者具有不同的小参数主行为。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

设 $q=e^{-\pi t}$。将三个乘积相乘得

$$
T_2T_3T_4=
2q^{1/4}\prod_{n\ge1}(1-q^{2n})^3
\left[\prod_{n\ge1}(1+q^{2n})(1-q^{4n-2})\right]^2.
$$

而

$$
\prod_{n\ge1}(1+q^{2n})=\frac{\prod_{n\ge1}(1-q^{4n})}{\prod_{n\ge1}(1-q^{2n})},\qquad
\prod_{n\ge1}(1-q^{4n-2})=\frac{\prod_{n\ge1}(1-q^{2n})}{\prod_{n\ge1}(1-q^{4n})},
$$

所以括号为一，得到 $T_2T_3T_4=2q^{1/4}\prod_n(1-q^{2n})^3=2\eta(t)^3$。再利用三个 theta 常数的倒数变换，右侧整体变换因子为 $t^{-3/2}$，其中 $T_2,T_4$ 互换但乘积不变。因此 $\eta(t)^3=t^{-3/2}\eta(1/t)^3$。因 eta 为严格正实值，取正三次根得 $\eta(t)=t^{-1/2}\eta(1/t)$。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

对 $T\to\infty$，有 $\sum_{n\ge1}e^{-2\pi Tn}=e^{-2\pi T}/(1-e^{-2\pi T})=O(e^{-2\pi T})$。由 $\log(1-u)=-u+O(u^2)$ 对充分小的非负 $u$ 一致成立，$\log\prod_n(1-e^{-2\pi Tn})=O(e^{-2\pi T})$，因此该积为 $1+O(e^{-2\pi T})$。于是

$$
\eta(t)=t^{-1/2}\eta(1/t)
=t^{-1/2}e^{-\pi/(12t)}[1+O(e^{-2\pi/t})].
$$

设 $t=\epsilon/(2\pi)$，则 $(e^{-\epsilon};e^{-\epsilon})_\infty=e^{\epsilon/24}\eta(t)$，得到正文的精确表达。取对数，因相对误差指数小，其对数也是同阶，故

$$
\log (e^{-\epsilon};e^{-\epsilon})_\infty
=-\frac{\pi^2}{6\epsilon}+\frac12\log\frac{2\pi}{\epsilon}
+\frac{\epsilon}{24}+O(e^{-4\pi^2/\epsilon}).
$$

这与只保留最主要的 $1/\epsilon$ 指数不同，还保留了对数项和线性修正。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

紧集上 $|q|\le r<1$，所以 $\sum_n\sum_j |q|^{nj}/j\le\sum_n r^n/(1-r^n)\le r/(1-r)^2<\infty$。相应对数级数定义全纯函数，其指数等于 eta 乘积，并因指数不为零而处处非零。在 $\mathbb H$ 中 $-i\tau$ 位于右半平面，用主对数的半倍指数定义 $\sqrt{-i\tau}$，在 $\tau=it$ 时恰为正根 $\sqrt t$。$\eta(-1/\tau)$ 和 $\sqrt{-i\tau}\eta(\tau)$ 都在连通域 $\mathbb H$ 全纯，第79章知它们在正虚轴上相等，该轴在域内有聚点，所以恒等定理成立并得到完整复反演公式。

</div>
<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

展开至乘积的二次项只需前两因子，其余总体为 $1+O(q^3)$：

$$
\begin{aligned}
\Delta
&=q(1-q)^{24}(1-q^2)^{24}(1+O(q^3))\\
&=q(1-24q+276q^2+O(q^3))(1-24q^2+O(q^4))(1+O(q^3))\\
&=q-24q^2+252q^3+O(q^4).
\end{aligned}
$$

无限乘积余项的阶数由 $\sum_{n\ge3}|q|^n=O(|q|^3)$ 及固定指数的对数展开控制。

</div>
<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

因子和 $\sigma_1(1)=1,\sigma_1(2)=3,\sigma_1(3)=4,\sigma_1(4)=7$，故

$$
E_2=1-24q-72q^2-96q^3-168q^4+O(q^5).
$$

$\tau\mapsto\tau+1$ 保持 $q$，因级数绝对收敛且全部为整数幂，直接有 $E_2(\tau+1)=E_2(\tau)$。

</div>
<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

令 $s=-1/\tau$。反演两次给

$$
\begin{aligned}
E_2(\tau)&=s^2 E_2(s)+6s/(\pi i)\\
&=\tau^{-2}(\tau^2 E_2(\tau)+6\tau/(\pi i))-6/(\pi i\tau)
=E_2(\tau),
\end{aligned}
$$

修正项的确相消。取 $\tau=i$，得 $E_2(i)=-E_2(i)+6/\pi$，即 $E_2(i)=3/\pi$。代入 $q=e^{-2\pi}$ 得

$$
\sum_{m=1}^\infty \sigma_1(m)e^{-2\pi m}=\frac{1-3/\pi}{24}.
$$

</div>
<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

已在正文验证生成元 $S,T$ 的齐次权二律。因 $S,T$ 生成 $SL_2(\mathbb Z)$，且 $j(\gamma,\tau)=c\tau+d$ 满足 $j(\gamma_1\gamma_2,\tau)=j(\gamma_1,\gamma_2\tau)j(\gamma_2,\tau)$，故组合、逆元均满足同一权二律。另一方面 $y=(\tau-\bar\tau)/(2i)$，故

$$
\partial_{\bar\tau} E_2^*(\tau)
=-\frac3\pi\partial_{\bar\tau}y^{-1}
=\frac{3i}{2\pi y^2}\ne0.
$$

$E_2$ 是全纯的因子和级数，故非零共轭导数完全来自非全纯修正。这不妨碍 $E_2^*$ 服从齐次变换，却阻止其成为通常全纯模形式。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

对固定 $\tau=x+iy$，映射 $(m,n)\mapsto(mx+n,my)$ 的行列式模为 $y>0$；其最小奇异值是关于 $\tau$ 的正连续函数。在紧集 $K\subset\mathbb H$ 上取得正的下界 $c$。从而 $|m\tau+n|^{-k}\le c^{-k}(m^2+n^2)^{-k/2}$。最大范数为 $j$ 的格点有 $(2j+1)^2-(2j-1)^2=8j$ 个，欧式长度不小于 $j$。总和由 $8c^{-k}\sum_{j\ge1}j^{1-k}$ 控制，对 $k>2$ 有限，故一致绝对收敛。整数矩阵 $\gamma$ 行列式一，把每个非零整数对双射至另一个非零整数对；代入变换表达式后因绝对收敛可合法重排，得 $G_k(\gamma\tau)=(c_\gamma\tau+d_\gamma)^k G_k(\tau)$。

</div>
<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

对 $\operatorname{Im}z>0$，$Q=e^{2\pi iz}$，周期二次倒幂和为 $(2\pi i)^2\sum_{r\ge1}r Q^r$。求两次导数得到左侧 $6\sum_n(z+n)^{-4}$，右侧 $(2\pi i)^4\sum_{r\ge1}r^3Q^r$；两边除6。在二维格点和中，$m=0$ 给 $2\zeta(4)$，正负 $m$ 合并，故

$$
G_4=2\zeta(4)+\frac{2(2\pi)^4}{6}\sum_{\ell\ge1}\sigma_3(\ell)q^\ell.
$$

用 $\zeta(4)=\pi^4/90$ 归一化得 $(2\pi)^4/(6\zeta(4))=240$，所以 $E_4=1+240\sum_\ell\sigma_3(\ell)q^\ell$。

</div>
<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

$i$ 是 $S$ 的固定点，故 $E_6(i)=i^6 E_6(i)=-E_6(i)$，即 $E_6(i)=0$。$\rho$ 满足 $\rho^2+\rho+1=0$，所以 $ST:\tau\mapsto-1/(\tau+1)$ 固定 $\rho$，其权四因子为 $(\rho+1)^4=e^{4\pi i/3}\ne1$，故 $E_4(\rho)=0$。判别式恒等式分别给

$$
E_4(i)^3=1728\Delta(i),\qquad E_6(\rho)^2=-1728\Delta(\rho).
$$

因 $\Delta$ 在上半平面无零点，两个右侧非零，得到 $E_4(i)\ne0,E_6(\rho)\ne0$。

</div>
<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

$\sigma_3(2)=9,\sigma_5(2)=33$，故 $E_4=1+240q+2160q^2+O(q^3)$、$E_6=1-504q-16632q^2+O(q^3)$。其差幂的二次系数为

$$
(3\cdot2160+3\cdot240^2)-(2(-16632)+504^2)
=179280-220752=-41472.
$$

而 $\Delta=q-24q^2+O(q^3)$，$1728(-24)=-41472$，恰好一致。

</div>
<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

分子 $E_4^3=1+720q+O(q^2)$，而 $\Delta=q(1-24q+O(q^2))$，故

$$
j(\tau)=q^{-1}(1+720q+O(q^2))(1+24q+O(q^2))
=q^{-1}+744+O(q).
$$

如果两个模不变量在 $\mathbb H$ 全纯且在无穷端仅有相同简单极点主项，则相减后该极点消失，差在 $q=0$ 全纯并具有某常数值 $C$。再减去 $C$ 得一个在 $\mathbb H$ 全纯且模不变、在基本区域无穷端一致趋零的函数。由第81.3节最大模论证，此函数恒零。因此原差为常数，若再要求相同常数项则两个函数相同。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

对 $\gamma\tau=(a\tau+b)/(c\tau+d)$，由 $ad-bc=1$ 知 $d(\gamma\tau)/d\tau=J^{-2}$。对 $f(\gamma\tau)=J^kf(\tau)$ 两边施加 $D$，得到

$$
J^{-2}(Df)(\gamma\tau)=J^k Df+kJ^k rf.
$$

乘以 $J^2$ 即得要求的导数变换式。再用 $P(\gamma\tau)=J^2(P+12r)$，相减后有 $(\mathcal D_k f)(\gamma\tau)=J^{k+2}\mathcal D_kf(\tau)$。

若 $f$ 尖点，则 $f=\sum_{n\ge1}a_nq^n$。$Df=\sum_{n\ge1}na_nq^n$，而 $Pf$ 同样没有常数项，两项皆为 $O(q)$，因此 $\mathcal D_k f$ 是权 $k+2$ 尖点形式。

</div>
<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

第80章已证明 $\Delta$ 是非零权12尖点形式，因此低权消失无法延伸至 $k=12$。在该权重下 $f^{12}/\Delta^{12}$ 只保证在无穷端有限，不保证趋零。

若 $f$ 是权12尖点形式，则 $f/\Delta$ 在 $\mathbb H$ 全纯并且模不变。由 $f=a_1q+O(q^2),\Delta=q+O(q^2)$，可知 $f/\Delta-a_1=O(q)$。对这个差应用第81.3节的最大模论证，得到 $f/\Delta-a_1\equiv0$，即 $f=a_1\Delta$。

</div>
<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

由分级乘积法则和 $\mathcal D_4Q=-R/3$，

$$
\mathcal D_8(Q^2)=2Q\mathcal D_4 Q=-\frac23 QR.
$$

又 $D\Delta=P\Delta$，立即有 $\mathcal D_{12}(\Delta)=D\Delta-P\Delta=0$。

最后对 $DP=(P^2-Q)/12$ 再作一次微分：

$$
D^2P=\frac{2P DP-DQ}{12}
=\frac{P(P^2-Q)-2(PQ-R)}{72}
=\frac{P^3-3PQ+2R}{72}.
$$

这与按权重每求一次导数升两级一致；最后多项式三项的形式权重均为6。

</div>
<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

当 $n\ge1$，等式 $3DQ=PQ-R$ 的两边第 $n$ 项给出

$$
720n\sigma_3(n)=240\sigma_3(n)-24\sigma_1(n)
-5760\sum_{m=1}^{n-1}\sigma_1(m)\sigma_3(n-m)+504\sigma_5(n).
$$

故

$$
\sum_{m=1}^{n-1}\sigma_1(m)\sigma_3(n-m)
=\frac{(10-30n)\sigma_3(n)+21\sigma_5(n)-\sigma_1(n)}{240}.
$$

取 $n=2$，左侧为 $\sigma_1(1)\sigma_3(1)=1$。右侧使用 $\sigma_3(2)=9,\sigma_5(2)=33,\sigma_1(2)=3$，得到 $(-450+693-3)/240=1$，相符。

</div>
<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

写 $P=1+\sum_{n\ge1}p_nq^n,Q=1+\sum_{n\ge1}q_nq^n,R=1+\sum_{n\ge1}r_nq^n$，其中 $q_n$ 是函数 $Q$ 的第 $n$ 个系数。把三条式子乘去分母并取第 $n$ 项。分离含常数项的乘积后得到

$$
\begin{pmatrix}
12n-2&1&0\\
-1&3n-1&1\\
-1&2&2n-1
\end{pmatrix}
\begin{pmatrix}p_n\\q_n\\r_n\end{pmatrix}
=
\begin{pmatrix}
\sum_{m=1}^{n-1}p_mp_{n-m}\\
\sum_{m=1}^{n-1}p_mq_{n-m}\\
\sum_{m=1}^{n-1}(p_mr_{n-m}-q_mq_{n-m})
\end{pmatrix}.
$$

右侧只含更低阶系数。矩阵行列式为

$$
(12n-2)\big((3n-1)(2n-1)-2\big)+2n-2
=72n^2(n-1).
$$

因此 $n\ge2$ 时唯一可解。$n=1$ 时矩阵秩为二，方程要求 $q_1=-10p_1,r_1=21p_1$，并不确定 $p_1$。选择 $p_1=-24$ 后即给 $q_1=240,r_1=-504$；于是所有更高阶系数唯一。这一自由参数也可由代换 $q\mapsto\lambda q$ 保持微分方程看出。这里的递推唯一性针对给定初项的形式幂级数，不以此另行断言任意形式解的收敛性。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

由 $(Dj)^2=Qj(j-1728)$ 得

$$
Q=\frac{(Dj)^2}{j(j-1728)}.
$$

因为 $Dj=-Q^2R/\Delta$ 且 $\Delta=Q^3/j$，可写 $Dj=-jR/Q$，所以

$$
R=-\frac{QDj}{j}=-\frac{(Dj)^3}{j^2(j-1728)}.
$$

再由 $3DQ=PQ-R$ 得 $P=(3DQ+R)/Q$。在所给区域内 $Q,R,Dj$ 均非零，因此上述分母合法。实际上这样连 $P$ 也可用 $j$ 的前两阶导数表示；不经过临界点时无需额外插入未知模形式。

</div>
<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

由固定点模变换 $S i=i$ 与 $ST\rho=\rho$，分别有 $R(i)=0,Q(\rho)=0$。用判别式及 $\Delta\ne0$，得到 $Q(i)\ne0,R(\rho)\ne0$。

令 $u=2\pi i(\tau-i)$。因 $DR(i)=-Q(i)^2/2$，

$$
R=-\frac{Q(i)^2}{2}u+O(u^2),\qquad
\Delta=\frac{Q(i)^3}{1728}+O(u).
$$

所以 $j-1728=R^2/\Delta=432Q(i)u^2+O(u^3)$。

换成 $u=2\pi i(\tau-\rho)$，由于 $DQ(\rho)=-R(\rho)/3$，

$$
Q=-\frac{R(\rho)}3u+O(u^2),\qquad
\Delta=-\frac{R(\rho)^2}{1728}+O(u).
$$

故 $j=Q^3/\Delta=64R(\rho)u^3+O(u^4)$。两个首系数非零。另外 $Dj=0$ 必有 $Q^2R=0$，由于 $\Delta\ne0$，分别推出 $j=0$ 或 $j-1728=0$。反向亦成立。这里的有限临界点均位于上半平面，不涉及 $q=0$ 的极点。

</div>
<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

设 $L_f=f''/f'$，导数与复合在相应局部开集均有定义且相关一阶导数非零。链式法则给

$$
L_{g\circ h}=(L_g\circ h)h'+L_h.
$$

求导得 $(L_{g\circ h})'=(L_g'\circ h)(h')^2+(L_g\circ h)h''+L_h'$；减去一半平方，交叉项 $(L_g\circ h)h'L_h=(L_g\circ h)h''$ 相消，于是

$$
\{g\circ h,z\}=\{g,h(z)\}(h')^2+\{h,z\}.
$$

对局部函数 $f=z^\alpha$，有 $f'\ne0$，且 $f''/f'=(\alpha-1)/z$。因此

$$
\{z^\alpha,z\}=-\frac{\alpha-1}{z^2}-\frac{(\alpha-1)^2}{2z^2}=\frac{1-\alpha^2}{2z^2}.
$$

取 $\alpha=1/3$ 得 $4/(9z^2)$；取 $\alpha=1/2$ 得 $3/(8z^2)$。将变量平移至 $1728$ 可得该点的对应二阶极点系数，与方程中的值一致。

</div>
<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

代入 $L=P/6-2A/3-B/2$ 的导数，

$$
DL=\frac{P^2-Q}{72}-\frac{PA}{9}-\frac{2A^2}{9}
+\frac{AB}{3}-\frac{PB}{12}+\frac{AB}{3}-\frac{B^2}{4}.
$$

另一方面

$$
\frac{L^2}{2}=\frac{P^2}{72}+\frac{2A^2}{9}+\frac{B^2}{8}
-\frac{PA}{9}-\frac{PB}{12}+\frac{AB}{3}.
$$

两式相减，所有含 $P$ 的项消失。用 $AB=Q$ 合并得到 $\mathscr S_D(j)=23Q/72-4A^2/9-3B^2/8$。也就是

$$
-\frac{\mathscr S_D(j)}{(Dj)^2}
=\frac4{9j^2}+\frac3{8(j-1728)^2}-\frac{23}{72j(j-1728)}.
$$

在分母 $72j^2(j-1728)^2$ 下，分子

$$
32(j-1728)^2+27j^2-23j(j-1728)
=36(j^2-1968j+2654208).
$$

约去36即为所求方程。

</div>
<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

取避开 $0,1728$ 的连通局部开域。对线性方程的两个线性无关解，Wronskian $W=u_1'u_2-u_1u_2'$ 满足 $W'=u_1''u_2-u_1u_2''=0$。若 $W=0$，则在 $u_2\ne0$ 的开集上 $(u_1/u_2)'=0$，由解析延拓得到线性相关，故 $W\ne0$。

令 $h=u_1/u_2$，则 $h'=W/u_2^2$，$L_h=-2u_2'/u_2$，因而

$$
\{h,z\}=L_h'-\frac12L_h^2=-2\frac{u_2''}{u_2}=K(z).
$$

反向，给定满足条件的 $h$，在充分小的单连通邻域选择 $h'$ 的非零全纯平方根，令 $u_2=(h')^{-1/2},u_1=hu_2$。对 $u_2$ 两次求导有

$$
\frac{u_2''}{u_2}=-\frac12 L_h'+\frac14L_h^2=-\frac{K}{2}.
$$

又 $u_1''+(K/2)u_1=h''u_2+2h'u_2'=0$。这两解的 Wronskian 是 $W=h'u_2^2=1$，所以线性无关。至此给出了局部 Schwarzian 方程与二阶线性微分方程解商之间的双向关系，而不需全局选定平方根。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

若 $g\in M_{k-12}$，则 $\Delta g$ 在 $\mathbb H$ 全纯、按权 $k$ 变换，且 $\Delta=q+O(q^2)$ 保证尖点常数项为零，因此 $\Delta g\in S_k$。反向，若 $f\in S_k$，则除以 $\Delta$（它在上半平面无零点）后仍全纯，变换权变为 $k-12$。在 $q=0$，$f=a_1q+O(q^2),\Delta=q+O(q^2)$，故 $f/\Delta$ 全纯。于是 $f/\Delta\in M_{k-12}$，得到等式 $S_k=\Delta M_{k-12}$。

若 $k<0$ 且 $f\in M_k$，权零函数 $H=f^{12}\Delta^{-k}$ 在上半平面全纯，并在尖点以正阶趋零。第81.3节的基本区域最大模原理推出 $H=0$，因此 $f=0$。对 $k<12$，$M_{k-12}=0$，故由降权式 $S_k=0$，包括权零及负权。这些证明只使用全纯尖点条件，不能直接推广到允许尖点极点的情形。

</div>
<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

$S_2=0$ 只说明权二形式不能具有零常数项并同时非零。若所有非零形式有非零常数项，仍可能存在一维普通模形式空间，需要另行排除这一情况。

假设存在 $0\ne f\in M_2$，按上面的消失结果，其常数项 $a\ne0$。令 $g=f/a$，则 $g^2\in M_4,g^3\in M_6$，其常数项为1。由于 $S_4=S_6=0$，且 $Q,R$ 分别为权4、6且常数项一，故 $g^2-Q\in S_4$、$g^3-R\in S_6$ 均为零。由此 $Q^3=g^6=R^2$，与 $Q^3-R^2=1728\Delta$ 及 $\Delta\ne0$ 矛盾。故 $M_2=0$。

</div>
<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

以 $Q=E_4,R=E_6$，用各基的尖点首阶区分线性独立性：

- $k=12$：$\dim M_{12}=2$，基为 $Q^3,\Delta$。$\dim S_{12}=\dim M_0=1$，基为 $\Delta$。
- $k=14$：$\dim M_{14}=1$，基为 $Q^2R$；$\dim S_{14}=\dim M_2=0$。
- $k=16$：$\dim M_{16}=2$，基为 $Q^4,\Delta Q$；$\dim S_{16}=\dim M_4=1$。
- $k=24$：$\dim M_{24}=3$，基为 $Q^6,\Delta Q^3,\Delta^2$；$\dim S_{24}=\dim M_{12}=2$。
- $k=26$：$\dim M_{26}=2$，基为 $Q^5R,\Delta Q^2R$；$\dim S_{26}=\dim M_{14}=1$。

各权的基元素尖点首阶依次为 $q^j$，因而彼此线性独立；张成性由减去常数项、再除以 $\Delta$ 的递推保证。

</div>
<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

由 $2a+3b=k/2$，$b$ 的奇偶性等于 $k/2$ 的奇偶性。因此对 $k=12m+r$，取如下 $b_0,a_0=(k-6b_0)/4$：

| $r$ | $b_0$ | $a_0$ | 解个数 |
| --- | --- | --- | --- |
| 0 | 0 | $3m$ | $m+1$ |
| 2 | 1 | $3m-1$ | $m$ |
| 4 | 0 | $3m+1$ | $m+1$ |
| 6 | 1 | $3m$ | $m+1$ |
| 8 | 0 | $3m+2$ | $m+1$ |
| 10 | 1 | $3m+1$ | $m+1$ |

确实所有解由 $a=a_0-3j,b=b_0+2j$ 给出，其中 $j$ 从零到 $\lfloor a_0/3\rfloor$。当 $m=0,r=2$，有 $a_0=-1$，不存在解，表中个数为零也成立。其余情况个数与正文的维数公式相同，因此张成的同权单项式恰为基。

</div>
<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

设有限集 $K$ 内不同权的 $f_k\in M_k$ 满足 $\sum_{k\in K}f_k=0$，且权均为非负整数。固定 $\tau$，对所有 $m\in\mathbb Z$ 用 $\gamma_m=\begin{pmatrix}1&0\\m&1\end{pmatrix}$，由变换律，

$$
0=\sum_{k\in K} f_k(\gamma_m\tau)=\sum_{k\in K}(m\tau+1)^k f_k(\tau).
$$

将右边看成关于 $u=m\tau+1$ 的多项式，因 $\tau\in\mathbb H$ 非零，$u$ 随整数 $m$ 取无穷多个不同值，所以多项式恒为零，所有不同次幂的系数 $f_k(\tau)$ 均为零。对任意 $\tau$ 成立，故各 $f_k$ 恒零。

若 $Q,R$ 有非零多项式关系，按权 $4a+6b$ 分组得到这样的有限关系，各同权组都必须恒零。第84.4节的同权单项式独立性进一步保证各组所有多项式系数为零。因此两者相结合给出真正的代数独立性，而非只在固定权内的线性独立性。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

由 $k=4a+6b+12m$，要求 $a\in\{0,1,2\},b\in\{0,1\}$。逐一得到：

- $k=-2$：余类10，$a=b=1,m=-1$，$F_{-2}=QR/\Delta=q^{-1}(1+O(q))$。
- $k=2$：余类2，$a=2,b=1,m=-1$，$F_2=Q^2R/\Delta=q^{-1}(1+O(q))$。
- $k=4$：$a=1,b=0,m=0$，$F_4=Q=1+O(q)$。
- $k=8$：$a=2,b=0,m=0$，$F_8=Q^2=1+O(q)$。
- $k=14$：$a=2,b=1,m=0$，$F_{14}=Q^2R=1+O(q)$。
- $k=26$：$a=2,b=1,m=1$，$F_{26}=\Delta Q^2R=q(1+O(q))$。

每一行的 Laurent 首项直接来自 $Q,R=1+O(q)$ 以及 $\Delta=q(1+O(q))$，包括 $m$ 为负的情况。

</div>
<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

设 $P(z)=\sum_{i=0}^d c_i z^i$，$c_d\ne0$。由 $j=q^{-1}(1+O(q))$，项 $c_i j^i$ 的 Laurent 首项为 $c_i q^{-i}$。其中最高次数 $d$ 对应的幂 $q^{-d}$ 无法被任何 $i<d$ 的项抵消。因此 $F_kP(j)$ 的首项恰为 $c_dq^{m-d}$（$F_k$ 首系数一）。于是全纯等价于 $d\le m$，尖点形式等价于 $d\le m-1$。

对 $m\ge0$，次数不超过 $m$ 的多项式空间维数为 $m+1$，尖点空间维数为 $m$；对 $m<0$ 两者均为零。将 $k=12q_0+r$ 且 $r$ 为偶数余类代入生成元定义，若 $r=2$ 则基准权为14，故 $m=q_0-1$；其他余类的基准权就等于 $r$，故 $m=q_0$。对于非负偶权，这正给 $\dim M_k=\lfloor k/12\rfloor$ 或 $\lfloor k/12\rfloor+1$ 的第84章公式。相应的尖点维数也与除以 $\Delta$ 降权12一致。

</div>
<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

记 $j=q^{-1}+744+j_1q+O(q^2)$，则

$$
j^2=q^{-2}+1488 q^{-1}+(744^2+2j_1)+O(q).
$$

为依次消去两个负次幂，应写 $f=c_{-2}j^2+Bj+D$，其中 $B=c_{-1}-1488c_{-2}$。常数项匹配给

$$
D=c_0-c_{-2}(744^2+2j_1)-744(c_{-1}-1488c_{-2}).
$$

相减后的权零函数在尖点趋零，由最大模原理恒为零，故这是全局等式。可见常数项的计算还需 $j$ 的 $q^1$ 系数 $j_1$。实际上由 $Q=1+240q+2160q^2+O(q^3)$、$\Delta=q(1-24q+252q^2+O(q^3))$，

$$
qj=(1+720q+179280q^2)(1+24q+324q^2)+O(q^3)
=1+744q+196884q^2+O(q^3),
$$

故 $j_1=196884$。$c_{-2}=0$ 时自动退化为一次表达。

</div>
<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

$f$ 在 $q=0$ 亚纯，因而存在 $\delta>0$ 使其在 $0<|q|<\delta$ 的穿孔圆盘全纯、没有内部极点（只允许在零点有极点）。所以在 $\operatorname{Im}\tau>Y$ 的区域没有极点，其中 $Y$ 选到使 $e^{-2\pi Y}<\delta$。任一模轨道与 $\mathcal F$ 相交；截去无穷端后，$\mathcal F\cap\{\operatorname{Im}\tau\le Y\}$ 是上半平面内紧集，亚纯函数的极点是离散的，故只可能有有限个。这样所有极点轨道都有来自该有限列表的代表。

若 $\tau_i$ 处 $f$ 有 $d_i$ 阶极点，而 $j-j(\tau_i)$ 有 $m_i\ge1$ 阶零点，那么因子 $(j-j(\tau_i))^{d_i}$ 在 $\tau_i$ 的零阶为 $m_i d_i\ge d_i$，与 $f$ 相乘后消去极点（可能额外出现零点）。对于同轨道的点，模变换是局部全纯双射，不变函数的零阶和极阶保持，因此同一个因子消去整条轨道上的对应极点。额外消去或重复消去都不损害最终全纯性。

</div>
<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

$j$ 是权零模不变量，按第82章普通导数的变换式，$Dj$ 按权2齐次变换；且在 $\mathbb H$ 全纯，$j=q^{-1}+O(1)$ 给 $Dj=-q^{-1}+O(q)$，故 $Dj\in M_2^!$。第83章的恒等式进一步给

$$
Dj=-Q^2R/\Delta=-F_2,\qquad
(Dj)^2=Q\,j(j-1728).
$$

由于权二的 $F_2$ 有尖点简单极点 ($m=-1$)，任何非零 $F_2P(j)$ 的尖点首阶是 $q^{-1-d}$，$d$ 为非负多项式次数。故不可能在尖点全纯，更不可能是尖点全纯形式，重得 $S_2=M_2=0$。这与第84章由低权唯一性及判别式推出的结果一致。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

记 $m_K=\min_{\tau\in K}\operatorname{Im}\tau>0$、$M_K=\max_{\tau\in K}\operatorname{Im}\tau$、$m_L=\min_{\sigma\in L}\operatorname{Im}\sigma>0$、$R_K=\max_K|\tau|$、$R_L=\max_L|\sigma|$。若 $\sigma=\gamma\tau$，则令 $C=\sqrt{M_K/m_L}$，有 $|c\tau+d|\le C$。取虚部得 $|c|\le C/m_K$，再用模不等式得 $|d|\le C+CR_K/m_K$。因为 $|a\tau+b|=|\sigma|\,|c\tau+d|\le R_LC$，同样得到

$$
|a|\le R_LC/m_K,\qquad |b|\le R_LC(1+R_K/m_K).
$$

整数四元组在有限盒内，故可能模变换有限。对 $\tau_0$ 取紧邻域 $K$。若某元素不在稳定子内，则 $\gamma\tau_0\ne\tau_0$，可取分离这两个点的互不相交开邻域 $A_\gamma,B_\gamma$，再取 $A_\gamma\cap\gamma^{-1}B_\gamma$ 作为 $\tau_0$ 邻域，使它的像与自身不交。对所有有限个有潜在交叠而不固定 $\tau_0$ 的元素取交，最后在所得邻域中选小 Cayley 圆盘即可。其余元素本来就不会使 $K$ 自交叠。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

写收敛 Laurent 级数 $f(w)=\sum_{l\ge l_0}c_lw^l$，其中 $l_0$ 为整数。若 $f(\zeta w)=f(w)$，对本原 $e$ 次单位根 $\zeta$，Laurent 系数唯一性给 $c_l(\zeta^l-1)=0$。所以凡 $c_l\ne0$ 均有 $e\mid l$。令

$$
F(v)=\sum_{j:\,ej\ge l_0}c_{ej}v^j.
$$

该级数在 $0<|v|<r^e$ 收敛，因为取任意 $w$ 满足 $w^e=v$，绝对收敛来自原 Laurent 级数。有限负幂保证 $F$ 在零点亚纯，且 $f=F(w^e)$。反向任意此类复合显然旋转不变。若原阶数为 $d$，必有 $e\mid d$，且新阶数恰为 $d/e$。此式对负阶数同样成立。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

若 $y>A>1$ 且变换后的虚部也大于 $A$，当 $c\ne0$ 时，由 $|c\tau+d|^2\ge c^2y^2$，变换后的虚部至多 $1/y<1/A<A$，矛盾。故 $c=0$。行列式 $ad=1$ 且均为整数，因而有效变换为整数平移。指数函数 $q=e^{2\pi i\tau}$ 对此平移不变，反过来若两值相同，则两点相差整数。任意 $0<|q|<e^{-2\pi A}$ 可取 $\operatorname{Im}\tau=-(2\pi)^{-1}\log |q|>A$、$\operatorname{Re}\tau=\arg(q)/(2\pi)$ 得到原像；因为导数 $2\pi iq\ne0$，局部逆全纯。由指数为开映射，穿孔圆盘坐标也是同胚。

给定普通点，选包含它的一份上半平面紧邻域 $K$，设其虚部范围在 $[m,M]$。任意模变换的像点虚部若 $c=0$ 则至多 $M$，若 $c\ne0$ 则至多 $1/m$。取 $A>\max(1,M,1/m)$，则 $K$ 的模投影不交尖点的邻域 $|q|<e^{-2\pi A}$（含 $q=0$），构造了要求的分离。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

设目标点 $z_0$，因映射非恒定且源紧连通，像在球面开闭而非空，必须满射。平常的恒等定理在曲面坐标中说明原像集离散，紧性说明有限。逐一在原像处选分离的坐标圆盘，闭圆盘像位于 $z_0$ 的目标坐标邻域，且边界不取 $z_0$。在目标坐标中让 $z_0$ 对应零点，设映射的最低非零项次数为 $m_j$。联系 $z_0$ 附近目标点的坐标值 $\eta$，若其绝对值小于所有圆盘边界上原映射坐标值的最小模，则 Rouché 定理说明每个圆盘上的原像计重数始终是 $m_j$。

圆盘开集的补集紧且其像不包含 $z_0$，故存在进一步缩小的目标开邻域，它与该像不交。在该邻域内没有遗漏原像，计重总数为 $\sum_jm_j$，所以在 $z_0$ 附近局部不变。因球面连通，总数为常数。若三点为彼此不同的简单极点，且没有其他极点，则在目标 $\infty$ 的计重数为三，因此每个球面点都恰有三个计重原像，但其中可能有重合的原像点。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

由判别式无零性，$Q=0$ 等价于 $j=0$，$R=0$ 等价于 $j=1728$。第83章已经由模变换与 Ramanujan 导数证明 $Q(\rho)=0,R(i)=0$，且两者简单。第86章的双射性说明这两个值分别恰对应 $\rho,i$ 的唯一模轨道。

矩阵 $S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ 固定 $i$，且 $S^2=-I$，所以在有效群中阶为2。矩阵 $ST=\begin{pmatrix}0&-1\\1&1\end{pmatrix}$ 固定 $\rho$（因为 $\rho(\rho+1)=-1$），$(ST)^3=-I$，它及其平方均不是 $\pm I$，所以在有效群中阶为3。另一方面 $j-j(i)$ 和 $j-j(\rho)$ 在上半平面的消失阶分别为2、3，而在商坐标的消失阶为1。由局部坐标 $w^e$，稳定子阶数恰为2、3。故上述元素已经生成各自的全部稳定子。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

依次由残余权重 $4a+6b$ 模12确定唯一的 $a,b$，再算 $m=(k-4a-6b)/12$：

| $k$ | $a$ | $b$ | $m$ | $F_k$ |
|---:|---:|---:|---:|:---|
| $-2$ | 1 | 1 | $-1$ | $QR/\Delta$ |
| 2 | 2 | 1 | $-1$ | $Q^2R/\Delta$ |
| 4 | 1 | 0 | 0 | $Q$ |
| 8 | 2 | 0 | 0 | $Q^2$ |
| 14 | 2 | 1 | 0 | $Q^2R$ |
| 26 | 2 | 1 | 1 | $\Delta Q^2R$ |

普通阶数三元组（依次为尖点、$i$、$\rho$）为 $(m,b,a)$。加权总阶分别为 $-1+1/2+1/3=-1/6$，$-1+1/2+2/3=1/6$，$1/3$，$2/3$，$1/2+2/3=7/6$，$1+1/2+2/3=13/6$，均等于对应 $k/12$。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

由第83章，$Dj=-Q^2R/\Delta$，其权重为 $2\cdot4+6-12=2$。在 $\mathbb H$，分母无零点；$Q$ 在 $\rho$ 轨道单零、$R$ 在 $i$ 轨道单零且其他轨道无零。因此

$$
\operatorname{ord}_\rho Dj=2,\quad
\operatorname{ord}_i Dj=1,\quad
\operatorname{ord}_\infty Dj=-1.
$$

尖点阶也可直接由 $Dj=D(q^{-1}+744+O(q))=-q^{-1}+O(q)$ 得到。加权和为 $-1+1/2+2/3=1/6=2/12$。它在上半平面全纯但尖点有一阶极点，所以属于弱全纯而不属于全纯权二空间。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

这里 $F_{12}=\Delta$，有理因子 $H(z)=(z-\alpha)^3/[(z-\beta)(z-1728)]$ 在 $\alpha$ 阶3，在 $\beta$ 和 $1728$ 分别阶 $-1$，无穷远阶 $2-3=-1$。由于 $\alpha,\beta$ 都不是两个椭圆值，它们的唯一模轨道分别有普通阶数3和 $-1$。$1728$ 的轨道是 $i$，它的分歧次数为2，故 $i$ 阶数 $-2$；$\rho$ 处非零且有限，阶数0。尖点阶为 $1-1=0$。其他轨道阶数均为零，价数为

$$
0+\frac{-2}2+\frac03+3-1=1=\frac{12}{12}.
$$

它在 $\beta$ 和 $i$ 的上半平面轨道都有极点，因此不属于弱全纯形式，即使它在尖点全纯。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

权48的生成形式为 $\Delta^4$，残余指数 $a=b=0$。为使尖点恰二阶消失，多项式 $H$ 必须恰为二次（$4-\deg H=2$）；$i,\rho$ 的所求阶数分别意味着 $H$ 在 $1728,0$ 各有一个单根。因此 $H=Cj(j-1728)$，$C\ne0$，唯一至常数因子。相应模形式为

$$
\Delta^4j(j-1728)=\Delta^2 Q^3 R^2.
$$

其权重为 $24+12+12=48$，尖点阶2且仅在所需两个椭圆轨道有零，加权总和 $2+2/2+3/3=4=48/12$。若要求额外一个普通轨道零点，其他阶数条件不变则总阶至少5；所有全纯点的阶数非负，无法抵消，故不可能。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

$k=38=36+2$ 时 $a=2,b=1$、$m=2$，因此判等需从常数项到 $q^2$ 共三项。$k=40=36+4$ 时 $a=1,b=0$、$m=3$，需四项；$k=42=36+6$ 时 $a=0,b=1$、$m=3$，同样需四项。

充分性：若两个同权全纯形式的这些系数相同，其差或者为零，或者尖点消失阶至少 $m+1$，但价数与强制椭圆零阶限制非零形式最多只能 $m$ 阶，故差必为零。

必要性：对每个所给权重，非零全纯生成形式 $F_k$ 的尖点恰为 $m$ 阶，因此它与零形式在前 $m$ 项系数上完全相同，却并不相等。即使要求两个比较形式都非零，也可比较 $F_k$ 与 $2F_k$。因此不能统一减少所给的最少项数。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

对 $\theta_3^2$ 的两个整数指标 $(n,m)$，取 $(u,v)=(n+m,n-m)$。反变换是 $n=(u+v)/2,m=(u-v)/2$，整数性恰为 $u,v$ 同奇偶；指数 $(u^2+v^2)/2$ 在偶组化为 $2(r^2+s^2)$，在奇组化为 $2((r+1/2)^2+(s+1/2)^2)$，即

$$
\theta_3(\tau)^2=\theta_3(2\tau)^2+\theta_2(2\tau)^2.
$$

$\theta_4^2$ 多一个符号 $(-1)^{n+m}=(-1)^u$，同样的分组分别取正、负，得到 $\theta_4(\tau)^2=\theta_3(2\tau)^2-\theta_2(2\tau)^2$。对 $\theta_2^2$ 取 $u=n+m+1,v=n-m$，反变换为 $n=(u+v-1)/2,m=(u-v-1)/2$，整数性要求 $u,v$ 奇偶相反，指数仍为 $(u^2+v^2)/2$。两种分组各贡献 $\theta_3(2\tau)\theta_2(2\tau)$，故第三式为 $\theta_2(\tau)^2=2\theta_3(2\tau)\theta_2(2\tau)$。所有求和重排由绝对收敛合法。

令 $X=\theta_3(2\tau)^2,Y=\theta_2(2\tau)^2$，则 $\theta_3^4-\theta_4^4=(X+Y)^2-(X-Y)^2=4XY=\theta_2^4$，四次恒等式得证。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

$e^{\pi i n^2}=(-1)^n$，因此 $\tau\mapsto\tau+1$ 使 $\theta_3,\theta_4$ 互换。而 $(n+1/2)^2=n(n+1)+1/4$，$n(n+1)$ 偶，所以每个 $\theta_2$ 级数项统一乘 $e^{\pi i/4}$。倒数变换在纯虚正轴由第79章 Poisson 公式证明，系数 $\sqrt{-i\tau}$ 在 $\tau=it,t>0$ 时须取正根 $\sqrt t$。由于 $-i\tau$ 位于右半平面，主平方根在其上全纯。三个变换等式的两边因此都在上半平面全纯；纯虚正轴有域内聚点，恒等定理将其推广至整个上半平面。

对 $\lambda=\theta_2^4/\theta_3^4$，$S$ 的共同因子 $(-i\tau)^2$ 抵消，得 $\lambda(-1/\tau)=\theta_4^4/\theta_3^4=1-\lambda$。$T$ 使分子乘 $e^{\pi i}=-1$，分母换成 $\theta_4^4$，得 $-\lambda/(1-\lambda)=\lambda/(\lambda-1)$。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

变换 $z\mapsto1-z$ 保持 $1-z+z^2$ 不变，交换分母的两个平方因子。若 $u=z/(z-1)$，则 $1-u+u^2=(z^2-z+1)/(z-1)^2$、$u^2(1-u)^2=z^2/(z-1)^4$，因此也保持 $J_0$。

对 $q=e^{\pi i\tau}$，原级数给 $\theta_2^4=16q(1+4q^2+O(q^4))$、$\theta_3^4=1+8q+24q^2+O(q^3)$。在这两式间取比，用 $(1+8q+24q^2)^{-1}=1-8q+40q^2+O(q^3)$，得到

$$
\lambda=16q(1-8q+44q^2+O(q^3)).
$$

在原点附近，$(1-z+z^2)^3/(1-z)^2=1-z+3z^2+O(z^3)$，故 $J_0(z)=256z^{-2}-256z^{-1}+768+O(z)$。又

$$
\lambda^{-1}=(16q)^{-1}(1+8q+20q^2+O(q^3)),
\quad
\lambda^{-2}=(256q^2)^{-1}(1+16q+104q^2+O(q^3)).
$$

将两式代入，$q^{-2}$ 首项系数为1，$q^{-1}$ 项消去，常数为 $104-128+768=744$。因此在全模群下不变的 $J_0(\lambda)$ 与 $j$ 的尖点首项及常数相同。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

$S(i)=i$，故 $\lambda(i)=1-\lambda(i)$，即 $\lambda(i)=1/2$。代入 $J_0$ 得

$$
J_0(1/2)=256\frac{(3/4)^3}{(1/2)^2(1/2)^2}=1728.
$$

要验证其等于 $j(i)$，无需使用模曲线分类：$J_0(\lambda)$ 由 theta 变换的有限对称性而在 $S,T$ 下不变，故为全模群不变量；它在 $\mathbb H$ 无极点，因为 theta 常数无零且 $\lambda$ 不取0、1；上题计算其尖点 Laurent 首项和常数与 $j$ 相同。两者之差是尖点全纯的权零模形式且常数项零，第84章由最大模原理证明这只能为零。这样即可直接建立 $j=J_0(\lambda)$。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

对 $\tau=it$，由乘积的所有因子正，三个 theta 常数皆正，四次恒等式给 $0<\lambda(it)<1$。置 $X=\theta_3(2it)^2,Y=\theta_2(2it)^2$，则 $0<Y/X<1$。倍换恒等式给

$$
\lambda(it)=\theta_2(it)^4/\theta_3(it)^4
=4XY/(X+Y)^2=\frac{4u}{(1+u)^2},
\quad u=Y/X=\sqrt{\lambda(2it)}.
$$

于是 $1-\lambda(it)=(1-u)^2/(1+u)^2$，因 $u<1$，取正根并解得 $u=(1-\sqrt{1-\lambda(it)})/(1+\sqrt{1-\lambda(it)})$，平方即倍换关系。令 $t=1$，由上题 $\lambda(i)=1/2$，于是

$$
\lambda(2i)=\left(\frac{\sqrt2-1}{\sqrt2+1}\right)^2
=(3-2\sqrt2)^2=17-12\sqrt2.
$$

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

在 $\mathbb F_2^2$ 中非零向量共3个，矩阵第一列只能取其中之一；第二列不能为零或第一列，只能从其余2个非零向量选，所以可逆矩阵总数6。行列式非零只能为1，故该群就是 $SL_2(\mathbb F_2)$。若某矩阵固定射影三点 $\infty,0,1$，前两条件给 $c=b=0$，可逆性又给对角元均为1，所以为单位矩阵。因此射影作用忠实，群阶恰6，等于所有三点置换。

模二的 $S$ 交换0与无穷、固定1，$T$ 交换0与1、固定无穷。标签字典 $0\mapsto1,\ 1\mapsto\infty,\ \infty\mapsto0$ 将前者变成交换1、0，固定无穷（即 $s(z)=1-z$）；后者变成交换1、无穷，固定0（即 $t(z)=z/(z-1)$）。两对生成元作用完全对应。由于 $S,T$ 生成全模群，任何元素对应的 $\lambda$ 变换都由其模二射影置换决定，核恰是 $\Gamma(2)$。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

去共同分母后要验证

$$
4(1-z+z^2)^3-27z^2(1-z)^2=(z+1)^2(z-2)^2(2z-1)^2.
$$

左边展开的从六次到常数的系数为 $4,-12,-3,26,-3,-12,4$；右边先配乘 $(z+1)(z-2)(2z-1)=2z^3-3z^2-3z+2$，再平方得同样系数。乘64再除共同分母即为所需。三个二阶变换 $1-z,1/z,z/(z-1)$，分别有非尖点固定值 $1/2,-1,2$，它们满足上述平方分解的零点。对 $1/z$ 的另一固定点1、$z/(z-1)$ 的另一固定点0、$1-z$ 的固定无穷远都属于排除的尖点。三阶变换 $1/(1-z)$ 和 $(z-1)/z$ 的固定点均为 $z^2-z+1=0$ 的两异根，恰使 $J_0=0$。这两种特殊固定点集合不交。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

当 $z$ 不是非平凡置换的固定点时，其轨道有6个互异点，并由不变性都取同一 $J_0$ 值。因为 $J_0$ 次数为6，已占用全部计重原像，纤维恰为该轨道。对具有稳定子的特殊纤维，取目标值的邻近序列避开有限个固定点值及分歧值。对原纤维中任意 $z,w$，利用局部非恒定全纯映射的开性，可以选择这些邻近值的原像 $z_n\to z,w_n\to w$。一般纤维定理给 $w_n=g_n(z_n)$。有限群允许取恒同变换的子列，极限给 $w=g(z)$，故特殊纤维也恰为单轨道。

给定 $z\notin\{0,1,\infty\}$，$J_0(z)$ 有限。全模群分类给某 $\tau$ 有 $j(\tau)=J_0(z)$。又 $j=J_0(\lambda)$，所以 $z$ 与 $\lambda(\tau)$ 在同一 $J_0$ 纤维，必存在 $g\in\mathcal S$ 将 $\lambda(\tau)$ 送至 $z$。每种 $g$ 来自全模群元素，故存在 $\gamma$ 使 $\lambda(\gamma\tau)=z$。这就是满射。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

若两点 $\lambda$ 相同，则 $j$ 相同，所以存在 $\gamma\in\Gamma$ 将 $\tau_1$ 送到 $\tau_2$。其有限作用 $g\in\mathcal S$ 固定 $z=\lambda(\tau_1)$。若 $z$ 普通，稳定子平凡直接得 $\gamma\in\Gamma(2)$。特殊值时 $g$ 可能非恒等。若 $j=1728$，$\tau_1$ 是 $i$ 的全群轨道点，稳定子是 $S$ 生成的阶二群的共轭；模二 $S$ 非恒等且阶二，故该稳定子对应的有限作用为阶二并包含于 $z$ 的稳定子，恰相等。若 $j=0$，相同论证用 $ST$ 的阶三群及其阶三模二作用。因此能选择 $\eta$ 固定 $\tau_1$ 且有限作用与 $g$ 相同，$\gamma\eta^{-1}$ 属于 $\Gamma(2)$ 并仍将 $\tau_1$ 送到 $\tau_2$。这些修正解释了为何不能仅由 $g(z)=z$ 推出 $g$ 恒等。

普通 $j$ 值处 $j'=(J_0'\circ\lambda)\lambda'$ 非零，故 $\lambda'\ne0$。特殊 $1728$ 处，$j-1728$ 的局部阶数2，而 $J_0-1728$ 在对应 $\lambda$ 值处阶数也为2，故复合阶数公式 $2=2\,\operatorname{ord}(\lambda-z)$ 强迫 $\operatorname{ord}=1$。$j=0$ 的特殊点用 $3=3\,\operatorname{ord}(\lambda-z)$ 同理。由此导数在全部上半平面非零。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

全群在有理尖点加无穷远上传递，固定 $\infty$ 的子群 $\langle T\rangle$。因为 $\Gamma(2)$ 正规，尖点轨道由有限商群 $G=\Gamma/\Gamma(2)$ 中右乘 $\langle\overline T\rangle$ 的陪集分类。$|G|=6$、$|\langle\overline T\rangle|=2$，所以恰有三个。代表 $\infty,0,1$ 在模二射影线上互异，对应矩阵 $I,S,TS$。

在高虚部区域，能使两点均留在该区域的整数模变换必为平移（若 $c\ne0$，像虚部至多 $1/y$）。其中属于 $\Gamma(2)$ 的是且仅是偶整数平移。所以宽度2、自然穿孔圆盘参数 $q=e^{\pi i\tau}$；其他尖点由代表矩阵转移此区域，因为子群正规而保持同样宽度。

$\lambda(\tau)=16q+O(q^2)$，故在 $\infty$ 的局部目标坐标 $\lambda$ 简单消失。在尖点0，$\lambda(S\tau)=1-\lambda(\tau)=1-16q+O(q^2)$，局部目标坐标 $\lambda-1$ 简单消失。在尖点1，

$$
\lambda(TS\tau)=1-\frac1{\lambda(\tau)}
=-\frac1{16q}+O(1),
$$

故 $1/\lambda(TS\tau)=-16q+O(q^2)$ 简单消失。三个补入尖点对应三个不同球面点，且各局部目标坐标都全纯可逆。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

由第88章倍换，令 $X=\theta_3(2it)^2,Y=\theta_2(2it)^2$，则 $A=X+Y,B=X-Y$，故 $(A+B)/2=X=A(2t)$。相乘得 $AB=X^2-Y^2=\theta_4(2it)^4=B(2t)^2$。纯虚正轴上三重积每个因子均正且产品非零，所以 $B(2t)>0$，取正平方根即为几何平均。反复迭代得 $(A(2^nt),B(2^nt))$。对应 nome $q_n=e^{-\pi2^nt}\to0$，两级数偏离 $1$ 的绝对值均不超过 $2q_n/(1-q_n)$，平方后也趋于 $1$。故两平均共同极限是 $1$，即 $\operatorname{AGM}(A(t),B(t))=1$。

</div>
<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

四次恒等式给 $1-m=B^2/A^2$，且 $A,B$ 正，故 $\sqrt{1-m}=B/A$。AGM 齐次性与上一题给 $\operatorname{AGM}(1,B/A)=1/A$，代入第48章公式得 $\mathsf K(m)=\pi A/2$。Poisson 变换有 $\lambda(i/t)=1-m$、$\theta_3(i/t)^2=tA$，故 $\mathsf K(1-m)=t\pi A/2=t\mathsf K(m)$。另一方面 $T(m)=\mathsf K(1-m)/\mathsf K(m)$ 严格递减，由积分连续性、严格单调性及端点 $\mathsf K(0)=\pi/2,\mathsf K(1-)=+\infty$ 得其从 $(0,1)$ 双射到 $(0,\infty)$。其中极限无穷来自单调收敛至 $\sec\theta$ 的发散积分。因此 $T(\lambda(it))=t$ 唯一确定 $m=\lambda(it)$，反演公式 $q(m)=e^{-\pi T(m)}$ 随之成立。

</div>
<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

记 $X,Y$ 如第一题，则
$$
\sqrt{\lambda(2it)}=Y/X=(A-B)/(A+B)=\frac{1-\sqrt{1-m}}{1+\sqrt{1-m}} .
$$
它严格正，平方后得到 $m_1$。同时 $A(2t)=(A(t)+B(t))/2$，乘 $\pi/2$ 得 $\mathsf K(m_1)=\frac{1+\sqrt{1-m}}2\mathsf K(m)$。因 $T(m_1)=2T(m)>T(m)$，由 $T$ 严格递减得 $m_1<m$；指数化 $q(m_1)=e^{-2\pi T(m)}=q(m)^2$。

</div>
<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

写 $n=N+1+j$，则 $n^2=(N+1)^2+2(N+1)j+j^2\ge(N+1)^2+(2N+3)j$，因 $j^2\ge j$。所以对 $0<q<1$，余项 $2\sum_{n>N}q^{n^2}\le2q^{(N+1)^2}\sum_{j\ge0}q^{(2N+3)j}=2q^{(N+1)^2}/(1-q^{2N+3})$。theta₂ 的级数从 $n=0$ 开始，令 $n=N+1+j$，$n(n+1)=(N+1)(N+2)+(2N+3)j+j^2\ge(N+1)(N+2)+(2N+4)j$，故尾至多 $2q^{1/4+(N+1)(N+2)}/(1-q^{2N+4})$。若两截断正和分别是 $S_2,S_3$，上述尾上界为 $U_2,U_3$，则单调性给
$$
\frac{S_2^4}{(S_3+U_3)^4}\le\lambda(it)\le\frac{(S_2+U_2)^4}{S_3^4}.
$$
两分母严格正，因此方向正确。

</div>
<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

因为 $m'(0)=16\ne0$，有解析逆。令 $q=am+bm^2+cm^3+O(m^4)$，代入后依次比较：
$$
16a=1,\quad 16b-128a^2=0,\quad16c-256ab+704a^3=0 .
$$
由此 $a=1/16,b=1/32,c=21/1024$。故 $q(m)=m/16\,(1+m/2+21m^2/64+O(m^3))$，取负对数除 $\pi$ 得 $T(m)=\pi^{-1}\log(16/m)+O(m)$。小参数的 $q$ 趋零而 $T$ 趋无穷，和积分端点吻合。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

简记 $K_c=\mathsf K(1-m)$ 并注意 $K_c'=-\dot{\mathsf K}(1-m)$。商导数分子为
$$
K K_c'-K_c K'=-\frac{K(E_c-mK_c)+K_c(E-(1-m)K)}{2m(1-m)}
=-\frac{\pi}{4m(1-m)}.
$$
最后一步用了 Legendre 恒等式。除以 $K^2$ 得 $T'=-\pi/[4m(1-m)K^2]$；再由 $\log q=-\pi T$ 得 $d\log q/dm=\pi^2/[4m(1-m)K^2]$。正导数保证逆函数可微且 $q\,dm/dq=4m(1-m)K^2/\pi^2$。

</div>
<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

纯虚轴上 $K(m)=\pi\theta_3(it)^2/2$，上一题给 $q\,dm/dq=m(1-m)\theta_3(it)^4$。由于 $q=e^{-\pi t}$、$m=\lambda(it)$，得 $i\lambda'(it)=-\pi m(1-m)\theta_3(it)^4$，所以 $\lambda'(it)=\pi i\,m(1-m)\theta_3(it)^4$。两边的复函数在上半平面全纯，在纯虚正轴上一致且有内点聚点，恒等定理将等式推广为 $\lambda'=\pi i\,\lambda(1-\lambda)\theta_3^4$。第88章三重积及四次恒等式给 $\theta_3\ne0,\lambda\ne0,1$，故导数处处非零。

</div>
<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

在 $|m|<1$ 展开 $(1-m\sin^2\theta)^{-1/2}$，第 $n$ 项系数为 $\binom{2n}{n}\sin^{2n}\theta/4^n$。分部积分给 $J_n/J_{n-1}=(2n-1)/(2n)$、$J_0=\pi/2$，故 $J_n=(\pi/2)\binom{2n}{n}/4^n$。于是 $c_n=(\binom{2n}{n}/4^n)^2$，有 $(n+1)^2c_{n+1}=(n+1/2)^2c_n$。将 $\sum c_nm^n$ 代入 $m(1-m)y''+(1-2m)y'-y/4$，第 $m^n$ 系数正是 $(n+1)^2c_{n+1}-(n+1/2)^2c_n=0$，所以满足所需方程。换成 $1-m$ 时一阶导数与其系数同时反号，因此互补积分也是解。在 $W=KK_c'-K'K_c$ 中直接用第一题分子算式，得 $W=-\pi/[4m(1-m)]$ 非零，确认独立性与常数。

</div>
<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

令 $w=y_1/y_0,z=y_0'/y_0$、$W=y_0y_1'-y_0'y_1$。在 $y_0\ne0$ 区域，$w'=W/y_0^2$，而由方程 $W'=-pW$，故 $w''/w'=-p-2z$。另有 $z'=-pz-r-z^2$。因此
$$
\{w,m\}=(-p-2z)'-\tfrac12(-p-2z)^2=2r-p'-\tfrac12p^2 .
$$
本章 $p=1/m-1/(1-m)$、$r=-1/[4m(1-m)]$，代入就给
$$
\frac1{2m^2}+\frac1{2(1-m)^2}+\frac1{2m(1-m)}
=\frac{1-m+m^2}{2m^2(1-m)^2}.
$$
乘商解以 $i$ 不改变导数比，故 $\tau=iK_c/K$ 具有同一 Schwarzian。

</div>
<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

写 $A=f''/f'$、$B=g''/g'$。复合函数的二一导数比为 $(A\circ g)g'+B$，求导再减平方的一半，结果为
$$
(A'\circ g)(g')^2+(A\circ g)g''+B'-\tfrac12(A\circ g)^2(g')^2-(A\circ g)g'B-\tfrac12B^2.
$$
中间两交叉项因 $g'B=g''$ 相消，其余是 $\{f,g\}(g')^2+\{g,x\}$。令 $f=\tau(m),g=\lambda(\tau)$ 互逆，故左侧为零，把上一题的有理式代入得到 $\{\lambda,\tau\}+(1-\lambda+\lambda^2)(\lambda')^2/[2\lambda^2(1-\lambda)^2]=0$。全纯性、非零导数及恒等定理给全上半平面有效。若更换独立解基 $(y_0,y_1)$ 为 $(ay_0+by_1,cy_0+dy_1)$，商变为 $(c+dw)/(a+bw)$，由于 $ad-bc\ne0$ 是非退化分式线性变换；实际全局逆的轨道仍需第89章的分类，而不由链式法则独自决定。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

令 $b=\sqrt{1-m}$，$s=(1+b)/2$，$m_1=((1-b)/(1+b))^2$。计算 $b'=-1/(2b)$、$s'=-1/(4b)$、$m_1'/m_1=-4b'/(1-b^2)=2/(bm)$，且 $1-m_1=4b/(1+b)^2$。由 $\mathsf K(m_1)=s\mathsf K(m)$ 微分得 $\dot{\mathsf K}(m_1)=[s'\mathsf K+s\dot{\mathsf K}]/m_1'$。用第二类导数表达式，
$$
\mathsf E(m_1)=(1-m_1)[bm(s'\mathsf K+s\dot{\mathsf K})+s\mathsf K].
$$
其中 $\dot{\mathsf K}=(\mathsf E-b^2\mathsf K)/(2mb^2)$，代入后括号为 $(1+b)\mathsf E/(4b)+(1+b)\mathsf K/4$。乘 $1-m_1$ 得 $\mathsf E(m_1)=(\mathsf E+b\mathsf K)/(1+b)$。

</div>
<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

由平均变换 $a_{n+1}^2-b_{n+1}^2=(a_n+b_n)^2/4-a_nb_n=(a_n-b_n)^2/4$，且 $a_n\ge b_n$，故 $c_{n+1}=(a_n-b_n)/2$。取 $b=b_n/a_n$、$s=a_{n+1}/a_n$，则下一参数是此 $b$ 的 Landen 下降参数。第一类公式给 $K_{n+1}=sK_n$，第二类反向公式 $E_n=(1+b)E_{n+1}-bK_n$。相除得 $R_n=2s^2R_{n+1}-b$，再乘 $a_n^2$ 得 $a_n^2R_n=2a_{n+1}^2R_{n+1}-a_nb_n$。因此
$$
D_n=a_n^2-2a_{n+1}^2+a_nb_n+2D_{n+1}=\tfrac12(a_n^2-b_n^2)+2D_{n+1}.
$$

</div>
<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

$R_n$ 是 $1-m_n\sin^2\theta$ 的正权平均，在 $[1-m_n,1]$ 内，故 $D_n=a_n^2(1-R_n)\in[0,c_n^2]$。递推相加得 $D_0=S_N+2^ND_N$，从而余量在 $[0,2^Nc_N^2]$ 中。令 $d_n=a_n-b_n$。由第92.3节的差递推，
$$
d_{n+1}/d_n\le\eta_0=\frac{1-\sqrt{b_0}}{2(1+\sqrt{b_0})}<1/2.
$$
如果差为零，则以后差均零；否则迭代知 $2^N c_N^2\le2^{N+1}d_N\le2d_0(2\eta_0)^N\to0$。必须有这个带 $2^N$ 的衰减界，单独知道 $c_N\to0$ 并不足以推出乘积趋零。于是 $D_0=1-\mathsf E(m)/\mathsf K(m)=\sum_{n\ge0}2^{n-1}c_n^2$，再用 $\mathsf K=\pi/(2M)$ 得全级数。

</div>
<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

由 $b_N\le M\le a_N$，$K$ 在 $[\pi/(2a_N),\pi/(2b_N)]$ 内；余量式给 $R$ 在 $[\max(0,1-S_N-2^Nc_N^2),1-S_N]$ 内。二者正，乘各端即证。对于 $N=1$，令 $b=\sqrt{1-m}$，则 $a_1=(1+b)/2,b_1=\sqrt b,S_1=m/2,c_1=(1-b)/2$，且
$$
1-S_1-2c_1^2=1-m/2-(1-b)^2/2=b>0.
$$
因此得到 $\pi b/(1+b)\le\mathsf E(m)\le\pi(1+b^2)/(4\sqrt b)$。当 $m\to0$ 两边都趋 $\pi/2$，与积分极限吻合。

</div>
<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

$d_{n+1}=(a_n+b_n)/2-\sqrt{a_nb_n}=(\sqrt{a_n}-\sqrt{b_n})^2/2=d_n^2/[2(\sqrt{a_n}+\sqrt{b_n})^2]$。分母不小于 $8b_0>0$，所以令 $s_j=d_{n_0+j}/(8b_0)$，当选定 $n_0$ 使 $s_0<1$ 时，有 $s_{j+1}\le s_j^2$，遂 $d_{n_0+j}\le 8b_0s_0^{2^j}$。初始差可写 $1-b_0=m/(1+b_0)$，避免两个接近的数相减；更新差可直接用平方公式，而 $c_n^2=(a_n+b_n)d_n$ 或 $n\ge1$ 时 $c_n=d_{n-1}/2$。实际浮点下严谨夹逼还需向外舍入，代数重写本身并非舍入证书。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

三个产品相乘，利用 $(1+q^{2n-1})(1-q^{2n-1})=1-q^{4n-2}$，得 $2q^{1/4}\prod_n(1-q^{2n})^3(1+q^{2n})^2(1-q^{4n-2})^2$。而
$$
\prod_n (1+q^{2n})=\prod_n (1-q^{4n})/(1-q^{2n})
=1/\prod_n(1-q^{4n-2}),
$$
所以剩下 $2q^{1/4}\prod_n(1-q^{2n})^3=2\eta(\tau)^3$。$q=e^{\pi i\tau}$，$q^{1/4}$ 与 $q^{1/12}$ 明确为 $e^{\pi i\tau/4}$、$e^{\pi i\tau/12}$；乘积在 $|q|<1$ 下绝对收敛且无零，故重排和取对数导数没有分支歧义。

</div>
<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

定义 $L_j=\mathfrak D\theta_j/\theta_j$。由 $\lambda$ 及 $1-\lambda$ 的对数导数与 $\mathfrak D\lambda=\lambda(1-\lambda)\theta_3^4$，
$$
L_2-L_3=\theta_4^4/4,\quad L_4-L_3=-\theta_2^4/4.
$$
eta 对数微分给 $\mathfrak D\eta/\eta=1/12-2\sum n q^{2n}/(1-q^{2n})=E_2/12$；乘积等式给 $L_2+L_3+L_4=E_2/4$。代前两个差关系得到 $12L_3=E_2+\theta_2^4-\theta_4^4$；再分别加 $3\theta_4^4$、减 $3\theta_2^4$ 并用 $\theta_3^4=\theta_2^4+\theta_4^4$，就得到 $12L_2=E_2+\theta_3^4+\theta_4^4$、$12L_4=E_2-\theta_2^4-\theta_3^4$。当 $q\to0$，右端依次为 $3,0,0$，对应 $L_2\to1/4$、$L_3,L_4\to0$，与各级数首项（theta₂ 带 $q^{1/4}$）一致。

</div>
<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

在实 nome 上，$\mathsf K=\pi\theta_3^2/2$，故 $\mathfrak D\log\mathsf K=2L_3$。而 $d m/d\log q=m(1-m)\theta_3^4$，且 $\dot{\mathsf K}=(\mathsf E-(1-m)\mathsf K)/(2m(1-m))$，于是
$$
2L_3=\frac{\theta_3^4}2[\mathsf E/\mathsf K-(1-m)] .
$$
解得 $\mathsf E/\mathsf K=1-m+4L_3/\theta_3^4$。代入 $12L_3=E_2+\theta_2^4-\theta_4^4$，利用两个比值分别为 $m,1-m$：
$$
\mathsf E/\mathsf K=1-m+\tfrac13[E_2/\theta_3^4+2m-1]
=(2-m)/3+E_2/(3\theta_3^4).
$$
再乘 $\mathsf K$ 给精确第二类表达式。

</div>
<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

令 $x=q^2$。Lambert 尾中 $1-x^n\ge1-x^{N+1}$，所以
$$
0\le \widehat E_2^{(N)}-E_2
=24\sum_{n>N}\frac{nx^n}{1-x^n}
\le\frac{24x^{N+1}((N+1)-Nx)}{(1-x^{N+1})(1-x)^2}
$$
其中 $\sum_{n>N}nx^n=x(d/dx)(x^{N+1}/(1-x))$。theta₃ 导数尾为 $2\sum_{n>N}n^2q^{n^2}$，写 $n=A+j$，$A=N+1$、$j\ge0$，有 $q^{n^2}\le q^{A^2}r_0^j$、$r_0=q^{2N+3}$，展开 $(A+j)^2$，用 $\sum r^j=1/(1-r)$、$\sum jr^j=r/(1-r)^2$、$\sum j^2r^j=r(1+r)/(1-r)^3$ 得本章上界。若 $E_2\in[L,U]$、$\theta_3^4\in[B,C]$ 且 $0<B\le C$，商在四个端点商 $L/B,L/C,U/B,U/C$ 的最小与最大之间；尤其负分子除较大分母的绝对值反而较小，故不能沿用两因子都正时的同样规则。

</div>
<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

在 $\tau=i$ 时 $-1/\tau=i$，由 $E_2(-1/\tau)=\tau^2 E_2(\tau)+6\tau/(\pi i)$ 得 $E_2(i)=-E_2(i)+6/\pi$，故 $E_2(i)=3/\pi$。又 $m=1/2$，所以 $\mathsf E/\mathsf K=1/2+1/(\pi\theta_3(i)^4)=1/2+\pi/(4\mathsf K^2)$。移项得 $2\mathsf K\mathsf E-\mathsf K^2=\pi/2$，恰是 Legendre 恒等式在两个互补参数相同处的结论。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

在 $|z|\le R$ 的紧集，$|\lambda|>2R$ 时 $|z-\lambda|\ge|\lambda|/2$，所以
$$
|(z-\lambda)^{-2}-\lambda^{-2}|\le4(2|\lambda|R+R^2)/|\lambda|^4\le10R/|\lambda|^3.
$$
由于晶格的实线性基变换有正的最小伸缩率，按 $\max(|m|,|n|)=k$ 分层每层 $8k$ 个点，$\sum_{\lambda\ne0}|\lambda|^{-3}$ 收敛。有限其余项在避开格点的紧集全纯，得局部一致绝对收敛。导数级数 $-2\sum_\lambda(z-\lambda)^{-3}$ 在相同紧集亦绝对一致收敛，可逐项导出并对 $\lambda$ 平移重排，因而导数双周期。原 $\wp$ 对 $z\mapsto-z$ 由 $\lambda\mapsto-\lambda$ 重排可知偶性。对每个基周期 $\omega_i$，差 $\wp(z+\omega_i)-\wp(z)$ 导数零，故在去掉格点的连通域为常数，取 $z=-\omega_i/2$ 用偶性得常数零。两个周期因而都成立。

</div>
<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

将非零格点项用幂级数展开，减项去掉常数，$\lambda$ 与 $-\lambda$ 配对去掉奇次，得到 $\wp=z^{-2}+Az^2+Bz^4+O(z^6)$，其中 $A=3G_4,B=5G_6$。逐项求导与乘方，
$$
\wp'^2-4\wp^3=-20Az^{-2}-28B+O(z^2).
$$
取 $g_2=20A=60G_4,\ g_3=28B=140G_6$，则 $\wp'^2-4\wp^3+g_2\wp+g_3=O(z^2)$，由周期性每个格点极点均消失。剩余函数全纯双周期，在一个基本平行四边形有界，再用 Liouville 知常数；零点极限为零，故恒等式成立。求导得到 $2\wp'(\wp''-6\wp^2+g_2/2)=0$，在 $\wp'\ne0$ 的开集上约去后以亚纯恒等定理延续，得到二阶方程。

</div>
<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

选平移基本平行四边形使边界避开零点和极点，由辩值原理零点数减极点数为 $(2\pi i)^{-1}\oint f'/f\,dz$。该对数导数双周期，相对两边的积分大小相同方向相反，所以周线积分零。对 $\wp-\wp(v)$，模格点只有二阶极点一处，零点总重数必须二。若 $v$ 与 $-v$ 模格点不同且都不是极点，偶性给两个不同零点，故它们都恰是一次零点且无其他零点模格点。这证明一般原像的精确两张性。

</div>
<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

$\wp'$ 模格点有一个三阶极点，故恰三个零点（按重数）。三个非零半周期 $h_i$ 两两不同模格点；$-h_i\equiv h_i$，由于 $\wp'$ 奇且双周期，$\wp'(h_i)=0$。三个点已达到总重数，故都是一阶零点，$\wp''(h_i)\ne0$。若 $e_i=e_j$，函数 $\wp-e_i$ 在这两个点各有二阶零点，因为一阶导数零、二阶导数非零，这与它的零点总重数二矛盾。因此 $e_i$ 互异；三次微分方程表明它们是 $4w^3-g_2w-g_3$ 的全部根，从标准三次判别式（直接展开根差平方乘积）得 $g_2^3-27g_3^2=16\prod_{i<j}(e_i-e_j)^2\ne0$。

</div>
<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

将 $c\Lambda$ 的求和指标写成 $c\lambda$，由绝对收敛得 $\wp(cz;c\Lambda)=c^{-2}\wp(z;\Lambda)$，同理 $G_{2j}(c\Lambda)=c^{-2j}G_{2j}(\Lambda)$，所以 $g_2,g_3$ 分别按 $c^{-4},c^{-6}$ 伸缩。如果 $i\Lambda=\Lambda$，取 $c=i$ 得 $g_3=i^{-6}g_3=-g_3$，故 $g_3=0$。判别式非零又给 $g_2\ne0$，对应方程 $\wp'^2=4\wp^3-g_2\wp=\wp(4\wp^2-g_2)$。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

固定 $v,2v\notin\Lambda$，写 $p=\wp(v),q=\wp'(v)\ne0$，令 $R(u)=-\wp(u)-p+\frac14[(\wp'(u)-q)/(\wp(u)-p)]^2$。分母的有限零点模格点恰 $v,-v$。在 $v$ 处分母单零点、分子也为零，因此商全纯。在 $0$ 附近由 Laurent 式，
$$
\frac{\wp'(u)-q}{\wp(u)-p}=-2/u-2pu-qu^2+O(u^3),
$$
所以 $R(u)=p+qu+O(u^2)$。在 $-v+\eta$ 处分母 $-q\eta+d\eta^2/2+O(\eta^3)$，分子 $-2q+d\eta+O(\eta^2)$，其中 $d=\wp''(v)$。比值 $2/\eta+O(\eta)$，因为一次相对修正相同而常数项相消。因此 $R$ 主部仅 $\eta^{-2}$。$\wp(u+v)$ 的主部相同，故 $R(u)-\wp(u+v)$ 无极点、双周期、必常数。零点处极限为 $p-p=0$，证得公式；其它合法参数以亚纯恒等或趋近延续。

</div>
<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

若 $\wp'(u)\ne0$，令 $v\to u$，商的极限为 $\wp''(u)/\wp'(u)$，于是 $\wp(2u)=-2x+(6x^2-g_2/2)^2/[4(4x^3-g_2x-g_3)]$，其中 $x=\wp(u)$。对 $v=h_i$ 取半周期值 $e_i$，加法律在 $x\ne e_i$ 化为
$$
-x-e_i+\frac{(x-e_j)(x-e_k)}{x-e_i}
=e_i+\frac{(e_i-e_j)(e_i-e_k)}{x-e_i}.
$$
令 $C=(e_i-e_j)(e_i-e_k)\ne0$，映射 $M(x)=e_i+C/(x-e_i)$。直接计算 $M(M(x))=e_i+C/(C/(x-e_i))=x$，在扩充复平面上由有理延拓也成立，与 $2h_i$ 是周期相符。

</div>
<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

矩形晶格共轭不变，故 $\overline{\wp(z)}=\wp(\bar z)$。对实半周期直接成立，对虚半周期由偶性，对混合半周期因 $\overline{\alpha+i\beta}=(\alpha+i\beta)-2i\beta$ 再用周期性，三值皆实。$0<t<\alpha$ 内 $\wp'(t)$ 实且无零点，靠近零为 $-2t^{-3}+O(t)$，所以严格递减，值从 $+\infty$ 到 $e_1$。若某根大于 $e_1$，将在内部取得，微分方程强迫 $\wp'=0$，矛盾。虚轴 $P(t)=\wp(it)$ 为实函数，$P'(t)=i\wp'(it)$ 无零点且初始正，严格从 $-\infty$ 增至 $e_3$，同理无根小于 $e_3$。三根互异，所以 $e_1>e_2>e_3$。

</div>
<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

记 $A=e_1-e_3,\ m=(e_2-e_3)/A$。在实轴，$s=\sqrt{A/(\wp-e_3)}$ 增加，故 $\wp=e_3+A/s^2$，$\wp-e_1=A(1-s^2)/s^2$，$\wp-e_2=A(1-ms^2)/s^2$。三次方程左右除以 $4A^2/s^6$ 后得 $s'^2=A(1-s^2)(1-ms^2)$，取正根并以 $s(0+)=0$ 积分，得 $s=\operatorname{sn}(\sqrt A\,t\mid m)$。到实半周期时 $s=1$，故 $\alpha=K(\sqrt m)/\sqrt A$。在虚轴，$P=\wp(it)$ 满足 $P'^2=-4(P-e_1)(P-e_2)(P-e_3)$。令 $r=\sqrt{A/(e_1-P)}$，则 $P=e_1-A/r^2$，$e_2-P=A(1-(1-m)r^2)/r^2,\ e_3-P=A(1-r^2)/r^2$。代入后 $r'^2=A(1-r^2)(1-(1-m)r^2)$，取增加支及零起点，得 $r=\operatorname{sn}(\sqrt A\,t\mid 1-m)$、$\beta=K(\sqrt{1-m})/\sqrt A$。换回 $\wp$ 即两式。

</div>
<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

由 Vieta，$e_1e_2+e_1e_3+e_2e_3=-13/4$，$e_1e_2e_3=3/2$，故 $g_2=13,\ g_3=6$。$A=7/2,\ m=(e_2-e_3)/A=2/7$，实半周期 $\alpha=\sqrt{2/7}K(\sqrt{2/7})$。方形晶格 $\alpha=\beta$，故 $K(\sqrt m)=K(\sqrt{1-m})$。当 $0<k<1$ 时，积分核 $(1-k^2r^2)^{-1/2}(1-r^2)^{-1/2}$ 在 $0<r<1$ 上随 $k$ 严格增加，积分也严格增加。因此 $\sqrt m=\sqrt{1-m}$，即 $m=1/2$。等价地，方形晶格的 $g_3=0$ 使三个不同实根为 $0$ 与两个相反非零根，按顺序 $e_2=0,e_1=-e_3$，也立刻得相同模数。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

当 $|z|\le R$、$|\lambda|>2R$，括号 $\frac1{z-\lambda}+\frac1\lambda+z/\lambda^2=-z^2/(\lambda^3(1-z/\lambda))$ 的模至多 $2R^2/|\lambda|^3$。晶格倒三次幂绝对可和，所以在避开格点的紧集一致收敛，且每格点仅有简单极点，留数一。重排 $\lambda\mapsto-\lambda$ 得 ζ 为奇函数。逐项求导恰得到 $-\wp(z)$ 的减项级数；由第94章 $\wp=z^{-2}+3G_4z^2+5G_6z^4+O(z^6)$，积分后奇性消去常数项，得到 $\zeta_\Lambda=z^{-1}-G_4z^3-G_6z^5+O(z^7)$。

</div>
<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

$\zeta_\Lambda'=-\wp$ 为双周期，故 $\zeta_\Lambda(z+\omega_i)-\zeta_\Lambda(z)=\eta_i$ 是常数，由奇性 $\eta_i=2\zeta_\Lambda(\omega_i/2)$。选择逆时针基顺序（$\operatorname{Im}(\omega_2/\omega_1)>0$）的平移基本平行四边形避开边界极点，内部恰含一个留数一的格点，因此 $\oint\zeta_\Lambda dz=2\pi i$。沿 $\omega_1$ 方向的相对两边积分差为 $-\eta_2\omega_1$，沿 $\omega_2$ 的两边差为 $\eta_1\omega_2$，求和即 $\eta_1\omega_2-\eta_2\omega_1=2\pi i$。若半周期与半准周期分别记 $\widetilde\omega_i=\omega_i/2,\widetilde\eta_i=\eta_i/2$，等式除四得 $\widetilde\eta_1\widetilde\omega_2-\widetilde\eta_2\widetilde\omega_1=\pi i/2$。

</div>
<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

对尾部 $|z/\lambda|<1/2$，因子的解析对数是 $\log(1-z/\lambda)+z/\lambda+z^2/(2\lambda^2)=-\sum_{k\ge3}(z/\lambda)^k/k$，模 $\le2|z/\lambda|^3$；在任意紧集尾对数一致绝对收敛。因此尾积全纯无零，有限前段恰给各非零格点的一阶零点，前导 $z$ 给原点的一阶零点且 $\sigma'(0)=1$。对数求导得 $\sigma'/\sigma=\zeta_\Lambda$。在去除格点的连通域，比值 $\sigma(-z)/\sigma(z)$ 的对数导数为 $-\zeta_\Lambda(-z)-\zeta_\Lambda(z)=0$，故常数。原点处因 $\sigma(z)\sim z$，比值极限为 $-1$，所以 $\sigma(-z)=-\sigma(z)$。

</div>
<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

$\sigma(z+\omega_i)/\sigma(z)$ 因两者有相同简单格点零点可延拓成全纯非零函数。它的对数导数由 ζ 准周期给 $\eta_i$，所以商为 $C_ie^{\eta_i z}$。在 $z=-\omega_i/2$，奇性使商为 $-1$，即 $C_i=-e^{\eta_i\omega_i/2}$，得 $\sigma(z+\omega_i)=-e^{\eta_i(z+\omega_i/2)}\sigma(z)$。若先加 $\omega_1$ 后加 $\omega_2$，指数交叉项为 $\eta_2\omega_1$；反向交叉项为 $\eta_1\omega_2$。二者的差为 $-2\pi i$ 或 $2\pi i$，其指数等于一；负号两次也都相消，故平移顺序一致。

</div>
<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

在 $c\Lambda$ 的级数中将每个格点写成 $c\lambda$，有理项各带 $c^{-1}$，故 $\zeta_{c\Lambda}(cz)=c^{-1}\zeta_\Lambda(z)$。σ 乘积中 $cz/(c\lambda)=z/\lambda$，前导因子为 $cz$，故 $\sigma_{c\Lambda}(cz)=c\sigma_\Lambda(z)$。当 $i\Lambda=\Lambda$，取 $c=i$ 得 $\zeta_\Lambda(iz)=-i\zeta_\Lambda(z)$，因此 $\eta_2=2\zeta_\Lambda(i/2)=-i\eta_1$。Legendre 关系 $i\eta_1-\eta_2=2\pi i$ 给 $2i\eta_1=2\pi i$，所以 $\eta_1=\pi,\eta_2=-i\pi$。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

固定非格点 $v$，令 $F_v(u)=\sigma(u+v)\sigma(u-v)/[\sigma(u)^2\sigma(v)^2]$。在 $u$ 平移 $\omega_i$ 时，两处分子因子与两处分母因子均乘指数 $e^{\eta_i(2u+\omega_i)}$，负号均两次相消，故双周期。奇性给 $F_v$ 关于 $u$ 偶，且原点主部 $-u^{-2}$，没有一次极点，因为分子零点处趋到 $-\sigma(v)^2$ 而分母主项为 $u^2\sigma(v)^2$。其余极点仅是这些格点平移，所以 $F_v+\wp(u)$ 全纯双周期为常数；取 $u=v$ 时 $F_v(v)=0$，常数 $\wp(v)$。即 $\wp(v)-\wp(u)=F_v(u)$。让 $v\to u$（$u$ 非格点）并将两边除以 $v-u$，由于 $\sigma(u-v)/(v-u)\to-\sigma'(0)=-1$，得 $\wp'(u)=-\sigma(2u)/\sigma(u)^4$。

</div>
<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

固定 $v,2v\notin\Lambda$。$A(u)=\zeta_\Lambda(u+v)-\zeta_\Lambda(u)-\zeta_\Lambda(v)$ 因准周期常数抵消而双周期，在 $u=0,-v$ 的主部分别为 $-1/u,1/(u+v)$。比较 $B(u)=(\wp'(u)-\wp'(v))/(2(\wp(u)-\wp(v)))$：原点 Laurent 展开给 $B=-1/u+O(u)$；分母只在 $\pm v$ 有简单零点，$v$ 处分子亦零故可去，在 $-v$ 处第95章展开给 $B=1/(u+v)+O(u+v)$。因此 $A-B$ 双周期无极点，且原点极限零，必恒为零。也即 ζ 加法公式。令 $v\to h_i=\omega_i/2$，当 $\wp(u)\ne e_i$ 时两边函数连续；利用 $\wp'(h_i)=0,\zeta_\Lambda(h_i)=\eta_i/2$，得 $\zeta_\Lambda(u+h_i)-\zeta_\Lambda(u)-\eta_i/2=\wp'(u)/(2(\wp(u)-e_i))$，并作为亚纯等式延拓。

</div>
<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

在双边指数级数 $i\theta_1(w|\tau)=\sum_{n\in\mathbb Z}(-1)^n e^{i\pi\tau(n+1/2)^2}e^{i(2n+1)w}$ 中，$w\mapsto w+\pi$ 直接乘 $-1$；$w\mapsto w+\pi\tau$ 时二次指数的幂 $(n+1/2)^2+2n+1=(n+3/2)^2-1$，改指标 $m=n+1$，系数乘 $-1$，空间指数另乘 $e^{-2iw}$，故得 $-e^{-i\pi\tau-2iw}$。令候选 $F(z)=\omega_1 e^{\eta_1z^2/(2\omega_1)}\theta_1(\pi z/\omega_1|\tau)/(\pi\theta_1'(0|\tau))$。平移 $\omega_1$ 的乘子直接为 $-e^{\eta_1(z+\omega_1/2)}$；平移 $\omega_2$ 的指数为 $\eta_1\omega_2 z/\omega_1+\eta_1\omega_2^2/(2\omega_1)-i\pi\tau-2\pi iz/\omega_1$，Legendre 关系使其恰 $\eta_2(z+\omega_2/2)$。所以两乘子等于 σ 的准周期。theta 乘积给 $F$ 零点正为晶格简单零点，因而 $F/\sigma$ 全纯双周期，必常数；原点导数皆一，常数为一。

</div>
<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

对 σ 的 theta 表达取对数导数，$\zeta_\Lambda(z)=\eta_1 z/\omega_1+(\pi/\omega_1)(\theta_1'(\pi z/\omega_1)/\theta_1(\pi z/\omega_1))$。若 $\theta_1(w)=a w+b w^3+\cdots$，其对数导数为 $1/w+2bw/a+\cdots$。由 ζ 的线性项为零，得 $\eta_1=-(\pi^2/(3\omega_1))\,\theta_1'''(0)/\theta_1'(0)$。从乘积将 $\theta_1'(0)w$ 提出，余下对数的 $w^2$ 系数是 $-1/6+4\sum q^{2n}/(1-q^{2n})^2$，因 $\sin w/w$ 贡献第一项，而 $\cos2w=1-2w^2+\cdots$ 给后续各项。局部一致收敛的尾对数允许逐项读系数。此系数等于 $b/a$，因此 $\theta_1'''/\theta_1'=-1+24\sum Q^n/(1-Q^n)^2$，$Q=q^2$。展开各项为 $\sum_{k\ge1} kQ^{nk}$，换序使系数为 $\sigma_1(j)$，故该导数比等于 $-E_2(\tau)$。于是 $\eta_1=\pi^2E_2(\tau)/(3\omega_1)$，Legendre 关系再给 $\eta_2=\tau\eta_1-2\pi i/\omega_1$。

</div>
<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

方形晶格 $\Lambda=\mathbb Z+i\mathbb Z$ 满足 $i\Lambda=\Lambda$。上一章的伸缩公式给 $\zeta_\Lambda(iz)=-i\zeta_\Lambda(z)$，故 $\eta_2=-i\eta_1$；Legendre 式给 $2i\eta_1=2\pi i$，所以 $\eta_1=\pi,\eta_2=-i\pi$。此时 $\omega_1=1,\tau=i$，公式 $\eta_1=(\pi^2/3)E_2(i)$ 即得 $E_2(i)=3/\pi$。一般完整周期下 Legendre 关系是 $\eta_1\omega_2-\eta_2\omega_1=2\pi i$，若误令 $\eta_2=\tau\eta_1$，左端将为零，与格胞内部 ζ 留数一矛盾。因此必须含非齐次项 $-2\pi i/\omega_1$。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

每个 $-t$ 模格点恰有一个求和项出极点，在该点的主部是 $(z+t)^{-2}$；$m^2\wp(mz)$ 有相同主部，亦无一阶项。因此其差是整个复平面上的全纯双周期函数，由基本平行四边形紧致性与 Liouville 定理为常数 $c_m$。

又令 $Z=\sum_t\zeta(z+t)-m\zeta(mz)$。两边的简单极点留数皆为 $1$，故 $Z$ 整；并有 $Z'=-c_m$。在 $z$ 增加 $\omega_i$ 时，第一项增加 $m^2\eta_i$，第二项也增加 $m\cdot m\eta_i$，故 $Z$ 有周期 $\omega_i\ne0$。从 $Z(z+\omega_i)-Z(z)=-c_m\omega_i=0$ 得 $c_m=0$。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

用上题 $Z'\equiv0$，并令 $z\to0$。零扭点的 $\zeta(z)$ 与 $m\zeta(mz)$ 主部均为 $1/z$，二者常数项均为零，故 $Z=L_m=\sum_{t\ne0}\zeta(t)$。

写 $t=(j\omega_1+k\omega_2)/m$，令 $\bar j,\bar k\in\{0,\dots,m-1\}$ 为 $-j,-k$ 的代表，设 $t'$ 对应 $(\bar j,\bar k)$。有
$$
t+t'=\mathbf1_{j>0}\omega_1+\mathbf1_{k>0}\omega_2,
\quad
\zeta(t)+\zeta(t')=\mathbf1_{j>0}\eta_1+\mathbf1_{k>0}\eta_2.
$$
反号置换保留非零扭点集合，两个指示量分别取 $1$ 共 $m(m-1)$ 次，因此
$$
L_m=\frac{m(m-1)}2(\eta_1+\eta_2).
$$

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

每个模格点的扭点反号处，分子 $\prod_t\sigma(z+t)$ 恰有一个简单零点，而 $\sigma(mz)$ 也恰有一个简单零点。因此比值延拓为整个复平面上的无零全纯函数 $F$。由 $\sigma'/\sigma=\zeta$，
$$
F'/F=\sum_t\zeta(z+t)-m\zeta(mz)=L_m.
$$
故 $F(z)=F(0)e^{L_mz}$；利用 $\sigma(z)=z+O(z^5)$，有
$$
F(0)=\lim_{z\to0}\frac{\sigma(z)}{\sigma(mz)}\prod_{t\ne0}\sigma(z+t)
=\frac1m\prod_{t\ne0}\sigma(t).
$$
故得到所求乘积恒等式。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

展开 $\sum_t\wp(z+t)=m^2\wp(mz)$，其中 $\wp(z)=z^{-2}+3G_4z^2+5G_6z^4+O(z^6)$。常数项给 $S_1=\sum_{t\ne0}\wp(t)=0$，二次项给 $\sum_{t\ne0}\wp''(t)=6G_4(m^4-1)$，四次项给 $\sum_{t\ne0}\wp''''(t)=120G_6(m^6-1)$。

写 $S_r=\sum_{t\ne0}\wp(t)^r$、$N=m^2-1$。由 $\wp''=6\wp^2-g_2/2$ 与 $g_2=60G_4$，
$$
6S_2-Ng_2/2=6G_4(m^4-1),
\qquad S_2=G_4(m^4+5m^2-6).
$$
再微分两次并代入 $\wp'^2=4\wp^3-g_2\wp-g_3$，
$$
\wp''''=12(\wp'^2+\wp\wp'')=120\wp^3-18g_2\wp-12g_3.
$$
故 $120S_3-18g_2S_1-12g_3N=120G_6(m^6-1)$。因 $g_3=140G_6$ 且 $S_1=0$，
$$
S_3=G_6(m^6-1)+14G_6(m^2-1)=G_6(m^6+14m^2-15).
$$

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

代 $m=2$ 得 $S_1=0,\ S_2=30G_4=g_2/2,\ S_3=105G_6=3g_3/4$。三半周期值为 $x^3-g_2x/4-g_3/4$ 的三根，故和为零、两两乘积和为 $-g_2/4$、积为 $g_3/4$。平方和于是为 $-2(-g_2/4)=g_2/2$；各根满足 $x^3=g_2x/4+g_3/4$，求和给 $3g_3/4$，一致。

代 $m=3$，有八个非零扭点，$S_1=0,\ S_2=120G_4=2g_2,\ S_3=840G_6=6g_3$。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

令 $x=\wp(z)$、$y=\wp'(z)$、$P=4x^3-g_2x-g_3$。倍角加法式取极限得到
$$
\wp(2z)=-2x+\frac14\frac{(6x^2-g_2/2)^2}{P}
=\frac{x^4+g_2x^2/2+2g_3x+g_2^2/16}{P}.
$$
若 $\wp(mz)=R_m(x)$，微分得 $\wp'(mz)=R_m'(x)y/m$。以 $mz,z$ 代入加法式并用 $y^2=P$，
$$
R_{m+1}(x)=-R_m(x)-x+
\frac P4\left(\frac{R_m'(x)/m-1}{R_m(x)-x}\right)^2.
$$
当 $m\ge2$ 时，$z\to0$ 给 $\wp(mz)/\wp(z)\to m^{-2}\ne1$，故 $R_m(x)-x$ 不恒为零。归纳得到有理函数，在加法式分母非零的开集上成立，再由亚纯恒等定理延拓。两个有理式若复合 $\wp$ 相等，由 $\wp$ 非常值的开映射性质便必相同。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

当 $z\to0$ 时，$x=z^{-2}+O(z^2)$，而
$$
R_m(x)=\wp(mz)=m^{-2}z^{-2}+O(z^2)=m^{-2}x+O(z^2).
$$
由于 $xz^2\to1$，最后余项为 $O(1/x)$。函数 $R_m$ 是有理函数，因此沿趋向无穷的这些值已可判定其无穷点 Laurent 最高项：恰为 $x/m^2$，并且常数项为零。无穷点是一阶极点，首项系数 $1/m^2$。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

$\wp(mz)$ 在各模格点扭点 $t$ 恰有二阶极点。非零扭点的 $\wp(t)$ 为有限值。由 $\wp$ 的二对一性质，有限值的所有原像为 $t,-t$（重数计），因此这些轨道正好对应 $R_m$ 的所有有限极点。若 $t\ne-t$，则 $\wp'(t)\ne0$，复合有理函数的极点阶仍是二；若 $t=-t$，则为非零半周期，其局部坐标 $\wp(z)-\wp(t)$ 恰为二阶零点，故 $R_m$ 的极点只是一阶。

奇数 $m$ 下非零扭点中无半周期，故有 $(m^2-1)/2$ 个二阶极点。偶数 $m$ 下有三个非零半周期，故有三个一阶极点和 $(m^2-4)/2$ 个二阶极点。两种情形总有限极点阶均为 $m^2-1$，即约分后的分母次数。无穷点一阶极点给分子次数 $m^2$。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

由复合关系
$$
R_m(R_n(\wp(z)))=\wp(mnz)=R_{mn}(\wp(z)),
$$
及有理表示唯一性得 $R_m\circ R_n=R_{mn}$。按上一题的极点阶，首一分母正是
$$
Q_m(x)=\prod_{t\ne0}(x-\wp(t)).
$$
反号二元轨道产生两个同因子，非零半周期只产生一个，故没有遗漏或多余因子。令 $N=m^2-1$、$a_t=\wp(t)$。Vieta 和第98章给
$$
[x^{N-1}]Q_m=-\sum a_t=0,\quad
[x^{N-2}]Q_m=\frac{(\sum a_t)^2-\sum a_t^2}{2}
=-\frac{g_2}{120}(m^4+5m^2-6).
$$
这两个系数无需实际执行有理递推即可求出。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

$m=2$ 的三个非零扭点皆为半周期，首一分母 $Q_2=x^3-g_2x/4-g_3/4$。倍角式的分子分母同除以 $4$，约分后无遗漏极点，故首一分母对应分子最高项为 $x^4/4$。

$m=3$ 时非零扭点共八个，无非零反号固定点，故正好四个不同的二阶极点，分母次数八、分子次数九。代 $m=3$ 入上题系数，得到
$$
Q_3(x)=x^8+0x^7-g_2x^6+\text{次数至多五的多项式}.
$$
分子最高项相应为 $x^9/9$。

</div>
