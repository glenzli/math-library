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
