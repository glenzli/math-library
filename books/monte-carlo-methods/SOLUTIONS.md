# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解**　直接积分得 $I=a+b/2$。若 $U$ 均匀，则
$$
f(U)-I=b(U-\tfrac12),\qquad
f(1-U)-I=-b(U-\tfrac12).
$$
由例题 1.5 算出的二阶中心矩，$\mathbb E[(U-\tfrac12)^2]=1/12$，所以 $\sigma^2=b^2/12$，$c=-b^2/12$。由命题 1.4，
$$
\operatorname{Var}(M_{2m})=\frac{b^2}{24m},\qquad
\operatorname{Var}(A_m)=0.
$$
事实上，每一对的平均都等于 $a+b/2$，不依赖于起点。当 $b=0$ 时，两种估计都精确；当 $b\ne0$ 时，普通估计的方差为正，配对将其降为零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解**　由 1.1 节的均匀分布期望公式，$I=t$。由于 $f_t(U)^2=f_t(U)$，单个函数值的方差为 $t(1-t)$。两个函数值的乘积为 $1$，当且仅当 $U\le t$ 且 $1-U\le t$，也就是 $1-t\le U\le t$。该区间在 $t<1/2$ 时为空，在 $t=1/2$ 时只有一个点，因而事件概率为 $\max\{2t-1,0\}$。由命题 1.4，
$$
c=\max\{2t-1,0\}-t^2
=\begin{cases}
-t^2,&0\le t\le 1/2,\\
-(1-t)^2,&1/2<t\le1.
\end{cases}
$$
所以恰在 $0<t<1$ 时配对严格降低方差。进一步，
$$
\operatorname{Var}(A_m)
=\frac{t(1-t)+c}{2m}
=\frac1{2m}
\begin{cases}
t(1-2t),&0\le t\le 1/2,\\
(1-t)(2t-1),&1/2<t\le1.
\end{cases}
$$
估计无偏，故以概率一等于积分值当且仅当它的方差为零，即 $t\in\{0,1/2,1\}$。特别地，$t=1/2$ 时除去概率为零的中点，一对中恰有一个函数值为 $1$，所以对平均值几乎必然为 $1/2$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解**　函数 $s,d$ 都可测，且
$$
s(x)^2+d(x)^2=\frac{f(x)^2+f(1-x)^2}{2},
$$
故它们都平方可积。由定义，$s(1-x)=s(x)$ 而 $d(1-x)=-d(x)$。根据 1.2 节的反射分布计算，$1-U$ 与 $U$ 同分布，因此
$$
\mathbb E[d(U)]=\mathbb E[d(1-U)]=-\mathbb E[d(U)],
$$
从而 $\mathbb E[d(U)]=0$。同理，$\mathbb E[s(U)d(U)]=-\mathbb E[s(U)d(U)]$，所以乘积期望为零，协方差也为零。

记 $v_s=\operatorname{Var}(s(U))$、$v_d=\operatorname{Var}(d(U))$。由于 $f=s+d$ 且协方差为零，$\operatorname{Var}(f(U))=v_s+v_d$。另一方面，反对偶估计的每个 $Y_i$ 恰好是 $s(U_i)$。将命题 1.2 分别用于 $s$ 的 $m$ 个独立起点和 $f$ 的 $2m$ 个独立点，得到
$$
\operatorname{Var}(A_m)=\frac{v_s}{m},\qquad
\operatorname{Var}(M_{2m})=\frac{v_s+v_d}{2m}.
$$
因此，配对严格降方差当且仅当 $v_d>v_s$，两种方差相等当且仅当 $v_d=v_s$。配对估计的方差为零当且仅当 $v_s=0$，也就是 $s$ 在 $[0,1]$ 上几乎处处为常数。由于 $\mathbb E[d(U)]=0$，该常数必为 $I$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解**　令 $z=U-\tfrac12$。练习 1.3 中的两个部分分别是 $s(U)=z^2$ 和 $d(U)=\lambda z$。由例题 1.5 的中心矩计算，
$$
v_s=\frac1{180},\qquad v_d=\frac{\lambda^2}{12}.
$$
据练习 1.3，配对严格降方差当且仅当 $|\lambda|>1/\sqrt{15}$，不变当且仅当 $|\lambda|=1/\sqrt{15}$，严格增大当且仅当 $|\lambda|<1/\sqrt{15}$。

先取等方差的正参数 $\lambda=1/\sqrt{15}$。记 $X=f_\lambda(U)=z^2+\lambda z$、$Z=f_\lambda(1-U)=z^2-\lambda z$。当 $z\le0$ 时，$X\le z^2\le1/4$；当 $z\ge0$ 时，$Z\le z^2\le1/4$。因此 $\{X>1/4\}$ 要求 $z>0$，$\{Z>1/4\}$ 要求 $z<0$，两事件不可能同时发生。但在 $z=1/2$ 处，$X=1/4+\lambda/2>1/4$，由连续性，靠近右端点的一段正长度区间都满足 $X>1/4$。所以第一个事件有正概率；由 $X,Z$ 同分布，第二个也有正概率。交概率为零而两个概率的乘积为正，故 $X,Z$ 不独立。

改取 $\lambda=-1/\sqrt{15}$ 只会交换 $X,Z$ 的表达式，结论不变。由命题 1.4，等方差时对内协方差为零。这两个参数都说明，协方差为零并不意味着独立。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解**　记 $\tau^2=\operatorname{Var}(Y_1)$。由命题 1.4 的证明，$Y_1,\ldots,Y_m$ 相互独立、同分布，均值都是 $I$，且 $\operatorname{Var}(A_m)=\tau^2/m$。把 $Y_i-I$ 写成 $(Y_i-A_m)+(A_m-I)$，再利用 $\sum_{i=1}^m(Y_i-A_m)=0$，得
$$
\sum_{i=1}^m(Y_i-I)^2
=\sum_{i=1}^m(Y_i-A_m)^2+m(A_m-I)^2.
$$
左边的期望是 $m\tau^2$。右边最后一项的期望是 $m\operatorname{Var}(A_m)=\tau^2$，因为 $A_m$ 无偏。因此
$$
\mathbb E[T]
=\frac{m\tau^2-\tau^2}{m(m-1)}
=\frac{\tau^2}{m}=\operatorname{Var}(A_m).
$$

这里可以作为独立观测使用的是 $m$ 个对平均值，而不是每对拆开后的 $2m$ 个函数值。若把后者当成独立观测，普通估计的方差公式会给出 $\sigma^2/(2m)$，遗漏命题 1.4 中的 $c/(2m)$。例如，例题 1.7 的两个对内函数值总是相同，忽略这个协方差会把真实方差低估一半。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 对 $0\le t\le 1$，$q$ 的累积分布函数是
$$
F(t)=\int_0^t (1/2+x)\,dx=\frac{t+t^2}{2}.
$$
它严格递增，从 $0$ 变到 $1$。解 $F(X)=U$，得到 $X=(\sqrt{1+8U}-1)/2$。由于 $X$ 在 $[0,1]$ 内，且对 $0\le t\le 1$ 有
$$
\mathbb P(X\le t)=\mathbb P(U\le F(t))=F(t),
$$
所以 $X$ 的密度确实是 $q$。取相互独立的均匀随机数并分别变换，就得到独立的点。

这里 $I=5/2$，而 $q\ge 1/2$，所以满足命题 2.3 的覆盖条件。利用 $f=3q-1/2$，得到
$$
M_q=\int_0^1\left(9q(x)-3+\frac{1}{4q(x)}\right)\,dx
=6+\frac14\ln 3.
$$
故重要性抽样的方差为 $(\ln 3-1)/(4n)$。均匀抽样的方差为
$$
\frac1n\int_0^1\left(1+3x-\frac52\right)^2\,dx=\frac{3}{4n}.
$$
又因为 $\ln 3=\int_{1/2}^{3/2}dt/t<2$，重要性抽样的方差小于 $1/(4n)$，因而比均匀抽样的方差小。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 当 $\alpha>-1$ 时，$\int_0^1 x^\alpha\,dx=1/(\alpha+1)$，故 $q_\alpha$ 是概率密度。它几乎处处为正，覆盖 $f$。由命题 2.3，每个参数下的估计都无偏，均值为 $I=\int_0^1\sqrt{x}\,dx=2/3$。

其二阶矩为
$$
M_{q_\alpha}=\frac1{\alpha+1}\int_0^1 x^{1-\alpha}\,dx.
$$
当 $\alpha\ne 2$ 时，从 $\varepsilon$ 积到 $1$ 的幂积分是 $(1-\varepsilon^{2-\alpha})/(2-\alpha)$；当 $\alpha=2$ 时，它是 $-\ln\varepsilon$。令 $\varepsilon$ 趋于零，可见方差恰在 $-1<\alpha<2$ 时有限。在此范围内，
$$
\operatorname{Var}(\widehat I_{q_\alpha,n})
=\frac1n\left(\frac1{(\alpha+1)(2-\alpha)}-\frac49\right).
$$
当 $\alpha\ge 2$ 时，方差为 $+\infty$。在有限的范围内，由
$$
(\alpha+1)(2-\alpha)=\frac94-\left(\alpha-\frac12\right)^2
$$
可知，方差恰在 $\alpha=1/2$ 时为零。这时的密度几乎处处等于 $\tfrac32\sqrt{x}$，正是命题 2.6 给出的 $f/I$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 写 $p=\int_A q(x)\,dx$。两段都有正长度，且 $q$ 几乎处处为正，所以 $0<p<1$。这里 $I=1/3$。由命题 2.3，$M_q=\int_A 1/q(x)\,dx$，积分时可去掉 $q=0$ 的零长度集合。若 $M_q$ 有限，对 $A$ 上的 $\sqrt q$ 和 $1/\sqrt q$ 使用柯西–施瓦茨不等式，得到
$$
\frac19=\left(\int_A 1\,dx\right)^2
\le \left(\int_A q(x)\,dx\right)\left(\int_A\frac{dx}{q(x)}\right)
=pM_q.
$$
若 $M_q$ 无穷，该不等式也成立。因此
$$
\operatorname{Var}(\widehat I_{q,n})\ge \frac1{9n}\left(\frac1p-1\right).
$$

给定任意 $p\in(0,1)$，令 $q$ 在 $A$ 上等于 $3p$，在 $B$ 上等于 $\tfrac32(1-p)$。它在两段上分配的概率分别为 $p$ 和 $1-p$，而且 $M_q=1/(9p)$，恰好达到这个下界。令 $p$ 趋近于 $1$，方差趋于零，所以方差下确界为零；但每个允许的 $p$ 都小于 $1$，方差严格大于零，故不能取到。

若要求抽到 $B$ 的概率至少为 $\eta$，则 $p\le 1-\eta$。下界随 $p$ 增大而减小，故最小值在 $p=1-\eta$ 时取得，为 $\eta/[9n(1-\eta)]$。达到它的一个密度在 $A$ 上等于 $3(1-\eta)$，在 $B$ 上等于 $3\eta/2$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 记 $L=\int_0^1 |f(x)|\,dx=a+b$，所求积分为 $I=a-b$。覆盖 $f$ 与覆盖 $|f|$ 是同一条件，而且对这两个被积函数，命题 2.3 中的二阶矩都是 $M_q=\int_{S_q}f(x)^2/q(x)\,dx$。

将命题 2.6 用于非负函数 $|f|$。由于 $L>0$，其估计量方差 $(M_q-L^2)/n$ 的最小值为零，且恰在 $q=|f|/L$ 几乎处处时取到。因而对原函数 $f$，同样的密度使 $M_q$ 最小，最小方差为
$$
\frac{L^2-I^2}{n}=\frac{(a+b)^2-(a-b)^2}{n}=\frac{4ab}{n}.
$$
由于 $a,b>0$，这个最小值严格为正。

在达到最小值的密度下，$\{f=0\}$ 的抽样概率为零。抽到 $\{f>0\}$ 时，加权值为 $L$，这一区域的概率为 $\int_{\{f>0\}} |f(x)|\,dx/L=a/L$；抽到 $\{f<0\}$ 时，加权值为 $-L$，相应概率为 $b/L$。改变密度在零长度集合上的取值，不改变这些结论。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 由于 $v_X>0$，命题 3.3 给出 $b_\star=-3/4$，最小方差为
$$
\frac1n\left(9-\frac{(-3)^2}{4}\right)=\frac{27}{4n}.
$$
按命题 3.2，取 $b$ 后的方差比普通平均的方差多 $(4b^2+6b)/n$。要严格降低方差，就要 $2b(2b+3)<0$，即 $-3/2<b<0$；两个端点都只给出与普通平均相同的方差。取 $b=1$ 时，方差是 $(9+6+4)/n=19/n$，比普通平均的 $9/n$ 更大。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 当 $0<p<1$ 时，$\theta=p\mu_1+(1-p)\mu_0$，且 $v_X=p(1-p)>0$。由于 $XY$ 在 $A$ 上等于 $Y$，在 $A^c$ 上等于零，
$$
c=p\mu_1-p\theta=p(1-p)(\mu_1-\mu_0).
$$
因此命题 3.3 给出 $b_\star=\mu_1-\mu_0$。在 $A$ 上，$\theta+b_\star(X-p)=\theta+b_\star(1-p)=\mu_1$；在 $A^c$ 上，同一表达式等于 $\theta-b_\star p=\mu_0$。所以单次校正后的中心化输出，在两部分分别为 $Y-\mu_1$ 和 $Y-\mu_0$。分两部分取平方的期望，再按命题 3.2 的独立平均计算除以 $n$，得到最小方差
$$
\frac{p s_1^2+(1-p)s_0^2}{n}.
$$
两部分的权重都为正，故达到零方差当且仅当两部分的条件方差都为零，即 $Y$ 在每一部分内分别几乎必然为常数，两个常数可以不同。

若 $p=0$ 或 $p=1$，则 $X=p$ 几乎必然成立。按命题 3.3 的退化情形，任意系数都只给出普通平均，方差为 $\operatorname{Var}(Y)/n$。不必定义零概率事件上的条件均值。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 这里 $\mu=0$、$\theta=1$。由 $X_i^2=1$，有 $X_iY_i=2+X_i$，故同批系数为 $B=2+\bar X$。于是
$$
\bar Y-B\bar X=1-\bar X^2.
$$
两个 $X_i$ 独立，均值为零，方差为 $1$，因此 $\mathbb E\bar X^2=1/2$。估计均值为 $1/2$，偏差为 $-1/2$。

交换系数的来源以后，
$$
W_1=1+2X_1-(2+X_2)X_1=1-X_1X_2,\qquad
W_2=1-X_1X_2.
$$
独立性给出 $\mathbb E[X_1X_2]=0$，而 $(X_1X_2)^2=1$，故平均 $(W_1+W_2)/2$ 的均值为 $1$，方差为 $1$。每个系数虽然独立于自己所校正的那一对观测，但两个校正量都用到了两对数据。它们实际上是同一个非恒定随机量，协方差为 $1$，不能按独立观测把方差再除以 $2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 由命题 3.3，$b_\star=2$，单次输出的最小方差为 $5-4=1$。题设的系数均方误差有限，所以 $\mathbb E B_m^2<\infty$；两批样本又相互独立，可以用命题 3.7。把正式样本数 $12-m$ 代入，得方差
$$
V(m)=\frac{1+4/m}{12-m}=\frac{m+4}{m(12-m)}.
$$
在允许的范围内，分母为正，并且
$$
V(m)-\frac14=\frac{(m-4)^2}{4m(12-m)}.
$$
故唯一最优的分配是 $m=4$、正式样本数为 $8$，方差为 $1/4$，小于直接用 $12$ 对作普通平均的 $5/12$。若取 $m=10$，方差是 $(1+4/10)/2=7/10$，反而高于 $5/12$。此时系数拟合的均方误差虽比 $m=4$ 时小，留下的正式样本却太少。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 两个先导横坐标几乎必然不同。和例 3.6 中一样，样本比值化为两点斜率。若两个横坐标同号，两个 $Y$ 值相同，故 $B=0$；若异号，记它们的绝对值为 $u,v$，则 $B=1/(u+v)$。异号有两种次序，每种次序在 $(0,1)^2$ 上给出密度 $1/4$。因此对 $k=1,2$，
$$
\mathbb E|B|^k=\frac12\int_0^1\int_0^1\frac{dv\,du}{(u+v)^k}.
$$
当 $k=1$ 时，在三角形 $0<v<u<1$ 上，被积函数不超过 $1/u$。先对 $v$ 积分，结果不超过 $1$；另一半区域由对称性得到相同的界，故一阶绝对矩有限。当 $k=2$ 时，在同一三角形上，被积函数至少为 $1/(4u^2)$。先对 $v$ 积分，再对 $u$ 积分，得到下界 $\frac14\int_0^1du/u=\infty$。所以二阶矩无穷。

正式样本与先导样本独立，且 $\mathbb E|B|<\infty$，故命题 3.7 的一阶矩结论适用，估计无偏，均值为 $\theta=1/2$。另一方面，$\mu=0$，正式样本满足 $\mathbb E\bar X^2=1/(3n)>0$。由独立性对非负量逐次取期望，$\mathbb E[(B\bar X)^2]=\infty$。若 $\bar Y-B\bar X$ 有有限方差，它就有有限二阶矩；而 $\bar Y$ 有界，两者之差 $B\bar X$ 也应有有限二阶矩，矛盾。因此估计虽无偏，方差却无穷。

若预先取定 $0<M<\infty$ 并截断，所得系数只依赖先导样本，且二阶矩有限。命题 3.7 此时保证估计仍然无偏，而且方差有限；这并不保证方差低于普通平均。

</div>
