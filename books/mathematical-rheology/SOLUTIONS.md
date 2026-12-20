# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由命题 1.5，令 $B=S/E$，$r=e^{-2\,\text{s}/\tau}$。正参数保证 $B>0$、$0<r<1$。两次读数满足
$$
B(1-r)=0.006,\qquad B(1-r^2)=0.009.
$$
第二式除以第一式，得到 $1+r=1.5$，故 $r=1/2$、$B=0.012$。于是
$$
E=20\,\text{kPa},\qquad
\tau=\frac{2}{\ln 2}\,\text{s},\qquad
\eta=\frac{40}{\ln 2}\,\text{kPa}\cdot\text{s}.
$$
这组数为正，代回两个读数方程均成立；反过来，任一符合要求的正参数都必须给出同一个 $r$ 和 $B$，从而给出同一个 $\tau$ 和 $E$，所以解唯一。六秒时的指数因子为 $r^3$，应变为 $0.012(1-1/8)=0.0105$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 记 $\tau=\eta/E$。由命题 1.5，在 $0<t<T$，
$$
\varepsilon_{\mathrm{KV}}(t)=\frac{S}{E}(1-e^{-t/\tau}),
\qquad
\varepsilon_{\mathrm{M}}(t)=\frac{S}{E}+\frac{S}{\eta}t.
$$
因此接通时的应变跳量分别是 $0$ 和 $S/E$。

对 Kelvin–Voigt，记 $e_T=\frac{S}{E}(1-e^{-T/\tau})$。在宽度为 $h$ 的卸载斜坡上，应力绝对值不超过 $S$。从 $e_T$ 出发，用起点移到 $T$ 的式 (1.1)，斜坡末值与 $e_T$ 的差的绝对值不超过
$$
|e_T|(1-e^{-h/\tau})+\frac{Sh}{\eta}.
$$
此界趋于零，所以卸载没有应变跳量。卸载后的方程是 $\dot\varepsilon+\varepsilon/\tau=0$，右初值是 $e_T$，故 $t>T$ 时 $\varepsilon_{\mathrm{KV}}(t)=e_T e^{-(t-T)/\tau}$，最终趋于零。

对 Maxwell，卸载前弹簧应变为 $S/E$，黏壶已积下应变 $ST/\eta$。由定义 1.1，黏壶在卸载斜坡内的应变改变量不超过 $Sh/\eta$，所以它没有跳量。弹簧应力转为零，故总应变在 $T$ 的跳量为 $-S/E$。卸载后黏壶应力也为零，应变不再改变，因此 $t>T$ 时 $\varepsilon_{\mathrm{M}}(t)=ST/\eta$，最终也保留这一数值。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由定义 1.1 的串联规则，原总应变为 $\varepsilon_-=b+p/E$。在宽度 $h$ 的斜坡内，给定的应变速率是 $(A-\varepsilon_-)/h$。由命题 1.2 和式 (1.1)，斜坡上的应力为
$$
\sigma(t)=p e^{-t/\tau}
+\frac{E(A-\varepsilon_-)}{h}\int_0^t e^{-(t-u)/\tau}\,du,
\qquad 0\le t\le h.
$$
因积分不超过 $t$，应力绝对值不超过 $|p|+E|A-\varepsilon_-|$，此界与 $h$ 无关。由命题 1.4 证明中的黏壶积分估计，斜坡末值的极限仍为 $b$。所以弹簧在接通后的应变为 $A-b$，应力跳量为
$$
[\sigma]=E(A-b)-p=E(A-\varepsilon_-).
$$

保持段上 $\dot\varepsilon=0$，由命题 1.2 和式 (1.1)，
$$
\sigma(t)=E(A-b)e^{-t/\tau},
\qquad
\varepsilon_{\mathrm{d}}(t)=A-\frac{\sigma(t)}{E}
=A-(A-b)e^{-t/\tau}.
$$
若 $p=A=0$ 而 $b\ne0$，则 $\sigma(t)=-Eb e^{-t/\tau}$，在每个有限的 $t>0$ 都不为零。原先零应力时总应变是 $b$，把总应变夹回零并不是一次零幅值的操作。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 在各光滑段，命题 1.2 给出 $\sigma_h=E\varepsilon_h+\eta\dot\varepsilon_h$。取 $0<h<T$。弹簧应力在 $h$ 以后就是 $EA$，所以它的加权积分与 $EA\int_0^T w(t)\,dt$ 的差为
$$
EA\int_0^h w(t)\bigl(g(t/h)-1\bigr)\,dt.
$$
由于 $w$ 和 $g-1$ 在各自的闭区间上连续有界，这个差的绝对值不超过 $h$ 乘以一个与 $h$ 无关的常数，故趋于零。

黏壶只在接通段有应变速率。换元 $u=t/h$，得到它的加权应力积分
$$
\eta A\int_0^1 w(hu)g'(u)\,du.
$$
由 $w$ 在零处连续，$\sup_{0\le u\le1}|w(hu)-w(0)|$ 趋于零。把 $w(hu)$ 换为 $w(0)$ 所产生的误差，绝对值不超过这个上确界乘以 $|\eta A|\int_0^1|g'(u)|\,du$，因而也趋于零。再由微积分基本定理，$\int_0^1g'(u)\,du=g(1)-g(0)=1$，故黏壶项的极限为 $\eta A w(0)$。

对每个固定的 $t>0$，只要 $h<t$，就有 $\sigma_h(t)=EA$。若先取这个逐点极限再积分，只会得到弹簧项。例如取 $A\ne0$、$w\equiv1$，就会漏掉非零的 $\eta A$。越来越短的接通区间仍可以贡献有限的积分。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 命题 1.5 给出误差
$$
\left|\varepsilon_\eta(t)-\frac{S}{E}\right|
=\frac{S}{E}e^{-Et/\eta}.
$$
对固定的 $\eta>0$，误差随 $t$ 增大而减小。在 $t\ge\delta$ 上，其上确界是 $(S/E)e^{-E\delta/\eta}$，它随 $\eta\downarrow0$ 趋于零。在 $0<t\le T$ 上则不同：任意固定的 $\eta>0$ 下，误差在 $t\downarrow0$ 时趋于 $S/E$，且从不超过这一数值。因此整个区间上的误差上确界始终是 $S/E$，不能趋于零。

先令 $t\downarrow0$，每个正 $\eta$ 的元件都读到零；先令 $\eta\downarrow0$，每个固定的 $t>0$ 都读到 $S/E$。于是
$$
\lim_{\eta\downarrow0}\lim_{t\downarrow0}\varepsilon_\eta(t)=0,
\qquad
\lim_{t\downarrow0}\lim_{\eta\downarrow0}\varepsilon_\eta(t)=\frac{S}{E}.
$$
直接去掉黏壶得到的纯弹簧服从 $\sigma=E\varepsilon$，应力一跳，应变就跳。这个接通行为不能由正黏度曲线在远离零时刻处的一致收敛推出。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。**　时间常数为 $\tau=2\,\mathrm{s}$。令 $q=e^{-1}$，$C=\eta(0.01\,\mathrm{s}^{-1})=0.06\,\mathrm{MPa}$。每段长 $\tau$，所以按式（2.5），上一段末应力在下一段末留下原值的 $q$ 倍；本段的常速加载另贡献 $\eta v(1-q)$。所有接缝处应变连续，无须另加跳量。逐段得到
$$
\begin{aligned}
\sigma(2\,\mathrm{s})&=C(1-q),\\
\sigma(4\,\mathrm{s})&=qC(1-q),\\
\sigma(6\,\mathrm{s})&=q^2C(1-q)+2C(1-q)
=C(1-q)(q^2+2).
\end{aligned}
$$
最后一段的速率为零，再由式（2.5），
$$
\sigma(t)=C(1-q)(q^2+2)e^{-(t-6\,\mathrm{s})/(2\,\mathrm{s})},
\qquad t\ge 6\,\mathrm{s}.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。**　由式（2.5），$\sigma(b^-)=\eta v(1-e^{-b/\tau})$。在 $b$ 的应变跳量是 $-J$，所以式（2.2）给出 $\sigma(b)=\eta v(1-e^{-b/\tau})-EJ$。由于 $E>0$，使右值为零的 $J$ 唯一：
$$
J=\tau v(1-e^{-b/\tau}).
$$
例题 2.4 给出的平均值不等式适用于 $b/\tau>0$，故 $0<J<vb$。卸载后的应变 $\varepsilon(b)=vb-J$ 仍为正。此后没有应变变化，式（2.4）给出 $\sigma(t)=e^{-(t-b)/\tau}\sigma(b)=0$，对所有 $t\ge b$ 成立。应力清零并不要求总应变清零。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。**　令 $d(s)=\varepsilon_1(s)-\varepsilon_2(s)$。两条历程连续且从零开始，所以命题 2.2 的跳量项为零，且 $d(0)=d(T)=0$。取 $k(s)=Ee^{-(T-s)/\tau}$，则 $k'(s)=k(s)/\tau$。在由两条历程的分段点共同划出的各段上分部积分。由于 $d$ 和 $k$ 连续，内部端点项两两抵消，外端点项则因 $d(0)=d(T)=0$ 而消失。于是
$$
\sigma_1(T)-\sigma_2(T)
=\int_0^T k(s)\dot d(s)\,ds
=-\frac{1}{\tau}\int_0^T k(s)d(s)\,ds\le 0.
$$
若 $d$ 在某处为正，由连续性，它在一段正长度的区间上为正；又因 $k>0$，最后一个积分严格为正。反之，若 $d$ 恒为零，应力差就为零。因此等号恰在两条历程于整个 $[0,T]$ 上相同时成立。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。**　由命题 2.2，误差恰是遗漏时段的积分。核为正，故
$$
\begin{aligned}
|\sigma(t)-\sigma_h(t)|
&\le ME\int_0^{t-h}e^{-(t-s)/\tau}\,ds\\
&=\eta M\bigl(e^{-h/\tau}-e^{-t/\tau}\bigr).
\end{aligned}
$$
若 $t>h$，取应变在 $[0,t-h]$ 上以速率 $M$ 从零增加，之后保持。遗漏时段的速率恒为 $M$，上式取等号；若 $t=h$，无遗漏，零上界也能达到。

对所有 $t\ge h$，误差不超过 $\eta M e^{-h/\tau}$。因此可取
$$
h=\tau\max\{0,\log(\eta M/\delta)\}.
$$
当 $\delta\ge\eta M$ 时，连 $h=0$ 也满足所给容差；否则按上式取正窗长。若读数时刻还不到 $h$，保留从零时刻起的全部历史即可。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。**　三个时段的应变增量依次为 $\tau v,\tau r,\tau s$，所以应变归零等价于 $v+r+s=0$。令 $q=e^{-1}$，逐段使用式（2.5）得到
$$
\sigma(3\tau)=\eta(1-q)(q^2v+qr+s).
$$
由于 $\eta>0$ 且 $0<q<1$，应力归零等价于 $q^2v+qr+s=0$。两条件相减，有 $(1-q^2)v+(1-q)r=0$，故唯一解为
$$
r=-(1+q)v,\qquad s=qv.
$$
此时 $\varepsilon(2\tau)=\tau(v+r)=-q\tau v<0$。第三段是从负应变侧回到零；由式（2.4），随后保持时应力也一直为零。

一般地，若一条连续历程在回零前始终非负，且曾取正值，就把它与恒零历程应用练习 2.3 的比较。两者起点和终点应变相同，但在中间不是同一条历程，故前者在回零时的应力严格小于恒零历程的应力，即严格小于零。因此在所给条件下，两个读数不可能同时归零。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 两条支路的松弛时间分别为 $6/3=2$ 和 $10/5=2$。由命题 3.2，在零预史的应变阶跃下，
$$
G(t)=2+3e^{-t/2}+5e^{-t/2}=2+8e^{-t/2},\qquad
\sigma(t)=-0.02(2+8e^{-t/2}).
$$
这里 $t=0$ 取右值，所以 $\sigma(0^+)=-0.20$，而 $\lim_{t\to\infty}\sigma(t)=-0.04$。

可以换成一条模量为 $8$、黏度为 $16$ 的 Maxwell 支路，因为 $16/8=2$。保留模量为 $2$ 的并联弹簧，替换后的记忆核仍是 $2+8e^{-t/2}$。两模型都具有零预史，题设应变也满足第 3.1 节所引用的第 2.2、2.3 节叠加公式的条件。两模型代入的是同一个核，故斜坡贡献的积分与各阶跃贡献都相等，跳点的右侧应力也相等。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 由命题 3.2，并联弹簧的模量就是长时极限，故 $E_\infty=1$。按命题 3.4，把剩余两项写成
$$
G(t)-1=c_{\mathrm{s}}e^{-\lambda_{\mathrm{s}}t}
+c_{\mathrm{f}}e^{-\lambda_{\mathrm{f}}t},
\qquad 0<\lambda_{\mathrm{s}}<\lambda_{\mathrm{f}},
\qquad c_{\mathrm{s}},c_{\mathrm{f}}>0.
$$
乘以 $e^{t/4}$ 并提取慢项的指数因子，得到
$$
e^{(1/4-\lambda_{\mathrm{s}})t}
\left(c_{\mathrm{s}}+c_{\mathrm{f}}e^{-(\lambda_{\mathrm{f}}-\lambda_{\mathrm{s}})t}\right).
$$
括号趋于 $c_{\mathrm{s}}>0$。若 $\lambda_{\mathrm{s}}>1/4$，整个式子趋于零；若 $\lambda_{\mathrm{s}}<1/4$，整个式子趋于正无穷。因此极限为 $3$ 要求 $\lambda_{\mathrm{s}}=1/4$，并给出 $c_{\mathrm{s}}=3$。

由 $G(0)=8$ 得 $c_{\mathrm{f}}=8-1-3=4$。在 $t=0$ 取右导数，
$$
-\frac{19}{4}=-\frac34-4\lambda_{\mathrm{f}},
$$
故 $\lambda_{\mathrm{f}}=1$。按命题 3.4 的构造，模量是权重，黏度是权重除以衰减率。因此慢支路取 $(E,\eta)=(3,12)$，快支路取 $(E,\eta)=(4,4)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 由命题 3.4，合并相同衰减率后，$F(t)=\sum_{k=1}^m c_k e^{-\lambda_k t}$，其中 $m\ge1$，各权重为正，各衰减率互异。因此 $F(t)>0$。令
$$
p_k(t)=\frac{c_k e^{-\lambda_k t}}{F(t)}.
$$
于是 $p_k(t)>0$，$\sum_k p_k(t)=1$，且 $q(t)=\sum_k p_k(t)\lambda_k$。对 $q=-F'/F$ 求导，有
$$
\begin{aligned}
q'(t)
&=\frac{F'(t)^2-F(t)F''(t)}{F(t)^2}\\
&=q(t)^2-\sum_k p_k(t)\lambda_k^2
=-\sum_k p_k(t)\bigl(\lambda_k-q(t)\bigr)^2.
\end{aligned}
$$
最后一个等号用到了 $\sum_k p_k=1$ 和 $\sum_k p_k\lambda_k=q$。所以 $q'(t)\le0$。只有一种衰减率时，$q$ 恒等于该衰减率；有两种或更多时，因为每个 $p_k$ 都为正，不可能让所有平方同时为零，故 $q'(t)<0$，$q$ 严格下降。

设 $\lambda_*=\min_k\lambda_k$。在 $q(t)=(-F'(t))/F(t)$ 的分子和分母同乘 $e^{\lambda_*t}$，则所有比 $\lambda_*$ 快的项都趋于零，最慢项的权重在分子和分母中相消。故 $\lim_{t\to\infty}q(t)=\lambda_*$，即最长松弛时间的倒数。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 这里 $\tau_1=3$，$\omega=1/3$，所以 $\omega\tau_1=1$，周期为 $T=6\pi$。由命题 3.7，$E'=1+2/2=2$，$E''=2/2=1$，故
$$
\sigma_{\mathrm{per}}(t)=a\bigl[2\sin(t/3)+\cos(t/3)\bigr].
$$
实际应变在 $t=0$ 没有跳变。由零预史和式（3.1b），实际支路应力从零开始，总应力也从零开始，而周期总应力在 $t=0$ 为 $a$。由于并联弹簧在两种解中承受同一应变，差值全在 Maxwell 支路中。按命题 3.7 证明中的齐次解，该差值为 $-a e^{-t/3}$。所以
$$
\sigma(t)=a\bigl[2\sin(t/3)+\cos(t/3)-e^{-t/3}\bigr],\qquad t\ge0.
$$

稳态一周期净功为 $\pi a^2 E''=\pi a^2$。计算实际第一周期的净功时，令 $u=t/3$，有
$$
W_1=\int_0^{6\pi}\sigma(t)\dot\varepsilon(t)\,dt
=a^2\int_0^{2\pi}\bigl(2\sin u+\cos u-e^{-u}\bigr)\cos u\,du.
$$
第一项积分为零，第二项积分为 $\pi$。第三项中，
$$
\int_0^{2\pi}e^{-u}\cos u\,du
=\left[\frac{e^{-u}(-\cos u+\sin u)}{2}\right]_0^{2\pi}
=\frac{1-e^{-2\pi}}{2}.
$$
因此 $W_1=a^2\bigl[\pi-(1-e^{-2\pi})/2\bigr]<\pi a^2$。稳态每周期的净功不能直接用于起振的第一周期，因为这一周内仍有瞬态应力。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 只有一条支路时，由命题 3.7，损耗模量是 $E_1x/(1+x^2)$，其中 $x=\omega\tau_1$。函数 $x/(1+x^2)$ 的导数为 $(1-x^2)/(1+x^2)^2$，在 $0<x<1$ 为正，在 $x>1$ 为负。因为 $E_1,\tau_1>0$，损耗模量随频率先严格增大后严格减小，唯一的峰在 $\omega=1/\tau_1$。

对题设两条支路，
$$
E''(\omega)=\frac{\omega}{1+\omega^2}
+\frac{100\omega}{1+(100\omega)^2}.
$$
代入比较点，得到
$$
E''(1/100)=E''(1)=\frac12+\frac{100}{10001}>\frac12,
\qquad
E''(1/10)=\frac{20}{101}<\frac12.
$$
由命题 3.7 的低频和高频极限，可取 $0<\delta<1/100$ 和 $R>1$，使 $E''(\delta)$ 与 $E''(R)$ 都小于 $1/2$。损耗模量连续，所以在闭区间 $[\delta,1/10]$ 上取得最大值。内部点 $1/100$ 的值比两端都大，故最大值在区间内部取得，给出一个局部极大点。同理，在 $[1/10,R]$ 上，内部点 $1$ 的值也比两端都大，故又有一个内部极大点。这两个点分居 $1/10$ 两侧，因而不同。

</div>
