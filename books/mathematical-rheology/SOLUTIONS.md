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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 在 $0\le t<T$，载荷与一直保持 $\sigma_*$ 的阶跃试验相同，由命题 4.2 得 $\varepsilon(t)=\sigma_*J(t)$。

在 $t\ge T$，单独弹簧的应变为零，而第 $i$ 个支路仍记得 $[0,T)$ 上的应力。用式 (4.2) 得
$$
\begin{aligned}
\varepsilon_i(t)
&=\frac{\sigma_*}{\eta_i}\int_0^T e^{-(t-s)/\tau_i}\,ds\\
&=\sigma_*w_i(1-e^{-T/\tau_i})e^{-(t-T)/\tau_i}.
\end{aligned}
$$
所以
$$
\varepsilon(t)=
\begin{cases}
0,&t<0,\\
\sigma_*J(t),&0\le t<T,\\
\sigma_*\displaystyle\sum_{i=1}^n
w_i(1-e^{-T/\tau_i})e^{-(t-T)/\tau_i},&t\ge T.
\end{cases}
$$
在 $T$ 左侧，总应变趋于 $\sigma_*J(T)$；在 $T$ 右侧，总应变趋于 $\sigma_*[J(T)-J_0]$。因此改变量是 $-J_0\sigma_*$。没有单独串联的弹簧时，卸载瞬间没有应变跳变。

因为 $T>0$ 且各 $w_i,\tau_i>0$，卸载后各项都在有限时刻严格为正，长期则趋于零。单个支路的卸载是第一章练习 1.2 中的特例。

若从 $T$ 起改施恒定应力 $S<0$，各支路在 $T$ 仍连续，其应变之和为 $A=\sigma_*[J(T)-J_0]>0$。新总应变的右极限是 $A+J_0S$，故 $J_0=0$ 时有限反拉无法让它立即归零；若 $J_0>0$，唯一能归零的是 $S=-A/J_0$。但此后由式 (4.2)，每个支路以 $w_i S<0$ 为终值，从正的 $\varepsilon_i(T)$ 出发按指数严格下降，而弹簧项恒为 $J_0 S$。所以总应变在每个 $t>T$ 都比零小，不可能一直保持为零。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 以 $\mathrm{MPa}^{-1}$ 为柔量单位，以 $\mathrm{MPa}^{-1}\mathrm{s}^{-1}$ 为斜率单位。由式 (4.3)，$J_0=1/8$，两个支路的权重之和为 $5/8-1/8=1/2$。由式 (4.4) 在 $m=0$ 时的右极限，初始斜率为 $w_1/\tau_1+w_2/\tau_2$。因此权重的数值满足
$$
w_1+w_2=\frac12,\qquad w_1+\frac{w_2}{4}=\frac14.
$$
解得 $w_1=1/6$、$w_2=1/3$。由 $E_i=1/w_i$、$\eta_i=\tau_i E_i$，得到
$$
\begin{aligned}
E_0&=8\,\mathrm{MPa},\\
E_1&=6\,\mathrm{MPa},&\quad \eta_1&=6\,\mathrm{MPa}\cdot\mathrm{s},\\
E_2&=3\,\mathrm{MPa},&\quad \eta_2&=12\,\mathrm{MPa}\cdot\mathrm{s}.
\end{aligned}
$$
这些数均为有限正数；两个线性方程唯一确定权重，所以在给定的时间标号下没有别的参数选择。

若初始斜率的数值改为 $b$，其余要求不变，则
$$
b=w_1+\frac{1/2-w_1}{4}=\frac18+\frac34w_1.
$$
两条支路都存在且参数为有限正数，等价于 $0<w_1<1/2$，其中 $w_2=1/2-w_1$。因此 $b$ 的范围是 $(1/8,1/2)$，斜率单位仍为 $\mathrm{MPa}^{-1}\mathrm{s}^{-1}$。区间内每个 $b$ 都给出一对正权重，并可按前述公式构造元件。下端点要求快支路权重为零，上端点要求慢支路权重为零，均不符合题设。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 令 $\lambda_i=1/\tau_i$、$b_i=w_i e^{-\lambda_i t}>0$。由式 (4.3) 和式 (4.4)，$D=\sum_i b_i$、$J'=\sum_i b_i\lambda_i$、$-J''=\sum_i b_i\lambda_i^2$。因此
$$
r_D=\frac{\sum_i b_i\lambda_i}{\sum_i b_i},\qquad
r_v=\frac{\sum_i b_i\lambda_i^2}{\sum_i b_i\lambda_i}.
$$
两分母均为正。通分并将分子中的非对角项配对，得到
$$
r_v-r_D=
\frac{\sum_{i<j}b_i b_j(\lambda_i-\lambda_j)^2}
     {(\sum_i b_i)(\sum_i b_i\lambda_i)}\ge0.
$$
在任何有限 $t$ 时各 $b_i$ 仍严格为正，所以取等当且仅当所有迟滞时间相同。也就是说，增长率的相对衰减至少与差额的相对衰减一样快。

$D$ 与 $J'$ 都是有限正指数和，率集同为 $\{\lambda_i\}$，系数分别为 $w_i$ 和 $w_i\lambda_i$。第三章练习 3.3 的对数衰减率结论适用于这两个和：两种衰减率均不增，多速率时均严格下降，同速率时均恒定；两者都趋于最小速率 $1/\max_i\tau_i$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 由命题 4.2，取 $J_0=0$、$w=1/E$、$\tau=\eta/E$，得
$$
J_E(t)=\frac{1-e^{-Et/\eta}}{E}
=\frac1\eta\int_0^t e^{-Es/\eta}\,ds.
$$
对 $x\ge 0$，有 $0\le 1-e^{-x}=\int_0^x e^{-u}\,du\le x$。所以
$$
0\le \frac{t}{\eta}-J_E(t)
=\frac1\eta\int_0^t(1-e^{-Es/\eta})\,ds
\le \frac{Et^2}{2\eta^2}.
$$
在 $[0,T]$ 上，误差至多为 $ET^2/(2\eta^2)$，随 $E\downarrow 0$ 趋于零，故收敛一致。

对每个固定的 $E>0$，$J_E(t)$ 不超过 $1/E$，而 $t/\eta$ 随 $t$ 无界增长。因此在整个半轴上，误差对每个 $E>0$ 都是无界的，不可能一致收敛。正模量模型有平台 $1/E$；极限曲线没有平台。它正是去掉弹簧后的黏壶柔量：在恒定应力 $\sigma_*$ 下，$\eta\dot\varepsilon=\sigma_*$ 从零初值给出 $\varepsilon(t)=\sigma_*t/\eta$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 命题 4.8 的式 (4.6) 在 $t=0$ 时积分为零，故 $G(0)=1/J_0$。

在静止状态，各支路应变不再变化。由式 (4.1)，若该状态的应力为 $\sigma_{\mathrm{eq}}$，则第 $i$ 个支路的应变是 $w_i\sigma_{\mathrm{eq}}$。所以
$$
\varepsilon_*=\left(J_0+\sum_i w_i\right)\sigma_{\mathrm{eq}}
=J_\infty\sigma_{\mathrm{eq}},
\qquad
\sigma_{\mathrm{eq}}=\frac{\varepsilon_*}{J_\infty},
$$
其中 $J_\infty$ 的表达式来自命题 4.5。下面证明应力确实趋向这个值。

记 $u_i(t)=\varepsilon_i(t)-w_i\sigma_{\mathrm{eq}}$。由于试验中总应变固定，式 (4.1) 给出
$$
\sigma(t)-\sigma_{\mathrm{eq}}=-\frac1{J_0}\sum_k u_k(t).
$$
将静止方程从支路微分方程中减去，得到
$$
\eta_i\dot u_i=-E_i u_i-\frac1{J_0}\sum_k u_k.
$$
令 $V(t)=\frac12\sum_i\eta_i u_i(t)^2$，以及 $\lambda_*=\min_i(E_i/\eta_i)>0$。逐项求导可得
$$
V'(t)=-\sum_iE_i u_i(t)^2-\frac1{J_0}\left(\sum_i u_i(t)\right)^2
\le -2\lambda_* V(t).
$$
因此 $(e^{2\lambda_*t}V(t))'\le 0$，从而 $0\le V(t)\le V(0)e^{-2\lambda_*t}$。每个 $\eta_i$ 都为正，所以每个 $u_i$ 都趋于零。于是 $\sigma(t)\to\sigma_{\mathrm{eq}}$，除以 $\varepsilon_*$ 即得 $G(t)\to1/J_\infty$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 原点的跳量为 $c$，正时刻的斜率在 $(0,L)$ 内等于 $d$，在 $(L,\infty)$ 内为零。按定义 5.1，
$$
\sigma(t)=cG(t)+d\int_0^{\min\{t,L\}}G(t-u)\,du
=\begin{cases}
cG(t)+d\displaystyle\int_0^t G(v)\,dv,&0\le t\le L,\\[6pt]
cG(t)+d\displaystyle\int_{t-L}^t G(v)\,dv,&t>L.
\end{cases}
$$
积分项是 $G$ 与区间 $(0,L)$ 的指示函数的卷积，再乘以 $d$。两因子均有界，满足引理 5.5 的绝对收敛条件，故对每个 $s>0$，
$$
\widehat\sigma(s)=\widehat G(s)\left(c+d\,\frac{1-e^{-sL}}{s}\right).
$$
只用普通导数会漏掉 $cG(t)$，即初始应变跳量在此后留下的全部松弛响应。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 候选模量的端点是 $G_*(0)=4$、$G_{*,\infty}=2$，而柔量的端点是 $J(0)=1/4$、$J_\infty=1/2$。两端的乘积确实各为 $1$。但在 $s=1$ 处，
$$
\widehat G_*(1)=2+\frac22=3,\qquad
\widehat J(1)=\frac12-\frac18=\frac38.
$$
因此 $s^2\widehat G_*(s)\widehat J(s)$ 在 $s=1$ 处等于 $9/8$，由命题 5.7 可排除这一候选。

对所有 $s>0$，
$$
s\widehat J(s)=\frac12-\frac{s}{4(s+1)}
=\frac{s+2}{4(s+1)}.
$$
配对要求 $s\widehat G(s)=4(s+1)/(s+2)=2+2s/(s+2)$，所以 $G(t)=2+2e^{-2t}$。这条曲线有界且局部绝对连续，代回后对每个 $s>0$ 都满足乘积式，故由命题 5.7 确认配对。唯一性来自引理 5.6。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 记 $g=G(0)$、$j=J(0)$、$p=G'_+(0)$、$q=J'_+(0)$。对 $0\le u\le t$，当 $t\downarrow 0$ 时，
$$
G(t-u)=g+p(t-u)+o(t),\qquad J(u)=j+qu+o(t).
$$
余项对 $u$ 一致。例如，由右导数的定义，对任意 $\epsilon>0$，当 $v\ge 0$ 足够小时，$|G(v)-g-pv|\le\epsilon v$；在 $0\le v\le t$ 内便可用 $\epsilon t$ 统一控制。$J$ 的余项同理。

将两式相乘再对 $u$ 积分。两个一次项分别给出 $pj\,t^2/2$ 和 $gq\,t^2/2$，其余非常数项的积分为 $o(t^2)$。因此
$$
(G*J)(t)=gj\,t+\frac{pj+gq}{2}\,t^2+o(t^2).
$$
命题 5.7 给出左端等于 $t$。先除以 $t$ 取极限得 $gj=1$，再减去一次项、除以 $t^2$ 取极限得 $pj+gq=0$。所以 $q=-p/g^2$；若 $p<0$，则 $J'_+(0)>0$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 逐项积分并通分，
$$
s\widehat G(s)=4+\frac{3s}{s+2}+\frac{5s}{s+6}
=12\,\frac{(s+1)(s+4)}{(s+2)(s+6)}.
$$
取它的倒数并作部分分式分解，得
$$
s\widehat J(s)=\frac1{12}\frac{(s+2)(s+6)}{(s+1)(s+4)}
=\frac1{12}\left(1+\frac{5}{3(s+1)}+\frac{4}{3(s+4)}\right).
$$
由于 $1-e^{-rt}$ 的变换乘上 $s$ 后等于 $r/(s+r)$，所以
$$
J(t)=\frac1{12}+\frac5{36}(1-e^{-t})+\frac1{36}(1-e^{-4t}).
$$
此曲线有界且局部绝对连续，上面的计算核对了每个 $s>0$ 的乘积，故命题 5.7 保证它与 $G$ 配对。

$G(0)=12$、$G_\infty=4$，相应的 $J(0)=1/12$、$J_\infty=1/4$，两端均通过命题 5.9 的校验。松弛偏离平台的两项按速率 $2,6$ 衰减，蠕变离平台的差则按速率 $1,4$ 衰减。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 先算得 $\int_0^\infty G(v)\,dv=2g/(3a)$。若配对的 $J$ 有界，则
$$
|(G*J)(t)|\le\frac{2g}{3a}\|J\|_\infty.
$$
这与命题 5.7 要求的 $(G*J)(t)=t$ 矛盾。

逐项积分得 $\widehat G(s)=g(s+2a)/[(s+a)(s+3a)]$。若配对柔量允许线性增长，按命题 5.7 所求变换应为
$$
\begin{aligned}
\widehat J(s)
&=\frac{(s+a)(s+3a)}{g\,s^2(s+2a)}\\
&=\frac1g\left(\frac{5}{4s}+\frac{3a}{2s^2}-\frac{1}{4(s+2a)}\right).
\end{aligned}
$$
所以候选曲线是
$$
J(t)=\frac1g\left(1+\frac{3a}{2}t+\frac14(1-e^{-2at})\right).
$$
它在每个有限区间上绝对连续，且至多线性增长。对每个 $s>0$，$e^{-st}(1+t)$ 可积，所以它虽不有界，却满足定义 5.4 的绝对收敛条件。直接变换得到上面的 $\widehat J(s)$，与 $\widehat G(s)$ 相乘可核对 $s^2\widehat G(s)\widehat J(s)=1$。因此命题 5.7 仍然适用，这条无界曲线确实是配对柔量。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 令 $G_0=h+g$、$b=ah/G_0$。变换为 $M(z)=G_0(z+b)/(z+a)$，于是
$$
J_h(t)=\frac1{G_0}
 +\left(\frac1h-\frac1{G_0}\right)(1-e^{-bt})
=\frac1{G_0}+\frac{ag}{G_0^2}\int_0^t e^{-bu}\,du .
$$
最后一步用到了 $b(1/h-1/G_0)=ag/G_0^2$。对 $t\in[0,T]$，有
$$
0\le t-\int_0^t e^{-bu}\,du=\int_0^t(1-e^{-bu})\,du\le bT^2/2 .
$$
因 $b\to0,G_0\to g$、$ag/G_0^2\to a/g$，故 $J_h(t)\to 1/g+(a/g)t$ 在 $[0,T]$ 上一致。纯 Maxwell 元件的弹簧柔量为 $1/g$、黏壶黏度为 $g/a$，这个线性项正好是后一元件在单位应力下的伸长。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 变换乘数与其倒数分别是
$$
C(z)=\frac12+\frac1{z+1}+\frac1{z+4}
 =\frac{(z+2)(z+7)}{2(z+1)(z+4)},\qquad
M(z)=\frac{2(z+1)(z+4)}{(z+2)(z+7)}.
$$
$M$ 在 $-2$ 的留数是 $-4/5$，在 $-7$ 的留数是 $-36/5$。因为模量的指数对应留数 $-a_jg_j$，正系数分别为 $2/5,36/35$。又 $M(0)=4/7$，所以
$$
G(t)=\frac47+\frac25 e^{-2t}+\frac{36}{35}e^{-7t}.
$$
在两端，$G(0)=2=1/J(0)$、$G_\infty=4/7=1/J(\infty)$；速率满足 $1<2<4<7$。变换乘积等于一，因此不只是端点一致，这两条核对整个历史都互逆。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 通分得
$$
M(z)=\frac{8z}{z+2}+\frac{6z}{z+9}
     =\frac{14z(z+6)}{(z+2)(z+9)},\qquad
\frac1{M(z)}=\frac1{14}+\frac{3}{14z}+\frac1{7(z+6)}.
$$
于是
$$
J(t)=\frac1{14}+\frac3{14}t+\frac1{42}(1-e^{-6t}).
$$
零极点给线性项，另一个速率 $6$ 夹在 $2$ 与 $9$ 之间。积分 $\int_0^\infty G(t)\,dt=8/2+6/9=14/3$，倒数为 $3/14$，确与线性增长率相同；这一步也可由 $M'(0)=\int_0^\infty G$ 读出，无需计算另一个留数。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 当 $z\to+\infty$，记 $L=\sum_j a_jg_j$，由有限个分式展开得 $M(z)=G_0-L/z+O(z^{-2})$，取倒数便是 $1/G_0+(L/G_0^2)/z+O(z^{-2})$。而将定理 6.2 的倒数部分分式展开，$z^{-1}$ 的系数为 $\sum_j r_j$，两者相同。若 $G_\infty>0$，由极点、根和首项系数，
$$
M(z)=G_0\prod_{j=1}^n\frac{z+b_j}{z+a_j}.
$$
代入 $z=0$ 得 $G_\infty/G_0=\prod_j b_j/a_j$。若 $n=0$，空和为零、空积为一，此时 $G_0=G_\infty$，两式都成立。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 写 $M_h(z)=h+Q(z)$，$Q(z)=\sum_j g_j z/(z+a_j)$。每根位于同一个由极点分开的区间内，且 $Q$ 在该区间严格递增。提高 $h$ 时，要使 $Q(-b_j)=-h$，就须把 $-b_j$ 向左移，故 $b_j$ 严格增加。由 $Q'(-b_j)>0$ 可用一元反函数定理，对 $h+Q(-b_j(h))=0$ 求导得到
$$
b_j'(h)=\frac1{Q'(-b_j(h))}=\frac1{M'_h(-b_j(h))}.
$$
随 $h\to\infty$，$Q(-b_j(h))\to-\infty$，不能在区间内部趋于有限值，故只能趋于该区间左端的极点 $-a_j$，即 $b_j(h)\to a_j$。反之当 $h\downarrow0$，$-b_1(h)$ 向右、始终在 $(-a_1,0)$；任取 $h_0>0$，对 $h\le h_0$ 它位于避开极点的闭区间 $[-b_1(h_0),0]$。取极限得 $Q(-\lim b_1(h))=0$，而这个区间内 $Q$ 严格递增且 $Q(0)=0$，故 $b_1(h)\to0$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 令 $r=e^{-aT}$、$q=gv/a$。从积分因子方程得到
$$
\sigma_1(t)=q(1-e^{-at})\quad(0\le t\le T),\qquad
\sigma_1(T+u)=q[-1+(2-r)e^{-au}]\quad(0\le u\le T).
$$
后半段初值为 $q(1-r)$，与前一段接合。第一段功为 $qv[T-(1-r)/a]$，第二段功为 $qv[T-(2-r)(1-r)/a]$，所以
$$
W=\frac{gv^2}{a}\left[2T-\frac{3-4r+r^2}{a}\right].
$$
结束应力为 $q[-1+(2-r)r]=-q(1-r)^2$，故余下支路储能是 $g v^2(1-r)^4/(2a^2)$。应变的起点和终点都是零，平衡弹簧两端储能均为零，因而它既没有循环净功，也没有结束时的储能；另有些支路储能尚未在循环结束前耗散。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 解 $\dot\sigma_1+\sigma_1=1$、$\sigma_1(0)=-1$ 得 $\sigma_1(t)=1-2e^{-t}$。因无平衡弹簧，且 $\dot\varepsilon=1$，总功是
$$
W=T-2(1-e^{-T})=\log(4/3)-\frac12<0.
$$
不等式也可直接从 $\sigma_1(t)\le-1/2$（$0\le t\le T$）看出。初始和终止的储能分别为 $1/2$、$1/8$，因此式（7.1）给 $\int_0^T\mathcal D\,dt=W+3/8=\log(4/3)-1/8>0$（它等于 $\int_0^T(1-2e^{-t})^2\,dt$）。负的外界输入来自支路释放初始储能，不是负耗散。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 两个频率为 $1,2$，公共周期 $P=2\pi$。由损耗公式，
$$
E''(1)=1+\frac85=\frac{13}5,\qquad
E''(2)=\frac45+2=\frac{14}5 .
$$
命题 7.3 给
$$
W=\pi\left(\frac{13}5+2\cdot\frac{14}5\cdot\frac14\right)=4\pi .
$$
把 $G_\infty$ 加倍时应力的同相部分改变，功率曲线也会变，但各频率的损耗模量及周期净功不变。额外的平衡弹簧项在周期积分中为一个储能全导数，两个端点相同而抵消。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 对 $\omega>0$，
$$
E''(\omega)=\omega\left[\frac{\beta}{1+\omega^2}-\frac2{4+\omega^2}\right].
$$
所以每个正频率损耗都非负，等价于 $\beta\ge \sup_{\omega>0}2(1+\omega^2)/(4+\omega^2)=2$。这个上确界由趋于无穷的频率逼近，且对任何有限频率比值小于 $2$。定理 7.4 将该逐频率条件与所有紧支撑应变历史的净功非负等同。若 $\beta=2$，则
$$
G''(t)=2e^{-t}-4e^{-2t}<0\qquad(0<t<\log 2).
$$
任何有限正 Maxwell 谱的二阶导数都等于 $\sum_j a_j^2g_j e^{-a_jt}\ge0$，所以不可能与这条曲线相同。这个例子区分了净功检验与逐支路可由正元件实现。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 直接对单支路的 $E''(\omega)/\omega=g a/(a^2+\omega^2)$ 积分，频带面积为
$$
g\bigl(\arctan(\omega_2/a)-\arctan(\omega_1/a)\bigr).
$$
全谱面积为 $\pi g/2$。对所给对称频带，因 $\arctan(1/\kappa)=\pi/2-\arctan\kappa$，要得到 $\pi g/4$ 就须有 $2\arctan\kappa-\pi/2=\pi/4$，即 $\arctan\kappa=3\pi/8$。因此 $\kappa=\tan(3\pi/8)=1+\sqrt2$，与峰位置 $a$ 及强度 $g$ 无关。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 提取公共的 $e^{-t}$，令 $p=3/(3+2e^{-3t})$，则速率 $1,4$ 在 $\mu_t$ 中的权分别为 $p,1-p$。因此
$$
m(t)=p+4(1-p)=\frac{3+8e^{-3t}}{3+2e^{-3t}},\qquad
m'(t)=-9p(1-p).
$$
第二式中的 $9=(4-1)^2$，是两点方差的因子。有限 $t$ 时两权均正，故导数严格负。$t=0$ 读得 $11/5$，而 $t\to\infty$ 时 $p\to1$，速率趋于最慢支路的 $1$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** $R(0)=\int_1^\infty a^{-2}\,da=1$。对 $t>0$，
$$
-R'(t)=\int_1^\infty \frac{e^{-at}}a\,da
\le\int_1^\infty e^{-at}\,da=e^{-t}/t<\infty .
$$
当 $t\downarrow0$，积分核单调增至 $1/a$，其积分发散，故 $R'(t)\to-\infty$。由正文中零时刻的差商公式，右差商同样趋于 $-\infty$。因此这里没有有限的瞬时斜率，尽管瞬时模量本身有明确的有限值。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 应变导数为常数 $v$，所以
$$
\int_0^t(t-s)^{-\alpha}\dot\varepsilon(s)\,ds
=v\int_0^t u^{-\alpha}\,du=\frac{v t^{1-\alpha}}{1-\alpha}.
$$
由 $\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$，应力为
$$
\sigma(t)=G_\infty vt+\frac{Bv\,t^{1-\alpha}}{\Gamma(2-\alpha)} .
$$
核在 $u=0$ 发散，但指数 $-\alpha>-1$，奇性可积，故上式对每个有限 $t$ 都有限，且 $t\downarrow0$ 时应力趋零。模型的无限初始模量不等于这种有限加载速率会立刻产生无穷应力。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 令 $\theta=\pi\alpha/2\in(0,\pi/2)$，$U=B\omega^\alpha>0$。由 (8.6)，损耗比为
$$
\frac{E''(\omega)}{E'(\omega)}=\frac{U\sin\theta}{G_\infty+U\cos\theta}.
$$
若 $G_\infty=0$，比值恒为 $\tan\theta$，两端极限相同。若 $G_\infty>0$，对 $U$ 的导数是 $G_\infty\sin\theta/(G_\infty+U\cos\theta)^2>0$，而 $U$ 对 $\omega$ 严格递增。因此比值从低频的零严格增加，高频极限为 $\tan\theta$。一个不耗散的平衡弹簧也会改变损耗和储能的比值，即使它没有改变损耗项本身。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 此处 $b_\alpha=1/\pi$ 且 $t_-=1$，式 (8.7) 给尾端误差不超过
$$
\frac1\pi\left(2\cdot10^{-2}+\frac{e^{-8}}{\sqrt8}\right)
<\frac1{150}+\frac1{1536}<0.008 .
$$
其中只用了 $\pi>3,\sqrt8>2,e^8>2^8$。再把 $[10^{-4},8]$ 分成充分小的若干段，每段质量为系数、取其任一正的代表速率。由命题证明中的一致连续性，可使这一步误差低于 $0.002$；两步相加仍低于 $0.01$。所得有限正谱拟合的是给定时间窗口，不需要也不可能同时拟合零时刻的奇性。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 单支路有 $s_0=g$、$s_1=gz$，所以 $g=3,z=1/4$，$a=-\log z/h=(\log4)/h$。一般正权、正速率给 $0<z<1$，所以 $0<s_1<s_0$；若 $s_1=s_0>0$，相应 $z=1$ 会是零速率的常数项，若 $s_1>s_0$ 则节点大于 $1$。两者都不属于已扣除长期模量的单支正速率假设。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 代入 $Hc=-(s_2,s_3)^{\mathsf T}$ 得
$$
\begin{pmatrix}5&8/3\\8/3&14/9\end{pmatrix}
\begin{pmatrix}c_0\\c_1\end{pmatrix}
=-\begin{pmatrix}14/9\\26/27\end{pmatrix}.
$$
行列式为 $70/9-64/9=2/3$，核对解为 $(2/9,-1)$。于是 $q(z)=(z-2/3)(z-1/3)$。令权 $g_1,g_2$ 对应 $2/3,1/3$，由 $g_1+g_2=5$、$(2g_1+g_2)/3=8/3$ 得 $g_1=3,g_2=2$。直接求和给 $s_4=3(2/3)^4+2(1/3)^4=50/81$。递推也给 $s_4=s_3-(2/9)s_2=(78-28)/81=50/81$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 一个幂次序列满足 $\Delta z^k=z^k(z-1)$，反复作用得 $\Delta^\ell z^k=z^k(z-1)^\ell$。用非负权求和即得式 (9.3)。对系数向量 $v$，写 $p(z)=\sum_{i=0}^{r-1}v_i z^i$，普通矩阵减去移位矩阵的二次型是 $\sum_j g_j(1-z_j)p(z_j)^2\ge0$。

数据 $(1,1/2,0)$ 本身非负，一阶的两个取反差分都等于 $1/2$，唯一可算的二阶差分为 $0$，所以这些有限差分条件全通过。但 $H_2=\begin{pmatrix}1&1/2\\1/2&0\end{pmatrix}$ 的行列式是 $-1/4$，不半正定，故不可能来自正谱。这个例子表明少量差分符号不足以完成模型检验。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 二项展开给 $k=2$ 的差 $2g\eta^2$、$k=3$ 的差 $6gz\eta^2$。若 $K=0$ 或 $1$，可见读数全部相同。若 $K\ge2$，只要取足够小的正 $\eta$，使 $z\pm\eta$ 都在 $(0,1)$ 且 $gK(K-1)\eta^2\le2\epsilon$，式 (9.5) 让每个已采样位置的精确读数差不超过 $2\epsilon$。取两条精确曲线在各个位置读数的中点，所得一组观测到两者各自的距离都不超过 $\epsilon$。所以在给定的有限误差界内，支路数不能仅凭这组允许观测唯一解出。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 小步长时 $z_j=e^{-ha_j}=1-ha_j+O(h^2)$，故 $z_1-z_2=h(a_2-a_1)+O(h^2)$。由式 (9.4)，
$$
\det H_2=g_1g_2 h^2(a_1-a_2)^2+O(h^3).
$$
所以当固定样本数而把时间窗压得很短时，两节点都贴近 $1$，早期读数很少看出松弛时间的区别。相反，$h\to\infty$ 时两节点都趋近 $0$，从 $k=1$ 开始的采样值都趋近 $0$，只有 $s_0=g_1+g_2$ 仍保留；在第一次非零时间采样之前，快速变化已经错过。两种极端都使行列式趋零，但一个过早、另一个过晚。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 对数峰位置是 $u_0=\log2$，即真实频率 $2\omega_\circ$；峰值为 $3/2$。令 $\cosh(\ell-u_0)=2$，得 $e^{\ell-u_0}=2\pm\sqrt3$。故两个半高频率是 $2\omega_\circ(2-\sqrt3)$ 和 $2\omega_\circ(2+\sqrt3)$。因对数轴上的核积分是 $\pi/2$，乘支路权重三得到总损耗面积 $3\pi/2$；这个面积不是在普通频率轴上算的。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 速率乘 $\lambda$ 后，谱在 $u$ 轴平移 $\log\lambda$。把 $u_{\rm new}=u+\log\lambda$ 代进 (10.2)，得到 $H_{\rm new}(\ell)=H(\ell-\log\lambda)$、$S_{\rm new}(\ell)=S(\ell-\log\lambda)$。整个损耗峰的对数面积不变，仍校验 $\pi m_0/2$，即瞬时与平衡模量之差的 $\pi/2$ 倍。$S$ 的端点差仍为 $m_0$。但面积不依赖这次横向平移，因此不能校验速率基准，更不提供额外的 $G_\infty$ 信息。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $H(\ell)=g[K(\ell-s)+K(\ell+s)]$，由 $K$ 偶知 $H$ 偶，故一阶导在零点为零。逐次求导给 $K''(x)=K(x)(1-2\operatorname{sech}^2x)$。因此
$$
H''(0)=2gK(s)(1-2\operatorname{sech}^2s).
$$
当 $0<s<\log(\sqrt2+1)$，有 $\cosh s<\sqrt2$，二阶导为负，是局部极大；大于该阈值，二阶导为正，是局部极小；等于阈值时二阶导为零，这个二阶测试不分类。它只判定一个驻点附近的性质，不能在不分析其他 $\ell$ 的情况下先行数遍全曲线的峰。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $L'(x)=\tfrac12 \operatorname{sech}^2 x$ 连续、有界、处处为正，所以可在有限谱积分下求导，且 $S'(\ell)=\int L'(\ell-u)d\nu(u)>0$。由 Tonelli 定理，
$$
\int_{\mathbb R}S'(\ell)d\ell
= m_0\int_{\mathbb R}L'(x)dx
= m_0,
$$
后一个积分等于 $L(+\infty)-L(-\infty)=1$。损耗面积则为 $\pi m_0/2$；两种面积都只是同一总质量乘已知系数，不能区分将相同质量放在不同速率上的两个单支路谱。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 先除以 $\omega$ 得被积函数 $a/(a^2+\omega^2)$，随 $\omega\downarrow0$ 单调增至 $1/a$，故第一极限是 $\int a^{-1}\,d\mu(a)$。把 (10.1) 乘 $\omega$ 得被积函数 $a\omega^2/(a^2+\omega^2)$，随 $\omega\uparrow\infty$ 单调增至 $a$，故第二极限是 $\int a\,d\mu(a)$。两处都用非负函数的单调收敛定理，结果允许为 $+\infty$；总谱质量有限并不自动控制这两个矩。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 共同观测与各自曲线的无穷范数差都等于 $\tfrac12\|H_{+,n}-H_{-,n}\|_\infty$，因此各自只需至多 $(C_0\epsilon/2)e^{-c_0 n}$ 的噪声。设重建方法对同一观测给出 $\widetilde f_n$。由三角不等式，
$$
\max\bigl(\|\widetilde f_n-f_{+,n}\|_1,\|\widetilde f_n-f_{-,n}\|_1\bigr)
\ge\tfrac12\|f_{+,n}-f_{-,n}\|_1
\ge\tfrac{\epsilon}{2}(1-e^{-2n^2}) .
$$
右侧不趋零。这里的观测误差用无穷范数、重建误差用 $L^1$，是两份非负有限谱之间的不稳定性；它没有否定固定一个额外平滑先验后的均方误差结论。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 保留段的误差 Fourier 变换为 $\mathbf 1_{|\xi|\le R}\widehat e/\widehat K$，舍去段的为 $-\mathbf 1_{|\xi|>R}\widehat f$，二者的 $L^2$ 内积为零。故 Plancherel 下误差范数平方是两项平方和，得到
$$
\|f_R-f\|_2\le
\left[\left(\frac{2}{\pi}\cosh(c_0R)\delta\right)^2+
M^2(1+R^2)^{-s}\right]^{1/2}.
$$
固定 $R$ 时，观测误差趋零只保证算法趋于无噪声的低频投影；如果 $\widehat f$ 在 $|\xi|>R$ 有非零质量，投影仍遗漏它。无噪并不会自动令已经截去的部分消失。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 置 $v=\ell-u$，利用余弦差角公式，
$$
(K*\cos(n\,\cdot))(\ell)
=\cos(n\ell)\int K(v)\cos(nv)dv
 +\sin(n\ell)\int K(v)\sin(nv)dv .
$$
第二积分因核偶、正弦奇而为零；第一积分为 $\widehat K(n)=\pi/[2\cosh(c_0n)]\sim\pi e^{-c_0n}$。这说明单个纯波形如何衰减。但 $\cos(nu)$ 变号且绝对不可积，不是一份有限的非负松弛谱；第一节才用归一化高斯把振荡包在一张合法谱里。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 由 $2\cosh x=e^{|x|}+e^{-|x|}\ge e^{|x|}$，有 $K(x)\le e^{-|x|}$。若 $|\ell|>T\ge S$ 且 $|u|\le S$，则 $|\ell-u|\ge|\ell|-S$，所以 $|H(\ell)|\le m_0 e^{-(|\ell|-S)}$。补零观测在窗口外的平方误差至多为
$$
2m_0^2\int_T^\infty e^{-2(\ell-S)}\,d\ell=m_0^2e^{-2(T-S)}.
$$
窗口内外支撑不相交，整轴误差平方至多为 $\delta_{\rm in}^2$ 加这一项。只有具备这样的支持先验或其他有效尾界时，窗口内读数误差才能转换成定理所用的整轴误差。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 由于 $\widehat H=\widehat K$，保留段上的商恒为一，故
$$
f_R(u)=\frac1{2\pi}\int_{-R}^{R}e^{i\xi u}d\xi
=\frac{\sin(Ru)}{\pi u}\quad(u\ne0),\qquad f_R(0)=R/\pi .
$$
例如 $u=3\pi/(2R)$ 时正弦为 $-1$，因而值为负。定理 11.1 要求真实谱有 $H^s$ 密度；单位点质量不满足该前提。即便满足前提，定理也只界定 $L^2$ 误差，没有给出逐点非负性，所以形式算例与定理并不矛盾。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 对 $w_{1/2,\lambda}(a)=\lambda a^{-1/2}/[\pi(a+\lambda^2)]$ 作 $a=x^2$，得到
$$
\int_0^\infty w_{1/2,\lambda}(a)\,da
 =\frac{2\lambda}{\pi}\int_0^\infty \frac{dx}{x^2+\lambda^2}
 =\frac2\pi [\arctan(x/\lambda)]_0^\infty=1.
$$

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 同样换元得到
$Y(t)=\frac{2\lambda}{\pi}\int_0^\infty e^{-tx^2}/(x^2+\lambda^2)\,dx$。
对 $t>0$ 求导后减去 $\lambda^2Y(t)$，分母抵消，结果是 $-(2\lambda/\pi)\int_0^\infty e^{-tx^2}dx=-\lambda/\sqrt{\pi t}$。故 $(e^{-\lambda^2t}Y(t))'=-\lambda e^{-\lambda^2t}/\sqrt{\pi t}$。积分从零到 $t$，用 $Y(0)=1$，再作 $u=\lambda\sqrt{t'}$ 替换积分变量 $t'$，得 $e^{-\lambda^2t}Y(t)=1-(2/\sqrt\pi)\int_0^{\lambda\sqrt t} e^{-u^2}du=\operatorname{erfc}(\lambda\sqrt t)$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 令 $B=G_0-G_\infty$、$\vartheta=\pi\alpha/2$、$q=\omega^\alpha$。低频时分母趋于 $\lambda^2$，故 $E''(\omega)\sim B\sin\vartheta\,\omega^\alpha/\lambda$；高频时分母同阶于 $q^2$，故 $E''(\omega)\sim B\lambda\sin\vartheta\,\omega^{-\alpha}$。对 $q/(q^2+2\lambda q\cos\vartheta+\lambda^2)$ 求导，分子是 $\lambda^2-q^2$、分母是原分母的平方。故只在 $q=\lambda$ 处从增转减，唯一峰频是 $\omega=\lambda^{1/\alpha}$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 令 $a=\lambda^{1/\alpha}b$。分母的三项各含共同因子 $\lambda^2$，而 $\lambda a^{\alpha-1}da$ 变成 $\lambda^2 b^{\alpha-1}db$，故 $w_{\alpha,\lambda}(a)\,da=w_{\alpha,1}(b)\,db$。指数变为 $e^{-t\lambda^{1/\alpha}b}$，给所求比例关系。于是 $t^\alpha Y_{\alpha,\lambda}(t)=\lambda^{-1}(\lambda^{1/\alpha}t)^\alpha Y_{\alpha,1}(\lambda^{1/\alpha}t)$，长尾系数就是 $\lambda=1$ 时的 $1/\lambda$ 倍。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 第五章给 $s\widetilde J(s)=1/[s\widetilde G(s)]=1/M(s)$。直接分解
$$
\frac1{M(s)}=\frac1{G_\infty}-
 \left(\frac1{G_\infty}-\frac1{G_0}\right)
 \frac{s^\alpha}{s^\alpha+\tilde\lambda},\qquad
 \tilde\lambda=\lambda G_\infty/G_0 .
$$
因此 $J(t)=1/G_\infty-(1/G_\infty-1/G_0)Y_{\alpha,\tilde\lambda}(t)$。由 $Y(0)=1$、$Y(t)\to0$ 得 $J(0)=1/G_0$、$J(\infty)=1/G_\infty$，且 $J$ 单调增加。柔量的松弛参数一般不再是模量原先的 $\lambda$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 在 $s\in[0,1]$ 上把指数一致地展开，逐项积分得 $\Phi(x)=1-x/2+x^2/6+O(x^3)$、$\Theta(x)=1/2-x/6+x^2/24+O(x^3)$。当 $a\downarrow0$，固定步长和应变增量，有 $z_{j+1}\to z_j+\Delta u$、$W_j(a)\to z_j\Delta u+(\Delta u)^2/2=\tfrac12[(z_j+\Delta u)^2-z_j^2]$。这与纯弹簧的应力更新及只储能不耗散的功完全一致。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 从（13.2）得 $z_{j+1}=1-e^{-1}$、$W_j=e^{-1}$。剩余储能是 $(1-e^{-1})^2/2$。令 $s=a(t-t_j)$，步内 $z=1-e^{-s}$，故已耗散量是
$$
\int_0^1(1-e^{-s})^2ds= -\tfrac12+2e^{-1}-\tfrac12e^{-2}.
$$
它非负（积分被积函数非负），且加上剩余储能确为 $e^{-1}$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 当 $u'=0$，外功恒为零。设段长 $T$，$z(a,t)=e^{-at}z(a,0)$ 以段起点作零时刻。逐支计算 $\int_0^T a e^{-2at}z(a,0)^2dt=\tfrac12(1-e^{-2aT})z(a,0)^2$。对谱积分就是总耗散，恰是该段支路储能的减少。若保持应变直到 $T\to\infty$，所有 $a>0$，由单调收敛，原支路储能全转化为耗散；平衡弹簧的储能不变。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 记 $g=g_1+g_2$、$\bar a=(g_1a_1+g_2a_2)/g$。由 $e^{-ta}$ 对 $a$ 凸，误差 $g_1e^{-ta_1}+g_2e^{-ta_2}-g e^{-t\bar a}\ge0$；若 $t>0$ 且两速率不同，则严格为正。用平均速率作 Taylor 展开，线性项抵消，区间上的二阶导数至多为 $t^2e^{-ta_1}$。加权的平方偏差和为 $g_1g_2(a_2-a_1)^2/g$，故误差至多
$$
\tfrac12 t^2e^{-ta_1}\frac{g_1g_2}{g}(a_2-a_1)^2.
$$
当其中一份权重接近零，这个界自然减小。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 在每格 $r=u_h-u=(t-t_j)(t_{j+1}-t)\ge0$，故 $\|r\|_\infty\le h_{\max}^2/4$，且 $r$ 在每个节点为零。在节点 $t_n$ 处，平衡弹簧项差与 $K(0)r(t_n)$ 都消失；由（13.5）证明中的积分分部，离散加载的应力减准确应力为 $\int_0^{t_n}K'(t_n-s)r(s)ds\le0$。其绝对值至多为 $[M_\mu-K(t_n)]h_{\max}^2/4\le M_\mu h_{\max}^2/4$，既有符号也有二阶上界。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 此时 $F(t,s)=Q(t)Q(s)^T$，所以 $F(t,s)F(t,s)^T=I$。代入变分式得 $A(t)=Q(t)[I+e^{-t/\tau}(A(0)-I)]Q(t)^T$。初态为 $I$ 时始终是 $I$，聚合物应力为零。初态不平衡时原有构象会同时旋转和松弛。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** $A(t)=I+e^{-t/\tau}(A(0)-I)$，同一组正交特征向量给出 $a_i(t)=1+e^{-t/\tau}(a_i(0)-1)$。自由能的零仅对应所有特征值为一；若初态不平衡，任何有限 $t$ 有未消失的特征值偏差，所以只能渐近到零。无输入时，由定理 14.2 在每个有限时刻严格下降。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 线性流反向的算子范数按 Grönwall 有 $\|F(t,s)^{-1}\|_{\mathrm op}\le e^{M(t-s)}$，故最小奇异值至少为 $e^{-M(t-s)}$。令 $\delta=2M+1/\tau$，变分式两项对单位向量取二次型，给
$$
\lambda_{\min}(A(t))\ge e^{-\delta t}\lambda_{\min}(A(0))
+\frac{1-e^{-\delta t}}{1+2M\tau}.
$$
积分贡献不能忽略：它来自各时刻注入的平衡构象。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 此时 $\log\det A=0$，而 $\operatorname{tr}A=5/2$，故 $\Psi=\eta_{\mathrm p}/(4\tau)$。逆矩阵只交换两个对角项，所以 $\operatorname{tr}(A+A^{-1}-2I)=1$，耗散为 $\eta_{\mathrm p}/(2\tau^2)$。行列式记录两特征值的乘积，并不说明每个方向都已恢复平衡。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 记 $D_1=(L_1+L_1^T)/2$。对参数微分得 $A=I+\varepsilon B+O(\varepsilon^2)$，其中 $\dot B=2D_1-B/\tau,\ B(0)=0$。这也可由把 $I+\varepsilon B$ 代入原方程得到：剩余源项为 $O(\varepsilon^2)$，有限时间的线性演化保持该估计。故
$$
\sigma_{\mathrm p}(t)=\varepsilon\,\frac{2\eta_{\mathrm p}}\tau
 \int_0^t e^{-(t-s)/\tau}D_1(s)\,ds+O(\varepsilon^2).
$$
这是指数松弛核记忆；它是小梯度的一阶响应，不是有限形变的完整张量方程。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** $s=2$ 给 $A_\infty=\bigl(\begin{smallmatrix}9&2\\2&1\end{smallmatrix}\bigr)$，行列式为 $9-4=5$。剪切应力为 $2\eta_{\mathrm p}/\tau$，第一法向应力差为 $(9-1)\eta_{\mathrm p}/\tau=8\eta_{\mathrm p}/\tau$。非零法向差与剪切黏度为常数并不矛盾。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** $1-e^{-u}=u+O(u^2)$，而 $1-(1+u)e^{-u}=u^2/2+O(u^3)$。因此 $A_{12}=g t+O(t^2)$，$A_{11}-1=g^2t^2+O(t^3)$。若 $g\ne0$，剪切分量先在一阶出现，法向分量差从二阶开始。若 $g=0$，二者均恒为平衡值。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** $\xi=1/4$ 时两对角主值为 $2,2/3$，且 $r=1/(4\tau)$，故聚合物平面伸长黏度为 $(\eta_{\mathrm p}/\tau)(2-2/3)\cdot4\tau=16\eta_{\mathrm p}/3$。在 $\xi=1/2$，两个对角分量从 $1$ 出发分别为 $1+u$ 与 $1/2+(1/2)e^{-2u}$；没有有限稳态也不妨碍任意有限时刻求出解。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 逆矩阵为 $\frac15\bigl(\begin{smallmatrix}1&-2\\-2&9\end{smallmatrix}\bigr)$，所以 $\operatorname{tr}(A+A^{-1}-2I)=10+2-4=8$，耗散为 $4\eta_{\mathrm p}/\tau^2$。由 $D_{12}=D_{21}=g/2$，输入功为 $\sigma_{\mathrm p}:D=\eta_{\mathrm p}g^2=4\eta_{\mathrm p}/\tau^2$，恰抵消，符合稳态自由能不变。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 令 $s=\tau g>0$，仍以 $u=t/\tau$ 记时间。$A_{22}=1$，反向后的剪切分量解为 $A_{12}=-s+2s e^{-u}$，在 $u=\log2$ 唯一变号。对 $A_{11}-1-2s^2$ 写方程，初值为零，右边常数项约去后为 $-4s^2e^{-u}$，积分因子给 $A_{11}=1+2s^2-4s^2ue^{-u}$。因此 $t=\tau\log2$ 时 $N_1=2(\eta_{\mathrm p}/\tau)s^2(1-\log2)>0$；法向应力差未随剪切应力一起清零。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解答 16.1。** $\operatorname{tr}(QAQ^T)=\operatorname{tr} A$，故乘子保持。又 $\sigma_{\mathrm p}'=Q\sigma_{\mathrm p}Q^T$，$D'=QDQ^T$（坐标梯度附加项反对称），所以迹内积 $\sigma_{\mathrm p}:D$ 保持。若 $L$ 反对称，则 $A=I$ 给 $LA+AL^T=0$、$f_b(d)I-I=0$，因唯一性一直是解，所以没有聚合物应力。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解答 16.2。** $D=0$，故
$$
r'=-\frac{f_b(r)r-d}{\tau}=-\frac{b(r-d)}{\tau(b-r)}.
$$
若 $r>d$ 则下降，若 $r<d$ 则上升；初始恰为 $d$ 时保持，其他初值不能穿过常值解，因标量初值唯一。若单调极限不是 $d$，右端在其邻域有严格非零固定符号与正模下界，与有限极限矛盾。这样即使各特征方向仍在转，迹也只有这一条标量松弛。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解答 16.3。** 由 $\delta\le(b-r(0))/2$，$r_*=b-\delta>r(0)$；由 $\delta\le(b-d)/2$，$r_*\ge b/2$。于是
$$
f_b(r_*)r_*=\frac{(b-d)r_*}{\delta}\ge
\frac{b(b-d)}{2\delta}\ge2(2\tau B b+d).
$$
因此 $2Br_*+d/\tau-f_b(r_*)r_*/\tau<0$，迹的首次接触论证保证不越过 $r_*$。该余量只用速度梯度界、参数和初值的迹，不用初始最小特征值；正定性本身仍需单独的合同变换证明。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解答 16.4。** 当 $L=0$、$A$ 为标量乘 $I$ 时右端仍为标量乘 $I$，所以按唯一性一直如此。迹满足练习 16.2 的式子。分离变量，积分 $(b-r)/(r-d)=(b-d)/(r-d)-1$ 得
$$
(b-d)\log\frac{|r(t)-d|}{|r_0-d|}-(r(t)-r_0)=-\frac b\tau t .
$$
轨迹未在有限时间到达 $d$（否则可从该点反向唯一为常值），故对数合法。在 $r=d$ 附近，$r'=-(b/(\tau(b-d)))(r-d)+O((r-d)^2)$，线性松弛率为 $b/(\tau(b-d))$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解答 16.5。** 固定 $r=\operatorname{tr}A$ 时，$f_b(r)=(b-d)/(b-r)\to1$。因此松弛项与聚合物应力回到第十四章。又
$$
-(b-d)\log\frac{b-r}{b-d}=-(b-d)\log\left(1-\frac{r-d}{b-d}\right)\longrightarrow r-d.
$$
所以自由能回到相应的迹减对数行列式。耗散的迹也趋于 $\operatorname{tr}(A+A^{-1}-2I)$。若 $r$ 随 $b$ 走并与 $b$ 只差固定量，$f_b(r)$ 可以变得任意大；上述展开只用于固定构象或保持在有限构象范围内，不能统一过伸长边界。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解答 17.1。** 写 $f=1+\epsilon$，则 $(1+\epsilon)^2\epsilon=2w^2/b$。从 $0\le\epsilon\le 2w^2/b$ 得 $\epsilon=2w^2/b+O(w^4)$。因此有效黏度为 $\eta_{\mathrm p}(1-2w^2/b+O(w^4))$，$N_1=(2\eta_{\mathrm p}/\tau)w^2+O(w^4)$。线性剪切应力的系数在零速率处仍对应 $\eta_{\mathrm p}$，首个黏度下降才在平方阶出现。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解答 17.2。** $f$ 由 $w^2$ 决定不变，所以迹、两个对角分量和 $N_1$ 均不变。$A_{12}=w/f^2$、$\sigma_{12}=\eta_{\mathrm p}g/f$ 随 $g$ 反号。这是在两个固定速率上分别达到的稳态；如果在有限时刻换向，构象是由时间方程生成的连续状态，不会因为 $L$ 切换就瞬时跳成另一稳态，应力也不能由稳态式直接替换。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解答 17.3。** 此时 $2w=\sqrt2<3/2$，且
$$
b(3/2-1)\big((3/2)^2-4w^2\big)=32(1/2)(9/4-2)=4=8w^2.
$$
由唯一性 $f=3/2$。两个主值为 $(3/2-\sqrt2)^{-1}$ 与 $(3/2+\sqrt2)^{-1}$，其和为 $3/(9/4-2)=12<32$。同样大小的加载，在两个方向上的分母一减一加，导致长轴上的构象远大于短轴。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解答 17.4。** 从拉伸标量式可知 $w\downarrow0$ 时 $f\to1$；例如 $w<1/4$ 时 $f\ge1$ 使 $f-1\le8w^2/[b(1-4w^2)]$。应力差除以 $e$ 为
$$
\eta_{\mathrm p}\,\frac f w\left(\frac1{f-2w}-\frac1{f+2w}\right)
=\frac{4\eta_{\mathrm p} f}{f^2-4w^2},
$$
所以小 $w$ 极限是 $4\eta_{\mathrm p}$，与 Oldroyd-B 的低速极限一致。大 $w$ 时 $f$ 不再接近 $1$，而是 $2w+1/b+o(1)$，所以该比值趋于 $2b\eta_{\mathrm p}$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解答 17.5。** 固定 $w=1$，推论给 $A_{11}/b\to(2w-1)/(2w)=1/2$，$f\to2w=2$，故 $A_{22}\to1/(f+2w)=1/4$。固定有限 $b$ 而让 $w$ 增大，定理 17.2 给 $A_{11}\to b$，所以 $A_{11}/b\to1$。前者撤走材料伸长上限、加载率保持；后者材料不变而加载率升高，不能把两条结论当成相同极限。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 速率为零时两个方程各自衰减：
$$
B=B_0 e^{-u},\qquad N=N_0 e^{-u},\qquad
\det A=1+N_0 e^{-u}-B_0^2 e^{-2u}.
$$
最后一式也等于 $(1-e^{-u})+e^{-u}\det A(0)+B_0^2(e^{-u}-e^{-2u})$，所以只要 $\det A(0)>0$ 就一直为正。构象的一阶方程没有冲量，$A$ 连续，故停止瞬间聚合物剪切应力等于 $GB_0$；除非它原来恰为零，否则不能跳为零。牛顿溶剂的剪切读数正比于速率，速率一停便归零。这两部分不应合并成一个共同的瞬时衰减。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 把 $B=p\cos u+q\sin u$ 代入 $B'+B=\cos u$，得 $p+q=1,\ q-p=0$，故 $p=q=1/2$。于是 $2wB=\tfrac12(1+\cos2u+\sin2u)$。取 $N=m+c\cos2u+d\sin2u$，从方程得 $m=1/2,\ c+2d=1/2,\ d-2c=1/2$，即
$$
N=\frac12-\frac1{10}\cos2u+\frac3{10}\sin2u .
$$
波动振幅是 $\sqrt{10}/10$，故最大、最小值为 $1/2+\sqrt{10}/10$ 和 $1/2-\sqrt{10}/10$。当 $B=0$，$u=-\pi/4$ 模 $\pi$，所以 $\cos2u=0,\ \sin2u=-1$，这时 $N=1/5$ 并未归零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 三个无量纲读数依次为
$$
\overline N=\frac{W^2}{1+\Omega^2},\qquad
\operatorname{amp}_{2\Omega}(N)=\frac{W^2}{\sqrt{1+\Omega^2}\sqrt{1+4\Omega^2}},\qquad
\operatorname{amp}_{\Omega}(B)=\frac{|W|}{\sqrt{1+\Omega^2}} .
$$
固定 $W$ 时，前两项随 $\Omega^{-2}$ 消失，非零 $W$ 时主系数分别是 $W^2,W^2/2$；剪切振幅随 $\Omega^{-1}$ 消失。固定 $\Gamma$ 则取 $W=\Gamma\Omega$，三项分别趋于 $\Gamma^2,\Gamma^2/2,\Gamma$，都不为零。得到聚合物应力读数时三项乘相同的 $G$。本题未将溶剂另外贡献的 $\eta_{\mathrm s}g$ 算作聚合物剪切振幅。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 在历史积分把 $u$ 换成 $u+P/2$，被积的 $w$ 反号，所以 $B$ 反号。于是 $wB$ 在半周期平移下不变，第二条历史积分也不变。只要 $w=0$ 几乎处处，两个读数都为零；反过来 $\overline N=2\,\overline{B^2}=0$ 迫使连续函数 $B$ 在整周期恒为零，(18.1) 再给 $w=B'+B=0$ 几乎处处。半周期性质来自换号对称，但平均值恒等式不需要该额外对称。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 在 $0\le u\le a$ 有 $B(u)=W+(B(0)-W)e^{-u}$。半周期换号使 $B(a)=-B(0)$，联立得
$$
B(0)=-W\frac{1-e^{-a}}{1+e^{-a}}=-W\tanh(a/2).
$$
两半周期的 $wB$ 完全相同，因此
$$
\overline N=\frac{2W}{a}\int_0^a B(u)\,du
=2W^2\left(1-\frac{2\tanh(a/2)}{a}\right).
$$
最后一步用了 $(1+\tanh(a/2))(1-e^{-a})=2\tanh(a/2)$。当 $a\to\infty$，上式趋于 $2W^2$；乘 $G$ 后等于任一符号的恒剪切的法向差 $2\eta_{\mathrm p}\tau g^2$。当 $a\downarrow0$，由 $\tanh(a/2)=a/2-a^3/24+O(a^5)$，平均量为 $W^2a^2/6+O(a^4)$，因频繁反转而变小。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**习题 19.1 解。** 常矩阵的基解给 $P=\operatorname{diag}(e^{gT},e^{-gT})$，故 $\rho(P)=e^{gT}$。判据是 $g<1/(2\tau)$，临界恰为 $g=1/(2\tau)$。沿第一主轴的源项为
$$
q=\frac1\tau\int_0^T e^{(2g-1/\tau)(T-s)}\,ds,
$$
在临界为 $T/\tau$，且齐次周期系数 $e^{(2g-1/\tau)T}=1$。因此每周期 $A_{11}$ 正好多 $T/\tau$，与第十五章临界式 $A_{11}(t)=A_{11}(0)+t/\tau$ 一致。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**习题 19.2 解。** 两段为相反的对角梯度，第二段变形是第一段的逆，故 $P=I$。于是 $W=e^{-h/\tau}I$，$\rho(W)<1$ 对任意有限 $g$ 都成立。由周期固定点得到
$$
A_*=(1-e^{-2h/\tau})^{-1}Q .
$$
全过程的 $F(T,s)$ 都是对角矩阵，所以 $Q$ 对角且 $A_*$ 也对角。这不表示每段都不伸长；周期内某些分量可很大，稳定只要求重复整个周期时不继续累积无界。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**习题 19.3 解。** 后做的阶段左乘，故
$$
P=Y(-a)X(-a)Y(a)X(a)
=\begin{pmatrix}1-a^2&-a^3\\a^3&1+a^2+a^4\end{pmatrix}.
$$
各因子行列式一，所以 $\det P=1$，矩阵迹 $2+a^4$。当 $a\ne0$，特征值是两个正的倒数，较大者满足 $\log\rho(P)=2\operatorname{arsinh}(a^2/2)$；$a=0$ 时同式给零。吸引的周期解条件等价于
$$
a^2<2\sinh\!\left(\frac{T}{4\tau}\right).
$$
中间两阶段对换后，先后变成 $X(a),X(-a),Y(a),Y(-a)$；相邻逆矩阵抵消，$P=I$，于是任意 $a$ 都稳定。原序和新序的速度梯度积分均等于零：每种剪切都有一正一反，段长又相同。差异只来自不交换的次序，不来自平均梯度。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**习题 19.4 解。** 记 $\mu=\rho(P)>1$，(19.3) 等价于 $0<\tau<\tau_c=T/(2\log\mu)$。沿题给复向量取固定点式 (19.4) 得
$$
v^*A_*v=\frac{q(\tau)}{1-\mu^2 e^{-T/\tau}},\qquad q(\tau)=v^*Q(\tau)v.
$$
在 $\tau$ 接近正数 $\tau_c$ 的紧区间上，(19.1) 的积分核连续于 $\tau$ 且有共同可积上界，故 $q(\tau)\to q(\tau_c)>0$。函数 $\mu^2 e^{-T/\tau}$ 在 $\tau_c$ 等于一，导数为 $T/\tau_c^2$，所以
$$
v^*A_*v\sim
\frac{q(\tau_c)\tau_c^2}{T}\frac1{\tau_c-\tau}.
$$
这个常数由一个固定投影的周期内源项决定；不要求 $P$ 对称，也没有断言整个矩阵的范数必以同一常数发散。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**习题 19.5 解。** 将传播从 $s$ 分段写成
$$
F(s+T,s)=F(s+T,T)F(T,0)F(0,s)=F(s,0)\,P\,F(s,0)^{-1}.
$$
最后一步用梯度周期性，同一个相位图的传播矩阵可逆，故两个整周期矩阵相似，谱半径相同。若 $A$ 为正定周期解，则从 $s$ 到 $s+T$ 自由能的净变化为零。沿一周期积分能量式给
$$
\int_s^{s+T}\sigma_{\mathrm p}:D\,dt
=\frac{\eta_{\mathrm p}}{2\tau^2}\int_s^{s+T}\operatorname{tr}(A+A^{-1}-2I)\,dt\ge0.
$$
由正定构象的特征值逐一满足 $a+a^{-1}\ge2$，右侧非负。瞬时功可以正负交替，但周期总聚合物功恰好付给松弛耗散，而非积在构象里。若另计溶剂，其非负耗散另加，不改变这里的聚合物等式。

</div>

## 第二十章

[返回本章习题](20_hookean_brownian_dumbbells_and_exact_moment_closure.md#习题)。

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** $L=0$、$\tau=2$ 时，$\Phi(t,0)=e^{-t/4}I$，故 $m(t)=e^{-t/4}(0,1)^{\mathsf T}$。由式 (20.4)，
$$
 A(t)=I+e^{-t/2}(A(0)-I)
      =\operatorname{diag}(1-e^{-t/2},1+3e^{-t/2}).
$$
取 $t=2\log2$ 得 $A=\operatorname{diag}(1/2,5/2)$、$m=(0,1/\sqrt2)^{\mathsf T}$。虽然初始第一方向二阶矩为零，布朗积分协方差在它上也给 $1-e^{-t/2}>0$，没有被初态约束住。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** $M=L-I/(2\tau)$ 上三角，两特征值均为 $-1/(2\tau)$，故 Hurwitz。把 $A_*=\begin{pmatrix}a&c\\ c&d_0\end{pmatrix}$ 放入 $\dot A=0$，得到 $d_0=1,\ c=\tau\gamma d_0=2,\ a=1+2\tau\gamma c=9$。于是 $A_*=\begin{pmatrix}9&2\\2&1\end{pmatrix}$，行列式 $9-4=5>0$。速度梯度不是对角矩阵，平衡协方差仍存在；两个坐标的连接向量在平衡并不独立。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** $M=\operatorname{diag}(0,-1)$，所以 $A_{11}'=1$、$A_{22}'=-2A_{22}+1$，非对角元由初始零保持零。解得
$$
 A_{11}(t)=1+t,\qquad A_{22}(t)=\tfrac12+\tfrac12e^{-2t}.
$$
第一主方向的确定性伸长恰好抵消线性回弹，导致 $M$ 的特征值为零；布朗运动却继续注入 $1$ 的二阶矩速率，因而不是稳态。第二方向仍有净回复，平衡到 $1/2$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 设 $t\ge s$，平衡下 $\mathbb E|R_s|^2=\mathbb E|R_t|^2=d$。取式 (20.5) 的迹得 $\mathbb E(R_s^{\mathsf T}R_t)=d e^{-(t-s)/(2\tau)}$，所以
$$
 \mathbb E|R_t-R_s|^2=2d\big(1-e^{-(t-s)/(2\tau)}\big).
$$
一般用 $|t-s|$ 替代差值；在相隔很久时趋于 $2d$。各时的构象都维持不变，却不意味着一根链没有运动。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 两种初始分布均零均值、二阶矩一，故 (20.4) 给所有时刻二阶矩一。设 $a=e^{-t/(2\tau)}$、$b^2=1-a^2$，则 $R_t=aR_0+bZ$，其中 $Z$ 为独立标准正态。若 $R_0$ 正态，$R_t$ 仍标准正态，四阶矩为 $3$。若 $R_0$ 对称取 $\pm1$，奇次交叉项期望为零，四阶矩为
$$
  a^4+6a^2b^2+3b^4=3-2a^4.
$$
对每个有限 $t$ 此值小于 $3$，无穷远才趋同。这表明二阶矩方程已闭合，并不等于有限时刻的整个分布由该矩唯一确定。

</div>

## 第二十一章

[返回本章习题](21_fene_equilibrium_and_peterlin_closure_error.md#习题)。

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 由 (21.3)，真实 $A_{\mathrm{eq}}=(10/14)I=(5/7)I$ 且 $T_{\mathrm{eq}}=I$。将该 $A$ 代入未校准式 (21.4)，分母 $1-(10/7)/10=6/7$，故 $T_{\mathrm P}=(5/6)I$。未校准模型在无流要求 $T_{\mathrm P}=I$，令平衡 $A=aI$，解 $a/(1-2a/10)=1$ 得 $a=5/6$。这里两个 $5/6$ 分属“真实平衡代进近似回弹”和“近似模型的平衡构象”，数值相同不代表量相同。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 此时 Beta 参数 $a=3/2,c=5$。用一次、两次 Beta 递推分别得
$$
 \mathbb E S=\frac{a}{a+c}=\frac3{13},\qquad
 \mathbb E S^2=\frac{a(a+1)}{(a+c)(a+c+1)}=\frac1{13}.
$$
方差是 $1/13-9/169=4/169$。真实径向平方均值为 $b\mathbb E S=24/13$；由各向同性平均分到三个对角元，每个 $8/13$，也等于式 (21.3) 的 $8/(8+3+2)$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 等概率给 $A=\operatorname{diag}(1/2,2)$，故 $\operatorname{tr}A=5/2$、闭合分母 $1-(5/2)/10=3/4$。对两个真实伸长，分母分别为 $9/10$ 与 $6/10$。因此
$$
T=\operatorname{diag}(5/9,10/3),\qquad
T_{\mathrm P}=\operatorname{diag}(2/3,8/3).
$$
迹的真值减近似为 $35/9-10/3=5/9>0$，第一方向的真值减近似却是 $-1/9$，第二方向为 $2/3$。因为第一方向只在较短状态贡献，应取较小的回弹放大；用同一平均分母反而高估了它。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 各向异性权重给 $A=\operatorname{diag}(3/4,1/4)$，迹为一。这里每个状态都满足 $|R|^2=1$，所以不论方向，分母是同一个 $1-1/b$，可以直接提出期望。于是
$$
 T=T_{\mathrm P}(A)=\frac{b}{b-1}\operatorname{diag}(3/4,1/4).
$$
平均代换在此恰好成立，依赖的是伸长的零方差，不要求方向均匀。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 真实微观平衡对角元 $A_0=5/7$，归一后的上界 $B=b/A_0=14$。式 (21.6) 在 $A'=I$ 时系数 $(14-2)/(14-2)=1$，得到 $I$；当 $A'=\operatorname{diag}(2,1)$，其迹为 $3$，系数为 $(14-2)/(14-3)=12/11$，结果 $\operatorname{diag}(24/11,12/11)$。真实回弹要对不同长度和方向的分布求期望，而一个二阶矩没有确定这个分布；在平衡对齐尺度，只给第一式设定了正确零点，不能证明第二式对任意实现该构象的微观分布都精确。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 根据 (22.3)，对角元方差为 $2/m=1/50$，非对角元方差为 $1/m=1/100$。由 (22.4)，总体均方误差为
$$
 \frac{(\operatorname{tr}I_3)^2+\operatorname{tr}(I_3^2)}{100}
 =\frac{9+3}{100}=\frac3{25}.
$$
令 $B=C=I_3$，(22.5) 给迹估计方差为 $2\operatorname{tr}I_3/100=3/50$。迹的均值是三，Frobenius 误差则包括所有九个矩元的平方差，两种误差并不相同。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 该矩阵正定（首主子式为二，行列式为五）。对 $(i,j,k,l)=(1,1,2,2)$，(22.3) 给两个配对都为 $A_{12}^2=1$，因此
$$
 \operatorname{Cov}(\widehat A_{11},\widehat A_{22})=2/20=1/10 .
$$
对 $(i,j,k,l)=(1,2,1,2)$，配对分别为 $A_{11}A_{22}=6$、$A_{12}A_{21}=1$，故 $\operatorname{Var}(\widehat A_{12})=7/20$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** $\operatorname{tr}B=\operatorname{tr}C=0$，$B^2=C^2=I_2$ 且 $\operatorname{tr}(BC)=0$。所以 (22.5) 给两个读数均值为零、方差均为 $4/m$、交协方差为零。但交协方差为零不推出一般二次型独立。例如取 $m=1$、$(X,Y)$ 为标准二维高斯，两个读数是 $D=X^2-Y^2$ 和 $E=2XY$。由极坐标 $X=r\cos\theta,Y=r\sin\theta$，$D=r^2\cos2\theta,E=r^2\sin2\theta$。半径、角度独立，角度均匀分布。由密度 $re^{-r^2/2}$ 得 $\mathbb E r^8=2^4\cdot4!=384$，而角平均 $\cos^2(2\theta)\sin^2(2\theta)$ 为 $1/8$，所以 $\mathbb ED^2E^2=48$。另一方面 $\mathbb ED^2\cdot\mathbb EE^2=4\cdot4=16$。若独立则这两个量应相等，矛盾。故这对零协方差的二次型并不独立。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 由定理22.4，秩几乎必然为 $\min(4,2)=2$。两个高斯向量的张成空间几乎必然二维，所以两个外积之和有两个零特征值。但是这个随机二维空间随抽样改变。无偏性只说 $\mathbb E\widehat A_2=A$，而不要求每个样本实现都精确等于 $A$；秩和取期望不可线性交换。因此期望矩阵完全可以有秩四，并不与每个实现的秩为二矛盾。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 取 $d=3,\epsilon=1/4$，(22.6) 给失败概率至多
$$
 \min\left(1,\frac{3\cdot4}{m(1/4)^2}\right)
 =\min(1,192/m).
$$
令 $192/m\le0.05$ 即得 $m\ge3840$。这是用整个矩阵的 Frobenius 均方误差、再用 Markov 不等式控制算子范数所得的充分样本量。这些步骤可能都比较保守，故不应宣称3840是实际所需的最小值。若有更精确的高斯矩阵谱集中估计，可另行降低充分样本量。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 这里 $g_B(R_t)=|R_t|^2$，均值为 $\operatorname{tr}I_3=3$，瞬时方差为 $2\operatorname{tr}I_3=6$。取 $h=\tau\log2$，则 $e^{-h/\tau}=1/2$，代入 (23.3) 得相隔这段时间的协方差为 $6/2=3$。归一化相关恰为 $1/2$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** $\operatorname{tr}B^2=2$、$T^2=4\tau^2$，括号中的量为
$$
 \tau(2\tau)-\tau^2(1-e^{-2})
 =\tau^2(1+e^{-2}).
$$
故 (23.4) 给方差 $2(1+e^{-2})$。单个瞬时样本方差为四，因而有效样本数是
$$
 m_{\rm eff}(2\tau)=\frac4{2(1+e^{-2})}
                   =\frac2{1+e^{-2}}.
$$
这比把连续时间长度直接换成“两根独立链”所假想的数值小，反映窗内关联。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 有 $q=e^{-\Delta/\tau}=1/2$、$\operatorname{tr}B^2=1$。代入 (23.7)，方括号为
$$
 3+2[2(1/2)+1(1/2)^2]=3+2(5/4)=11/2.
$$
所以方差为 $2(11/2)/9=11/9$。若使用三根独立链，每根瞬时方差二，则独立样本平均的方差是 $2/3$。因此三次等间距相关读数的平均方差比三根独立链的平均方差更大，其等效独立样本数为 $2/(11/9)=18/11$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** $q=1/3$ 时，(23.9) 的渐近方差放大倍数为
$$
 \frac{1+q}{1-q}=\frac{4/3}{2/3}=2.
$$
相对独立平均的方差等效有效样本数为记录数的 $1/2$（渐近意义）。即使间距固定，正相关的邻近读数仍然在方差双和中作出非零贡献：它们不是独立样本；随着记录数增大，相对方差倍数也不会自动趋一。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 对 $T=\tau$，(23.6) 的括号等于 $\tau^2e^{-1}$，因此 $m_{\rm eff}(\tau)=e/2$。单根链估计的 Frobenius 均方误差为 $3(3+1)/(e/2)=24/e$；四根链独立且无偏，取平均使所有误差分量的方差除以四，其结果为
$$
 \mathbb E\left\|\frac14\sum_{j=1}^4\bar A_T^{(j)}-I_3\right\|_F^2
 =\frac6e .
$$
这个等式要求每根无流 Hookean 链都由标准中心高斯平衡初态起步，初态和后续布朗增量相互独立，四根链之间也独立。若初态非平衡，需补计平均的偏差；若各链共用相关噪声或初态，也不能直接使用四分之一的方差缩放。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 此时 $\delta=\sqrt{1+8}=3$，且 $\cosh(3\log2)=65/16$、$\sinh(3\log2)=63/16$。定理中的根号内为 $65/16+(5/3)(63/16)=85/8$，因此

$$
Z_{\log2}(-2)=\frac{\sqrt2}{\sqrt{85/8}}=\frac4{\sqrt{85}}.
$$

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 由变常数式 $X_s=e^{-s}x+\sqrt2\int_0^s e^{-(s-r)}dW_r$。积分的均值为零，后项的方差为 $1-e^{-2s}$，所以 $\mathbb E_x X_s^2=1+(x^2-1)e^{-2s}$。积分得

$$
\mathbb E_x J_T=T+\frac{x^2-1}{2}(1-e^{-2T}).
$$

对 $T>0$ 其等于 $T$ 当且仅当 $x^2=1$；$T=0$ 时任意初态都满足等式。随机平衡初态也因 $\mathbb E X_0^2=1$ 而无偏。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 双时间积分按 $t\ge s$ 合并为

$$
\operatorname{Var}(J_T)=4\int_0^T(T-h)e^{-2h}dh
=2T-1+e^{-2T}.
$$

展开指数，短窗为 $2T^2+O(T^3)$；长窗为 $2T-1+O(e^{-2T})$，首项 $2T$。短窗的构象几乎不变化，正是瞬时平方方差二乘时间平方；长窗的持续相关只产生有限积分相关时间，因此方差只按时长的一次方增长。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 两个参数是 $2q$ 和 $-q$；都需小于 $1/4$，即 $-1/4<q<1/8$。在此区间中变换为 $Z_T(2q)Z_T(-q)$。若只看正方向，公式保证的区间为 $q<1/8$，没有左端限制。负特征值使负参数下的部分轨道反而受到指数放大，故必须新增长度限制；这些是公式的保证区间，不是有限窗的最大全体收敛区间。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 归一化时长为 $T=8/(2\cdot2)=2$，积分参数为 $q=2\tau\eta=-2$，故 $\delta=3$，直接得到

$$
\mathbb E e^{-\frac12\int_0^8R_t^2dt}
=\frac e{\sqrt{\cosh6+\frac53\sinh6}}.
$$

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** $q_2=(1-1/4)/4=3/16$；$q_{1/2}=(1-4)/4=-3/4$。两个率分别为 $(2+1/2-2)/4=1/8$ 与 $(1/2+2-2)/4=1/8$。定理25.2 因而给出

$$
\lim_{T\to\infty}T^{-1}\log\mathbb P(Y_T\ge2)
=\lim_{T\to\infty}T^{-1}\log\mathbb P(Y_T\le1/2)=-1/8.
$$

这里相等的是指数率，不表示有限时长的两事件概率相等。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** $I'(y)=(1-y^{-2})/4$，$I''(y)=1/(2y^3)>0$，所以严格凸，最小点为 $y=1$。当 $y\downarrow0$ 时，$I(y)\sim1/(4y)$；当 $y\to\infty$ 时，$I(y)\sim y/4$。两端都发散，但低平均趋零的代价按倒数增长，高平均的代价按一次方增长，不能用一个全局二次函数准确替代。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** $\Lambda'(-3/4)=1/\sqrt4=1/2$，所以重加权后的平均集中在 $1/2$。此时 $\Lambda(-3/4)=(1-2)/2=-1/2$，且 $q_y y=-3/8$。故

$$
\Lambda(q_y)-q_yy=-\frac12+\frac38=-\frac18.
$$

原概率的指数为上述值，即 $-I(1/2)$；重加权使该平均变为典型的，而变换的逆向因子精确补回原概率指数。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 此阈值大于均值三。由独立乘积变换，$I_3(6)=3I(2)=3/8$，故归一时间极限是 $-3/8$。若 $\tau=2$，则 $T=H/4$，从而 $H^{-1}\log\mathbb P(Y_{H/4}^{(3)}\ge6)$ 趋于 $-3/32$。同一个时间平均在两种单位下数值相同，只有概率指数分母的时间量纲发生变化。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** $I(1/2)=1/8$，$I(3/2)=(3/2+2/3-2)/4=1/24$，所以下尾的率较大。由两个精确尾指数相减，

$$
\lim_{T\to\infty}\frac1T\log
\frac{\mathbb P(Y_T\le1/2)}{\mathbb P(Y_T\ge3/2)}
=-\frac18+\frac1{24}=-\frac1{12}.
$$

因而等量的负偏差在这里指数上更罕见。只保留 $\xi^2/4$ 时，$\xi=-1/2$ 与 $\xi=1/2$ 给相同数值，无法表现精确率函数分母 $y$ 带来的不对称。

</div>
