# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答。** 力为 $-4.0\,\mathrm N$，所以定义 1.3 要求 $V'(q)=4.0\,\mathrm N$。结合 $V(0)=0$，得 $V(q)=(4.0\,\mathrm N)q$。按定义 1.1 的牛顿方程，加速度恒为 $-2.0\,\mathrm{m\,s^{-2}}$。积分两次并代入初值，用秒和米的数值写为
$$
v(t)=3-2t,\qquad x(t)=3t-t^2.
$$
势能和轨道分别为 $C^1$、$C^2$，且满足命题 1.4 的方程，因此机械能恒等于初始值。初始势能为零，初始动能为 $\tfrac12(2.0)(3.0)^2\,\mathrm J=9.0\,\mathrm J$。

令 $x(t)=2$，得到 $t^2-3t+2=0$，两根为 $1,2$，都非负。在 $t=1.0\,\mathrm s$ 时，速度为 $+1.0\,\mathrm{m\,s^{-1}}$，向正方向通过；在 $t=2.0\,\mathrm s$ 时，速度为 $-1.0\,\mathrm{m\,s^{-1}}$，向负方向通过。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答。** 命题 1.4 证明中的求导式不依赖牛顿方程，只依赖 $V$ 和 $x$ 的可微性。对恒定的机械能求导，有
$$
0=\dot x(t)\bigl(m\ddot x(t)+V'(x(t))\bigr).
$$
所以在 $\dot x(t)\ne0$ 的任何时刻，括号内的量必为零。

令 $G(t)=m\ddot x(t)+V'(x(t))$。由题设正则性，$G$ 连续。若 $G$ 在某个时刻不为零，它会在该时刻附近的一个开子区间上处处非零。由上式，$\dot x$ 在这个子区间上恒为零，于是中值定理说明 $x$ 在那里恒定。这与附加假定矛盾，故 $G$ 在整个 $I$ 上为零。

去掉附加假定，取 $I=U=\mathbb R$，在国际单位制数值记法下令 $m=1$、$V(q)=q$、$x(t)\equiv 0$。此时机械能恒为零，但 $m\ddot x=0$ 而 $-V'(x)=-1$，并不满足牛顿方程。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答。** 对任一满足初值的 $C^2$ 解，命题 1.4 给出 $e=\tfrac12(-1)^2-\tfrac12(1)^2=0$，所以 $\dot x^2=x^2$。在含 $0$ 且 $x>0$ 的最大时间区间内，$\dot x$ 非零。按命题 1.5，它的符号不变；因为 $\dot x(0)=-1$，所以 $\dot x=-x$。乘积法则给出 $\frac{d}{dt}(e^t x(t))=e^t(x(t)+\dot x(t))=0$，代入初值便得 $x(t)=e^{-t}$。

若这个正值区间在解的定义域内有一个有限端点 $t_*$，连续性给出 $x(t_*)=e^{-t_*}>0$，正值区间就还能延长，矛盾。另一方面，$e^{-t}$ 本身在全实轴上满足 $\ddot x=x=-V'(x)$ 和给定初值，故得到的轨道可延续到任意有限时间。它只在 $t\to+\infty$ 时趋于 $0$。

由于 $V(q)=-q^2/2\le0=e$ 对所有实数 $q$ 成立，能量允许的集合是 $\mathbb R$。而 $t\ge0$ 时，这条轨道实际只经过 $(0,1]$。满足能量不等式的位置并不一定会被给定轨道经过。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答。** 初始位置为零且 $v_0>0$。按命题 1.7，$x(t)=A\sin(\omega t)$，其中 $A=v_0/\omega>0$。速度为 $\omega A\cos(\omega t)$，第一次从正变负是在 $\omega t=\pi/2$。此时 $x=A$，由题给数据得
$$
A=0.020\,\mathrm m,\qquad
\omega=\pi\,\mathrm{s^{-1}},\qquad
k=m\omega^2=\pi^2\,\mathrm{N\,m^{-1}}.
$$
所以初速度为 $0.020\pi\,\mathrm{m\,s^{-1}}$，周期为 $2.0\,\mathrm s$，机械能为 $\tfrac12 kA^2=2.0\times10^{-4}\pi^2\,\mathrm J$。

折返后第一次达到 $x=A/2$，须取 $\pi/2$ 之后的第一个满足 $\sin(\omega t)=1/2$ 的相角，即 $\omega t=5\pi/6$。因此时刻为 $(5/6)\,\mathrm s$，速度为
$$
\omega A\cos(5\pi/6)=-0.010\sqrt3\,\pi\,\mathrm{m\,s^{-1}}.
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答。** 取势能 $V(q)=\tfrac12 kq^2$，它在全实轴上为 $C^1$，所以命题 1.9 给出 $\dot E=-b\dot x^2$。由于势能非负，$\tfrac12 m\dot x^2\le E$。乘以负系数时不等号反向，故
$$
\dot E\ge -\frac{2b}{m}E.
$$
令 $\lambda=2b/m$。用乘积法则得到 $\frac{d}{dt}(e^{\lambda t}E(t))=e^{\lambda t}(\dot E+\lambda E)\ge0$。对每个 $t\in I$ 且 $t\ge0$，由中值定理，$e^{\lambda t}E(t)\ge E(0)$，这就是所求下界。因为 $E(0)=ka^2/2>0$，所以在这些时刻 $E(t)$ 始终为正。

若有 $0\le t_1<t_2$ 且 $E(t_1)=E(t_2)$，命题 1.9 的等号条件说明 $x$ 在两时刻之间恒定，并且常值位置 $q$ 满足 $V'(q)=kq=0$。此时位置和速度都为零，机械能也为零，与刚证得的正下界矛盾。因此任意这样的两时刻都有 $E(t_2)<E(t_1)$。而 $\dot E(0)=-b\dot x(0)^2=0$，说明严格递减并不要求导数在每一刻都严格为负。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 的解答。** 速度为 $(1,2t)$，加速度为 $(0,2)$。由定义 2.1 和 Newton 方程，
$$
\mathbf p(t)=(2,4t),\qquad \mathbf F(t)=(0,4).
$$
由定义 2.3，按二维行列式计算，
$$
L_O(t)=4t^2-2(1+t^2)=2t^2-2,\qquad
\tau_O(t)=4t.
$$
直接求导得 $\dot{\mathbf p}=(0,4)=\mathbf F$，$\dot L_O=4t=\tau_O$，与命题 2.2 和 2.4 一致。

$L_O=0$ 的时刻是 $t=-1,1$，此时的力矩分别为 $-4,4$。力矩只在 $t=0$ 为零。任何包含 $0$ 的开时间区间都含有 $t\ne0$ 的时刻，故 $\dot L_O$ 在这样的区间上不恒为零，$L_O$ 也不恒定。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 的解答。** 从 $A$ 量起的位置矢量为 $\mathbf x-\mathbf a$。由于 $\mathbf a$ 不随时间变化，速度和加速度不变，线动量与合力也不变。由定义 2.3 和双线性，
$$
L_A=L_O-\mathbf a\times\mathbf p,\qquad
\tau_A=\tau_O-\mathbf a\times\mathbf F.
$$
命题 2.4 对两个固定取矩点都适用。若 $L_O$ 守恒，则 $\tau_O\equiv0$。于是 $L_A$ 守恒当且仅当 $\mathbf a\times\mathbf F(t)=0$ 对每个 $t\in I$ 成立。若 $A=O$，此条件自动满足；若 $A\ne O$，则它要求每一时刻的合力都是 $\mathbf a$ 的标量倍数。

在例题 2.9 中取 $A=(a,0,0)$。利用 $\tau_O=0$ 和 $\mathbf F=-k\mathbf x$，得到
$$
\tau_A(t)=k(a,0,0)\times\mathbf x(t)
=(0,0,kab\sin\omega t).
$$
在 $t=\pi/(2\omega)$ 时，这个力矩非零。因此 $L_O$ 守恒，而 $L_A$ 不守恒。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 的解答。** 合力为 $(-k_1x_1,-k_2x_2)$，故由定义 2.3，
$$
\tau_O=x_1(-k_2x_2)-x_2(-k_1x_1)=(k_1-k_2)x_1x_2.
$$
由于 $k_1\ne k_2$，$\tau_O=0$ 当且仅当 $x_1=0$ 或 $x_2=0$，即位置在两条坐标轴的并集上。

给定初值确实可以实现。例如，取 $x_j(t)=\cos(\sqrt{k_j/m}\,t)$，$j=1,2$；这两个分量在 $t=0$ 取值为 $1$，一阶导数为零，二阶导数满足 $m\ddot x_j=-k_j x_j$。对任何满足题设方程的轨道，由链式法则，
$$
\frac{d}{dt}\left(\frac m2\|\dot{\mathbf x}\|^2+U(\mathbf x)\right)
=\dot{\mathbf x}\cdot(m\ddot{\mathbf x}+\nabla U(\mathbf x))=0.
$$
故给定初值下能量恒为 $(k_1+k_2)/2$。但是 $\tau_O(0)=k_1-k_2\ne0$，所以由命题 2.4，$\dot L_O(0)\ne0$，角动量不守恒。初始角动量为零，并不意味着此后也为零。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 的解答。** 由命题 2.6，角动量恒等于初值。用定义 2.1 和 2.3 计算，
$$
L_O=m(1,1,0)\times(0,1,1)=m(1,-1,1).
$$
因为 $m>0$，这个向量非零。命题 2.8 给出固定平面 $y_1-y_2+y_3=0$。点 $(1,1,1)$ 不满足平面方程，所以质点不能到达那里。

点 $(2,2,0)$ 满足平面方程，但在平面内只是可到达的必要条件。取全空间上的中心势 $U=0$，则合力为零。由命题 2.2，速度保持初始值，轨道为 $\mathbf x(t)=(1,1+t,t)$。它满足给定初值，而第一分量始终为 $1$，从未到达 $(2,2,0)$。因此题设不足以保证到达该点。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 的解答。** 由命题 2.6 的运动方程和链式法则，
$$
\dot E=\dot{\mathbf x}\cdot(m\ddot{\mathbf x}+\nabla U(\mathbf x))=0.
$$
因此 $E$ 在时间区间 $I$ 上恒定。同一命题还给出 $L_O$ 恒定。由于 $L_O=\mathbf x\times m\dot{\mathbf x}\ne0$，每一时刻的速度都非零。因此
$$
E-U_*\ge E-U(\mathbf x)=\tfrac12m\|\dot{\mathbf x}\|^2>0.
$$
在两个维数中都可以使用恒等式
$$
|\mathbf u\times\mathbf v|^2
=\|\mathbf u\|^2\|\mathbf v\|^2-(\mathbf u\cdot\mathbf v)^2.
$$
它在三维由叉积的分量展开得到，在二维可将两个向量补上零第三分量后使用同一公式。于是
$$
|L_O|\le m\|\mathbf x(t)\|\,\|\dot{\mathbf x}(t)\|
\le \|\mathbf x(t)\|\sqrt{2m(E-U_*)}.
$$
除以右侧的正常数因子，得对所有 $t\in I$，
$$
\|\mathbf x(t)\|\ge \frac{|L_O|}{\sqrt{2m(E-U_*)}}>0.
$$
要在某一时刻取等号，上面两步不等式必须同时取等号。由范数恒等式，第一步等价于 $\mathbf x(t)\cdot\dot{\mathbf x}(t)=0$；由能量等式，第二步等价于 $U(\mathbf x(t))=U_*$。反过来，这两个条件同时满足时，所给下界便在该时刻达到。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 固定两端时，$L(q,v)=mv^2/2$ 是 $C^2$ 的。由命题 3.5，$C^2$ 驻轨满足 $m\ddot q=0$，故唯一能连接所给两端的驻轨是
$$
q_*(t)=x_a+\frac{x_b-x_a}{T}t.
$$
任何满足同样端点条件的 $C^1$ 轨道都可写成 $q_*+h$，其中 $h(0)=h(T)=0$。展开平方，利用 $\dot q_*$ 为常数，有
$$
\begin{aligned}
S[q_*+h]-S[q_*]
&=m\dot q_*\int_0^T\dot h\,dt+\frac m2\int_0^T\dot h^2\,dt\\
&=\frac m2\int_0^T\dot h^2\,dt\ge0 .
\end{aligned}
$$
等号要求连续的 $\dot h$ 恒为零；再由 $h(0)=0$ 得 $h\equiv0$。所以 $q_*$ 是唯一的全局最小轨道。

若右端放开，驻轨仍须通过两端为零的扰动检验。以该轨道自己的右端位置暂作固定端点，命题 3.5 仍给出 $\ddot q=0$。但对一般的允许扰动，分部积分得到
$$
\delta S[q;h]=m\dot q(T)h(T)-m\int_0^T\ddot q\,h\,dt .
$$
右端的 $h(T)$ 可任取实数，例如用 $h(t)=ct/T$ 使 $h(T)=c$。因此新增条件为 $m\dot q(T)=0$。结合 $\ddot q=0$ 与 $q(0)=x_a$，只能有 $q(t)\equiv x_a$。这条轨道代回变分式确实给出零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 指数映射把 $\mathbb R$ 双射到 $(0,\infty)$，导数处处为正，逆为光滑的对数。由定义 3.2，
$$
L(q,v)=\frac12me^{2q}v^2-\frac12ke^{2q}.
$$
它是 $C^2$ 的，所以命题 3.5 可用于题设的 $C^2$ 轨道和固定端点条件。沿轨道计算得
$$
\frac{d}{dt}L_v=me^{2q}\ddot q+2me^{2q}\dot q^2,\qquad
L_q=me^{2q}\dot q^2-ke^{2q}.
$$
令两者相等并除以 $me^{2q}>0$，得到
$$
\ddot q+\dot q^2+\frac{k}{m}=0.
$$
另一方面，$\ddot x=e^q(\ddot q+\dot q^2)$，故
$$
m\ddot x+kx=me^q\left(\ddot q+\dot q^2+\frac{k}{m}\right).
$$
因此两式互相推出；任何取值为正的 $C^2$ 直角坐标解也可用 $q=\log x$ 写成相应的 $C^2$ 坐标解。如果轨道经过 $x=0$，那里没有有限的实数 $q$ 与之对应。不能跨过该点的是这张坐标，不是直角坐标方程。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 取
$$
p(t)=\frac{(t-a)(b-t)}{\int_a^b(s-a)(b-s)\,ds}.
$$
分母为正，且 $p$ 是两端为零、积分为 $1$ 的 $C^1$ 函数。任取满足 $\eta(a)=\eta(b)=0$ 的 $C^1$ 函数 $\eta$，令
$$
h(t)=\eta(t)-p(t)\int_a^b\eta(s)\,ds .
$$
则 $h$ 仍两端为零，且积分为零。把它代入题设，令 $c=\int_a^b f(t)p(t)\,dt$，得到
$$
\int_a^b(f(t)-c)\eta(t)\,dt=0.
$$
现在 $\eta$ 只须满足固定端点条件，不再受积分为零的限制。由于 $f-c$ 连续，引理 3.4 的标量情形给出 $f(t)=c$ 对每个 $t\in[a,b]$ 成立。反过来，任意常数函数 $f=c$ 都满足题设，因为 $c\int_a^b h(t)\,dt=0$。故答案恰为所有常数函数。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 沿题设的 $C^2$ 驻轨，对 $E$ 求导。由于 $L$ 不显含时间，链式法则给出
$$
\begin{aligned}
\frac{dE}{dt}
&=\ddot q\cdot L_v+\dot q\cdot\frac{d}{dt}L_v
-L_q\cdot\dot q-L_v\cdot\ddot q\\
&=\dot q\cdot\left(\frac{d}{dt}L_v-L_q\right)=0 ,
\end{aligned}
$$
最后一步使用命题 3.5。于是 $E$ 恒定。对于定义 3.2 的 $L$，由 $M$ 的对称性有 $L_v=J^\mathsf{T}MJv$，所以 $v\cdot L_v=2K(q,v)$。沿轨道取 $v=\dot q$，即得 $E=2K-(K-V)=K+V$。

反例是 $W(x)=x^2/2$、$x(t)\equiv1$。能量恒为 $1/2$，但 $m\ddot x=0$ 而 $-W'(1)=-1$。若另有稠密性条件，对恒定的能量求导可得
$$
\dot x(t)\bigl(m\ddot x(t)+W'(x(t))\bigr)=0 .
$$
括号内的表达式在每个 $\dot x(t)\ne0$ 的时刻为零。它是连续函数，在稠密集上为零就处处为零，包括两个端点。这一步没有在速度为零的时刻做除法。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 精确解满足例题 3.9 的 Lagrange 方程，按命题 3.5，它在固定自身两端位置时是驻轨。由练习 3.4 对不显含时间的 $C^2$ 函数 $L$ 得到的能量结论，
$$
\frac12m\ell^2\dot\theta(t)^2+mg\ell(1-\cos\theta(t))
=mg\ell(1-\cos\alpha).
$$
动能非负，故 $1-\cos\theta(t)\le 1-\cos\alpha$。函数 $1-\cos u$ 是偶函数，在 $[0,\pi)$ 上严格递增，所以 $|\theta(t)|\le\alpha$。

令 $e=\theta-\varphi$，由精确方程和线性方程相减得到
$$
e''+\omega_0^2e=r,\qquad
r(t)=\omega_0^2\bigl(\theta(t)-\sin\theta(t)\bigr),\qquad e(0)=e'(0)=0.
$$
由例题 3.9 的 Taylor 余项界，$|r(t)|\le\omega_0^2\alpha^3/6$。为估计 $e$，取
$$
F(t)=\int_0^t\frac{\sin(\omega_0(t-s))}{\omega_0}\,r(s)\,ds.
$$
因为 $r$ 连续，且三角核对 $t$ 的前两阶偏导连续，可以对该积分求导。第一次求导的上限项为零，得到 $F'(t)=\int_0^t\cos(\omega_0(t-s))r(s)\,ds$；第二次求导的上限项为 $r(t)$，故 $F''=r-\omega_0^2F$。还有 $F(0)=F'(0)=0$。因此 $e-F$ 满足齐次线性方程及零初值，由例题 3.9 的线性解唯一性论证可知 $e=F$。

最后用 $|\sin u|\le|u|$，得到
$$
|e(t)|\le\frac{\omega_0^2\alpha^3}{6}\int_0^t(t-s)\,ds
=\frac{\omega_0^2\alpha^3t^2}{12}.
$$
因而在固定的 $[0,T]$ 上，误差有一个与 $\alpha^3$ 成正比的统一上界；这个上界本身随 $T$ 增大，并未给出任意长时间的近似保证。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 由 $x=2q$ 得 $\dot x=2\dot q$。将它们代入原来的动能和势能，得到
$$
L(q,v)=2mv^2-2kq^2,\qquad M=4m>0,\qquad V(q)=2kq^2.
$$
由定义 4.1，$p=4m\dot q$；而 $P=m\dot x=2m\dot q$，所以 $p=2P$。由定义 4.3，
$$
H(q,p)=\frac{p^2}{8m}+2kq^2,\qquad
\dot q=\frac{p}{4m},\qquad \dot p=-4kq.
$$
用 $x=2q$ 和 $P=p/2$ 换回原变量，便有
$$
\dot x=2\dot q=\frac{p}{2m}=\frac{P}{m},\qquad
\dot P=\frac{\dot p}{2}=-2kq=-kx.
$$
与 $q$ 配对的动量既不是 $m\dot q$，也不是原坐标中的 $P$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 因为 $1+q^2>0$，命题 4.2 的可逆条件成立。由定义 4.1 和定义 4.3，
$$
p=(1+q^2)\dot q,\qquad
H(q,p)=\frac{p^2}{2(1+q^2)}+\frac{q^2}{2}.
$$
求 $\partial_q H$ 时固定 $p$，所以 Hamilton 方程是
$$
\dot q=\frac{p}{1+q^2},\qquad
\dot p=\frac{qp^2}{(1+q^2)^2}-q.
$$
第一式给出 $p=(1+q^2)\dot q$。对它求时间导数，再用第二式，得到
$$
(1+q^2)\ddot q+2q\dot q^2=q\dot q^2-q,
$$
即 $(1+q^2)\ddot q+q\dot q^2+q=0$。

直接从 $L(q,v)=(1+q^2)v^2/2-q^2/2$ 计算，得 $\partial_v L=(1+q^2)v$ 和 $\partial_q L=qv^2-q$。把 $v=\dot q$ 代入式（4.2），得到同一个二阶方程。在 $q=1$、$\dot q=1$ 时，$p=2$，故 $\dot p=q\dot q^2-q=0$，而 $-V'(1)=-1$。差别来自 $M$ 对位置的依赖。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 对 $v=(v_1,v_2)^{\mathsf T}$，配方得
$$
v^{\mathsf T}M_av=(v_1+av_2)^2+(1-a^2)v_2^2.
$$
若 $|a|<1$，两项均非负且只能在 $v=0$ 时同时为零，所以 $M_a$ 正定。若 $|a|\ge1$，取非零向量 $v=(-a,1)^{\mathsf T}$，二次型的值为 $1-a^2\le0$，所以不正定。另一方面，$\det M_a=1-a^2$，故可逆当且仅当 $|a|\ne1$。特别地，$|a|>1$ 时虽然不正定，仍可用命题 4.4 换元。

当 $|a|\ne1$ 时，
$$
M_a^{-1}=\frac{1}{1-a^2}\begin{pmatrix}1&-a\\-a&1\end{pmatrix},
\qquad
H(q,p)=\frac{p_1^2-2ap_1p_2+p_2^2}{2(1-a^2)},
$$
其中 $H$ 由定义 4.3 得到。当 $|a|=1$ 时，$p_1=v_1+av_2$，而 $p_2=av_1+v_2=a(v_1+av_2)=ap_1$。因此可取到的动量恰为 $(r,ar)^{\mathsf T}$，其中 $r\in\mathbb R$；产生这个动量的所有速度是 $(r-as,s)^{\mathsf T}$，其中 $s\in\mathbb R$。代回两分量即可核对，每个这样的速度都给出所指定的动量。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 由 $p=m\dot q$，第一条 Hamilton 方程 $\dot q=p/m$ 已经成立。把 $p=m\dot q$ 代入例题 4.6 的 $H$，对恒等的能量求导，得到
$$
0=\frac{d}{dt}\left(\tfrac12 m\dot q^2+\tfrac12 kq^2\right)
=\dot q\,(m\ddot q+kq).
$$
在 $\dot q\ne0$ 的时刻，可除以 $\dot q$，得到 $\dot p=m\ddot q=-kq$，即第二条 Hamilton 方程。

若 $t_*$ 是 $\dot q$ 的孤立零点，则在 $I$ 内有一列趋于 $t_*$ 的时刻，其速度均不为零。在这些时刻 $m\ddot q+kq=0$，由 $q$ 是 $C^2$ 的，该式在 $t_*$ 也成立。若每个零点都是孤立的，这便覆盖了 $I$ 中的所有时刻。

去掉该条件，取 $q(t)\equiv A$、$p(t)\equiv0$，其中 $A\ne0$。这条曲线满足 $p=m\dot q$，且 $H\equiv kA^2/2$，但 $\dot p=0$，而 $-kq=-kA\ne0$，所以第二条 Hamilton 方程不成立。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 在命题 4.5 的链式法则计算中，现在多出显含时间的一项。沿题设中的解，
$$
\frac{d}{dt}H(t,q(t),p(t))
=\partial_t H+\partial_q H\,\dot q+\partial_p H\,\dot p
=\partial_t H .
$$
最后两项代入 $\dot q=\partial_p H$、$\dot p=-\partial_q H$ 后抵消。右边的 $\partial_t H$ 要在 $(t,q(t),p(t))$ 处取值。

对给定的 $H$，有 $\dot p=at$、$\dot q=p/m$。用零初值先积分第一式，再积分第二式，得到
$$
p(t)=\frac{at^2}{2},\qquad q(t)=\frac{at^3}{6m}.
$$
这两个函数定义在整个实轴上，求导即得原方程；两次积分的常数都由初值固定。沿此解，$\partial_t H=-a q(t)=-a^2t^3/(6m)$，不恒为零。事实上，代回 $H$ 得
$$
H(t,q(t),p(t))=-\frac{a^2t^4}{24m},
$$
所以它不守恒。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解**

记 $\delta_{ij}$ 为 Kronecker 符号，即 $i=j$ 时为 $1$，否则为 $0$。坐标函数满足 $(q_i)_{q_k}=\delta_{ik}$、$(p_j)_{p_k}=\delta_{jk}$，而 $(q_i)_{p_k}=(p_j)_{q_k}=0$。因此定义 5.1 给出
$$
\{q_i,q_j\}=0,\qquad
\{p_i,p_j\}=0,\qquad
\{q_i,p_j\}=\sum_{k=1}^n\delta_{ik}\delta_{jk}=\delta_{ij}.
$$
由命题 5.6 的乘积公式，先拆第二槽：
$$
\{q_1p_2,q_2p_1\}=\{q_1p_2,q_2\}p_1+q_2\{q_1p_2,p_1\}.
$$
再拆第一槽。由于 $\{p_2,q_2\}=-1$、$\{q_1,q_2\}=0$，第一个内括号为 $-q_1$；由于 $\{p_2,p_1\}=0$、$\{q_1,p_1\}=1$，第二个内括号为 $p_2$。故结果为 $q_2p_2-q_1p_1$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解**

由 $H_p=p/m$、$H_q=-f(t)$，定义 5.1 给出 $\{P,H\}=f(t)$。加上显式时间偏导，得到
$$
P_t+\{P,H\}=-a'(t)+f(t).
$$
对 $Q$，固定 $q,p$ 求导得 $Q_t=-p/m+b'(t)$，而 $Q_q=1$、$Q_p=-t/m$，所以
$$
\{Q,H\}=\frac{p}{m}-\frac{t}{m}f(t),\qquad
Q_t+\{Q,H\}=b'(t)-\frac{t}{m}f(t).
$$
由命题 5.4，这两个全导数表达式必须在定义域上恒为零，也只需它们恒为零。结合零初值，由微积分基本定理得到唯一的选择
$$
a(t)=\int_0^t f(s)\,ds,\qquad
b(t)=\frac{1}{m}\int_0^t s f(s)\,ds.
$$
这两个函数的光滑性足以使 $P,Q$ 为 $C^2$。最后，$P_p=1$、$P_q=0$，故
$$
\{Q,P\}=Q_qP_p-Q_pP_q=1.
$$
常数 $1$ 沿所有轨道都不变，符合定理 5.8。该定理要求括号守恒，并不要求它为零。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解**

$c(t)$ 对所有相空间坐标的偏导都为零。因此 $\widetilde H_{p_i}=H_{p_i}$、$\widetilde H_{q_i}=H_{q_i}$，代入 (5.1) 得到相同的方程。

将 $\widetilde H$ 视为这个共同系统的 Hamilton 量。它与自身的括号为零，所以由命题 5.4，它守恒当且仅当
$$
H_t(x,t)+c'(t)=0\qquad\text{对所有 }(x,t)\in U\times I.
$$
因此充要条件是：**对每个固定的 $t$，$H_t(x,t)$ 在整个 $U$ 上与 $x$ 无关。** 必要性来自同一个 $c'(t)$ 必须适用于所有 $x$。若条件成立，任选 $x_*\in U$，取 $c(t)=-H(x_*,t)$；它为 $C^2$，且 $c'(t)=-H_t(x_*,t)=-H_t(x,t)$，故充分。即使 $U$ 不连通，也必须在所有分支上使用同一个 $c$。

练习 5.2 中 $H_t(q,p,t)=-f'(t)q$。因为 $q$ 可在 $\mathbb R$ 上任取，条件成立恰好当 $f'\equiv0$，即 $f$ 为常数。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解**

由定义 5.1，第一对共轭坐标对 $\{B_c,H\}$ 的贡献为 $cq_2p_1-\omega_1^2q_1p_2$，第二对的贡献为 $cq_1p_2-\omega_2^2q_2p_1$。所以
$$
\{B_c,H\}=(c-\omega_2^2)q_2p_1+(c-\omega_1^2)q_1p_2.
$$
分别取 $(q_1,q_2,p_1,p_2)=(0,1,1,0)$ 与 $(1,0,0,1)$，可知该式恒为零必须有 $c=\omega_2^2=\omega_1^2$；反过来，这个条件也使该式恒为零。由于 $B_c$ 不显含时间，命题 5.4 给出的答案是：异频时没有这样的 $c$，同频时唯一的 $c$ 为共同频率的平方，包括两频率都为零时的 $c=0$。

对 $\ell$，代入 $\ell_{q_1}=p_2$、$\ell_{q_2}=-p_1$、$\ell_{p_1}=-q_2$、$\ell_{p_2}=q_1$，得到
$$
\{\ell,H\}
=\frac{p_1p_2}{m}+m\omega_1^2q_1q_2
-\frac{p_1p_2}{m}-m\omega_2^2q_1q_2
=m(\omega_1^2-\omega_2^2)q_1q_2.
$$
由命题 5.4 及 $\omega_1,\omega_2\ge0$，$\ell$ 在全域上守恒当且仅当两频率相等。异频时，本题所试的混合量 $B_c$ 不再守恒，因此不能把它作为定理 5.8 的一个输入。这不是两个守恒量取括号后失去守恒的例子。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解**

因为 $F,A,B$ 为 $C^2$，先取一次括号所得的 $C^1$ 函数可以再取括号。对 $F,B,A$ 使用命题 5.7，再使用命题 5.6 的反对称性，得到
$$
T_A(T_BF)-T_B(T_AF)
=\{\{F,B\},A\}-\{\{F,A\},B\}
=\{F,\{B,A\}\}.
$$
设 $C=\{B,A\}$。若 $\{A,B\}$ 是常数，$C$ 也是常数，于是定义 5.1 给出 $\{F,C\}=0$，两种次序相同。

反过来，若两种次序对每个 $C^2$ 的 $F$ 都相同，分别选 $F=q_i$ 和 $F=p_i$。定义 5.1 给出 $\{q_i,C\}=C_{p_i}$、$\{p_i,C\}=-C_{q_i}$，故 $C$ 的全部一阶偏导为零。在 $\mathbb R^{2n}$ 中任取两点，沿连接它们的线段对 $C$ 求导，链式法则给出的导数为零，由中值定理这两点的函数值相同。因此 $C$ 为常数，$\{A,B\}=-C$ 也为常数。

例如取 $A=q_1$、$B=p_1$，则 $\{A,B\}=1$。虽然两者的括号不为零，但上述两种运算次序仍给出相同结果。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 变换是 $C^2$ 的。若某处 $a(q)=0$，则该处导数的第二列为零，因为 $Q$ 不依赖 $p$，而 $\partial P/\partial p=a(q)$。导数不可逆，所以该处没有可微的局部逆。若 $a$ 处处不为零，则
$$
q=\sqrt Q,\qquad p=\frac{P-b(\sqrt Q)}{a(\sqrt Q)}
$$
给出 $V$ 上的 $C^2$ 逆，因而变换是局部微分同胚。故充要条件是 $a(q)\ne0$ 对所有 $q>0$ 成立。

由式 (6.1)，两坐标写回旧坐标后的括号是
$$
\{q^2,a(q)p+b(q)\}_U=2q\,a(q).
$$
只有一对变量时，同一函数与自己的括号为零。因此，由命题 6.1，正则性要求且只要求 $a(q)=1/(2q)$ 对所有 $q>0$ 成立。这个选择也自动满足局部微分同胚的条件，而 $b$ 可以是任意给定的 $C^2$ 函数。

在 $q=0$ 的点，$Q=q^2$ 的两个一阶偏导都为零。无论第二个分量 $P$ 如何选择，导数矩阵的第一行都是零；局部逆若可微，其导数就必须是这个矩阵的逆，故这样的局部微分同胚不存在。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 从新坐标先求 $p=P-CQ$，再求 $q=Q-B(P-CQ)$。这是定义在整个 $\mathbb R^{2n}$ 上的线性逆，所以无论 $B,C$ 取何值，原映射都是 $C^2$ 局部微分同胚。

记 $\widehat Q_i,\widehat P_i$ 为新坐标写回旧坐标后的函数。由式 (6.1)，
$$
\{\widehat Q_i,\widehat Q_j\}_U=B_{ji}-B_{ij},
\qquad
\{\widehat Q_i,p_j\}_U=\delta_{ij}.
$$
因此，命题 6.1 的坐标条件中，仅第一组就要求 $B$ 对称；选取 $C$ 无法改变这一组括号。

当 $B$ 对称时，$\{\widehat Q_i,\widehat Q_j\}_U=0$。利用 $\widehat P_j=p_j+\sum_\ell C_{j\ell}\widehat Q_\ell$，有
$$
\begin{aligned}
\{\widehat Q_i,\widehat P_j\}_U&=\delta_{ij},\\
\{\widehat P_i,\widehat P_j\}_U
&=\sum_k C_{ik}\{\widehat Q_k,p_j\}_U
  +\sum_\ell C_{j\ell}\{p_i,\widehat Q_\ell\}_U\\
&=C_{ij}-C_{ji}.
\end{aligned}
$$
第二行中，两项纯 $p$ 或纯 $\widehat Q$ 的括号都为零。于是还需要 $C$ 对称。反过来，若两个矩阵都对称，以上三组括号满足命题 6.1 的全部条件，故整个变换正则。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 由例题 6.2，所给剪切的正则性意味着 $\partial_j f_i=\partial_i f_j$ 在 $D$ 上成立，其中 $\partial_j$ 表示对第 $j$ 个分量求偏导。题设保证积分用到的整条线段都在 $D$ 内。

固定 $q\in D$，取以 $q$ 为中心、包含在 $D$ 内的小闭球。星形条件保证对这只球内每个 $q'$ 与 $0\le t\le1$ 都有 $tq'\in D$。被积函数及其对位置的一阶偏导在 $[0,1]$ 与该球的乘积上连续；像[第三章](03_generalized_coordinates_and_lagrange_equations.md)命题 3.5 的证明一样，差商关于 $t$ 一致收敛，故可把偏导移入积分。于是
$$
\begin{aligned}
\partial_j S(q)
&=\int_0^1\left[f_j(tq)+t\sum_{i=1}^n q_i\,\partial_j f_i(tq)\right]dt\\
&=\int_0^1\left[f_j(tq)+t\sum_{i=1}^n q_i\,\partial_i f_j(tq)\right]dt\\
&=\int_0^1\frac{d}{dt}\bigl[t f_j(tq)\bigr]\,dt
=f_j(q).
\end{aligned}
$$
下端点的贡献是 $0\cdot f_j(0)=0$。这对每个 $q$ 和每个 $j$ 都成立，所以 $\nabla S=f$。由于各一阶偏导 $f_j$ 都是 $C^2$ 的，$S$ 就是 $C^3$ 的。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 这是例题 6.2 在 $n=1$ 时的剪切，$f(q)=cq$ 是 $C^2$ 的，导数是标量，故每个 $c$ 都给出正则变换。把 $q=Q$、$p=P-cQ$ 代入 $H$：
$$
K(Q,P)=\tfrac12P^2+(a-c)QP+\tfrac12(c^2-2ac+b)Q^2.
$$
所以唯一能消去混合项的选择是 $c=a$。记 $\Delta=b-a^2$。由命题 6.2，新坐标的方程为
$$
\dot Q=P,\qquad \dot P=-\Delta Q.
$$

若 $\Delta>0$，令 $\nu=\sqrt{\Delta}$，则
$$
Q(t)=Q_0\cos(\nu t)+\frac{P_0}{\nu}\sin(\nu t),\qquad
P(t)=-\nu Q_0\sin(\nu t)+P_0\cos(\nu t).
$$

若 $\Delta=0$，则动量恒定，解为
$$
Q(t)=Q_0+tP_0,\qquad P(t)=P_0.
$$

若 $\Delta<0$，令 $\nu=\sqrt{-\Delta}$，则
$$
Q(t)=Q_0\cosh(\nu t)+\frac{P_0}{\nu}\sinh(\nu t),\qquad
P(t)=\nu Q_0\sinh(\nu t)+P_0\cosh(\nu t).
$$

各式在 $t=0$ 给出指定初值，逐项求导都得到 $\dot Q=P$、$\dot P=-\Delta Q$。右端是 $\mathbb R^2$ 上的 $C^1$ 向量场，常微分方程的唯一性定理适用：同初值的解在共同的时间区间上相同。因此这些定义在全体实时间上的公式就是所求的解。若要还原旧坐标，只须取 $q=Q$、$p=P-aQ$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 令 $r=\sqrt{2q}$。因为 $q>0$，映射是 $C^2$ 的，而且 $Q^2+P^2=r^2>0$，确实取值于 $V$。由 $dr/dq=1/r$，
$$
D\Phi(q,p)=
\begin{pmatrix}
\cos p/r&-r\sin p\\
\sin p/r&r\cos p
\end{pmatrix},\qquad
\det D\Phi(q,p)=\cos^2 p+\sin^2 p=1.
$$
由《数学分析》第十二章定理 12.2，导数处处可逆给出 $C^1$ 局部逆 $\psi$；又因 $D\psi(y)=[D\Phi(\psi(y))]^{-1}$ 是 $C^1$ 的，局部逆是 $C^2$ 的。这里只有一对变量，由第 6.3 节的恒等式 $A^{\mathsf T}JA=(\det A)J$ 和命题 6.1，$\Phi$ 正则。

对任意 $(Q,P)\in V$，取 $q=(Q^2+P^2)/2$，并取辐角 $p$，便得到一个原像。由半径及辐角的确定方式，同一像点的全部原像恰是 $(q,p+2k\pi)$，其中 $k\in\mathbb Z$，故 $\Phi$ 满射但不是单射。若 $K\circ\Phi=H$，则同一像点的每个原像都要给出相同的 $H$，这迫使所述周期条件成立。反过来，若该条件成立，则对所有正负整数平移也成立，于是按任意原像 $x$ 令 $K(y)=H(x)$，得到唯一且定义良好的函数。在每个局部逆支 $\psi$ 的开像上，$K=H\circ\psi$，因而 $K$ 在整个 $V$ 上是 $C^2$ 的。

$H(q,p)=p$ 不满足周期条件；$p$ 和 $p+2\pi$ 会要求给同一点两个不同的函数值。命题 6.2 仍可在每个局部逆支上使用，但不能把这些局部函数当成同一个全局函数。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 广义特征值满足
$$
\det(K-\lambda M_0)=(3-\lambda)(3-2\lambda)-1=2\lambda^2-9\lambda+8=0.
$$
故 $\lambda_\pm=(9\pm\sqrt{17})/4>0$，频率为 $\sqrt{\lambda_\pm}$。第一行方程给出 $s_\pm=(1,3-\lambda_\pm)^{\mathsf T}$，第二行由行列式方程满足。质量长度是 $\sqrt{1+2(3-\lambda_\pm)^2}$，分别除以这个长度即可。由对称性，$s_+^{\mathsf T}Ks_-$ 同时等于 $\lambda_+s_+^{\mathsf T}M_0s_-$ 和 $\lambda_-s_+^{\mathsf T}M_0s_-$；特征值不同迫使质量内积为零。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 取 $u=(x_1+x_2)/2$、$w=(x_1-x_2)/2$。将两个原方程相加和相减，得到 $u''=0$、$w''+\omega^2w=0$，其中 $\omega=\sqrt{2\kappa/m}$。所以 $u(t)=u(0)+u'(0)t$，而 $w(t)=w(0)\cos\omega t+(w'(0)/\omega)\sin\omega t$。给定初值为 $u(0)=u'(0)=w(0)=0$、$w'(0)=v$，故
$$
x_1(t)=\frac v\omega\sin\omega t,\qquad x_2(t)=-\frac v\omega\sin\omega t.
$$
零频率的同向模只表示共同平移，不能把它理解为很慢但仍会往返的振动。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 沿用 $u=(x_1+x_2)/2$、$w=(x_1-x_2)/2$。若力的分量为 $F_1,F_2$，加、减原方程并除以 $2m$ 得
$$
u''+\omega_+^2u=\frac{F_1+F_2}{2m},\qquad
w''+\omega_-^2w=\frac{F_1-F_2}{2m}.
$$
当 $F_1=F_2=F$ 时，第二式是齐次方程，零初值给 $w=0$，而第一式的右端为 $F/m$。当 $F_1=F$、$F_2=0$ 时，两式右端都为 $F/(2m)$。具体解是
$$
u(t)=\int_0^t\frac{\sin(\omega_+(t-s))}{\omega_+}\frac{F(s)}{2m}\,ds,\qquad
w(t)=\int_0^t\frac{\sin(\omega_-(t-s))}{\omega_-}\frac{F(s)}{2m}\,ds.
$$
对积分求两次导数可核对方程与零初值。如果任何一个解恒零，把它代回自己的方程就迫使 $F$ 恒零。因此对不恒为零的 $F$，两个模态都不恒为零。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 两个势能在原点的二阶导数都为零，所以同为 $m x''=0$ 的线性化。对 $V=x^4$，守恒量 $E=m\dot x^2/2+x^4$ 同时给 $|x|\le E^{1/4}$、$|\dot x|\le\sqrt{2E/m}$；初值任意接近零即可使两界同时任意小，且解因保持在有界闭集而可继续。原点稳定。

对 $V=-x^4$，取任意小的 $x(0)=x_0>0$、$\dot x(0)=0$。在 $x>0$ 时加速度为 $4x^3/m>0$，因此从初值开始，$\dot x$ 递增，$x(t)\ge x_0$，只要解存在就不会掉回原点。若假设它一直留在原点的某固定相空间小球内，光滑方程的继续定理保证解能继续，并且 $x(t)\ge x_0+2x_0^3t^2/m$，由对加速度下界积分两次得到。这迟早超出小球，矛盾。因此任意近的初点也能离开固定小球，原点不稳定。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 因 $a$ 只依赖 $x$、两种新动量都只依赖 $p$，同类括号均为零。若 $\pi=S^{\mathsf T}p$，
$$
\{a_i,\pi_j\}=\sum_k(S^{-1})_{ik}(S^{\mathsf T})_{jk}=(S^{-1}S)_{ij}=\delta_{ij}.
$$
若 $\widetilde\pi=S^{-1}p$，混合括号矩阵变为 $S^{-1}(S^{-1})^{\mathsf T}$。矩阵可逆，该矩阵等于 $I$ 当且仅当 $S$ 正交。例 $S=(2)$ 给出 $a=x/2$；正确动量 $2p$ 的混合括号为 $1$，错取 $p/2$ 则为 $1/4$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 相椭圆的横、纵半轴为 $a_E=\sqrt{2E/(m\omega^2)}$、$b_E=\sqrt{2mE}$，所以 $J=\pi a_Eb_E/(2\pi)=E/\omega$。改用 $J$ 表示两个半轴为 $A(J)=\sqrt{2J/(m\omega)}$、$B(J)=\sqrt{2m\omega J}$，有 $A'=A/(2J)$、$B'=B/(2J)$。依 $(\theta,J)$ 的顺序对 $(q,p)=(-A\cos\theta,B\sin\theta)$ 求导：
$$
\det\begin{pmatrix}
A\sin\theta & -A'\cos\theta\\
B\cos\theta & B'\sin\theta
\end{pmatrix}
=\frac{AB}{2J}(\sin^2\theta+\cos^2\theta)=1.
$$
行列式取正号表示保持 $dq\wedge dp=d\theta\wedge dJ$，而不是把时间方向反过来。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 两端点是 $\pm(E/\gamma)^{1/(2r)}$，简单根条件对每个 $E>0$ 成立。令 $q=(E/\gamma)^{1/(2r)}y$，利用势能偶性，
$$
J(E)=C_r E^\alpha,\qquad
\alpha=\tfrac12+\tfrac1{2r},\qquad
C_r=\frac{2\sqrt{2m}}{\pi\gamma^{1/(2r)}}\int_0^1\sqrt{1-y^{2r}}\,dy.
$$
因积分连续且不恒为零，$C_r$ 有限且严格正。由 (8.3) 得 $T(E)=2\pi\alpha C_r E^{1/(2r)-1/2}$。$r=1$ 时周期不随能量变，大于 $1$ 时周期随能量升高而缩短。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 每个非零作用量对应一个非退化椭圆，该振子在时间 $T>0$ 回到同一相点，当且仅当 $\omega_jT=2\pi k_j$、$k_j$ 是正整数。因此两个都非零时，公共周期推出 $\omega_1/\omega_2=k_1/k_2$。反过来，若最简比是 $u/v$，取 $T=2\pi u/\omega_1=2\pi v/\omega_2$，两个都回到各自的初始相点；相同相点及自治方程的唯一性保证它是组合运动的周期，并且最简比保证它是最小正周期。某个作用量为零时，对应振子恒在平衡，不约束 $T$，最小正周期便是另一个作用量为正的振子的 $2\pi/\omega_j$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 配方得
$$
V(q)=\frac k2(q-f/k)^2-\frac{f^2}{2k}.
$$
平衡点为 $(q,p)=(f/k,0)$，最小能量为 $-f^2/(2k)$。平移到 $Q=q-f/k$、$P=p$ 保持 $dQ\wedge dP=dq\wedge dp$，平移后的谐振子能量是 $E+f^2/(2k)$。故
$$
J(E)=\frac{E+f^2/(2k)}{\sqrt{k/m}},\qquad
\frac{1}{J'(E)}=\sqrt{k/m}.
$$
常力改变了平衡位置与零能量基准，但没有改变回复力的一阶系数 $k$，所以频率与 $f$ 无关。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 写 $k_E=\sqrt{E/2}$，正端点是 $q_+=2\arcsin k_E$。对 $0\le q\le q_+$ 代入 $\sin(q/2)=k_E\sin\varphi$，可得
$$
P_E(q)=2k_E\cos\varphi,\qquad
dq=\frac{2k_E\cos\varphi}{\sqrt{1-k_E^2\sin^2\varphi}}\,d\varphi.
$$
因势能偶对称，周期是左到右、右到左两段合计，等于四倍由 $0$ 到正端点的时间：
$$
T(E)=4\int_0^{\pi/2}\frac{d\varphi}{\sqrt{1-(E/2)\sin^2\varphi}}.
$$
被积函数在内部每个 $\varphi>0$ 都随 $E$ 严格增加，因此积分严格增加。当 $E\downarrow0$ 时，被积函数趋于 $1$，例如对 $0<E\le1$ 统一用 $\sqrt2$ 控制，故趋于 $2\pi$。当 $E\uparrow2$ 时，被积函数单调升至 $1/\cos\varphi$，此函数在 $\pi/2$ 附近至少为 $1/(\pi/2-\varphi)$，积分发散；单调收敛给 $T(E)\to+\infty$。大角度单摆即不是等周期振动。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 同时平移 $(q_1,q_2)$ 不动弹簧伸长，取 $\xi=(1,1)$ 得 $p_1+p_2=v_1+2v_2$ 为常数，它的初始值为 $2-2=0$。两条运动方程为 $\dot p_1=-(q_1-q_2)$、$\dot p_2=q_1-q_2$。初始相对位移为 $1$，所以初始导数为 $-1$、$1$；单车动量各自都不恒定，但两项始终互相抵消。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 绕 $b$ 转动将 $q-b$ 及 $v$ 乘同一个正交矩阵，故保持 $L$。生成元为 $\xi=(-(q_2-b_2),q_1-b_1)$，因此 $J=(q_1-b_1)p_2-(q_2-b_2)p_1$。给定数值中 $q-b=(2,0)$，所以 $J=2\cdot4-0\cdot2=8$；绕别的原点计算的角动量不必是这项对称的守恒量。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 变分为 $\delta q=t,\ \delta v=1$，所以 $\delta L=Ft+mv=d(mq+Ft^2/2)/dt$。取 $B=mq+Ft^2/2$，定理给 $J=mvt-mq-Ft^2/2$。代入 $v=v_0+Ft/m$ 与题给 $q$，
$$
J=mv_0t+Ft^2-mq_0-mv_0t-\tfrac12Ft^2-\tfrac12Ft^2=-mq_0.
$$
多出的线性力修正在守恒量中恰抵消两个二次时间项。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** $\delta q=q$ 给 $\delta v=v$，故 $\delta L=mv^2$。对固定 $(t,q)$，任意 $B(t,q)$ 的全导数 $\partial_tB+\partial_qB\,v$ 是 $v$ 的仿射函数；当 $m>0$ 时，它不可能等于所有 $v$ 上的二次函数 $mv^2$。沿自由轨道，$\dot p=0$，所以 $(qp)'=vp=mv^2$，有非零速度就不守恒。初始速度恰为零只是特例，不能把它提升为对称性。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** $\partial_qJ=(p_2,-p_1)$，$\partial_pJ=(-q_2,q_1)$。第一项 $\partial_qJ\cdot p=p_2p_1-p_1p_2=0$。等频时 $\partial_pJ\cdot\partial_qH=(-q_2,q_1)\cdot(\omega^2q_1,\omega^2q_2)=0$，故 $\dot J=0$。异频时第二项为 $(\omega_2^2-\omega_1^2)q_1q_2$，括号用第一项减第二项，故 $\dot J=(\omega_1^2-\omega_2^2)q_1q_2$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 取局部变量 $x=q-\pi$，一阶系统为 $\dot x=p,\dot p=x$。特征值 $-1$ 对应 $p=-x$，随正时间衰减；特征值 $1$ 对应 $p=x$，随正时间增长。从 $q<\pi$ 看，$2\cos(q/2)=-2\sin(x/2)=-x+O(x^3)$，所以正动量分支入点方向为 $p=-x$，负分支出点方向为 $p=x$。从圆柱另一侧看，利用 $2\pi$ 周期在另一局部侧得到同样两条切线。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 令 $y=\tan(q/4+\pi/4)>0$，则 $\cos(q/2)=2y/(1+y^2)$，且 $dq/dy=4/(1+y^2)$。代入 $\dot q=2\cos(q/2)$ 得 $\dot y=y$，$q(0)=0$ 对应 $y(0)=1$，故 $y=e^t$。还原 $q=4\arctan(e^t)-\pi$，其导数为 $4e^t/(1+e^{2t})=2/\cosh t$。全过程在 $-\pi<q<\pi$ 内，端点只在无穷时刻达到。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 写 $T_{\mathrm{rot}}(E)=\int_0^{2\pi}(2E-2+2\cos q)^{-1/2}\,dq$。对每个 $q$，正根分母随 $E>2$ 严格增大，故周期严格减小。乘 $\sqrt{2E}$ 后被积函数是 $[1-(1-\cos q)/E]^{-1/2}$，它一致趋于 $1$；例如 $E\ge4$ 时被积函数至多 $\sqrt2$。于是所求极限为 $2\pi$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 被积函数是偶函数，令 $u=\alpha x/\sqrt{2h}$，总积分为 $(2/\alpha)\operatorname{arsinh}(\alpha c/\sqrt{2h})$。用 $\operatorname{arsinh}z=\log(z+\sqrt{1+z^2})=\log(2z)+o(1)$，得到 $(1/\alpha)\log(1/h)+O(1)$。半区间恰好为一半，系数变成 $1/(2\alpha)$。比较周期时，需先数清一个周期包含几个这种慢区积分。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** $I_{\mathrm{lib}}(2^-)-I_{\mathrm{lib}}(2-h)=\int_0^h [\pi^{-1}\log(1/u)+O(1)]\,du$，其中变元是 $u=2-E$。因为 $\int_0^h \log(1/u)\,du=h\log(1/h)+h$，主项是 $\pi^{-1}h\log(1/h)$，余项 $O(h)$。正转动一侧 $I_+(2+h)-I_+(2^+)$ 改用 $u=E-2$，导数系数是 $(2\pi)^{-1}$，所以主项是 $(2\pi)^{-1}h\log(1/h)$，余项仍 $O(h)$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**1.** 外力为 $(0,-ky)$，约束反力 $\lambda(0,1)$。由 $\dot y=0$ 得 $\ddot y=0$，所以 $-ky+\lambda=0$，即 $\lambda=ky$。横向无力，因此 $x(t)=x(0)+\dot x(0)t$，$y(t)=y(0)$；势能固定为 $ky(0)^2/2$。非零反力没有改变动能，因为许可速度的 $y$ 分量为零。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**2.** $D=(-y,1)$，反力是 $\lambda(-y,1)$，所以 $\ddot x=-y\lambda,\ddot y=\lambda$。对约束求导得
$$
(1+y^2)\lambda=\dot y\dot x,\qquad
\lambda=\frac{y\dot x^2}{1+y^2}.
$$
令 $f(x,y)=ye^{-x}$，则 $df=e^{-x}(dy-y\,dx)$，所以约束恰是 $\dot f=0$。$df$ 的 $dy$ 系数始终非零；许可速度是位置曲线 $ye^{-x}=\mathrm{const}$ 的切线，这与滑刀分布的括号不闭合不同。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**3.** 反力为 $\lambda(1,1)$，故 $m(\ddot x,\ddot y)=(F+\lambda,\lambda)$。要求 $\ddot x+\ddot y=0$ 给 $\lambda=-F/2$，所以反力 $(-F/2,-F/2)$，加速度 $(F/(2m),-F/(2m))$。反力功率是 $-F(\dot x+\dot y)/2=0$。外力可以做功，但约束只滤去外力的法向分量。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**4.** 原地把 $\theta$ 从 $0$ 转到 $\pi/2$，再沿此朝向平移 $d$，最后原地转回 $0$。转动段的接触点速度为零，平移段的接触点速度沿 $e$，均满足约束；令各段速度在拼接端点平滑归零，还能得到光滑的许可曲线。终点虽然相对初态在侧面，但在初始朝向从未瞬时横滑。许可曲线只满足速度条件，要执行这三段动作一般须额外施力或力矩；例如第 11.3 节的自由运动不允许先转动、再把转速改为零继续平移。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**5.** $\theta=-t$，所以 $(\dot x,\dot y)=(2\cos t,-2\sin t)$，积分得 $x=2\sin t,\ y=2(\cos t-1)$。于是 $x^2+(y+2)^2=4$，圆心 $(0,-2)$，半径 $2$。乘子 $\lambda=mu\omega=-2m$；由于初始 $e_\perp$ 向上，初始反力正好向下，指向圆心。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**1.** $\lambda=m(u\omega+a\dot\omega)$ 与 $J\dot\omega=-a\lambda$ 联立，给 $(J+ma^2)\dot\omega=-ma u\omega$，再代得到 $\lambda=(mJ/I)u\omega$。侧向力与接触点速度 $u e$ 正交，而系统无其他外功，故总动能恒定。也可不用功率定理：沿纵向 $m(\dot u-a\omega^2)=0$，所以
$$
\frac d{dt}\Bigl(\tfrac m2u^2+\tfrac I2\omega^2\Bigr)=
m u(a\omega^2)+I\omega(-ma u\omega/I)=0.
$$

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**2.** $I=4,E=2$，从而 $U=2,k=1/2$，$u(0)=0$ 给 $t_0=0$，角速度符号为正。于是
$$
u(t)=2\tanh(t/2),\qquad \omega(t)=\operatorname{sech}(t/2).
$$
有向总转角为 $\pi\sqrt{I/m}/a=2\pi$。实值角的两个极限相差一整圈，所以作为朝向（模 $2\pi$）它们相同。始末**速度**并不相同，因为 $u$ 从 $-2$ 变为 $2$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**3.** 约化方程在 $(u,\omega)\mapsto(u,-\omega)$ 下保持形式：$\dot u$ 不变，$\dot\omega$ 变号。由初值唯一性，两解共用 $u(t)$，且角速度互反；从同一个零角积分后，两朝向的实值提升也互反。重建方程给出 $\dot x=u\cos\theta$ 不变、$\dot y=u\sin\theta$ 变号，积分即得关于 $x$ 轴的镜像。非零角速度的两条轨道总转角绝对值相等、符号相反；若两者都为零，则路径重合，总转角都为零。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**4.** 直接设 $a=0$，有 $\dot u=\dot\omega=0$，回到质心位于接触点的模型。对题给初值和 $a>0$，$t_0=0$，$\omega(t)=\omega(0)\operatorname{sech}(kt)$，而 $I=J+ma^2\to J$、$U=\sqrt{I/m}\,\omega(0)$ 保持有限、$k=maU/I\to0$。故固定 $t$ 时角速度趋向 $\omega(0)$；但每个固定 $a>0$ 都有 $t\to+\infty$ 时角速度趋零。弛豫时间尺度 $1/k$ 发散，说明先等到很晚再取 $a\downarrow0$ 与先取 $a\downarrow0$ 再等不是同一种极限。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**5.** 质心速度是 $u e+a\omega e_\perp$，故平动动能为
$$
K_{\rm tr}=\tfrac m2(u^2+a^2\omega^2)
=\frac{ma^2}{I}E+\frac{mJ}{2I}u^2.
$$
第二项系数为正；非直走解的 $u$ 从 $-U$ 严格增至 $U$，恰在 $t_0$ 达到零，所以该时刻有唯一的全局最小值，比例为 $ma^2/I$。在过去端，$|u|$ 逐渐变小，平动动能从极限 $E$ 下降；经过最小值后，随 $|u|$ 变大而再上升到 $E$。中间增加的是关于质心的转动动能，总和不变。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 此时 $m\times I^{-1}m=0$，故 $m(t)=\ell e_i$、$\Omega=(\ell/I_i)e_i$。空间角动量恒为 $R(0)\ell e_i$，姿态却是 $R(t)=R(0)e^{t\widehat\Omega}$，即绕这条固定空间轴匀速旋转。机体内的动量分量不变，并不意味着姿态矩阵不变。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 记横向长度为 $r_\perp$，定理 13.2 给 $r_\perp\le\sqrt{d_0/A}$，且 $m_1$ 保持正号。球面上
$$
|m-\ell e_1|^2=2\ell(\ell-m_1)
=\frac{2\ell\,r_\perp^2}{\ell+m_1}
\le 2d_0/A.
$$
因此到轴点的距离至多 $\sqrt{2d_0/A}$；这个结论涵盖整个未来而不只线性近似。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** Euler 方程第三式为 $\dot m_3=(a_2-a_1)m_1m_2=0$，故 $m_3(t)=m_3(0)$。其余两式合成
$$
\frac d{dt}(m_1+i m_2)=i(a_\perp-a_3)m_3(0)(m_1+i m_2),
$$
所以复分量乘上 $e^{i(a_\perp-a_3)m_3(0)t}$。此时第一、第二惯量重合，不存在三条严格排序的中间主轴；定理 13.3 的差值 $A$ 正是零，不能用它推导指数离开。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** $A=1/2$、$B=1/6$，增长指数为 $1/\sqrt{12}$。在负轴附近取 $m_1=\epsilon>0$、$m_3=\sqrt3\,\epsilon$、$m_2=-\sqrt{1-4\epsilon^2}$，其中 $\epsilon$ 很小。它在指定的负轴不变曲线上，且 $\dot m_1=-B m_2m_3>0$，所以偏离的横向第一分量先增大，而非缩小。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 在 $+\ell e_1$ 处，$(m_2,m_3)$ 的线性矩阵是 $\left(\begin{smallmatrix}0&(A+B)\ell\\-A\ell&0\end{smallmatrix}\right)$，频率 $\ell\sqrt{A(A+B)}$。在 $+\ell e_3$ 处，$(m_1,m_2)$ 的矩阵是 $\left(\begin{smallmatrix}0&-B\ell\\(A+B)\ell&0\end{smallmatrix}\right)$，频率 $\ell\sqrt{B(A+B)}$。反转主轴只改矩阵整体符号，频率不变。纯虚根只能给线性近似中不增长，不能一般地排除由高阶项累积的失稳；本章用的是完整非线性能量守恒以及横向分量的定量界。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 横向两项的平方和为 $\ell^2\operatorname{sech}^2(\omega t)$，与 $m_2^2$ 相加给 $\ell^2$；又 $A m_1^2$ 与 $B m_3^2$ 恰相等，所以 $\eta=0$。满足 $m_2/\ell=\pm1/2$ 的时刻是 $t=\pm\operatorname{artanh}(1/2)/\omega$，两者之差为 $\log3/\omega$。跨越中间部分时间有限，而从或到两端定常点的时间无限。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 当 $\eta\uparrow A\ell^2$，$Y\to0$、$Z\to\ell\sqrt{(A+B)/B}$，$K(Y/Z)\to K(0)=\pi/2$，故周期趋于 $2\pi/[\ell\sqrt{A(A+B)}]$，是第一轴频率所对应的周期。当 $\eta\downarrow -B\ell^2$，$Z\to\ell\sqrt{(A+B)/A}$，周期趋于 $2\pi/[\ell\sqrt{B(A+B)}]$，与第三轴的线性周期一致。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** $Y^2=1-|\eta|$，$Z^2=1+|\eta|$，且 $\delta=2|\eta|/(1+|\eta|)$。因此 $K(Y/Z)=\tfrac12\log(1/|\eta|)+O(1)$，而乘在前面的 $4/Z$ 趋于四，给 $T=2\log(1/|\eta|)+O(1)$。由于 $Y,Z$ 只依赖绝对值，这个对称参数下的正、负偏置的周期严格相同。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 完整的 Euler 方程是光滑 ODE。从中间轴定常点出发，向前及向后都有唯一解，即恒等于该定常点。若一条非恒定轨道在有限时刻到达定常点，反向唯一性便使它在此前也恒定，矛盾。因此分界只在无限时刻趋到定常点。平方后的标量方程丢掉了速度方向、横向坐标和原 ODE 的接续要求，任何据此假拟的有限时刻拼接都须回到原方程检验，不能覆盖其唯一性。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 逐周期用 $R(t+T)=QR(t)$ 得 $R(nT)=Q^nR(0)$。因 $R(0)$ 可逆，恰恢复姿态等价于 $Q^n=I$。固定轴旋转的 $n$ 次幂旋转角为 $n\vartheta$，故等价于存在 $n\ge1$ 和整数 $k$ 使 $n\vartheta=2\pi k$。这正是 $\vartheta/(2\pi)$ 为有理数的条件；机体系变量周期存在则不依赖此条件。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1。** 空间惯量在轴向给 $J$，在垂直于轴的平面给 $I$，故
$$
\mathbf L=I\boldsymbol\omega+(J-I)(\boldsymbol\omega\cdot\mathbf n)\mathbf n .
$$
由旋转分解得 $\boldsymbol\omega\cdot\mathbf n=\dot\psi+\dot\varphi\cos\theta$、$\boldsymbol\omega\cdot\mathbf e_z=\dot\varphi+\dot\psi\cos\theta$。第一个投影为 $\mathbf L\cdot\mathbf n=J(\boldsymbol\omega\cdot\mathbf n)=\sigma$，第二个为
$$
I(\dot\varphi+\dot\psi\cos\theta)
-I(\dot\psi+\dot\varphi\cos\theta)\cos\theta+\sigma\cos\theta
=I\dot\varphi\sin^2\theta+\sigma\cos\theta=\mu .
$$
竖直轴与机体轴通常不重合，这就是两个守恒量不应混为一谈的原因。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2。** 式（15.5）给
$$
F(u)=2(1-u^2)(3/2-u)-3=u(2u+1)(u-2).
$$
在物理区间 $-1<u<1$，只有 $-1/2<u<0$ 时 $F>0$，两端均为简单根。由 $\dot\varphi=\sqrt3/(1-u^2)>0$，来回程的方位角都推进。依式（15.6）有
$$
T=2\int_{-1/2}^0\frac{du}{\sqrt{u(2u+1)(u-2)}},\qquad
\Delta\varphi=2\sqrt3\int_{-1/2}^0
\frac{du}{(1-u^2)\sqrt{u(2u+1)(u-2)}} .
$$
端点在开区间 $(-1,1)$ 内，额外因子 $1-u^2$ 不会引入奇性；两个积分都收敛。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3。** $u\uparrow1$ 时，若 $\mu-\sigma\ne0$，则有效势中分子趋于严格正常数、分母趋零，使 $W\to+\infty$，有限能量不允许。若 $\mu=\sigma$，则分式变为 $\sigma^2(1-u)/[2I(1+u)]\to0$，所以 $W(1)=\kappa$。南极同理，若 $\mu+\sigma\ne0$ 则势能发散，否则分式为 $\sigma^2(1+u)/[2I(1-u)]\to0$，给 $W(-1)=-\kappa$。取严格高于对应极点限值的 $\mathcal E$，由连续性在足够近的一段上都有 $\mathcal E-W>0$，所以没有局部势垒。若轨道已走入该段并朝向极点，$|\dot\theta|=\sqrt{2(\mathcal E-W)/I}$ 还在其中有正下界，可以在有限时间抵达。是否从更远处走到这段，则仍由整个势决定。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4。** $E=L^2/(2I)$，所以 $2I\mathcal E=L^2-\sigma^2$。展开并配方有
$$
F(u)=L^2\left[
\frac{(L^2-\sigma^2)(L^2-\mu^2)}{L^4}-
\left(u-\frac{\mu\sigma}{L^2}\right)^2\right].
$$
若高度不是常数，开方分离变量给振动中心 $\mu\sigma/L^2$、振幅 $\sqrt{(L^2-\sigma^2)(L^2-\mu^2)}/L^2$ 的正弦曲线，频率为 $L/I$。空间核对：没有重力则 $\mathbf L$ 恒定，球形惯量使 $\boldsymbol\omega=\mathbf L/I$。因而 $\dot{\mathbf n}=(\mathbf L/I)\times\mathbf n$，$\mathbf n$ 绕 $\mathbf L$ 以 $L/I$ 匀速旋转。其平行于 $\mathbf L$ 的部分在竖直线上的投影为 $\mu\sigma/L^2$，垂直部分投影的振幅恰是两垂直投影长度的积，和上述式子一致；即使经过极点，空间向量解仍光滑。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5。** 这里 $W(u)=u+u^2/[2(1-u^2)]$；它在两极趋向 $+\infty$，在零处为零，且
$$
W''(u)=\frac{1+3u^2}{(1-u^2)^3}>0 .
$$
所以与高度一的交点在零两侧各一处，均为简单交点。在两点间 $\mathcal E-W>0$，由推论 15.3 轨道往返经过零。$\dot\varphi=-u/(1-u^2)$ 在负侧为正、正侧为负，经过零时变号。轴的方位角因此会回摆，不能把章动仅看成绕竖直轴的快慢变化。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1。** 式（16.1）为 $\Omega^2/2-2\Omega+1=0$，故 $\Omega_\pm=2\pm\sqrt2$。相应纵向动量
$$
\mu_\pm=\tfrac34\Omega_\pm+1=\tfrac52\pm\tfrac34\sqrt2 .
$$
频率满足 $\nu_\pm^2=\tfrac34\Omega_\pm^2+(2-\Omega_\pm)^2=13/2\pm3\sqrt2$，取正平方根便是 $\nu_\pm$。两种运动在不同的 $\mu$ 上，虽有相同锥角和相同 $\sigma$，不属于同一个固定动量的约化问题。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2。** 代入 $u_*=0$，若 $\sigma=0$ 则不存在均匀进动；否则有
$$
\dot\varphi=\frac{\kappa}{\sigma},\qquad
\mu=\frac{I\kappa}{\sigma},\qquad
\dot\psi=\frac{\sigma}{J},\qquad
\nu=\sqrt{\left(\frac{\kappa}{\sigma}\right)^2+\left(\frac{\sigma}{I}\right)^2}.
$$
将 $\sigma$ 取负时，$\dot\varphi,\mu,\dot\psi$ 都取负，频率 $\nu$ 不变。转向反过来并不等于对小倾角的恢复变慢。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3。** 在 $\mu\ne\pm\sigma$ 时，式（16.2）的两份端点极限都为正无穷。取一个截断闭区间包含 $u=0$，并使外面的势能均大于 $W(0)$，则 $W$ 在该闭区间取到全局极小，且极小点不在端点。严格凸性给其唯一性。若这点为 $u_*$，令 $\theta_*$ 取对应倾角，用式（15.3）求得常角速度；由于 $W'(u_*)=0$，原倾角方程也成立，故确实构造出均匀进动。若 $\mu=\sigma$，北极势能的极限有限，最小值可能只在极点取得；例如 $\sigma^2\ge4I\kappa$ 时，式（16.4）显示北极势能低于全部内部值。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4。** $\mu=\sigma$ 时直接从式（16.4）求导，
$$
W'(u)=\kappa-\frac{\sigma^2}{I(1+u)^2}.
$$
于是 $u_*=|\sigma|/\sqrt{I\kappa}-1$。它在 $(-1,1)$ 内当且仅当 $0<|\sigma|<2\sqrt{I\kappa}$。这正是北极竖直旋转不稳的非零自旋范围。随 $|\sigma|$ 从下方趋到临界值，$u_*\uparrow1$；由式（15.3），这整支进动有
$$
\Omega=\frac{\sigma}{I(1+u_*)}
=\operatorname{sgn}(\sigma)\sqrt{\frac{\kappa}{I}} .
$$
所以沿固定符号的分支逼近端点时，极限就是上式。这里求的是非竖直姿态的进动极限，不能把极点上的 $\varphi$ 本身当成可观测方位角。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5。** 设 $V_\theta(\theta)=W(\cos\theta)-\kappa$。临界时，$V_\theta(\theta)=\kappa(1-\cos\theta)^2/(1+\cos\theta)=a\theta^4+O(\theta^6)$，其中 $a=\kappa/8$。它在小的正角度上严格递增，故从转向点 $\epsilon$ 出发的角度先降；能量积分给
$$
\tau_\epsilon=\sqrt{\frac I2}\int_{\epsilon/2}^{\epsilon}
\frac{d\theta}{\sqrt{V_\theta(\epsilon)-V_\theta(\theta)}} .
$$
为控制上端点，不能只把两个余项各自估成 $O(\epsilon^6)$ 再相减。由解析表达式微分，有 $V_\theta'(s)=4a s^3(1+O(s^2))$。在 $\theta=\epsilon r$、$1/2\le r<1$ 上积分导数，得到
$$
V_\theta(\epsilon)-V_\theta(\epsilon r)
=a\epsilon^4(1-r^4)\bigl(1+O(\epsilon^2)\bigr)
$$
且相对误差对 $r$ 一致。代回积分，因 $(1-r^4)^{-1/2}$ 可积，可得
$$
\lim_{\epsilon\downarrow0}\epsilon\tau_\epsilon
=2\sqrt{\frac I\kappa}\int_{1/2}^1\frac{dr}{\sqrt{1-r^4}} .
$$
该极限有限且正，即幅度越小时所需时间反而按 $\epsilon^{-1}$ 发散。临界处二次势项为零，没有一个非零的谐振子频率可用来估这个时间。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 常数刻度 $\rho=\omega^{-1/2}$ 满足 $\rho''=0$ 及 $\omega^2\rho=\rho^{-3}$，所以缺陷为零。代入变换得到 $Q=\sqrt{\omega}q,\ P=p/\sqrt{\omega}$，从而
$$
I_\rho=\tfrac12(\omega q^2+p^2/\omega)=E/\omega .
$$
此时 $\rho^{-2}=\omega$ 恒定，旋转钟为 $\tau=\omega(t-t_0)$，亦即振子的通常相位增量。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 以 $u=\cos t,v=\sin t$，有 $W=1$。取 $G=\operatorname{diag}(2,1/2)$，它正定且 $\det G=1$，所以
$$
 \rho(t)^2=2\cos^2t+\tfrac12\sin^2t
$$
给出精确刻度。对 $q=\cos t,\ p=-\sin t$，在 $t=0$ 有 $\rho=\sqrt2,\dot\rho=0$，故 $(Q,P)=(1/\sqrt2,0)$；在 $t=\pi/2$ 有 $\rho=1/\sqrt2,\dot\rho=0$，故 $(Q,P)=(0,-1/\sqrt2)$。两处都得到 $I_\rho=1/4$；由缺陷为零可知，中间时刻也取同样的值。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 这里 $W=6(\cos^2t+\sin^2t)=6$。取 $G=\operatorname{diag}(1/4,1/9)$，两项正好加成 $\cos^2t+\sin^2t=1$，且 $\det G\cdot W^2=1$。若改取 $G=\operatorname{diag}(1,1)$，则 $\rho^2=4\cos^2t+9\sin^2t$；二次型推导给出 $\rho''+\rho=36\rho^{-3}$，因而 $\mathcal R_\rho=35\rho^{-3}>0$。不是任意正定的二次型都满足规范化过的刻度方程。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** 取 $\rho=\sqrt{1+t}$，则 $Q(0)=q_0$、$P(0)=p_0-q_0/2$。由于 $\tau=\log(1+t)$，将初值代入旋转式，再乘回 $\rho$，得
$$
q(t)=\sqrt{1+t}\left[
 q_0\cos\log(1+t)+(p_0-q_0/2)\sin\log(1+t)\right].
$$
在 $t=0$，位置为 $q_0$，导数是 $q_0/2+(p_0-q_0/2)=p_0$。式子由精确的刻度变换和旋转系统推出，故它解原方程；初值匹配再由唯一性确定了所求的解。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 固定时刻，变换矩阵的两行分别是 $(\rho^{-1},0)$ 和 $(-\dot\rho,\rho)$，故行列式为 $1$。区域 $I_\rho\le I_0$ 映成半径 $\sqrt{2I_0}$ 的圆盘，原相平面中的面积也就是 $2\pi I_0$。由于 $q=\rho Q$，在该区域上 $\max|q|=\rho\sqrt{2I_0}$，并在 $P=0,\ |Q|=\sqrt{2I_0}$ 处取到。椭圆面积不随刻度变，沿位置轴投影的宽度却可以变。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 令 $s=\varepsilon t$。链式法则给
$$
 \rho_{\mathrm a}''=\varepsilon^2\left[\frac34\Omega^{-5/2}(\Omega')^2-\frac12\Omega^{-3/2}\Omega''\right](s).
$$
又 $\omega^2\rho_{\mathrm a}=\rho_{\mathrm a}^{-3}$，故
$$
 \rho_{\mathrm a}\mathcal R_{\rho_{\mathrm a}}
 =\varepsilon^2\left[\frac{3(\Omega')^2}{4\Omega^3}-\frac{\Omega''}{2\Omega^2}\right](s).
$$
$\Omega',\Omega''$ 在闭区间上有界；$\Omega$ 的正下界控制式中的逆幂，也控制 $\delta=\varepsilon\Omega'/(2\Omega^2)$。如果容许频率降到零，则此刻度与 $J=E/\omega$ 的读数本身都不再按原定义适用。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 记 $T=S/\varepsilon$。由例 18.3，$D=3\varepsilon[1-(1+S)^{-2}]/8$，所以
$$
 e^{-D}\le I_{\rho_{\mathrm a}}(T)/I_{\rho_{\mathrm a}}(0)\le e^D .
$$
对所有 $0\le t\le T$，$|\delta(t)|=\varepsilon/[2(1+\varepsilon t)^2]\le\varepsilon/2$。令 $\eta=\varepsilon/2+\varepsilon^2/4<1$，则 $1-\eta\le I_{\rho_{\mathrm a}}/J\le1+\eta$。把这个估计分别用于起点与终点，得到
$$
 \frac{1-\eta}{1+\eta}e^{-D}\le J(T)/J(0)\le
 \frac{1+\eta}{1-\eta}e^D .
$$
这是一组有限 $\varepsilon$ 下直接可算的界，没有用渐近记号代替常数。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 用同一时刻的 $q,p$ 计算跳变两侧的值，记 $a=\omega_-q^2$、$b=p^2/\omega_-$，则
$$
 \frac{J_+}{J_-}=\frac{\lambda a+\lambda^{-1}b}{a+b}.
$$
分母正，故比值是 $\lambda,\lambda^{-1}$ 的凸组合；取 $p=0$、$q=0$ 分别实现两端，而 $a/(a+b)$ 可在 $[0,1]$ 任意选取。因此区间恰为 $[\min(\lambda,\lambda^{-1}),\max(\lambda,\lambda^{-1})]$，当 $\lambda=1$ 时退化成单点。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 对 $J=(Q_0^2+P_0^2)/2$ 求导并代入系统，交叉项抵消，得 $\dot J=\kappa(Q_0^2-P_0^2)$，故 $(\log J)'=2\kappa\cos(2\theta)$。由角度定义，
$$
 \dot\theta=\frac{P_0\dot Q_0-Q_0\dot P_0}{Q_0^2+P_0^2}
 =\omega+\frac{2\kappa Q_0P_0}{Q_0^2+P_0^2}
 =\omega-\kappa\sin(2\theta).
$$
对 $\delta\sin(2\theta)$ 直接微分，因 $\delta\omega=\kappa$，从 $(\log J)'$ 中减去它的导数，剩下 $2\kappa\delta\sin(2\theta)\cos(2\theta)-\dot\delta\sin(2\theta)$，即 (18.3)。由 $\dot\omega=O(\varepsilon)$、$\ddot\omega=O(\varepsilon^2)$ 和频率正下界，有 $\kappa,\delta=O(\varepsilon)$、$\dot\delta=O(\varepsilon^2)$。对 (18.3) 积分至不超过 $S/\varepsilon$ 的时刻，再拿回至多 $2\sup|\delta|$ 的端点修正，得 $|\log(J(t)/J(0))|\le C\varepsilon$；取指数即得到相对误差界 (18.2)。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 在终点 $\omega(T)=\omega(0)$，于是 $E(T)/E(0)=J(T)/J(0)=1+O(\varepsilon)$。取 $\Omega(s)=1+\sin^2(\pi s/S)$，则两端频率确实相同，但 $\Omega(S/2)=2$。由 $E=\omega J$，
$$
 \frac{E(T/2)}{E(0)}=2\,\frac{J(T/2)}{J(0)}=2[1+O(\varepsilon)]\longrightarrow 2 .
$$
所以整个行程并无能量相对误差 $O(\varepsilon)$ 的估计；终点能量回来，是频率和近似守恒的作用量在终点同时回到初值附近。

</div>
