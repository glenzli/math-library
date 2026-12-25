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


## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**习题 19.1 解。** 共用频率 $\omega$ 时，两段恰是同一组常系数流的不同时间；用正弦、余弦和角公式相乘，得到 $P=M(\omega,\tau_1+\tau_2)$，相位为 $\alpha+\beta$。若其为 $m\pi$，正弦为零、余弦为 $(-1)^m$，故 $P=(-1)^m I$。这属于定理 19.1 的重根而无非零幂零项的情况，不会有线性增长。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**习题 19.2 解。** 两段均转四分之一圈，一周期矩阵为 $P=-\operatorname{diag}(1/2,2)$，周期 $T=3\pi/4$。增长轴为 $x=0$，物理时间的指数为 $\log2/T=4\log2/(3\pi)$。每回到周期起点，频率已降回一且位移为零，能量为速度平方的一半，所以每周期乘四。升频时状态为 $(p,0)$，频率平方由一变四，式（19.2）给增加 $3p^2/2$；降频时 $x=0$，不改变能量，因而能量增加全部发生在升频的一瞬间。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**习题 19.3 解。** 同相位时
$$
\tau_P=1-\frac{2+\eta+\eta^{-1}}2\sin^2\alpha .
$$
它至多是一，所以双曲只可能为 $\tau_P<-1$，即
$$
\sin^2\alpha>\frac{4}{2+\eta+\eta^{-1}}=\frac{4\eta}{(\eta+1)^2}.
$$
$\eta>1$ 时这一阈值严格小于一，而在 $\alpha=\pi/2$ 左边读数正好是一，由连续性它附近有一段严格开不稳定区间。$\eta=1$ 只会使阈值退到一，没有这一段开区间。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**习题 19.4 解。** 写两段矩阵并相乘，
$$
P=
\begin{pmatrix}3/5&2/5\\-8/5&3/5\end{pmatrix}
\begin{pmatrix}0&1\\-1&0\end{pmatrix}
=\begin{pmatrix}-2/5&3/5\\-3/5&-8/5\end{pmatrix}.
$$
迹为 $-2$、行列式为一，故两个根都是 $-1$；但是 $N=P+I=(3/5)\begin{pmatrix}1&1\\-1&-1\end{pmatrix}$ 非零且 $N^2=0$。取 $v=(1,0)^{\mathsf T}$，则 $Nv=(3/5,-3/5)^{\mathsf T}\ne0$。由 $P^n v=(-1)^n(v-nNv)$，其端点范数按 $n$ 线性增长。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**习题 19.5 解。** 令 $d=-1-\tau_P>0$，用欧氏算子范数时，任一二维矩阵 $B$ 有 $|\operatorname{tr}B|/2\le\|B\|$。若近似系数与原系数的积分差小于 $d e^{-CT}$（$C$ 按（19.3）统一控制二者），就有两块半迹的差小于 $d$，故新的半迹仍严格小于 $-1$，因行列式仍为一而保持双曲。若原先 $\tau_P=-1$，距离分界的余量就是零；这样的连续性界只能将新半迹限制在 $-1$ 附近，不能选出它在哪一侧。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**习题 20.1 解。** 此时频率常数为 $\sqrt{1+\epsilon\delta}$，故一周期矩阵是 $M(\sqrt{1+\epsilon\delta},\pi)$。其乘子为 $e^{\pm i\pi\sqrt{1+\epsilon\delta}}$，所有解有界。若 $\delta\ne0$ 且 $\epsilon>0$ 充分小，频率在一附近却不等于一，因此两乘子不同且为非实共轭，和定理 20.2 的严格带外判定一致。当 $\delta=0$，精确矩阵是 $-I$，没有线性增长；靠这个特殊点不能推断其他一阶分界点都如此。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**习题 20.2 解。** $H=-(\pi q/2)\begin{pmatrix}0&1\\1&0\end{pmatrix}$，故 $(1,-1)^{\mathsf T}$ 对应 $\pi q/2$，$(1,1)^{\mathsf T}$ 对应 $-\pi q/2$。小 $\epsilon$ 时增长特征向量趋于前者，而按 $s$ 计的增长指数为 $\epsilon q/2+O(\epsilon^2)$，因为每圈时间为 $\pi$。若 $q<0$，两个特征值交换，增长轴趋于 $(1,1)^{\mathsf T}$；指数首项变为 $\epsilon |q|/2$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**习题 20.3 解。** 令原方程的基本矩阵为 $\Phi(s)$，归一 $\Phi(0)=I$。由系数的周期性与解的唯一性，$\Phi(s+\pi)=\Phi(s)\Phi(\pi)$。将起点移到 $s_0=\varphi/2$ 的一周期矩阵为
$$
\Phi(s_0+\pi)\Phi(s_0)^{-1}
=\Phi(s_0)\Phi(\pi)\Phi(s_0)^{-1}.
$$
从该起点以原尺度重新数时间，就把余弦相位改成 $\varphi$。这两个一周期矩阵共轭，所以特征值及是否具有非平凡 Jordan 项都不变，尽管在初始坐标里写出的增长方向可以转动。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**习题 20.4 解。** 写 $\Omega/(2\omega_0)=1+\epsilon\eta/(2\omega_0)$，则缩放后的失谐首项为 $\delta=-\eta/\omega_0$，周期幅度首项为 $q_0$。所以严格带内条件为 $|\eta|<\omega_0|q_0|$；若严格反过来，则在带外。在带内，时间尺度因子 $ds/dt=\Omega/2=\omega_0+O(\epsilon)$，故增长指数为
$$
\gamma_t=\frac{\epsilon}{2}\sqrt{\omega_0^2q_0^2-\eta^2}+O(\epsilon^2).
$$
这是一阶的严格区间判定；若 $|\eta|=\omega_0|q_0|$，该估计不决定边界类型。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**习题 20.5 解。** 指数矩阵的生成元 $B_\pm=\epsilon H_0+\epsilon^2J_\pm$ 的迹为零，故 $\det(-\exp B_\pm)=\exp(\operatorname{tr}B_\pm)=1$；指数的 Taylor 式给 $-P_\pm=I+\epsilon H_0+O(\epsilon^2)$。但是
$$
B_\pm^2=\pm\epsilon^3 I.
$$
$B_+$ 的特征值为 $\pm\epsilon^{3/2}$，故 $P_+$ 的两根模分别为 $e^{\epsilon^{3/2}},e^{-\epsilon^{3/2}}$，是双曲型。$B_-$ 的特征值为 $\pm i\epsilon^{3/2}$，充分小的正 $\epsilon$ 下指数给出不实的共轭单位根，$P_-$ 是椭圆型。这里用相同的一阶幂零项，却由第二阶扰动的符号给出了两种结果；所以在共振的一阶分界上必须追踪更高阶的贡献。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

取两条初始状态构成单位阵的解，写 $W(t)=x_1x_2'-x_2x_1'$。求导后只余 $x_1x_2''-x_2x_1''$，刚度项抵消，阻尼项是 $-2\gamma W$。所以 $W(T)=e^{-2G}W(0)=e^{-2G}$，另一方面这恰是 $\det M_x$。若 $G=-1/3$，两个乘子模的乘积为 $e^{2/3}$，故较大的模至少是 $e^{1/3}>1$。这是每周期起码的谱增长，不要求知道刚度如何变化。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

换成 $y$ 后刚度恰为零，通解为 $y=A+Bt$，于是
$$
x(t)=(A+Bt)e^{-\gamma t}.
$$
对任何 $T>0$，$M_y=\begin{pmatrix}1&T\\0&1\end{pmatrix}$，有一维特征空间和 Jordan 块。原方程的乘子都为 $e^{-\gamma T}<1$；连续解中最多多出一个 $t$ 因子。比如对 $t\ge0$，$(1+t)e^{-\gamma t}$ 可被某常数乘 $e^{-\gamma t/2}$ 控制，所以状态仍指数衰减。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

两个段落长度是 $\pi/2$ 与 $\pi/4$，故 $T=3\pi/4$。去阻尼矩阵的乘子是 $-1/2,-2$，由 $e^{-\gamma T}2=1$ 得临界 $\gamma=4\log2/(3\pi)$。此时统一缩放因子为 $1/2$，原乘子是 $-1/4,-1$。后者只每周期反号，不是指数衰减；前者有严格的幅度损失。二者相异，所以临界处没有 Jordan 块。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

按选定刚度，(21.1) 的系数为常量 $\Omega_0^2$，故 $T=2\pi/\nu$ 时的去阻尼乘子为 $e^{\pm i\Omega_0T}$。积分余弦项一周为零，$G=\gamma_0T$，所以物理乘子为 $e^{-\gamma_0T\pm i\Omega_0T}$。当 $\gamma_0>0$ 时全衰减，$\gamma_0=0$ 时全有界（即使两乘子合并也只是旋转到 $\pm I$），$\gamma_0<0$ 时有增长，实际上每个非零实解的周期状态都随 $e^{-\gamma_0T}$ 的幂增长，至多乘一个有界且逆也有界的周期旋转因子。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

$I$ 和 $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ 都有行列式一、迹二；前者的幂全是 $I$，后者的第 $k$ 次幂右上角为 $k$。$G=0$ 时指数缩放未改变这种区别；固定 $G>0$ 时两者的幂再乘 $e^{-kG}$（固定相似变换只改变范数常数），就都指数衰减。后一个仍可能有短时间的剪切放大，但不决定长期的 Floquet 稳定性。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$\delta=0$ 使 $d=0$，所以增长的一阶条件为 $|q|/(4\omega_0)>g$，临界 $|q|=4\omega_0g$。题给值有 $a=(6/5)/8=3/20$，$g=2/20$，故 $\Gamma_{\max}(\epsilon)=\epsilon/20+o(\epsilon)$。这个结果刻画小 $\epsilon$ 的增长率，并不等于有限调制幅度下的精确乘子对数。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$a=1$，严格增长条件为 $(\delta/2)^2<1-9/16=7/16$，也就是 $|\delta|<\sqrt7/2$。当 $\delta=1$，$d=1/2$，增长率为 $\epsilon(\sqrt3/2-3/4)+o(\epsilon)>0$。当 $\delta=2$，$d=1$，无阻尼一阶特征值合并，但物理指数为 $-3\epsilon/4+o(\epsilon)$，故小幅度下严格衰减。这里无阻尼根合并的边界不是耗散和泵入相抵的边界。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

该例 $a=d=1$，慢矩阵为 $\begin{pmatrix}0&-2\\0&0\end{pmatrix}$。两个特征值都为零，且矩阵本身不是零。有限 $\epsilon$ 时高阶修正可能移动这对根，不能从一阶特征值为零推得真实周期矩阵为 $\pm I$。若 $g>0$，去阻尼的指数为 $o(\epsilon)$，而阻尼恰减 $\epsilon g$，故仍衰减；若 $g=0$，这一项也没有了，需要算更高阶才知道是有界、临界或增长。这个限制是对一阶判据而言，不是说给定方程无法另行分析。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

相位改变等价于把未改相位的系数的时间原点移到 $t_0=\phi/(2\Omega)$。设 $\Phi(t)$ 为原状态从零出发的基本矩阵，$T=\pi/\Omega$。系数周期性和解的唯一性给 $\Phi(t+T)=\Phi(t)\Phi(T)$。从 $t_0$ 出发的一周期矩阵于是为
$$
\Phi(t_0+T)\Phi(t_0)^{-1}
=\Phi(t_0)\Phi(T)\Phi(t_0)^{-1}.
$$
它与原矩阵相似，两个精确乘子都不变。随之改变的是在新时刻测到的特征向量，也就是增长模对新的初相的要求。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

$d=0$ 时，(22.3) 的非对角元都为 $-a$。特征向量 $(1,-1)^{\mathsf T}$ 的慢率为 $+a$，$(1,1)^{\mathsf T}$ 的慢率为 $-a$。因 $R(0)=I$，前者在领先阶给 $y_\tau/y=-1$，后者为 $+1$。由 $x_t=\Omega y_\tau-\epsilon g y$ 在 $t=0$ 换回物理状态，速位比分别趋于 $-\omega_0$ 与 $+\omega_0$。两个一阶根相异，故小 $\epsilon$ 的实际 Floquet 特征线趋于这两条线；阻尼使两指数分别为 $\epsilon(a-g)+o(\epsilon)$ 与 $-\epsilon(a+g)+o(\epsilon)$。初态可含两种相位，甚至恰在实际衰减线上而不含增长分量，所以谱增长不能解释成每个初相都纯沿增长模演化。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** $\nu=\sqrt{9-5}=2$，$\omega_+=5,\omega_-=1$。由 $A_++A_-=1$、$5A_++A_-=0$，得 $A_+=-1/4,A_-=5/4$。模态能量给
$$
 E=2\left(5\cdot\frac1{16}-\frac{25}{16}\right)=-\frac52,
$$
与初态的倒置势能相同。另一方面 $z'(0)+i\Omega z(0)=3i$，而 $|z(0)|=1$，代入 (23.4) 得 $P=(9+4)/2=13/2>0$。两个守恒量的符号确实不同。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 临界时 $w''=0$。由 $w(0)=0,w'(0)=1$ 得 $w=t$，所以 $z(t)=te^{-i\Omega t}$、$|z(t)|=|t|$。又 $z'(t)=(1-i\Omega t)e^{-i\Omega t}$，故 $|\dot z|^2-\kappa|z|^2=1+\Omega^2 t^2-\kappa t^2=1$，原能量一直为 $1/2$。频率共合时有额外的乘 $t$ 的解；任意缩小这条解的初值，仍能在足够长时间后离开固定小邻域。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 当 $\sigma=\sqrt{\kappa-\Omega^2}$，由 $z=e^{(\sigma-i\Omega)t}$ 得 $|z'|^2=(\sigma^2+\Omega^2)|z|^2=\kappa|z|^2$，故 $E=0$，而半径随 $e^{\sigma t}$ 增长。能量是动能与倒置势能的相减；在这条轨道上两者大小同步增长并相消。因此守恒值为零并不控制位置或速度的大小。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 实形式为 $L=x\dot y-y\dot x+\Omega(x^2+y^2)$。由 $\ddot x=2\Omega\dot y+\kappa x$、$\ddot y=-2\Omega\dot x+\kappa y$，
$$
 \frac{d}{dt}(x\dot y-y\dot x)=x\ddot y-y\ddot x
       =-2\Omega(x\dot x+y\dot y).
$$
这与 $\Omega|q|^2$ 的导数抵消。对频率 $\omega$ 的纯圆模，$\operatorname{Im}(\overline z z')=-\omega|z|^2$，故 $L=(\Omega-\omega)|z|^2$。快模为 $-\nu|A_+|^2<0$，慢模为 $\nu|A_-|^2>0$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 若有周期 $T>0$，比较 $z(t+T)$ 与 $z(t)$。不同频率的两个指数函数线性无关（在 $t=0$ 对原函数和导数同时列式即可），且两振幅非零，故 $e^{-i\omega_+T}=e^{-i\omega_-T}=1$。因此频率比为整数比。若 $\omega_+/\omega_-=p/q$ 且 $p,q$ 互素，最小共同整圈数就是 $(p,q)$，对应 $T=2\pi p/\omega_+=2\pi q/\omega_-$。取 $\Omega=2,\kappa=1$，频率比 $(2+\sqrt3)/(2-\sqrt3)=7+4\sqrt3$ 无理，只要两模都非零，解有界却没有正周期。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** $\nu=2,\omega_-=1,\omega_+=5$。代入 (24.3)，得
$$
 \lambda_{\mathrm{slow}}=-i+\tfrac14d+O(d^2),\qquad
 \lambda_{\mathrm{fast}}=-5i-\tfrac54d+O(d^2).
$$
慢模的实部对小正 $d$ 为正，对应原来的负能量圆模放大；快模则衰减。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 判别式为 $(d+2i\Omega)^2+4\kappa=d^2+4i\Omega d$。对小正 $d$，取实部为正的平方根有
$$
 \sqrt{d^2+4i\Omega d}=(1+i)\sqrt{2\Omega d}+O(d^{3/2}).
$$
所以增长根的实部是 $\sqrt{\Omega d/2}-d/2+O(d^{3/2})$，首阶为 $\sqrt{\Omega d/2}$。$d=0$ 时两根合并成重根，简单根求导用到的分母为零；平方根分裂而非一次漂移正是由此产生。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 两条线性方程的特征矩阵是
$$
 \begin{pmatrix}
 \lambda^2+d_1\lambda-\kappa & -2\Omega\lambda\\
 2\Omega\lambda & \lambda^2+d_2\lambda-\kappa
 \end{pmatrix}.
$$
行列式为 $(\lambda^2-\kappa)^2+(d_1+d_2)\lambda(\lambda^2-\kappa)+(d_1d_2+4\Omega^2)\lambda^2$。由 $\lambda^3$ 系数，四根实部的和为 $-(d_1+d_2)<0$。定理 24.3 已证明有两个实部正、两个实部负；负和只表示负实部的总绝对量盖过正实部总量，不要求每一根都衰减。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 在复化状态上定义 $E_+=\tfrac12(|\dot q|^2+k|q|^2)$，计算导数时取内积的实部，斜对称 $J$ 项仍不贡献，故 $\dot E_+=-\dot q^*D\dot q$。若 $q=e^{\lambda t}u$、$u\ne0$ 是某个模，则
$$
 2\operatorname{Re}\lambda\,E_+(t)
   =-|\lambda|^2e^{2\operatorname{Re}\lambda t}u^*Du .
$$
$\lambda=0$ 不可能，因为它给出 $ku=0$。又 $D$ 正定且 $E_+(t)>0$，所以上式右边严格负，推出 $\operatorname{Re}\lambda<0$。倒置势模型没有这一正定性。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 两个矩阵的迹都是 $2$，由 (24.6)，从慢根出发，对 $\varepsilon$ 的共同首阶漂移为 $\omega_-/(2\nu)$，向右。可是 $\det D_1=0$、$\det D_2=1$。替换为 $\varepsilon D_i$ 后，第二个四次式比第一个多 $\varepsilon^2\lambda^2$，故对 $\varepsilon>0$ 二者是不同的首一多项式，根的多重集合不可能相同。事实上若一根共用，作差会要求 $\lambda=0$，而任一多项式的常数项都是 $\kappa^2>0$，两式没有共同根。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 球面度量给 $T=(\dot\theta^2+\sin^2\theta\,\dot\phi^2)/2$，势能是 $\cos\theta$。故 $p_\theta=\dot\theta$、$p_\phi=\sin^2\theta\,\dot\phi$，Legendre 变换得到 (25.1)。同时 $q_1=\sin\theta\cos\phi$、$q_2=\sin\theta\sin\phi$，直接计算 $q_1\dot q_2-q_2\dot q_1=\sin^2\theta\,\dot\phi$。左边是在整个球面切丛上定义的竖直角动量，不需要选经度；在极点它为零，尽管 $\phi$ 在那里没有定义。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 当 $x_*=-1/2$，(25.2) 得 $j^2=(3/4)^2/(1/2)=9/8$，所以 $j=3/(2\sqrt2)$、$E_*=1/4$。式 (25.5) 给 $\omega_{\rm nut}=\sqrt{7/2}$、$\omega_\phi=\sqrt2$。小振动周期趋向 $2\pi/\sqrt{7/2}$，乘绕轴角速度得到转角趋向 $4\pi/\sqrt7$。它不是两个整数频率之前默认的整圈。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 令 $x=-1+\delta$，$0<\delta\ll1$。明写 $j^2=(2\delta-\delta^2)^2/(1-\delta)=4\delta^2+O(\delta^4)$，所以 $\delta=|j|/2+O(|j|^3)$。能量公式展开为 $E_*=-1+2\delta+O(\delta^2)$，故 $E_*=-1+|j|+O(j^2)$。它是可达能量的下边界在向下静止状态附近的形状，不是向上直立状态 $(0,1)$ 的内部奇点。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** $P(x)$ 只依赖 $j^2$，故转向点、周期 $T$ 和作用量 $I$ 对 $j\mapsto-j$ 不变。但 $\Delta\phi$ 的积分外面带一个 $j$，所以方位转角取相反号；在 $j>0$ 时它严格正。在固定能量下，(25.4) 因而给 $\partial_j I=-\Delta\phi/(2\pi)<0$，只要仍在正则可达区间。这说明两种相反绕向可以共享一个经向作用量值，并不意味着该值对正角动量单调增加。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 南端写 $x=-1+\delta_-$，则 $P=4(E+1)\delta_- - j^2+O(\delta_-^2)$，因而 $x_-+1=j^2/[4(E+1)]+O(j^4)$。另一端写 $x=E-\delta_+$，得 $P=2(1-E^2)\delta_+-j^2+O(\delta_+^2)$，所以 $E-x_+=j^2/[2(1-E^2)]+O(j^4)$。两次展开用的是 $j=0$ 时的简单根。$x_+$ 靠近非极点 $E$，其中 $1-x^2$ 保持正下界；南端却离极点只有 $j^2$ 的量级，转角积分中的额外 $(1-x^2)^{-1}$ 可抵消积分外的小 $j$，留下有限的符号敏感贡献。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 写 $q=(u-v)/\sqrt2$、$p=(u+v)/\sqrt2$，逐分量算得 $dq_i\wedge dp_i=du_i\wedge dv_i$，故变换正则。两个函数 $K_1=u\cdot v$、$K_2=u_1v_2-u_2v_1$ 生成的线性流分别为
$$
(\dot u,\dot v)=(u,-v),\qquad
(\dot u,\dot v)=(R_{\pi/2}u,R_{\pi/2}v),
$$
其中 $R_{\pi/2}$ 是逆时针转 $90$ 度的线性算子。在第二个流下内积 $K_1$ 不变，故 Poisson 括号为零；也可见第一流的两个互逆伸缩保留 $K_2$。$K_2$ 是角动量 $J$ 在这些坐标里的式子，生成全局转动圈。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 在主积分取 $s=j^2(1+t^2)$、$t\geq0$，则
$$
j\int_{j^2}^{s_0}\frac{ds}{s\sqrt{s-j^2}}
=2\,\operatorname{sgn}(j)\int_0^{\sqrt{s_0-j^2}/|j|}
                 \frac{dt}{1+t^2}
=2\,\operatorname{sgn}(j)\arctan\left(\frac{\sqrt{s_0-j^2}}{|j|}\right).
$$
在北极取 $E=1$ 时，$U(\delta)=2\delta^2(2-\delta)$，线性首项消失。此时最近距离由 $\delta^2$ 与 $j^2$ 平衡，换元的导数在极点趋零；原来按 $E-1$ 固定正数给出的误差界不统一，不能直接套两处极点各半圈的证明。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 反向输送把 (26.2) 取逆，得 $\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$。同向绕两次则平方，得 $\left(\begin{smallmatrix}1&-2\\0&1\end{smallmatrix}\right)$，即 $\alpha$ 不变、$\beta_+\mapsto\beta_+-2\alpha$。作用量是正则一形式的归一化圈积分，线性作用于同调类，所以经向标签由 $I$ 变为 $I-2j$。这是比较同一个环面上两套圈的标号，不是给同一摆动增加两次真的绕轴运动。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 轴两侧的 $I$ 连续极限相同，因为 $j=0$ 处附加项为零；但要求导数也粘好就要 $+b(E)+n=-b(E)$，即 $n=-2b(E)$。当 $-1<E<1$ 时 $n=-1$，当 $E>1$ 时 $n=-2$。同一个整数不能同时取这两个值。分别在一条穿轴小邻域可以选光滑的圈作用量，故障出在要把这些选择绕整数圈闭合，而不是出在所有轴值都不正则。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 上侧从正到负时 $\beta_+\mapsto\beta_--2\alpha$；第二次在同一类能量上从负到正，规则取逆，$\beta_-\mapsto\beta_++2\alpha$。合起来基底原样返回，总矩阵是恒等。相比 (26.2) 同样穿轴两次，但这里没有把临界值夹在两个不同区间的跨越之间。真正的不变量是绕临界值的有向圈数，而不是坐标图上的穿轴次数。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 展开 $P=2x^3-2Ex^2-2x+(2E-j^2)$。所以三根之和是 $E$，两两乘积和是 $-1$。令 $x_-=-1+s$、$U=x_++x_3=2+h-s$，则 $x_+x_3=-1-x_-U$，故
$$
(x_3-x_+)^2=U^2-4x_+x_3=(U-2)^2+4sU.
$$
由 $P(-1+s)=0$ 得 $s=j^2/[4(2+h)]+O(j^4)$，所以 $4sU=j^2+O(j^4)$，而 $(U-2)^2=(h-s)^2=h^2+O(|h|j^2+j^4)$。因此误差为 $O(D^3)$，相对于首项 $D^2$ 至多是 $O(D)$；即使 $j$ 非常小，也有不消失的 $h^2$ 一同计入首项。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** $j=0$ 时三根是 $-1,1,E$。当 $h<0$ 且靠近零，顺序为 $(-1,E,1)$，所以 $\Delta=-h$、$x_3-x_-=2$；当 $h>0$，顺序为 $(-1,1,E)$，所以 $\Delta=h$、$x_3-x_-=2+h$。两边都有 $k'^2=\Delta/(x_3-x_-)\sim |h|/2$，周期前因子趋二，得
$$
T=\log(32/|h|)+O(|h|\log(1/|h|)).
$$
换序发生在两枚北端根，但互补模数只看它们的无向间距，故两边的对数系数为一、加法常数都是 $\log32$，这里仍是纬向周期而不是任意绕行定义。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 此路径 $D=j$、$\Theta=\pi/2$。故 $T\sim\log(32/j)$，$\Delta\phi\to3\pi/2$。两种角速度的主项分别是
$$
\frac{2\pi}{\log(32/j)},\qquad
\frac{3\pi}{2\log(32/j)}.
$$
第二个除以第一个趋 $3/4$。平均角速度的趋零不是方位角停止变化，而是有限转角分布到一个越来越长的周期里。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 两条路上 $D=2j$，周期都有 $T=\log(16/j)+O(j\log(1/j))$。正斜率路径的 $\Theta=\pi/6$，所以转角趋 $11\pi/6$；反向路径的 $\Theta=5\pi/6$，转角趋 $7\pi/6$。两者共享相同的模长尺度却留下不同的方向信息，因此不能用周期一致来断定两条路径的转角也一致。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 用 $v=\sqrt{(\delta-A)/(\delta+B)}$，反解得 $\delta=(A+Bv^2)/(1-v^2)$。求导为 $2(A+B)v/(1-v^2)^2$，而平方根为 $(A+B)v/(1-v^2)$，故原积分化为
$$
\int_0^1\frac{2\,dv}{A+Bv^2}
=\frac{2}{\sqrt{AB}}\arctan\sqrt{B/A}.
$$
令 $\Theta'$ 为给定向量从正横轴量起的角，其正弦、余弦分别是 $2\sqrt{AB}/(A+B)$、$(B-A)/(A+B)$，所以 $\tan(\Theta'/2)=\sqrt{A/B}$，结论为 $2\arctan\sqrt{B/A}=\pi-\Theta'$。这个写法用乘积 $AB$ 和差 $B-A$ 保留两个尺度；当 $A$ 比 $B$ 小很多时，不需对两个近似数相减以还原小根。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 此时 $P=2(1+x)(1-x)^2$，所以 $I=(\sqrt2/\pi)\int_{-1}^1(1+x)^{-1/2}dx=4/\pi$。南端的平方根逆幂可积，北端的被积函数有有限极限。周期则积 $1/\sqrt P$，北端按 $1/[2(1-x)]$ 发散。这是同一个多项式进入两个不同权重的具体结果，不意味相空间闭轨道的积分面积也无穷大。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 在 $j>0$，$\partial_h\log D=h/D^2$、$\partial_j\log D=j/D^2$，而 $\partial_h\Theta=-j/D^2$、$\partial_j\Theta=h/D^2$。所以 $L_h=\log(32/D)+1-(h^2+j^2)/D^2=\log(32/D)$，$L_j=-hj/D^2+\Theta-2\pi+jh/D^2=\Theta-2\pi$。于是
$$
\partial_j L_h=-j/D^2=\partial_h L_j.
$$
如果单独把转角中 $\Theta$ 的符号翻转，$L_j$ 中的 $\Theta$ 符号也随之翻转，右边成为 $+j/D^2$，与左边不再相等，因而不能是同一个作用量的两条导数。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 固定 $h<0$、$j\to0$ 时 $\Theta\to\pi$，故 $L_j/(2\pi)$ 在正侧趋 $-1/2$、负侧趋 $+1/2$，要在负侧加 $-j$ 才能与正侧同斜率。当 $h>0$，$\Theta\to0$，斜率改成正侧 $-1$、负侧 $+1$，故负侧须加 $-2j$。这样从首阶奇异公式读出的两个整数，和命题 26.1 由精确的转角轴限得到的圈修正一致。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 当 $h=0$，$\Theta=\pi/2$、$D=|j|$，从 (28.3) 得 $I=4/\pi-\tfrac34|j|+O(j^2\log(1/|j|))$。但取 $\partial_h I$ 是固定非零 $j$ 再挪动能量，由 (25.4)、(27.2) 它等于 $(2\pi)^{-1}\log(32/|j|)+O(|j|\log(1/|j|))$，故发散。前者只记一条参数切线上的函数值，不含垂直于该路径的导数信息；两式并不矛盾。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 由 $\zeta=r\sin t+\mathrm i r\cos t=\mathrm i r e^{-\mathrm i t}$，连续辐角从 $\pi/2$ 走到 $\pi/2-2\pi$，即在复平面转了一个负圈。分支对数改变量为 $-2\pi\mathrm i$，因此 (28.4) 中的实部变化为 $\operatorname{Re}(2\pi\mathrm i\zeta)=-2\pi j$。除以 $2\pi$ 后，作用量的整数偏移是 $-j$，与底图逆时针而同调圈变为 $\beta-\alpha$ 的约定相符。

</div>

## 第二十九章

[返回第二十九章习题](29_linear_foucault_pendulum_and_rotating_ellipse.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1 解。** $\sin(\pm\pi/6)=\pm1/2$，所以转速 $-f$ 分别为 $-\Omega_E/2$ 和 $\Omega_E/2$，符号相反。带方向的参考线要转满 $2\pi$ 才回到相同方向，所需 $4\pi/\Omega_E$；若只跟踪无向直线，则一半时间已相同。赤道 $f=0$，该理想水平模型没有进动，不能给它一项有限的返转周期。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2 解。** $w=e^{ift}z$ 给 $w_0=A,w'_0=ifA$。因此 $w=A\cos\nu t+iAf\sin\nu t/\nu$，半轴是 $A$ 与 $A|f|/\nu$，比值 $|f|/\nu$。非零 $f$ 使短轴非零，虽然常见系统中这个比很小。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3 解。** 取 $z'_0=-ifA$（在此初点只有 $y$ 向速度），使 $w'_0=z'_0+ifA=0$。于是 $w=A\cos\nu t$，回到地板得 $z=Ae^{-ift}\cos\nu t$。摆锤的位置在每一刻落在方位 $-ft$ 的线，但该初始速度不是完全静止释放。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4 解。** $\nu>|f|$，所以 $e^{i(\nu-f)t}$ 与 $e^{-i(\nu+f)t}$ 给相反绕向、正频率大小分别为 $\nu-f$ 与 $\nu+f$。后者减前者是 $2f$，只取大小时为 $2|f|$。只有一个圆模时半径不变且没有长轴，无从定义一个转动的摆线；慢转轴是两种快运动组合后的性质。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5 解。** 令 $E=(|\dot q|^2+\omega_0^2|q|^2)/2$。由方程，
$$
 \dot E=\dot q^{\mathsf T}(\ddot q+\omega_0^2q)
       =-2f\,\dot q^{\mathsf T}J\dot q=0 .
$$
$J$ 反对称，故最后配对恒为零；但 $J\dot q$ 当速度非零时不是零向量，它可以改变速度的方向，不改变这份能量账。

</div>

## 第三十章

[返回第三十章习题](30_foucault_anisotropic_frequency_splitting_and_polarization.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1 解。** 一阶导数乘 $-i\omega$，第一式的 $-2f\dot y$ 成为 $+2if\omega Y$，第二式的 $+2f\dot x$ 成为 $-2if\omega X$。两非对角元乘积为 $4f^2\omega^2$，按行列式要减去它。令 $u=\omega^2$，便得
$$
 u^2-(\omega_x^2+\omega_y^2+4f^2)u+\omega_x^2\omega_y^2=0.
$$
这是 (30.3) 的二次方程，速度项的平方与刚度平方出现在中间系数。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2 解。** 当 $f=0$，两方程独立，所以正频率为 $\omega_x,\omega_y$，模态分别在各自主轴上作直线振动。式 (30.4) 也给它们的差按大小为 $|\omega_x-\omega_y|$。这一差不需要任何 Coriolis 力就能存在。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3 解。** (30.4) 给 $4f^2=d^2-b^2$，故 $|f|=\frac12\sqrt{d^2-b^2}$。若 $b$ 未知，仅有 $0\le |f|\le d/2$；例如 $b=0$ 可由转动产生整份频差，$b=d$ 则可全由刚度差产生。即使知道 $b$，这一读数也给不出 $f$ 的符号。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4 解。** $D=F>0$ 时，$\sqrt{D^2+F^2}=\sqrt2F$，故 $R_+\to1-\sqrt2$、$R_-\to1+\sqrt2$。符号相反，仍是反方向绕；但绝对值一个小于一、另一个大于一，都不是圆。这是刚度差和速度耦合留下的可分辨极化差。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5 解。** 正频率公式 (30.3) 只含 $f^2,f^4$，所以 $f$ 取反不动频率。极化比 (30.5) 的分母线性含 $f$，因此每一模的 $R_\pm$ 同时反号，半轴长度比例保留但有向绕行反转。在 $f=0$ 时此比值公式不使用；题意所说取反和方向改变适用于非零的 $f$。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1　解。** 设置 $H=0$，得 $p=\pm q\sqrt{1-q^2/2}$，其中 $0\le q\le\sqrt2$。最大位移是 $q=\sqrt2$，此处速度为零。在 (31.2) 中，$t<0$ 有 $\tanh t<0$，故 $p_h>0$，位移从零增加到折返点；$t>0$ 有 $p_h<0$，位移逐渐减回零。由于 $q_h$ 在两段分别严格单调，完整覆盖两支。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2　解。** 左环由 $(q_h,p_h)$ 同时变号得到。阻尼积分用的是 $p_h^2$，没有变化；外力积分只含一次 $p_h$，因此变号。故左环的函数是 $M_-(t_0)=-4d/3-A\sin(\omega t_0)$，可视为右环相位平移半周期，临界幅值仍由 $A=4d/3$ 决定。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3　解。** 因 $dq_h/dt=p_h$，$\int p_h^2dt=\int p_h\,dq_h$。外去一段积分为 $\int_0^{\sqrt2}q\sqrt{1-q^2/2}\,dq$；返程的 $p_h$ 与 $dq_h$ 都为负，贡献相同。令 $s=1-q^2/2$，两段之和为 $2\int_0^1 s^{1/2}ds=4/3$，与双曲函数积分一致。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4　解。** 临界幅值是
$$
 g_{\rm cr}(\omega)=\frac{4d}{3\sqrt2\pi}\frac{\cosh(\pi\omega/2)}{\omega}.
$$
对它的对数求导得 $(\pi/2)\tanh(\pi\omega/2)-1/\omega$。设 $x=\pi\omega/2$，驻点条件就是 $x\tanh x=1$；左边从零严格升到无穷，唯一正解。靠近零频时 $g_{\rm cr}$ 如常数除以 $\omega$ 发散；趋向高频时如常数乘 $e^{\pi\omega/2}/\omega$ 发散，因此唯一驻点为全局最小。这里比较的是一阶条件，不是对有限扰动的精确阈值测绘。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5　解。** 令 $r=4d/(3A)\in(0,1)$。零点相位 $\theta=\omega t_0$ 在一周期内得到 $\theta_1=\arcsin r$、$\theta_2=\pi-\arcsin r$。因为 $M'=A\omega\cos\theta$，在两点处的绝对值同为 $\omega\sqrt{A^2-(4d/3)^2}>0$。在 $A=4d/3$ 时两点合并到 $\pi/2$，导数为零且二阶导严格负，成为切触。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1　解。** 把时钟原点固定在驱动余弦的峰值，代入后比较一阶项得 $q_1''-q_1=g\cos(\omega t)$；立方弹力从三阶起，阻尼因另有 $\varepsilon$ 也不出现在一阶式。齐次解 $c_1e^t+c_2e^{-t}$ 不能取非零周期形式，故唯一周期解是
$$
 q_1(t)=-\frac{g}{1+\omega^2}\cos(\omega t),\qquad
 p_1(t)=\frac{g\omega}{1+\omega^2}\sin(\omega t).
$$
对于非零驱动，靠近鞍点的有界参考本身随相位摆动，不应一直用旧原点作参考来积半无限时间的真实功率。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2　解。** 在无扰动折返点，$H_q=-q+q^3=\sqrt2$，$\dot p=q-q^3=-\sqrt2$。第二个非零值意味着轨道穿过而非相切于 $p=0$，因此可跟踪附近的截面交点；第一个非零值意味着截面上 $q\mapsto H(q,0)$ 局部单调可逆，能量相等就是同一个截面位置，能量差的一阶导数也可检测相交曲线的斜率差。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3　解。** 令 $B^u(t)=H(z^u(t))-H(\Gamma(t+t_0))$，$B^s$ 同理。两者导数都是 $\varepsilon$ 乘对应的 $G$ 差。因 $B^u(-\infty)=0$，有 $B^u(0)=\varepsilon \int_{-\infty}^0(G_u-G_\Gamma)\,dt$；因 $B^s(\infty)=0$，有 $B^s(0)=-\varepsilon\int_0^\infty(G_s-G_\Gamma)\,dt$。截面差是 $B^u(0)-B^s(0)$，这里的减号与稳定半轨道那一项的负号相消，故两个积分都带正号。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4　解。** 速度场为 $(p,q-q^3-\varepsilon d p+\varepsilon g\cos(\omega t))$，散度为 $\partial_q p+\partial_p(q-q^3-\varepsilon d p+\varepsilon g\cos(\omega t))=-\varepsilon d$。由变分系统行列式的 Liouville 公式，一周期 $\mathcal T$ 的映射导数行列式为 $e^{-\varepsilon d\mathcal T}<1$，所以小面积元收缩。横截同宿定理给的是局部不变集及其符号动力学，不要求此集覆盖一个保持面积的开放区域。耗散映射也可一向扩张得足以产生拉伸，同时另一向收缩得更强。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5　解。** 阈值时 $M$ 在相位 $t_*$ 处取局部严格最大值零，且 $M''(t_*)<0$。那么 $M-\varepsilon$ 在该邻域始终为负，无零点。$M+\varepsilon$ 在中心为正，固定小邻域两端仍为负，两侧导数分别严格正、严格负，故有两个简单零点。两族都同样 $C^1$ 趋于 $M$，所以仅有一阶切触并不决定真正分裂函数的交点。

</div>
<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1　解。** $q_0=\pi/2$ 时 $\sin q_0=1$，因此 $p_0=\dot q_0-\gamma\sin\tau_0$。初相 $0$ 给 $p_0=0$，初相 $\pi/2$ 给 $p_0=-\gamma$；平均系统中 $\dot{\bar q}_0=\bar p_0$，所以其初始角速度分别为 $0,-\gamma$。若第二种初相也想给 $p_0=0$，须把真实 $\dot q_0$ 改为 $\gamma$。这不是改重力势，而是让同一个慢初值配合不同的即时快运动。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2　解。** 同样的拉氏量给 $p=\dot q-\gamma s(\tau)\sin q$，Hamilton 函数是 $\tfrac12[p+\gamma s(\tau)\sin q]^2-c\cos q$。因 $\langle s\rangle=0$，交叉项在平均后消去；平均势为 $-c\cos q+\tfrac12\gamma^2\langle s^2\rangle\sin^2 q$。倒立曲率为 $-c+\gamma^2\langle s^2\rangle$，故条件 $\gamma^2\langle s^2\rangle>c$。窄脉冲和宽波的最高速度即使一样，一个周期内快速度平方的累积也可明显不同；平均势取的是后者。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3　解。** 写极大点为 $\pi\pm x$，$\cos x=c/(c+\delta)=1-\delta/c+O(\delta^2)$，故 $x\sim\sqrt{2\delta/c}$。求导有 $\bar U''=\cos q(c+B\cos q)-B\sin^2q$，在极大点化为 $-B(1-c^2/B^2)=-2\delta+O(\delta^2)$。势垒为 $\delta^2/[2(c+\delta)]\sim\delta^2/(2c)$。角宽按平方根、曲率按一次、势垒按二次变化，不能把三种尺度混为一谈。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4　解。** 初相只平移快参数，向量场的周期平均不变。定理 33.2 的积分原函数仍有同一上界，两条轨迹都以 $O_T(\varepsilon)$ 逼近从共同正则初值出发的唯一平均轨迹，故用三角不等式得到所求。若取共同 $q_0=\pi/2,p_0=0$，初相 $0$ 给 $\dot q_0=0$，初相 $\pi/2$ 给 $\dot q_0=\gamma$，二者差 $\gamma$ 与 $\varepsilon$ 无关。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5　解。** $\bar U(\pi+x)=c\cos x+(c/2)\sin^2 x$。展开后常数是 $c$，二次项 $-cx^2/2+cx^2/2=0$，四次项 $cx^4/24-cx^4/6=-cx^4/8$，所以是四阶平顶。这个结论属于平均系统的非线性势能；实际线性方程需看每一快周期的单周期矩阵，平均的一阶曲率抵消后，遗漏的小量会决定长期是否增长。

</div>

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1　解。** 对二阶矩阵有 $\det(M-I)=\det M-\operatorname{tr}M+1$。当 $\det M=1$ 时，$\operatorname{tr}M=2-\det(M-I)$。由 $M-I=T(A+O(T))$，其行列式为 $T^2\det A+O(T^3)$，立即得到公式。若不保证行列式，取 $M(T)=(1+T^2)I$，则 $A=0$ 但迹为 $2+2T^2$。所以正是体积保持把未知的二阶迹约束住。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2　解。** 写归一化的周期特征函数 $1+\delta x_1+O(\delta^2)$、$\langle x_1\rangle=0$。一阶平均给 $\lambda_0'(0)=-\langle v\rangle=0$，其余部分为 $-x_1''=v$。二阶将方程对一个周期积分得系数 $-\langle vx_1\rangle=-\sum_{n\ne0}|v_n|^2/n^2$，其中 $(x_1)_n=v_n/n^2$。对 $v=\cos\tau+\kappa\cos2\tau$，平方和为 $1/2+\kappa^2/8$，故 $\lambda_0=-(1/2+\kappa^2/8)\delta^2+O(\delta^3)$。取零均值原函数 $s=\sin\tau+(\kappa/2)\sin2\tau$，正好 $\langle s^2\rangle=1/2+\kappa^2/8$。若 $\dot Y/\ell=-\gamma s$，向上谱判据的二阶号即由 $\gamma^2\langle s^2\rangle-c$ 决定，核对上一章。对一般 $v$ 不一定有半周期反号，不能直接声称三次项总消失。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3　解。** (34.3) 改写为 $x_{\tau\tau}+(\lambda+\delta\cos\tau)x=0$。令 $\tau=2z$，有 $x_{\tau\tau}=x_{zz}/4$，故 $a=4\lambda$，$q_{\rm m}=-2\delta$。于是
$a_0(-2\delta)/4=-(4\delta^2)/(8)+(7\cdot16\delta^4)/(128\cdot4)+O(\delta^6)=-\delta^2/2+7\delta^4/32+O(\delta^6)$。原来的 $7/128$ 是以 $q_{\rm m}$ 为自变量、以 $a$ 为谱值的系数；两尺度都换过来以后才能代入阈值关系。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4　解。** 在 $\gamma^2=2c$，$\lambda-\lambda_0=-7\gamma^4\varepsilon^4/32+O(\varepsilon^6)$。由 $\Delta(\lambda_0,\delta)=2$ 及中值定理，
$\Delta-2=4\pi^2(7\gamma^4/32)\varepsilon^4+o(\varepsilon^4)$。写 $\Delta=2\cosh(2\pi\varepsilon\,\nu)$，其中 $\nu$ 是单位物理时间增长指数。用 $2\cosh y=2+y^2+O(y^4)$ 得 $\nu=\sqrt{7/32}\,\gamma^2\varepsilon+o(\varepsilon)$。它趋零，显著增长要观察约 $\varepsilon^{-1}$ 的物理时间；固定时长的平均误差界不覆盖这个增长尺度。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5　解。** 由 (34.5) 开平方，
$\gamma_c(\varepsilon)=\sqrt{2c}[1+(7/16)c\varepsilon^2+O(\varepsilon^4)]$。所以
$a_c(\Omega)=\frac{\sqrt{2g\ell}}{\Omega}[1+\frac{7g}{16\ell\Omega^2}+O(\Omega^{-4})]$。阈值的支点速度幅度 $\Omega a_c$ 趋于 $\sqrt{2g\ell}$，而位移幅度趋零，首项按 $\Omega^{-1}$ 变化。两者不同，正是高频、小位移且有限快速度的设定。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

由 (35.2)，
$$
 W(U)=\frac{T_0}{\pi\sqrt{2m}}\int_0^U(U-E)^{-1/2}\,dE
 =\frac{2T_0}{\pi\sqrt{2m}}\sqrt U .
$$
偶对称使 $x_\pm(U)=\pm W(U)/2$。解 $|x|=T_0\sqrt U/(\pi\sqrt{2m})$ 得
$$
 V(x)=\frac{2m\pi^2}{T_0^2}x^2=\frac\kappa2x^2,\qquad
 \kappa=\frac{4\pi^2m}{T_0^2}.
$$
这就是频率 $2\pi/T_0$ 的普通谐振子。若事先不知道偶对称性，不能从同一宽度唯一得到这条势。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

将周期代入 (35.2)，并用
$$
 \int_0^U (U-E)^{-1/2}\,dE=2\sqrt U,\qquad
 \int_0^U E(U-E)^{-1/2}\,dE=\frac43U^{3/2},
$$
得到 $W(U)=(2T_0/(\pi\sqrt{2m}))\sqrt U(1+2\lambda U/3)$。它的导数为 $T_0( U^{-1/2}+2\lambda\sqrt U)/(\pi\sqrt{2m})>0$。对偶势，取正负参数 $s=\operatorname{sgn}(x)\sqrt U$，可写
$$
 x=\frac{T_0}{\pi\sqrt{2m}}\left(s+\frac{2\lambda}{3}s^3\right),\qquad
 V(x)=s^2.
$$
$x(s)$ 的导数处处正，尤其在零点非零，故其逆在零点解析，$V$ 也光滑、有非退化最小值。最后把刚求出的 $W'$ 代回 (35.1)，用 $\int_0^E v^{1/2}(E-v)^{-1/2}\,dv=\pi E/2$ 和对应的 $\pi$ 常数积分，确实得到 $T_0(1+\lambda E)$，不是仅从待求势假定了这个周期。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

令 $s_U=\sqrt{2U/\kappa}$。由 (35.5)，
$$
 x_\pm(U)=\pm s_U+\delta(\sqrt{d^2+s_U^2}-d),\qquad
 S(U)=\delta(\sqrt{d^2+s_U^2}-d).
$$
$X_{-\delta}(s)=-X_\delta(-s)$，所以其逆满足 $X_{-\delta}^{-1}(x)=-X_\delta^{-1}(-x)$，平方后得到 $V_{-\delta}(x)=V_\delta(-x)$。当 $\delta\ne0$，对于每个 $U>0$ 的中点 $S(U)$ 都不是零，且符号随 $\delta$ 改变，两势不同。如果允许常数位置平移，但要求平移后的唯一最低点仍为零，则平移常数只能是零，不能把这两势变成同一个势。它们的周期仍相同，因为中点的变化完全没有进入宽度。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

$X'(s)=1+2cs$，所以在整个开对称区间 $(-a,a)$ 内严格正当且仅当 $2|c|a\le1$：等号时只在某个未包含的端点导数为零，若希望在闭区间内也有正导数则需要严格小于。取这样的区间，$X$ 具有光滑逆，将势定义为 $V(X(s))=\kappa s^2/2$。这给出局部势阱，转折位置的能量范围为 $0<U<\kappa a^2/2$，并且 $X(s)-X(-s)=2s$，由定理 35.3 其周期恒为 $2\pi/\omega$。当 $c\ne0$ 时，$1+2cs$ 在全实轴上必然改变符号，故 $X$ 不能扩张为全实轴的单调逆坐标；要获得全局等时势必须另选剪切函数，如例 35.4。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

从正向运动的 $p=+\sqrt{2m(E-V)}$ 与反向运动的 $p=-\sqrt{2m(E-V)}$ 同时贡献正积分，可得
$$
 I(E)=\frac{\sqrt{2m}}{\pi}\int_{x_-(E)}^{x_+(E)}
        \sqrt{E-V(x)}\,dx
 =\frac{\sqrt{2m}}{\pi}\int_0^E \sqrt{E-v}\,W'(v)\,dv.
$$
第二式在两个转折分支各自换元获得，积分有限。若两势的周期函数相同，(35.2) 给出它们的宽度函数相同，并且宽度在正能量区间可微，故宽度导数也相同；代入上式即得作用量相同。也可通过将 $\sqrt{E-v}=\int_v^E( z-v)^{-1/2}dz/2$ 代入并交换积分，得到 $I(E)=\int_0^E T(z)\,dz/(2\pi)$，更直接地说明它们的周期与零能量作用量一旦相同，完整的作用量函数相同。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

取 $\alpha=0$，由 (36.4) 有 $D=-3\beta/(8\kappa)$，因此
$$
 T(E)=\frac{2\pi}{\omega}\left(1-\frac{3\beta}{8\kappa}\mathfrak a^2+O(\mathfrak a^4)\right)
 =\frac{2\pi}{\omega}\left(1-\frac{3\beta E}{4\kappa^2}+O(E^2)\right)
$$
和
$$
 \Omega(E)=\omega\left(1+\frac{3\beta}{8\kappa}\mathfrak a^2+O(\mathfrak a^4)\right)
 =\omega\left(1+\frac{3\beta E}{4\kappa^2}+O(E^2)\right).
$$
故对充分小的正能量，$\beta>0$ 时周期短、频率高于线性振子，$\beta<0$ 则反过来。负四次项的势在极远位置可能不再上升，本结论只使用零点附近的局部势阱，不能延伸到越过势阱的能量。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

由 $5\alpha^2/(12\kappa^2)=3\beta/(8\kappa)$，得到 $\beta=10\alpha^2/(9\kappa)$。对 $X(s)=s+c s^2$，令 $s(x)=x+p x^2+q x^3+O(x^4)$ 代回 $x=s+c s^2$，得到 $p=-c,q=2c^2$。所以
$$
 V(x)=\frac\kappa2s(x)^2=\frac\kappa2x^2-\kappa c x^3
                       +\frac{5\kappa c^2}{2}x^4+O(x^5).
$$
比较 (36.3) 的规范，$\alpha=-3\kappa c,\ \beta=10\kappa c^2=10\alpha^2/(9\kappa)$。这个局部剪切具有恒定周期，所以它当然满足首阶抵消条件。一般只知道该三次、四次系数关系，并不能保证五次以上的各项仍形成等时剪切。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

此时 $s(x)=x\sqrt{1+\gamma x^4/(3\kappa)}=x+\gamma x^5/(6\kappa)+O(x^9)$，反解为 $X(s)=s-\gamma s^5/(6\kappa)+O(s^9)$（可将此候选代回验证到八阶）。所以 $c_3=0$、$c_5=-\gamma/(6\kappa)$。代入命题 36.1 的 $j=2$ 项得到
$$
 \frac{T(E)}{2\pi/\omega}
 =1+5\left(-\frac{\gamma}{6\kappa}\right)\frac{\binom42}{4^2}\mathfrak a^4
   +O(\mathfrak a^8)
 =1-\frac{5\gamma}{16\kappa}\mathfrak a^4+O(\mathfrak a^8).
$$
没有三次逆坐标系数，故没有 $\mathfrak a^2$ 修正。此势对应 $\alpha=\beta=0$，与定理 36.2 的零首阶频移一致；但 $\gamma\ne0$ 时仍然不等时。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

在足够小的区间，两个 $X$ 都满足 $X'>0$ 且在零点导数为 $1$，所以势具有解析非退化最小点。对 $X(s)=s+c s^{2j+1}$，(36.2) 只保留常数及第 $j$ 项，精确得到
$$
 T(E)=\frac{2\pi}{\omega}\left[1+(2j+1)c\frac{\binom{2j}{j}}{4^j}
          \mathfrak a^{2j}\right].
$$
在 $c\ne0$ 时，周期显然随能量改变，尽管第 $j$ 阶以前的全部修正都为零。对 $X(s)=s+c s^{2j}$，新增项完全是偶函数，由定理 35.3 或 (36.2) 直接得周期恒为 $2\pi/\omega$。这种对比显示在逆坐标中，只有奇数阶系数进入周期，即使偶数阶剪切使原势曲线变得十分不对称。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

在 $\alpha=0,\beta>0$ 时，$D=-3\beta/(8\kappa)$。因此 (36.6) 为
$$
 E(I)=\omega I+\frac{3\beta}{8\kappa m}I^2+O(I^3),\qquad
 \frac{dE}{dI}=\omega+\frac{3\beta}{4\kappa m}I+O(I^2).
$$
另一方面练习 36.1 已得 $\Omega(E)=\omega[1+3\beta E/(4\kappa^2)+O(E^2)]$。代入 $E=\omega I+O(I^2)$、$\omega^2=\kappa/m$ 后，得到的 $I$ 一次系数同为 $3\beta/(4\kappa m)$。若是精确等时势，则 $T(E)=2\pi/\omega$ 在其能量范围内恒定，由 (36.5) 直接积分 $I=E/\omega$。反函数 $E(I)=\omega I$ 精确成立，所有更高阶作用量系数都为零（而非仅二次系数消失）。

</div>

## 第37章　匀速角变量上求一个原函数，为什么有时会被小除数阻挡

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$\cos(2\theta_1-\theta_2)$ 对应 $k=(2,-1)$ 及其负号，$k\cdot\omega=2-2=0$，所以不相容。$\sin(\theta_1+\theta_2)$ 对应 $k=(1,1)$，$k\cdot\omega=3\ne0$；取 $u=-\cos(\theta_1+\theta_2)/3$，直接求 $D_\omega u=\sin(\theta_1+\theta_2)$ 且平均为零。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

若 $f$ 连续且 $\int_0^{2\pi}f=0$，取 $u(\theta)=\omega^{-1}\int_0^\theta f(t)dt$，该函数及导数周期，减去其平均可得唯一零平均解。非零整数 $k$ 有 $|k\omega|\ge|\omega|$，(37.3) 可取 $\tau=0,\gamma=|\omega|$。由 Fourier 系数公式，$\|u\|_{H^s}^2=\sum_{k\ne0}(1+k^2)^s|f_k|^2/(k^2\omega^2)\le|\omega|^{-2}\|f\|_{H^s}^2$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

由 $|u_k|\le\gamma^{-1}|k|^\tau|f_k|$，支撑内 $|k|\le K$ 给 $|u_k|\le \gamma^{-1}K^\tau|f_k|$，Parseval 求和得第一式。梯度的所有分量平方和给 $\sum |k|^2|u_k|^2$，同理至多 $\gamma^{-2}K^{2\tau+2}\|f\|_2^2$，开方得第二式。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

写 $k=(m,n)\ne(0,0)$。若 $n=0$，$|m|\ge1$，可直接取所需固定常数。若 $n\ne0$，$m^2-2n^2$ 是非零整数，所以
$|m+\sqrt2 n||m-\sqrt2 n|\ge1$。
由 $|m-\sqrt2n|\le\sqrt3\sqrt{m^2+n^2}=\sqrt3|k|$（Cauchy），得到 $|m+\sqrt2 n|\ge1/(\sqrt3|k|)$。因此 $\gamma=1/\sqrt3,\tau=1$ 在全部非零模式适用。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

取 $f(\theta)=\sum_j |k_j|^{-j/2}\cos(k_j\cdot\theta)$。任一固定阶 $s$ 的导数由 $\sum_j |k_j|^{s-j/2}$ 控制，因 $|k_j|\ge2^j$，充分大的 $j$ 使该和有限，故光滑实值且均值零。若序列中有一个真正共振模态，它的目标系数非零便已否定可解性。若序列所有模态非共振，由 Fourier 方程，
$|u_{k_j}|\ge |k_j|^{j/2}/2$，其增长超过所有固定幂，而任何分布的 Fourier 系数只能以固定幂为上界。因此同样不存在分布解。

</div>

## 第38章　Hamilton 扰动的一阶平均怎样在保持正则结构的条件下进行

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$D_\omega=\omega\partial_\theta$，角平均 $F_0=0$，故 $S=(A/\omega)\sin\theta$。辅助 Hamilton 流给 $\dot\theta=0$、$\dot I=-(A/\omega)\cos\theta$，所以
$\Phi_S^\varepsilon(\theta,I)=(\theta,I-\varepsilon (A/\omega)\cos\theta)$。
代入原 $H_\varepsilon=\omega I+\varepsilon A\cos\theta$ 得 $\widehat H_\varepsilon=\omega I$，精确抵消，不存在更高阶余项。该特殊性依赖线性的 $H_0$ 与不含 $I$ 的 $S$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$\omega(I)=I$，角平均为零，取 $S=\sin\theta/I$，在所述区域光滑。Poisson 括号给
$\{H_0,S\}=-I\partial_\theta S=-\cos\theta$，
$\{F,S\}=(\partial_\theta F)(\partial_I S)=(-\sin\theta)(-\sin\theta/I^2)=\sin^2\theta/I^2$。
在 $I=0$ 附近除数 $I$ 无统一正下界且所求 $S$ 本身奇异，所以该解不能直接用来生成跨过 $I=0$ 的光滑正则变换。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

新系统 $\dot I_1=\varepsilon B\sin(\theta_1-\theta_2)$、$\dot I_2=-\varepsilon B\sin(\theta_1-\theta_2)$。故 $\frac d{dt}(I_1+I_2)=0$ 恒成立，而 $\frac d{dt}(I_1-I_2)=2\varepsilon B\sin(\theta_1-\theta_2)$。因为角差恒定，第二量保持常值当且仅当 $\varepsilon B=0$ 或该角差的正弦为零。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

从 (38.5)，$|I(t)-I(0)|\le C\varepsilon^2|t|\le CT|\varepsilon|$。辅助流是短时间 $\varepsilon$ 的光滑 Hamilton 流，在经过的紧区域内 $\dot I=-\partial_\theta S$ 有界，所以原坐标动作量 $\mathcal I$ 与新坐标动作量 $I$ 逐点相差至多 $C_1|\varepsilon|$。因此
$|\mathcal I(t)-\mathcal I(0)|\le|\mathcal I(t)-I(t)|+|I(t)-I(0)|+|I(0)-\mathcal I(0)|\le(2C_1+CT)|\varepsilon|$。该论证要求轨迹和短时间辅助流始终在已验证的区域，不是全时稳定性。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

用定理38.1 的积分展开，光滑性使二阶系数为
$\{F,S\}+\frac12\{\{H_0,S\},S\}$。而 $\{H_0,S\}=F_0-F$，代入得 $\tfrac12\{F,S\}+\tfrac12\{F_0,S\}$，其余项为 $O(\varepsilon^3)$ 在紧集上（可再用一次积分 Taylor 公式）。第38.1题中 $F_0=0$，且 $F$ 与 $S$ 都不依赖 $I$，故 $\{F,S\}=0$，二阶项确实消失，与精确解相符。

</div>

## 第39章　平衡点附近如何把 Hamilton 多项式整理到四次正规形

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

由 $z_j=(q_j+ip_j)/\sqrt2$、$\bar z_k=(q_k-ip_k)/\sqrt2$，直接用 $\{q_j,p_k\}=\delta_{jk}$、$\{p_j,q_k\}=-\delta_{jk}$ 得 $\{z_j,\bar z_k\}=\tfrac12(-i\delta_{jk}-i\delta_{jk})=-i\delta_{jk}$。$H_2=\sum\omega_j z_j\bar z_j$，据 Leibniz 得 $\{H_2,z_j\}=i\omega_jz_j,\{H_2,\bar z_j\}=-i\omega_j\bar z_j$。对各单项式的乘积再应用 Leibniz，每个 $z_j$ 因子加 $i\omega_j$、每个共轭因子减 $i\omega_j$，求和给 (39.2)。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

对 $z_1^2\bar z_2$，$\alpha-\gamma=(2,-1)$，与 $\omega=(1,2)$ 的内积为零，故共振。对 $z_1z_2\bar z_2$，差为 $(1,0)$，内积一，非共振。由于存在前一个共振三次单项式，定理39.2 的无三次共振假设失效，若该系数非零，三次正规形必须保留它。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

设整数差 $(m_1,m_2)=\alpha-\gamma$ 满足 $m_1\omega_1+m_2\omega_2=0$。若 $m_1\ne0$，则 $\omega_1/\omega_2=-m_2/m_1$ 为有理数，矛盾；故 $m_1=0$ 也迫使 $m_2=0$。因此 $\alpha=\gamma$，四次时 $|\alpha|=|\gamma|=2$，仅有 $I_1^2,I_1I_2,I_2^2$ 三种单项式。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

式 (39.4) 的四次项为 $H_4+\{H_3,S_3\}+\frac12\{\{H_2,S_3\},S_3\}$。由 $\{H_2,S_3\}=-H_3$，最后一项化为 $-\frac12\{H_3,S_3\}$，所以两括号贡献之和恰为 $\frac12\{H_3,S_3\}$。因此不能只考虑 $H_3$ 沿辅助流的一次变化而遗漏 $H_2$ 的二次变化。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

$F(\theta)=2\sqrt2 a(3\cos\theta+\cos3\theta)/4$，所以可取 $G(\theta)=\frac{a}{\sqrt2\omega}(3\sin\theta+\frac13\sin3\theta)$，其导数正比于 $F$。同例题计算，$\langle\{H_3,S_3\}\rangle=(3/2)I^2\langle F'G-FG'\rangle=-3I^2\langle F^2\rangle/\omega$。余弦谐波正交给 $\langle F^2\rangle=(a^2/2)(9/2+1/2)=5a^2/2$，故平均括号为 $-15a^2 I^2/(2\omega)$，取一半即四次正规形贡献 $-15a^2I^2/(4\omega)$。

</div>

## 第40章　两个振子的频率一样时，为什么四次共振形可约化到一个球面上

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

一比一共振令 z 因子数与共轭因子数相同；四次单项式只能是两个 $z$ 与两个 $\bar z$，可各自配成 $(z_i\bar z_j)(z_k\bar z_l)$。$z_1^2\bar z_2^2=\bar c^2=(S_x-iS_y)^2$，取实部给 $S_x^2-S_y^2$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

$c=\bar z_1z_2$、$\bar c=z_1\bar z_2$。Leibniz 给 $\{c,\bar c\}=i z_2\bar z_2-i z_1\bar z_1=-2iS_z$。又 $\{I_1,c\}=-ic,\{I_2,c\}=ic$，故 $\{S_z,c\}=-ic$，共轭给 $\{S_z,\bar c\}=i\bar c$。$S_x=(c+\bar c)/2,S_y=(c-\bar c)/(2i)$。代入得 $\{S_x,S_y\}=-\{c,\bar c\}/(2i)=S_z$、$\{S_z,S_x\}=(-ic+i\bar c)/2=S_y$、$\{S_z,S_y\}=(-ic-i\bar c)/(2i)=-S_x$，正是 (40.3)。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

在 $Re_x$，特征值平方 $4R^2(4-1)(1-2)=-12R^2$，故谱为 $\pm 2i\sqrt3 R$，对应最小 $A_x$ 的稳定型。在 $Re_y$，切空间 $(S_z,S_x)$ 的循环形式给特征值平方 $4R^2(A_x-A_y)(A_y-A_z)=4R^2(-1)(-2)=8R^2$，故为 $\pm2\sqrt2 R$，对应中间系数的双曲鞍型。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

旋转频率 $2A S_x(0)=A$，所以 $S_y(t)+iS_z(t)=i(\sqrt3/2)e^{iAt}$，即 $S_y(t)=-(\sqrt3/2)\sin(At),S_z(t)=(\sqrt3/2)\cos(At)$。于是 $I_1(t)=1+(\sqrt3/2)\cos(At)$、$I_2(t)=1-(\sqrt3/2)\cos(At)$，二者各自最大 $1+\sqrt3/2$、最小 $1-\sqrt3/2>0$，总和恒二。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

固定 $J$ 后，新增项相对于 $S$ 的梯度为 $2bS$，代入 (40.4) 得 $-S\times2bS=0$，所以约化方程不变。而且由 (40.2)，这一新增多项式在原 $z$ 变量上恒等为零。因此同一个以 $z,\bar z$ 表示的四次正规形在用 $J,S$ 表示时可以添加该代数恒等式，不影响物理或数学状态。

</div>
