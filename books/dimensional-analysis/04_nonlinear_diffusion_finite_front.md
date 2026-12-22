# 第四章　非线性扩散为何会有真正的前沿

第三章的高斯曲线在任意正时间都铺满整条实线，再远也只是非常小，并不真正为零。如果扩散通量在低浓度处变得更弱，远处的极小尾巴还会存在吗？把通量从与浓度梯度成正比改成与浓度幂的梯度成正比，可以精确地看见区别：同样从一点放出有限总量，相似曲线却会在两个移动前沿处刚好降为零。

## 4.1 长度尺度离不开投放总量

在实线 $x\in\mathbb R$、时间 $t>0$ 上考虑
$$
\partial_t u=D\,\partial_{xx}(u^m),\qquad u\ge0,\qquad D>0,\quad m>1.
$$
把 $u$ 看作一维浓度，量纲记为 $\mathsf C$，长度、时间量纲分别记为 $\mathsf L,\mathsf T$。总量 $M=\int_{\mathbb R}u(x,t)\,dx>0$ 的量纲是 $\mathsf C\mathsf L$（若 $u$ 是三维浓度，这对应单位横截面积的总量）。方程要求 $[D]=\mathsf L^2\mathsf C^{1-m}\mathsf T^{-1}$。写通量为 $-D(u^m)_x=-mD u^{m-1}u_x$，可见乘在浓度梯度前的系数随浓度趋零而衰减。

若一个时刻的分布能用长度 $R$ 和高度 $M/R$ 描述，时间项的尺度为 $(M/R)/t$，右端的尺度为 $D(M/R)^m/R^2$。使两者处于同一量级，得到
$$
\alpha=\frac1{m+1},\qquad R(t)=(D M^{m-1}t)^{1/(m+1)},\qquad
u(x,t)=\frac{M}{R(t)}\,V\!\left(\frac{x}{R(t)}\right).
$$
$D M^{m-1}t$ 的量纲恰为 $\mathsf L^{m+1}$，所以 $x/R(t)$ 无量纲。上式是一种待验证的相似形式，不是任意扩散解一定长成这样的断言。代入并换元后，总量条件变为 $\int_{\mathbb R}V(y)\,dy=1$。当 $m\downarrow1$ 时，时间指数趋于 $1/2$，而在固定 $m>1$ 时，同质量下前沿将以更小的幂次增长。

## 4.2 前沿处不要求浓度可以逐点求两次导数

称非负函数 $u$ 为正时间的弱解，若 $u$ 和 $u^m$ 局部可积，并且对任意 $\phi\in C_c^\infty((0,\infty)\times\mathbb R)$，
$$
\int_0^\infty\int_{\mathbb R}\bigl(u(x,t)\,\partial_t\phi(t,x)+D\,u(x,t)^m\,\partial_{xx}\phi(t,x)\bigr)\,dx\,dt=0.
$$
测试函数在 $t=0$ 附近为零，因此初值需要另外验证。采用此意义，可以避免把接到零上的曲线错误地当成处处光滑的函数。

**定理 4.1（非负紧支撑源型剖面）。** 固定 $m,D,M$ 如上。若要求 $V$ 连续、非负、紧支撑且 $\int V=1$，上述相似形式给出弱解的充要条件是
$$
V(y)=(C-k y^2)_+^q,\qquad
q=\frac1{m-1},\qquad k=\frac{m-1}{2m(m+1)},\qquad
C=\left(\frac{\sqrt k}{\int_{-1}^1(1-s^2)^q\,ds}\right)^{1/(q+1/2)},
$$
其中 $r_+=\max\{r,0\}$。因此在这个相似类里，解唯一，正浓度区域为 $|x|<R(t)\sqrt{C/k}$，且 $u(x,t)\,dx$ 在 $t\downarrow0$ 时具有第三章定义 3.7 意义下的初值 $M\delta_0$。

**证明。** 先由弱方程推出剖面方程。取测试函数 $\phi(t,x)=\eta(t)\chi(x/R(t))$，其中 $\eta,\chi$ 分别在 $(0,\infty)$、$\mathbb R$ 上光滑且紧支撑。它确实是允许的测试函数，因为在 $\eta$ 的支撑内 $R(t)$ 正且有界。代入后，换元 $x=R(t)y$；时间项中含 $\eta'(t)\int V\chi$ 的部分积分为零。余下的系数用
$$
\frac{R'(t)}{R(t)}=\frac{\alpha}{t},\qquad \frac{D M^{m-1}}{R(t)^{m+1}}=\frac1t
$$
化简，得到
$$
\left(\int_0^\infty \frac{M\eta(t)}{t}\,dt\right)
\left(\int_{\mathbb R}V(y)^m\chi''(y)\,dy-\alpha\int_{\mathbb R} yV(y)\chi'(y)\,dy\right)=0 .
$$
可选前因子非零，所以 $(V^m)''+\alpha(yV)'=0$ 在分布意义下成立。分布 $W=(V^m)'+\alpha yV$ 的导数为零，且 $W$ 紧支撑。导数为零的分布作用在积分为零的测试函数上为零，因为这样的函数有紧支撑的光滑原函数；所以该分布是常数，紧支撑又迫使常数为零。因此
$$
(V^m)'=-\alpha yV.
$$
右端连续。将它取原函数后，与 $V^m$ 的差的分布导数为零，故差为常数，且两侧为连续函数；这说明 $V^m$ 有通常的连续导数。

在开集 $V>0$ 的任一连通分支内，$V$ 可微，可除以 $V$ 并积分：
$$
(V^{m-1})'=-\frac{\alpha(m-1)}m y,\qquad V(y)^{m-1}=C_0-k y^2 .
$$
分支两端有限，且端点的 $V$ 值是零，故两端必是 $C_0-k y^2$ 的两个不同根；分支包含 $0$。两个不同分支不可能都包含 $0$，而 $\int V=1$ 保证至少有一个分支。因此 $V=(C-k y^2)_+^q$，$C>0$。换元 $y=\sqrt{C/k}\,s$ 得
$$
\int V=\frac{C^{q+1/2}}{\sqrt k}\int_{-1}^1(1-s^2)^q\,ds,
$$
从而唯一确定 $C$。

反过来，这个剖面的 $V^m$ 在两前沿处导数趋零，因为幂次 $mq=q+1>1$。内外两段拼起来，$(V^m)'=-\alpha yV$ 处处成立。对一般测试函数，计算
$$
\frac{d}{dt}\left(M\int V(y)\phi(t,R(t)y)\,dy\right)
=\int u(x,t)\phi_t(t,x)\,dx+M R'(t)\int yV(y)\phi_x(t,R(t)y)\,dy.
$$
求导合法，因为 $V$ 紧支撑且测试所涉及的时间离零有正距离。对空间测试项分部积分并用剖面方程，
$$
D\int u(x,t)^m\phi_{xx}(t,x)\,dx
=\frac{D\alpha M^m}{R(t)^m}\int yV(y)\phi_x(t,R(t)y)\,dy.
$$
这里 $D\alpha M^m/R(t)^m=M R'(t)$，所以弱方程的被积时间项恰是上面全导数，积分为零。最后，对任意有界连续的 $\varphi$，
$$
\int u(x,t)\varphi(x)\,dx=M\int V(y)\varphi(R(t)y)\,dy\longrightarrow M\varphi(0),
$$
由 $R(t)\to0$、$\int V=1$ 和支配收敛可得。这才验证了点质量初值。

## 4.3 一条可以量出宽度的抛物线

**例题 4.2（$m=2$ 时的半宽与峰高）。** 此时 $q=1,k=1/12$。用无量纲半宽 $r$ 写 $V(y)=(r^2-y^2)_+/12$，积分为 $r^3/9$，所以 $r=\sqrt[3]9$。物理半宽是
$$
rR(t)=(9DMt)^{1/3},\qquad
u(0,t)=\frac{M r^2}{12 (DMt)^{1/3}}.
$$
若在同一介质中保持投放总量不变，把观察时间乘以 $8$，半宽增为两倍，峰高减半。这里有限半宽是浓度严格变为零的边界，不是给高斯尾巴任选一个高度截出来的读数。质量、点源和相似形式一起选出了剖面；本章没有据此断定一般初值的解一定是这一形状。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（改总量与改观察时间）。** 对固定的 $m,D$，将点源总量从 $M$ 改为 $\lambda M$，同时把观察时间从 $t$ 改为 $\tau t$，其中 $\lambda,\tau>0$。求物理半宽与峰高各自的倍率。怎样选 $\tau$ 才能保持半宽不变？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（浓度斜率与通量不是一回事）。** 取 $m=3$，写出归一化剖面的无量纲半宽。比较 $y$ 从内部趋向右前沿时的 $V'(y)$ 与 $(V^3)'(y)$，说明为什么弱解验证需要的是后者。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（方差刻度不等于半宽）。** 对定理 4.1 的剖面，记 $r=\sqrt{C/k}$。证明
$$
\int_{\mathbb R}y^2V(y)\,dy=\frac{r^2}{2q+3}.
$$
再从相似公式直接验证 $\frac{d}{dt}\int_{\mathbb R}x^2u(x,t)\,dx=2D\int_{\mathbb R}u(x,t)^m\,dx$。不要把非紧支撑的测试函数 $x^2$ 直接代入弱方程的定义。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（长一段时间再开始观察）。** 对定理 4.1 的解取常数 $t_0>0$、$x_0\in\mathbb R$，定义 $\widetilde u(x,t)=u(x-x_0,t+t_0)$。验证仍为正时间弱解，写出它在 $t=0$ 的浓度分布和 $t\ge0$ 的正浓度区域。它还能用以 $x_0$ 为中心、尺度仍为 $R(t)$ 的同一个固定有界剖面表示吗？

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（幂次趋于一，前沿退到无穷远）。** 记定理 4.1 的无量纲剖面为 $V_m$，证明在 $m\downarrow1$ 时，其无量纲半宽趋于无穷，且 $V_m$ 逐点及在 $L^1(\mathbb R)$ 中趋于 $(4\pi)^{-1/2}e^{-y^2/4}$。可先证明
$$
\sqrt q\int_{-1}^1(1-s^2)^q\,ds\longrightarrow \sqrt\pi \qquad(q\to\infty).
$$

</div>
