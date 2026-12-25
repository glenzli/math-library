# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 记 $a_j(q)=(Aq+b)_j$，则 $\partial_i a_j=A_{ji}$。由定义 1.7，
$$
d\alpha=\sum_{i<j}(A_{ji}-A_{ij})\,dq_i\wedge dq_j.
$$
在各对坐标切向量上取值，知它为零当且仅当 $A_{ji}=A_{ij}$ 对所有 $i<j$ 成立，也就是 $A=A^{\mathsf T}$。由定理 1.8，这正是所求的充要条件。

当 $A$ 对称时，取
$$
f(q)=\tfrac12 q^{\mathsf T}Aq+b^{\mathsf T}q.
$$
对任意 $q\in U$ 和 $u\in T_qU$，有
$$
df_q(u)
=\tfrac12\big(u^{\mathsf T}Aq+q^{\mathsf T}Au\big)+b^{\mathsf T}u
=(Aq+b)^{\mathsf T}u=\alpha_q(u).
$$
所以 $df=\alpha$；这个公式不需要 $U$ 连通。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** $L_k$ 是坐标切片，自由坐标是 $q_1,\ldots,q_k$ 和 $p_{k+1},\ldots,p_n$，共有 $n$ 个。在沿着 $L_k$ 的切向量上，$i\leq k$ 时 $dp_i$ 取值为零，$i>k$ 时 $dq_i$ 取值为零。因此定义 1.3 中的每项 $dq_i\wedge dp_i$ 限制到 $L_k$ 上都为零。由定义 1.5，$L_k$ 是 Lagrange 子流形。

只有 $k=n$ 时它是一形式在非空开集上的图像：这时 $L_n$ 是 $\mathbb R^n$ 上零一形式的图像。若 $k<n$，则 $\pi(L_k)$ 由 $q_{k+1}=\cdots=q_n=0$ 给出。任意一点沿 $e_{k+1}$ 移动任意小的非零距离就会离开该集合，所以它不是开集。按定义 1.1，一形式的图像投影后应当恰好得到它的定义域，故此时不可能是非空开集上的图像。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由定理 1.8 和定义 1.7，$\Gamma_\alpha$ 是 Lagrange 子流形意味着 $\partial_x Q=\partial_y P$。沿题设的两条线段，取
$$
f(x,y)=\int_{x_0}^{x}P(t,y_0)\,dt+\int_{y_0}^{y}Q(x,t)\,dt.
$$
区间 $I,J$ 包含相应端点之间的整段，故积分都有定义。上限低于下限时仍用有向积分。

第一项与 $y$ 无关，由微积分基本定理得到 $\partial_y f=Q(x,y)$。求 $\partial_x f$ 时，第二项的积分区间固定，且被积函数和它的 $x$ 偏导连续，可以在积分号下求导。因此
$$
\begin{aligned}
\partial_x f(x,y)
&=P(x,y_0)+\int_{y_0}^{y}\partial_x Q(x,t)\,dt\\
&=P(x,y_0)+\int_{y_0}^{y}\partial_y P(x,t)\,dt
=P(x,y).
\end{aligned}
$$
两项一阶偏导都是光滑函数，所以 $f$ 光滑，且 $df=P\,dx+Q\,dy=\alpha$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 记 $r^2=x^2+y^2$，$P=-y/r^2$，$Q=x/r^2$。分母在 $U$ 上不为零，所以 $\gamma$ 光滑。计算得
$$
\partial_x Q=\frac{1}{r^2}-\frac{2x^2}{r^4}
=\frac{y^2-x^2}{r^4},
\qquad
\partial_y P=-\frac{1}{r^2}+\frac{2y^2}{r^4}
=\frac{y^2-x^2}{r^4}.
$$
因此 $\gamma$ 闭，由定理 1.8，$\Gamma_\gamma$ 是 Lagrange 子流形。

令 $c(t)=(\cos t,\sin t)$，$0\leq t\leq 2\pi$。单位圆上 $r^2=1$，故
$$
\gamma_{c(t)}(c'(t))=\sin^2 t+\cos^2 t=1.
$$
若在整个 $U$ 上有 $df=\gamma$，链式法则给出 $(f\circ c)'(t)=1$。由微积分基本定理，$f(c(2\pi))-f(c(0))=2\pi$。但 $c(2\pi)=c(0)$，左边是零，矛盾。所以 $\gamma$ 闭而不正合。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 写 $\beta=\sum_i b_i\,dq_i$。$\tau_\beta$ 的逆是 $\tau_{-\beta}$，两者都光滑。平移不改变 $q_i$，将 $p_i$ 变成 $p_i+b_i\circ\pi$。用定义 1.5 的拉回公式、链式法则和定义 1.7，
$$
\begin{aligned}
\tau_\beta^*\omega
&=\sum_i dq_i\wedge\big(dp_i+d(b_i\circ\pi)\big)\\
&=\omega-\pi^*\Big(\sum_i db_i\wedge dq_i\Big)
=\omega-\pi^*(d\beta).
\end{aligned}
$$
若 $d\beta=0$，上式立即给出 $\tau_\beta^*\omega=\omega$。反过来，若 $\tau_\beta^*\omega=\omega$，则 $\pi^*(d\beta)=0$。任取 $q\in U$ 以及 $u,v\in T_qU$，在 $(q,0)$ 处把这个拉回作用于 $(u,0),(v,0)$。因为 $d\pi$ 分别把它们送到 $u,v$，得到 $(d\beta)_q(u,v)=0$。所以 $d\beta=0$。

最后，$\tau_\beta$ 将 $(q,\alpha_q)$ 送到 $(q,\alpha_q+\beta_q)$，故 $\tau_\beta(\Gamma_\alpha)=\Gamma_{\alpha+\beta}$。若 $\Gamma_\alpha$ 是 Lagrange 子流形，由定理 1.8，$d\alpha=0$。再用 $d\beta=0$ 和外微分的线性性，得到 $d(\alpha+\beta)=0$，所以新图像也是 Lagrange 子流形。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 由式 (2.1)，$\dot q=p^2$，$\dot p=0$。所以 $p$ 始终等于初值，从而 $\Phi_t(q,p)=(q+tp^2,p)$，对所有 $t\in\mathbb R$ 都有定义。计算拉回时固定 $t$：
$$
\Phi_t^*\omega_0=(dq+2tp\,dp)\wedge dp=dq\wedge dp.
$$
用 $(Q,P)$ 表示像点坐标，由 $P=p$、$q=Q-tP^2$ 得知像恰为
$$
\{(Q,P):-1<P<1,\quad tP^2<Q<1+tP^2\}.
$$
对每个 $P\in(-1,1)$，相应水平截线的长度都是 $1$。积分得面积 $\int_{-1}^1 1\,dP=2$。这里曲边的位置随 $P$ 改变，但每条截线的长度没有改变。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由式 (2.1)，$\dot q=h'(s)p$、$\dot p=-h'(s)q$。因此 $\dot s=q\dot q+p\dot p=0$。令 $s_0=(q_0^2+p_0^2)/2$、$\lambda=h'(s_0)$，沿这条轨道的 $\lambda$ 是常数。解为
$$
q(t)=q_0\cos(\lambda t)+p_0\sin(\lambda t),\qquad
p(t)=-q_0\sin(\lambda t)+p_0\cos(\lambda t).
$$
这组公式保持 $s=s_0$；直接求导验证方程及初值，再用定理 2.3 的唯一性，即知它给出了全时流。原点总是静止；在非零初态，两个速度分量同时为零当且仅当 $h'(s_0)=0$。

在 $r>0$ 处写 $q=r\cos\theta$、$p=r\sin\theta$，则 $\omega_0=r\,dr\wedge d\theta$。流保持 $r$，将角度改为 $\theta-t h'(r^2/2)$，角度按模 $2\pi$ 理解。用局部角坐标计算，
$$
\Phi_t^*\omega_0
=r\,dr\wedge\bigl(d\theta-t h''(r^2/2)r\,dr\bigr)
=r\,dr\wedge d\theta.
$$
直角坐标中的流公式在原点也是光滑的，所以等式两边都是全平面上的连续二形式。它们在原点以外相等，取极限便知在原点也相等。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 由式 (2.1)，$\dot p=-p^2$、$\dot q=2qp$。若 $p_0=0$，两个坐标都保持初值，存在区间为 $\mathbb R$。若 $p_0\ne 0$，在 $p$ 非零时有 $\frac{d}{dt}(1/p)=1$。由初值得到 $p(t)=p_0/(1+tp_0)$，进而
$$
\Phi_t(q_0,p_0)=\left(q_0(1+tp_0)^2,\ \frac{p_0}{1+tp_0}\right),
\qquad I_{(q_0,p_0)}=\{t\in\mathbb R:1+tp_0>0\}.
$$
在这个含零的区间上，直接求导可验证两个方程；定理 2.3 保证解的唯一性。若 $p_0\ne0$，接近有限端点 $-1/p_0$ 时 $|p(t)|$ 发散，故不能延伸。若 $p_0=0$，同一公式也给出全时的静止解。

因此 $D_t=\{(q,p):1+tp>0\}$，其中 $D_0=\mathbb R^2$。若 $(Q,P)=\Phi_t(q,p)$，则 $1-tP=1/(1+tp)>0$，并且
$$
Q(1-tP)^2=q,\qquad \frac{P}{1-tP}=p.
$$
这给出了 $\Phi_{-t}\circ\Phi_t$。同一计算把 $t$ 换成 $-t$，给出 $\Phi_t\circ\Phi_{-t}$ 在 $D_{-t}$ 上是恒等映射，所以逆映射确为 $\Phi_{-t}$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 按定义 2.2，$dK(X_K)=\omega_0(X_K,X_K)=0$，故 $dK(Y)=(1+q^2)dK(X_K)=0$。链式法则说明 $K$ 沿 $Y$ 的积分曲线不变。

但 $\iota_Y\omega_0=(1+q^2)dK$。由 Cartan 公式 (2.3)、$d\omega_0=0$ 以及 $d^2K=0$，
$$
\mathcal L_Y\omega_0
=d\bigl((1+q^2)dK\bigr)
=2q\,dq\wedge(q\,dq+p\,dp)
=2qp\,dq\wedge dp.
$$
在 $(1,1)$ 处，这个二形式在有序向量对 $(\partial_q,\partial_p)$ 上取值为 $2$。按定义 2.4，它就是流的拉回在零时刻的变化率。如果局部流在该点附近保辛，拉回在所有充分小的时间都应等于 $\omega_0$，变化率便应为零。因此这个局部流不保辛。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 流是 $\Phi_t(\theta,r)=(\theta,r+t)$，对所有实数 $t$ 都有定义。它拉回 $d\theta$ 得 $d\theta$，拉回 $dr$ 得 $d(r+t)=dr$，所以 $\Phi_t^*\omega=\omega$。

若存在全局光滑实值 $H$ 使 $Y=X_H$，则定义 2.2 要求 $dH=\iota_{\partial_r}(d\theta\wedge dr)=-d\theta$。固定 $r_0\in\mathbb R$，令 $f(a)=H([a],r_0)$，其中 $[a]$ 是 $a$ 模 $2\pi$ 的角度。$f$ 必须是 $2\pi$ 周期函数，但 $dH=-d\theta$ 给出 $f'(a)=-1$，于是 $f(2\pi)-f(0)=-2\pi$，与周期性矛盾。因此不存在这样的全局 $H$。在选定一支角坐标的开集上，$H=-\theta$ 就满足方程。命题 2.5 给出的是从哈密顿向量场到保辛流的推论，并不保证反过来能找到一个全局函数。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 由定义 3.1 的坐标公式，
$$
\{q,H\}=\frac{\partial H}{\partial p}=e^qp,\qquad
\{p,H\}=-\frac{\partial H}{\partial q}=-\tfrac12e^qp^2.
$$
对 $F_a$ 求偏导得 $\partial_q F_a=ae^{aq}p$、$\partial_p F_a=e^{aq}$，所以
$$
\{F_a,H\}
=ae^{aq}p\cdot e^qp-e^{aq}\cdot\tfrac12e^qp^2
=(a-\tfrac12)e^{(a+1)q}p^2.
$$
指数因子处处为正，而全平面上有 $p\ne0$ 的点。故由命题 3.2，$F_a$ 在全平面上守恒当且仅当 $a=\tfrac12$。若初始 $p=0$，两个速度分量都为零；常值轨线是解，由光滑向量场的解的唯一性，它就是该初值的轨线。因此在这些轨线上，每个 $F_a$ 都恒为零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 因为 $H,K$ 都不含 $q_2$，定义 3.1 的坐标公式给出
$$
\{p_2,H\}=-\partial_{q_2}H=0,\qquad
\{p_2,K\}=-\partial_{q_2}K=0.
$$
所以命题 3.2 说明 $p_2$ 是共同守恒量。但是
$$
\{H,K\}=(\partial_{q_1}H)(\partial_{p_1}K)=q_1p_1.
$$
其余项为零，因为 $H$ 不含 $p_1$，而 $H,K$ 都不含 $q_2$。取 $(q_1,p_1,q_2,p_2)=(1,1,0,0)$，由命题 3.2，$H$ 沿 $X_K$ 的初始导数为 $1$，所以 $H$ 不守恒。反向的括号 $\{K,H\}=-q_1p_1$ 也不恒为零，因此 $K$ 也不是 $X_H$ 的守恒量。

由 $F=p_2$ 得 $X_F=\partial_{q_2}$。它只改变 $q_2$，而 $H,K$ 都不依赖 $q_2$，所以它同时保存二者。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 在 $Q>0$ 上，$\psi$ 的逆映射是 $(Q,P)\mapsto(\sqrt Q,2\sqrt Q\,P)$，所以 $\psi$ 是光滑微分同胚。拉回目标辛形式得
$$
\begin{aligned}
\psi^*(\mathrm dQ\wedge\mathrm dP)
&=\mathrm d(q^2)\wedge\mathrm d\!\left(\frac{p}{2q}\right)\\
&=2q\,\mathrm dq\wedge
\left(\frac{1}{2q}\,\mathrm dp-\frac{p}{2q^2}\,\mathrm dq\right)
=\mathrm dq\wedge\mathrm dp.
\end{aligned}
$$
因此它保辛。目标坐标满足 $\{Q,P\}=1$，命题 3.4 给出
$$
\left\{q^2,\frac{p}{2q}\right\}=\{Q,P\}\circ\psi=1.
$$
对 $\widetilde\psi$，左边改成 $\{q^2,p\}=2q$，而右边仍为 $1$，所以等式不在整个源开域上成立。相应地，$\widetilde\psi$ 拉回目标辛形式得到 $2q\,\mathrm dq\wedge\mathrm dp$，并不保辛。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** $F,H$ 都不含位置坐标，所以 $\{F,H\}=0$。又因 $H$ 只含动量，计算 $\{G,H\}$ 时只用到 $\partial_{q_1}G=p_2$ 和 $\partial_{q_2}G=-p_1$，从而
$$
\{G,H\}=p_2p_1-p_1p_2=0.
$$
由命题 3.2，$F,G$ 都沿 $X_H$ 守恒。再用定义 3.1 的坐标公式，
$$
\{F,G\}=-\partial_{q_1}G=-p_2.
$$
命题 3.5 的 Jacobi 恒等式给出
$$
\{\{F,G\},H\}=\{\{F,H\},G\}+\{F,\{G,H\}\}=0,
$$
所以这个括号也守恒。

取两个初值 $q_1=q_2=0$、$p_1=1$，分别令 $p_2=1$ 和 $p_2=-1$。两点都有 $H=1$、$F=1$、$G=0$，但 $\{F,G\}$ 分别为 $-1$ 和 $1$。这里 $H$ 和 $F$ 确定了 $p_2^2$，却没有确定 $p_2$ 的符号；两个初值的 $G$ 也没有区分这个符号。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 由定义 3.1 的坐标公式，
$$
\begin{aligned}
\{A,H_\lambda\}
&=1\cdot p_1-p_1(1+\lambda p_2)
=-\lambda p_1p_2,\\
\{B,H_\lambda\}
&=-p_2\partial_{q_2}H_\lambda=0.
\end{aligned}
$$
由命题 3.2，两式就是 $A,B$ 的沿流导数，右边取轨线当前点的值。$B$ 对每个 $\lambda$ 都是全空间上的守恒量；$A$ 在全空间上守恒当且仅当 $\lambda=0$。

现在固定 $\lambda\ne0$。Hamilton 方程给出
$$
\dot p_2=0,\qquad \dot p_1=-(1+\lambda p_2).
$$
若 $p_2(0)=0$，则 $p_2$ 始终为零，$A$ 的导数沿整条轨线为零。若 $p_2(0)\ne0$，这个动量一直等于非零初值，此时 $A$ 的导数沿整条轨线为零当且仅当 $p_1$ 始终为零。由上面的方程，这恰好要求 $p_1(0)=0$ 且 $1+\lambda p_2(0)=0$。

因此，所求初值正好是 $p_2(0)=0$ 的所有初值，以及满足 $p_1(0)=0,\ p_2(0)=-1/\lambda$ 的所有初值。两种情形都不限制初始位置。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 此时 $\sqrt{m\nu}=2$，所以初始点在缩放坐标中是 $(Q,P)=(-2,2)$。由式 (4.3)，
$$
I=\frac{(-2)^2+2^2}{2}=4.
$$
按定义 4.3 归一化 $(Q,-P)$，初始圆值角为 $(-1/\sqrt 2,-1/\sqrt 2)$，即 $[5\pi/4]$。由定义 4.2 及式 (4.3) 前的面积计算，椭圆所围面积为 $2\pi I=8\pi$。

右端 $p=0,\ q>0$ 对应 $(u,v)=(1,0)$，即角 $[0]$。由命题 4.5，初始角的实数代表 $5\pi/4$ 以速率 $2$ 增加，第一次到达 $[0]$ 是代表达到 $2\pi$ 时。因此所求正时间为 $(2\pi-5\pi/4)/2=3\pi/8$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 记 $(u,v)=\Theta(q,p)$。在 $D$ 上，$1+u=(r+Q)/r>0$。令 $a=v/(1+u)=-P/(r+Q)$，则 $s=2\arctan a$。由 $u^2+v^2=1$ 得
$$
1+a^2=\frac{2}{1+u},\qquad 1-a^2=\frac{2u}{1+u}.
$$
所以倍角公式给出
$$
\cos s=\frac{1-a^2}{1+a^2}=u,\qquad
\sin s=\frac{2a}{1+a^2}=v.
$$
这个 $s$ 光滑且取值在 $(-\pi,\pi)$。反过来，对任意 $I>0$ 和 $-\pi<s<\pi$，命题 4.4 的 $\Phi(I,(\cos s,\sin s))$ 给出一个状态，它满足 $r+Q=r(1+\cos s)>0$。由 $\Phi$ 的逆映射公式和 $(-\pi,\pi)$ 内实数代表的唯一性，这正是 $(I,s)$ 的光滑逆。在这段角弧上，定义 4.3 给出 $\eta=ds$，故命题 4.4 的辛形式等式在 $D$ 上写成 $\omega|_D=ds\wedge dI$。

取切口上任一点 $Q=Q_0<0$、$P=0$，固定 $Q_0$，从 $P\ne 0$ 的两侧靠近。由 $(r+Q_0)(r-Q_0)=P^2$，
$$
\frac{-P}{r+Q_0}=-\frac{r-Q_0}{P}.
$$
分子中的 $r-Q_0$ 趋于 $-2Q_0>0$。因此 $P\to0^+$ 时 $s\to-\pi$，$P\to0^-$ 时 $s\to\pi$。两侧的实数极限不相等，所以 $s$ 在切口上任一点都不能连续延伸。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 代入 $u=Q/r$ 和 $v=-P/r$，含 $dr$ 的项抵消，得到
$$
\beta=\frac{P\,dQ-Q\,dP}{Q^2+P^2}.
$$
这是第 1 章练习 1.4 中 $\gamma$ 在 $(Q,P)$ 平面上的相反数。该题对逆时针单位圆积分得 $2\pi$；按半径作常数缩放不改变这个角一形式的积分，再反向一次，便得到这里沿顺时针正能级的 $\oint_{\Gamma_E}\beta=2\pi$。该题也已证明角一形式闭，所以 $d\beta=0$。

由命题 4.4，$\omega=\beta\wedge dI$。因此
$$
d\lambda=g'(I)dI\wedge\beta=-g'(I)\omega.
$$
故所求恰是 $g(I)=c-I$，其中 $c$ 为任意实常数。在 $I=I_0$ 的正能级上，$\oint\lambda=2\pi(c-I_0)$。给 $\lambda$ 加全局光滑函数的微分不会改变闭曲线积分；没有同一个 $c$ 能让每个 $I_0>0$ 都得到零。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 对任意给定的 $f,\psi$，这个映射都是微分同胚：由 $J$ 算出 $I=f^{-1}(J)$，再从新角减去 $\psi(f^{-1}(J))$ 即得旧角。这一减法不依赖角的实数代表。

按定义 4.3，在局部用实数代表写微分，新角的一形式拉回为 $ds+\psi'(I)dI$，而 $dJ$ 拉回为 $f'(I)dI$。因此目标辛形式的拉回为
$$
(ds+\psi'(I)dI)\wedge f'(I)dI=f'(I)\,ds\wedge dI.
$$
按命题 4.4，旧辛形式在同一局部写作 $ds\wedge dI$，且处处非零。保辛当且仅当 $f'(I)=1$ 对所有 $I>0$ 成立，即 $f(I)=I+c$。若 $c<0$，充分小的 $I>0$ 会给出负的 $J$；若 $c>0$，则不能取到 $0<J\le c$。所以必须 $c=0$。反过来，$f(I)=I$ 时上面的楔积等式对任意光滑 $\psi$ 都成立。答案是 $f$ 为恒等映射，$\psi$ 任意光滑。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由命题 4.4，在圆柱的局部角坐标中，辛形式为 $ds\wedge dI$。按本章的符号约定，哈密顿方程由
$$
\dot s\,dI-\dot I\,ds=dK=2(I-I_*)\,dI
$$
给出。因此 $\dot I=0$，在 $I=I_0$ 上角速率为 $2(I_0-I_*)$。若 $I_0=I_*$，向量场在整条圆上为零，每个状态都静止，没有最小正返回时间。

若 $I_0\ne I_*$，圆值角为 $[s_0+2(I_0-I_*)t]$；把它写成余弦、正弦两个分量，可直接验证它给出所有实时间的转动。由 $Q=\sqrt{2I_0}\cos s$、$P=-\sqrt{2I_0}\sin s$，当 $I_0>I_*$ 时转向为顺时针，当 $0<I_0<I_*$ 时为逆时针。回到同一状态要求角的增量是 $2\pi$ 的整数倍，故最小正周期为
$$
T_K=\frac{2\pi}{2|I_0-I_*|}=\frac{\pi}{|I_0-I_*|}.
$$

当 $0<k<I_*^2$ 时，方程 $K=k$ 给出两个不同的正作用量 $I_0=I_*+\sqrt{k}$ 与 $I_0=I_*-\sqrt{k}$。两条圆上角速率都不为零，且各自的运动绕完整圆，所以它们是两条周期轨道。两者转向相反，最小正周期却同为 $\pi/\sqrt{k}$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 因为 $f'(q)=-1/q^2$，命题 5.5 给出
$$
\widehat f(q,p)=\left(\frac1q,-q^2p\right).
$$
由 $Q=1/q$ 解得 $q=1/Q$，再由 $P=-q^2p$ 解得 $p=-Q^2P$，故逆映射为 $(Q,P)\mapsto(1/Q,-Q^2P)$。代入目标一形式，
$$
\widehat f^*(P\,dQ)=(-q^2p)\,d(1/q)=(-q^2p)(-q^{-2}\,dq)=p\,dq.
$$
负号不能省去：正是两个负因子相乘才恢复了原读数。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 任取 $(q,p)\in T^*M$，记 $\widehat f(q,p)=(Q,P)$、$\widehat g(Q,P)=(r,R)$。由定义 5.3，$Q=f(q)$，$r=g(Q)$，并且 $P\circ D_qf=p$、$R\circ D_Qg=P$。链式法则给出
$$
R\circ D_q(g\circ f)
=R\circ D_Qg\circ D_qf
=P\circ D_qf=p.
$$
因为 $D_q(g\circ f)$ 可逆，满足此式的 $R$ 唯一。这就是 $\widehat{g\circ f}$ 在 $(q,p)$ 处给出的协向量，底点也相同，故两个映射相等。

在给定的计算里，$f^{-1}(X,Y)=(X,Y-X^2)$，而 $g^{-1}=g$，两者确为微分同胚。设 $f$ 提升后的协向量分量为 $(P_X,P_Y)$。把它沿 $f$ 拉回，比较 $dx,dy$ 的系数：
$$
P_X\,dx+P_Y(dy+2x\,dx)=p_x\,dx+p_y\,dy.
$$
因此 $P_Y=p_y$、$P_X=p_x-2xp_y$。交换两个坐标的微分也交换两个速度分量，所以 $\widehat g$ 交换协向量的两个分量。由已证的复合公式，
$$
\widehat{g\circ f}(x,y,p_x,p_y)
=(y+x^2,x,p_y,p_x-2xp_y).
$$

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 取 $\beta=(f^{-1})^*\alpha$。若 $Q=f(q)$，则
$$
\beta_Q=\alpha_q\circ D_Q(f^{-1}),
$$
所以定义 5.3 给出 $\widehat f(q,\alpha_q)=(Q,\beta_Q)$。因为每个 $Q\in N$ 都是唯一一个 $q$ 的像，这些点恰好组成 $\beta$ 的整个图像。

由外微分与光滑拉回的交换公式，$d\beta=(f^{-1})^*(d\alpha)$；又因为 $f^*\beta=\alpha$，也有 $d\alpha=f^*(d\beta)$。因此 $d\alpha=0$ 当且仅当 $d\beta=0$。第 5.4 节回顾的图像判据适用于这两个光滑一形式：在各自带有典范辛形式的余切丛中，图像是半维嵌入子流形，辛形式沿图像的参数化拉回后分别为 $-d\alpha$ 和 $-d\beta$。所以两个图像同时满足或同时不满足 Lagrange 条件。若 $\alpha=du$，则 $\beta=(f^{-1})^*(du)=d(u\circ f^{-1})$，一个原函数是 $u\circ f^{-1}$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 固定 $z=(q,p)$，由投影等式可写 $F(z)=(f(q),P)$。任取 $v\in T_qM$。在命题 5.2 使用的余切坐标中，$\pi_M$ 就是舍去纤维坐标的投影，因此 $D_z\pi_M$ 满射。可取 $V\in T_z(T^*M)$ 满足 $D_z\pi_M\,V=v$。对投影等式取微分，有
$$
D_{F(z)}\pi_N\,D_zF\,V=D_qf\,v.
$$
再用 $F^*\theta_N=\theta_M$ 和定义 5.1，得到
$$
p(v)=(\theta_M)_z(V)=(\theta_N)_{F(z)}(D_zF\,V)=P(D_qf\,v).
$$
这对每个 $v$ 成立，故 $P\circ D_qf=p$。由定义 5.3 中配对条件的唯一性，$F(z)=\widehat f(z)$；$z$ 是任意的，故 $F=\widehat f$。

只要求保持辛形式时，可以取 $F(q,p)=(2q,p/2+1)$。它满足投影等式，且
$$
F^*(dQ\wedge dP)=2\,dq\wedge \frac12\,dp=dq\wedge dp.
$$
但是命题 5.5 给出的实际提升是 $(q,p)\mapsto(2q,p/2)$。例如在 $p=0$ 处，两者的目标协向量就不同。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 记 $F=\widehat f$，$w=F(z)$。命题 5.4 给出 $F$ 是微分同胚且 $F^*\omega_N=\omega_M$。任取 $W\in T_w(T^*N)$，令 $V=D_w(F^{-1})W$，则 $D_zF\,V=W$。利用本章的哈密顿符号约定和 $K=H\circ F^{-1}$，得到
$$
\begin{aligned}
(\omega_N)_w(D_zF\,X_H(z),W)
&=(\omega_M)_z(X_H(z),V)\\
&=dH_z(V)=dK_w(W)\\
&=(\omega_N)_w(X_K(w),W).
\end{aligned}
$$
对所有 $W$ 都成立。由命题 5.2 中 $\omega_N$ 的非退化性，$D_zF\,X_H(z)=X_K(w)$。

若 $z(t)$ 在某个时间区间上满足 $\dot z(t)=X_H(z(t))$，则 $w(t)=F(z(t))$ 由链式法则满足
$$
\dot w(t)=D_{z(t)}F\,\dot z(t)=X_K(w(t)).
$$
时间变量没有改变，也不需要假定向量场完备。若 $z(t)$ 对所有实数 $t$ 有定义，则对任意 $T>0$，由 $F$ 的单射性，$w(t+T)=w(t)$ 对所有 $t$ 成立，当且仅当 $z(t+T)=z(t)$ 对所有 $t$ 成立。这就证明了正周期集合相同，包括常值曲线的情形。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 写坐标点为 $x=(q,p)$，向量为 $v=(v_q,v_p)$。在 $tx=(tq,tp)$，系数是 $t^2q^2$，而 $\bigl(dq\wedge dp\bigr)(x,v)=qv_p-pv_q$。因此
$$
\alpha_x(v)=\int_0^1 t^3 q^2(qv_p-pv_q)\,dt,\qquad
\alpha=\tfrac14q^2(q\,dp-p\,dq).
$$
直接求外微分：
$$
d\alpha
  =\tfrac34q^2\,dq\wedge dp-\tfrac14\,d(q^2p)\wedge dq
  =\tfrac34q^2\,dq\wedge dp+\tfrac14q^2\,dq\wedge dp
  =q^2\,dq\wedge dp .
$$
中间的一项用的是 $dq\wedge dq=0$ 和 $dp\wedge dq=-dq\wedge dp$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 取 $Q^1=q^1,Q^2=q^2,P_1=p_1,P_2=p_2-(q^1)^2$，则
$$
dQ^1\wedge dP_1+dQ^2\wedge dP_2
=dq^1\wedge dp_1+dq^2\wedge dp_2
     -2q^1dq^2\wedge dq^1=\omega .
$$
逆变换是 $q^i=Q^i,p_1=P_1,p_2=P_2+(Q^1)^2$，与原变换同为全局光滑多项式映射，故这些是全局坐标。也由此直接验证原来的二形式闭且非退化。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 由标准辛形式公式，$\omega_0=-d(p_1dq^1+p_2dq^2)$，故 $\omega_0$ 与 $\omega_1$ 都正合。将一个非退化双线性形式乘以 $-1$ 仍非退化，故两者都辛。四维中辛定向由 $\omega^2/2$ 给出（标准辛基中是两对辛坐标体积元的乘积）；$\omega_1^2=\omega_0^2$，故同向。然而 $(1-t)\omega_0+t\omega_1=(1-2t)\omega_0$ 在 $t=1/2$ 为零，不能用于定理 6.5。取线性同构 $F(q^1,q^2,p_1,p_2)=(q^1,q^2,-p_1,-p_2)$，则 $F^*\omega_0=-\omega_0$，所以 $F^*\omega_1=\omega_0$。直线路径失效并不意味着两个端点之间没有全局保辛变换。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 因 $1+t a\cos q\ge1-|a|>0$，整条路径均辛。取 $\alpha_t=a\sin q\,dp$，则 $d\alpha_t=\partial_t\omega_t$。若 $Y_t=A_t\partial_q+B_t\partial_p$，收缩方程为
$$
(1+ta\cos q)(A_t\,dp-B_t\,dq)=-a\sin q\,dp.
$$
故 $B_t=0$ 且 $A_t=-a\sin q/(1+ta\cos q)$。从初态 $(q_0,p_0)$ 出发，$p_t=p_0$，同时
$$
\frac{d}{dt}(q_t+ta\sin q_t)
=(1+ta\cos q_t)\dot q_t+a\sin q_t=0 .
$$
所以新角满足 $q_t+ta\sin q_t=q_0$，在实数上可对任意实代表求解。左边关于 $q_t$ 严格递增、两端趋于无穷并与 $2\pi$ 平移相容，因而给出唯一角度及光滑逆。固定 $t$ 对方程微分，得 $(1+ta\cos q_t)dq_t=dq_0$，因此
$$
\Phi_t^*\omega_t=(1+ta\cos q_t)dq_t\wedge dp_0=dq_0\wedge dp_0 .
$$

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 令 $\omega_0=dq\wedge dp$，用它定向环面。如果有微分同胚 $F$ 满足 $F^*(2\omega_0)=\omega_0$，由于两形式对所选定向均为正，$F$ 必保定向。故积分换元给出
$$
\int_{T^2}\omega_0=\int_{T^2}F^*(2\omega_0)
             =2\int_{T^2}\omega_0,
$$
而 $\int_{T^2}\omega_0=(2\pi)^2>0$，矛盾。若拉回方向相反，可对逆映射使用同样论证。Darboux 定理是局部结论，不要求把整个环面一次放进同一坐标区，也不改变这种全局积分障碍。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** $z=q+ip$ 的速度为 $ikz=-kp+ikq$，故生成场 $Y=-kp\,\partial_q+kq\,\partial_p$。于是
$$
\iota_Y(dq\wedge dp)=-kp\,dp-kq\,dq
   =d\left(-\tfrac{k}{2}(q^2+p^2)\right).
$$
所以在原点为零的动量函数为 $H=-k|z|^2/2$。若 $k=0$，作用恒等，所有点固定，$H=0$。若 $k\ne0$，只有原点被整个圆群固定；对任意非零 $z$，稳定子为满足 $kt\in2\pi\mathbb Z$ 的角类，共 $|k|$ 个。因而这一作用在非零集合上自由当且仅当 $|k|=1$；$|k|>1$ 时没有非零的全群固定点，却也不是自由作用。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 平移保持两角的微分，故保持 $dq\wedge dp$。生成场是 $\partial_q$，收缩得 $dp$。虽然后者是全局闭一形式，却不是全局正合一形式：取闭曲线 $\gamma(s)=(q_0,[s])$，$0\le s\le2\pi$，其中 $q_0$ 固定。拉回 $dp$ 得 $ds$，积分为 $2\pi$。任何形如 $dH$ 的一形式在闭曲线上的积分均为端点函数值之差 $0$，所以不存在全局 $H$ 满足式 (7.1)。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 第一复平面的速度是例题 7.2 的 $\bigl(p_1,-q^1\bigr)$，第二复平面速度为 $\bigl(2p_2,-2q^2\bigr)$。用相同的收缩计算，得到
$$
H=\tfrac12\bigl(|z_1|^2+2|z_2|^2\bigr).
$$
它的微分仅在 $z_1=z_2=0$ 时为零，所以每个正 $c$ 都是正则值。若 $z_1\ne0$，固定该点要求 $e^{-it}=1$，作用自由。若 $z_1=0$ 且 $H=c>0$，则 $z_2\ne0$，固定点条件仅为 $e^{-2it}=1$，稳定子是 $\{[0],[\pi]\}$。因此这条正则水平集上恰在 $z_1=0$ 的点不自由，尽管没有一点被整个圆群固定。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 生成向量场为 $\partial_q$，与 $\operatorname{pr}_N^*\omega_N$ 收缩为零，并有 $\iota_{\partial_q}(dq\wedge dp)=dp$，故取 $H=p$。每个实数都是正则值，且水平集 $P=\{(q,c,n):q\in S^1,\ n\in N\}$ 上的平移圆作用自由。投影 $(q,c,n)\mapsto n$ 将商识别为 $N$；在任意固定 $q$ 的切片中，这个识别与商图的光滑结构相容。在水平集上 $dp$ 的拉回为零，因此 $i^*(dq\wedge dp+\operatorname{pr}_N^*\omega_N)$ 恰为从 $N$ 拉回的 $\omega_N$。由式 (7.2) 的唯一性，约化形式就是 $\omega_N$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 在第二张图用截面 $\sqrt{2c/(1+|v|^2)}(v,1)$。和例题 7.5 一样，只是贡献二形式的复坐标换成第一个，因此本图中的形式是 $2c(1+|v|^2)^{-2}\,du\wedge ds$。在重叠处 $v=1/w$ 是全纯映射，实 Jacobian 的行列式为 $|-1/w^2|^2=|w|^{-4}$；这是由 Cauchy–Riemann 方程给出的行列式公式，也可对 $v=(x-iy)/(x^2+y^2)$ 直接求导。所以拉回本图的二形式，得到
$$
\frac{2c\,|w|^{-4}}{(1+|w|^{-2})^2}\,dx\wedge dy
 =\frac{2c}{(1+|w|^2)^2}\,dx\wedge dy ,
$$
与第一张图一致。

第一张图覆盖 $\mathbb{CP}^1$ 除一个点之外的全部。该点在第二张图的坐标中零面积，且辛形式系数光滑，故积分可在整张 $w$ 平面上计算。用极坐标、取 $\omega_c$ 给出的正定向，
$$
\int_{\mathbb{CP}^1}\omega_c
 =\int_0^{2\pi}\int_0^\infty\frac{2c\,r}{(1+r^2)^2}\,dr\,d\theta
 =2\pi c .
$$

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 记 $\mathbb J=\begin{pmatrix}0&I\\-I&0\end{pmatrix}$ 及 $M=\begin{pmatrix}A&B\\C&D\end{pmatrix}$。由 $M^{\mathsf T}\mathbb J M=\mathbb J$，也有 $M\mathbb J M^{\mathsf T}=\mathbb J$（利用可逆性、$\mathbb J^{-1}=-\mathbb J$）。分别读出
$$
B^{\mathsf T}D=D^{\mathsf T}B,\quad
AB^{\mathsf T}=BA^{\mathsf T},\quad D^{\mathsf T}A-B^{\mathsf T}C=I .
$$
前两式说明 $DB^{-1}$ 与 $B^{-1}A$ 对称；第三式配合第一式给 $C-DB^{-1}A=-B^{-\mathsf T}$。解出 $p=B^{-1}(Q-Aq)$，代入 $P$，得 $P=-B^{-\mathsf T}q+DB^{-1}Q$。因此可取
$$
S(q,Q)=\tfrac12q^{\mathsf T}B^{-1}Aq-q^{\mathsf T}B^{-1}Q
            +\tfrac12Q^{\mathsf T}DB^{-1}Q .
$$
对称性使两个梯度正好是 $-p$ 和 $P$；混合矩阵为 $-B^{-1}$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 由于 $Q=q$，保持 $q$ 变化不动而改变 $p$ 时，$(q,Q)$ 不变，故它不是图像坐标。因为 $P=p+\nabla U(q)$，$p=P-\nabla U(q)$，可取 $T(q,P)=q\cdot P-U(q)$，其梯度给出 $(p,Q)$。全局逆为 $(Q,P)\mapsto(Q,P-\nabla U(Q))$。直接拉回典范一形式，
$$
\Phi^*(P\cdot dQ)=(p+\nabla U(q))\cdot dq=p\cdot dq+dU,
$$
取负外微分得到辛形式不变。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 令 $c=\cos t,\ s=\sin t$。当 $c\ne0$，从 $P=-sq+cp$ 解出 $p=P/c+sq/c$；代入 $Q=cq+sp$ 得 $Q=q/c+sP/c$。因此
$$
T(q,P)=qP/c+\frac{s}{2c}(q^2+P^2)
$$
满足式 (8.3)，混合导数为 $1/c\ne0$，可先由 $p=\partial_qT$ 唯一解 $P$。当 $t=\pi/2$ 时 $P=-q$，这组选取失效，但 $\partial_p Q=1$，可取 $S(q,Q)=-qQ$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 驻值和为 $\bigl(|Q-q|^2-|r-Q|^2\bigr)/(2a)$。其 $Q$ 梯度为 $(r-q)/a$，与 $Q$ 无关。若 $r\ne q$，无驻值点；若 $r=q$，每个 $Q$ 都是驻值点。后者恰表示复合要求输出位置等于输入位置，却不指定输入动量：给定 $Q$ 后输入动量 $p=(Q-q)/a$，同时输出动量 $\pi=(r-Q)/(-a)=p$。故原复合是恒等变换，只是 $(q,r)$ 不能作为它的图像坐标。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 全部变换直接写成 $Q=q+ap$、$P=p+\nabla U(Q)$。从 $q,Q$ 唯一还原 $p=(Q-q)/a$，因此
$$
S(q,Q)=\frac{|Q-q|^2}{2a}+U(Q)
$$
满足 $-\partial_q S=(Q-q)/a$、$\partial_Q S=(Q-q)/a+\nabla U(Q)$，没有额外分支。反过来给输出 $(Q,P)$，先取 $p=P-\nabla U(Q)$，再取 $q=Q-ap$，也总有唯一解。混合矩阵为 $-I/a$，与定理 8.2 的局部可逆条件一致。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 由标准公式 $\omega((u,0),(A\eta,\eta))=\eta(u)$，初选 $v_\eta=(A\eta,\eta)$ 就对应引理 9.1 的 $v_\eta$。其斜配对是
$$
B(\eta,\zeta)=\zeta^{\mathsf T}A\eta-\eta^{\mathsf T}A\zeta
=\zeta^{\mathsf T}(A-A^{\mathsf T})\eta .
$$
引理的切向修正为 $(-\tfrac12(A-A^{\mathsf T})\eta,0)$，故新补空间为 $\{(\tfrac12(A+A^{\mathsf T})\eta,\eta)\}$。原补空间已是 Lagrange 当且仅当 $B$ 恒为零，即 $A=A^{\mathsf T}$。所有这些补空间因第二坐标保留 $\eta$ 都与 $L$ 横截。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** $\rho_s(\vartheta,p)=(\vartheta,sp)$，$\partial_s\rho_s=p\partial_p$，而 $d\vartheta(D\rho_s\,\xi)=d\vartheta(\xi)$。将第一个槽的竖直向量代入 $d\vartheta\wedge dp$，得到
$$
\beta=-\left(\int_0^1 f(\vartheta,sp)p\,ds\right)d\vartheta
     =-\left(\int_0^p f(\vartheta,u)\,du\right)d\vartheta .
$$
第二式对负 $p$ 也成立，积分带符号。取外微分，$\vartheta$ 导数部分因 $d\vartheta\wedge d\vartheta=0$ 消失，剩下 $-f\,dp\wedge d\vartheta=\Delta$。由于 $f(\vartheta,0)=0$，积分内的 $f(\vartheta,u)$ 在零附近为 $O(|u|)$，故积分系数为 $O(p^2)$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 由 $x=r\cos\vartheta,y=r\sin\vartheta$，$dx\wedge dy=r\,dr\wedge d\vartheta$。要使它等于 $d\vartheta\wedge dp$，必须令 $p'(r)=-r$，以 $p(1)=0$ 确定 $p=(1-r^2)/2$。若取 $0<\varepsilon<1/2$，则
$$
(\vartheta,p)\longmapsto
 \bigl(\sqrt{1-2p}\cos\vartheta,\sqrt{1-2p}\sin\vartheta\bigr)
 \quad (|p|<\varepsilon)
$$
是到相应圆环的微分同胚，拉回辛形式为 $d\vartheta\wedge dp$。$p=a$ 对应半径 $\sqrt{1-2a}$，所以正 $a$ 对应更小的圆。这也用面积方向独立核对了符号。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 两图像的同一个点必须有相同底点 $x$，并满足 $df_x=dg_x$，即 $d(f-g)_x=0$。在 $x$ 附近取同一组余切坐标，图像切空间分别为 $\{(u,D^2 f(x)u)\}$ 与 $\{(u,D^2g(x)u)\}$。两个半维子空间横截等价于交为零；对应条件是 $(D^2 f(x)-D^2g(x))u=0$ 只允许 $u=0$。在临界点坐标转换的二阶修正乘在 $d(f-g)_x$ 上，因而消失，故这正是坐标无关 Hessian 的非退化性。对 $\cos\vartheta$，导数 $-\sin\vartheta$ 在 $0,\pi$ 消失，二阶导数分别为 $-1,+1$，所以交点为 $(0,0),(\pi,0)$，均横截。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 两个角一形式都是闭的，$df$ 正合也闭，故 $t\alpha$ 闭，式 (9.4) 说明图像都为 Lagrange。在分别只绕一个角一圈的两条闭曲线上，$\alpha$ 的周期分别为 $2\pi a_1,2\pi a_2$，因为 $df$ 的积分为零。正合迫使两周期都零；反过来若 $a_1=a_2=0$，则 $\alpha=df$。由命题 9.4，给定路径可由哈密顿流实现当且仅当这两个常数都为零。可行情形取 $H=-f\circ\operatorname{pr}_L$；若要求辛邻域内的紧支流，则采用等于 $1$ 于全部图像附近的截断。无论是否截断，沿图像速度都是 $(0,df)$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 外向单位法向是 $x/r$，故标准面积二形式在 $(u,w)$ 上取 $(x/r)\cdot(u\times w)$。式 (10.9) 比它多乘 $1/r$，而半径 $r$ 的面积为 $4\pi r^2$，所以辛面积为 $4\pi r$。$x_2$ 生成绕正 $e_2$ 方向的转动，其速度为 $e_2\times x=(x_3,0,-x_1)$。沿它读第一坐标的瞬时变化率是 $x_3$，故 $\{x_1,x_2\}=x_3$。定理 10.1 又给 $\{x_1,x_2\}=\mu^{e_1\times e_2}=\mu^{e_3}=x_3$，两个方向约定相同。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 方向 $(a,b)$ 的生成场是 $a\partial_q+b\partial_p$，同 $dq\wedge dp$ 收缩得 $a\,dp-b\,dq$，故可取读数 $ap-bq$。另一方向 $(u,w)$ 读 $up-wq$。标准坐标括号给
$$
\{ap-bq,\,up-wq\}=(-b)u-a(-w)=aw-bu .
$$
平移的李代数括号为零，所以这也是缺口 $c((a,b),(u,w))$。取 $(a,b)=(1,0)$ 和 $(u,w)=(0,1)$ 得非零缺口 $1$。加任意常量读数不改 Poisson 括号，也因李代数交换而无 $\lambda([\xi,\eta])$ 可消去；定理 10.1 因此排除了任何等变动量映射。普通动量映射仍然存在。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 底点的生成速度为 $\xi\times q$。由余切提升公式，$\mu(q,p)(\xi)=p\cdot(\xi\times q)=\xi\cdot(q\times p)$，故 $\mu=q\times p$。旋转保持叉积，且 $(q,p)$ 在欧氏识别后均按同一旋转变换，所以这份动量等变。直接算，
$$
\begin{aligned}
\mu_1&=q_2p_3-q_3p_2,&
(\partial_q\mu_1,\partial_p\mu_1)&=((0,p_3,-p_2),(0,-q_3,q_2)),\\
\mu_2&=q_3p_1-q_1p_3,&
(\partial_q\mu_2,\partial_p\mu_2)&=((-p_3,0,p_1),(q_3,0,-q_1)).
\end{aligned}
$$
于是 $\partial_q\mu_1\cdot\partial_p\mu_2-\partial_p\mu_1\cdot\partial_q\mu_2=q_1p_2-q_2p_1=\mu_3$。用这种直接计算，也可避免在生成向量场的反同态约定上猜符号。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 两份动量满足同一个微分方程，所以各方向读数的差为常数；连通性使这些常数拼成全局同一份 $\lambda\in\mathfrak g^*$。若 $\mu$ 已等变，则 $(\mu+\lambda)(g\cdot p)=\operatorname{Ad}_g^*\mu(p)+\lambda$，而 $\operatorname{Ad}_g^*(\mu(p)+\lambda)=\operatorname{Ad}_g^*\mu(p)+\operatorname{Ad}_g^*\lambda$，故两式相等当且仅当 $\lambda$ 被每个余伴随元固定。对 $SO(3)$，旋转同时固定的向量只有零向量，所以选择唯一。紧环面是交换群，伴随与余伴随作用均为恒等，故可以加整个李代数对偶中的任意常量。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 对 $\rho(\exp(t\xi))$ 保辛求导，得 $\omega(A_\xi u,v)+\omega(u,A_\xi v)=0$。由辛形式反对称性，$\omega(A_\xi u,v)=-\omega(u,A_\xi v)=\omega(A_\xi v,u)$，所以
$$
d(\mu^\xi)_v(u)=\tfrac12\bigl(\omega(A_\xi u,v)+\omega(A_\xi v,u)\bigr)=\omega(A_\xi v,u).
$$
右边就是用生成向量 $A_\xi v$ 收缩 $\omega$，故满足动量方程。把 $v$ 换成 $\rho(g)v$ 后，利用 $\rho(g)$ 保辛，可在两槽同时把 $\rho(g)$ 提掉，第一槽留下 $\rho(g)^{-1}A_\xi\rho(g)=A_{\operatorname{Ad}_{g^{-1}}\xi}$（对共轭一参数子群求导）。因此 $\mu(\rho(g)v)(\xi)=\mu(v)(\operatorname{Ad}_{g^{-1}}\xi)$，即等变性。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 在层内有 $x_2=\lambda-x_1$，所以
$$
|x_1|=a,\qquad 2\lambda\cdot x_1=|\lambda|^2+a^2-b^2.
$$
严格三角不等式保证这个切平面式的截面为非零半径的圆（平面离原点的距离严格小于 $a$），所以层非空，且 $x_1,x_2$ 不平行。共同固定它们的旋转只有单位元，因此无穷小稳定方向为零，按定理 11.1 的秩判据，$d\mu$ 秩为 $3$。$G_\lambda$ 恰是绕有向轴 $\lambda$ 的旋转圆群，在这个截圆上自由、传递，故约化空间只有一个点，维数也是 $4-3-1=0$。一般 $SO(3)$ 元会把 $\lambda$ 转到另一个值，将构型带到另一个动量层，不能当成当前层内的等价。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 构型 $(e_1,e_1,-e_1,-e_1)$ 的四边之和为零，且绕 $e_1$ 的全部旋转固定它。无穷小固定方向恰是平行 $e_1$ 的一维空间，故 $d\mu$ 的秩为 $3-1=2$；也可直接看四个球切平面都是 $e_1^\perp$，求和的像恰是这张平面。另一构型 $(e_1,-e_1,e_2,-e_2)$ 也闭合，但同时固定 $e_1,e_2$ 的旋转只能是单位元，所以这一点自由、$d\mu$ 秩为 $3$。因此整个零层并非正则自由层，定理 11.1 不能当作对整个商已给出一张光滑辛曲面的结论；只看其中的好点不够。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 因 $dH(U)=\mu\cdot\sum_j u_j$，将 (10.9) 的收缩公式在各球分别应用，得到第 $j$ 个速度为 $\mu\times x_j$。于是 $\dot\mu=\sum_j\mu\times x_j=\mu\times\mu=0$。在非零层上，原运动把所有边同时绕固定的 $\lambda=\mu$ 转动；只要有不平行于 $\lambda$ 的边，就会实际转动。这样的旋转全属于 $G_\lambda$，故轨道在商上始终是同一个点。也可以从 $H_\lambda=|\lambda|^2/2$ 在约化空间恒定，直接得到其哈密顿向量场为零。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 四条长度总和为 $15$，不可能添正负号后和为零，故闭合构型不共线。存在性由对角线区间的交保证；两对范围分别为 $[|2-6|,2+6]=[4,8]$、$[|3-4|,3+4]=[1,7]$，所以共同为 $[4,7]$。至少两边不平行，稳定子平凡，动量微分满秩，因而约化是紧光滑曲面。开区间内两侧均非退化，标架和角的构造同例题 11.3；折叠速度为 $\partial_\theta$，形式为 $d\theta\wedge dL$。在 $L=4$ 时第一对反向共线，第二对不退化；在 $L=7$ 时第二对同向共线，第一对不退化。每个端点只给一个商点：已有一侧共线，给非退化一侧选定轴和朝向后便没有剩余折叠角。两个点不贡献积分，故总辛面积为 $2\pi(7-4)=6\pi$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 令 $\varphi(x_1,\ldots,x_k)=(cx_1,\ldots,cx_k)$。它是乘积球面的等变微分同胚，逆为乘 $1/c$，并把零层送到零层。商投影是浸没且有局部光滑截面，故由 $\pi'\circ\varphi=\bar\varphi\circ\pi$ 可得诱导映射 $\bar\varphi$ 光滑，逆也光滑。在每个球上，
$$
\omega'_{cx}(cu,cw)=\frac{(cx)\cdot((cu)\times(cw))}{(cr)^2}
=c\,\omega_x(u,w).
$$
因此乘积形式的拉回也乘 $c$。把 (11.1) 对两个约化分别写出再拉回，得到 $\pi^*(\bar\varphi^*\omega'_0)=\pi^*(c\omega_0)$，借局部截面消去 $\pi^*$，即 $\bar\varphi^*\omega'_0=c\omega_0$。所以在二维四边形空间里辛面积正好乘 $c$；从折叠坐标也可看出，角的周期没变，对角线长度区间却伸长了 $c$ 倍。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 柱面映射为 $F(t,s)=(s,p_0+ct)$，所以 $F^*dq=ds$、$F^*dp=c\,dt$，从而 $F^*\omega=c\,ds\wedge dt=-c\,dt\wedge ds$。按约定定向，积分为 $-c$。端点公式用 $\lambda=-p\,dq$，拉回差为 $-(p+c)dq+p\,dq=-c\,dq$，沿圆的周期同样是 $-c$。若将柱面参数的排列反转，读数符号会反过来，这正是需要先指定定向的原因。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 速度场为 $X_t=2\pi\cos(2\pi t)\,\partial_p$，收缩得 $\alpha_t=-2\pi\cos(2\pi t)dq$。只有 $t=1/4,3/4$ 时圆周期为零，此时场是零场、因而是哈密顿的。全路径的实通量等于该系数在 $[0,1]$ 的积分乘 $[dq]$，为零；但路径在其余时刻并不哈密顿。其终点为恒等，可用恒等的哈密顿同位到达。于是瞬时、路径积分和终点三个说法不同。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** $dK$ 的贡献是 $\phi_1^*dK-dK=d(K\circ\phi_1-K)$，所以其类为零。若改加闭一形式 $\eta$，贡献的类为 $[\phi_1^*\eta-\eta]$。因 $\phi_1$ 通过同位与恒等同伦，这一差的周期对每个回路都为零：用同伦柱面与 $d\eta=0$ 直接看出。故该类也是零。两种改法都不改 $\omega$ 与通量；前一种有写得出的全局原函数，后一种的原函数需要借助同伦或周期判据。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 式 (12.3) 立即给通量 $\operatorname{Flux}(f_t)+\operatorname{Flux}(g_t)-\operatorname{Flux}(f_t)-\operatorname{Flux}(g_t)=0$。单看这个总和不能推出瞬时正合；练习 12.2 就展示了时间抵消。不过本题可以进一步检验命题 12.3 的速度公式，在每一刻上，复合的收缩形式的类等于两个类之和（拉回闭形式的各映射都与恒等同伦），逆映射路径的类逐时变号。因此交换子路径的瞬时类逐时抵消为零。由第 12.1 节的光滑原函数选择，它事实上是一条哈密顿同位。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 拉回 $\omega$ 得 $dq\wedge(dp+t f'(q)dq)=dq\wedge dp$，故保辛。速度为 $f(q)\partial_p$，收缩是 $-f(q)dq$。记 $\bar f=\int_0^1 f(q)dq$，该形式的类为 $-\bar f[dq]$，因为 $-(f-\bar f)dq$ 有周期原函数。它与时间无关，故通量也是 $-\bar f[dq]$。若 $\bar f=0$，取 $H(q)=-\int_0^q f(s)ds$，它是光滑周期函数，生成这条路径。若 $\bar f\ne0$，端点公式的类非零，由推论 12.4，不存在另一条到该终点的哈密顿路径；这比只检验给定路径更强。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 速度收缩为 $(3/2)\,dp+(2/3)\,dq$，两系数分别就是相应坐标圆上的周期。一单位时间实通量为 $\tfrac23[dq]+\tfrac32[dp]$；模整格可写为 $\tfrac23[dq]+\tfrac12[dp]$，仍非零。由定理 13.3，该平移的终点不是哈密顿同位的终点。对应的终点位移是 $(1/2,1/3)$ 模格，而不是两个通量系数本身；二者由式 (13.1) 的收缩对应。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 末态位移之差为 $(1,-1)\in\mathbb Z^2$，因此两末态相同。第一条通量为 $\tfrac13[dp]$，第二条为 $\tfrac43[dp]+[dq]$；第二减第一为 $[dp]+[dq]$。逐时用第二条复合第一条的逆，就得到速度 $(1,-1)$ 的平移回路，这份整数类正是它的通量。故实读数不同，是因为连接同一终点的两条路径之间多了一条整圈回路。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 拉回 $dq\wedge dp$ 得 $(dq+t b'(p)dp)\wedge dp=dq\wedge dp$。生成场为 $b(p)\partial_q$，收缩是 $b(p)dp$，通量为 $\bar b[dp]$，其中 $\bar b=\int_0^1 b(p)dp$。若 $\bar b\in\mathbb Z\setminus\{0\}$，这条路径瞬时并不哈密顿；但取
$$
H(p)=\int_0^p(b(s)-\bar b)\,ds
$$
有光滑周期性，且生成 $(b(p)-\bar b)\partial_q$。其时间一映射与原剪切只差整数 $q$ 平移，故完全相同。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 直接拉回是
$$
(2\,ds+3\,dt)\wedge(4\,ds-5\,dt)=(-10-12)\,ds\wedge dt.
$$
源的单位环面积为一，故积分 $-22$。按周期计算，$Q_a=2,Q_b=3,P_a=4,P_b=-5$，行列式 $Q_aP_b-Q_bP_a=-22$，同样。此外符号是按源的正向 $ds\wedge dt$ 读出的有向面积，映射在这个例子中反转定向；若改求无符号面积，就不会读成这个积分。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 终点同态取值在阿贝尔群 $H^1_{\rm dR}/\Lambda$。所以交换子的读数是两项先相加再减回，等于零。由定理 13.3，交换子属于 $\operatorname{Ham}$。对于纯平移，式 (13.1) 表明零模格通量等价于位移向量的每个坐标都是整数；这样的平移在环面上就是恒等。这也表明标准环面的平移群与哈密顿群的交只有恒等。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 写 $q_i,p_i$ 为环面方向的余切坐标、$x_j,\xi_j$ 为欧氏方向的余切坐标。$\omega=\sum_i dq_i\wedge dp_i+\sum_j dx_j\wedge d\xi_j$，在 $p_i=0$ 上第一项拉回为零，第二项在 $(x,\xi)$ 方向非退化。故特征分布由 $\partial_{q_i}$ 张成，商映射正是删除 $q_i$，保留 $(x,\xi)$，其纤维为连通的 $\mathbb T^k$。所求约化空间为 $T^*\mathbb R^m$，约化二形式为 $\sum_j dx_j\wedge d\xi_j$。也可从 $\{p_i,p_j\}=0$ 先验确认余各向同性。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $TC_1$ 由两位置方向张成，在里面的向量互相辛配对为零；维数恰为一半，所以 $(TC_1)^\omega=TC_1$，是 Lagrange，亦余各向同性。约束括号为 $\{p_1,p_2\}=0$ 一致。第二个约束面切向由 $\partial_{q_2},\partial_{p_2}$ 张成，其辛正交由 $\partial_{q_1},\partial_{p_1}$ 张成，显然不包含于它；$C_2$ 自身的限制形式是辛的，不是余各向同性。对应约束括号 $\{q_1,p_1\}=1$，也直接违反命题 14.1。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 正则性给 $d\mu\ne0$ 及 $TC=\ker d\mu$，故 $(TC)^\omega$ 由 $X_\mu$ 张成。而 $d\mu(X_\mu)=\omega(X_\mu,X_\mu)=0$，所以该线含在 $TC$，即为特征分布。其积分叶恰是生成场的轨道。圆为紧群，自由作用又适当，故轨道空间成为光滑流形，商投影是满下沉且其纤维为连通的圆轨道。定理 14.2 因而给唯一约化二形式，判据为其拉回到 $C$ 等于 $i^*\omega$，并保证它非退化与闭。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 令 $u=bx+ay$ 模一，定义 $q(x,y,z)=(u,z)$。因 $a,b$ 互质，可选整数 $c,d$ 使 $bd-ac=1$；于是 $(x,y)\mapsto(bx+ay,cx+dy)$ 是二维环面的整矩阵换坐标。$q$ 的纤维就是固定新第一坐标和 $z$ 后的整条圆，连通；$dq$ 的核正是 $\alpha\partial_x-\partial_y$ 所张成的线，所以纤维是特征叶。限制形式 $(dx+(a/b)dy)\wedge dz$ 等于 $q^*((1/b)du\wedge dz)$，故后者即约化辛形式。虽然两边坐标周期都为一，形式的 $1/b$ 归一化不能丢。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 对 $v\in K$，$dH(v)=dh(dq(v))=0$，故 $\omega(X_H,v)=0$。由 $K=(TC)^\omega$ 以及非退化线性配对的双正交等于原子空间，得 $X_H\in TC$。任取 $w\in TC$，有
$$
\omega_B(dq(X_H),dq(w))=\eta(X_H,w)=dH(w)=dh(dq(w)).
$$
因 $dq$ 满射，约化形式非退化，得到 $dq(X_H)=X_h$，所以环境场确能投影且投影只依赖商点。当 $h$ 恒为零，$X_h=0$，环境场沿 $C$ 只可能在特征方向移动，商上看不到它。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 核 $K$ 是环面因子的平凡切丛，选其标准基 $\partial_{\vartheta_i}$ 和纤维对偶坐标 $p_i$。于是 $K^*\cong Q\times T^*\mathbb T^k$，且 $\theta=\sum_i p_i\,d\vartheta_i$。式 (15.1) 成为 $\omega_Q+\sum_i d\vartheta_i\wedge dp_i$。两部分分别在两个因子上非退化，且无交叉项；所以它在整个直积上都辛。这是特征叶层及补丛都作产品时的例子，通常的邻域定理只保证零截面附近。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 零截面切向量写作 $(v,0)$。式 (15.2) 中，与所有这种向量配对为零的条件是 $\eta(u,v)-\alpha(P_Kv)=0$。先令 $v\in K$ 得 $\alpha=0$，再令 $v$ 任意得 $u\in K$。所以辛正交恰为 $K\oplus0$，维数 $k$。若 $\eta=0$，$K=TC$ 且 $P_K=I$，模型是 $(T^*C,-d\theta)$ 的标准形式。若 $\eta$ 本身为辛，$K=0$，对偶丛仅有零截面，模型就是原 $(C,\eta)$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 取 $K^*$ 中以 $X$ 为基的对偶坐标 $s$，则两份一形式分别为 $s\alpha$ 和 $s(\alpha+q^*\gamma)$，故模型之差是
$$
-d(s\,q^*\gamma)=-ds\wedge q^*\gamma-sq^*(d\gamma).
$$
在零截面上仅看切向时，$s=0$ 且 $ds$ 在切向为零，所以二者都限制为 $\eta$。但若看环境的整个切空间，在零截面处以 $(\partial_s,v)$ 测试，差是 $-q^*\gamma(v)$。因此全张量在一点相同恰在该底点的 $\gamma=0$。这并不妨碍邻域辛同胚；证明中先调整的是零截面上的全张量匹配，再用相对流。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 两个原方向分别与 $K$ 的对偶基配对，$B(e_1,e_2)=\omega(v_1,v_2)=a-b$。定义的修正为 $Ae_1=-(a-b)\partial_{q_2}/2$、$Ae_2=(a-b)\partial_{q_1}/2$，因为正好满足各对偶坐标对 $A$ 的测试。故修正后
$$
\widetilde v_1=\partial_{p_1}+\tfrac{a+b}{2}\partial_{q_2},\qquad
\widetilde v_2=\partial_{p_2}+\tfrac{a+b}{2}\partial_{q_1}.
$$
前者的位置二分量与后者的动量二分量给 $(a+b)/2$；前者的动量一分量与后者的位置一分量给反号的同一数。相加得零，而且与 $K$ 的配对未变。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 模型为
$$
\Omega_0=q^*\omega_B-d(s\alpha)
=q^*(\omega_B-s\kappa)+\alpha\wedge ds.
$$
将圆生成场提升为保持 $s$ 不变的 $X$，底空间拉回形式与 $X$ 收缩都为零，$\iota_X(\alpha\wedge ds)=ds$，故在本书符号下 $X=X_s$。对固定小值 $s=c$ 的超曲面，$ds$ 拉回为零，限制形式就是 $q^*(\omega_B-c\kappa)$。其特征叶为原圆轨道，约化二形式唯一为 $\omega_B-c\kappa$。取 $c$ 足够小保证模型非退化；在该区间约化形式也是辛的，不需要它对所有 $c$ 都保持非退化。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**1.** 取 $q=\sqrt{2/3}\,Q,\ p=\sqrt{3/2}\,P$，两个尺度乘积为一，故保辛；两项的能量系数都变成六，频率为六、周期 $2\pi/6=\pi/3$。原坐标方程为 $\dot q=4p,\dot p=-9q$，消去 $p$ 得 $\ddot q=-36q$，同样核对频率为六。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**2.** 本矩阵正定且 $\det G=9$，取 $S=\sqrt3\,G^{-1/2}$，则 $S^{\mathsf T}GS=3I_2$，且 $\det S=3/3=1$。对任意二维实矩阵 $S$，直接计算 $S^{\mathsf T}J_2S=(\det S)J_2$，所以它保辛。标准频率就是三。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**3.** 变换给新的辛形式
$$
dq_1\wedge(dp_1+dq_2)+dq_2\wedge(dp_2+dq_1)=dq_1\wedge dp_1+dq_2\wedge dp_2,
$$
因为两个交叉楔积抵消。二次型 $z^{\mathsf T}Gz$ 中有 $2(p_1+q_2)^2$ 与 $3(p_2+q_1)^2$，所以确有位置和动量的交叉项。以 $S=T^{-1}$ 变换，立即得到 $S^{\mathsf T}GS=D$；$T^{-1}$ 仍保辛，所以辛频率为二与三。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**4.** 保辛矩阵满足 $(\det S)^2=1$，对 $S^{\mathsf T}GS=D$ 取行列式，得 $\det G=\det D=\prod_j\nu_j^2$。两个例子的行列式都是十六，频率无序对却分别为 $\{1,4\}$ 和 $\{2,2\}$，所以不可能保辛等价。这也说明只验行列式不足以验辛标准形是否正确。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**5.** 要全轨道回返，两个非零块都要分别转整圈，即 $2T,3T\in2\pi\mathbb Z$。相减得 $T\in2\pi\mathbb Z$，最小正值 $2\pi$ 确实符合两条件。若后者频率改为 $\sqrt2$，要同时有 $2T=2\pi m,\sqrt2T=2\pi k$，正时间将迫使 $\sqrt2/2=k/m$ 有理，矛盾。若有一个振幅为零，则只有剩下那一块的整圈条件，这也是题目不允许省掉的假设。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**1.** 两行向量是 $u=e_{q_1}$ 和 $v=e_{p_1}+b e_{q_2}$，彼此垂直，长度分别为 $1$ 与 $\sqrt{1+b^2}$，故 Gram 行列式开方为 $\sqrt{1+b^2}$。影子面积是 $\pi R^2\sqrt{1+b^2}$，恰在 $b=0$ 时达到下界。之所以该剪切保辛，是两项额外楔积 $b\,dq_1\wedge dq_2$ 和 $b\,dq_2\wedge dq_1$ 恰好抵消。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**2.** 两个半轴为 $sR,R/s$（较大者为长半轴），椭圆面积是 $\pi(sR)(R/s)=\pi R^2$。一个方向可以任意缩短，但共轭方向必同时拉长，因此它不能放入圆盘半径小于 $R$ 的正则圆柱。面积正好达到线性下界。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**3.** 两个最大辛频率分别为四与二，所以 $c_{\rm lin}$ 分别是 $\pi/4,\pi/2$。同时 $\mathcal E_{G_j}=G_j^{-1/2}B_1$，体积为 $(\det G_j)^{-1/2}|B_1|$。两行列式皆为十六，故体积都是 $|B_1|/4$，尽管前一个的最小正则影子只有后一个的一半。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**4.** 依交错坐标顺序取
$$
L=\operatorname{diag}(\epsilon,\epsilon,\epsilon^{-1},\epsilon^{-1}).
$$
它的行列式是一，且前两坐标的长度至多 $\epsilon R$，满足所述圆柱包含。可是第一对正则变量的面积形式被乘 $\epsilon^2\ne1$（第二对被乘 $\epsilon^{-2}$），所以 $L$ 不保辛。仅保总体积允许这样的压缩。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**5.** 由定义及定理的证明，影子面积的比值为 $|u|\,|v_\perp|$，而 $1=|u^{\mathsf T}Jv_\perp|$。恰等于一相当于 Cauchy–Schwarz 取等，即 $v_\perp$ 与 $Ju$ 平行。此时两行张成 $\operatorname{span}\{u,Ju\}$，显然由 $J^2=-I$ 保持。反向，若两行张成的二维平面在 $J$ 下不变，则 $Ju$ 在其中且垂直于 $u$；$v_\perp$ 也在其中且垂直于 $u$，二者必平行，故恰取等。

</div>

## 第十八章

<div data-mb-solution="ch18-sol01" data-mb-for="ch18-ex01">

**解。** 在原点，取等的是 $x_j=0$ 的 $n$ 个面，法向是标准整数基。在另一个顶点 $ce_i$，取等的是除 $i$ 外各坐标零面及 $\sum x_j=c$ 的面。其法向把标准基的 $e_i$ 换成 $-\sum_j e_j$，该新列在第 $i$ 坐标的系数为 $-1$，故行列式仍为 $\pm1$。矩阵 $\beta$ 将角度送到 $(\theta_1-\theta_{n+1},\ldots,\theta_n-\theta_{n+1})$，核就是对角共同相位。取 $\lambda=(0,\ldots,0,-c)$，其动量层为 $\sum_{j=1}^{n+1}|z_j|^2/2=c$。第十八章的轨道描述给一个顶点对应恰一个固定点，所以有 $n+1$ 个固定点。

</div>

<div data-mb-solution="ch18-sol02" data-mb-for="ch18-ex02">

**解。** 三个法向为 $(1,0),(0,1),(-2,-1)$，在 $(1/2,0)$ 处取等的后两个法向的行列式绝对值为 $2$，不是整数基。$\beta$ 的整数核由 $(2,1,1)$ 生成，故动量层方程为 $2I_1+I_2+I_3=1$。该顶点上方只有 $z_1$ 非零；设 $K$ 的参数为 $t$ 模 $2\pi$，则 $K$ 对 $z_1$ 乘 $e^{-2it}$，固定它的元素为 $t=0,\pi$。这是二阶有限稳定子。但是 $dI_1$ 在 $z_1\ne0$ 时非零、$dI_2=dI_3=0$，故层的动量微分仍有满秩 $1$。正则微分只看无穷小方向，没看见半圈才返回的有限元素。

</div>

<div data-mb-solution="ch18-sol03" data-mb-for="ch18-ex03">

**解。** 按左、右、下、上编号，法向为 $(1,0),(-1,0),(0,1),(0,-1)$，常数为 $0,-a,0,-b$。$\bar\beta$ 将角度送到 $(\theta_1-\theta_2,\theta_3-\theta_4)$，故核由对第一对坐标和第二对坐标各取一次共同相位组成。约化条件为 $I_1+I_2=a$、$I_3+I_4=b$。水平集是两个正半径球面的积，两个共同相位作用独立，所以商为 $\mathbb{CP}^1\times\mathbb{CP}^1$；由于原辛形式按两对坐标相加，约化形式也是参数分别为 $a,b$ 的两个约化形式的外和。

</div>

<div data-mb-solution="ch18-sol04" data-mb-for="ch18-ex04">

**解。** 取 $I_1,I_2,I_3$ 分别对应 $x_1,x_2,x_3$，$I_4=c-\sum x_i$。在所给点上 $I_3=I_4=0$、$I_1,I_2>0$，对应的法向为 $e_3$ 与 $-(1,1,1)$。剩余环面稳定子是
$$
\{\,(-\tau,-\tau,\sigma-\tau)\bmod 2\pi:\sigma,\tau\in\mathbb R/(2\pi\mathbb Z)\,\}.
$$
这里 $\sigma,\tau$ 是两个零坐标的角度参数。两法向属于一个顶点整数基，故该子环面确为二维；剩余环面维数三，轨道维数为一。它对应的是单纯形的一条边。

</div>

<div data-mb-solution="ch18-sol05" data-mb-for="ch18-ex05">

**解。** 平移后对 $x'=x+v$ 的第 $j$ 条不等式写成 $\langle x',u_j\rangle\ge\lambda_j+\langle v,u_j\rangle$，所以 $\lambda'=\lambda+\beta^*v$。因 $i^*\beta^*=0$，式（18.2）的动量层不变，商群与原辛形式也不变，所以约化辛形式相同。但新动量坐标满足 $\beta^*x'=I+\lambda'= \beta^*x+\beta^*v$；因 $\beta^*$ 单射，$x'=x+v$。这改变的是动量函数的加法常数，不是哈密顿生成方向。

</div>

## 第十九章

<div data-mb-solution="ch19-sol01" data-mb-for="ch19-ex01">

**解。** 动量单纯形以零点和 $ce_1,\ldots,ce_n$ 为顶点，其格标准体积为 $c^n/n!$。由式（19.2），辛体积为 $(2\pi)^n c^n/n!$。在 $n=1$ 时，动量像是长度 $c$ 的区间，总辛面积为 $2\pi c$。这也可由第七章的图坐标上直接作极坐标积分：
$$
\int_0^{2\pi}\int_0^\infty \frac{2c\,r}{(1+r^2)^2}\,dr\,d\theta=2\pi c.
$$

</div>

<div data-mb-solution="ch19-sol02" data-mb-for="ch19-ex02">

**解。** 动量像的面积为 $ab+ka^2/2=6+4=10$，所以商的辛体积为 $(2\pi)^2\cdot10=40\pi^2$。左端竖边长 $b=3$，面积 $6\pi$；右端动量范围长 $b+ka=7$，面积 $14\pi$。整体体积需要把所有 $x$ 处的竖截段长度 $b+kx$ 对 $x$ 积分，然后乘两个独立的 $2\pi$ 角周期；某个竖边的面积则只取该端的单个竖截段，且只乘一次角周期。

</div>

<div data-mb-solution="ch19-sol03" data-mb-for="ch19-ex03">

**解。** 令 $A=ab+ka^2/2$ 为梯形面积。归一化后，动量推前就是梯形上密度 $1/A$ 的均匀测度；对 $y$ 积分得到 $x$ 的密度 $(b+kx)/A$（$0\le x\le a$，外部为零）。故
$$
\mathbb E[x]=\frac{ba^2/2+ka^3/3}{ab+ka^2/2}.
$$
当 $k=0$，密度为 $1/a$，期望为 $a/2$，与矩形均匀动量一致。

</div>

<div data-mb-solution="ch19-sol04" data-mb-for="ch19-ex04">

**解。** 从 $y=b+2x$ 有 $dy=2\,dx$，故式（19.1）的限为 $d(\Theta_1+2\Theta_2)\wedge dx$。函数 $\psi=\Theta_1+2\Theta_2\bmod2\pi$ 在稳定子 $(2,-1)$ 方向不变；反过来 $\psi=0$ 模 $2\pi$ 时，角度对必形如 $(-2t,t)$，所以它在剩余圆上是满射同构而不是多层覆叠，周期恰为 $2\pi$。令 $s=\sqrt5\,x$，则面积形式为 $d\psi\wedge ds/\sqrt5$。在 $0\le s\le\sqrt5 a$ 上积分，$\sqrt5$ 抵消，面积仍为 $2\pi a$。

</div>

<div data-mb-solution="ch19-sol05" data-mb-for="ch19-ex05">

**解。** 在 $b=0,x=y=0$ 时，$I_1=I_3=I_4=0,I_2=a$。核的第二个方向 $(-k,0,1,1)$ 只转动已经为零的三个坐标，整个相应圆群都固定这些点，故 $K$ 不自由。另一方面，两个约束的微分此时分别为 $dI_2$ 与零：第一项非零，因为 $I_2=a>0$，第二项的所有分量都在零坐标上消失。因此秩仅为 $1$，不足 $2$。辛体积表达式的极限 $(2\pi)^2ka^2/2>0$ 是对 $b>0$ 的光滑约化空间取极限所得到的一个数；它不保证 $b=0$ 的原方程仍给出正则自由约化。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 一份单位复标架是 $e^{i(\theta_0+k\pi t)}$，其平方行列式为 $e^{2i\theta_0}e^{2ik\pi t}$。故按逆时针为正的绕数是 $k$，即便 $k<0$ 也保持该符号。原标架在终点与起点之比是 $e^{ik\pi}=(-1)^k$。若 $k$ 为奇数，直线已经闭合，沿路径选定的单位方向却翻转，正说明平方不能省略。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 对两因子的局部酉标架 $U_1,U_2$，直和标架可取 $\operatorname{diag}(U_1,U_2)$，故相位平方是 $(\det U_1)^2(\det U_2)^2$。给两个相位各取连续辐角，积的辐角净增是两者之和，绕数可加。两个转角分别为 $\pi$、$-2\pi$，相应指数是 1 与 $-2$，所以总为 $-1$。不能用相对于起点的转角绝对值计算，因为两个方向的穿越符号相反。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 除 $t=0$ 外，图上非零向量都有非零虚部，因此只有 $t=0$ 穿越，交空间为 $\mathbb R$。对 $u,v\in\mathbb R$，取 $v(t)=v(1+it)$，有 $\dot v(0)=iv$，故 $\omega(u,\dot v(0))=uv$。它是一维正定型，端点横截，所以相对指标为 1。若在相位上核对，开放路径的连续辐角为 $2\arctan t$，不是整圈；补上位于横截区的封口才得到净增 $2\pi$ 的闭曲线。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 交空间由 $v+iA(t_0)v$ 落在实平面刻画，即 $A(t_0)v=0$。取交空间向量 $w$ 的延拓 $w+iA(t)w$，导数是 $iA'(t_0)w$；与实 $v$ 辛配得到 $\langle v,A'(t_0)w\rangle$。例中只有 $t=0$ 的交空间非零，而且是三维全实平面；限制型矩阵 $\operatorname{diag}(1,-2,3)$ 有两个正方向和一个负方向，符号差 $2-1=1$，所以相对指标为 1。直接数交空间维数 3 会给错值。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 唯一穿越为 $t=0$，其导数 $3t^2$ 在零处为零，故穿越型退化。取同伦 $A_s(t)=(1-s)t^3+st$，$0\le s\le1$。对应路径的两端一直为 $A_s(-1)=-1,A_s(1)=1$，故固定两端并在相对指标的定义域内。$s=1$ 恢复练习 20.3，指数为 1。因此原路径也为 1；穿越型为零只说明不能使用正则公式，不说明绕数为零。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 以 $u'(0)=a$ 参数化解，得到 $u(t)=a\sin(\kappa t)/\kappa$。若时刻正且 $a$ 可非零，须且只须 $\kappa t=j\pi$，其中 $j$ 是正整数；标量初速度只有一维，所以每次重数 1。当 $\kappa T/\pi$ 不是整数时，严格落在 $(0,T)$ 的点有 $\lfloor\kappa T/\pi\rfloor$ 个，由 (21.5) 这就是负指数。若 $T$ 是共轭时刻，便要去掉最后那次，从零度另记一维。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 两个标量方程的频率为 $1,2$。第一个在 $(0,5\pi/4)$ 只有 $\pi$；第二个有 $\pi/2,\pi$，下一次 $3\pi/2$ 已超出。故 $\pi/2$ 的重数为 1，$\pi$ 的重数为 2（两个不同分量的解互相独立），终点无核。Dirichlet 指数是 $1+2=3$。在以竖直平面作参考的共轭路径上，两次穿越型都负定，给 $-1$ 与 $-2$，小正起点到终点的相对 Maslov 指数是 $-3$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 若有 Dirichlet 解 $u$，将 $-u''+Qu=0$ 与 $u$ 作内积后积分，用零边界条件得
$$
0=\int_0^\tau\bigl(|u'|^2+\langle Q(t)u,u\rangle\bigr)\,dt .
$$
两项均非负，所以 $u'=0$，又 $u(0)=0$，故 $u$ 为零，矛盾。对于每个非零 $H^1_0$ 向量，同样有 $\int|u'|^2>0$，所以二次型一直正定，任何区间负指数均为零。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** Dirichlet 的一维 Wirtinger 不等式逐分量给 $\int_0^\tau|u'|^2\ge(\pi/\tau)^2\int_0^\tau|u|^2$；例如在正弦基中每个频率的导数平方权至少是 $(\pi/\tau)^2$。因此
$$
I_\tau(u)\ge\left((\pi/\tau)^2-M\right)\int_0^\tau |u|^2 .
$$
若 $\tau<\pi/\sqrt M$，下界对非零 $u$ 为正，特别不可能有核。取常矩阵 $Q=-MI$，约束恰在 $\tau=\pi/\sqrt M$ 达到等号，且 $u(t)=\sin(\sqrt M\,t)v$ 对任一常向量 $v\ne0$ 都是零端值方程的非零解。所以一般界不能再推迟。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 两分量的频率都是 1，最早共轭点在 $\pi$，其解空间由 $\sin(t)v$、$v\in\mathbb R^2$ 给出。在 $T=\pi$ 的严格内部没有共轭点，负指数 0，末端零度 2；从二次型本身也可用 Wirtinger 得 $I_\pi\ge0$。若 $\pi<T<2\pi$，第一穿越已落在内部，第二尚未到来，故指数为 2。两方向在 $T=\pi$ 时取值为零而不是负；引理 21.1 的负导数说明它们只在穿越**以后**成为负方向。

</div>

## 第二十二章

[返回章末习题](22_liouville_arnold_action_angle_from_period_lattices.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 将 $\partial_{\theta_j}$ 放到 $\omega$ 的第一输入，得 $dp_j$，所以 $X_{p_j}=\partial_{\theta_j}$。各场合成的时间向量 $v$ 作用为 $(\theta,p)\mapsto(\theta+v,p)$，其中角按 $\mathbb Z^n$ 取模，周期格恰为 $\mathbb Z^n$。用坐标标准基给出的周期一形式是 $dp_j$，可取 $I_j=p_j$。任何单坐标的时间 $1/2$ 平移不是整数角，因而未返回；满一个单位时间才按这个方向返回。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $X_{F_1}=\partial_{\theta_1}$、$X_{F_2}=\partial_{\theta_1}+2\partial_{\theta_2}$。时间向量 $(s,t)$ 产生角位移 $(s+t,2t)$，故成为周期的条件是 $s+t,2t$ 都为整数。若这两个整数分别是 $a,b$，则 $(s,t)=(a-b/2,b/2)$，所以一组整数基是 $(1,0)$ 与 $(-1/2,1/2)$。它们对应的周期一形式依次为
$$
dF_1=dJ_1,\qquad -\tfrac12\,dF_1+\tfrac12\,dF_2=dJ_2.
$$
原先的两个 $F_j$ 都是积分，但只有在按完整周期格换基以后，才恢复各角圈的原始单位。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 用顺时针实角的局部提升 $\varphi_j$，第 $j$ 个流在该平面上以速度 $\nu_j$ 转动，而不动另一个平面。故周期格由 $(2\pi/\nu_1,0)$ 与 $(0,2\pi/\nu_2)$ 生成。相应的闭一形式是 $(2\pi/\nu_j)dF_j=2\pi dE_j$，因此可取 $I_j=2\pi E_j$，$\theta_j=\varphi_j/(2\pi)$，均用周期一。总哈密顿函数为
$$
F_1+F_2=\frac{\nu_1}{2\pi}I_1+\frac{\nu_2}{2\pi}I_2.
$$
由 $\iota_{X_h}\sum_jd\theta_j\wedge dI_j=dh$，得到两个角速度 $\nu_1/(2\pi)$ 与 $\nu_2/(2\pi)$，也和直接把实角速度按一圈 $2\pi$ 换算吻合。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 令 $\theta'_1=\theta_1-cI_2$、$\theta'_2=\theta_2$，均按模一理解。则
$$
d\theta'_1\wedge dI_1+d\theta'_2\wedge dI_2
=d\theta_1\wedge dI_1+d\theta_2\wedge dI_2+c\,dI_1\wedge dI_2
=\omega.
$$
角的新旧差只依赖作用坐标，固定 $I$ 求竖直导数时 $\partial_{\theta_j}=\partial_{\theta'_j}$。原辛形式中额外的底项对这两个场取收缩为零，故新旧都给 $X_{I_j}=\partial_{\theta_j}=\partial_{\theta'_j}$。这一步改掉的是辛形式的水平误差，而不是沿纤维的流速。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 对 $b>0$，纤维由 $p=+\sqrt b$ 与 $p=-\sqrt b$ 两个圆组成，故紧但不连通。因 $dF=2p\,dp$，哈密顿场为 $2p\,\partial_\theta$，两分支速度分别为 $2\sqrt b$ 与 $-2\sqrt b$，其各自正最小周期均为 $1/(2\sqrt b)$。任意时间的流都保持 $p$，所以从正分支出发永远不能到达负分支，而在各自圆上速度非零使轨道遍历整个圆。虽然这里两分支的周期子群恰好相同，整个纤维仍不是一个传递轨道。

</div>

## 第二十三章

[返回章末习题](23_integral_affine_transitions_and_torus_monodromy.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** $A=\begin{pmatrix}1&2\\0&1\end{pmatrix}$，所以 $A^{-\mathsf T}=\begin{pmatrix}1&0\\-2&1\end{pmatrix}$。取 $\theta'_1=\theta_1$、$\theta'_2=\theta_2-2\theta_1$，这两式对角模一都良定义。直接计算
$$
d\theta'_1\wedge dI'_1+d\theta'_2\wedge dI'_2
=d\theta_1\wedge(dI_1+2dI_2)+(d\theta_2-2d\theta_1)\wedge dI_2
=d\theta_1\wedge dI_1+d\theta_2\wedge dI_2.
$$
两个涉及 $2d\theta_1\wedge dI_2$ 的项抵消，验证了所需的不变性。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 只平移角时，拉回的新形式比原来多出的项是 $d\gamma_1\wedge dI_1+d\gamma_2\wedge dI_2$。对于 $\gamma=(I_2,I_1)$，这等于 $dI_2\wedge dI_1+dI_1\wedge dI_2=0$，所以是辛变换。对于 $\gamma=(I_2,0)$，它只有 $dI_2\wedge dI_1=-dI_1\wedge dI_2$，不为零，故并非辛变换。两者都保作用坐标、也都能平移每条环面，但保纤维并不保证保辛。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 此时底变换是 $x\mapsto x+ky$，对 $u=x/(ky)$ 正好加一。绕 $m$ 圈把底的提升送到 $A^m b$，而沿提升在乘积中使用的纤维角圈不变。要回到初始纤维，施加提升变换的 $m$ 次逆，其角矩阵是 $(A^{\mathsf T})^m$。剪切矩阵有
$$
(A^{\mathsf T})^m=\begin{pmatrix}1&0\\km&1\end{pmatrix},\qquad
\binom{a}{b}\longmapsto\binom{a}{b+kma}.
$$
一次正绕行固定向量要求 $ka=0$；因 $k\ne0$，只能 $a=0$，所以固定整格为 $\mathbb Z(0,1)^{\mathsf T}$。当 $m<0$ 时，公式正是相反方向的逆作用。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** $\iota_{\partial_\theta}\omega=dq$，其流绕角一单位时间返回，所以周期协向量格的基可取 $dq$。局部作用 $I=q$ 沿底圈的实值提升增加 $L$，亦即 $\int_{\mathbb R/L\mathbb Z}dq=L$，非零，故没有全局实值 $I$。$dq/L$ 的一圈积分仍为一，并不正合；此外正规化是按纤维角周期而非底圈周长规定的，$\iota_{(1/L)\partial_\theta}\omega=dq/L$，该场未必是周期一的原始生成场。因而直接除以 $L$ 两个问题都不能一般解决。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 在标准形式中 $\dot I=0$、$\dot\theta_j=\partial h/\partial I_j$，故流为
$$
(I,\theta_1,\theta_2)\longmapsto(I,\theta_1+tI_1,\theta_2+2t)\pmod{\mathbb Z^2}.
$$
当 $I_1=3$，返回等价于 $3t$、$2t$ 都为整数。由于它们相减是 $t$，须有 $t\in\mathbb Z$；反过来 $t=1$ 可返回，故最小正周期为一。当 $I_1=\sqrt2$，若有正周期，则 $2t=k$ 是正整数且 $\sqrt2\,t=k/\sqrt2$ 也是整数，这与 $\sqrt2$ 无理矛盾。故这条环面上的该平移流没有闭轨；作用角坐标把流变成线性的，并没有把任何频率比变成有理数。

</div>


## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解 24.1。** $\alpha$ 的角平移是 $(p_1,p_2)\mapsto(p_1,p_2+I_1)$ 模一。拉回 $\omega_J$ 得 $\omega_J+dI_1\wedge dI_2$，和 $d\alpha$ 相符。对扭曲形式，在零截面基础上选 $\eta=-c I_1dI_2$；截面 $\theta_1=0,\theta_2=-c I_1$ 的拉回为 $d\eta+c\,dI_1\wedge dI_2=0$，故 Lagrange。这在任意实数 $c$ 时都良定义，因为 $I_1$ 是实底坐标。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解 24.2。** 在球面 $S_R^2$ 的外向法向为 $x/R$（这里 $x$ 表示整个三维位置向量）。对一组有向单位切向量 $e_1,e_2$，$e_1\times e_2=x/R$，所以 $\beta(e_1,e_2)=x\cdot(x/R)/R^3=1/R^2$。积分得 $R^{-2}\cdot4\pi R^2=4\pi$。若 $k\ne0$，$k\beta$ 的闭曲面积分为 $4\pi k$，不能正合，命题 24.2 排除 Lagrange 截面。若 $k=0$，标准乘积的零截面本来就是 Lagrange 的。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解 24.3。** 两个微分是 $2dq_2$ 与 $3dq_1$，故该截面的拉回为
$$
c\,dq_1\wedge dq_2+2dq_2\wedge dq_1+3dq_1\wedge dq_2
=(c+1)dq_1\wedge dq_2 .
$$
恰在 $c=-1$ 时 Lagrange。第一角在 $q_2$ 圈上微分积分为 $2$，第二角在 $q_1$ 圈上为 $3$，都非零；若有全局实提升，其微分将正合并在所有闭路上积分为零，矛盾。这与 $c$ 的取值无关。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解 24.4。** 令 $Z=\sum_i c_i\partial_{p_i}$，其中 $c_i$ 是底函数微分相对局部余标架的系数。$Z$ 垂直，故收缩底项为零；收缩 $\omega_J$ 得 $\sum_i c_i\,dI_i$。由非退化性，它正是拉回函数的哈密顿场。指定纤维上，轨道在时刻 $t$ 返回恰当 $t/2$ 与 $t/3$ 都是整数，最小正值为 $6$。$t=6$ 时其前两角分别绕 $3$、$2$ 圈。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解 24.5。** 在覆盖上记
$$
\bar f(y)=\int_0^1f(x,y)\,dx,\qquad
A(x,y)=\int_0^x(f(s,y)-\bar f(y))\,ds,\qquad
D(y)=\int_0^y(\bar f(t)-c)\,dt.
$$
$A$ 在两个变量都周期一：在第一变量方向增加一的积分为零，在另一方向则被积函数本身周期。$D$ 也周期一，因为 $\bar f-c$ 的均值为零。故 $\eta=A\,dq_2-D\,dq_1$ 下降到环面，且
$$
d\eta=(f-\bar f)\,dq_1\wedge dq_2+(\bar f-c)\,dq_1\wedge dq_2
=(f-c)\,dq_1\wedge dq_2 .
$$
若 $c\in\mathbb Z$，先沿 $-\eta$ 的模格类平移，再加 $\gamma_1=cq_2$、$\gamma_2=0$，两步依次消去正合项和常量项。若有 Lagrange 截面，积分必须满足 $c+a_{21}-a_{12}=0$，其中 $a_{ij}$ 是圆值角沿坐标圈的整数增量。因此恰在 $c$ 为整数时存在。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解 25.1。** 沿 $x$ 正向一周，$dy=0$，水平条件使两角保持不动。抵达覆盖中的 $x+1$ 后，用 $T_x^{-1}$ 送回出发底点，故 $\theta_1$ 变为 $\theta_1-m y_0$，第二角不变。沿 $y$ 正向一周且 $x=x_0$ 时，$d\theta_1=m x_0\,dy$，所以 $\theta_1$ 增加 $m x_0$；送回用的 $T_y^{-1}$ 不再改角。两个变换都是纤维内平移，从恒等连续变形而来，故对整数同调作用恒等。前者测量的是这组联络的水平输运，后者只测量绕行对整数周期方向的影响。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解 25.2。** 设 $p:\widetilde B\to B$ 是次数 $d\ge1$ 的连通有限覆盖，以拉回 $dx\wedge dy$ 给 $\widetilde B$ 定向。曲率变成 $p^*F_1$。在底的可均匀覆盖小开集上用换元并对 $d$ 张提升求和，得到 $\int_{\widetilde B}p^*F_1=d\int_B F_1=-dm$。若有光滑截面，沿截面拉回连接一形式会使 $p^*F_1$ 正合，其积分为零，矛盾。故有限覆盖不会消除这个非零整数障碍。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解 25.3。** $c\,dx\wedge dy$ 是底上闭二形式，加入后对垂直向量的收缩不变，仍由定理 25.1 得到辛形式，故任意实 $c$ 都允许。若 $m\ne0$，一开始便没有光滑截面，无论 $c$ 取何值都没有 Lagrange 截面。若 $m=0$，是标准乘积丛加底扭曲，第二十四章的环面积分判别给出恰当 $c\in\mathbb Z$ 时存在。此时可取 $\theta_1=cy$、$\theta_2=0$ 模一为截面。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解 25.4。** 因其余曲率为零，待消掉的三形式只来自第一项：
$$
F_1\wedge\alpha_1=-m\,dy\wedge dz\wedge(a\,dx+b\,dy+c\,dz)
=-ma\,dx\wedge dy\wedge dz.
$$
若 $a\ne0$，在底的积分非零，故不正合，无法闭合。若 $a=0$，三形式为零，取 $\beta=0$ 即可。各个 $\alpha_i$ 都闭只控制了 $d(\pi^*\alpha_i)$；联络形式的微分还会被楔进来，正是剩余的三形式。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解 25.5。** $F_1=g'(y)\,dy\wedge dz$，其余为零，所以和为 $g'(y)\,dy\wedge dz\wedge dx$；即使此形式非零，它也是 $d(g(y)\,dz\wedge dx)$，因 $g$ 周期，原函数全局定义。取 $\beta=-g(y)\,dz\wedge dx$，它的微分恰解决（25.3），同时 $\beta$ 抵消原第一项中的 $g(y)\,dz\wedge dx$。于是留下 $d\theta_1\wedge dx+d\theta_2\wedge dy+d\theta_3\wedge dz$。

</div>

## 第二十六章　紧支撑 Hamilton 流的端点作用与 Calabi 同态

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

生成向量场是 $c h'(p)\partial_\theta$，所以端点为 $(\theta+c h'(p),p)$。由 $\lambda=-p\,d\theta$，作用函数是 $c(h(p)-p h'(p))$，在 $h$ 支撑外为零。按定义对辛面积积分，Calabi 值为 $2\pi c\int h(p)\,dp=2\pi c$。取所有实数 $c$，这些值遍历 $\mathbb R$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

共轭流的速度场为 $\eta_*X_{H_t}$。对任一切向量 $v$，辛性质给 $\omega(\eta_*X_{H_t},v)=dH_t(D\eta^{-1}v)$，故生成函数为 $H_t\circ\eta^{-1}$，支撑仍被一个紧集包含。由于 $\eta$ 保持 $\mu$，每个时刻都有 $\int_M H_t\circ\eta^{-1}\,\mu=\int_M H_t\,\mu$。对时间积分即得辛共轭不变，不需比较两个 Liouville 原始形式。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$a_\phi$ 支撑在第一族的共同紧集 $K_\phi$ 中，而 $\psi$ 固定该紧集的每一点。它又是双射，所以不可能把某个外部点送入已被固定的 $K_\phi$。因此在 $K_\phi$ 内外均有 $a_\phi\circ\psi=a_\phi$，式（26.3）逐点化为普通相加。一般两支撑可重叠，$a_\phi(\psi(x))$ 与 $a_\phi(x)$ 并不相等，只能在积分中依靠体积保持来换点。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

沿流动量 $p$ 固定，角位移为 $h'(p)\int_0^t\sin(2\pi s)\,ds$。在某个 $h'(p)\ne0$ 的点，对足够小的正 $t$ 该位移非零且不是 $2\pi$ 的整数倍，所以路径非平凡。$t=1$ 的时间积分为零，端点为恒等；其作用函数是唯一紧支撑的常数，即零。也可直接看 Calabi 的积分含因子 $\int_0^1\sin(2\pi t)\,dt=0$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

向量场为 $h'(I)\sum_j(p_j\partial_{q_j}-q_j\partial_{p_j})$，维持 $I$ 不变，且 $\lambda(X_H)=-Ih'(I)$。所以时间一作用为 $h(I)-Ih'(I)$。设 $I_j=(q_j^2+p_j^2)/2$，在每个坐标平面中，辛面积是 $dI_j\,d\vartheta_j$。将全体角度积分，再用 $\sum I_j\le I$ 在非负象限内的单纯形体积 $I^n/n!$，得径向权为 $(2\pi)^n I^{n-1}/(n-1)!$。按此权积分，分部积分给 $-\int_0^\infty I^n h'(I)\,dI=n\int_0^\infty I^{n-1}h(I)\,dI$，端点项由 $n\ge1$ 与紧支撑消失。故作用的体积积分恰为 Hamilton 体积积分的 $n+1$ 倍。

</div>

## 第二十七章　严格接触提升与圆纤维的周期障碍

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

取 $F(\theta,p,z)=(\theta,p+c,z-c\theta\bmod L)$。$\theta$ 增加 $2\pi$ 时，竖直位移减 $L$，仍是同一个圆点。三次复合给 $(\theta,p+3c,z-3c\theta\bmod L)$，因为 $\theta$ 不动。三倍底平移的一形式差是 $-3c\,d\theta$，沿基本圆的积分为 $-3L\ne0$，所以虽在圆上可吸收，在实纤维上仍没有严格提升。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

图上 $\lambda=-(b+\cos\theta)\,d\theta$，周期为 $-2\pi b$。候选高度是 $z(\theta)=-b\theta-\sin\theta+C$。实值周期函数存在当且仅当 $b=0$，此时取 $-\sin\theta+C$ 即可。模 $L$ 后只须 $2\pi b\in L\mathbb Z$，便可取同一表达式的模 $L$ 类。显式微分给 $dz=-(b+\cos\theta)\,d\theta$，所以提升拉回的接触形式为零。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

由保持 Reeb 场，底恒等的变换只能是 $(x,z)\mapsto(x,z+A(x))$。严格保形式要求 $dA=0$；圆值时是在任一局部实提升上导数零，也等价于局部常值。底空间连通，故 $A$ 为全局常量。反过来常量垂直平移显然保形式，而且与任一形如 $(\phi(x),z+a(x))$ 的提升交换，因为双方只是在同一纤维里把常数与 $a(x)$ 相加。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

取 $T_G(x,z)=(x,z+G(x))$，它把旧接触化送到新接触化，且 $T_G^*(dz-\lambda-dG)=dz-\lambda$。若原提升位移为 $A$，则 $T_GF T_G^{-1}$ 的新位移是 $A-G+G\circ\phi$。它的微分等于 $\phi^*(\lambda+dG)-(\lambda+dG)$，与端点作用公式一致；若原来 $A$ 是紧支撑规范化，新添的 $G\circ\phi-G$ 在底变换支撑外为零，规范化也保留下来。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

底点在每一时刻固定意味着 $X_{H_t}(x_0)=0$，所以式（27.2）在该纤维的竖直速度只剩 $H_t(x_0)$，时间一位移是 $\int_0^1H_t(x_0)\,dt$。实纤维中只要这个数非零，点就移动；圆纤维中若这个数恰为 $L$ 的非零整数倍，绕圈后却回到同一点。例如取在 $x_0$ 邻域恒定为 $L$ 的紧支撑自治 $H$，底点确实不动，实位移为 $L$，而圆位移为零。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

此时三个复坐标均乘 $e^{-is}$，所以和动量确实为 $h+I_w$，而不是 $h-I_w$。水平等式写成 $|z_1|^2+|z_2|^2+|w|^2=2\varepsilon$，给半径 $\sqrt{2\varepsilon}$ 的 $S^5$，圆作用自由，商是 $\mathbb{CP}^2$。在 $w\ne0$ 处可把它唯一选成正实 $\sqrt{2(\varepsilon-h)}$，留下原来的开球 $h<\varepsilon$；在 $w=0$ 处得到约化 $\mathbb{CP}^1$。剩余角作用可取只旋转 $z_1,z_2$，相应动量为 $I_1,I_2$。它们都非负且和至多 $\varepsilon$，反过来给定满足条件的 $I_1,I_2$ 可选三个坐标的模长，所以像正是闭三角形。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

新不等式为 $x+y\ge1$，故原始内法向为 $(1,1)$。底边从 $(1,0)$ 到 $(4,0)$，格长 $3$；左边从 $(0,1)$ 到 $(0,3)$，格长 $2$。新边从 $(1,0)$ 到 $(0,1)$，原始方向 $(-1,1)$，格长为 $1$，所以对应球面面积为 $2\pi$。去掉的动量三角形面积为 $1/2$，辛体积减少 $(2\pi)^2/2=2\pi^2$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

切割圆在 $(z_1,z_2,w)$ 上作用为 $(e^{-2is}z_1,e^{-is}z_2,e^{is}w)$。当 $w=z_2=0$ 时水平层要求 $I_1=\varepsilon/2$，所以 $z_1\ne0$。其稳定子恰为 $s=0,\pi$ 模 $2\pi$。此处 $dG=2\,dI_1$ 不为零，因为可沿非零 $z_1$ 的模长变化方向取值；即便有有限稳定子，水平层仍正则。动量图上新边 $2x+y=\varepsilon$ 和底边 $y=0$ 交于 $(\varepsilon/2,0)$，两原始内法向 $(2,1)$、$(0,1)$ 的格行列式绝对值是 $2$。这与有限稳定子的阶一致，不是自由商。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

这里 $\|\xi\|^2=2|s|^2$，故令 $r^2=\varepsilon+\sqrt{\varepsilon^2+2|s|^2}$，取
$$
z=\frac r{\sqrt2}(1,i),\qquad w=\frac{\sqrt2\,s}{r}.
$$
直接相乘得 $wz=(s,is)$，且 $r^4-2\varepsilon r^2=2|s|^2$，所以 $|z|^2-|w|^2=r^2-2|s|^2/r^2=2\varepsilon$。若把单位代表改为 $e^{-i\theta}u$，$z$ 随之乘同一因子，因内积对第一变量共轭线性而 $w$ 乘 $e^{i\theta}$。这正是改变圆轨道代表，两乘子在 $wz$ 中抵消。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

在重叠处 $(\eta,1)=\zeta^{-1}(1,\zeta)$；因此第二标架是第一标架乘以 $\zeta^{-1}$。将 $(0,1)$ 投影到各条直线，在第一张图以 $(1,\zeta)$ 展开的系数是 $\bar\zeta/(1+|\zeta|^2)$，只在 $\zeta=0$，即 $[1:0]$ 处有零点。第二张图中系数是 $1/(1+|\eta|^2)$，处处非零。第一图的零点局部线性项为复共轭，实行列式 $-1$，所以截面的指数和为 $-1$。按复线丛定向，该指数和就是 Euler 数。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

下、右、上、左四边两端的切割和依次为 $5,4,5/2,7/2$，分别小于 $8,6,8,6$。故四条旧边剩余格长 $3,2,11/2,5/2$。四条新边按题中顶点顺序的格长是 $2,3,1,3/2$，相应球面面积为 $4\pi,6\pi,2\pi,3\pi$。动量图面积剩
$$
48-\tfrac12(4+9+1+9/4)=\frac{319}{8}.
$$
辛体积因此为 $(2\pi)^2(319/8)$，不是只把球面面积相加。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

两块去除区分别满足 $x+y<2$ 和 $3-x+y<2$。重叠要求 $1+y<x<2-y$ 且 $0\le y<1/2$，故面积
$$
\int_0^{1/2}(1-2y)\,dy=\tfrac14.
$$
每块三角形各有面积 $2$，并集面积 $4-\tfrac14=15/4$，实际剩余 $9-15/4=21/4$；若独立相减则误算成 $5$。两新线相交于 $(3/2,1/2)$，其内法向 $(1,1),(-1,1)$ 的格行列式的绝对值为 $2$，所以相交角不是 Delzant 角。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

每条旧边两端共切 $2d$，故精确范围是 $0<d<L/2$，此时剩下的格边长为 $L-2d$，辛体积为 $(2\pi)^2(L^2-2d^2)$。到 $d=L/2$，余图顶点依次为 $(L/2,0),(L,L/2),(L/2,L),(0,L/2)$。以第一个点为例，新角两条法向为 $(1,1),(-1,1)$，格行列式绝对值 $2$；其余角由正方形的格对称得到，同样不满足 Delzant 条件。极限动量面积仍为 $L^2/2$，可见因体积趋零而退化的情形与本例不同。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

三条旧边各格长 $5$：斜边从 $(5,0)$ 到 $(0,5)$ 的格方向为 $(-1,1)$。两端切割和分别为 $3,4,3$，都小于 $5$，故沿底、斜、左边依次剩 $2,1,2$ 的格长度。边界按次序的新顶点是
$$
(1,0),\ (3,0),\ (3,2),\ (2,3),\ (0,3),\ (0,1).
$$
动量面积 $25/2-(1+4+4)/2=8$。斜边格长度为 $1$，欧氏长度是 $\sqrt2$，恰为原始整数方向 $(-1,1)$ 的范数；沿斜边的周期角积分按格步长，不按这个欧氏长度。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

若两个大值沿对角放，每条边都连接一个大值和一个小值，两端和 $5/2<3$，均可独立切割。面积为 $9-\frac12(4+4+1/4+1/4)=19/4$。若两个大值相邻，它们共享的边上切割和为 $4>3$，所以不能按约定保留每条边再分别切两个独立的角。两种排法的原面积相同，切割量的平方和也相同；但在相邻排法中，两刀重叠，不能用独立三角形差公式。必须知道哪些尺度共用一条边。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** $1$ 的两对均空，贡献 $1+1=2$。$x_1$ 的第一对占一项、第二对为空，贡献 $0+1=1$。$x_1\wedge y_1$ 的第一对占满、第二对为空，贡献 $-1+1=0$。$x_1\wedge y_1\wedge x_2$ 的第一对占满、第二对只占一项，贡献 $-1+0=-1$。分别是 $H$ 作用的标量，也正是 $2-k$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 此处 $n=k=2$，故由定理 30.3，$P^2=\ker L$。对前一形式，$\omega\wedge(x_1\wedge y_1-x_2\wedge y_2)$ 的两项混合外积抵消，因为两个二形式互换无符号；两项自乘都为零。对后一形式，每一项 $\omega$ 外乘后都重复 $x_1$ 或 $x_2$，也为零。因此二者都是本原形式。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 一形式自动本原，此处 $n=3,k=1$。由 (30.2) 得 $\Lambda L\eta=2\eta$，$\Lambda L^2\eta=2L\eta$，串尾后 $L^3\eta=0$。伴随范数递推给 $\|L\eta\|^2=2$、$\|L^2\eta\|^2=2\|L\eta\|^2=4$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 当 $k\le n$，$L$ 在次数 $k-2$ 上单射：该次数每一非零本原串成分还可以至少上升一步，而且不同串的像不抵消。由 $\bigwedge^k=P^k\oplus L(\bigwedge^{k-2})$，得到
$$
\dim P^k=\binom{2n}{k}-\binom{2n}{k-2},
$$
负下标的二项系数取零。六维中 $P^2$ 的维数是 $15-1=14$，$P^3$ 的维数是 $20-6=14$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 由于 $x_1\wedge x_2$ 不含完整的一对，$\Lambda(x_1\wedge x_2)=0$。而每一对贡献一，$\Lambda\omega=3$。故 $\Lambda\beta=3a$，$\beta$ 本原当且仅当 $a=0$。对次数二的六维情形，本原形式被 $L^{3-2+1}=L^2$ 杀掉；所以 $L^2\beta=a\omega^3$，非零的 $a$ 给非零顶维形式。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 由乘法式，$(x,y,z,t)^{-1}=(-x,-y,-z+xy,-t)$。将两元素 $g,g'$ 依次代入 $gg'g^{-1}g'^{-1}$，得 $(0,0,xy'-x'y,0)$，而 $z$ 轴与任意元素可交换。整数左平移把 $(x,y,z)$ 改成 $(x+m,y+n,z+k+my)$，因此 $c$ 的拉回是 $d(z+k+my)-(x+m)d(y+n)=dz-x\,dy$，确实不变。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 二次基础外积共有六个，其中只有 $c\wedge\tau$ 不闭，因为其微分为 $-a\wedge b\wedge\tau$。二次边界由 $dc=-a\wedge b$ 张成，所以五维闭空间商去一维，得到 $b_2=4$。三次四个基础外积全部闭：含 $c$ 的项中除了它还至少有 $a,b$ 的一个，代进 $dc$ 后有重复因子。三次边界正由 $a\wedge b\wedge\tau$ 张成，故 $b_3=4-1=3$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 以 $([a],[b],[\tau])$ 为源基，$([a\wedge b\wedge c],[a\wedge c\wedge\tau],[b\wedge c\wedge\tau])$ 为目标基，三条像依次是零、第一基向量的负值、第二基向量。矩阵为
$$
\begin{pmatrix}0&-1&0\\0&0&1\\0&0&0\end{pmatrix},
$$
秩为二，核为 $[a]$ 张成的一维空间。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 两项都是闭形式，且 $(\omega')^2=2a\wedge b\wedge c\wedge\tau$ 处处非零，故为辛形式。三条像依次是 $[a\wedge b\wedge c]$、$-[a\wedge b\wedge\tau]=0$、$[b\wedge c\wedge\tau]$。第一与第三独立，核是 $[b]$ 的直线。换辛形式让核从 $a$ 方向移到了 $b$ 方向，失败的维数在这两例却相同。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 四环面的 de Rham 上同调由四个坐标的平移不变一形式及其外积表示，常系数子复形的微分为零，并计算全部上同调。因此乘以 $\omega_0$ 在这些代表上就是外代数中的线性 Lefschetz 同构，降到 $H^1\to H^3$ 仍是同构。Kodaira–Thurston 的不变形式也是一组全局余标架，但 $dc=-a\wedge b$ 非零，产生了使某个非零乘积变为边界的额外机制。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** $dt(X)=0$、$\alpha(X)=1$，故 $\iota_X(\alpha\wedge dt)=dt$，符合动量约定。对 (32.1) 求导，$d(\pi^*\omega_t)$ 的时间项是 $dt\wedge\pi^*(\partial_t\omega_t)$；后一项的时间导数再与 $dt$ 外积消失，而水平导数给 $\pi^*(c+d\eta_t)\wedge dt=dt\wedge\pi^*(c+d\eta_t)$。所以闭性给 $\partial_t\omega_t=-c-d\eta_t$，去掉恰当项并积分得 (32.2)。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** $\widetilde c=c+d\gamma$。为了保留同一 $\beta_t$，必须取 $\widetilde\eta_t=\eta_t-\gamma$。因此 $\widetilde c+d\widetilde\eta_t=c+d\eta_t$，逐点导数相同；曲率代表之差为恰当形式，上同调斜率也完全一样。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 生成元是 $\partial_\theta$，收缩得 $dt=d\mu$。水平限制正好是底面形式的拉回，各 $\omega_t=\omega_B$。连接可取 $d\theta$，曲率为零，密度为常数 $\int_B\omega_B^{n-1}/(n-1)!$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 这是半径 $\sqrt{t/\pi}$ 的实四维球，标准辛体积就是欧氏体积，等于 $\pi^2(t/\pi)^2/2=t^2/2$。在 $t>0$ 的密度是 $t$。圆在非零坐标对上自由，(32.3) 适用，所以该水平值的约化曲面面积就是 $t$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 四维时底面为二维，密度是 $\int_B\omega_t=7-2(t-t_0)$。一张非空紧辛曲面具有严格正面积，因此这条正则自由区间不能包含 $t=t_0+7/2$ 这个零点；该线性式只在相应约化结构存在的区间内有效。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** $f(t)=t/2$（$0<t<a$），$f(t)=a-t/2$（$a<t<2a$），其余为零。最大值在 $t=a$，值 $a/2$；左右斜率为 $1/2,-1/2$，所以右减左为 $-1$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 第一段为 $t/6$，$0<t<2a$，其积分为 $a^2/3$。第二段为 $(3a-t)/3$，$2a<t<3a$，其积分为 $a^2/6$。相加得到 $a^2/2$，两段在中点壁的同一高度是 $a/3$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 换成 $t=x+y$ 与 $y$，Jacobian 为一，$0<t<a$ 上有 $0\le y\le t$，密度为 $t$，其余为零。在 $t=a$ 的原像对应三角形的一条边，辛体积为零，所以没有原子；尽管密度在端点的内侧极限为 $a$。$s=r$ 会使原来两个高动量顶点合并到同一水平，(33.1) 的第二段长度为零且含 $s-r$ 作分母，不能直接代入。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 射影点稳定当且仅当所有非零坐标的相位相同。三对分别须使 $r\theta,(s-r)\theta,s\theta$ 为整数，所以稳定子阶分别为 $r,s-r,s$。若三坐标都非零，则同时要求 $r\theta,s\theta$ 为整数，互素性使稳定子平凡。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 在 $z_1\ne0$ 图中，除以同一个相位 $e^{-2\pi i r\theta}$，使 $z_0/z_1$ 的权成为 $-r$，$z_2/z_1$ 的权成为 $s-r$。两权乘积的倒数是 $-1/(r(s-r))$，确等于右斜率减左斜率。在本章中这一关系是由射影三角形的具体切片算出的；一般流形可能有多个固定分支或更高维的固定集合，不能靠这一个二维切片推出其壁公式。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** $\operatorname{sgn}S=1-1=0$，故 $\tau=0$。按 (34.2) 前的换元，三元型由 $u\cdot v$ 和 $-z^{\mathsf T}Sz$ 两部分组成。前者正负各三个方向，后者正负各一个并含一维核，因此三元二次型正、负、零惯性数依次为 $4,4,1$。这里 $\tau=0$ 不等于二次型为零。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 依次差为 $0-(-2)=2$、$3-0=3$ 与 $-2-3=-5$，符号差依次为 $1,1,-1$，总量为一。循环置换只改变三项排列，仍为一；交换最后两张所得三个差的符号恰整体反向，总量为负一。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** $B-A$ 是秩一的半正定矩阵，符号差一；$C-B=\begin{pmatrix}1&1\\1&1\end{pmatrix}$ 仍秩一半正定，符号差一；$A-C=-C$ 负定（$C$ 的首个主子式二，行列式一），故符号差负二。总量为零。两份半正定差矩阵有一维核，所以 $L_A,L_B$ 不横截，$L_B,L_C$ 也不横截；$L_C,L_A$ 因差矩阵可逆而横截。这验证了公式可以在包含零方向的情形直接使用。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** $N_t$ 对任意有限实 $t$ 都与竖直平面 $N$ 横截；与 $H$ 的交非零当且仅当 $t=0$。和第三张图的交空间同 $\ker(\operatorname{diag}(2,-1)-tI)$，因此又排除 $t=2,-1$。全部坏值为 $0,2,-1$，可如取 $t=1$，得到所需共同横截 Lagrange 补空间。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 在共同图坐标中，两两横截说明三份差矩阵都是 $n$ 阶可逆实对称矩阵，任一符号差 $p-q=n-2q$ 与 $n$ 同奇偶。因此三项符号差相加仍同 $n$ 奇偶。选三张图矩阵 $0,I,2I$，三个差分别为 $I,I,-2I$，符号差为 $n,n,-n$，得到 $\tau=n$；而交换任意两张又给 $-n$，故一般范围 $|\tau|\le n$ 的两端都可达。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 用三个斜率差的符号求和，依次有 $\tau(1,-1,2)=-1$，$\tau(0,-1,2)=-1$，$\tau(0,1,2)=1$，$\tau(0,1,-1)=1$。四点式左侧为 $-1-(-1)+1-1=0$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 整个路径都写在同一个竖直补空间的图中。$t=-1$ 时三对角元均为负，读数 $-3$；$t=1$ 时前两元正、末元负，读数 $1$。故 $\mu_{\rm sig}=(1-(-3))/2=2$。中间 $t=0$ 的三次项有非正则穿越，第三个对角元又在 $t=\pm1/2$ 各穿越一次、净效应为零。端点符号差仍然正确处理了这些中间变化。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** $S(-1)$ 的读数零，$S(0)$ 含一个零特征值及一个正特征值，读数一，$S(1)$ 的读数二。两段局部贡献分别为 $(1-0)/2=1/2$、$(2-1)/2=1/2$，总指标是一。中间分点不必横截，因为它的那份签名在两段中带相反号，最终消掉。整个路径的端点仍横截，所以得到整数。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 对每次正向半圈，只有第一坐标线的一处水平穿越。在邻近穿越的图中其斜率从负到正，其他各项恒定，符号差增二，贡献一；负向半圈则贡献负一。拼接 $k$ 次带符号半圈，(35.3) 总值为 $k$。相位平方在第一坐标的辐角净增为 $2k\pi$，固定其余坐标只给常数因子，绕数也为 $k$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 对竖直补空间，由 (34.2) 有 $\sigma_N=\operatorname{sgn}t=1$。斜率一的补空间也始终横截参考平面及该段路径，用 (34.3) 得 $\tau(L_0,L_1,L_t)=\operatorname{sgn}1+\operatorname{sgn}(t-1)+\operatorname{sgn}(-t)=1+1-1=1$，因此 $\sigma_{N'}=-1$。两读数始终差二，但从 $t=2$ 到 $t=3$ 的读数变化均为零。这说明不同补空间可以改变局部读数的绝对值，却不会改变该段的 Maslov 贡献。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 初始核由前两坐标组成，穿越型 $\operatorname{diag}(1,-1)$，签名零；终点签名为一，起点签名也为一，故指标 $(1-1)/2=0$。改为 $S(t)=\operatorname{diag}(t,t,1)$ 时初端穿越型正定二维，签名二；初端贡献一。图方法给终点签名三、起点签名一，半差为一。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** $\pi/3$ 没有内部穿越，初端正贡献一，指标一。$7\pi/2$ 内部恰过一次 $2\pi$，初端一加内部二为三。$-\pi/3$ 没有内部穿越，初端负贡献 $-1$。$-5\pi$ 内部过 $-2\pi,-4\pi$ 两次，每次贡献 $-2$，与初端 $-1$ 相加为 $-5$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 旋转块总角 $5\pi$，按 (36.3) 得指标 $2\lfloor5/2\rfloor+1=5$；双曲块指标零。因此直和指标为五。旋转块末端为 $-I_2$ 无特征值一；双曲块末端特征值 $e^2,e^{-2}$ 也都不等于一。整个终点非退化，故定义可用。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 考虑固定端点同伦 $R(\phi[(1-s)t^3+st])$，$0\le s\le1$。初端始终为 $I$，末端始终为 $R(\phi)$ 且非退化。到 $s=1$ 的直旋转指标一，故原路径也有指标一。原路径初端一阶导数为零，穿越型退化；正则公式假设未成立，在该型上计算签名零不是原指标的合法计算。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 若固定辛矩阵为 $B$，则 $A'(t)=BA(t)B^{-1}$ 的图等于 $(B\oplus B)\Gamma_{A(t)}$。后者是在 $-\omega\oplus\omega$ 下的辛变换，且保持参考对角线。三元符号差在同时辛变换下不变，故把原细分的各补空间也作这一变换，局部读数与半差均不变。又 $\ker(A'-I)=B\ker(A-I)$，各时刻交维数相同；特别保持起点全交叠及终点横截。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** $C=\operatorname{diag}(1/2,-1/2)$，故

$$
S(A)=2JC=\begin{pmatrix}0&-1\\-1&0\end{pmatrix}.
$$

特征值为一及负一，签名零。路径 $A(t)=\operatorname{diag}(3^t,3^{-t})$ 各时刻正特征值，故从不经过负一；终点没有特征值一。由 (37.2) 指标为零，与上一章正双曲块的初端半符号差计算相同。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 令 $C_0=-JS_0/2$，它与实反对称矩阵 $-S_0^{1/2}JS_0^{1/2}/2$ 相似。后者特征值纯虚，故前者不可能有实的正特征值 $1/t$；所有 $I-tC_0$（包括 $t=0$）可逆。于是 $A(t)=(I+tC_0)(I-tC_0)^{-1}$ 为辛路径且 $A(t)+I$ 可逆。$S_0$ 可逆保证终点无特征值一，且全正签名四，故指标为二。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 二维 $C_0=-JS_0/2=\operatorname{diag}(-2,2)$，故 $I-tC_0=\operatorname{diag}(1+2t,1-2t)$。在 $t=1/2$ 处第二个分母为零，Cayley 逆图不能成为有限矩阵。虽然 $t=1$ 时两个分母都非零，仍不能将穿过奇点的插值当作连续辛路径。这说明终点 Cayley 矩阵有定义不保证整段都位于这张图内。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 正双曲块的 $\det(I-A)=(1-2)(1-1/2)=-1/2<0$，在 $n=1$ 时 (37.3) 给 $(-1)^\mu=+1$，指标偶；例如上一章的正双曲直伸缩路径指标零。负双曲块的 $\det(I-A)=(1+2)(1+1/2)=9/2>0$，故指标奇。正小角旋转的指标一，也满足末端 $\det(I-R(\phi))=2-2\cos\phi>0$ 和相同奇偶。它们的动力学并不因此相同；公式只判断指数奇偶。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 按 (36.3)，$R(\pi t/3)$ 指标一，$R(7\pi t/3)$ 指标三，差二。两条路径的末端旋转矩阵一样，$\det(I-A)=2-2\cos(\pi/3)=1$。因此 (37.3) 对两条路径都给 $(-1)^\mu=-1$，只说明指标均为奇数，无法读出多出的完整一圈。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 在 $\omega_0=dq\wedge dp$ 的约定下，$\omega_0(w,\cdot)=w_q\,dp-w_p\,dq=\tfrac13dp+\tfrac14dq$。由 (38.5) 这就是缩放同位的实通量代表，其两个坐标周期分别为 $1/4,1/3$，并非整数，故终点不属于 Hamilton 群。实际上 $\phi$ 就是以此位移的平移映射。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** $\|Dw\|_\infty=2\pi|a|<2$，且 $\|w\|_\infty=|a|<1$。中点一形式为 $a\sin(2\pi p)\,dp=d[-a\cos(2\pi p)/(2\pi)]$，生成函数全局周期。由 (38.1)，初始中点关系为 $x_q=m_q-a\sin(2\pi m_p)/2,x_p=m_p$，终点为 $y_q=m_q+a\sin(2\pi m_p)/2,y_p=m_p$。故消去中点得到 $(q,p)\mapsto(q+a\sin(2\pi p),p)$，为保辛且 Hamilton 的环面剪切。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 此时同样有 $\|Dw\|_\infty<2$，所以图的初点和终点坐标都能建立全局微分同胚。然而 $\alpha=a\sin(2\pi q)dp$，故 $d\alpha=2\pi a\cos(2\pi q)\,dq\wedge dp$，不是零形式。按 (38.3) 该图给一般环面微分同胚而非保辛变换。小导数只保证图坐标合法，不自动保证辛条件。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 无穷小辛条件给 $\omega_0((I-B)a,v)=\omega_0(a,(I+B)v)$，令 $a=(I-B)^{-1}w$ 立得所需恒等式。并且展开 $\omega_0((I\pm B)v,(I\pm B)z)$，交叉项 $\pm[\omega_0(Bv,z)+\omega_0(v,Bz)]$ 为零，两个符号得到相同值。用 $v=(I-B)^{-1}v',z=(I-B)^{-1}z'$ 即得 $(I+B)(I-B)^{-1}$ 保持 $\omega_0$；因为 $\omega_0$ 非退化，保持它的方阵必可逆，所以确为辛矩阵。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 零提升的缩放同位恒定为恒等，$\alpha=0$，实通量及模格读数全零，路径为 Hamilton。整位移提升 $w=(1,0)$ 给 $\alpha=dp$，缩放路径为 $(q,p)\mapsto(q+s,p)$，实通量 $[dp]\ne0$，但模整数格读数为零，终点仍恒等且属于 Hamilton 群；该平移回路本身不是 Hamilton 路径。因为 $\|w\|_\infty=1$ 不满足严格式 $\|w\|_\infty<1$，所以不能用 (38.6) 判定这一提升的 $\alpha$ 应正合。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 临界点为 $(0,0),(0,1/2),(1/2,0),(1/2,1/2)$。Hessian 在坐标零处给负项，在半处给正项，故四点 Morse 指标依次为二、一、一、零。由 (39.6)，其 Conley–Zehnder 指标依次为一、零、零、负一；由 (39.7)，局部符号依次为正一、负一、负一、正一。全部四个固定点的符号和为零，数目恰达到二维下界四。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 这里 $2n=4$，Betti 数按指数零到四为 $1,4,6,4,1$。由生成函数非退化性对应及 Morse 不等式，各指数的不动点数至少为相应数目，总数至少 $1+4+6+4+1=16$。第 39.2 节的分离余弦函数给精确达到这些下界的一个小图实例。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，所以 $W=\begin{pmatrix}0&-1/2\\-1/2&0\end{pmatrix}$。由 (39.2)，
$$
D\phi=\begin{pmatrix}17/15&-8/15\\-8/15&17/15\end{pmatrix}.
$$
该矩阵特征值为 $5/3,3/5$，从而 $\det(I-D\phi)=(1-5/3)(1-3/5)=-4/15<0$，局部符号负一。Hessian 一正一负，Morse 指标一，辛维数参数 $n=1$，故缩放路径的 Conley–Zehnder 指标为零。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** $dF=-2\pi\varepsilon\sin(2\pi q)dq$，故不动点集是两条圆 $\{q=0\}\cup\{q=1/2\}$，其中 $p$ 任意。Hessian 在 $p$ 方向始终为零，故对应 $D\phi-I$ 有非零核，每个不动点均退化。生成函数不是 Morse 函数，不能使用孤立非退化临界点的逐指数 Morse 数；这里有整条固定圆，无需这种计数也知不动点存在。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 非退化使 $W$ 可逆，而 $\|W\|<2$ 使 $I-sW/2$ 对 $0\le s\le1$ 可逆。因此 $A(s)-I=sW(I-sW/2)^{-1}$ 对所有 $s>0$ 可逆，无内部或终端穿越。初端 $\dot A(0)=W$，穿越型 $\omega_0(v,Wz)=-\omega_0(Wz,v)=-H(z,v)=-H(v,z)$。故初端半签名为 $(2j-2n)/2=j-n$。代入 $n=3,j=4$ 得 Conley–Zehnder 指标一，局部符号 $(-1)^4$ 为正一。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** Hamilton 方程给 $\dot p=0,\dot q=H'(p)$，所以 $P=p,Q=q+hH'(p)$（覆盖坐标）。混合坐标中的 $y_s=(q+sH'(P),P)$，$H(y_s)=H(P)$，相应生成函数是 $F(q,P)=hH(P)$。因此 $p=P+0$、$Q=q+hH'(P)$，完全重现短段流。取时长足够短便满足章节的小导数条件；此剪切例子的混合坐标实际上对任意时长仍然存在。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** $\mathcal Q=\xi_1\eta_1+(\xi_2-\xi_1)\eta_2$，按题目顺序的 Hessian 为

$$
\begin{pmatrix}
0&0&1&-1\\
0&0&0&1\\
1&0&0&0\\
-1&1&0&0
\end{pmatrix}.
$$

非对角块可逆，所以秩四。差分变量 $\zeta_1=\xi_1,\zeta_2=\xi_2-\xi_1$ 化为 $\zeta_1\eta_1+\zeta_2\eta_2$，每对变量经和差变换各给一个正、一个负方向。故两正两负，零指数为零。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 第零段给 $q_1=q_0,p_1=p_0+2\pi\varepsilon\sin(2\pi q_0)$；第一段给 $p_2=p_1,q_2=q_1-2\pi\varepsilon\sin(2\pi p_2)$。覆盖闭合要求 $p_2=p_0,q_2=q_0$，因此两个正弦均零。模对角格平移恰四条轨道，其初值 $(q_0,p_0)$ 每坐标取零或 $1/2$，此时所有端点相同。设 $a=4\pi^2\varepsilon\cos(2\pi q_0)$、$b=-4\pi^2\varepsilon\cos(2\pi p_0)$，合成导数为 $\begin{pmatrix}1&b\\0&1\end{pmatrix}\begin{pmatrix}1&0\\a&1\end{pmatrix}=\begin{pmatrix}1+ab&b\\a&1\end{pmatrix}$。减恒等后行列式 $-ab\ne0$，四点皆非退化。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 恒等生成函数可取零（加常数不影响作用量的临界点）。由 (40.10) 得作用量仅为相对端点二次型 $\mathcal Q$，它在纤维的唯一临界点是 $\xi=\eta=0$，基底 $x\in T^{2n}$ 任意。因此临界集为整座零截面环面，Hessian 纤维部分非退化、基底方向全零，核维数 $2n$，与 (40.9) 的 $\ker(I-I)$ 一致。非退化性必须在整个作用量变量上检查，而非仅实纤维。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 每短段的 (40.4) 等价于 $x_{i+1}=\widetilde\psi_i(x_i)$，因为混合图坐标与初始坐标由全局微分同胚相连。故其方程组的线性化解正是 $\delta x_{i+1}=D\widetilde\psi_i\delta x_i$。给 $\delta x_0$ 即唯一得到 $\delta x_1,\delta x_2$，后者为 $D\widetilde\psi_1D\widetilde\psi_0\delta x_0$。要求 $\delta x_2=\delta x_0$ 等价于 $(D\phi_1-I)\delta x_0=0$；于是周期 Hessian 的核维数正是该线性固定方向维数。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 代入估计 $\|\partial_y S_L\|\ge 2|y|-C_1-cC_0/L$。若 $L=4$ 且 $|y|\ge4$，右边至少为 $8-5-6/4=3/2>0$。原函数的纤维梯度在 $|y|\ge4$ 时也至少为 $8-5=3>0$。球内截断恒一，两函数相同，球外二者均无临界点，故临界集完全不变。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** $Q=u^2-v^2$。第一步 $(u,v)\mapsto((1-s)u,v)$ 保持 $Q\le1$ 与 $Q\le-1$，将对收缩为 $(\mathbb R,\{v:|v|\ge1\})$。第二步保持 $|v|\le1$ 不动，对 $|v|>1$ 令 $v\mapsto [(1-s)|v|+s]\operatorname{sgn}v$，它保持外部集合并在终点压到两端点 $\{-1,1\}$。得到 $([-1,1],\{-1,1\})$，其相对同调在次数一为 $\mathbb Z$（可由长正合列中 $H_0(S^0)=\mathbb Z^2\to H_0(D^1)=\mathbb Z$ 的一维核得到），其余为零。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** $n=1,N=4$ 时 $r=3$，环面 $T^2$ 的 Betti 数 $1,2,1$ 搬到实指标三、四、五，得 $c_3\ge1,c_4\ge2,c_5\ge1$。相对 Betti 数只在这三个次数分别为 $1,2,1$，其他全零。插入恒等短段后 $N=5,r=4$，这三个下界随之变成 $c_4\ge1,c_5\ge2,c_6\ge1$，总数下界仍四；相对同调统一平移反映多增加了一对正负实二次变量，而未改变原周期轨道。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 取 $S(y)=y^2+\sin(y^3)$，扰动模长不超过一，但其导数为 $3y^2\cos(y^3)$。当 $y_k=(2k\pi)^{1/3}$ 时，$S'(y_k)=2y_k+3y_k^2>0$；在 $z_k=((2k+1)\pi)^{1/3}$ 处 $S'(z_k)=2z_k-3z_k^2<0$（充分大的 $k$）。故每个这样的相邻区间有导数零点，且这些区间逃向无穷远。有界函数值本身不能保障梯度由二次项主导。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 驻点方程为 $df(x)=0$、$2u=0$、$-2v=0$，故临界点恰为 $(x,0,0)$，其中 $x$ 是 $f$ 的临界点。Hessian 为 $\operatorname{Hess}f\oplus2I_r\oplus(-2I_r)$；若 $f$ 在 $x$ 的指标是 $k$，总指标就是 $k+r$，且完全非退化。相对同调 (41.6) 将 $H_k(T^{2n})$ 移到次数 $k+r$，因此离散指标平移在此模型中就是显式的 $r$ 个负纤维方向。普通环面 Morse 不等式与相对计数逐项一致。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 依 $(q_1,q_2,p_1,p_2)$ 顺序，$X_a=(q_1,q_2,-p_1,-p_2)$、$X_b=(-q_2,q_1,-p_2,p_1)$。这两个线性向量场的矩阵分别为 $\operatorname{diag}(I_2,-I_2)$ 和 $\operatorname{diag}(J,J)$，其中 $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$，两者矩阵交换故 Lie 括号零。两份复坐标流分别使 $\bar zw$ 乘 $e^te^{-t}=1$ 或 $e^{-i\theta}e^{i\theta}=1$，所以实部、虚部 $a,b$ 都守恒。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** $w=c/\bar z=(1+2i)e^{i\pi/4}$。联合两流后 $z'=2e^{3\pi i/4}$、$w'=(1+2i)e^{3\pi i/4}/2$；于是 $\bar z'w'=1+2i$，与初值相同。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 在 $w=0,z\ne0$ 时 $dF(\delta z,\delta w)=\bar z\,\delta w$，对 $\delta w$ 为实可逆复数乘法，故秩二，核为 $\delta w=0$（自由变化 $\delta z$），正好是相应 $z$ 平面的切空间。这一处是正则点，原点处 $dF=0$ 秩零；整个零值纤维因包含原点而是奇异纤维，但不意味着每点临界。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** $|c|=1$，内侧 $|z|=1/2$，外侧 $|z|=2$，伸缩时间 $\log4$。内侧自然角 $\phi=\theta+\pi/2$，沿 $a$ 流不改 $\theta$，所以到外侧比内侧自然角少 $\pi/2$；再用 $b$ 流转过 $\pi/2$ 恰抵消。$a=\Re c=0$、$b=\Im c=1$，通过路径积分 $a\ell+b\alpha=\pi/2$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 在该圆上 $|z|=\sqrt{|c|}$，而 $|w|=|c|/|z|=\sqrt{|c|}$，故每点环境欧氏平方范数 $|z|^2+|w|^2=2|c|$，一致趋零。$dx=0$，角正向走一圈积分 $2\pi b$，因为 $b=\Im c\to0$ 所以趋零。这是随纤维奇异化而消失的一条显式闭圆。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** $\bar z'=\varepsilon^2/w$，乘 $w'=cw/\varepsilon^2$ 恰得 $c$。若 $z=0,|w|=\varepsilon$，有 $c=0$，输出 $(w,0)$。逆公式 $w=\varepsilon^2/\bar z'$，$z=\bar c/\bar w=z'^2\bar w'/\varepsilon^2$（因为 $\bar c=z'\bar w'$）。当 $z'\ne0$ 时分母非零，即使 $w'=0$ 仍全部光滑，所以映射延伸至两份零纤维圆周附近。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 记 $r_c^2=a^2+b^2$，则 $d\ell\wedge da=(b/r_c^2)da\wedge db$，$d\alpha\wedge db=-(b/r_c^2)da\wedge db$。在 $dx'\wedge da+d\theta'\wedge db$ 中新增的两项抵消，故变换保辛。另一方面
$$
a\,d\ell+b\,d\alpha
=\frac{-a^2 da-ab\,db-b^2 da+ab\,db}{r_c^2}=-da.
$$
所以变换后的 $\lambda$ 拉回等于 $\lambda-da$，虽外微分不变，但局部一形式本身并未精确保持；求作用的原始函数时须区分这一差。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** $|c|=\sqrt2$、$\ell=\log(4/\sqrt2)$，周期格基为 $\gamma_1=(0,2\pi)$ 和 $\gamma_2=(\log(4/\sqrt2),\pi/4)$。正向三圈后第一向量不动，第二的角项增加 $6\pi$，即 $\gamma_2+3\gamma_1$；对应第二协向量从 $\ell da+(\pi/4)db$ 变为原协向量加 $6\pi db$，等于增加三份第一协向量。伸缩时间不随底绕圈而改变。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 反向绕行使 $\alpha$ 减 $2\pi$，矩阵为 $M^{-1}=\left(\begin{smallmatrix}1&-1\\0&1\end{smallmatrix}\right)$。交换基顺序由 $P=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ 表示，新的矩阵为 $P^{-1}M^{-1}P=\left(\begin{smallmatrix}1&0\\-1&1\end{smallmatrix}\right)$。两个矩阵是共轭表示，不是不同的拓扑现象。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** $|I_1|\le2\pi|c|$，$|I_2|\le |c|(|1+\log(\varepsilon^2)|+|\log |c||+\pi)$，二者趋零。沿 $c=a>0,b=0$ 选通常辐角零，$I_2=a(1+\log(\varepsilon^2/a))$，其关于 $a$ 的导数 $\log(\varepsilon^2/a)$ 趋于正无穷。即使其他实值辐角分支在正实轴取 $2\pi k$，因 $b=0$ 不影响这一导数。连续函数的值趋向零并不控制差商或微分的有界性，这正是 $I_2$ 连续但在此分支下无光滑作用坐标延拓的一个具体见证。

</div>

## 第四十四章

[回到本章习题](44_symplectic_polar_decomposition_and_paired_squeezes.md#习题)

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

位置乘四、动量除以四，两者的辛配对乘数为一；直接算 $S^{\mathsf T}JS=J$ 也是同一结论。这里 $S$ 已对称正定，所以 $P=S$、$Q=I$，奇异值为 $4,1/4$。$P^{1/2}=\operatorname{diag}(2,1/2)$ 的乘积仍为一，故保辛。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$S^{\mathsf T}S=\begin{pmatrix}1&b\\b&1+b^2\end{pmatrix}$，迹为 $2+b^2$、行列式一。其两个特征值为
$$
             \mu_\pm=\frac{2+b^2\pm |b|\sqrt{b^2+4}}2 .
$$
奇异值是 $\sqrt{\mu_+},\sqrt{\mu_-}$。当 $b\ne0$，两正根互异且乘积为一，所以前者大于一、后者小于一；$b=0$ 时两者都是一。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

由 (44.4)，$S^{\mathsf T}S$ 的迹为 $\sum_i(\lambda_i^2+\lambda_i^{-2})$。每一对至少为二，且只在 $\lambda_i=1$ 时取等。故迹至少为 $2n$；等号时全部奇异值都是一，对称矩阵 $S^{\mathsf T}S$ 因而就是单位阵，即 $S$ 正交。反过来正交显然取等。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

第一位置轴特征值为二，$-J$ 送它到第一动量轴（特征值 $1/2$）。第二位置轴与第二动量轴同属特征值一的二维空间，是第二对。一般地，特征值一的空间对 $J$ 不变，而 $J^2=-I$ 使 $v,Jv$ 对任一非零实 $v$ 线性独立；在这个配对平面的正交补可继续同样分解，所以中性空间的维数为偶数。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

$P^t$ 根据 (44.2) 保辛，且 $Q$ 保辛，故 $QP^t$ 保辛。$S_0=Q$、$S_1=S$；因左边的 $Q$ 正交，奇异值就是 $P^t$ 的正特征值，按配对为 $\lambda_i^t,\lambda_i^{-t}$。当 $t$ 从一降到零，各对都连续变回一。

</div>

## 第四十五章

[回到本章习题](45_compatible_complex_structures_and_symplectic_positive_interpolation.md#习题)

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$\mathcal I=\begin{pmatrix}0&-a^{-1}\\a&0\end{pmatrix}$，直接相乘得 $\mathcal I^2=-I$，且 $J\mathcal I=M$。在新尺度里，欧氏单位位置轴长 $\sqrt a$，欧氏单位动量轴长 $1/\sqrt a$；$a>1$ 时位置轴较长，$a<1$ 时动量轴较长，等于一时两轴等长。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

算术平均是 $(a+a^{-1})I/2$；若 $a\ne1$，其行列式 $((a+a^{-1})/2)^2>1$，且直接代入 $MJM$ 也不等于 $J$。在幂插值中 $K=\operatorname{diag}(a^{-2},a^2)$，所以 $K^{1/2}=\operatorname{diag}(a^{-1},a)$，与两个 $M_0^{1/2}$ 相乘后恰为 $I$，仍相容。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

$S$ 与 $\mathcal I_0=-J$ 交换即 $SJ=JS$。因此 $J=S^{\mathsf T}JS=S^{\mathsf T}S J$，右乘 $J^{-1}$ 得 $S^{\mathsf T}S=I$。反过来，若还知道 $S$ 正交，则在 $S^{\mathsf T}JS=J$ 左乘 $S$ 得 $JS=SJ$，即保持参考复结构。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

$\Sigma=M^{-1}$ 仍正定保辛，$\det\Sigma=1$。若两边缘方差是 $a,b$，协方差为 $c$，则 $ab-c^2=1$，所以 $ab=1+c^2$，非零相关时严格大于一。例如 $\Sigma=\begin{pmatrix}1&1\\1&2\end{pmatrix}$ 正定且行列式一，在二维就是保辛的，两个边缘方差的积为二。这和主轴方差的积为一不矛盾，因为坐标轴不必是主轴。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

由保辛等式得 $JS=S^{-\mathsf T}J$。因此
$$
       J(S\mathcal I S^{-1})=S^{-\mathsf T}J\mathcal I S^{-1}
                                             =S^{-\mathsf T}MS^{-1}.
$$
取逆得到 $SM^{-1}S^{\mathsf T}$。另一方面，若初始中心高斯协方差为 $M^{-1}$，则 $z\mapsto Sz$ 后的协方差正是 $\mathbb E[(Sz)(Sz)^{\mathsf T}]=SM^{-1}S^{\mathsf T}$，与尺子变换完全一致。

</div>
