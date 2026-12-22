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
