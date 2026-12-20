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
