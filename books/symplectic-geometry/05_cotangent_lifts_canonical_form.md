# 第五章　余切提升与典范一形式

在一条半直线上，位置可以记作 $q>0$，也可以记作 $Q=q^2$。两种记法描述的是同一个运动，但速度分量不一样：原来记作 $\dot q$，现在就要记作 $\dot Q=2q\dot q$。假设还有一个系数 $p$，用来给速度一个线性的读数 $p\dot q$。如果把 $p$ 原样搬到新坐标里，在 $q=2$ 处，同一个非零读数就会被放大四倍。点和运动都没变，变的只是刻度。为什么这个系数不能照搬？

问题在于，真正要搬过去的不是孤零零的一个数，而是一个作用在速度上的线性函数，也就是协向量。余切丛把每个点和该点的所有协向量放在一起。在这个空间里，即使没有选定度量，也能写出一个一形式，把「用当前的协向量读取底点的速度」这件事记录下来。

## 5.1 典范一形式读的是底点的速度

余切丛上的点记作 $z=(q,p)$，其中 $q\in M$，而 $p\in T_q^*M$，是 $T_qM$ 上的线性函数。现在取一个余切丛上的切向量 $V\in T_z(T^*M)$。它既可能包含底点的变化，也可能包含协向量的变化。不能直接写 $p(V)$：$p$ 接受的是 $M$ 上的切向量，不是 $T^*M$ 上的切向量。要先把 $V$ 投影到底空间。

**定义 5.1（典范一形式）。** 设 $M$ 为有限维光滑无边界流形，$\pi_M:T^*M\to M$ 为投影，$\pi_M(q,p)=q$。对每个 $z=(q,p)\in T^*M$ 和每个 $V\in T_z(T^*M)$，定义
$$
(\theta_M)_z(V)=p\bigl(D_z\pi_M\,V\bigr).
$$
由此得到的 $\theta_M$ 称为 $T^*M$ 的典范一形式。本章用 $D$ 表示映射的微分，用 $d$ 表示外微分，并取 $\omega_M=-d\theta_M$。

如果 $z(t)=(q(t),p(t))$ 是余切丛中的光滑曲线，链式法则给出 $D\pi_M\,\dot z(t)=\dot q(t)$。因此 $\theta_M$ 在 $\dot z(t)$ 上的值正是 $p(t)(\dot q(t))$。即使协向量本身也在变，读数仍只用它当下的值，不用它的变化率。

**命题 5.2（坐标表达式与非退化性）。** 设 $M$ 是 $n$ 维光滑无边界流形。在底空间的局部坐标 $q^1,\ldots,q^n$ 中，把协向量写成 $p=\sum_i p_i\,dq^i|_q$，得到余切坐标 $(q^1,\ldots,q^n,p_1,\ldots,p_n)$。典范一形式 $\theta_M$ 是光滑的，且
$$
\theta_M=\sum_{i=1}^n p_i\,dq^i,
\qquad
\omega_M=\sum_{i=1}^n dq^i\wedge dp_i.
$$
二形式 $\omega_M$ 在整个 $T^*M$ 上闭且非退化，因而是辛形式。

**证明。** 在余切丛上仍用 $q^i$ 表示 $q^i\circ\pi_M$。由定义 5.1 和链式法则，
$$
p(D_z\pi_M\,V)
=\sum_i p_i\,d(q^i\circ\pi_M)_z(V).
$$
这给出 $\theta_M$ 的坐标表达式，也证明了它的光滑性。由 $d^2=0$，
$$
d\theta_M=\sum_i dp_i\wedge dq^i,
\qquad
d\omega_M=-d^2\theta_M=0.
$$
交换楔积中的两个一形式会变号，所以 $-d\theta_M=\sum_i dq^i\wedge dp_i$。为检查非退化性，在任一点写
$$
U=\sum_i\left(u^i\frac{\partial}{\partial q^i}
              +v_i\frac{\partial}{\partial p_i}\right).
$$
用上面的表达式计算，$\omega_M(U,\partial/\partial p_j)=u^j$，而 $\omega_M(U,\partial/\partial q^j)=-v_j$。若 $\omega_M(U,W)$ 对所有 $W$ 都为零，则所有 $u^j,v_j$ 都为零，故 $U=0$。当 $n=0$ 时，切空间只有零向量，非退化条件仍成立。

在 $p=0$ 的点上，$\theta_M$ 本身为零，但 $\omega_M$ 并不退化。外微分不只看一形式在这一点的取值，还看系数怎样在附近变化；这里变化的正是系数 $p_i$。

两个符号约定要配套使用。本章在 $\omega_M=-d\theta_M$ 的约定下，用 $\iota_{X_H}\omega_M=dH$ 定义光滑函数 $H:T^*M\to\mathbb R$ 的哈密顿向量场，其中 $(\iota_{X_H}\omega_M)(V)=\omega_M(X_H,V)$。把 $V$ 分别取为 $\partial/\partial p_i$ 和 $\partial/\partial q^i$，由命题 5.2 的配对计算得到 $\dot q^i=\partial H/\partial p_i$、$\dot p_i=-\partial H/\partial q^i$。

## 5.2 微分同胚怎样带走协向量

设底点由 $q$ 送到 $f(q)$。速度可以用 $D_qf$ 送过去，协向量却不能直接照此办理：目标协向量 $P$ 必须能读取 $T_{f(q)}N$ 中的速度，而手里的 $p$ 只能读取 $T_qM$ 中的速度。做法是先把目标速度送回去，再用 $p$ 读取。当 $f$ 是微分同胚时，每个目标速度都有唯一的原像。

**定义 5.3（余切提升）。** 设 $M,N$ 为有限维光滑无边界流形，$f:M\to N$ 是微分同胚，即 $f$ 是光滑双射且 $f^{-1}$ 也光滑。定义沿 $f$ 向前的余切提升 $\widehat f:T^*M\to T^*N$ 为
$$
\widehat f(q,p)=\bigl(f(q),p\circ D_{f(q)}(f^{-1})\bigr).
$$
这里 $D_{f(q)}(f^{-1}):T_{f(q)}N\to T_qM$。等价地，$\widehat f(q,p)=(f(q),P)$ 中的 $P$ 是满足 $P\circ D_qf=p$ 的唯一协向量。注意方向：$\widehat f$ 把余切丛的点从 $M$ 一侧送往 $N$ 一侧，但它在纤维上用的是逆映射的微分。

**命题 5.4（余切提升保持典范形式）。** 设 $M,N$ 为有限维光滑无边界流形，$f:M\to N$ 为微分同胚。则定义 5.3 中的 $\widehat f$ 是微分同胚，逆为 $\widehat{f^{-1}}$，并且
$$
\pi_N\circ\widehat f=f\circ\pi_M,\qquad
\widehat f^*\theta_N=\theta_M,\qquad
\widehat f^*\omega_N=\omega_M.
$$

**证明。** 第一个等式来自定义中的底点 $f(q)$。为检查光滑性，在源和目标的底空间各取一组局部坐标，记 $D_qf$ 的矩阵为 $A(q)$。若把协向量的分量排成列 $\mathbf p,\mathbf P$，则 $P\circ D_qf=p$ 写成 $A(q)^{\mathsf T}\mathbf P=\mathbf p$。矩阵 $A(q)$ 光滑且处处可逆，它的逆矩阵各项是代数余子式与非零行列式之商。因此 $\mathbf P=(A(q)^{\mathsf T})^{-1}\mathbf p$ 光滑，提升也是光滑的。把此结论用于 $f^{-1}$，它的提升同样光滑。链式法则表明 $D_qf$ 和 $D_{f(q)}(f^{-1})$ 的两个乘积分别是各自切空间上的恒等映射。因而两种次序复合这两个提升，都把底点和协向量送回原处。

现在取 $z=(q,p)$ 和 $V\in T_z(T^*M)$，记 $\widehat f(z)=(f(q),P)$。对第一个等式取微分，得到
$$
D_{\widehat f(z)}\pi_N\,D_z\widehat f\,V=D_qf\,D_z\pi_M\,V.
$$
于是由定义 5.1 和 $P\circ D_qf=p$，
$$
\begin{aligned}
(\widehat f^*\theta_N)_z(V)
&=P\bigl(D_{\widehat f(z)}\pi_N\,D_z\widehat f\,V\bigr)\\
&=P\bigl(D_qf\,D_z\pi_M\,V\bigr)\\
&=p(D_z\pi_M\,V)=(\theta_M)_z(V).
\end{aligned}
$$
等式对所有 $z,V$ 成立。最后使用外微分与拉回的基本公式：若 $F:X\to Y$ 光滑、$\eta$ 是 $Y$ 上的光滑微分形式，则 $F^*(d\eta)=d(F^*\eta)$。因此 $\widehat f^*\omega_N=-d(\widehat f^*\theta_N)=-d\theta_M=\omega_M$。

这个证明不必逐项追踪协向量的分量怎样变化。典范一形式只读取投影后的速度；只要新协向量在新速度上给出原读数，整个一形式就保住了。

## 5.3 一维换元时，动量为什么要除以导数

在一维中，一个协向量只需一个分量。若 $q$ 和 $Q$ 是同一段曲线的两套坐标，下面的公式就在两套坐标重叠的区间里使用；若它们是两个区间各自的坐标，同一个公式给出两个余切丛之间的映射。

**命题 5.5（一维换元公式）。** 设 $I,J\subset\mathbb R$ 为非空开区间，$\varphi:I\to J$ 为微分同胚。在 $T^*I$、$T^*J$ 上分别使用坐标 $(q,p)$、$(Q,P)$。对每个 $(q,p)\in T^*I$，提升为
$$
Q=\varphi(q),\qquad P=\frac{p}{\varphi'(q)}.
$$
它把 $P\,dQ$ 拉回为 $p\,dq$，把 $dQ\wedge dP$ 拉回为 $dq\wedge dp$。

**证明。** 对 $\varphi^{-1}\circ\varphi$ 求导可知 $\varphi'(q)\ne 0$。速度分量变成 $\varphi'(q)\dot q$，所以定义 5.3 的配对条件是 $P\varphi'(q)\dot q=p\dot q$ 对所有 $\dot q$ 成立，即 $P\varphi'(q)=p$。把 $Q,P$ 代成 $(q,p)$ 的函数后，
$$
dQ=\varphi'(q)\,dq,\qquad
dP=\frac{1}{\varphi'(q)}\,dp
   -\frac{p\varphi''(q)}{(\varphi'(q))^2}\,dq.
$$
于是 $P\,dQ=p\,dq$。在 $dQ\wedge dP$ 中，含 $dq\wedge dq$ 的项为零，余下两项系数中的导数因子相消，得到 $dq\wedge dp$。分母是 $\varphi'(q)$，不是它的绝对值。若坐标方向反转，非零的速度分量和非零的协向量分量都要变号，读数才不变。

**例题 5.6（半直线上的平方换元）。** 在 $(0,\infty)$ 上取 $Q=q^2$。求余切提升及其逆，并检查只改位置、不改 $p$ 会不会保持辛形式。

**解。** 由命题 5.5，提升为 $(q,p)\mapsto(q^2,p/(2q))$，逆为 $(Q,P)\mapsto(\sqrt Q,2\sqrt Q\,P)$。例如当 $q=2$、$p=3$、$\dot q=1$ 时，新速度分量为 $4$，新协向量分量为 $3/4$，读数仍是 $3$。若改用 $G(q,p)=(q^2,p)$，则
$$
G^*(dQ\wedge dP)=d(q^2)\wedge dp=2q\,dq\wedge dp.
$$
这并不等于整个余切丛上的 $dq\wedge dp$。只改位置确实给出了一个微分同胚，但不是保持辛形式的那个提升。

**反例 5.7（光滑双射不够）。** 映射 $q\mapsto q^3$ 是 $\mathbb R$ 上的光滑双射，但在 $q=0$ 处导数为零。此时配对条件变成 $0\cdot P=p$：若 $p\ne0$，没有解；若 $p=0$，单凭这个条件不能确定 $P$。也不能靠连续性补上这个缺口。在 $q\ne0$ 处，配对条件迫使 $P=p/(3q^2)$。沿 $p=0$ 和 $p=3q^2$ 两条路径趋向 $(0,0)$，目标点分别趋向 $(0,0)$ 和 $(0,1)$。所以在 $(0,0)$ 处连连续延拓也不存在。

## 5.4 保持辛形式不一定保持典范一形式

命题 5.4 是先保持 $\theta_M$，再通过外微分保持 $\omega_M$。反过来，外微分看不见加上去的闭一形式。这不只是两条公式之间的差异：沿每条纤维平移，就能造出保持辛形式却改变典范一形式的映射。

**命题 5.8（沿纤维平移）。** 设 $M$ 为有限维光滑无边界流形，$\alpha$ 为 $M$ 上的光滑一形式。映射 $\tau_\alpha:T^*M\to T^*M$，$\tau_\alpha(q,p)=(q,p+\alpha_q)$，是微分同胚，且
$$
\tau_\alpha^*\theta_M=\theta_M+\pi_M^*\alpha,\qquad
\tau_\alpha^*\omega_M=\omega_M-\pi_M^*(d\alpha).
$$
因此 $\tau_\alpha$ 保持 $\theta_M$ 当且仅当 $\alpha=0$，保持 $\omega_M$ 当且仅当 $d\alpha=0$。

**证明。** 在余切坐标中，$\tau_\alpha$ 给每个 $p_i$ 加上一个关于 $q$ 的光滑函数，逆映射为 $\tau_{-\alpha}$。由于 $\pi_M\circ\tau_\alpha=\pi_M$，由定义 5.1，对 $z=(q,p)$ 处的任意 $V$ 有
$$
(\tau_\alpha^*\theta_M)_z(V)
=(p+\alpha_q)(D_z\pi_M\,V)
=(\theta_M)_z(V)+(\pi_M^*\alpha)_z(V).
$$
由命题 5.4 证明中所用的拉回与外微分公式，取负外微分即得第二式。零截面 $s_0(q)=(q,0)$ 满足 $\pi_M\circ s_0=\operatorname{id}_M$，故对 $M$ 上任意微分形式 $\beta$，有 $s_0^*\pi_M^*\beta=\beta$。因此 $\pi_M^*\alpha$ 为零必须有 $\alpha=0$，而 $\pi_M^*(d\alpha)$ 为零必须有 $d\alpha=0$；反方向都由公式直接给出。

这也回到了第一章的一形式图像判据。设 $M$ 是 $n$ 维光滑无边界流形，$\alpha$ 是其上的光滑一形式。图像由 $s_\alpha(q)=(q,\alpha_q)$ 参数化。由于 $s_\alpha=\tau_\alpha\circ s_0$，它是零截面在微分同胚下的像，因而是一个 $n$ 维嵌入子流形。由命题 5.8 和 $s_0^*\omega_M=0$（在命题 5.2 的坐标公式中，零截面上各 $p_i$ 恒为零），有 $s_\alpha^*\omega_M=-d\alpha$。所以这个半维图像是 Lagrange 子流形，当且仅当 $\alpha$ 闭。

**反例 5.9（保持辛形式却不是余切提升）。** 在 $T^*\mathbb R$ 上取 $\alpha=dq$，则 $\tau_\alpha(q,p)=(q,p+1)$。由命题 5.8，它保持 $dq\wedge dp$，却把 $p\,dq$ 拉回为 $(p+1)\,dq$。命题 5.4 表明它不可能是任何底空间微分同胚的余切提升。也可以直接从零截面看出差别：余切提升把零协向量送到零协向量，这个平移却把它送到了 $dq$。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1** 设 $f:(0,\infty)\to(0,\infty)$，$f(q)=1/q$。写出 $\widehat f$ 及其逆，并在坐标中检验 $\widehat f^*(P\,dQ)=p\,dq$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2** 设 $f:M\to N$、$g:N\to L$ 是有限维光滑无边界流形之间的微分同胚。证明 $\widehat{g\circ f}=\widehat g\circ\widehat f$。再取 $\mathbb R^2$ 上的 $f(x,y)=(x,y+x^2)$ 和 $g(X,Y)=(Y,X)$，计算 $\widehat{g\circ f}(x,y,p_x,p_y)$。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3** 设 $f:M\to N$ 是有限维光滑无边界流形之间的微分同胚，$\alpha$ 是 $M$ 上的光滑一形式。求 $N$ 上的一形式 $\beta$，使 $\widehat f$ 把 $\alpha$ 的图像恰好送到 $\beta$ 的图像。证明两个图像在各自的余切丛中同时是 Lagrange 子流形，或同时不是。若 $\alpha=du$，写出 $\beta$ 的一个原函数。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4** 设 $f:M\to N$ 是有限维光滑无边界流形之间的微分同胚，$F:T^*M\to T^*N$ 是满足 $\pi_N\circ F=f\circ\pi_M$ 的光滑映射。不假定 $F$ 在纤维上线性，也不假定它可逆。证明若 $F^*\theta_N=\theta_M$，则 $F=\widehat f$。若只要求 $F^*\omega_N=\omega_M$，请在 $f:\mathbb R\to\mathbb R$、$f(q)=2q$ 的情形构造反例。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5** 设 $f:M\to N$ 是有限维光滑无边界流形之间的微分同胚，$H:T^*M\to\mathbb R$ 光滑，令 $K=H\circ(\widehat f)^{-1}$。按本章的符号约定取哈密顿向量场 $X_H,X_K$。证明对每个 $z\in T^*M$，
$$
D_z\widehat f\,X_H(z)=X_K(\widehat f(z)).
$$
由此说明 $X_H$ 的积分曲线怎样变成 $X_K$ 的同参数积分曲线。若原曲线在整个 $\mathbb R$ 上有定义，证明两条曲线的正周期集合相同。

</div>
