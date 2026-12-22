# 第九章　连续对称究竟保存了哪个量

两个小车之间只用弹簧连接。在理想平直轨道上，把两个小车一起平移，弹簧所见的长度不变。这和「其中一个小车的动量不变」是两回事：弹簧能交换两车的动量，只有总动量被这项对称保护。平移也并不是唯一情况。下面由作用量直接求出守恒量，最后再看自由粒子的匀速换框架：它使拉格朗日量变了，却只改变作用量的端点。

## 9.1　先在运动方程外面做一次计算

设坐标 $q$ 取在 $\mathbb R^d$ 的开集，记 $v=\dot q$、$p=\partial_v L(t,q,v)$，假设 $L$ 二阶连续可微。考察不改时间的小变换 $q\mapsto q+\epsilon\,\xi(t,q)+o(\epsilon)$，其中 $\xi$ 为光滑向量场。沿曲线的速度变分是 $\delta v=d\xi(t,q(t))/dt=\partial_t\xi+D_q\xi\,v$。因此
$$
\delta L = \partial_q L\cdot \xi+p\cdot\frac{d\xi}{dt}
=\left(\partial_q L-\frac{dp}{dt}\right)\cdot\xi
+\frac{d}{dt}(p\cdot\xi).
\tag{9.1}
$$
这是对任意足够光滑曲线的恒等式，尚未使用轨道满足方程。

**定理 9.1（点变分的 Noether 守恒量）。** 若存在光滑 $B(t,q)$ 使对任意 $(t,q,v)$ 有
$$
\partial_q L\cdot \xi+
p\cdot(\partial_t\xi+D_q\xi\,v)
=\partial_tB+\partial_qB\cdot v ,
\tag{9.2}
$$
则沿每条 Euler–Lagrange 轨道，$J=p\cdot\xi-B$ 恒定。特别地，严格不变时取 $B=0$。

**证明。** 沿轨道对 (9.2) 取值，右侧是 $dB/dt$；(9.1) 第一项由 Euler–Lagrange 方程为零。相减得到 $d(p\cdot\xi-B)/dt=0$。既然 (9.2) 是在所有位置和速度上检查的恒等式，就不需要预先假定守恒性。证毕。

若直接知道有限参数的变换 $q\mapsto\Phi_\epsilon(q)$ 使 $L(t,\Phi_\epsilon(q),D\Phi_\epsilon(q)v)=L(t,q,v)$，只要对参数求导就能得到严格情形。反过来，单独把某函数沿一条已知轨道写成全导数，并不能证明 (9.2)。这里只谈固定时间的点变分；第四章的能量由 $d(p\cdot v-L)/dt=-\partial_t L$ 处理，不能把时间平移直接当作 $\xi=0$ 塞进这个简化版本。原始论证的更一般形式可读 [Noether 论文英译](https://arxiv.org/abs/physics/0503066)。

## 9.2　平移与转动是两种不同的试探

**例 9.2（相对距离势）。** 取
$$
L=\tfrac12m_1|\dot q_1|^2+\tfrac12m_2|\dot q_2|^2-U(q_1-q_2).
$$
同时平移 $q_1,q_2$，位置差与速度都不变。对方向 $a$ 的无穷小平移，$\xi=(a,a)$，所以 $(p_1+p_2)\cdot a$ 恒定。由于 $a$ 任意，总动量向量恒定，而单个动量仍可变化。

**例 9.3（绕平面原点转动）。** 对 $L=\tfrac12m|v|^2-U(|q|)$，位置和速度一起转动后长度都不变。无穷小生成元为 $\xi=(-q_2,q_1)$，故 $J=q_1p_2-q_2p_1$。这只是绕原点的转动守恒；若把势中心挪到 $b$，生成元应绕 $b$，即把 $q$ 换成 $q-b$。

**例 9.4（自由粒子的匀速换框架）。** 对一维 $L=mv^2/2$ 取 $\xi=t$。此时 $\delta L=mv=d(mq)/dt$，所以 $B=mq$，守恒量是 $J=mvt-mq$。有限变换 $q\mapsto q+\epsilon t$ 后，
$$
L(v+\epsilon)-L(v)=\epsilon mv+\tfrac12m\epsilon^2
=\frac{d}{dt}\big(\epsilon mq+\tfrac12m\epsilon^2t\big).
$$
不把端点项扣去，就会得到不守恒的 $mvt$。这正是严格不变和只差全导数之间的实质区别。

## 9.3　同一个量也能在相空间里验算

采用第五章的符号，$\{f,g\}=\partial_q f\cdot\partial_p g-\partial_p f\cdot\partial_q g$。设 $\xi$ 不显含时间，$J(q,p)=p\cdot\xi(q)$。

**命题 9.5（相空间里的生成元）。** 由 $J$ 产生的无穷小相空间变换为
$$
X_J=(\xi,-(D\xi)^{\mathsf T}p).
\tag{9.3}
$$
若 $H$ 在这个方向上不变，即 $DH[X_J]=0$，则 $J$ 沿 Hamilton 轨道守恒，反之亦然（若守恒要求对每个初值成立）。

**证明。** 对 $J$ 分别在 $p,q$ 上求导，得到 $\partial_pJ=\xi$、$\partial_qJ=(D\xi)^{\mathsf T}p$，这正是 (9.3)。另一方面 $DH[X_J]=\{H,J\}$，而沿 $H$ 在时间上的导数是 $\{J,H\}=-\{H,J\}$。若对任意初值的局部轨道守恒，代回初始点可得每一点的方向导数为零。证毕。

以平面转动为例，$D\xi$ 反对称，故 $-(D\xi)^{\mathsf T}p=D\xi\,p$；位置和动量就在相空间中一起转。一般坐标变化不能只动 $q$ 而把 $p$ 原封不动。凡需区分「完整变换」和「计算守恒量的生成元」时，先写下 (9.1) 或 (9.3) 再判断。

## 习题

<div data-mb-exercise="ch09-ex01">

**9.1** 一维两质量通过势 $U(q_1-q_2)=(q_1-q_2)^2/2$ 相连，$m_1=1,m_2=2$。若初始 $q_1=1,q_2=0,v_1=2,v_2=-1$，求总动量并说明单车动量为何不恒定。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 势为 $U(|q-b|)$。从固定中心 $b$ 的平面转动推导守恒量，并在 $b=(1,1),q=(3,1),p=(2,4)$ 时计算它。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 一维 $L=mv^2/2+Fq$，$F$ 为常数。对 $\xi=t$ 找到 $B$ 和 $J$，并用解 $q(t)=q_0+v_0t+Ft^2/(2m)$ 验算。

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 自由粒子的空间缩放 $\xi=q$ 是否满足 (9.2)？证明不能用任意 $B(t,q)$ 消去它的一阶变分，并检查 $qp$ 的导数。

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 对 $H=(|p|^2+\omega^2|q|^2)/2$ 与 $J=q_1p_2-q_2p_1$，用 Poisson 括号检验守恒。若改成各向异性的势 $(\omega_1^2q_1^2+\omega_2^2q_2^2)/2$，求 $\dot J$。

</div>

[习题解答](SOLUTIONS.md#第九章)
