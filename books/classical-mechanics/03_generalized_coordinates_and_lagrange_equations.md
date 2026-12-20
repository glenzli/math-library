# 第三章　广义坐标与 Lagrange 方程

把一个摆球稍稍抬离最低点，再由静止释放。松手的一刻，摆球的速度是零，但它不会一直停在那里。只要求机械能恒定，却排除不了「永远停在释放位置」的假想运动：在这条轨道上，动能和势能确实都没有变。若直接分解力，可以用两个直角坐标列方程，但这两个坐标受摆长限制，方程里还会出现摆杆的反力。既然说出摆角就足以指出摆球的位置，能不能只用这一个量写出运动规律？

为此，不妨在纸上固定起止时刻和两端位置，只稍微改动中间的走法。这里的改动不是给摆球施加一个小推力，而是拿另一条候选轨道来比较。每条轨道都对应一个积分。真正要找的是：哪条轨道在任意这种改动下，都没有一阶的积分变化？

## 坐标怎样进入动能

在直线上重新给位置编号，若写成 $x=X(q)$，实际速度就是 $X'(q)\dot q$，而不是 $\dot q$。如果 $X'$ 随位置变化，那么即使坐标以同样的速率变化，质点在不同位置的速率也可能不同。因此，选好坐标之后，先要知道怎样从坐标还原位置和速度。

**定义 3.1（广义坐标）。** 设 $1\le n\le N$，$U\subset\mathbb R^n$ 是非空开集。设位置映射 $X:U\to\mathbb R^N$ 为 $C^3$ 单射，逆映射在像集 $X(U)$ 上连续。若对每个 $q\in U$，雅可比矩阵 $J(q)=DX(q)$ 的 $n$ 列都线性无关，就称 $q^1,\ldots,q^n$ 为这片构型上的广义坐标，其中 $x=X(q)$。沿任意可微轨道，$\dot x=J(q)\dot q$。

等维开集之间的 $C^3$ 换元，若逆也是 $C^3$，便符合这一定义：对 $X^{-1}\circ X$ 求导可知 $DX$ 可逆。但像集不必是环境空间中的开集。摆球的位置落在平面的一段圆弧上，仍然可以用一个角度作坐标。

**定义 3.2（保守系统的 Lagrange 函数）。** 对定义 3.1 的位置映射，设 $X(U)$ 包含在开集 $\Omega\subset\mathbb R^N$ 中，直角坐标中的质量矩阵 $M$ 为常值对称正定矩阵，势能 $W:\Omega\to\mathbb R$ 为 $C^2$ 函数。对每个 $(q,v)\in U\times\mathbb R^n$，定义
$$
K(q,v)=\frac12(J(q)v)^\mathsf{T}M(J(q)v),\qquad
V(q)=W(X(q)),\qquad L(q,v)=K(q,v)-V(q).
$$
这里 $v$ 是独立变量，沿轨道才代入 $v=\dot q$。单个质量为 $m>0$ 的质点有 $M=mI$。满列秩保证 $v\ne0$ 时 $J(q)v\ne0$，因而动能为正。由于 $J$ 是 $C^2$ 的，这里定义的 $L$ 也是 $C^2$ 的。

## 固定端点，比较整条轨道

同样的起止时刻和位置，可以有许多不同的走法。把 $L$ 沿时间积分，就能给每一种走法配上一个数。注意，积分的是动能减势能，而不是机械能。

**定义 3.3（作用与驻轨）。** 设 $I=[a,b]$，$a<b$，$U\subset\mathbb R^n$ 为开集，$L:U\times\mathbb R^n\to\mathbb R$ 为 $C^2$ 函数。固定 $q_a,q_b\in U$。对任意满足 $q(a)=q_a$、$q(b)=q_b$ 的 $C^1$ 轨道 $q:I\to U$，定义作用
$$
S[q]=\int_a^b L(q(t),\dot q(t))\,dt.
$$
允许的扰动为 $h\in C^1(I;\mathbb R^n)$，且 $h(a)=h(b)=0$。令 $q_\varepsilon=q+\varepsilon h$。若对每一个这样的 $h$，一阶变分
$$
\delta S[q;h]=\left.\frac{d}{d\varepsilon}S[q_\varepsilon]\right|_{\varepsilon=0}
$$
都存在且等于零，就称 $q$ 为固定这两个端点的**驻轨**。

闭区间上的 $C^k$ 指函数及内点处直到第 $k$ 阶的导数都连续延伸到两端，端点导数按单侧理解。作用允许 $C^1$ 的轨道和扰动；推导逐点的二阶方程时，将要求候选轨道为 $C^2$。扰动只固定两端位置，不固定两端速度。

对每个允许的 $h$，当 $|\varepsilon|$ 足够小时，整条 $q_\varepsilon$ 都留在 $U$ 内。因为 $q(I)$ 紧，若 $U$ 有非空补集，$q(I)$ 到这个闭补集的距离为正；而 $h$ 在 $I$ 上有界。若 $U=\mathbb R^n$，则没有这项限制。这样就能在零的两侧比较作用。

稍后，一阶变分会化成一个形如 $\int_a^b f\cdot h\,dt$ 的积分。一个这样的积分为零，可能只是正负相消；但若我们可以把 $h$ 放在任意一小段时间内，情形就不同了。

**引理 3.4（变分法基本引理，连续情形）。** 设 $a<b$，$n\ge1$，$f:[a,b]\to\mathbb R^n$ 连续。若对所有满足 $h(a)=h(b)=0$ 的 $h\in C^1([a,b];\mathbb R^n)$ 都有
$$
\int_a^b f(t)\cdot h(t)\,dt=0,
$$
则 $f$ 在整个 $[a,b]$ 上恒为零。

**证明。** 若 $f$ 在某时刻不为零，至少有一个分量 $f_i$ 在该处不为零。必要时把 $f$ 换成 $-f$，使该分量在那里为正，积分假设仍成立。由连续性，可以在 $(a,b)$ 内取一段 $[c,d]$，$c<d$，使 $f_i$ 在其上有正下界 $\gamma$。即使原来的非零值出现在端点，连续性也保证附近有这样的内侧区间。

令 $\phi(t)=(t-c)^2(d-t)^2$ 于 $[c,d]$ 上，其余地方令 $\phi(t)=0$。在两个接合点，函数值与一阶导数都为零，所以 $\phi$ 是 $C^1$ 的。取 $h=\phi e_i$，其中 $e_i$ 是第 $i$ 个坐标单位向量，就有
$$
\int_a^b f(t)\cdot h(t)\,dt
=\int_c^d f_i(t)\phi(t)\,dt
\ge \gamma\int_c^d\phi(t)\,dt>0.
$$
最后一步用到了 $\phi$ 在 $(c,d)$ 内严格为正。这与假设矛盾。

## 从积分得到 Lagrange 方程

**命题 3.5（驻轨与 Lagrange 方程）。** 设 $a<b$，$U\subset\mathbb R^n$ 为开集，$L:U\times\mathbb R^n\to\mathbb R$ 为 $C^2$ 函数。给定端点 $q_a,q_b\in U$，对任意连接这两个端点的 $C^2$ 轨道 $q:[a,b]\to U$，它对于定义 3.3 中所有固定端点的 $C^1$ 扰动都是驻轨，当且仅当对每个 $t\in[a,b]$ 和 $i=1,\ldots,n$ 都有
$$
\frac{d}{dt}\frac{\partial L}{\partial v^i}(q(t),\dot q(t))
=\frac{\partial L}{\partial q^i}(q(t),\dot q(t)).
$$

**证明。** 固定一个允许的扰动 $h$。在足够小的闭区间 $|\varepsilon|\le\varepsilon_0$ 上，被积函数 $L(q+\varepsilon h,\dot q+\varepsilon\dot h)$ 及其对 $\varepsilon$ 的偏导数都关于 $(t,\varepsilon)$ 连续。由微积分基本定理，零处的差商是这项偏导数在零与 $\varepsilon$ 之间的平均值。偏导数在紧矩形上一致连续，所以差商关于 $t$ 一致收敛，可以在积分号下求导。

记 $L_q,L_v$ 为对两组变量的列梯度，下式中均在 $(q(t),\dot q(t))$ 处取值。由链式法则和分部积分，
$$
\begin{aligned}
\delta S[q;h]
&=\int_a^b\bigl(L_q\cdot h+L_v\cdot\dot h\bigr)\,dt\\
&=[L_v\cdot h]_a^b+
\int_a^b\left(L_q-\frac{d}{dt}L_v\right)\cdot h\,dt .
\end{aligned}
$$
由于 $q$ 和 $L$ 都是 $C^2$ 的，沿轨道的 $L_v$ 是 $C^1$ 的，分部积分合法。边界项为零，恰恰是因为 $h(a)=h(b)=0$。括号中的向量连续；若 $q$ 是驻轨，引理 3.4 说明它在整个区间上为零。反过来，若方程成立，代回上式，所有允许的一阶变分都为零。

**反例 3.6（驻轨不一定使作用最小）。** 取 $m,\omega>0$，$\tau>\pi/\omega$。在 $[0,\tau]$ 上固定两端位置为零，取 $L(q,v)=m(v^2-\omega^2q^2)/2$。零轨道满足 $\ddot q+\omega^2q=0$，由命题 3.5 是驻轨。但取 $h(t)=\sin(\pi t/\tau)$，利用正弦平方与余弦平方在这个区间上的积分均为 $\tau/2$，得到
$$
S[\varepsilon h]-S[0]
=\frac{m\tau\varepsilon^2}{4}
\left(\frac{\pi^2}{\tau^2}-\omega^2\right)<0
\qquad(\varepsilon\ne0).
$$
$\varepsilon h$ 连同它的速度都可以任意接近零，所以零轨道甚至不是局部最小轨道。「驻」说的是一阶变化为零，不是作用必须变小或变大。

## 换了坐标，还是同一个运动

为什么取 $L=K-V$？可以把所得方程与力学模型直接核对。这里的力学输入是 Newton 第二定律：在惯性直角坐标中，质量不变时，合力向量为 $M\ddot x$。时间无关的势能 $W$ 给出保守力 $-\nabla W$。若还有约束，本章只考虑反力与每个允许的瞬时位移 $J(q)v$ 正交的理想约束。

**命题 3.7（坐标方程与 Newton 方程）。** 设 $1\le n\le N$，$U\subset\mathbb R^n$、$\Omega\subset\mathbb R^N$ 为开集。设 $X:U\to\Omega$ 为 $C^3$ 单射，逆在像上连续，且 $J=DX$ 处处满列秩。设 $M$ 为常值对称正定矩阵，$W:\Omega\to\mathbb R$ 为 $C^2$ 势能，$L$ 取定义 3.2 的形式。对任意 $a<b$ 和 $C^2$ 轨道 $q:[a,b]\to U$，令 $x=X(q)$。在固定自身两端位置时，$q$ 是驻轨，当且仅当在整个区间上
$$
J(q)^\mathsf{T}\bigl(M\ddot x+\nabla W(x)\bigr)=0.
$$
这等价于存在连续反力 $R:[a,b]\to\mathbb R^N$，使 $M\ddot x=-\nabla W(x)+R$ 且 $J(q)^\mathsf{T}R=0$。当 $n=N$ 时，该反力必为零。

**证明。** 记 $X_i=\partial_i X(q(t))$。分别对独立变量 $v^i$ 和 $q^i$ 求偏导，再在轨道上代入 $v=\dot q$，得到
$$
L_{v^i}=X_i^\mathsf{T}M\dot x,\qquad
L_{q^i}=\bigl((\partial_i J)\dot q\bigr)^\mathsf{T}M\dot x
-X_i^\mathsf{T}\nabla W(x).
$$
由于 $X$ 的混合二阶偏导连续且可交换，有 $(\partial_i J)\dot q=\frac{d}{dt}X_i$。于是
$$
\frac{d}{dt}L_{v^i}-L_{q^i}
=X_i^\mathsf{T}\bigl(M\ddot x+\nabla W(x)\bigr).
$$
定义 3.2 给出的 $L$ 为 $C^2$，而 $q$ 为 $C^2$，所以命题 3.5 适用。将上式对各个 $i$ 合在一起，就得到所需条件。取 $R=M\ddot x+\nabla W(x)$，可知正交条件与所述反力方程等价。若 $n=N$，满列秩使 $J^\mathsf{T}$ 可逆，故 $R=0$。

特别地，在直线上取原坐标 $x=q$、质量 $m>0$、合力 $-W'(x)$，便得到 $m\ddot x=-W'(x)$。这个推导没有除以速度，因此在静止或折返的时刻也适用。

**反例 3.8（换元失去满秩）。** 取时间区间 $[0,1]$，令 $U=\Omega=\mathbb R$、$X(q)=q^3$、$M=1$、$W(x)=x$。这个换元虽然光滑且一一对应，但 $X'(0)=0$。形式上代入动能减势能，得到 $L(q,v)=\frac92q^4v^2-q^3$。固定两端为零时，$q\equiv0$ 上的 $L_q$ 与 $L_v$ 都为零，由命题 3.5 可知它是驻轨。然而 $x\equiv0$ 不满足 $\ddot x=-1$。原因是沿零轨道，任意坐标扰动带来的实际位置一阶变化都是 $X'(0)h=0$，检验不到实际的位移方向。

## 单摆的完整方程与小幅方程

**例题 3.9（无驱动的理想单摆）。** 质量为 $m>0$ 的质点由长为 $\ell>0$ 的无质量刚杆连接在固定支点上，在竖直平面内运动。铰链无摩擦，杆的反力沿杆，无外加驱动，重力加速度大小为常数 $g>0$。取从竖直向下方向朝右量的摆角 $\theta$，以弧度计。对取值在 $(-\pi,\pi)$ 内的 $C^2$ 角轨道，求精确运动方程；再求最低点附近的线性方程及其非零解的周期。

**解。** 取支点为原点，第二个直角坐标向上。位置和角坐标的关系为
$$
X(\theta)=(\ell\sin\theta,-\ell\cos\theta),\qquad
X'(\theta)=(\ell\cos\theta,\ell\sin\theta).
$$
$X'$ 的长度为 $\ell$，不退化。在所选角区间内，逆式为 $\theta=2\arctan\bigl(x_1/(\ell-x_2)\bigr)$，其中 $\ell-x_2>0$。因此这确实是圆弧的一片坐标。又因 $X\cdot X'=0$，杆的反力满足命题 3.7 所要求的正交条件。

以最低点为势能零点，得到
$$
K=\frac12m\ell^2\dot\theta^2,\qquad
V=mg\ell(1-\cos\theta),\qquad
L(\theta,v)=\frac12m\ell^2v^2-mg\ell(1-\cos\theta).
$$
按命题 3.7，可以用固定端点的驻值条件求运动方程。命题 3.5 中的两项分别是 $\frac{d}{dt}L_v=m\ell^2\ddot\theta$ 和 $L_\theta=-mg\ell\sin\theta$。所以完整方程是
$$
\ddot\theta+\frac{g}{\ell}\sin\theta=0.
$$
若运动经过所选角区间的边界，可以改用另一开角区间。在相接的一段轨道上，两种角度相差常数 $2k\pi$，正弦和二阶导数都不变。

在最低点附近，正弦函数在零点的二阶 Taylor 多项式是 $\theta$。它的三阶导数的绝对值不超过 $1$，因此
$$
|\sin\theta-\theta|\le \frac{|\theta|^3}{6}.
$$
若所考察的一段运动满足 $|\theta|\le A$ 且 $A\ll1$，在同一角度上用 $\theta$ 代替 $\sin\theta$，角加速度的改变量至多为 $(g/\ell)A^3/6$。用 $\varphi$ 表示线性模型的角度，所得方程与解为
$$
\ddot\varphi+\omega_0^2\varphi=0,\qquad \omega_0=\sqrt{g/\ell},
$$
$$
\varphi(t)=\alpha\cos\bigl(\omega_0(t-t_0)\bigr)
+\frac{\beta}{\omega_0}\sin\bigl(\omega_0(t-t_0)\bigr),
$$
其中 $\varphi(t_0)=\alpha$、$\dot\varphi(t_0)=\beta$。直接求导可核对方程和初值。若另有同初值的解，两解之差 $w$ 满足同一线性方程和零初值；对 $\dot w^2+\omega_0^2w^2$ 求导得到零，故 $w=0$。

当 $(\alpha,\beta)\ne(0,0)$ 时，解可合为一个非零幅值的余弦，最小正周期为 $2\pi/\omega_0=2\pi\sqrt{\ell/g}$。零解恒定，没有最小正周期。这个周期属于线性模型，不是有限振幅下完整方程的周期公式。譬如在 $\theta=\pi/2$ 时，精确的角加速度是 $-g/\ell$，而线性式在同一角度给出 $-\pi g/(2\ell)$。即使在小角度下，上面的余项界也是对同一角度下两种加速度的比较，不是对任意长时间内两条轨道的误差估计。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（松开一个端点）。** 设 $m,T>0$，$x_a,x_b\in\mathbb R$。对作用 $S[q]=\frac m2\int_0^T\dot q^2\,dt$，固定 $q(0)=x_a$、$q(T)=x_b$，求唯一的 $C^2$ 驻轨，并证明它在所有满足这两个端点条件的 $C^1$ 轨道中是唯一的全局最小轨道。若改为只固定 $q(0)=x_a$，允许的 $C^1$ 扰动只要求 $h(0)=0$，求此时的 $C^2$ 驻轨，并指出右端新增的条件。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（指数坐标）。** 设 $a<b$，$m,k>0$。在 $x>0$ 考虑质量为 $m$、势能为 $W(x)=kx^2/2$ 的质点，采用坐标 $x=e^q$。写出 $L(q,v)$，求 $C^2$ 轨道 $q:[a,b]\to\mathbb R$ 在固定两端时的驻轨方程。直接验算该方程与 $m\ddot x+kx=0$ 在 $x>0$ 的解相对应。这个坐标能否用于经过 $x=0$ 的整段轨道？

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（少检验了一类扰动）。** 设 $a<b$，$f:[a,b]\to\mathbb R$ 连续。已知 $\int_a^b f(t)h(t)\,dt=0$ 对每个满足 $h(a)=h(b)=0$ 且 $\int_a^b h(t)\,dt=0$ 的 $C^1$ 函数 $h$ 都成立。求所有可能的 $f$。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（能量守恒的正向与反向）。** 设 $a<b$，$U\subset\mathbb R^n$ 为开集，$L:U\times\mathbb R^n\to\mathbb R$ 为 $C^2$，不显含时间。证明对任意固定端点的 $C^2$ 驻轨，$E=\dot q\cdot L_v-L$ 为常数；再验证定义 3.2 的 $L$ 给出 $E=K+V$。反过来，设 $m>0$、$W\in C^2(\mathbb R)$、$x\in C^2([a,b];\mathbb R)$。举例说明 $\frac12m\dot x^2+W(x)$ 恒定并不推出 $m\ddot x=-W'(x)$；证明若 $\dot x\ne0$ 的时刻在 $[a,b]$ 中稠密，则可以推出这个方程。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（一个固定时段内的小幅误差）。** 例题 3.9 的摆从 $\theta(0)=\alpha$、$\dot\theta(0)=0$ 释放，其中 $0<\alpha<\pi$。设精确解 $\theta$ 在 $[0,T]$ 上是 $C^2$ 的，且取值于 $(-\pi,\pi)$，其中 $T>0$。令 $\omega_0=\sqrt{g/\ell}$，$\varphi(t)=\alpha\cos(\omega_0 t)$。先证明 $|\theta(t)|\le\alpha$，再证明对 $0\le t\le T$，
$$
|\theta(t)-\varphi(t)|\le\frac{\omega_0^2\alpha^3t^2}{12}.
$$
提示：写成 $e''+\omega_0^2e=r$ 后，可对 $\int_0^t \sin(\omega_0(t-s))r(s)/\omega_0\,ds$ 求两次导数。

</div>
