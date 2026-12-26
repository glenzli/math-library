# 第二百二十五章　群测度空间基本构造中的相对可和性与不变均值

上章将函数对角的基本构造具体识别为全部群坐标算子与函数代数的张量积。本章用这个实现说明相对可和性的含义：给定原代数中的子代数，要求在基本构造上存在一个状态，限制到原代数时保持规范迹，并且对该子代数具有迹式交换性质。在概率保测交叉积中，有限 Følner 窗口的平均对角态正好保持原迹，并在极限中与作用子群的群酉元交换；函数对角的交换已经精确成立。反过来，中心态限制到群坐标的标量对角，就给左平移不变均值。我们将由此对任意作用子群的交叉积及群代数给出相对可和性的完整判别。

## 225.1　相对可和性的中心态定义

设可数离散群 $G$ 概率保测作用于 $(X,\mu)$，沿用
$$
A=L^\infty(X,\mu),\quad M=A\rtimes_\gamma G,\quad
\mathcal B=\langle M,e_A\rangle=B(\ell^2(G))\bar\otimes A .
$$
迹 $\tau$ 为 $M$ 的规范归一迹。对含幺 von Neumann 子代数 $P\subseteq M$，称 $P$ 在 $M$ 中相对于 $A$ 可和，若存在 $\mathcal B$ 上状态 $\omega$，满足
$$
\omega|_M=\tau,\qquad
\omega(xT)=\omega(Tx)\quad(x\in P,\ T\in\mathcal B).
\tag{225.1}
$$
后一性质称 $\omega$ 为 $P$ 中心态。这里 $\omega$ 是正且归一的线性泛函，不要求它是正规的；无穷 Følner 窗口的极限态一般需要这一自由度。

给定子群 $H\le G$，令
$$
P_H=\{A,u_h:h\in H\}''\subseteq M,\qquad
B_H=\{u_h:h\in H\}''\subseteq M.
$$
前者是由限制于 $H$ 的作用生成的子代数，后者与 $L(H)$ 正规星同构。若一个状态为 $P_H$ 中心，则自然也是 $B_H$ 中心。

## 225.2　有限窗口态保持原代数的规范迹

对每个有限非空 $F\subseteq G$，定义
$$
\omega_F(T)=\frac1{|F|}\sum_{i\in F}\int_X T_{ii}\,d\mu
\quad(T\in\mathcal B).
\tag{225.2}
$$
此式相当于在基本构造中压到有限角 $P_F$，再用该角的归一迹。

**命题 225.1（有限窗口态的限制及函数中心性）。** $\omega_F$ 是正规状态，且对任意 $x\in M$ 与 $a\in A,T\in\mathcal B$，
$$
\omega_F(x)=\tau(x),\qquad \omega_F(aT)=\omega_F(Ta).
\tag{225.3}
$$

**证明。** 有限坐标压缩和归一迹给正规、正且单位读数为一的泛函，故为正规状态。第 208 章的协变表示矩阵公式给对任意 $x\in M$ 的第 $i$ 个对角
$$
x_{ii}=\gamma_{i^{-1}}(E_A(x)).
$$
因作用保测，积分等于 $\int E_A(x)\,d\mu=\tau(x)$，与 $i$ 无关，故 (225.2) 在 $M$ 上为原迹。对于 $a\in A$，它是对角矩阵，在第 $i$ 坐标乘 $\gamma_{i^{-1}}(a)$，所以 $(aT)_{ii}=\gamma_{i^{-1}}(a)T_{ii}$，而 $(Ta)_{ii}=T_{ii}\gamma_{i^{-1}}(a)$。矩阵项是交换的函数，两个对角完全相同，平均后给第二式。证毕。

**命题 225.2（群平移的边界误差）。** 对任意 $s\in G$、$T\in\mathcal B$，
$$
|\omega_F(u_sTu_s^*)-\omega_F(T)|
\le\frac{|sF\triangle F|}{|F|}\|T\|.
\tag{225.4}
$$

**证明。** $u_s=\lambda_s\otimes1$ 对群坐标作左平移，故共轭后的第 $i$ 对角是原来的第 $s^{-1}i$ 对角。于是
$$
\omega_F(u_sTu_s^*)=\frac1{|F|}\sum_{j\in s^{-1}F}\int_X T_{jj}\,d\mu.
$$
减去原平均，交集项相消，只有两个窗口的对称差项。每个对角压缩的范数不超过 $\|T\|$，因积分为状态，读数绝对值亦不超过 $\|T\|$。再用 $|s^{-1}F\triangle F|=|F\triangle sF|$，得所求不等式。证毕。

## 225.3　子群可和性给相对可和中心态

**定理 225.3（可和子群的相对可和性）。** 若 $H$ 可和，则 $P_H$ 相对于 $A$ 可和，因而 $B_H$ 亦相对于 $A$ 可和。

**证明。** 根据第 212 章的 Følner 判据，取 $H$ 中有限非空集合组成的 Følner 网 $(F_\lambda)$，对每个固定 $s\in H$ 有 $|sF_\lambda\triangle F_\lambda|/|F_\lambda|\to0$。将它们视作 $G$ 的有限子集，形成 (225.2) 的状态 $\omega_{F_\lambda}$。状态空间在 Banach 对偶的弱星拓扑下紧：由 Banach–Alaoglu，单位球弱星紧，而单位读数为一及在各正元上非负是弱星闭条件。故有收敛子网，记其状态极限为 $\omega$。

命题 225.1 给 $\omega|_M=\tau$，且 $\omega(aT)=\omega(Ta)$ 对所有 $a\in A,T\in\mathcal B$ 成立。由命题 225.2 和 Følner 条件，对任意 $s\in H$ 有 $\omega(u_s T u_s^*)=\omega(T)$。用 $T u_s$ 替换此式的 $T$，得到 $\omega(u_s T)=\omega(Tu_s)$，故 $\omega$ 与每个 $u_s$ 中心交换。

对所有中心交换的元素线性组合和乘积仍中心交换：若 $x,y$ 均满足 $\omega(xT)=\omega(Tx)$ 对全 $T$ 成立，则
$$
\omega(xyT)=\omega(yTx)=\omega(Txy).
$$
因此对任意有限 $H$-Fourier 和 $x_0=\sum_{h\in F}a_hu_h$，都有中心交换性。还需推广到整个 $P_H$，因为 $\omega$ 不一定正规，不能直接用弱稠密性。

在规范迹空间的正规协变表示中，$\ell^2(H)\otimes L^2(X,\mu)$ 同时被 $A$ 及所有 $u_h$（$h\in H$）和它们的伴随保持，从而其投影与 $P_H$ 交换。因 $\Omega$ 位于此空间，任何 $x\in P_H$ 的向量 $x\Omega$ 亦位于其中。由 (208.1) 的群矩阵公式，其第 $h$ 个群坐标为 $\gamma_{h^{-1}}(\widehat x(h))$，在 $h\notin H$ 时为零；其在 $H$ 坐标上的有限截断正对应有限 $H$-Fourier 和 $\sum_{h\in F}\widehat x(h)u_h$ 作用于 $\Omega$。所以可以选 $x_0$ 为这类有限和，使 $\|x-x_0\|_{2,\tau}$ 任意小。

对 $z\in M,T\in\mathcal B$，状态的 Cauchy–Schwarz 不等式给
$$
|\omega(zT)|\le\omega(zz^*)^{1/2}\omega(T^*T)^{1/2}
\le\|z\|_{2,\tau}\|T\|,
$$
因为 $\omega|_M=\tau$ 且 $\tau$ 为迹。同理 $|\omega(Tz)|\le\|z\|_2\|T\|$。取 $z=x-x_0$，并用 $x_0$ 的中心交换性，
$$
|\omega(xT)-\omega(Tx)|\le2\|x-x_0\|_2\|T\|.
$$
令平方近似误差趋零，给 $\omega(xT)=\omega(Tx)$ 对全 $x\in P_H$ 成立。故 $\omega$ 满足 (225.1)，相对可和性成立。$B_H\subseteq P_H$ 的结论随即得到。证毕。

这说明保持原迹恰好补足了极限态可能不正规的障碍：固定测试 $T$ 时，对原代数元素的中心交换误差可用原迹平方范数统一估计。

## 225.4　由中心态恢复子群不变均值

基本构造中包含标量群对角 $\ell^\infty(G)\otimes 1_A$，以对角乘法算子 $D_f$ 表示有界函数 $f:G\to\mathbb C$，即 $D_f(\delta_i\otimes\eta)=f(i)\delta_i\otimes\eta$。

**定理 225.4（相对可和性的反向判别）。** 若 $B_H$ 在 $M$ 中相对于 $A$ 可和，则 $H$ 可和。

**证明。** 设 $\omega$ 为 (225.1) 中的 $B_H$ 中心态。对 $s\in H$，群酉元在 $B_H$ 内，中心交换式取 $T'=T u_s^*$ 给 $\omega(u_s T u_s^*)=\omega(T)$。而对标量群对角，
$$
u_s D_f u_s^*=D_{f_s},\qquad f_s(i)=f(s^{-1}i).
$$
因此 $m_G(f)=\omega(D_f)$ 为 $\ell^\infty(G)$ 上正归一泛函，且对所有 $s\in H$ 左平移不变（并未证明它在全 $G$ 平移下不变）。

为从此泛函得到 $\ell^\infty(H)$ 上的均值，选取 $H$ 左乘作用在 $G$ 上的各轨道 $Hr$ 的一个代表 $r$，记代表集 $R$。每个 $i\in G$ 唯一写为 $h r$，$h\in H,r\in R$。对 $f\in\ell^\infty(H)$ 定义
$$
\widetilde f(hr)=f(h).
$$
此映射为含幺正线性嵌入，并与 $H$ 左平移等变：对于 $s\in H$，
$$
\widetilde f(s^{-1}hr)=f(s^{-1}h)=\widetilde{f_s}(hr).
$$
因此 $m_H(f)=m_G(\widetilde f)$ 是 $\ell^\infty(H)$ 的正归一左不变均值。故 $H$ 可和。证毕。

**推论 225.5（子群的相对可和性等价条件）。** 下列条件等价：

1. $H$ 可和。
2. $P_H=\{A,u_h:h\in H\}''$ 相对于 $A$ 可和。
3. $B_H=L(H)$（视为 $M$ 的子代数）相对于 $A$ 可和。

**证明。** 1 推 2 由定理 225.3，2 推 3 因子代数包含，3 推 1 由定理 225.4。证毕。

特别地，当 $H=G$ 时，$M$ 相对于 $A$ 可和当且仅当 $G$ 可和；对于 $A$ 自身（取平凡子群），总有相对可和中心态。若 $G=F_2$，其循环子群 $H=\langle a\rangle$ 可和，所以对应的 $P_H$ 和 $L(H)$ 在整个自由群的概率保测交叉积内都相对于 $A$ 可和；但 $M$ 本身不会相对于 $A$ 可和。此处的相对可和性是带指定环境代数和基代数的条件，不能仅凭某个包含的 Cartan 性、混合性或原代数的因子类型来判断。

## 习题

[查看本章题解](SOLUTIONS.md#第二百二十五章)

<div data-mb-exercise="ch225-ex01">

**练习 225.1（有限窗口的中心性）。** 取非空有限 $F\subseteq G$，$a\in A$，$T=E_{ij}\otimes f$（$f\in A$）。分别计算 $\omega_F(aT)$ 与 $\omega_F(Ta)$，验证它们相等。

</div>

<div data-mb-exercise="ch225-ex02">

**练习 225.2（整数窗口平移误差）。** 在 $G=\mathbb Z$ 取 $F_n=\{0,\ldots,n-1\}$，$s=2$，假设 $n\ge2$。计算 (225.4) 的边界比值，并给出 $\|T\|\le3$ 时的误差上界。

</div>

<div data-mb-exercise="ch225-ex03">

**练习 225.3（中心态中的平方误差）。** 若 $\omega|_M=\tau$，而 $\omega$ 与 $x_0$ 中心交换，已知 $\|x-x_0\|_2<1/20$ 和 $\|T\|\le2$，用定理 225.3 中的 Cauchy–Schwarz 步骤求 $|\omega(xT)-\omega(Tx)|$ 的上界。

</div>

<div data-mb-exercise="ch225-ex04">

**练习 225.4（轨道上的等变扩展）。** 取 $G=\mathbb Z^2$、$H=\mathbb Z\times\{0\}$，选代表集 $R=\{(0,n):n\in\mathbb Z\}$。若 $f(m,0)=(-1)^m$，写出 $\widetilde f(m,n)$，并验证它与 $H$ 的左平移等变。

</div>

<div data-mb-exercise="ch225-ex05">

**练习 225.5（自由群作用中的相对可和子代数）。** 在 $F_2=\langle a,b\rangle$ 的二值 Bernoulli 交叉积中，判断 $A$、$L(\langle a\rangle)$、$A\rtimes\langle a\rangle$ 和整个交叉积是否相对于 $A$ 可和，逐一给依据。

</div>
