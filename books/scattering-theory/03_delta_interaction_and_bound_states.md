# 第三章　势区压成一点之后还留下什么

把第二章的矩形势做窄，若高度不变，波穿过越来越短的区间，反射会逐渐消失。若缩短宽度的同时，把势的高度按宽度的倒数放大，区间虽然消失，势的积分却不变。此时保留下来的不该是一段可以跟踪相位的内部波形，而是一条刻在接点上的匹配规则。它会让函数值连续、导数突然折一下。一个看似很小的折角足以产生反射；当折角的符号反过来时，它还能让波函数在没有入射波的情况下留在接点附近。

## 3.1 点上的规则是匹配，不是通常的函数值

延续无量纲约定，原点以外势为零。给定实参数 $\lambda$，采用以下匹配。

**定义 3.1（点相互作用）。** 设 $\psi$ 在两条开半线上二阶连续可微，函数与一阶导数在原点有有限单侧极限。强度 $\lambda$ 的点相互作用要求
$$
\psi(0^-)=\psi(0^+)=:\psi(0),\qquad
\psi'(0^+)-\psi'(0^-)=\lambda\psi(0).
\tag{3.1}
$$
在两半线上，方程为 $-\psi''=E\psi$，$E\in\mathbb R$。这里先以匹配条件定义模型，而不是给原点指定一个无穷大的函数值。

若用分布记号，式 (3.1) 正对应 $-\psi''+\lambda\delta_0\psi=E\psi$，其中 $\delta_0$ 作用在光滑紧支撑试验函数上给出它在零点的值。因为 $\psi$ 连续，可以把 $\delta_0\psi$ 定义为 $\psi(0)\delta_0$。在两半轴分开分部积分两次可知，分布二阶导数等于各侧普通二阶导数，再加 $(\psi'(0^+)-\psi'(0^-))\delta_0$；原本可能出现的一阶试验函数端点项恰由 $\psi$ 连续而抵消。因此方程的奇异项相消正要求 (3.1)。不用分布，也可以把接点看成 $(\psi,\psi')$ 被左乘了一张矩阵：
$$
J_\lambda=\begin{pmatrix}1&0\\\lambda&1\end{pmatrix}.
\tag{3.2}
$$
该矩阵可逆；若固定一侧数据，就能唯一计算另一侧。由于 $\lambda$ 为实数，
$$
j(0^+)-j(0^-)
=\operatorname{Im}\bigl(\overline{\psi(0)}\lambda\psi(0)\bigr)=0.
$$
所以导数的跳跃不表示接点在产生或吸收概率流。

## 3.2 透射率看不出点势的正负

**命题 3.2（接点的散射振幅）。** 对 $\lambda\in\mathbb R$、$E=k^2>0$，从左侧以单位振幅入射。匹配条件 (3.1) 给出的反射、透射振幅及比率为
$$
r=\frac{\lambda}{2ik-\lambda},\qquad
t=\frac{2ik}{2ik-\lambda},\qquad
R=\frac{\lambda^2}{4k^2+\lambda^2},\qquad
T=\frac{4k^2}{4k^2+\lambda^2}.
\tag{3.3}
$$
从右侧入射得到同样的 $r,t$。

**证明。** 在左侧写 $\psi=e^{ikx}+r e^{-ikx}$，右侧写 $\psi=t e^{ikx}$。连续性给出 $t=1+r$。导数跳跃是 $ik(t-1+r)=2ikr$，所以 $2ikr=\lambda(1+r)$。因 $k>0$ 且 $\lambda$ 为实数，分母 $2ik-\lambda$ 非零，得到唯一解。两侧自由波数都是 $k$，据上一章的流公式直接取平方模，即得 $R,T$。将解按原点反射，匹配条件保持不变：函数值保持相同，导数左右交换并同时取负，跳跃值不变。这给出右入射的同一系数。$\square$

当 $\lambda\ne0$ 而 $k\downarrow0$ 时，$r\to-1,\ T\to0$；若 $\lambda=0$，则对每个正 $k$ 都有 $t=1,\ r=0$。不能把这一极限当作 $k=0$ 的入射解，因为零能时外侧的通解变成仿射函数，没有两份不同方向的平面波。式 (3.3) 还说明，只测 $R,T$ 无法分出 $\lambda$ 的正负。要看到这一差异，可以保留复振幅，或者去找没有入射流而留在原点附近的状态。

## 3.3 束缚态与透射振幅的一个极点

把束缚态定义为满足 (3.1) 的非零平方可积解 $\psi\in L^2(\mathbb R)$。这一定义只讨论当前匹配方程的状态，不先建构整个算子的谱分解。

**定理 3.3（单接点所支持的束缚态）。** $\lambda<0$ 时，恰有一个束缚能量 $E=-\lambda^2/4$，相应解空间是一维。令 $\kappa=-\lambda/2>0$，可取归一化解
$$
\psi_{\rm b}(x)=\sqrt\kappa\,e^{-\kappa|x|}.
\tag{3.4}
$$
$\lambda\ge0$ 时，没有束缚态。

**证明。** 若 $E=k^2>0$，每条半线上的解是两个平面波的线性组合。在长度 $2\pi/k$ 的完整周期上，平方模积分等于周期长度乘以两个振幅平方模之和，因为混合项整周期积分为零。若有一个振幅非零，把这些周期铺满半线就会得到无限大的平方模积分。因此平方可积要求两侧都为零。若 $E=0$，半线上的仿射函数只有零函数才可平方积分，亦无非零解。

于是只能有 $E=-\kappa^2$、$\kappa>0$。为在两条半线上平方可积，左侧只能取 $A e^{\kappa x}$，右侧只能取 $B e^{-\kappa x}$。连续性要求 $A=B$，非零解则有 $A\ne0$。跳跃为 $-2\kappa A$，故 $-2\kappa=\lambda$。这当且仅当 $\lambda<0$ 时有允许的 $\kappa$，并且确定系数的共同倍数以外的一切自由度。最后 $\int_{\mathbb R}e^{-2\kappa|x|}\,dx=1/\kappa$，所以式 (3.4) 确已归一化。$\square$

将 (3.3) 的 $t(k)$ 看成复变量的有理函数。当 $\lambda\ne0$，它有一个简单极点 $k=-i\lambda/2$。若 $\lambda<0$，这个极点在复上半平面，正是 $k=i\kappa$；在那里，右侧的 $e^{ikx}$ 和左侧的 $e^{-ikx}$ 都是在相应半线上衰减的指数，和上述束缚态一致。若 $\lambda>0$，极点在下半平面，不对应平方可积态。若 $\lambda=0$，$t\equiv1$，原表达式在 $k=0$ 的 $0/0$ 是可去的。这是单点模型内可直接算出的对应关系，不把一般势的所有极点都叫作束缚态。点势和束缚态的物理设定可并读 [B. Zwiebach 的量子力学讲义，第 13 讲](https://ocw.mit.edu/courses/8-04-quantum-physics-i-spring-2016/ff9fdba4da09b783255583e2a61d1279_MIT8_04S16_LecNotes13.pdf)。

**例题 3.4（同样的透射率，只有一边能束缚）。** 取 $\lambda=-2$ 或 $\lambda=2$，都用 $k=1$ 入射。式 (3.3) 给出两者的 $T=1/2$。吸引点势 $\lambda=-2$ 得 $t=(1+i)/2$、$r=(-1+i)/2$；排斥点势 $\lambda=2$ 得 $t=(1-i)/2$、$r=(-1-i)/2$。前者的束缚能量是 $-1$，归一化波函数是 $e^{-|x|}$，后者没有束缚态。丢掉相位之后相同的流量比，并不意味着两种模型拥有相同的状态。

## 3.4 薄层的极限能否验证这个接点

给定 $\epsilon>0$，让均匀势 $V_\epsilon=\lambda/\epsilon$ 只位于 $(-\epsilon/2,\epsilon/2)$ 内。在每个 $\epsilon>0$，这是普通的有限矩形势，整个势的积分固定为 $\lambda$。第二章要求两端的 $\psi,\psi'$ 连续；下面验证把两端一起挤向原点后，为何还能得到一个导数跳跃。

**命题 3.5（固定面积的薄层极限）。** 固定 $\lambda\in\mathbb R$，令 $\epsilon\downarrow0$。介于 $-\epsilon/2$ 与 $\epsilon/2$ 的端点数据转移矩阵趋于 (3.2) 的 $J_\lambda$。对于任意闭区间 $[k_0,k_1]$，$0<k_0\le k_1<\infty$，转移矩阵和左右入射的振幅都一致趋于点相互作用的对应结果。

**证明。** 令 $\chi_\epsilon=k^2-\lambda/\epsilon$，层内转移矩阵是命题 2.3 的 $P_{\chi_\epsilon}(\epsilon)$。不论 $\chi_\epsilon$ 正负，从三角或双曲函数的幂级数都得到
$$
\begin{aligned}
C_{\chi_\epsilon}(\epsilon)
 &=\sum_{n\ge0}\frac{(-\chi_\epsilon\epsilon^2)^n}{(2n)!},\\
F_{\chi_\epsilon}(\epsilon)
 &=\epsilon\sum_{n\ge0}\frac{(-\chi_\epsilon\epsilon^2)^n}{(2n+1)!}.
\end{aligned}
$$
因 $\chi_\epsilon\epsilon^2=k^2\epsilon^2-\lambda\epsilon=O(\epsilon)$，且 $k$ 在固定有界区间，两个级数减去首项后的绝对值（第二个在除以 $\epsilon$ 后）都一致为 $O(\epsilon)$。例如当 $|\chi_\epsilon\epsilon^2|\le1$，提取一个 $|\chi_\epsilon\epsilon^2|$ 后剩下的是收敛的倒阶乘和。因此 $C_{\chi_\epsilon}(\epsilon)=1+O(\epsilon)$、$F_{\chi_\epsilon}(\epsilon)=\epsilon+O(\epsilon^2)$，从而
$$
-\chi_\epsilon F_{\chi_\epsilon}(\epsilon)=\lambda+O(\epsilon).
$$
四个矩阵元分别趋于 $J_\lambda$ 的对应值。将两端转为自由波振幅，得到
$$
M_\epsilon=G(\epsilon/2;k)^{-1}P_{\chi_\epsilon}(\epsilon)
                            G(-\epsilon/2;k)
   \;\longrightarrow\;G(0;k)^{-1}J_\lambda G(0;k).
$$
在所给正波数区间里，$G$ 与逆阵连续且一致有界，故该极限一致。波的散射系数由定理 2.2 的矩阵元比值给出；分母模至少为 $1$，下界对薄层矩阵和极限矩阵都成立（后者保持流且为实端点规则），所以振幅也一致收敛。$\square$

高度随 $\epsilon^{-1}$ 增大，是留下非零导数跳跃的原因。宽度趋零本身并不保证一个点势；如果高度保持有界，端点矩阵会趋向恒等。这个极限的波数区间避开零，不能顺带断言已经控制低能阈值与薄层宽度一起改变的极限。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（从匹配再算一次转移矩阵）。** 用 $G(0;k)^{-1}J_\lambda G(0;k)$ 直接计算点相互作用的转移矩阵，核对其行列式以及实势矩阵结构，再由式 (2.5) 恢复式 (3.3) 的反射、透射振幅。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（束缚态有多集中）。** 取 $\lambda=-4$。求归一化束缚态、束缚能量、落在 $|x|>a$（$a\ge0$）的概率和 $|x|$ 的期望。概率密度用归一化波函数的平方模。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（两个吸引点能否支持反对称态）。** 在 $x=\pm a$（$a>0$）各放一个强度 $-\gamma$ 的接点，其中 $\gamma>0$。其余地方为自由区，每个接点都按从左向右取导数跳跃。分别求负能偶态、奇态的 $\kappa>0$ 所应满足的方程（$E=-\kappa^2$），并判断各有几个可行的束缚能量。提示：在 $0<x<a$ 取 $\cosh(\kappa x)$ 或 $\sinh(\kappa x)$，在 $x>a$ 取衰减指数。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（低能和弱点势，谁先取极限）。** 对式 (3.3) 的透射率，比较先令 $k\downarrow0$ 再令 $\lambda\to0$ 与先令 $\lambda\to0$ 再令 $k\downarrow0$ 的结果；再取 $\lambda=\mu k$、$\mu\in\mathbb R$ 固定，给出 $k\downarrow0$ 时的透射率，并解释两变量联合极限是否存在。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（固定高度的薄层不会留下同样的点势）。** 令厚度为 $\epsilon$ 的矩形层高度为 $V_\epsilon$。对固定 $k>0$，先直接由式 (2.6) 求 $V_\epsilon=\lambda/\epsilon$ 时透射率的极限。再取 $V_\epsilon$ 一直有界，求端点转移矩阵与透射率的极限，比较二者的物理差别。

</div>
