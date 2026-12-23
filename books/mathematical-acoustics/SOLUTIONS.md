# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由命题 1.5，开开管的基频为 $c/(2L)$，开闭管的基频为 $c/(4L)$。令两者都等于 $215\,\text{Hz}$，分别解得
$$
L_{\text{开开}}=\frac{344}{2\cdot215}\,\text{m}=0.80\,\text{m},
\qquad
L_{\text{开闭}}=\frac{344}{4\cdot215}\,\text{m}=0.40\,\text{m}.
$$
开开管的第二个固有频率是其基频的 $2$ 倍，即 $430\,\text{Hz}$。开闭管的第二个固有频率是其基频的 $3$ 倍，即 $645\,\text{Hz}$；$430\,\text{Hz}$ 不是这支开闭管的固有频率。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 按命题 1.5，开闭管的第 $n$ 个模态满足 $kL=(n-\tfrac12)\pi$。由式 (1.4) 和定义 1.2，压强波节满足 $kx=m\pi$，其中 $m$ 为整数。管内波节要求
$$
0<m\pi<(n-\tfrac12)\pi,
$$
所以 $m=1,\ldots,n-1$，恰有 $n-1$ 个。题设给出 $n=2$，从而
$$
k=\frac{3\pi}{2L},\qquad f=\frac{ck}{2\pi}=\frac{3c}{4L}.
$$
在 $0\le kx\le 3\pi/2$ 内，$\sin(kx)$ 在 $kx=0,\pi$ 处为零，故压强波节为 $x=0,\,2L/3$；$\cos(kx)$ 在 $kx=\pi/2,\,3\pi/2$ 处为零，故速度波节为 $x=L/3,\,L$。这里找的是振幅为零的位置，不是某一时刻恰好压强或速度为零的位置。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 用 $E_p(t)$ 表示压缩能，用 $E_u(t)$ 表示动能。把式 (1.4) 代入式 (1.5)，并以 $S\,dx$ 为体积元，得到
$$
\begin{aligned}
E_p(t)&=\frac{SA^2}{2\rho_0c^2}\cos^2\theta\int_0^L\sin^2(kx)\,dx,\\
E_u(t)&=\frac{SA^2}{2\rho_0c^2}\sin^2\theta\int_0^L\cos^2(kx)\,dx,
\qquad \theta=\omega t+\phi .
\end{aligned}
$$
由命题 1.5，两种管的 $2kL$ 都是 $\pi$ 的整数倍。用二倍角公式积分，有
$$
\int_0^L\sin^2(kx)\,dx=\frac L2-\frac{\sin(2kL)}{4k}=\frac L2,\qquad
\int_0^L\cos^2(kx)\,dx=\frac L2+\frac{\sin(2kL)}{4k}=\frac L2.
$$
因此
$$
E_p(t)=\frac{SLA^2}{4\rho_0c^2}\cos^2\theta,\qquad
E_u(t)=\frac{SLA^2}{4\rho_0c^2}\sin^2\theta.
$$
共同的系数为正，所以两项相等当且仅当 $\cos(2\theta)=0$，即 $\omega t+\phi=\pi/4+m\pi/2$，$m\in\mathbb Z$。两项相加恒为 $SLA^2/(4\rho_0c^2)$，与命题 1.7 的全管能量守恒一致。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 记 $\xi=t-x/c$、$\eta=t+x/c$。按链式法则，
$$
p_t=F'(\xi)+G'(\eta)=-\rho_0c^2u_x,\qquad
\rho_0u_t=\frac{F'(\xi)-G'(\eta)}{c}=-p_x,
$$
所以式 (1.1) 成立。由定义 1.1，左端开口要求 $F(t)+G(t)=0$ 对所有 $t$ 成立，即 $G=-F$。

记 $d=L/c$。消去 $G$ 后，右端的压强和速度为
$$
p(L,t)=F(t-d)-F(t+d),\qquad
u(L,t)=\frac{F(t-d)+F(t+d)}{\rho_0c}.
$$
令 $s=t-d$。右端开口恰要求 $F(s+2d)=F(s)$ 对所有 $s$ 成立；右端封闭则恰要求 $F(s+2d)=-F(s)$。反过来，将任一对应的平移关系代回上式，就得到所需的右端条件；左端已经由 $G=-F$ 保证。

对于题设的余弦函数，令 $\alpha=2d\omega$。两种平移关系分别要求 $\cos(\vartheta+\alpha)=\cos\vartheta$ 或 $\cos(\vartheta+\alpha)=-\cos\vartheta$ 对所有相位 $\vartheta$ 成立。取 $\vartheta=0$ 和 $\vartheta=\pi/2$，得到 $\sin\alpha=0$，而 $\cos\alpha$ 分别为 $1$ 或 $-1$。这些条件也由余弦加法公式保证充分。于是右端开口时最小的正 $\alpha$ 为 $2\pi$，右端封闭时为 $\pi$。两种情况下 $u(0,t)=2F(t)/(\rho_0c)$ 都不恒为零，确实给出非零单频场。因此最低频率分别是
$$
f_{\text{开开}}=\frac{1}{2d}=\frac{c}{2L},
\qquad
f_{\text{开闭}}=\frac{1}{4d}=\frac{c}{4L}.
$$
在开闭管中，平移一趟往返的时间 $2d$ 只会把波形变号；再平移一次才复原。

</div>


## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 令 $k=\pi/L$、$\omega=ck$。速度均值 $D$ 静止不变；第一对模态的导数号为 $+1$。由于正弦和余弦的归一化因子相同，直接用未归一化的幅值可写

$$
\begin{aligned}
p(x,t)&=(P\cos\omega t+Q\sin\omega t)\sin(kx),\\
v(x,t)&=D+(Q\cos\omega t-P\sin\omega t)\cos(kx).
\end{aligned}
$$

初值无其他模态，且代回一阶方程两式均成立。余弦与常函数的内积为零，正弦和余弦的平方积分均为 $L/2$，故

$$
\mathcal E=\frac{L}{2\rho_0 c^2}\left(D^2+\frac{P^2+Q^2}{2}\right).
$$

在 $t=\pi/(2\omega)$ 时，$p=Q\sin(kx)$、$v=D-P\cos(kx)$；实际的质点速度在各处为 $v/Z$。这两幅值确实互换位置但带有一个负号，不能只交换不改符号。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 令 $k=\pi/(2L)$，$\omega=ck$。左闭右开的模态导数号为 $-1$，所以

$$
p=P\cos(kx)\cos(\omega t),\qquad u=\frac{P}{Z}\sin(kx)\sin(\omega t).
$$

左端 $\sin(k\cdot0)=0$，速度为零；右端 $\cos(kL)=0$，声压为零。因为 $P\ne0$ 且声压在左端的非恒定时间函数为 $P\cos(\omega t)$，最小正周期是 $2\pi/\omega=4L/c$。在 $t=\pi/(2\omega)=L/c$ 首次有 $\cos(\omega t)=0$，此时 $u(x,t)=(P/Z)\sin(kx)$。能量守恒并不要求声压在任一时刻都非零：此时全部能量都在动能中。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 对 $n\ge1$，正确用开开的声压正弦基投影：

$$
a_n=P\sqrt{\frac2L}\int_0^L\sin(n\pi x/L)\,dx
=\frac{P\sqrt{2L}}{n\pi}\,[1-(-1)^n].
$$

所有速度系数（包括静态项）均为零。总平方范数为 $LP^2$，而第一模态的平方范数为 $a_1^2=8LP^2/\pi^2$，故只保留基频时的能量占比为 $8/\pi^2$。取前 $N\ge1$ 项，由截断能量公式，

$$
\frac{\mathcal E(p-p_F,v-v_F)}{\mathcal E(p,v)}
=\frac8{\pi^2}\sum_{\substack{n>N\\n\ {\rm odd}}}\frac1{n^2}
\le\frac8{\pi^2}\int_N^\infty \frac{dx}{x^2}
=\frac8{\pi^2 N}.
$$

积分估计用到了 $x^{-2}$ 的单调下降。这里的常值声压是区间内部的 $L^2$ 初值，不是端点上也要取 $P$ 的光滑开开初值。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 双闭时 $v(0,t)=v(L,t)=0$，对光滑解推出 $p_x(0,t)=p_x(L,t)=0$。令 $k_n=n\pi/L$，$n\ge1$，取声压基 $\varphi_n=\sqrt{2/L}\cos(k_nx)$，速度基 $\psi_n=\sqrt{2/L}\sin(k_nx)$。偶、奇延拓分别说明两套基的完备性，其中声压基须加 $\varphi_{\mathrm{st}}=1/\sqrt L$，速度基无需常值。由 $\varphi_n'=-k_n\psi_n$、$\psi_n'=k_n\varphi_n$，按同样的边界消项积分有

$$
A_n'=-ck_n B_n,\qquad B_n'=ck_n A_n.
$$

所以它仍是系数对的旋转，但相对于开开符号反过来。常值模式在声压侧；不靠展开也可看到

$$
\frac{d}{dt}\,\frac1L\int_0^L p(x,t)\,dx=-\frac{c}{L}\,[v(L,t)-v(0,t)]=0.
$$

任意常值 $p$ 配上恒零速度确实满足方程和边界。这与开开管的“静态速度、零静态声压”互换。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 先用 $v_x=-p_t/c$ 恢复空间形状，只剩一个随时间的积分常数。将空间平均固定为 $M$，得到唯一候选

$$
v(x,t)=M-\frac1c\int_0^x p_t(s,t)\,ds
+\frac1{cL}\int_0^L(L-s)p_t(s,t)\,ds.
$$

最后一项恰好抵消第二项的空间平均，这是将 $\int_0^L\int_0^x p_t(s,t)\,ds\,dx$ 交换积分次序所得。剩下要证它满足另一条一阶方程。由波动方程，

$$
\partial_x(v_t+cp_x)=-p_{tt}/c+cp_{xx}=0.
$$

$v_t+cp_x$ 对 $x$ 为常数；其积分等于 $\frac{d}{dt}\int_0^L v\,dx+c[p]_0^L=0$，故该常数为零。因而候选确实给出速度。两个符合要求的速度之差的 $x$ 导数为零，均值又同为 $M$，差只能为零。这个常值信息不能从声压的二阶方程中读出来。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** $Z_{\mathrm R}=Z_{\mathrm L}/2$ 给出 $r=-1/3$、$1+r=2/3$。按传播方向放入时延参数，出射声压为

$$
p_{\mathrm{ref}}(x,t)=-\tfrac13 f(t+x/c_{\mathrm L})\quad(x<0),\qquad
p_{\mathrm{tr}}(x,t)=\tfrac23 f(t-x/c_{\mathrm R})\quad(x>0).
$$

例如 $t>T_0$ 时，反射波的支撑区间为 $[-c_{\mathrm L}t,-c_{\mathrm L}(t-T_0)]$，透射波的支撑区间为 $[c_{\mathrm R}(t-T_0),c_{\mathrm R}t]$。所以长度分别是 $c_{\mathrm L}T_0$ 与 $c_{\mathrm R}T_0=2c_{\mathrm L}T_0$。两者的时间波形只缩放和取反，并没有改变通过界面的时长。由单向能流的平方除以阻抗公式，

$$
\mathcal R=\tfrac19,\qquad
\mathcal T=\frac{Z_{\mathrm L}}{Z_{\mathrm R}}\frac49=\tfrac89.
$$

这两项相加恰为一。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 相等的 $\rho_s c_s$ 与三倍的右侧密度迫使 $c_{\mathrm R}=c_{\mathrm L}/3$。两侧频率相同，波长为 $\lambda_s=2\pi c_s/\omega$，故 $\lambda_{\mathrm R}/\lambda_{\mathrm L}=1/3$。令左侧入射的界面压力复幅值为 $P_{\mathrm{inc}}$。相等的阻抗给 $r=0$、透射率 $1+r=1$，界面两侧压力幅值均为 $P_{\mathrm{inc}}$，速度幅值均为 $P_{\mathrm{inc}}/Z_{\mathrm L}$。然而右侧波数是左侧的三倍，对固定时刻的 $x$ 分布，右侧振荡更密。没有反射是界面条件，不是两侧波长相同。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 这里 $r=3/5$，故 $b_{\mathrm L}=(3/5)f+(2/5)a_{\mathrm R}$。令其恒为零唯一确定 $a_{\mathrm R}=-3f/2$。于是

$$
b_{\mathrm R}=(8/5)f-(3/5)(-3f/2)=5f/2.
$$

任意时刻的输入归一化平方和为 $f^2/Z+(9/4)f^2/(4Z)=25 f^2/(16Z)$；输出只有右侧一项，为 $(25/4)f^2/(4Z)=25 f^2/(16Z)$。如果改用压力平方而不除以各自阻抗，会把这个守恒关系算错。调成反向波形只让一个输出相消，没有造成能量损失。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 写 $\eta=Z_{\mathrm R}/Z_{\mathrm L}$。由匹配式，

$$
b_{\mathrm L}=\frac{\eta-1}{\eta+1}f,\qquad
p(0,t)=\frac{2\eta}{1+\eta}f,\qquad
u(0,t)=\frac{2}{Z_{\mathrm L}(1+\eta)}f,\qquad
\mathcal R=\left(\frac{\eta-1}{\eta+1}\right)^2.
$$

在固定左介质下，当 $\eta\to0$，它们分别趋于 $-f,0,2f/Z_{\mathrm L},1$，对应理想泄压端（开口）。当 $\eta\to\infty$，它们分别趋于 $f,2f,0,1$，对应理想刚性端（闭口）。$f$ 有界使这两个逐项极限对 $t$ 一致。声压的反射符号不同，但两种理想端都不让净能流穿过，因为 $p$ 或 $u$ 为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 左、右阻抗不等。无反射要求 $(9Z-Z)\cos\theta=0$，所以 $\cos\theta=0$；而 $3Z=Z(9Z)/(3Z)$ 保证虚部条件自动满足。因此所有正角频率都是

$$
\omega_m=(m+\tfrac12)\pi\,c_{\mathrm M}/d,\qquad m=0,1,2,\ldots.
$$

在最低角频率处，$\theta=\pi/2$，且 $P(0)=1,\ U(0)=1/Z$，因为左侧没有反射。用层的状态传递矩阵直接得

$$
P(d)=-i(3Z)\,U(0)=-3i,\qquad U(d)=-iP(0)/(3Z)=-i/(3Z).
$$

它们满足 $P(d)=9Z\,U(d)$，且右行能流 $|P(d)|^2/(18Z)=1/(2Z)$ 与入射值一致。若 $\theta=\pi$，输入阻抗退回 $9Z$，左侧压力反射系数变成 $(9Z-Z)/(9Z+Z)=4/5$；同一层并不在整个频段消除反射。

</div>


## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 写 $\mathcal Z_{\mathrm L}=\rho c/A_{\mathrm L}$，则 $\mathcal Z_{\mathrm R}=\mathcal Z_{\mathrm L}/3$。令反射、透射压力复幅值为 $r,t$。压力连续给 $1+r=t$，体积流量连续给 $(1-r)/\mathcal Z_{\mathrm L}=t/\mathcal Z_{\mathrm R}$，联立得 $r=-1/2,\ t=1/2$。两份出射平均功率分别是入射功率的

$$
|r|^2=\frac14,\qquad
\frac{\mathcal Z_{\mathrm L}}{\mathcal Z_{\mathrm R}}|t|^2=\frac34.
$$

接头上各侧总流量幅值都是 $3/(2\mathcal Z_{\mathrm L})$，除以各自截面积后，左侧总质点速度 $u_{\mathrm L}$ 的复幅值为 $3/(2\rho c)$，而右侧为 $1/(2\rho c)$，左是右的三倍。直接令速度连续会违反接头的质量平衡。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 基频比是 $\sqrt{\lambda_1/\lambda_{\mathrm{flat}}}$，由 (4.7) 得

$$
\frac{\sqrt3}{2}\le\frac{f_1}{f_{\mathrm{flat}}}\le \frac{2}{\sqrt3}.
$$

写 $\widetilde A(x)=A(L-x)$、$\widetilde P(x)=P(L-x)$。则 $\widetilde A\widetilde P'=-(A P')(L-x)$，再次求导使两个负号相消，所以 $\widetilde P$ 在新截面中仍解同一特征值的压力方程。两端泄压时两边仍取零，而反演两次就是原函数，故不是单向包含，而是特征值集合完全相同，模态也一一对应。如果原来左刚右泄，则 $\widetilde P(0)=0,\ \widetilde P'(L)=0$，即反演同时把两种边界换位，不能据此宣称只翻管形、不翻边界时混合谱也不变。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 两根管的 $S''/S$ 都是 $\alpha^2$，且 $\psi$ 两端取零，故正角频率的集合相同，都是 $c\sqrt{\alpha^2+(n\pi/L)^2}$。令 $k_0=\pi/L$，第一根管的正基本压力可写为 $P(x)=e^{-\alpha x}\sin(k_0x)$。在 $(0,L)$，

$$
P'(x)=e^{-\alpha x}\sin(k_0x)\bigl[k_0\cot(k_0x)-\alpha\bigr].
$$

余切严格递减，由正无穷变为负无穷，导数因此恰好由正转负一次。波腹在 $x_*=\arctan(k_0/\alpha)/k_0\in(0,L/2)$。第二根管取 $e^{\alpha x}\sin(k_0x)$，它等于 $e^{\alpha L}P(L-x)$，故波腹为 $L-x_*$。频率虽一样，探头沿管移动看到的压力峰值位置却不同。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 变换使 $\psi''+k^2\psi=0$，右端取零的非零解为 $\psi(x)=C\sin(k(L-x))$。左端要求 $\psi'(0)=\beta\psi(0)$，即 $-k\cos(kL)=\beta\sin(kL)$。若 $\sin(kL)=0$，则 $k>0$ 和 $\cos(kL)=\pm1$ 使方程不可能成立，所以可写成

$$
\theta\cot\theta=-\beta L,\qquad \theta=kL.
$$

在 $(0,\pi/2)$ 左侧为正，不会出现根；在 $[\pi/2,\pi)$ 左侧从零严格降到负无穷，因为导数为 $\cot\theta-\theta\csc^2\theta<0$。故该区间恰有一根并且是第一根（零特征值已由 (4.5) 排除）。右侧随 $\beta$ 严格减小，根严格增大；若 $\beta L\to+\infty$，根必趋向 $\pi$，否则左侧在离 $\pi$ 有正距离的子区间上有下界。对应的角频率趋于 $\pi c/L$，不是从压力变量错误保留 $\psi'(0)=0$ 会得到的 $\pi c/(2L)$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 记 $k_0=\pi/L$，则 $P_0=\sqrt{2/L}\sin(k_0x)$，$\lambda_0=k_0^2$。设 $b=\cos(2k_0x)$，有

$$
|P_0'|^2-\lambda_0 P_0^2=\frac{2k_0^2}{L}\cos(2k_0x),\qquad
\int_0^L b\bigl(|P_0'|^2-\lambda_0 P_0^2\bigr)\,dx=k_0^2.
$$

第二个等式用了 $\int_0^L\cos^2(2k_0x)\,dx=L/2$。故 $\lambda_\epsilon=\lambda_0(1+\epsilon+o(\epsilon))$，而 $f_\epsilon/f_0=\sqrt{\lambda_\epsilon/\lambda_0}=1+\epsilon/2+o(\epsilon)$。从积分看，原模态的压力梯度能超过压力能处是两端，那里给正的面积扰动；压力能占先的中段则给负扰动。两类改变在一阶频移中同号累加。导数正，所以足够小的正 $\epsilon$ 确实提高基频。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** $r=(3-1)/(3+1)=1/2$，所以一圈留下 $1/4$ 的能量。令 $\tau=2L/c$，由 (5.6)，

$$
E(3\tau)/E(0)=1/64>1/100,\qquad
E(4\tau)/E(0)=1/256<1/100.
$$

能量连续且单调，首次达到 $1\%$ 的时刻严格在 $(3\tau,4\tau)$。但每圈内能量掉下来的时段由初始波包的分布决定。例如在展开坐标中把 $w_0$ 支撑限制在 $(L-h,L)$，每圈的右端撞击都挤在开头 $h/c$ 内；改为 $(L,L+h)$，就挤在每圈最后 $h/c$。取 $0<h<L$ 时这两组撞击时段不相交，所以精确时刻不可能只由管的参数确定。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 在展开坐标中，初始位置 $y_0\in(L,L+h)$ 已在负载之后；向前遇到的下一处负载是在直线坐标 $3L$。所需时间为 $(3L-y_0)/c$。波包初始振幅处处一而匹配端没有反射，所以在任意时刻能量比例恰是还没到达负载的那段初始区间长度除以 $h$。即

$$
\frac{E(t)}{E(0)}
=
\begin{cases}
1,&0\le t\le (2L-h)/c,\\[2mm]
(2L-ct)/h,&(2L-h)/c<t<2L/c,\\[2mm]
0,&t\ge 2L/c .
\end{cases}
$$

因此这个初值在任何 $t<2L/c$ 都还留有正能量，证实统一上界不能缩短。这并不要求波包的每个位置都正好花一整圈，关键是支撑中有点可以无限靠近负载的下游一侧。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 两端反射规则给 $r_-=-1/2$、$r_+=1/2$。模态存在当且仅当 $e^{\sigma\tau}=r$，即

$$
\sigma_-=\frac{-\log 2+i(2m+1)\pi}{\tau},\qquad
\sigma_+=\frac{-\log 2+2im\pi}{\tau},\qquad m\in\mathbb Z.
$$

因此最小正振荡角频率分别为 $\pi/\tau$ 与 $2\pi/\tau$。正反射一组还有 $m=0$ 的不振荡衰减模态。两组幅值包络的指数率同为 $\log 2/\tau$；能量率为 $2\log 2/\tau$，任意初值两组都满足每圈能量乘 $1/4$ 的关系。相同的反射幅值并不确定相位格的位置。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 记 $\eta=2\mathcal Z/M$。(5.11) 给出 $0<t<T$ 时 $q_{\mathrm{end}}=a_0(1-e^{-\eta t})/\mathcal Z$，$t>T$ 时入射为零，故 $q_{\mathrm{end}}=a_0(1-e^{-\eta T})e^{-\eta(t-T)}/\mathcal Z$。于是反射声压为

$$
b(L,t)=
\begin{cases}
a_0 e^{-\eta t},&0<t<T,\\
-a_0(1-e^{-\eta T})e^{-\eta(t-T)},&t>T .
\end{cases}
$$

入射能量是 $a_0^2T/\mathcal Z$。两段反射能量的和为

$$
\frac{a_0^2}{2\eta\mathcal Z}
\bigl(1-e^{-2\eta T}+(1-e^{-\eta T})^2\bigr)
=\frac{a_0^2}{\eta\mathcal Z}(1-e^{-\eta T}).
$$

所以能量比为 $(1-e^{-\eta T})/(\eta T)$，在 $T\downarrow0$ 时趋于一，在 $T\to\infty$ 时趋于零。直流阻抗等于管的特性阻抗，不能由此判断短脉冲不反射；刚开始时端流量还来不及响应，而入射停了以后还有一段惯性释放。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 写 $\theta=\omega L/c$。此时 $\omega M/\mathcal Z=4\theta/\pi$，所以基频的相位条件是 $\theta+\arctan(4\theta/\pi)=\pi/2$。左侧严格递增，$\theta=\pi/4$ 恰使两项各为 $\pi/4$，得 $\omega_1=c\pi/(4L)$。

另一种核对从动量方程开始：在右端，$p_x=-(\rho/A)\dot q$，并有 $p=M\dot q$，因而 $P'(L)=-\mathcal Z P(L)/(cM)$。左刚性端取 $P(x)=C\cos(\omega x/c)$。右端条件化为 $\theta\tan\theta=\mathcal Z L/(cM)=\pi/4$；在 $(0,\pi/2)$ 左侧严格递增，第一根仍为 $\pi/4$。两端条件同时排除了非零静态模态：静态时 $q$ 为零且 $p$ 恒定，纯惯性端又要求该常数为零。

低频附加长度为 $\delta_0=4L/\pi$，给出的近似为 $\omega_{\mathrm{low}}=c\pi/[2(L+4L/\pi)]$。其与精确基频的比为 $2/(1+4/\pi)<1$。这里真实相位对应的是 $\delta_{\omega_1}=L$，小于 $\delta_0$，因此把低频附加长度固定采用会把有效管长估大。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 写 $J=\begin{pmatrix}0&Z\\1/Z&0\end{pmatrix}$，则 $T(Z,\theta)=\cos\theta\,I-i\sin\theta\,J$，且 $J^2=I$。两矩阵相乘后，$I$ 与 $-iJ$ 的系数分别为角和的余弦与正弦，故得到 $T(Z,\theta_1+\theta_2)$。右行波上 $P=ZQ$，状态是 $J$ 的 $+1$ 特征方向，乘子为 $\cos\theta-i\sin\theta=e^{-i\theta}$。左行波上 $P=-ZQ$，是 $-1$ 特征方向，乘子为 $e^{i\theta}$。在使用 $e^{i\omega t}$ 的约定下，这两个符号恰对应向右和向左传播。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 式 (6.2) 在四分之一波时给输入阻抗 $Z^2/(3Z)=Z/3$，在半波时给 $3Z$。四分之一波时，由右端反传得 $Q_{\mathrm l}=i(Z_{\mathrm L}/Z)Q_{\mathrm r}=3iQ_{\mathrm r}$。左端平均功率为
$$
\tfrac12(Z/3)|Q_{\mathrm l}|^2
=\tfrac12(Z/3)\cdot9|Q_{\mathrm r}|^2
=\tfrac12(3Z)|Q_{\mathrm r}|^2,
$$
与右端相等。阻抗在左端变小并不代表有功率在管段内部被消耗，因为同一负载下左右的体积流量幅值不同。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 令 $\theta=\omega\ell/c$。式 (6.4) 在 $0<\theta<\pi/2$ 变为 $\tan^2\theta=1/4$，故 $\omega_1=(c/\ell)\arctan(1/2)$。交换两段后为 $\tan^2\theta=4$，所以 $\widetilde\omega_1=(c/\ell)\arctan2$。均匀管的第一角频率是 $(c/\ell)\pi/4$，处在这两数之间。因为 $\arctan(1/2)+\arctan2=\pi/2$，两频率之和等于 $(c/\ell)\pi/2$，即均匀值的两倍。这里的比较依赖两段传播时间相等。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 左端压力为零，只能以 $(0,Q_0)^{\mathsf T}$ 出发，$Q_0\ne0$。右端压力等于 $(T_2T_1)_{12}Q_0=-i(Z_1+Z_2)\sin\theta\cos\theta\,Q_0$，故第 $n$ 个正根为 $\theta=n\pi/2$（$n\ge1$），即 $\omega_n=n\pi c/(2\ell)$。中间状态由第一段给出
$$
(P,Q)=(-iZ_1\sin\theta\,Q_0,\ \cos\theta\,Q_0).
$$
第一根 $\theta=\pi/2$ 时流量为零而压力不为零，是流量节点；第二根 $\theta=\pi$ 时压力为零而流量不为零，是压力节点。总频率在此边界组合下不随阻抗比改变，不代表每个模态的流量、压力幅度都不变。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 代入式 (6.2)，
$$
Z_{\mathrm{in}}=i\frac{X\cos\theta+Z\sin\theta}{\cos\theta-(X/Z)\sin\theta}.
$$
分式的分子、分母在抽掉前面的 $i$ 后都是实数，故分母非零时输入阻抗纯虚。取 $X=Z$、$\theta=\pi/4$，分母为零、分子非零，输入端关系为 $Q_{\mathrm l}=0$，相当于刚性。无论以右端纯虚负载或左端零流量计算 $\operatorname{Re}(P\overline Q)/2$，功率均为零。管内可以存储声能，但该条件没有造成平均损失。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 原胞元矩阵 $M=M_2M_1$，从接头开始先走第二段、再走下一格的第一段，故新矩阵为
$$
M_1M_2=M_1(M_2M_1)M_1^{-1}.
$$
共轭矩阵是 $M_1$，所以特征值、迹和行列式不变。但只有一格的左刚右泄管，左端可取的初始状态必须在 $Q=0$ 的轴上，右端状态必须在 $P=0$ 的轴上。这两个轴一般不会在共轭变换下同时保持，因此驻波用的是矩阵的具体元素而非迹。第六章的两等长段交换例已经给出不同的第一角频率。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** $g=(4+1/4)/2=17/8$，于是 $2/(1+g)=16/25$。在 $[0,\pi]$，间隙为
$$
\arcsin(4/5)<\theta<\pi-\arcsin(4/5).
$$
在 $\theta=\pi/2$ 时，$M=\operatorname{diag}(-4,-1/4)$。正向衰减方向是状态 $Y=(0,iQ)^{\mathsf T}$ 的轴，即各个同相位格点上压力为零；这并不意味着胞元内部压力处处为零。单格幅值模乘 $1/4$，所以指数率为 $\log4/d$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 将 $\sin\theta=4/5$ 代入 $\Delta=1-(25/8)\sin^2\theta$ 得 $\Delta=-1$。此时 $M_{12}=-(Z_1+Z_2)\cos\theta\sin\theta=-12(Z_1+Z_2)/25\ne0$，故 $M\ne-I$。由 Cayley–Hamilton，$N:=M+I$ 非零而 $N^2=0$。对两个维度来说，这样的 $N$ 秩为 $1$，核也恰一维。分解 $M=-(I-N)$ 得
$$
M^n=(-1)^n(I-nN).
$$
在 $\ker N$ 中的状态只交替变号，其他状态因 $NY\ne0$ 而有线性项，不能把两个方向都当作传播通道。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 对 $N$ 格，式 (7.4) 给 $a=(-4)^N$。当 $N=1$，式 (7.5) 给 $r=-15/17$、$t=-8/17$，两端阻抗相同故反射功率比为 $225/289$、透射功率比为 $64/289$，相加恰为 $1$。对任意 $N$，
$$
|t_N|=\frac{2\cdot4^{-N}}{1+4^{-2N}},
\qquad
\frac{|t_{N+1}|}{|t_N|}
=\frac14\frac{1+4^{-2N}}{1+4^{-2N-2}}\longrightarrow\frac14.
$$
所以透射压力模的长链衰减因子与胞元的衰减根的模一致。这里不是在说每增加一格恰损失固定的功率比例，前后端反射的影响体现在分母中。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 若两阻抗相同，则 $g=1$、$\Delta=\cos(\theta_1+\theta_2)$，所以 $|\Delta|\le1$。若两阻抗不同，$g>1$。在 $\omega=\pi/(\tau_1+\tau_2)$ 时，$\theta_1+\theta_2=\pi$ 且两相位都在 $(0,\pi)$，所以
$$
\Delta=\cos(\theta_1+\theta_2)-(g-1)\sin\theta_1\sin\theta_2
=-1-(g-1)\sin\theta_1\sin\theta_2<-1.
$$
迹随频率连续，且此处是严格不等式，故有一个含该频率的开区间仍满足 $\Delta<-1$，即存在开间隙。这里没有假定两段传播时间相等。

</div>



## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 换成米制单位，$S=2\cdot10^{-4}\,\mathrm m^2,\ell=0.04\,\mathrm m,V=5\cdot10^{-4}\,\mathrm m^3$，故 $S/(\ell V)=10\,\mathrm m^{-2}$。由（8.4），
$$
f_{\mathrm H}=\frac{170\sqrt{10}}{\pi}\,\mathrm{Hz}\approx171.1\,\mathrm{Hz}.
$$
腔截面 $A=0.005\,\mathrm m^2$，所以 $L=V/A=0.10\,\mathrm m$。$k_{\mathrm H}=\sqrt{10}\,\mathrm m^{-1}$ 给出两段相位约 $0.1265,0.3162$。在这个两段模型里，定理 8.4 保证分布频率比集总值低，虽不能用这两个相位直接声称现实瓶子的测量误差。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** $1/(MC)=4$，解 $\ddot\xi+4\xi=0$，用给定初值有
$$
\xi(t)=3\cos(2t)-\sin(2t),\qquad
q(t)=-6\sin(2t)-2\cos(2t).
$$
由（8.3），$\dot{\mathcal E}=0$；代初值便有 $\mathcal E=2\cdot4/2+9/(2/8)=40$。颈部动能与腔体压缩势能可以互换，但总和不变。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** 现在方程为 $\ddot\xi+\dot\xi+4\xi=0$。特征根是 $-1/2\pm i\sqrt{15}/2$，记 $\omega_{\mathrm d}=\sqrt{15}/2$，则
$$
\xi(t)=e^{-t/2}\left(3\cos(\omega_{\mathrm d}t)-\frac{1}{\sqrt{15}}\sin(\omega_{\mathrm d}t)\right).
$$
在零时刻，包络的导数贡献 $-3/2$，正弦项贡献 $-1/2$，恰得初速度 $-2$。自由振荡角频率 $\omega_{\mathrm d}<2$，而定压幅值的流量响应（8.2）仍在 $X=0$、即 $\omega_{\mathrm H}=2$ 处最大。另一方面，自由响应满足 $\dot{\mathcal E}=-2q^2\le0$，没有能量增长。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** 依定理 8.3，第一根在 $0<k\ell<\pi/2$，故 $\tan^2(k\ell)=1/4$ 在该区间只给 $\tan(k\ell)=1/2$。第一角频率为 $(c/\ell)\arctan(1/2)$；而 $k_{\mathrm H}\ell=1/2$，所以频率比为 $2\arctan(1/2)\approx0.92730$。正切在别的分支也可能平方等于 $1/4$，但它们给不出比这个首根更小的正角频率；这个事实依赖两段的边界条件及首区间，而不能仅从平方后的公式猜测。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 集总公式中 $V=AL$ 变为 $4V$，故频率乘 $1/2$。记 $b=\sqrt{S/A}>0$，分布模型的频率从 $(c/\ell)\arctan b$ 变成 $(c/\ell)\arctan(b/2)$。由于反正切在正半轴严格递增，分子比原值小；又因其导数 $1/(1+t^2)$ 在正半轴严格下降，经积分比较两个半区间，有 $\arctan(b/2)>\frac12\arctan b$。故实际这一模型中的变化倍数严格大于 $1/2$ 且小于 $1$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 当 $Z_{\mathrm b}=1+i$，代入（9.1）得 $r=(-2+i)/5,\ t=(3+i)/5$。功率比分别为 $|r|^2=1/5,\ |t|^2=2/5,\ \mathcal A=2/5$。当 $Z_{\mathrm b}=i$，得 $r=(-1+i)/2,\ t=(1+i)/2$，故反射、透射各占 $1/2$，耗散为零。后一种情形的透射变小是因为反射回来，不是被侧支吸收。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 固定 $R>0$ 时，式（9.2）的分子与频率无关，分母随 $X^2$ 严格增大。$X(\omega)=M\omega-1/(C\omega)$ 在 $\omega>0$ 上严格递增，唯一零点是 $\omega_{\mathrm H}$，故峰值唯一。若同时在 $R>0$ 内优化，由 $(2R-Z_0)^2=0$ 的唯一解 $R=Z_0/2$ 取得全局最大 $1/2$。此时 $Z_{\mathrm b}=Z_0/2$，给 $r=-1/2,\ t=1/2$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 共用的接头压力为 $P$，两只侧支的流量分别为 $P/(iX)$ 与 $-P/(iX)$，总流量为零。所以主线接头像没有侧支一样，满足 $1+r=t$ 及 $1-r=t$，从而 $r=0,\ t=P=1$。每个侧支的流量都非零，只是相消。每个阻抗又是纯虚数，所以它们各自平均功率为零；接头透射完全不妨碍有储能振荡。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 由（9.3），正、负两种 $X$ 给半迹 $2$、$-2$。由（7.2），第一种的乘子为 $2\pm\sqrt3$，衰减的是 $2-\sqrt3$；第二种的乘子为 $-2\pm\sqrt3$，衰减的是 $-2+\sqrt3$。两者的模同为 $2-\sqrt3=1/(2+\sqrt3)$，故沿正向的指数衰减率都为 $\log(2+\sqrt3)/d$。负乘子还使状态每格多一次变号。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 这里 $m=2$，定理 9.4 的极限为 $1+Z_0d/(4Mc)=2$。置 $k=2\pi/d$，相应段内 $Q=iP'/(k Z_0)=(ia/Z_0)\cos(ks)$。它在两端都是 $ia/Z_0$，而相邻段的流量为零。由 $Q_{\mathrm b}=Q_--Q_+$，左端侧支的流量是 $-ia/Z_0$，右端侧支的流量是 $ia/Z_0$，两幅值均为 $|a|/Z_0$，且相位相反。它们与出入两方向的声流符号一致；在两端压力都为零时没有平均功率传入左右相邻段。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 归一平方频率为 $(\omega/(c\pi))^2=n_x^2/4+n_y^2+n_z^2$。最小正值 $1/4$ 只能来自 $(1,0,0)$，故频率 $c\pi/2$ 重数 $1$。下一个平方值 $1$ 来自 $(2,0,0),(0,1,0),(0,0,1)$，频率 $c\pi$、重数 $3$。若 $n_y$ 或 $n_z$ 非零再加上非零的 $n_x$，值至少 $5/4$，不会插到两者之间。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 条件是 $0<n_x^2+n_y^2+n_z^2\le4$。和为 $1$ 给 $(1,0,0)$ 的三个排列；和为 $2$ 给 $(1,1,0)$ 的三个排列；和为 $3$ 仅 $(1,1,1)$；和为 $4$ 为 $(2,0,0)$ 的三个排列。故重数逐层是 $3,3,1,3$，总数 $10$。空间常数未计入。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $x$ 方向因子为 $1$，平方积分给 $L_x$。在 $y,z$ 方向余弦频数非零，各自的平方平均为 $1/2$，给 $L_y/2,L_z/2$。所以范数平方为 $V/4$，范数为 $\sqrt V/2$，要归一需乘 $2/\sqrt V$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 新体积为 $2V$，故在相同 $K$ 下主系数变为 $V/(3\pi^2)$，是旧主项的两倍。$(0,1,0)$ 的频率 $c\pi/L_y$ 不受影响；$(1,0,0)$ 的频率从 $c\pi/L_x$ 变成 $c\pi/(2L_x)$。这两个例子也表明不能用同一个倍率变换每个频率。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 整体缩放后每个同编号波数变成 $\tilde\kappa_n=\kappa_n/s$。因此 $\tilde\kappa_n\le K$ 当且仅当 $\kappa_n\le sK$。两边的非零三元组完全相同、重数也按相同指标计，故 $\tilde N(K)=N(sK)$ 对每个 $K$ 成立。由渐近式推系数乘 $s^3$ 只是这一精确关系的一个结果。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 归一模态 $\phi_{1,0,0}=\sqrt{2/V}\cos(\pi x/L_x)$，所以 $g=\sqrt{V/2}\,\phi_{1,0,0}$。正交性给 $b_{1,0,0}=\sqrt{V/2}$，别的 $b_n$ 都为零。这里 $y,z$ 的常数依赖选出了它们的零编号，而整体常数模仍不包含在输入内。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 反射时 $g$ 变号、偶数 $n_x$ 的模态不变，故这些 $b_n=-b_n$，只能是零。奇数 $n_x$ 虽可能有非零 $b_n$，但模态变号、$\rho$ 不变，故它们的 $r_n=0$。于是每一项都不产生读数：偶数从零数据不激发，奇数有响应也被读取抹去。由 (11.2)，总读数恒为零。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 顶点为 $\sigma_*^2=9-2(1/2)^2=17/2$，故峰频 $\sqrt{17/2}$。分母平方在顶点是 $(9-17/2)^2+17/2=35/4$，幅度为 $2/\sqrt{35}$。在 $\sigma=3$ 时分母模为 $2\gamma\sigma=3$，幅度 $1/3$，且 $2/\sqrt{35}>1/3$（平方比较为 $4/35>1/9$）。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 分母的模平方为 $(1-\sigma^2)^2+4\sigma^2=1+2\sigma^2+\sigma^4=(1+\sigma^2)^2$，所以幅度为 $1/(1+\sigma^2)$，对 $\sigma>0$ 严格下降。其非负频率域最大值在 $\sigma=0$，没有内部峰值；这也符合 $\omega_n^2=1\le2\gamma^2=2$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 新正交基取 $e_+=(1,1)/\sqrt2,e_-=(1,-1)/\sqrt2$。输入坐标成为 $(\sqrt2,0)$，读取坐标成为 $(0,\sqrt2)$。同频模态的分母一样，读取为这两个向量内积除以共同分母，值为零。输入向量不为零，所以相应的空间谐波不是零；零的是所选读取泛函对它的结果。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 通分写成
$$
R(z)=\frac{9-z+3(1-z)}{(1-z)(9-z)}
=\frac{12-4z}{(1-z)(9-z)}.
$$
故 $\nu=3$，位于两极点之间。导数为 $1/(1-z)^2+3/(9-z)^2$，在三处等于 $1/4+1/12=1/3$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 此时分式是 $1/(1-z)-1/(4-z)=3/[(1-z)(4-z)]$，在任何有限非极点都不是零。区间 $(1,4)$ 内两分母异号，加上两个相反的模态权重，得到的实际贡献却同号，不会抵消。第十二章交错定理要求的同权正系数在这里缺失。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 与 $b$ 垂直的单位向量是 $(-2,1)^\top/\sqrt5$，故压缩的一维矩阵为 $((4\cdot1+5)/5)=(9/5)$。原响应是 $1/(1-z)+4/(5-z)$，通分分子为 $9-5z$，零点也恰是 $9/5$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** $\sigma_0=\sqrt3$，$R'(3)=1/3$。由 (12.4) 得
$$
R_\gamma(\sqrt3)=-\frac{2i\sqrt3}{3}\gamma+O(\gamma^2),\qquad
|R_\gamma(\sqrt3)|=\frac{2\sqrt3}{3}\gamma+O(\gamma^2).
$$
幅度的误差界可直接用三角不等式；这个计算只选在原频率上，不需要定位新的凹口最低点。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 前两个模态分母相同，权重 $1^2+2^2=5$ 应合并，第三个权重是 $1^2=1$。于是只有极点一、四，响应 $5/(1-z)+1/(4-z)$ 的分子是 $21-6z$，零点为 $7/2$。不同的可见极点数是二，空间模式的三维并不在标量分式中给出三个不同的极点。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 由 (13.1)，$a_1=4(3-1)/(9-1)=1$，$a_2=4(3-9)/(1-9)=3$。若没有总权重，只能恢复权重比 $1:3$ 及响应的有理形状；同时将两权重乘任意正数不改变极点和零点。需要一项绝对振幅或等价的 $T$ 才能定出尺度。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 逐项用 (13.1) 算得
$$
a_1=\frac{12(2-1)(6-1)}{(4-1)(9-1)}=\frac52,\quad
a_2=\frac{12(2-4)(6-4)}{(1-4)(9-4)}=\frac{16}{5},\quad
a_3=\frac{12(2-9)(6-9)}{(1-9)(4-9)}=\frac{63}{10}.
$$
三者均正，分母统一到十后分子相加为 $25+32+63=120$，总权重十二。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 用给定矩得到
$$
\det(H_1-zH_0)
=\det\begin{pmatrix}8-4z&18-8z\\18-8z&44-18z\end{pmatrix}
=8z^2-32z+28.
$$
根是 $\mu_1=2-1/\sqrt2,\ \mu_2=2+1/\sqrt2$。$m_0=4,m_1=8$ 要求总权重四、加权平均为两点中值二，所以 $a_1=a_2=2$。设 $r=1/\sqrt2$，则 $m_3=2[(2-r)^3+(2+r)^3]=2(16+12r^2)=44$，与输入相同。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 可见权重只有 $2^2=4$，故填入所有阶数均为 $m_r=4\cdot1^r=4$。边长一的矩阵 $(4)$ 正定，边长二已为
$$
\begin{pmatrix}4&4\\4&4\end{pmatrix}
$$
且秩一，因而最多恢复一个可见极点。第二模态权重零，改变它的频率也不会改变任何一阶加权矩；因此这组读数无法辨认第二模态的频率。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 零点零在最小极点一的左侧，而极点四、九之间没有零点，已违反严格交错，不能属于该模型。若仍把有理形状按 (13.1) 的极限方式写出，第一权重被迫为 $(0-1)(2-1)/[(4-1)(9-1)]=-1/24$，与正权重相反。即使拟合残差很小，也不能把这项当作同权输入–读取的模态能量。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 对角谐波矩阵的两项为 $s^2+2s+1=(s+1)^2$ 和 $s^2+4$；$B$ 仅激励并读取第一坐标，故 $Y(s)=s/(s+1)^2$。在 $s=2i$ 时完整的位移方程因第二坐标的零系数而奇异，但该坐标的外力也为零。即使任意加上第二坐标的同频振动，$B^\top\dot q$ 也不改变；第一项在此处不为零，端口有理式没有极点。内部振型存在与某个端口是否看见它，是两个问题。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** $\omega=1$ 时，位移方程为
$$
\begin{pmatrix}3+2i&1\\1&3\end{pmatrix}Q=\binom10 ,
\qquad
Q=\frac{1}{8+6i}\binom{3}{-1},\qquad V=iQ.
$$
端口只读取 $V_1$。因为 $\operatorname{Re}(3i/(8+6i))=18/100$，平均输入功率是 $9/100$。耗散一侧给 $\tfrac12 V^*CV=|V_1|^2=9/(8^2+6^2)=9/100$。这和例题中在另一频率的零功率并不矛盾。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 直接由 (14.3)，两项导纳为 $Y_{11}=i/i=1$ 和 $Y_{22}=i/(8+2i)=(2+8i)/68=1/34+2i/17$；非对角元为零。由于两个端口输入的平方模都为一，$U^*YU$ 就是两项导纳之和，平均功率为 $\tfrac12(1+1/34)=35/68$。本例两个响应彼此不耦合，输入相差九十度不改变各自功率；不能据此忽略有耦合时的交叉项。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 从力到速度的传递函数是 $s/(s^2+s+1)$，在 $s=1$ 为 $1/3$。仅把读数反号，传递函数也反号，在此为 $-1/3$。反号没有改变方程或阻尼：真正的外力做功还是 $u\dot q$，并非 $u(-\dot q)$。用后一读数构成的二次型不再是 (14.2) 的输入功率，实部的负号不能归因于系统变成有源。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 记 $\sigma=\operatorname{Re}s>0$。一方面由 (14.4) 的计算，$\operatorname{Re}(V^*WV)\ge \sigma(1+\lambda_{\min}(K)/|s|^2)\|V\|^2$。另一方面 $WV=BU$，实部至多 $|V^*BU|\le\|V\|\|B\|\|U\|$。非零 $V$ 时消去一个 $\|V\|$；为零时所需界显然成立。再用 $\|Y(s)U\|=\|B^\top V\|\le\|B\|\|V\|$ 即得式子。分母第一项是惯性 $sI$ 的实部，第二项是回复项 $s^{-1}K$ 的实部的下界；阻尼的实部非负，这里只把它舍去。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** $\ker C=\operatorname{span}(e_2)$。$K$ 在频率平方 $1$ 的特征空间 $\operatorname{span}(e_1,e_2)$ 上与它交出 $\operatorname{span}(e_2)$，在频率平方 $4$ 的空间没有交集，故 $\mathcal N=\operatorname{span}(e_2)$。其余两个坐标指数衰减，最终能量为 $\tfrac12(\dot q_2(0)^2+q_2(0)^2)$。总阻尼的迹是 $3>0$，但它覆盖的是第一、三方向，不负责消耗第二方向的能量。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 可取 $D=\sqrt\gamma\,u^\top$，核是 $u^\perp=\operatorname{span}((1,-1)^\top)$。$K=\operatorname{diag}(1,4)$ 时，两个一维本征空间分别由 $e_1,e_2$ 张成，两者与 $u$ 的内积都非零，故在各自的一维空间上 $D$ 单射，所有初态指数衰减。$K=I$ 时，唯一的本征空间是整个二维平面，在其上 $D$ 不单射；向量 $(1,-1)^\top$ 给频率为一的无耗振型。不是阻尼强度变了，而是发生了固有频率重复，允许两方向在阻尼读数处长期相消。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** $\Delta=4-1=3$。代入 (15.4)，系数
$$
\frac{1}{2i(3+i)}=\frac{1}{-2+6i}=-\frac1{20}-\frac{3i}{20}.
$$
所以该模态的振幅衰减率首项是 $\varepsilon^2/20$，能量的衰减指数首项是其两倍。虚部使频率从 $1$ 降到 $1-3\varepsilon^2/20+O(\varepsilon^4)$，度量的是振荡快慢变化，并不是额外的能量耗散。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 待最大化的量为 $g(\gamma)=\gamma/[2(\Delta^2+\gamma^2\omega_d^2)]$，其导数是
$$
g'(\gamma)=\frac{\Delta^2-\gamma^2\omega_d^2}{2(\Delta^2+\gamma^2\omega_d^2)^2}.
$$
它在 $0<\gamma<|\Delta|/\omega_d$ 为正，之后为负。因此唯一最大点为 $\gamma=|\Delta|/\omega_d$，最大值为 $1/(4|\Delta|\omega_d)$。增大阻尼强度不一定让弱耦合的余振更快消失；此处只比较固定 $\gamma$ 下的二阶系数，结论不替代对任意有限参数的直接谱计算。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 对非零复特征向量 $z$ 取 $q(t)=e^{st}z$，$\dot q(t)=se^{st}z$。Hermitian 能量为
$$
E_{\mathbb C}(t)
=\tfrac12 e^{2\operatorname{Re}(s)t}\left(|s|^2\|z\|^2+z^*Kz\right)
=e^{2\operatorname{Re}(s)t}E_{\mathbb C}(0).
$$
这是实部解和虚部解的实能量之和，因为方程系数为实且 $K$ 对称。因此若 (15.2) 对所有实初态成立，也对这个复解成立。设有统一 $\alpha>0$，由 (15.4) 可选一个非零足够小的 $\varepsilon$ 使 $\operatorname{Re}s_+(\varepsilon)>-\alpha$。于是 (15.2) 要求 $e^{2(\alpha+\operatorname{Re}s_+(\varepsilon))t}\le M(\varepsilon)$ 对所有 $t$ 成立；左侧却随 $t$ 无界，即使允许 $M$ 随 $\varepsilon$ 变也不可能。

</div>


## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 两距离的第二、三坐标差相同，第一坐标平方差为 $(x_1+y_1)^2-(x_1-y_1)^2=4x_1y_1>0$，所以直接项必先于这条左墙反射。另一墙附近的源与接收点可能使该墙反射只略比直接路长；比较不同墙要使用各自的镜像距离，不能按任意墙的名字排序。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 对 $\Omega$ 积分，散度定理给空间平均的二阶时间导数为 $c^2|\Omega|^{-1}\int_{\partial\Omega}\partial_\nu u=0$。初平均为零，初平均速度为 $\bar g$，故平均是 $t\bar g$。模态核中只有常数归一模态 $\phi_0=|\Omega|^{-1/2}$ 的空间积分不为零，其因子恰为 $t$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 在第一方向，可能镜像坐标为 $8n\pm2$，距接收坐标 $1$ 的前几项为 $1,3,5,\ldots$；其余两方向距接收坐标 $2$ 的最小值为零，次小为 $4$ 且各有两种。于是直接距离 $1$ 重数一，反射后的最早距离 $3$ 重数一，再一层距离 $\sqrt{1+4^2}=\sqrt{17}$，由在第二、三方向之一作一次反射产生，重数四。两方向同时发生非零改变量或第一方向再远一层，都不可能比这些更早。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 相互垂直的平面反射分别改变独立正交坐标的符号，故 $S_1S_2=S_2S_1$。四个不同像为 $y,S_1y,S_2y,S_1S_2y$，硬壁偶反射下各权重一。构造取不同反射群元素，不按同一元素有多少种写法重复计数。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 对每一面墙作奇反射，两次反射还原符号，所以仍有同一周期镜像位置，但相对符号乘 $\sigma_1\sigma_2\sigma_3$。球平均保持奇性，解在每面墙为零。常数函数只有零函数能同时满足这些边界，故没有空间常数零频项；分离变量的正弦基所有频率严格为正。

</div>


## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 每条同编号距离乘 $s$，因此新的时间累计条数为 $N(cT/s)$；距离倒数的质量乘 $1/s$，所以 $S_{\rm new}(T)=s^{-1}S(T/s)$。代入渐近式得计数的体积系数除以 $s^3$，以及 $S_{\rm new}(T)\sim T^2/(2s^3V)$，正好对应新的房间体积。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 八个符号类各有相同的立方主项，而 $\sum_{\boldsymbol\sigma}\sigma_1\sigma_2\sigma_3=0$，带符号相加后只剩 $O(R^2)$。分部求和仍成立，因为有限和里可逐项乘该符号。此时端点项除以 $R$ 为 $O(R)$，被积函数在大 $u$ 时是 $O(u^2)/u^2=O(1)$，给一项 $O(R)$。换 $R=cT$ 并乘常数得 $O(T)$。这里只界定净带符号的质量，未把绝对值逐条相加。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 该窗满足 $\Delta\to\infty,\Delta/T\to0$，代入得条数 $\sim(4\pi c^3/V)T^{5/2}$，质量 $\sim T^{3/2}/V$。窗内每条路的距离都与 $cT$ 同阶，其质量额外带一个 $T^{-1}$，所以少一个幂次。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 点源在时间上的强度为阶跃函数。Duhamel 公式把响应写为 $\int_0^T G_N(t,x,y)\,dt=S(T)$（恰在跳变时刻可取右连续值），主项为 $T^2/(2V)$。这是某个接收点的线性场响应。声能要用场的时间、空间导数的平方在房间内积分；点源还可能带来局部奇性，所以不能由一个点的一次时间积分推出能量律。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 在 $T\ge1$ 取 $F(T)=T^3+T^2\sin T/4$，其导数至少 $(3-1/4)T^2-T/2>0$；在 $[0,1]$ 可用一段线性非减函数接上。差分除以 $T^2$ 得 $3\pi-\tfrac12\sin T+O(1/T)$，因为 $\sin(T+\pi)=-\sin T$，故不收敛。这说明累计主项的 $O(T^2)$ 余项可以在固定宽度的差分中仍和预期主项同阶。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 通量律下 $u=\cos\theta$ 的密度是 $2u$，均值 $\int_0^1 2u^2du=2/3$，超过一半的概率 $1-(1/2)^2=3/4$。若只取内半球的均匀方向，角面积 $2\pi\sin\theta\,d\theta$ 使 $u$ 在 $[0,1]$ 上均匀，两个量都为 $1/2$。通量律偏向更接近法线的方向，因为这些方向投射的有效面积更大。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 平均自由程 $4V/S=480/150=3.2$ 米。平均撞壁率 $c/(3.2)=93.75$ 次每秒，所以两秒内的平均次数为 $187.5$。单条轨迹的计数仍为整数，非整数只是对起始相点取平均后的结果。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** $R=2$ 给通量抽样的 $\mathbb E_\mu\ell=8/3$、$\mathbb E_\mu\ell^2=8$。因此按室内相点抽整弦，其均值为 $8/(8/3)=3$，平均剩余距离为 $3/2$。整弦从按碰壁改成按室内相点时有长度偏置，所以均值从 $8/3$ 增为三；而固定同样的整弦，沿它均匀开始后只剩平均一半要走。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 原平均段长是二。长度一的新概率为 $(1/2)\cdot1/2=1/4$，长度三的新概率为 $(1/2)\cdot3/2=3/4$。按各段条件平均剩余长度 $1/2,3/2$ 加权，得 $1/8+9/8=5/4$，也等于 $\mathbb E_\mu\ell^2/(2\mathbb E_\mu\ell)=(1+9)/(2\cdot4)$。不能直接先对原弦长平均再取一半，那会得到一。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 在通量律下，墙上位置对面积均匀，面积 $S_0$ 的区域占比 $S_0/S$。给定墙位置，余弦至少 $a$ 的条件概率是 $\int_a^1 2u\,du=1-a^2$，与位置无关，因此标记集合通量为 $(S_0/S)(1-a^2)$。代入命题 18.2，得到 $cTS_0(1-a^2)/(4V)$。如果统计的是碰壁前而不是反射后方向，法向分量符号相反但绝对值相同，计数不变。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** $\lambda=cS/(4V)=93.75$，所以 Poisson 模型的衰减率为 $93.75/5=18.75$，定时模型为 $93.75\log(5/4)\approx20.92$。用 $6\log(10)$ 除以这两个数，得 $T_{\rm S}\approx0.737$ 秒、$T_{\rm E}\approx0.660$ 秒；Sabine 形式更长。这里算的是指定模型的指数衰减时间，不是拿一个实测区间直接反推材料系数。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 一次保留比例为一的概率 $1/4$、为 $1/2$ 的概率 $3/4$，所以平均保留比例是 $5/8$。独立连乘，平均剩余能量相对于初值为 $(5/8)^n$。先取自然对数再平均则是 $n[(1/4)\log1+(3/4)\log(1/2)]=-(3/4)n\log2$，其指数为 $2^{-3n/4}$。平均能量是乘数的算术平均，而对数平均的指数是几何平均；对 $n>0$，乘数并非恒定，由严格 Jensen 不等式后者更小。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** $N_t$ 总为整数，若它几乎处处等于一个常数，则其期望也必须是该整数。命题 18.2 的平均值 $\lambda t$ 非整数，所以 $N_t$ 非常量。因 $s\mapsto r^s$ 严格凸，命题 19.2 的 Jensen 步骤严格；这个推导不需要知道方差是多少。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 球室的指数率是 $75\log(5/4)$，定时模型给 $112.5\log(5/4)$，前者为后者的 $2/3$。这比的是长时间每秒的对数衰减率；球室的衰减另有 $t^{-1}$ 因子，不应将它整个换成一个只有指数的曲线。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 一条声线在时间 $t$ 内经过的总距离是 $ct$；若它共撞壁 $N_t$ 次，可拆成未必完整的首尾段和中间若干整弦，至多 $N_t+1$ 段。每一段都不超过房间直径 $D$，故 $ct\le(N_t+1)D$。由于 $\log r<0$，有 $r^{N_t}\le r^{ct/D-1}$，对初始相点取平均即得上界。球室直径为 $2R$，定理 19.3 给相同的指数率 $\gamma=c[-\log r]/D$，且有 $C t^{-1}e^{-\gamma t}$ 的下界。对任何更快的指数率 $\gamma'>\gamma$，这个下界与 $e^{-\gamma't}$ 的比值趋于无穷，所以没有固定前因子能让较快指数统一作为上界。

</div>
