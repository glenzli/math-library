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

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

方格内 $R=W/\pi=\sqrt2$。D 允许的正整数下标只有 $(1,1)$，故每格计数为 $1$；N 还允许 $(0,0),(1,0),(0,1)$，因此每格计数为 $4$。对 L 形的两种外墙，都有
$$
 3\le N_B^\Omega(\pi\sqrt2)\le 12.
$$
真正面积为 $3$，且 $v_2/(2\pi)^2=1/(4\pi)$、波速为 $1$，因此高频计数是 $3W^2/(4\pi)+O(W)$。具体有限频率的夹逼不能直接用这个渐近主项代替。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

N 空间比 D 多数至少一个坐标为零的下标。在两条非负坐标轴上分别新增 $1,\ldots,\lfloor W/\pi\rfloor$ 的正下标，原点只数一次，所以差为
$$
 1+2\lfloor W/\pi\rfloor.
$$
若 $W/\pi$ 为整数 $m>0$，两轴上 $(m,0)$ 和 $(0,m)$ 的频率恰好等于 $W$，给出的公式都将它们纳入，因为按 $\omega\le W$ 数。若 $W=0$，只有 N 的原点一项。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

设总容积为 $V$，共同因子 $v_3/(2\pi)^3$ 可约去。不均匀房间的速度加权容积是
$$
 \frac V2\left(c^{-3}+(2c)^{-3}\right)=\frac{9V}{16c^3},
$$
匀速比较房间则为 $V(3c/2)^{-3}=8V/(27c^3)$。故不均匀主系数除以匀速主系数为 $243/128$。慢速格的影响不能用与快格做算术平均而抵掉。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

令 $\Omega_1=(0,1)^2\cup((2,3)\times(0,1))$，$\Omega_2=(0,3)\times(0,1)$。N 的零本征函数满足 $\nabla u=0$，即在每个连通分支各自为常数。故小域有两个独立零模，大矩形只有一个。命题 20.2 比的是固定房间的高频主项，零频这一个差不产生 $W^d$ 的变化。D 的放大不等式利用 $H^1_0$ 的延零；在被并入的缝隙处，N 模的常数延零会跳跃，通常不在大域的 $H^1$ 中。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

圆环面积是 $\pi(R^2-r^2)$。在常数波速 $c$ 下，由推论得到
$$
 N_{\mathrm D}(W)=\frac{R^2-r^2}{4c^2}W^2+o(W^2).
$$
网格内外近似的误差集合都离两条圆周不超过 $\delta=\sqrt2h$。对足够小的 $h$，半径 $s\in\{r,R\}$ 的这条邻带面积为 $\pi[(s+\delta)^2-(s-\delta)^2]=4\pi s\delta$。于是体积误差为 $O(h)$。但乘上主项的 $W^2$ 后，误差为 $O(hW^2)$；同时切缝越来越多，小格误差常数也不保持固定。具体地从单位格胞估计，每小格的余项为 $O(1+hW)$，$O(h^{-2})$ 个小格给 $O(h^{-2}+W/h)$。合起来取 $h=W^{-1/2}$ 可得 $O(W^{3/2})$ 的一条粗界，不足以给出 $O(W)$。这不排除用别的方法得到更好的余项。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

取 $\eta=1/2$，右端的相位因子为 $(-1)^m$。正负半整数成对，所以用 (21.2) 的一半：
$$
 Z_{L,\mathrm{DN}}(t)
 =\frac L{\sqrt{4\pi t}}\left(1-2e^{-L^2/t}
 +O(e^{-4L^2/t})\right).
$$
第一个指数修正来自 $m=\pm1$，各符号为负。其余 $|m|\ge2$ 有 $m^2\ge4+(|m|-2)$，以几何级数求和得到括号内的界。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

全 N 的热迹代数部分为 $(L\rho+1/2)^2=L^2\rho^2+L\rho+1/4$；全 D 的部分为 $(L\rho-1/2)^2=L^2\rho^2-L\rho+1/4$。相减时面积项和角点常数项消掉，墙项相减为 $2L\rho$。直接用 $Z_{L,\mathrm{NN}}-Z_{L,\mathrm{DD}}=1$ 还有
$$
 Z_{L,\mathrm{NN}}^2-Z_{L,\mathrm{DD}}^2
 =Z_{L,\mathrm{NN}}+Z_{L,\mathrm{DD}}
 =2L\rho+O_L(t^{-1/2}e^{-L^2/t}),
$$
给出同样的代数项与更细的差值余项。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

三个因子为 $2\rho,\ 3\rho+1/2,\ 4\rho-1/2$，乘积为
$$
 24\rho^3+\rho^2-\tfrac12\rho.
$$
第一个方向的两面墙各为 $3\cdot4=12$，一正一负抵消；第二个方向两面 N 墙面积共 $2(2\cdot4)=16$；第三个方向两面 D 墙面积共 $2(2\cdot3)=12$。净带符号面积是 $4$，除以 $4$ 恰为 $\rho^2$ 的系数 $1$。第一对的端点常数为零，因此无角点常数项。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

题目使用的是角频率平方，不是波数平方。因为 $\omega^2=4\lambda$，应把热参数设为 $t=4\tau$，此时 $\rho=(16\pi\tau)^{-1/2}$。代数三项为
$$
 (\rho+\tfrac12)^2
 =\frac1{16\pi\tau}+\frac1{4\sqrt{\pi\tau}}+\frac14.
$$
前两项依次对应面积与全 N 四面墙，最后一项来自四个正号角点。余项由定理给出 $O(\tau^{-1}e^{-1/(4\tau)})$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

第一种布置的两个因子是 $\rho+1/2$ 与 $\rho-1/2$，代数部分为 $\rho^2-1/4$；第二种两个因子都是 $\rho$，代数部分为 $\rho^2$。面积项都为 $\rho^2$，各有两条单位长度的 N 与 D 墙，故墙项都消失。第一种四个角都由一 D 一 N 相接，各角贡献 $-1/16$；第二种四角中同号与异号搭配各有两个，贡献相互抵消。这是单独的墙面积合计看不到、但角项能区分的信息。

</div>

## 第二十二章

[返回第二十二章习题](22_robin_end_conditions_and_exact_phase_quantization.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1。** 第零支满足 $k_0L=\arctan(h/k_0)$，故 $0<k_0<\pi/(2L)$；存在唯一根已由相位函数的递增性保证。由于 $h/k_0\ge 2Lh/\pi\to\infty$，右边趋于 $\pi/2$，所以 $k_0\to\pi/(2L)$。这正是两端一硬一零压时的最低波数，不是双零压的 $\pi/L$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2。** 若 $\lambda=0$，能量式右端三个非负项之和为零，先得 $u'=0$，所以 $u$ 常数；若任一 $h_i>0$，还迫使这个常数为零，不成模态。只有 $h_0=h_L=0$ 时非零常函数满足条件。此时两相位均为零，正根为 $k_n=n\pi/L$（$n\ge1$），左端硬条件取余弦解，故对应函数可取 $\cos(n\pi x/L)$；常数单独对应 $n=0$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3。** 设 $\lambda_0=k_0^2$，$h>0$ 小时由常函数的试探界有 $\lambda_0\le2h/L$。三角方程给
$$
\lambda_0=h^2+2h k_0\cot(k_0L)
=\frac{2h}{L}+h^2-\frac{2hL}{3}\lambda_0+O(h^3).
$$
第一次估计给 $\lambda_0=2h/L+O(h^2)$；放回右侧含 $\lambda_0$ 的项，得 $\lambda_0=2h/L-h^2/3+O(h^3)$，正是式（22.4）在 $H=2h$、$h_0h_L=h^2$ 时的值。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4。** 命题 22.3 给 $\lambda_n-\kappa_n^2=2h/L+O(n^{-2})$，极限为 $2h/L$。平方差是 $(k_n-\kappa_n)(k_n+\kappa_n)$：第一因子约为 $h/(L\kappa_n)$，第二因子约为 $2\kappa_n$，一个变小、一个变大，积有有限的非零极限。波数本身趋近不要求波数平方的差也趋零。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5。** 对 $G(k_n)=n\pi$ 直接隐式求导，给
$$
\frac{\partial k_n}{\partial h_0}=
\frac{k_n/(k_n^2+h_0^2)}
{L+h_0/(k_n^2+h_0^2)+h_L/(k_n^2+h_L^2)} >0 .
$$
因而在任一正根分支上增大左端参数会升高波数；$h_0=0$ 的正根也可取右导数。全硬边界的零根不属于此公式的适用对象，应使用最低特征值的弱端点展开。

</div>

## 第二十三章

[返回第二十三章习题](23_robin_heat_traces_and_weighted_wall_corrections.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1。** 两种边界的参数和都为 $2h$，所以式（23.1）中 $\sqrt t$ 的系数都为 $-2h/\sqrt\pi$。最低特征值则还含乘积项。用式（22.4），对 $(h,h)$ 有 $2h/L-h^2/3+O(h^3)$，对 $(2h,0)$ 有 $2h/L-4h^2/3+O(h^3)$；前者比后者高 $h^2+O(h^3)$。因此这一阶热迹相同，不保证低模相同。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2。** 此时 $B=6hL^2$，故所要抵消的系数是 $3L/(8\sqrt\pi)-6hL^2/(4\pi^{3/2})$。令它为零，得到 $h=\pi/(4L)>0$。抵消只涉及这一阶的正棱项和负墙响应，并非与全硬壁相等；全硬壁的此项本来是正值，且全硬壁含零模，正参数房间并无零模。弱形式的极小极大比较还给各谱值都不低于硬壁谱，故对固定 $t>0$ 其整份热迹也不同。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3。** 两个首项相乘给 $L_1L_2/(4\pi t)$。一个首项乘另一份的 $1/2$，合计给 $(L_1+L_2)t^{-1/2}/(4\sqrt\pi)$。常数来自两个常数相乘及一个首项乘另一份的 $\sqrt t$ 项，因此总展开为
$$
\frac{L_1L_2}{4\pi}t^{-1}
+\frac{L_1+L_2}{4\sqrt\pi}t^{-1/2}
+\frac14-\frac{L_1H_2+L_2H_1}{2\pi}+O(\sqrt t).
$$
例如 $H_1$ 配的是垂直于第一坐标轴的两边长度 $L_2$，所以交叉方向不是记号错误，而是墙长加权。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4。** 左端相位恒零，右端趋于 $\pi/2$，故 $k_n\to(n+1/2)\pi/L$。用 $e^{-t(n\pi/L)^2}$ 作固定 $t$ 的可和控制项，热迹趋于一硬一零压的混合热迹。若先取 $t$ 小且右端参数固定有限，扣主项后得到常数 $1/2$；若先让右端参数趋无穷，混合热迹的常数是 $0$（命题 21.1）。所以两种顺序仍不同，但不是双强边界情形的 $1/2$ 与 $-1/2$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5。** 房间几何未改，$V=24$、$S=52$。甲的唯一带参数墙面积为 $3\cdot4=12$，故 $B=2h\cdot12=24h$；乙的相应面积是 $2\cdot4=8$，故 $B=3h\cdot8=24h$。因此两方案的三个系数都是
$$
\frac{24}{(4\pi)^{3/2}},\qquad\frac{52}{16\pi},\qquad
\frac9{8\sqrt\pi}-\frac{6h}{\pi^{3/2}}.
$$
在这一阶已知几何时，可以恢复总的面积加权参数 $B$，却不能由它区分墙的具体方向、位置或各参数分配；这里没有声称整条谱也相同。

</div>

## 第二十四章

[返回第二十四章](24_waveguide_cutoffs_and_modal_power.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 写 $b=2h$ 后，$\lambda_{mn}=(\pi/h)^2(m^2/4+n^2)$。最小的正值由 $(m,n)=(1,0)$ 取到，截止频率为 $\pi c/(2h)$。下一个不同正值是 $(\pi/h)^2$，由 $(2,0)$ 与 $(0,1)$ 同时取到，截止频率为 $\pi c/h$。它们具有相同阈值，但在截面上仍是两个正交图案。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 有 $(\omega/c)^2-\lambda_j=\lambda_j/4$，所以 $q_j=\sqrt{\lambda_j}/2$。因此相速度 $\omega/q_j=\sqrt5\,c$，而由 (24.4)，群速度 $c^2q_j/\omega=c/\sqrt5$。两者的乘积为 $c^2$；这里相速度大于 $c$ 并不推出群速度也大于 $c$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 模态幅值以 $e^{-\kappa x}$ 变化，故降到入口一半发生在 $x=(\log 2)/\kappa$。这一支的导纳是 $-\mathrm i\kappa/(\rho\omega)$，所以 $\tfrac12\operatorname{Re}(P\overline{U_x})=0$，在该截面和其他任何截面都没有平均纵向功率。半幅衰减读的是压力，不是原有的实功率减半。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 记正交归一的截面振型为 $\phi_1,\phi_2$。压力为 $a e^{-\mathrm i q x}\phi_1+b e^{-\kappa x}\phi_2$；速度的两项分别乘 $q/(\rho\omega)$ 和 $-\mathrm i\kappa/(\rho\omega)$。在 $\frac12\int_D P\overline{U_x}\,dA$ 里，两份交叉项因 $\int_D\phi_1\overline{\phi_2}\,dA=0$ 消失。第二个对角项纯虚，故取实部后只剩 $q|a|^2/(2\rho\omega)$，没有 $b$ 的贡献。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 因 $\lambda_j=(\omega_j/c)^2$，
$$
q_j=\frac{\sqrt{2\omega_j\epsilon+\epsilon^2}}{c}
 \sim\frac{\sqrt{2\omega_j\epsilon}}{c},\qquad
v_g=\frac{c^2q_j}{\omega}
 \sim c\sqrt{\frac{2\epsilon}{\omega_j}}.
$$
当 $\epsilon=0$，纵向方程是 $p_j''=0$，解为常数加线性项，在半无限管中有界只保留常数。它的纵向速度为零，与传播支趋近截止时导纳趋零相符。

</div>

## 第二十五章

[返回第二十五章](25_waveguide_mode_matching_and_evanescent_slab.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 常数模态的纵向波数为 $q_s=\omega/c_s$，因此 $Y_s=1/(\rho_s c_s)=1/Z_s$。将这个倒数代入 (25.1)，得
$$
R=\frac{Z_2-Z_1}{Z_2+Z_1},\qquad T=\frac{2Z_2}{Z_2+Z_1}.
$$
这与第三章法向平面波的结果相同；横向振型非零时才必须用改变过的纵向波数与导纳。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** $Y_2/Y_1=-\mathrm i$，所以 $R=(1+\mathrm i)/(1-\mathrm i)=\mathrm i$，$T=2/(1-\mathrm i)=1+\mathrm i$。其模分别为 $1,\sqrt2$。右面的导纳纯虚，故功率透射率为零，反射功率比例为一。透射压力的模大于入射压力，只表示界面附近有一个较大的衰减场；该场的压力和速度不同时达到同向极值，不输出平均功率。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 当 $B=Y_0$，式 (25.4) 变成 $1/[1+\sinh^2(\kappa d)]=\operatorname{sech}^2(\kappa d)$。代入 $\cosh(\log2)=(2+1/2)/2=5/4$，得功率透射率 $16/25$。若把相同材料一直延伸到右方无穷远，只保留一支衰减解，功率透射率反而为零；有限厚度与右边的再次匹配是这里产生透射的条件。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 当 $d\to\infty$，$\sinh^2(\kappa d)\sim e^{2\kappa d}/4$。式 (25.4) 分母的常数 $1$ 相对这一增长项可略去，故
$$
\mathcal T_d\sim
\frac{16}{(B/Y_0+Y_0/B)^2}\,e^{-2\kappa d}.
$$
功率的指数率是 $\kappa$ 的两倍，这与场的幅值自身不是同一个指数率。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 此时 $B/Y_0\to0$，而 $Y_0/B$ 按 $1/\kappa$ 增大；与之相乘的 $\sinh(\kappa d)\sim\kappa d$ 刚好抵消这一小参数。因此
$$
\mathcal T_d\longrightarrow
\frac{1}{1+(Y_{0,c}\rho_{\rm s}\omega_c d/2)^2}.
$$
虽然 $\sinh(\kappa d)$ 单独趋零，连着导纳比的乘积并不必趋零，所以不能先设 $\kappa=B=0$ 后按两项各自的数值猜透射率。

</div>

## 第二十六章

[返回第二十六章](26_baffled_apertures_and_far_field_directivity.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 在 (26.1) 令新变量 $u=y-b$，得 $p_b(x,z)=p(x-b,z)$，即完整声场随振膜平移。远场变换中有
$$
V_b(k\sigma)=e^{\mathrm ik\sigma\cdot b}V(k\sigma).
$$
相位因子随方向变，但模为一。因此不同的整体平移可以有完全相同的远场幅值；这不表示近场或复声压也相同。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 在沿长边的主平面内，(26.5) 的第一因子在 $\sin\theta=\lambda/(4\lambda)=1/4$ 首次为零，故 $\theta=\arcsin(1/4)$，约为 $14.48$ 度。沿短边时最大参数为 $k(\lambda/2)/2=\pi/2$，还没到第一个非零根 $\pi$，所以连掠射极限也没有零点。两条主平面不同，与驱动速度是否同相无关。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 利用平移相位，变换为
$$
V(k\sigma)\left[e^{\mathrm ikds_1/2}-e^{-\mathrm ikds_1/2}\right]
=2\mathrm iV(k\sigma)\sin(kds_1/2).
$$
它总在法线方向 $s_1=0$ 相消。第一主平面取 $s_1=\sin\theta>0$，阵列因子的首个额外零点满足 $\sin\theta=\lambda/d$；若 $d>\lambda$，它在 $\theta=\arcsin(\lambda/d)$，若相等则只在掠射边界，若 $d<\lambda$ 连边界也没有额外零点。原振膜自己的方向因子可能另有零点，不应与这个平移差造成的零点合并计数。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 归一化到 $\|g\|_1$ 后，误差界为 $(1+ka/2)/(r/a-1)$。在两处分别为 $4/19\approx0.211$ 和 $4/99\approx0.0404$。第二处能保证对 $\|g\|_1$ 的绝对误差小于百分之五；在任何远场零点，$V(k\sigma)=0$，对它谈相对误差没有定义。所以哪怕第二个界很小，也不能保证该方向有限距离的压力恰为零。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 由于零阶积分为零，指数的 Taylor 余项在支撑上统一可控，故 $V(k\sigma)=\mathrm ik\,\sigma\cdot\boldsymbol m+O(k^2)$。半球内 $s_1,s_2$ 的平方积分各为 $2\pi/3$，对称性使交叉积分为零。于是
$$
\mathcal P=\frac{\rho c\,k^4}{12\pi}|\boldsymbol m|^2+O(k^5).
$$
若矩也为零，则直接用统一 $V=O(k^2)$ 得 $\mathcal P=O(k^6)$。这里的语句是对固定的 $g$ 极限成立，不能让 $g$ 的振幅随 $k$ 无界变动还沿用同一个余项常数。

</div>

## 第二十七章

[返回第二十七章](27_circular_piston_radiation_impedance.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 在 (27.2) 令 $z$ 下降到零，得
$$
\frac{p(0,0^+)}{g_0}=\rho c(1-e^{-\mathrm iK})
=\rho c\bigl[K^2/2+O(K^4)+\mathrm i(K+O(K^3))\bigr].
$$
面平均阻抗的实部首项也为 $\rho c K^2/2$，但虚部线性系数是 $\rho c\,8/(3\pi)$，而中心系数是 $\rho c$。所以只测中心尤其不能把它当成整个振膜的惯性负载。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 由弦长矩，$I_1/I_0=1/4$、$I_2/I_0=1/8$，所以
$$
D_0(q)=1-\frac{q^2}{8}+\frac{q^4}{192}+O(q^6),\qquad
|D_0(q)|^2=1-\frac{q^2}{4}+\frac{5q^4}{192}+O(q^6).
$$
同一半径与频率下正面 $q=0$，归一化为一。掠射方向 $q=K$，比正面少 $K^2/4+O(K^4)$；$\sin\theta=1/2$ 的方向 $q=K/2$，只少 $K^2/16+O(K^4)$。这个比较是功率强度比，不是压力振幅比。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 独立取 $y,y'$ 均匀布在同一圆盘，均值为零，且各自的 $\mathbb E|y|^2=a^2/2$，故 $\mathbb E|y-y'|^2=a^2$。在 (27.3) 的原双重积分中，以 $\sin(ks)/s=k-k^3s^2/6+O(k^5s^4)$ 总成实部，得
$$
\frac{R}{\rho c}=\frac{k^2S}{2\pi}
 -\frac{k^4Sa^2}{12\pi}+O(K^6)
=\frac{K^2}{2}-\frac{K^4}{12}+O(K^6).
$$
虚部先让 $\cos(ks)$ 取一，用 (27.5) 得 $k(8a^3/3)/S=8K/(3\pi)$。余项有 $\cos(ks)-1=O(k^2s^2)$，而 $s\le 2a$，故是 $O(K^3)$。这一算式只用圆盘的矩和重合面积，不用特殊函数表。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 用 $D_0(q)^2=1-q^2/4+O(q^4)$ 及 $\int_0^{\pi/2}\sin^3\theta\,d\theta=2/3$，(27.8) 给
$$
\frac{R}{\rho c}=\frac{K^2}{2}\left(1-\frac{K^2}{6}+O(K^4)\right).
$$
于是 $Q=2+K^2/3+O(K^4)$，零频的参照因子为二，说明基准使用了全空间均匀源。如果基准只均匀向前半空间辐射，相同功率的基准声强大一倍，$Q$ 应改为 $1+K^2/6+O(K^4)$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 对同一振膜和速度，功率为 $S|g_0|^2R/2$，而 $R$ 的首项随 $\omega^2$ 变化，故把频率减半后，新旧比为 $1/4+O(K^2)$（$K$ 指原频率的无量纲数）。同时
$$
S\,\mathrm iX
=\mathrm i\omega \frac{8\rho Sa}{3\pi}
+\mathrm i\rho c S\,O(K^3).
$$
因此有效附加质量为 $8\rho Sa/(3\pi)=8\rho a^3/3$。相量惯性力与速度相位相差四分之一周期，不应把这个质量解释成额外的有功功率。

</div>

## 第二十八章

[返回第二十八章](28_viscous_slit_admittance_and_wall_layer.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 零频方程为 $\mu u''=-G$，补上两个零壁值即得 $u(x)=G(a^2-x^2)/(2\mu)$。其平均值是 $U=Ga^2/(3\mu)$，于是 $Z=3\mu/a^2$，是实的正值。式 (28.5) 中虚部的一阶项趋零、余项也趋零，实部恰有上述极限。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 在非零驱动下，$|U|^2>0$。从 (28.4) 除以 $|U|^2$，实部为 $\mu\langle|u_x|^2\rangle/|U|^2>0$（壁面为零、内部不恒零），对应真实功率损失；虚部为 $-\omega\rho_0\langle|u|^2\rangle/|U|^2<0$，对应在 $e^{-\mathrm i\omega t}$ 约定下的惯性项。反换时间因子时，复幅值关系是原关系的共轭，$Z$ 的实部不变、虚部翻号；物理耗散没有随记号改变。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** $u_x=-Gx/\mu$，所以
$$
\mu\langle|u_x|^2\rangle
=\frac{|G|^2}{\mu}\langle x^2\rangle
=\frac{|G|^2 a^2}{3\mu}=G\overline U .
$$
稳态关系中没有惯性虚部。若只把这个结果用于随时间正弦变动的准稳近似，周期平均后的耗散还应乘 $1/2$；这里的式子保留的是题设的幅值算术约定。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 微分 (28.2) 得 $u_x(a)=-\mathrm iGq\tanh(qa)/(\omega\rho_0)$。由于 $\mu\mathrm i/(\omega\rho_0)=1/q^2$，有
$$
\mu u_x(a)=-\frac{G}{q}\tanh(qa)\ \longrightarrow\ -Ga.
$$
上壁外法向为 $+\partial_x$ 时，这就是轴向牵引分量；取反法向后同一个应力张量给出的牵引变号，极限成为 $+Ga$。这不是把动力黏度或压力梯度的符号改掉。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 固定平均速度时 $G/U=3\mu/a^2$，所以 $a$ 减半需四倍梯度。固定单位缝宽流率时 $G/Q=3\mu/(2a^3)$，所以需八倍梯度。差的一倍来自缝宽也减半：为了保持同一总体流率，已经被挤窄的截面还必须把平均速度提高一倍。

</div>

## 第二十九章

[返回第二十九章](29_thermoviscous_slit_compressibility_and_dispersion.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** $f_t\to1$ 给 $C_{\rm eff}\to1/P_0$，$f_t\to0$ 给 $C_{\rm eff}\to1/(\gamma P_0)$，所以等温与绝热压缩率之比为 $\gamma$。根据 $\langle\varrho\rangle/\rho_0=C_{\rm eff}P$，同幅度的压强扰动下，等温极限的平均密度响应幅度更大。能把热及时传给壁，就不会像绝热时那样因温升增加压力，固定压力因而可以多压入一些质量。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** $\nu=\alpha$ 时 $\delta_v=\delta_t$，式 (29.4) 的衰减首项系数由只计黏性时的 $\delta_v$ 变为 $\delta_v+(\gamma-1)\delta_v=\gamma\delta_v$。故两者比为 $7/5$。这是薄层展开的**首阶衰减**的比例，不是任意频率下总的复波数或每个截面内温度的精确比例。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 有效压力扩散系数为 $a^2P_0/(3\mu)$，故半间距减半使系数变为四分之一。式 (29.5) 的 $\operatorname{Im} k$ 是 $\sqrt{3\mu\omega/(2a^2P_0)}$，则翻倍。低频扩散长度按扩散系数的平方根变，不是与它本身成比例。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 这一个权重取一时，
$$
f_t=\frac{\lambda}{\lambda-\mathrm i\lambda}=\frac{1+\mathrm i}{2},
\qquad
C_{\rm eff}=\frac{(\gamma+1)+\mathrm i(\gamma-1)}{2\gamma P_0}.
$$
因 $\gamma>1$，两个部分均严格为正。真实平缝中的热源在截面是常数，在零温度壁值的 Dirichlet 模态基底中不可能只等于一个本征函数：本征函数在两壁为零，而这个常数不为零；若两者在内部几乎处处相等，由内部连续性与端点极限也会冲突。单模近似可以讨论，但不能把它当成该截面方程的精确解。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 取 $\Theta=P/(\rho_0c_p)$，其横向导数为零，既满足绝热壁也令 (29.1) 两边同为零。对齐次差方程乘其复共轭并积分，边界通量为零，实部逼出导数恒为零，再由非零频率的方程逼出常量也为零；故该温度幅值唯一。用理想气体关系得 $C_{\rm eff}=1/(\gamma P_0)$。这里只去掉通过壁面的热通量；速度仍在固壁零值，(28.4) 的黏性耗散仍存在。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 乘积 $\phi_{mn}=2(ab)^{-1/2}\sin(m\pi x/a)\sin(n\pi y/b)$ 的平方积分为一，因为一维正弦的平方积分是区间长度的一半。对奇数 $m$，正弦在第一方向的积分为 $2a/(m\pi)$，偶数 $m$ 则为零；第二方向同理。因此 $m,n$ 均奇时 $\int_\Omega\phi_{mn}=8\sqrt{ab}/(\pi^2 mn)$，$w_{mn}=64/(\pi^4m^2n^2)$，否则为零。正方形设 $a=b=\ell$。因首个遗漏的非零权重对应 $10\pi^2/\ell^2$，正性与遗漏权重和给
$$
\frac{32\ell^2}{\pi^6}
\leq m_1\leq
\frac{32\ell^2}{\pi^6}+
\left(1-\frac{64}{\pi^4}\right)\frac{\ell^2}{10\pi^2}.
$$
上界用下一个可见本征值，不是把所有高模都误算成该本征值。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 对原域解的频率改成 $s^2\omega$，再令 $\widetilde v(x)=s^2v(x/s;s^2\omega)$。二阶微分抵消前面的 $s^2$，频率项则正好成为 $-\mathrm i s^2\omega v$，故 $\widetilde v$ 满足新域的单位源问题，零迹也不变。换元后新均值为
$$
\widetilde M_d(\omega)=s^2 M_d(s^2\omega).
$$
于是 $\widetilde m_1=s^2m_1$，按均速定义的静态阻抗为原先的 $s^{-2}$。新面积为 $s^2A$，按体积流量定义的静态阻抗则为原先的 $s^{-4}$。这两个尺度不能互换。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 下界由 $h$ 的严格正方差：$m_2-m_1^2=\langle|h-m_1|^2\rangle$；等号将迫使 $h$ 为常数，与单位源零边值问题冲突。分量上 $\lambda_j^{-2}\leq\lambda_j^{-1}/\lambda_1$，因此求和给 $m_2\leq m_1/\lambda_1$。人工双模模型中
$$
m_1=\frac{13}{16\lambda},\qquad
m_2=\frac{49}{64\lambda^2},\qquad
\frac{m_2}{m_1^2}=\frac{196}{169}.
$$
这里两权重只是代入矩公式的测试，不声称一根某形细管恰好只有这两项。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 第一个管子的均速近似为 $U_1=Gm_1/\mu$，第二个相似截面的 $m_1$ 是原先四倍，故 $U_2=4U_1$。面积也成四倍，所以第二根的体积流量 $Q_2=16Q_1$。同一个压力梯度推动两条支路，横截面总通量为 $Q_1+Q_2=17Q_1$。因此 $G/(Q_1+Q_2)$ 是第一根 $G/Q_1$ 的 $1/17$；若先把两根阻抗直接平均，就不满足它们共用压差的边界条件。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 对正向波 $e^{\mathrm i k z}$，长度 $2\pi/\operatorname{Re}k$ 使相位增加 $2\pi$，振幅乘上
$$
\exp\!\left[-2\pi\,\frac{\operatorname{Im}k}{\operatorname{Re}k}\right]=e^{-2\pi}.
$$
低频首阶下实部与虚部相同，振幅过一个这样的间距只剩约千分之二。它定义了一个相位间距，但不是无损近似可以跟踪很多周期的波长；时域上的主导响应是压力扩散。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** $\Delta_\perp(r^2)=4$，故 $-\Delta_\perp h=1$，且 $r=R$ 时 $h=0$。令 $t=r^2/R^2$，径向均值权重 $2r\,dr/R^2$ 恰好是 $dt$。于是
$$
m_1=\frac{R^2}{4}\int_0^1(1-t)dt=\frac{R^2}{8},\qquad
m_2=\frac{R^4}{16}\int_0^1(1-t)^2dt=\frac{R^4}{48}.
$$
中心值的平方为 $R^4/16$，仅是截面上最大的点值平方；各处速度形状不同，静态流量与下一项惯性都按截面取平均。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 比较圆管 (31.2) 与平缝 (28.5)。在同材料与 $a=R$ 时，静态阻力之比（圆管对平缝）为 $8/3$，虚部首阶惯性系数之比为 $(4/3)/(6/5)=10/9$。圆盘的 $L_\partial/A=2/R$，无限宽平缝以 $f_d\sim1/(q_da)$ 计算，等效的壁长面积比为 $1/a$。在两种壁层都薄的长波区间，令其余参数相同，(31.4) 的圆管首阶衰减是平缝的两倍。三种比例不同，不能用单一水力尺寸同时匹配它们。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 令 $\epsilon_v=\delta_\nu/R$、$\epsilon_t=\omega R^2/\alpha$，在所给窗口中二者都小。圆管壁层式给 $f_\nu=(1+\mathrm i)\epsilon_v+O(\epsilon_v^2)$；而热场处在小 $qR$ 极限，由 (31.1) 得 $f_\alpha=1+\mathrm i\epsilon_t/8+O(\epsilon_t^2)$。所以
$$
\rho_{\rm eff}=\rho_0[1+(1+\mathrm i)\epsilon_v+O(\epsilon_v^2)],
\qquad
C_{\rm eff}=\frac1{P_0}\left[1+\frac{\mathrm i(\gamma-1)}{8\gamma}\epsilon_t+O(\epsilon_t^2)\right].
$$
将两个括号相乘再取平方根，令 $c_{\rm iso}=\sqrt{P_0/\rho_0}$，则
$$
k=\frac{\omega}{c_{\rm iso}}
\left[1+\frac{1+\mathrm i}{2}\epsilon_v+
\frac{\mathrm i(\gamma-1)}{16\gamma}\epsilon_t+
O\big((\epsilon_v+\epsilon_t)^2\big)\right].
$$
这里速度场近乎轴向无黏均匀运动，但热扩散已来得及贯穿截面；基准声速应是等温的，而不是绝热声速。这个尺度窗口需要材料扩散率有足够反差，不能在所有气体中默认存在。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** $A=\pi(R_o^2-R_i^2)$、$L_\partial=2\pi(R_o+R_i)$，故 $L_\partial/A=2/(R_o-R_i)$。外圆外法向朝径向外，$\kappa=1/R_o$；内壁的外法向指向孔内，$\kappa=-1/R_i$。积分为 $2\pi-2\pi=0$，因此 (31.3) 的 $q^{-2}$ 项消失。沿内圆法向进到流体时半径增大、面积因子为 $1+y/R_i$，也可直接读出负曲率。等面积圆的半径 $R_*=\sqrt{R_o^2-R_i^2}$，环形截面的首阶薄层衰减是等面积的圆截面管的 $R_* /(R_o-R_i)=\sqrt{(R_o+R_i)/(R_o-R_i)}$ 倍，大于一。比较须在两者同时满足长波薄层条件时进行。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 极坐标面积积分给 $A=\pi a_\varepsilon^2(1+\varepsilon^2/2)$，所以 $a_\varepsilon=R(1+\varepsilon^2/2)^{-1/2}$。周长积分中的 $\sqrt{r^2+(r')^2}$ 除以 $a_\varepsilon$，逐点展开为
$$
1+\varepsilon\cos m\theta+\frac{\varepsilon^2 m^2}{2}\sin^2m\theta+O(|\varepsilon|^3).
$$
积分中一阶项为零，$\sin^2m\theta$ 的均值为 $1/2$；周长作为 $\varepsilon$ 的光滑函数是偶的，因为旋转 $\pi/m$ 把正负 $\varepsilon$ 对换。乘回 $a_\varepsilon$ 后
$$
\frac{L_\partial}{A}=\frac2R\left[1+\frac{m^2-1}{4}\varepsilon^2+O(\varepsilon^4)\right].
$$
因此在两者都满足模型的薄层范围内，起伏增加了首阶衰减，其相对增量从二次项开始。这里比较的是固定 $m$ 的小变形；对 $m$ 随 $\varepsilon$ 同时变大的极限，没有证明同样的统一误差。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解。** 每项 $\lambda_j e^{-\lambda_j\tau}$ 的积分是一，权重也和为一，故 $D_\Omega$ 为单位质量。乘 $\tau$ 后积分，非负性允许逐项计算，得到 $\sum_j w_j/\lambda_j=m_1$。因正特征值有下界，近零复频率处求导可以用指数大时间尾控制；由 (32.2)，$\mathfrak f(0)=1$，$\mathfrak f'(0)=-m_1$。这说明小频率的首个偏差由平均退出扩散的时间（未乘扩散率的时间尺度）决定，而不是只由最慢横模决定。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解。** 正方形与圆的周长分别是 $4\sqrt A$ 和 $2\sqrt{\pi A}$，所以 $q^{-1}$ 项的系数比为 $2/\sqrt\pi$。$q^{-2}$ 项的系数分别是 $-16/(\pi A)$、$-\pi/A$，比值为 $16/\pi^2$。首项只比较周长与面积，至多检验薄层首阶尺度；把其中某个同面积截面的总转角代进去推次项，不足以解释角点。应另行测出次项，或者区分该实验的边界类型是否满足光滑公式的假设。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解。** 第二方向的 Neumann 半群保留常数；乘积中仅剩第一方向的 $H_a$，与 $b$ 无关。取 $q^2=\zeta$，壁响应满足第一方向的 $-W''+q^2 W=0$、$W(0)=W(a)=1$。解为 $\cosh(q(x-a/2))/\cosh(qa/2)$，横向均值是 $2\tanh(qa/2)/(qa)$。$\operatorname{Re}q>0$ 时双曲余弦分母不为零，且在固定右半扇区的高频端，双曲正切与一的差指数小。因两个冷壁只在同一方向上，此例没有两个独立方向的 $\sqrt\tau$ 损失交叉项，自然也没有 $q^{-2}$ 项。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解。** 乘起三个区间的 (32.4)，得到
$$
H=1-\frac4{\sqrt\pi}\Big(\frac1a+\frac1b+\frac1c\Big)\sqrt\tau
+\frac{16}{\pi}\Big(\frac1{ab}+\frac1{ac}+\frac1{bc}\Big)\tau
-\frac{64}{\pi^{3/2}abc}\tau^{3/2}+R .
$$
$R$ 及各固定阶导数指数小。取负导数再变换，使用 $\int_0^\infty e^{-\zeta\tau}\tau^{-1/2}\,d\tau=\sqrt\pi/q$、常数项的变换 $q^{-2}$、以及 $\tau^{1/2}$ 的变换 $\sqrt\pi/(2q^3)$，得到
$$
\mathfrak f=\frac2q\Big(\frac1a+\frac1b+\frac1c\Big)
-\frac{16}{\pi q^2}\Big(\frac1{ab}+\frac1{ac}+\frac1{bc}\Big)
+\frac{48}{\pi abc q^3}+O_N(|\zeta|^{-N}).
$$
余项与虚轴极限可按 (32.6) 的截断证明处理；对未截断的 $\tau^{1/2}$ 尾部，取至少二阶导数才绝对可积，因此可先选任意整数 $N\geq2$ 分部积分，再涵盖较弱的界。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解。** 固定 $ab=A$，周长比 $2(a+b)/A\geq4/\sqrt A$，等号要求 $a=b$，所以正方形在矩形中首阶衰减最小。由 (32.6)，只要都是四壁 Dirichlet 且面积固定，$\mathfrak f$ 中的 $q^{-2}$ 系数始终是 $-16/(\pi A)$，不随宽长比变。这个不变性不意味着完整的波数次项也不变：从 $f_\nu,f_\alpha$ 到 $k$ 的非线性还会引入周长项的平方。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解。** 对 $t\geq T_0$，(33.1) 的卷积只积分到 $T_0$；代入每个指数得到
$$
U(t)=\frac{G_0}{\rho_0}\sum_j
      w_j\frac{1-e^{-r_jT_0}}{r_j}\,e^{-r_j(t-T_0)}.
$$
最小的正权重速率 $r_1$ 的总系数严格正，故它决定最慢衰减。对应速率 $r_j\geq r_2$ 的尾部系数中 $(1-e^{-r_jT_0})/r_j\leq T_0$，所以删去 $r_1$ 后的余项非负且不超过 $(G_0T_0/\rho_0)(\sum_{r_j\geq r_2}w_j)e^{-r_2(t-T_0)}$。若不存在第二可见速率，删掉第一组即无余项。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解。** 正方形的 $P_\partial=4\ell$、$A=\ell^2$。故
$$
\frac{\rho_0 U}{G_0}
=t-\frac{16\sqrt\nu}{3\ell\sqrt\pi}t^{3/2}
 +\frac{8\nu}{\pi\ell^2}t^2+O(e^{-c/t}).
$$
令一个指数的总权重取一可匹配初始斜率；再令时间常数为 $m_1/\nu$ 可匹配稳态。但单指数阶跃是 $\tau(1-e^{-t/\tau})=t-t^2/(2\tau)+O(t^3)$，它的修正从整数幂 $t^2$ 开始。非零的 $t^{3/2}$ 系数来自许多横模共同决定的壁层，不能靠把那一个 $\tau$ 重新微调消除。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解。** 替代时间常数为 $\bar\tau=(1+4)/2=5/2$。以 $G_0/\rho_0$ 归一化，近似减去真实阶跃等于
$$
\frac12 e^{-t}+2e^{-t/4}-\frac52 e^{-2t/5}
=\frac9{80}t^2+O(t^3).
$$
两个值单独都是从零单调上升，且共享稳态值 $5/2$。根据 (33.7)，近似值对任何正时间高于这组真实二模的阶跃，并不是超过二者共享的稳态终值；这才是此处比较的“过冲”。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解。** 两者 $K(0)$ 都是一，对应同一起始斜率；对指数积分得时间常数，以加权算术平均匹配了 $\int K$。但 $\int_0^\infty t e^{-t/\tau}dt=\tau^2$，故真实与近似的尾部矩差为 $\sum_{\rm tail} w_j(\tau_j-\bar\tau)^2>0$。由 $M_\nu=\int K(t)e^{\mathrm i\omega t}dt$ 分别对常数项与一阶项展开，实的静态项相同，复导纳的 $\mathrm i\omega$ 首阶系数被这一个替代模态低估。由于阶跃与频域的误差含义不同，不能把 (33.7) 直接套在两复数上排序。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解。** 稳态振幅是 $\widehat U=M_\nu\widehat G/\rho_0$。两个实谐波乘积的周期均值为 $\operatorname{Re}(\widehat G\,\overline{\widehat U})/2$，所以
$$
\overline{G U}
=\frac{|\widehat G|^2}{2\rho_0}\operatorname{Re}M_\nu
=\frac{|\widehat G|^2}{2\rho_0}\sum_j
      \frac{w_j r_j}{r_j^2+\omega^2}\geq0 .
$$
若振幅非零，不等式严格。在稳态一周期的前后，截面速度场相同，能量恒等式的储能变化为零，剩余正好由黏性耗散取得；个别相位上的功率可以换号，不影响周期净功。

</div>

## 第三十四章

[返回第三十四章习题](34_coupled_room_energy_exchange_and_two_decay_rates.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1 解。** 加权平均初始为 $e_0/2$，差初始为 $e_0$，所以由 (34.3)，
$$
 e_1(t)=\frac{e_0}{2}\left(e^{-at}+e^{-(a+2\kappa/V)t}\right),\qquad
 e_2(t)=\frac{e_0}{2}\left(e^{-at}-e^{-(a+2\kappa/V)t}\right).
$$
从第二式得到 $\dot e_2(0)=\kappa e_0/V>0$（开口导通时），和交换式直接给出的初始斜率相同。相加后快项抵消，全体能量按 $e^{-at}$ 变化。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2 解。** 初始交换项为零，所以 $\dot e_1(0)=-a_1e_0$、$\dot e_2(0)=-a_2e_0$。差的初始斜率为 $(a_2-a_1)e_0>0$。在充分短的正时间内，第一室较高的密度会让能量净流向第二室，虽然最初一瞬并无通量。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3 解。** 总能量保持 $E_0$，密度差以正的交换率衰减至零。由这两条件唯一得
$$
 e_1(\infty)=e_2(\infty)=\frac{E_0}{V_1+V_2},
 \qquad E_i(\infty)=\frac{V_i E_0}{V_1+V_2}.
$$
等密度下体积较大的房间得到较多总能量，平衡的不是两室的总量数值。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4 解。** 此时 $H=\begin{pmatrix}1&-1\\-1&3\end{pmatrix}$，故两个率为 $2-\sqrt2$、$2+\sqrt2$。因体积同为一，$z_i=e_i$。慢向量第一行满足 $e_1-e_2=(2-\sqrt2)e_1$，故 $e_2/e_1=\sqrt2-1$。损耗较大的第二室在长尾的密度较低；不能以相同密度计算这一有限开口的衰减率。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5 解。** 相加 (34.1) 得 $\dot E_1+\dot E_2=-a_1E_1-a_2E_2$，故瞬时对数下降率为
$$
         \frac{a_1E_1+a_2E_2}{E_1+E_2}.
$$
这里权是当时各室的能量，而不固定为体积。交换和相对损耗会改变两室能量比例，因此在一般初态下这个率不是常数。例如取 34.4 题的参数，初能量全在第一室时该率为零，到长时则趋于 $2-\sqrt2>0$。若初态已在同一个本征方向上，才会沿固定比例衰减。

</div>

## 第三十五章

[返回第三十五章习题](35_room_network_slowest_decay_and_strong_mixing_limit.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1 解。** 无任何局部损耗时，只剩交换算子 $sB$，最低值为零，且连通性使零空间由常向量张成。其余模式指数消失，极限就是初态在体积内积下向常向量投影，等于每室共同的密度 $\sum_i V_i e_i(0)/V_*$。若图不连通，各分支没有跨组能量交换；其中一个无内耗分支的常向量即是全系统的零模，可在另一个分支有吸声时仍保有能量。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2 解。** 取 $i$ 使 $a_i$ 最小，试验向量只在其 $i$ 坐标为一。由 (35.1)，
$$
      \min_j a_j\le\lambda(s)\le a_i+\frac{s}{V_i}\sum_j\kappa_{ij}.
$$
右端趋于 $a_i$，所以弱交换极限确由最小局部损耗给出，不需假定这个损耗室唯一。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3 解。** $\bar a=a/2$，在零均值方向 $B_\perp$ 的本征值为 $2\kappa/V$。$g$ 的体积范数平方为 $a^2/4$（平均两室各自损耗到均值的平方差），故
$$
       \lambda(s)=\frac a2-\frac{a^2 V}{8s\kappa}+O(s^{-2}).
$$
从 (34.2) 令 $r=s\kappa/V$，精确慢根为 $(a+2r-\sqrt{a^2+4r^2})/2$。展开根号 $\sqrt{a^2+4r^2}=2r+a^2/(4r)+O(r^{-3})$，得到同一首项与第一次修正。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4 解。** $\bar a=a/3$、$\mathbf e=(1,1,1)^{\mathsf T}/\sqrt3$，若中心排第一，
$$
       g=\frac{a}{3\sqrt3}(2,-1,-1)^{\mathsf T}.
$$
直接乘星形图的 $B$，有 $Bg=3\kappa g$，且 $\|g\|_V^2=2a^2/9$。于是修正系数为 $2a^2/(27\kappa)$，即 $\lambda(s)=a/3-2a^2/(27s\kappa)+O(s^{-2})$。若 $a=0$，系数为零且整体无损耗。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5 解。** 在零均值子空间记 $C=sB_\perp+PDP-\lambda I$。因 $PDP$ 非负、$\lambda\le\bar a$，有 $C\ge(s\lambda_B-\bar a)I>0$。由两条投影方程精确消去 $w=-\alpha C^{-1}g$，得到 $\bar a-\lambda=\langle g,C^{-1}g\rangle_V$。该量非负，而 $C^{-1}$ 的范数不超过 $(s\lambda_B-\bar a)^{-1}$，给出上界。这是有限 $s$ 下的保证，不只是无穷强交换展开。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解。** 极坐标 $\Delta=\partial_r^2+r^{-1}\partial_r+r^{-2}\partial_\theta^2$。把 $u=f(r)e^{im\theta}$ 代入 $-\Delta u=k^2 u$，即得 $f''+r^{-1}f'+(k^2-m^2/r^2)f=0$。$Y_0(kr)$ 在零的主项是非零常数乘 $\log r$，径向平方范数的 $\int_0^\varepsilon r(\log r)^2\,dr$ 虽有限，导数平方项却有 $\int_0^\varepsilon r(r^{-1})^2\,dr=\infty$。有限能量条件排除了它，不能只检查函数本身是否平方可积。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解。** $k=0$ 时，$m=0$ 的候选是常数和 $\log r$，后者被中心条件排除。$m>0$ 的候选是 $r^m,r^{-m}$，只保留前者。非零常数满足 Neumann，也满足 $\beta=0$ 的 Robin，但不满足 Dirichlet 或 $\beta>0$。$m>0$ 时 $r^m$ 在墙面既不为零也不具零导数；Robin 边量为 $(m+\beta R)R^{m-1}>0$，故也不能取非零倍数。因此只有 $m=0$ 的刚性壁常数零模。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解。** 将方程写作 $(r f')'+(k^2r-m^2/r) f=0$。用 $g$ 乘该式，再减掉用 $f$ 乘的 $g$ 方程，积分得
$$
 (k^2-\ell^2)\int_0^R r f g\,dr=[r(fg'-f'g)]_0^R .
$$
原点的正则解按 $r^m$ 趋近，$m=0$ 时导数为 $O(r)$，所以原点项为零。在墙面，Robin 给 $g'=-\beta g$、$f'=-\beta f$；代入两项相消。Dirichlet 与 Neumann 也各使墙项消失。故 $k^2\ne\ell^2$ 时内积为零。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解。** 在 Dirichlet 根，$I_m=R^2 J_m'(z)^2/2$；在 Neumann 正根，
$$
 I_m=\frac{R^2}{2}(1-m^2/z^2)J_m(z)^2 .
$$
在有限 Robin 根，$J_m'=-h J_m/z$，故 $I_m=\frac{R^2}{2z^2}(z^2+h^2-m^2)J_m(z)^2$。根处 $J_m(z)\ne0$，否则导数也为零而 ODE 唯一性给零解。因范数严格正，立得 $z^2-m^2+h^2>0$。Neumann 取 $h=0$，所以其正根还有 $z>m$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解。** 在 Robin 根由 Bessel 方程
$$
 G_z=-\frac{z^2-m^2}{z}J_m+hJ_m'
    =-\frac{z^2-m^2+h^2}{z}J_m,\qquad G_h=J_m .
$$
由前题非零性，$dz/dh=-G_h/G_z=z/(z^2-m^2+h^2)$。再用 $dh/d\beta=R,\ \lambda=z^2/R^2$，得到
$$
 \frac{d\lambda}{d\beta}=\frac{2z^2}{R(z^2-m^2+h^2)}
     =\frac{R J_m(z)^2}{I_m(z)}>0 .
$$
这里隐式求导在固定角向 $m$ 的一个径向根上做；即使实角向有 $\cos(m\theta),\sin(m\theta)$ 的双重性，也不会在径向根方程里额外增加一个自由解。因而不需要全谱简单。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解。** $r_{\rm turn}=R m/z_m$；由 $z_m=m+\xi_m m^{1/3}$，
$$
 R-r_{\rm turn}=R\frac{\xi_m m^{-2/3}}{1+\xi_m m^{-2/3}}
          \sim R\xi_*m^{-2/3}.
$$
$\xi_*>0$ 来自固定 $j$ 的 Neumann 下界。转向半径界定了角向项与径向振荡项的竞争，它给出的是尺度，不意味着场在转向半径内严格为零。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解。** Robin 式可写为 $z_mJ_m'(z_m)+h_mJ_m(z_m)=0$。取 $h_m=R\beta_m$ 后，第一个量级为 $m^{1/3}$，第二个为 $h_m m^{-1/3}$。固定 $\beta$ 时 $h_m/m^{2/3}\to0$，得 $\operatorname{Ai}'(-c_*\xi_*)=0$。若 $\beta_m=\lambda m^{2/3}/R$，两个量同阶，得 $\operatorname{Ai}'(-c_*\xi_*)=(\lambda/c_*)\operatorname{Ai}(-c_*\xi_*)$。若 $\beta_m/m^{2/3}\to\infty$，则 $h_m/m^{2/3}\to\infty$，先除以第二项的归一尺度，得 $\operatorname{Ai}(-c_*\xi_*)=0$。径向序号由 Neumann、Dirichlet 夹区固定。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解。** 令 $A=\operatorname{Ai}$，$A''(s)=s A(s)$。于是 $(sA^2-A'^2)'=A^2+2s A A'-2 A'A''=A^2$。在 $s\to+\infty$ 两项均趋零；从 $b$ 积到无穷得 $\int_b^\infty A^2=A'(b)^2-bA(b)^2$。再令 $s=c_*(t-\xi_*)$，则 $dt=ds/c_*$，(37.3) 的积分正好是这个值除以自身，等于一。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解。** 对固定 $L\ge0$，给定半径区间对应 $t\in[0,L]$，捕获比例为 $\int_0^L w_m(t)\,dt$。由 $L^1$ 收敛，其极限是 $\int_0^L w_*(t)\,dt$。由于 Airy 函数只在孤立点为零，这个累积值随 $L$ 严格增加，所以在中位数左侧严格小于 $1/2$、右侧严格大于 $1/2$。只要极限值与 $1/2$ 有正距离，有限 $m$ 充分大时便保持相应不等式。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解。** 例如 $w_m(t)=\tfrac12e^{-t}+\tfrac12\mathbf 1_{[m,m+1]}(t)$（$t\ge0$）。每个积分都是一，在任何固定紧区间最终只剩第一项，所以一致极限的积分却为 $1/2$。差额被移到越来越远的位置。定理 37.2 中不仅比较了紧集上的剖面，还用有限 $m$ 的精确范数及 Airy 积分恒等式验证 $w_*$ 的积分恰为一。因此选足够大的固定区间可抓住极限的几乎全部质量，有限 $m$ 的尾部就不能保留正的漏失量。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

平移速度 $V=(p,q)$ 给 $h=p\cos\theta+q\sin\theta$，其均值与第 $2m$ 次系数皆为零，因为 $m\ge1$。故两斜率为零；平移在任意阶都不改谱。若 $h=b$，圆盘半径为 $R+tb$，$\lambda(t)=z^2/(R+tb)^2$，得 $\lambda'(0)=-2\lambda b/R$。这就是 (38.5) 的标量矩阵情形。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

令 $A=\nabla u\cdot\nabla v-\lambda uv$。散度的第一项是 $(\operatorname{div}V)A+V\cdot\nabla A$。后两项的导数各有一个 Hessian 项：$-D^2u(V,\nabla v)$ 和 $-D^2v(V,\nabla u)$，与 $V\cdot\nabla A$ 中两个 Hessian 项相消。剩下的 $-\lambda V\cdot(u\nabla v+v\nabla u)$，与 $-(V\cdot\nabla u)\Delta v-(V\cdot\nabla v)\Delta u$ 相消。于是只余 $(\operatorname{div}V)A-\nabla u^\top(DV+DV^\top)\nabla v$。在定压壁上 $u=v=0$，$\nabla u=(\partial_\nu u)\nu$、$\nabla v=(\partial_\nu v)\nu$；通量三个梯度项的系数为 $1-1-1=-1$。积分只含 $V\cdot\nu=h$，故域内延拓和边界切向分量无关。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

正交性给 $\bar h=d,\ h_c=3d,\ h_s=-4d$，第九次不进入矩阵。故 $\rho=5d$，两斜率为 $(-2-5)\lambda d/R=-7\lambda d/R$ 和 $(-2+5)\lambda d/R=3\lambda d/R$。去掉第六次项后，两支同为 $-2\lambda d/R$；只剩共同的平均半径频移。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

写 $h_c+i h_s=\rho e^{i\varphi}$。$H$ 的 $+\rho$ 特征向量可取 $(\cos(\varphi/2),\sin(\varphi/2))^\top$，经 (38.5) 的负号变成较低的 $\lambda$ 斜率。振型的角因子为 $\cos(m\theta-\varphi/2)$。若把墙的变形转过 $\theta_0$，即把 $h(\theta)$ 换成 $h(\theta-\theta_0)$，则 $\varphi$ 增加 $2m\theta_0$，$\rho$ 不变，振型也随之转过 $\theta_0$；$\varphi$ 的 $2\pi$ 不定性只改变振型整体符号。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

该椭圆的极径为 $R[ \cos^2\theta/(1+t)^2+\sin^2\theta/(1-t)^2]^{-1/2}$，导数是 $R\cos2\theta$。因此连续追踪 $\cos\theta$、$\sin\theta$ 的两支在一阶分别为 $\lambda-\lambda t$、$\lambda+\lambda t$。按大小重新排序便成为 $\lambda_{\rm small}=\lambda-\lambda|t|+O(t^2)$、$\lambda_{\rm large}=\lambda+\lambda|t|+O(t^2)$；尖点是排序交换而非单支非光滑。正频率间隙为 $c_s\sqrt{\lambda}|t|+O(t^2)$。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

(38.4) 的最后两项分别乘 $\partial_\nu v$、$\partial_\nu u$，刚壁上都消失；第一项保留 $\nabla_\tau u\cdot\nabla_\tau v-\lambda uv$。再以 $V\cdot\nu=h$ 积分，即为 (39.1)。常数满足任意连通变域上的齐次 Neumann 条件且 $-\Delta 1=0$。在 (39.1) 中它的梯度与 $\lambda$ 也同时为零，因此不仅一阶为零，而且原问题的常数分支精确不变。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$u=C J_0(kr)$，角向积分为 $2\pi$，故 $C=(2\pi I_0)^{-1/2}$。在 Neumann 根 $z$ 上 $I_0=R^2 J_0(z)^2/2$，于是 $u^2$ 在墙上恒等于 $1/(\pi R^2)$，且 $\nabla_\tau u=0$。代 (39.1) 得 $-\lambda(\pi R^2)^{-1}\int_{\partial\Omega}h\,dS=-2\lambda\bar h/R$。均匀外移 $h=b$ 时这正等于 $z^2/(R+tb)^2$ 的一阶导数。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$\bar h=d,\ \rho=d$。由 (39.2)，$\mu_\pm=(\lambda d/R)[-2\pm(\lambda+\alpha)/(\lambda-\alpha)]$。正号一支为正等价于 $\lambda+\alpha>2(\lambda-\alpha)$，即 $\lambda<3\alpha$，而负号一支严格为负。定压壁在同形变下由 (38.5) 得 $-\lambda d/R$ 和 $-3\lambda d/R$（$\lambda$ 是其自己的原始本征值），两个都为负，这也符合 $h\ge0$ 与 (38.2)。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$\bar h=0$，$\int h^2d\theta=\pi d^2$，未修正的面积为 $\pi R^2+\pi d^2t^2/2$。乘到极径的比例因子是
$$
 (1+d^2t^2/(2R^2))^{-1/2}=1-d^2t^2/(4R^2)+O(t^4).
$$
一阶速度不变，而 $\rho=|d|$。较大与较小角频率之差为
$$
 \frac{c_s\sqrt{\lambda}|d|}{R}\frac{\lambda+\alpha}{\lambda-\alpha}|t|+O(t^2),
$$
用到了 $\lambda>0$ 时平方根的导数。改取 $h=d\sin((2m+1)\theta)$ 时均值和第 $2m$ 次系数皆为零，一阶频差为零；面积修正仍不影响这个事实。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

取 $u=CJ_m(kr)\sin(m\theta)$。$J_m(z)\ne0$（否则 $J_m$ 与导数同在 $z$ 为零，常微分方程的解唯一性矛盾），因此在 $\theta=0$，$u=0$ 而 $\partial_\tau u=CJ_m(z)m/R\ne0$。连续性给出一个小开弧，在其中 $|\nabla_\tau u|^2-\lambda u^2>0$。令 $h$ 为支撑在此弧内的非零非负光滑函数，则 (39.1) 的该对角二次型严格为正，最大斜率必正。迹为 $-4\lambda\bar h/R<0$，最小斜率必负。这里利用的是把位移集中在节点附近，而非给定的 $1+\cos2m\theta$ 形状，所以不须比较 $\lambda$ 与 $3\alpha$。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

径向通解为 $f(r)=A J_m(zr/R)+B Y_m(zr/R)$。条件为
$$
 \begin{pmatrix}J_m(\epsilon z)&Y_m(\epsilon z)\\J_m(z)&Y_m(z)\end{pmatrix}
                   \begin{pmatrix}A\\B\end{pmatrix}=0 .
$$
非零解要求行列式为零，乘 $-1$ 即为 (40.1)。无孔时原点属于声腔，$Y_0$ 的对数和 $Y_m$（$m\ge1$）的负幂在原点奇异，不是所需的正则径向模式。挖孔后原点不再是定义域的一部分，$r=\epsilon R$ 以外两支都正则，不应把其中一支先删掉。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

对 $m=1$ 得
$$
       \lambda_\epsilon-\lambda_0\sim
                        \frac{j^2}{R^2J_1'(j)^2}\epsilon^2;
$$
对 $m=2$ 得
$$
       \lambda_\epsilon-\lambda_0\sim
                        \frac{j^4}{8R^2J_2'(j)^2}\epsilon^4 .
$$
两式各用自己那支的 $j=j_{m,n}$。在 (40.5) 中，$Y_m(j)/J_m'(j)$ 由 Wronskian 为负、$d_m(\epsilon j)$ 在小孔时也为负，从而位移的领先项为正。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

设 $p(r)$ 为试函数的角向平均。由 Jensen 不等式，径向梯度能量至少为 $2\pi\int|p'(r)|^2r\,dr$，角向那项非负。又
$$
      1=\left|\int_{\epsilon R}^R p'(r)\,dr\right|^2
       \le \left(\int_{\epsilon R}^R |p'|^2 r\,dr\right)
                         \left(\int_{\epsilon R}^R\frac{dr}{r}\right).
$$
故总能量至少为 $2\pi/|\log\epsilon|$。只取径向函数 $p(r)=\log(R/r)/|\log\epsilon|$，积分取等，且没有角向能量，故为达到下界的试函数。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

对同一 $m,n$，轴对称首项将 $|\log\epsilon|$ 换成 $|\log(\epsilon^2)|=2|\log\epsilon|$，新旧位移比趋于 $1/2$。对 $m\ge1$，首项的比是 $\epsilon^{4m}/\epsilon^{2m}=\epsilon^{2m}$，实际比值与它同阶渐近。挖去面积比总是 $\epsilon^2$；轴对称模式的代价来自把一个非零中心值在小孔外拉到零，受容量控制，而不是单纯少掉一块面积。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

圆环的 $H_0^1$ 函数沿内孔作零延拓后仍在圆盘的 $H_0^1$，并保持平方积分和 Dirichlet 能量；由于孔同心，延拓也保持角向次数。圆环同次数的变分空间由此成为圆盘同次数空间的子空间，按 min–max 原理逐个本征值不可能降低。刚性壁不要求函数在内圈为零，零延拓一般产生跳跃而不在 $H^1$ 中，故不能把同一子空间论证搬过去。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

Bessel 方程给 $(sJ_m')'=(m^2/s-s)J_m$，$Y_m$ 同理。于是 $(U,U')$ 由 $(J_m,J_m')$ 左乘矩阵
$$
               \begin{pmatrix}-\eta&s\\m^2/s-s&-\eta\end{pmatrix}
$$
得到，$(V,V')$ 也是同一变换。行列式为 $\eta^2+s^2-m^2$，乘原 Wronskian 即得所求式。所以
$$
            d_{m,\eta}'(s)=-\frac{2(\eta^2+s^2-m^2)}
                                     {\pi s\,V^2}.
$$
对 $m=0$，$s=\epsilon z$，分母中 $V$ 与 $1+\eta|\log\epsilon|$ 在 $z$ 的固定正邻域里成一致可比较的正量；乘 $ds/dz=\epsilon$ 抵消 $1/s$ 的小分母，因为 $z$ 有正下界。于是导数绝对值为
$$
 O\!\left(\frac{\eta^2+\epsilon^2}{(1+\eta|\log\epsilon|)^2}\right)
                      =O(\epsilon^2+|\log\epsilon|^{-2}),
$$
常数不依赖非负 $\eta$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

对 $m=0$ 用 (41.5)，$\eta=0$ 时
$\lambda_\epsilon-\lambda_0\sim j^2\epsilon^2/(R^2J_0'(j)^2)>0$，比声软的 $1/|\log\epsilon|$ 阶小。对 $m=1$ 用 (41.3)，因 $(\eta-m)/(\eta+m)=-1$，
$\lambda_\epsilon-\lambda_0\sim -j^2\epsilon^2/(R^2J_1'(j)^2)<0$，与声软情况下同阶、领先幅度相同而符号相反。两式中的 $j$ 分别是对应阶数的 Bessel 零点。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

在 $m=1$ 时取 $\eta=1$，(41.2) 的比值精确化为 $J_2/Y_2$。所以
$$
               \lambda_\epsilon-\lambda_0\sim
                             \frac{j^4}{8R^2J_1'(j)^2}\epsilon^4 .
$$
注意外壁的根仍是 $J_1$ 的零点，没有换成 $J_2$ 的零点。该正系数表明并非同频，只是比没有调节到 $\eta=1$ 的 $\epsilon^2$ 位移更小。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

若 $\eta=L/|\log\epsilon|$，分母趋于 $1+L$，而 $\epsilon^2$ 相对 $|\log\epsilon|^{-1}$ 可忽略。式 (41.5) 给
$$
       \lambda_\epsilon-\lambda_0\sim
            \frac{2}{R^2J_0'(j)^2}\frac{L}{1+L}\frac1{|\log\epsilon|}.
$$
若 $\eta=C\epsilon^2$，分母趋一、分子同阶相加，得
$$
       \lambda_\epsilon-\lambda_0\sim
           \frac{2(C+j^2/2)}{R^2J_0'(j)^2}\epsilon^2 .
$$
尽管两种参数都趋零，第一种已经能在积 $\eta|\log\epsilon|$ 上留下常量，第二种却要与刚性孔本来的面积阶行为一起比较。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

在固定圆环及固定角向子空间里，用外壁 Dirichlet、内壁自由迹的 $H^1$ 变分空间。形式分子为
$$
      \int_{\epsilon R<|x|<R}|\nabla u|^2dx+
                     \frac{\eta}{\epsilon R}\int_{|x|=\epsilon R}|u|^2ds .
$$
它在每个试函数上随 $\eta$ 不减，分母 $\int |u|^2dx$ 和试验空间都不变。由 min–max 原理，每个按序本征值不下降。(41.3) 的负号是较小 $\eta$ 下的圆环特征值相对于**不挖孔**的圆盘的位移，不是说在同一圆环增大 $\eta$ 会使特征值下降。两个比较的参照不同。

</div>

## 第四十二章

[返回第四十二章](42_passive_acoustic_modes_and_exceptional_point.md#习题)

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$\Gamma=3,g=2$，所以 $D=\kappa^2-4$。$\kappa=1$ 时 $\lambda_\pm=\Omega-i(3\mp\sqrt3)$，实部相同、衰减率不同；$\kappa=3$ 时 $\lambda_\pm=\Omega\pm\sqrt5-3i$，衰减率相同、实部不同。$\kappa=2$ 时两频率合并到 $\Omega-3i$，而 $K\ne0,\ K^2=0$，只有一个本征方向，因此是例外点。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

例外点的 $Ke_1=(-ig,g)^\top$，由 (42.3)，
$$
 u=e^{-i(\Omega-i\Gamma)t}(1-gt,\,-igt)^\top,\qquad
 \|u\|^2=e^{-2\Gamma t}\big[(1-gt)^2+g^2t^2\big].
$$
第一腔在 $t=1/g$ 振幅为零，第二腔此时不为零。第二腔从零开始有一下暂升，并不和 (42.4) 的总能量单调性矛盾；两腔之间有耦合输运，真正每时每刻耗散的是总和中由两损耗项扣掉的部分。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$\delta>0$ 时，$D\sim-2ig\delta$，实部为正的平方根为 $(1-i)\sqrt{g\delta}+o(\sqrt\delta)$。$\delta<0$ 时则 $D\sim2ig|\delta|$，同一约定给 $(1+i)\sqrt{g|\delta|}+o(\sqrt{|\delta|})$。两复频率之差取二倍平方根，所以模的首项都是 $2\sqrt{2g|\delta|}$，但虚部方向相反。说「同样分开很多」并不能判断两侧哪一支的损耗较快。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$D=r^2+2gr e^{-i\theta}$ 是中心在 $r^2$、半径为 $2gr$ 的圆，原点在内部而不在圆上。最近点在负实轴，最短距离 $2gr-r^2>0$，这保证途中没有重根。连续的辐角沿一圈减少 $2\pi$，平方根的连续辐角减少 $\pi$，故两个不同根被交换；根集在起终点相同，交换的是沿路径选定的标签。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

由 $Mv=\lambda v$，$\langle v,Mv\rangle=\lambda\|v\|^2$。Hermite 部分为实，取虚部得
$$
 \operatorname{Im}\lambda
 =-\frac{(\Gamma+g)|v_1|^2+(\Gamma-g)|v_2|^2}{|v_1|^2+|v_2|^2}.
$$
这是两个振幅损耗率的负号加权平均，所以落在所写区间。它只控制复频率落在哪里，不数重根处有几个线性无关的本征向量；标量重根与非零幂零部分造成的例外点都可满足同一个虚部约束。

</div>

## 第四十三章

[返回第四十三章](43_exceptional_point_resolvent_and_real_frequency_response.md#习题)

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

在所设条件下 $K=g\begin{pmatrix}-i&1\\1&i\end{pmatrix}$，其零空间由 $(1,i)^\top$ 张成。选 $f=(1,i)^\top/\sqrt2$，便有 $Kf=0$。若 $w=f$，$w^*f=1$，所以 $H=1/z$，看见的是简单极点而非二重极点。若 $w\perp f$，则两个分子系数均为零，$H$ 恒零。两种读出都不改变 $M$ 自身有一个二阶 Jordan 块这件事。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

峰顶强度为 $\kappa^2/\Gamma^4$。半峰条件是 $[(\omega-\Omega)^2+\Gamma^2]^2=2\Gamma^4$，故两频率偏离中心 $\pm\Gamma\sqrt{\sqrt2-1}$，全宽为其两倍。冲激从 $0^-$ 穿到 $0^+$ 时积分微分方程，得到 $i[u(0^+)-u(0^-)]=e_1$，所以初值变成 $-i e_1$。EP 演化按 (42.3)，第二分量为
$$
 u_2(t)=(-i)(-i\kappa t)e^{-i\lambda_0t}
             =-\kappa t e^{-i\Omega t-\Gamma t}.
$$
若直接把 $e_1$ 当作释放的初始振幅而不是外力冲激，第一因子 $-i$ 不出现；两种实验的强度形状一致但复相位不同。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

在 $\omega=\Omega$，
$$
 |H_{21}|^2=\frac{\kappa^2}{(\Gamma^2+\delta^2)^2+4g^2\delta^2}
 =\frac{\kappa^2}{\Gamma^4}\left[
     1-\left(\frac{2}{\Gamma^2}+\frac{4g^2}{\Gamma^4}\right)\delta^2
        +O(\delta^4)\right].
$$
强度严格是偶函数，无法区分两符号。若测复幅度，$\delta=0$ 的基线是 $-\kappa/\Gamma^2$，而 (43.4) 的导数为 $-2ig\kappa/\Gamma^4$，所以虚部首先线性变化。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

将 $z=i\Gamma$ 代入 (43.4)，可得 $|\partial_\delta H_{21}|=2g\kappa/\Gamma^4$，故
$$
 \mathcal I(0)=\frac{8g^2\kappa^2}{\sigma^2\Gamma^8}
             =\frac{8g^4}{\sigma^2\Gamma^8}\quad(\kappa=g).
$$
这是一组固定损耗、固定耦合和指定噪声下的有限值。若比较设备时同时缩小 $\Gamma,g,\kappa$，极点可以接近实轴，数值不同；但固定这些常数后，实频逆矩阵始终由 $\gamma_*$ 控制，$\delta\to0$ 不使偏导发散。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

令 $f(t)=te^{-\gamma_*t}$。$f'(t)=e^{-\gamma_*t}(1-\gamma_*t)$，故在 $\gamma_*>0$ 时唯一最大点为 $t=1/\gamma_*$，最大值 $1/(e\gamma_*)$。零最小损耗时 (43.6) 的右端只是 $t$，不能从这个估计推出统一时长上界；但某个具体系统的耦合、端口投影或实际衰减仍可能让导数有限，甚至恒为零。上界不再有用，不等于证明被估对象一定发散。

</div>
