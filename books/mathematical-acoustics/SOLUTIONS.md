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
