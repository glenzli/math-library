# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1　题解。** 由式 (1.2) 的正交求和，初位移和初速度只有 $k=0$ 的系数可能非零。根据命题 1.2，各波数独立演化；命题 1.3 证明中的标量方程表明，初位移和初速度都为零的分量始终为零。因此可写 $u_n(t)=u(t)$、$v_n(t)=v(t)$。

令 $X=(m_1u+m_2v)/(m_1+m_2)$，$R=u-v$。对式 (1.1) 的两式相加，再分别除以质量后相减，得到
$$
\ddot X=0,\qquad
\ddot R+\Omega^2R=0,
\qquad
\Omega=\sqrt{2\kappa(1/m_1+1/m_2)}.
$$
由初值得
$$
\begin{aligned}
X(t)&=\frac{m_1a+m_2b}{m_1+m_2}
     +\frac{m_1c+m_2d}{m_1+m_2}t,\\
R(t)&=(a-b)\cos(\Omega t)+\frac{c-d}{\Omega}\sin(\Omega t).
\end{aligned}
$$
解回原位移，
$$
u_n(t)=X(t)+\frac{m_2}{m_1+m_2}R(t),\qquad
v_n(t)=X(t)-\frac{m_1}{m_1+m_2}R(t).
$$
两个位置共有的 $X(t)$ 是刚体平移；含 $R(t)$ 的部分描述的是同胞内的相对振动。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2　题解。** $k=\pi/2$ 属于 $K_4$。代入式 (1.4)，得到 $\lambda^2-3\lambda+1=0$，所以
$$
\lambda_\pm=\frac{3\pm\sqrt5}{2}.
$$
由命题 1.2，原位移振幅 $a=(U,V)^{\mathsf T}$ 满足 $C(k)a=\lambda Ma$。第一行给出 $(2-\lambda_-)U=(1-i)V$。取 $U=1$，即
$$
V=\frac{2-\lambda_-}{1-i}=\frac{1+\sqrt5}{4}(1+i).
$$
由于 $\lambda_-$ 使特征行列式为零，且第一行不为零，满足这一行也就满足第二行。令 $\theta_n=\pi n/2-\sqrt{\lambda_-}\,t$，对 $(1,V)^{\mathsf T}e^{i\theta_n}$ 取实部，得到
$$
u_n(t)=\cos\theta_n,\qquad
v_n(t)=\frac{1+\sqrt5}{4}\bigl(\cos\theta_n-\sin\theta_n\bigr).
$$
当 $n$ 增加 $4$ 时，$\theta_n$ 增加 $2\pi$，所以解满足周期闭合。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3　题解。** 在 $[-\pi,\pi]$ 中代表 $K_N$ 的各点时，最大绝对值为 $k_*=\pi-\pi/N$，因为正奇数 $N$ 满足 $\lfloor N/2\rfloor=(N-1)/2$。按命题 1.5 证明中的单调性，两支各自所求的极值都在 $|k|=k_*$ 处取得。令 $s_N=\sin(\pi/(2N))=\cos(k_*/2)$。由式 (1.3) 的等质量情形，
$$
G_N=\sqrt{\frac{2\kappa}{m}}\left(\sqrt{1+s_N}-\sqrt{1-s_N}\right).
$$
对每个正奇数 $N$，都有 $0<s_N\le1$，故 $G_N>0$，包括 $N=1$。当 $N$ 沿奇数趋于无穷时，$s_N\to0$，所以 $G_N\to0$。这个正间隔来自有限链没有取到 $k=\pi$；按定义 1.4 和命题 1.5，等质量的两条连续曲线在 $\pi$ 处相接，并无支间带隙。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4　题解。** 由命题 1.7，单位置 Fourier 模式组成基，频率平方为 $2\kappa(1-\cos q)/m$，其中 $q\in Q_{2N}$。给定 $\omega$，图样 $a$ 的非零 Fourier 系数只能落在满足 $\lambda(q)=\omega^2$ 的波数上：把题设的时间因子代入各标量方程即可得到这个条件，反过来该条件也足以使运动方程成立。

$q=0$ 单独给出 $\omega=0$，图样是常向量；$q=\pi$ 单独给出 $\omega=2\sqrt{\kappa/m}$，图样与 $((-1)^j)_j$ 成比例。这两个实空间都是一维。其余实际出现的频率各由一对 $q,-q$ 给出，因为余弦在 $[0,\pi]$ 上严格递减。实图样由 $(\cos(qj))_j$ 和 $(\sin(qj))_j$ 张成。这两个图样线性独立：$j=0$ 处前者为 $1$、后者为 $0$，而 $j=1$ 处后者不为零。因此这些空间各为二维。$N=1$ 时只有 $0,\pi$ 两个单位置波数，故只有前述两个一维空间。

偶数 $N$ 时，双位置的 $k=\pi$ 对应的正是 $q=\pi/2,-\pi/2$ 这一对。实余弦图样给出 $u_n=(-1)^n,\ v_n=0$，实正弦图样给出 $u_n=0,\ v_n=(-1)^n$。它们已张成整个实空间；不能把一对共轭 Fourier 模式各自再算成两个实方向。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5　题解。** 由式 (1.4) 的常数项，
$$
\lambda_-(k)\lambda_+(k)=\frac{4\kappa^2}{m_1m_2}\sin^2(k/2).
$$
按命题 1.3，$\lambda_+(0)=2\kappa(1/m_1+1/m_2)>0$，而式 (1.3) 给出连续性。于是对充分靠近零的非零 $k$，可以写成
$$
\frac{\lambda_-(k)}{k^2}
=\frac{4\kappa^2}{m_1m_2\lambda_+(k)}
 \left(\frac{\sin(k/2)}{k}\right)^2
\longrightarrow
\frac{\kappa}{2(m_1+m_2)}.
$$
这里用了 $\sin x/x\to1$。两边取非负平方根即得所求的连续曲线极限。对于每个 $N\ge2$，$k_N\in K_N$，且 $Nk_N=2\pi$，所以
$$
\lim_{N\to\infty}N\omega_-(k_N)
=2\pi\sqrt{\frac{\kappa}{2(m_1+m_2)}}.
$$
后一极限用的是一列不同大小的有限链，并非在固定的有限链上让非零波数趋于零。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 此时 $ka=-\pi/2$，所以 $S=17$，且
$$
D(k)=\sqrt{(12-5)^2+4\cdot5\cdot12\cos^2(-\pi/4)}=13.
$$
由式 (2.3)，$\omega_-^2=15(17-13)/60=1$，$\omega_+^2=15(17+13)/60=15/2$。故 $\omega_-=1$，$\omega_+=\sqrt{15/2}$。由命题 2.2 和 $\sin(ka)=-1$，
$$
v_{\mathrm g,-}=-\frac{15}{13},\qquad
v_{\mathrm g,+}=\frac{15}{13\sqrt{15/2}}.
$$
光学模的相位速度 $\omega_+/k$ 为负，波峰向左。由于 $D>0$，该模的频率平方是单特征值，按命题 2.6，正的群速度意味着平均能流向右。声学支的正向长波速度为 $c=2\sqrt{15/34}=\sqrt{30/17}$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 令 $\Delta=M-m>0$。因为 $\cos(ak_b/2+ah/2)=-\sin(ah/2)$，
$$
D(k_b+h)^2=\Delta^2+mMa^2h^2+O(h^4),\qquad
D(k_b+h)=\Delta+\frac{mMa^2}{2\Delta}h^2+O(h^4).
$$
第二式是在正数 $\Delta^2$ 处展开平方根。由式 (2.3)，区边频率为 $\omega_{-,b}=\sqrt{2K/M}$ 和 $\omega_{+,b}=\sqrt{2K/m}$，且
$$
\omega_\pm(k_b+h)^2=\omega_{\pm,b}^2
\pm\frac{Ka^2}{2\Delta}h^2+O(h^4).
$$
两区边频率均为正，再开平方得
$$
\omega_\pm(k_b+h)=\omega_{\pm,b}
\pm\frac{Ka^2}{4\Delta\,\omega_{\pm,b}}h^2+O(h^4).
$$
所以声学支在区边取严格局部极大值，光学支取严格局部极小值。若 $M=m$，第一次开平方的展开点变成零，$D(k_b+h)=2m|\sin(ah/2)|$ 的首项是 $ma|h|$，不是二次项。这正是例 2.3 中区边出现尖角的原因。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 在给定的波数范围内，$\sin(ka)\ne0$，$\cos(ka/2)>0$，所以 $D>0$，且 $0<\omega_-<\omega_+$。命题 2.2 的式 (2.4) 对两支都适用，比较分母就有 $0<|v_{\mathrm g,+}|<|v_{\mathrm g,-}|$。

令 $x=ka/2$。把命题 2.2 证明中有理化的 $\omega_-^2$ 代入群速度平方，并用 $\sin(ka)=2\sin x\cos x$，得到
$$
|v_{\mathrm g,-}|^2=\frac{Ka^2(S+D)\cos^2 x}{4D^2}.
$$
另一方面，$D^2=S^2\cos^2 x+(M-m)^2\sin^2 x\ge S^2\cos^2 x$。又因 $mM>0$ 且 $\sin x\ne0$，有 $D^2=S^2-4mM\sin^2 x<S^2$。因此
$$
|v_{\mathrm g,-}|^2\le\frac{Ka^2(S+D)}{4S^2}<\frac{Ka^2}{2S}.
$$
取正平方根即得最后一个严格不等式。论证没有除以 $M-m$，所以也适用于等质量。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 因例 2.4 把振幅第一分量固定为 $1$，只需线性化频率。提出 $e^{i(k_0n-t)}$ 后，令 $y=n-b+t/10$，得到包络
$$
\frac{1}{2\delta}\int_{-\delta}^{\delta}e^{iqy}\,dq
=\frac{\sin(\delta y)}{\delta y},
$$
在 $y=0$ 取值 $1$。连续幅包的中心是 $n=b-t/10$，两侧最近的零点在 $n=b-t/10\pm\pi/\delta$，不一定落在整数格点上。

由例 2.4，$\omega(k_0+q)=1-q/10+R(q)$，$|R(q)|\le q^2/2$。第一分量的误差对所有 $n$ 都至多为
$$
\frac{1}{2\delta}\int_{-\delta}^{\delta}|t|\,\frac{q^2}{2}\,dq
=\frac{|t|\delta^2}{6}.
$$
所以 $|t|\le 3/(25\delta^2)$ 足以保证所要求的精度。例如 $\delta=1/50$ 时，这个范围是 $|t|\le300$。带宽参数减半，首零点间距 $2\pi/\delta$ 加倍，而这个误差界保证的时间范围扩大为原来的四倍。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 因为 $e^{ika}=-1$，式 (2.2) 中 $L(k)$ 的非对角元为零，且 $L(k)=2K\,\operatorname{diag}(1,1)=\omega_b^2\mathcal M$。因此每个非零振幅都满足特征方程。命题 2.6 的式 (2.7) 不要求单特征值，照样给出
$$
\bar E_n=K(|U|^2+|V|^2),\qquad
\bar J_n=\tfrac{K\omega_b}{2}\Im(\overline U V).
$$
由 $|\Im(\overline U V)|\le |U||V|\le (|U|^2+|V|^2)/2$，所求最大值为
$$
\frac{a\omega_b}{4}=\frac{a}{2\sqrt2}\sqrt{K/m_0}.
$$
两个不等式同时取等，恰好要求 $|U|=|V|>0$ 且 $\overline U V$ 为纯虚数，即 $V=iU$ 或 $V=-iU$，其中 $U\ne0$。这两类振幅的能流方向相反。取 $(U,V)=(1,0)$ 则平均能流为零。可见，同一个区边重频既允许无平均能流的模，也允许有非零平均能流的模。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 固定端的两根接墙弹簧各施力 $-\kappa u_1$，合力为 $-2\kappa u_1$。因此 $m\ddot u_1=-2\kappa u_1$。以 $\Omega=\sqrt{\kappa/m}$，满足初值的解是
$$
u_1(t)=b\cos(\sqrt2\,\Omega t)
+\frac{v}{\sqrt2\,\Omega}\sin(\sqrt2\,\Omega t).
$$
命题 3.5 取 $N=1$ 给出 $q_1^{\mathrm D}=\pi/2$，故角频率为 $2\Omega\sin(\pi/4)=\sqrt2\,\Omega$，与直接求解一致。

自由端没有弹簧，故 $m\ddot u_1=0$，由初值得 $u_1(t)=b+vt$。命题 3.6 此时只给出 $q_0^{\mathrm F}=0$，对应零角频率，并没有正频率的振荡。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 写 $q_r=r\pi/5$、$\omega_r=2\Omega\sin(q_r/2)$，其中 $r=1,2,3,4$。命题 3.5 的形状为 $v_j^{(r)}=\sin(jq_r)$，平方范数为 $5/2$。由 $5q_r=r\pi$，
$$
v_{5-j}^{(r)}=\sin(r\pi-jq_r)=(-1)^{r+1}v_j^{(r)}.
$$
所以奇数指标的形状左右对称，偶数指标的形状左右反对称。按命题 3.8 投影，得到
$$
\begin{aligned}
\alpha_r&=\frac{2d}{5}\bigl(v_1^{(r)}+v_4^{(r)}\bigr)
=\frac{2d}{5}\bigl(1+(-1)^{r+1}\bigr)\sin q_r,\\
\beta_r&=\frac{2V}{5}\bigl(v_2^{(r)}-v_3^{(r)}\bigr)
=\frac{2V}{5}\bigl(1-(-1)^{r+1}\bigr)\sin(2q_r).
\end{aligned}
$$
$\sin q_r$ 对四个指标都非零，$\sin(2q_r)$ 对 $r=2,4$ 也非零。因此初位移系数恰在 $r=1,3$ 非零，初速度系数恰在 $r=2,4$ 非零。取命题 3.8 的展开式的第一分量，得到
$$
u_1(t)=\frac{4d}{5}\sum_{r\in\{1,3\}}\sin^2 q_r\,\cos(\omega_r t)
+\frac{4V}{5}\sum_{r\in\{2,4\}}
\frac{\sin q_r\sin(2q_r)}{\omega_r}\sin(\omega_r t).
$$

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 对 $1\le r\le N-1$，有
$$
\frac{r}{N+1}<\frac rN<\frac{r+1}{N+1}.
$$
第一个不等式来自 $r>0$；第二个通分后就是 $r<N$。用命题 3.5 和 3.6 的波数公式，再利用 $2\Omega\sin(q/2)$ 在 $[0,\pi]$ 上严格增加，得到 $\omega_r^{\mathrm D}<\omega_r^{\mathrm F}<\omega_{r+1}^{\mathrm D}$。又因 $q_0^{\mathrm F}=0<q_1^{\mathrm D}$，完整次序为
$$
0=\omega_0^{\mathrm F}<\omega_1^{\mathrm D}<\omega_1^{\mathrm F}
<\omega_2^{\mathrm D}<\cdots<\omega_{N-1}^{\mathrm F}<\omega_N^{\mathrm D},
$$
其中中间的各项按上述不等式交错。

最低正频率分别是 $\omega_1^{\mathrm D}$ 与 $\omega_1^{\mathrm F}$。令 $x_N=\pi/(2(N+1))$、$y_N=\pi/(2N)$，则
$$
N\omega_1^{\mathrm D}=\pi\Omega\frac{N}{N+1}\frac{\sin x_N}{x_N},
\qquad
N\omega_1^{\mathrm F}=\pi\Omega\frac{\sin y_N}{y_N}.
$$
由 $\lim_{x\to 0}\sin x/x=1$，两者的极限都是 $\pi\sqrt{\kappa/m}$。自由端的这个极限比较的是最低**正**频率；它的零频率对每个 $N$ 都已存在。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 命题 3.2 给出 $A_{\mathrm F}\mathbf 1=0$。由 $A_{\mathrm F}$ 对称，也有 $\mathbf 1^\top A_{\mathrm F}=0$。在定义 3.1 的矩阵方程左乘 $\mathbf 1^\top$，得到 $Nm\ddot X=0$，故
$$
X(t)=X(0)+\dot X(0)t.
$$

令 $w=u-X\mathbf 1$，则 $\sum_j w_j=0$，也有 $\sum_j\dot w_j=0$。相邻位移差不因减去 $X$ 而改变；展开动能时，交叉项 $m\dot X\sum_j\dot w_j$ 为零。由命题 3.2 的平方和公式，
$$
E=\frac{Nm}{2}\dot X^2+E_{\mathrm{rel}},\qquad
E_{\mathrm{rel}}=\frac m2\dot w^\top\dot w+\frac{\kappa}{2}w^\top A_{\mathrm F}w.
$$
第一项因 $\ddot X=0$ 而守恒。由 $A_{\mathrm F}\mathbf 1=0$ 和 $\ddot X=0$，相对位移满足 $m\ddot w+\kappa A_{\mathrm F}w=0$。利用矩阵对称性求导，得 $\dot E_{\mathrm{rel}}=\dot w^\top(m\ddot w+\kappa A_{\mathrm F}w)=0$。

相对位移总是有界。事实上，把 $w_j-w_\ell$ 写成相邻差之和，再用柯西–施瓦茨不等式，可得
$$
|w_j-w_\ell|\le \sqrt{N-1}
\left(\sum_{h=1}^{N-1}(w_{h+1}-w_h)^2\right)^{1/2}
\le \sqrt{\frac{2(N-1)E_{\mathrm{rel}}}{\kappa}}.
$$
因为 $w_j=N^{-1}\sum_{\ell=1}^N(w_j-w_\ell)$，同一个上界也控制 $|w_j|$。这包括 $N=1$ 时 $w=0$ 的情形。于是 $\dot X(0)=0$ 时，$u=X\mathbf 1+w$ 有界；若 $\dot X(0)\ne 0$，平均位移 $X$ 无界，$u$ 不可能有界。所求充要条件是初始总动量 $\sum_{j=1}^N m\dot u_j(0)=0$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 左端接墙，故 $u_0=0$；右端外侧无弹簧，故 $u_{N+1}=u_N$。将这两项代入式 (3.1)，得到的无量纲刚度矩阵仍是实对称矩阵：相邻非对角元为 $-1$，末个对角元为 $1$，其余对角元为 $2$。当 $N=1$ 时，它就是 $[1]$。

试取 $\phi_j=\sin(jq)$。这个形状满足左端条件。右端要求
$$
\sin((N+1)q)-\sin(Nq)
=2\cos\bigl((N+\tfrac12)q\bigr)\sin(q/2)=0.
$$
在 $0<q<\pi$ 内，$\sin(q/2)>0$，因此可以取
$$
q_r=\frac{(2r-1)\pi}{2N+1},\qquad r=1,\ldots,N.
$$
这些 $q_r$ 都使两端条件成立，且每个向量的第一分量 $\sin q_r$ 都非零。按命题 3.5 证明中的正弦加法公式，代入差分式得到特征值 $\lambda_r=2-2\cos q_r$。它们互异且都为正，所以由引理 3.4，这 $N$ 个形状 $\phi^{(r)}_j=\sin(jq_r)$ 构成正交基，已穷尽全部特征值。因此全部容许角频率为
$$
\omega_r=2\Omega\sin\left(\frac{(2r-1)\pi}{4N+2}\right),\qquad r=1,\ldots,N,
$$
没有零刚体模态。特别地，$N=1$ 时给出 $\omega_1=\Omega$，与单根弹簧的刚度 $\kappa$ 一致。

</div>
