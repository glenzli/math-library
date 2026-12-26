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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 每根弹簧的势能为 $\tfrac12(B/h)(h\varepsilon)^2=Bh\varepsilon^2/2$，所以直链总势能为 $BL\varepsilon^2/2$，与段数无关。周期链总质量则是 $Nm_h=N\rho h=\rho L$。两者说明加密改变了每一段的质量和劲度，却不改变所模拟材料在整体长度上的质量和均匀应变能量。这里用均匀伸长来检验参数的是直链，不是在固定环长的周期位移里硬加一个非周期的线性位移。

若固定每颗质量和劲度为 $m,\kappa$，$N=L/h$ 颗珠子的总质量为 $mL/h$。由第三章的色散公式，固定物理波数 $k$、使 $|k|h$ 很小时，$\omega_h(k)=2\sqrt{\kappa/m}|\sin(kh/2)|\sim h\sqrt{\kappa/m}|k|$。因此低频传播速度是 $h\sqrt{\kappa/m}$，当 $h\downarrow0$ 时趋于零；总质量又发散，不是定义 4.1 的固定材料模型。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 记 $\omega=ck$。连续首次正过零时刻为 $\pi/(2\omega)$，离散首次正过零时刻为 $\pi/(2\omega_h)$。由式（4.3），$0<\omega_h\le\omega$，所以离散的时刻不早。$\sin s$ 在 $[0,\pi/2]$ 上二阶导数非正，故图像不低于连接两端点的弦，给出 $\sin s\ge2s/\pi$。代入 $s=kh/2$，有 $\omega_h\ge 2\omega/\pi$。于是
$$
\frac{\pi}{2\omega_h}-\frac{\pi}{2\omega}
=\frac{\pi(\omega-\omega_h)}{2\omega_h\omega}
\le\frac{\pi}{2}\frac{ck^3h^2/24}{2c^2k^2/\pi}
=\frac{\pi^2k h^2}{96c}.
$$
所比较的是时间因子过零的时刻，某些格点因空间因子恰为零可能一直没有位移。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 由初值得 $u_j(0)=\cos(kx_j)$、$\dot u_j(0)=ck\sin(kx_j)$。这两个空间因子对应同一网格频率 $\omega_h=(2c/h)\sin(kh/2)>0$。按各系数的振子方程，
$$
u_j(t)=\cos(kx_j)\cos(\omega_h t)+
\frac{ck}{\omega_h}\sin(kx_j)\sin(\omega_h t).
$$
检验时间导数在 $0$ 的值，第二项恰给 $ck\sin(kx_j)$；若系数直接取 $1$，会给 $\omega_h\sin(kx_j)$，一般没有正确取样初速度。对连续行波，$U_{xxxx}=k^4\cos(kx-ckt)$，所以可在任意固定时段上取 $M=k^4$。由式（4.5）及初值误差为零，
$$
\|u(t)-V(t)\|_h\le\frac{c^2h^2\sqrt L\,k^4}{24}\,t^2 \qquad(t\ge0).
$$
结论对每个有限的 $t$ 有效，不宣称一个不随 $t$ 增长的误差界。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 在复指数正交基中，去掉平均值恰好去掉零频项；基向量 $e^{2\pi\mathrm i rj/N}$ 的 $\|\cdot\|_h$ 范数为 $\sqrt L$。对每个剩余指标 $1\le r<N$，$D_h$ 的特征乘子模是
$$
\frac{|e^{2\pi\mathrm i r/N}-1|}{h}
=\frac2h\sin\frac{\pi r}{N}
\ge\frac2h\sin\frac{\pi}{N}
\ge\frac4{Nh}=\frac4L.
$$
第一条下界来自正弦在对称区间 $[\pi/N,\pi-\pi/N]$ 的最小值，第二条用 $N\ge2$ 和练习 4.2 的弦界。对各非零频率的平方贡献分别用此界，再由正交性相加，得 $\|D_hv\|_h^2\ge(4/L)^2\|v-\bar v\mathbf1\|_h^2$。非零常量向量的 $D_hv$ 恒为零但范数为正，故左端不能省去平均值。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 因 $x_j=jh$，$\cos(2\pi x_j/h)=1$。在 $t=0$ 时，两份参照的取样位移全为 $1$，取样速度也全为零。式（4.1）的链方程使常量位移、零速度成为定常解；由初值唯一性，收到任一份数据都得到这份相同的链运动。

在 $t=h/(2c)$，$U_1$ 的格点值仍为 $1$，而 $U_2$ 的格点值全为 $\cos\pi=-1$。两个目标向量之间的 $\|\cdot\|_h$ 距离为 $2\sqrt L$。只要一个重建方法只用这些初值取样，就必须对两者给出同一个结果；由三角不等式，对其中至少一个目标的误差不小于 $\sqrt L$。这与链的二阶一致性结论不矛盾：第二份参照用的物理波数为 $2\pi/h$，对象本身没有保持固定，且四阶导数没有统一上界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 由式（5.4），取 $\beta=2/3$ 得
$$
r=-\tfrac12,\qquad \lambda=\tfrac92,\qquad \omega/\Omega=\tfrac3{\sqrt2},
\qquad \phi_{\pm1}=-\tfrac12,\ \phi_{\pm2}=\tfrac14.
$$
在 $j=0$，式（5.1）的左端是 $2-2(-1/2)=3$，右端是 $(9/2)(2/3)=3$；在 $j=1$，左端是 $2(-1/2)-1/4-1=-9/4$，恰等于 $\lambda\phi_1$。普通平方和是 $1+2\sum_{j\ge1}4^{-j}=5/3$，质量加权平方和是
$$
m\bigl(\tfrac23+2\sum_{j\ge1}4^{-j}\bigr)=\tfrac43m .
$$
差别只在中心点的质量权重，而不是把整条链的质量一起换掉。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 当 $\beta\ge1$，式（5.2）及 $\sum|\phi_{j+1}-\phi_j|^2\le4\sum|\phi_j|^2$ 给出 $\lambda\le4$。$\lambda=0$ 时式（5.2）迫使 $\phi$ 恒定，平方可和要求它为零。若 $0<\lambda\le4$，引理 5.3 表明平方可和的左右尾部都为零，$j=1$ 的方程再使 $\phi_0=0$，也只给出零解。因此不用匹配得到的显式公式也能排除重珠子的局域模。

在 $\beta=1,\lambda=4$ 时，$\phi_j=(-1)^j$ 对所有整数 $j$ 满足 $2\phi_j-\phi_{j+1}-\phi_{j-1}=4\phi_j$。它有界且非零，但 $\sum_j|\phi_j|^2=\sum_j1$ 发散，所以不是这里定义的局域模。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 由式（5.4），$\beta(2-\beta)=4/5$，所以
$$
(\beta-1)^2=\tfrac15,\qquad \beta=1\pm\tfrac1{\sqrt5}.
$$
定理 5.4 只允许 $0<\beta<1$，故应取 $\beta=1-1/\sqrt5$。由尾部方程（5.3），$\lambda=5$ 时，$r^2+3r+1=0$，在 $(-1,0)$ 的根为 $r=(-3+\sqrt5)/2$。这一值也等于 $-\beta/(2-\beta)$。若取 $\beta=1+1/\sqrt5$，同一个代数公式给 $r=(-3-\sqrt5)/2$，其模大于 $1$，不能拼出平方可和尾巴。先用频率平方解出的二次方程没有自动保留这一可和性条件。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 当 $\beta=1/2$，$\phi_j=C(-1/3)^{|j|}$。丢掉的平方和是 $2|C|^2\sum_{j\ge J+1}9^{-j}$，总平方和为 $|C|^2(1+2\sum_{j\ge1}9^{-j})$。求和并约去中心振幅，得比例
$$
\frac{2\,9^{-J-1}/(1-1/9)}{1+2\,(1/9)/(1-1/9)}
=\frac{1}{5\cdot9^J}.
$$
该比例随 $J$ 严格递减。$J=3$ 时为 $1/3645>10^{-4}$，$J=4$ 时为 $1/32805<10^{-4}$，故最小 $J$ 为 $4$。这里衡量的是丢掉的平方和比例，而不是丢掉部分的范数比例；若改用范数，应再取平方根。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 令 $r=-\beta/(2-\beta)$。由平方和归一化，
$$
1=\phi_0^2\left(1+\frac{2r^2}{1-r^2}\right),\qquad
\phi_0=\sqrt{\frac{1-r^2}{1+r^2}} .
$$
当 $\beta\uparrow1$，$r\to-1$ 而 $\phi_0\to0$。因此固定任何 $j$ 后，$|\phi_j|=\phi_0|r|^{|j|}\le\phi_0\to0$。取任意 $g\in\ell^2(\mathbb Z)$。给定 $\varepsilon>0$，先取有限 $J$ 使 $\bigl(\sum_{|j|>J}|g_j|^2\bigr)^{1/2}<\varepsilon$。由 Cauchy–Schwarz 和 $\|\phi\|_{\ell^2}=1$，尾部对内积 $\sum_j\phi_j\overline{g_j}$ 的贡献不超过 $\varepsilon$；$|j|\le J$ 的有限部分逐点趋于零。故该内积趋于零，证明弱收敛。

若某条 $\beta\uparrow1$ 的子列在范数中收敛，其极限同时是弱极限，只能为零；也可以逐坐标取极限得同样的结论。但所有归一化模态的范数都为 $1$，不可能范数收敛到零。振幅在固定珠子处变小，与整条链上的平方和仍为 $1$ 并不冲突。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** $q=\pi/2$ 时 $\lambda=2,\omega=\sqrt2\,\Omega$；$\beta=2$ 给 $s=2$。代入得
$$
r=-\frac{1}{1+i}=\frac{-1+i}{2},\qquad
t=\frac{i}{1+i}=\frac{1+i}{2}.
$$
故 $U_0=(1+i)/2$, $U_{-1}=(-1-3i)/2$, $U_1=(-1+i)/2$，有 $U_{-1}+U_1=-(1+i)=(2-\beta\lambda)U_0$。两种振幅的模平方都是 $1/2$，入射能流是 $\kappa\omega/2$，反射能流的大小为 $\kappa\omega/4$。左侧净向右能流和右侧透射能流都为 $\kappa\omega/4$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 轻缺陷有 $s=-1$，反射振幅为 $1/(-1+2i)=(-1-2i)/5$；重缺陷有 $s=1$，反射振幅为 $-1/(1+2i)=(-1+2i)/5$。两者互为共轭，反射率同为 $1/5$。按第五章定理 5.4，只有轻缺陷 $\beta=1/2$ 有带外平方可和模态，频率为 $4\Omega/\sqrt3$；重缺陷没有。反射率在某个带内频率相同不意味着带外的模态也相同。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 此时 $\mathcal T=(1+\tan^2(q/2)/9)^{-1}$，故 $\mathcal T\ge3/4$ 当且仅当 $\tan^2(q/2)\le3$。在 $0<q<\pi$ 内正切取正且严格递增，故 $0<q\le2\pi/3$。再用 $\omega=2\Omega\sin(q/2)$，得到 $0<\omega\le\sqrt3\,\Omega$。虽然低端极限为全透射，题目问的是带内的左右行波比较，因此不把零频点本身纳入。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 设 $A=c e^{i\alpha},B=c e^{i\gamma}$，$c>0$。由引理 6.2 的公式，净平均能流为 $\kappa\omega(|A|^2-|B|^2)\sin q/2=0$。而在实位移中，直接合并两项得
$$
u_j(\tau)=2c\cos\bigl(qj+(\alpha-\gamma)/2\bigr)
                \cos\bigl(\omega\tau-(\alpha+\gamma)/2\bigr).
$$
因此空间振幅的零点固定不动，不是一个向左或向右平移的波包。若只改变相对相位，空间包络的节点位置会移动（它也可能不再恰好落在格点上），但净平均能流仍为零。两列行波的能流方向相反，且大小各由 $c$ 决定。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** $q\downarrow0$ 时 $\tan(q/2)\sim q/2$，利用
$$
\mathcal R=\frac{d^2\tan^2(q/2)}{1+d^2\tan^2(q/2)}
$$
可得 $\mathcal R/q^2\to d^2/4$。写 $\epsilon=\pi-q$，则 $\tan(q/2)=\cot(\epsilon/2)\sim2/\epsilon$。对固定 $d\ne0$，所以 $\mathcal T/\epsilon^2\to1/(4d^2)$。若改为 $d=b\epsilon$，则 $d\tan(q/2)\to 2b$，所以 $\mathcal T\to1/(1+4b^2)$。不同的 $b$ 给不同极限，故不能为 $(\beta,q)=(1,\pi)$ 指定唯一连续值。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 轻、重质量分别为 $1,4$。声学端点平方为 $0$ 与 $2K/M=1$，光学端点平方为 $2K/m=4$ 与 $2K(1/m+1/M)=5$。取非负平方根，得声学频带 $[0,1]$、光学频带 $[2,\sqrt5]$，两条频带间的开谱隙为 $(1,2)$。定理 7.2 给零频处的密度极限
$$
\frac1\pi\sqrt{\frac{2(m+M)}{K}}=\frac{\sqrt5}{\pi}.
$$
这里是每格的密度；若换成每个质点归一化，还要除以 $2$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** $m=M$ 时，式（7.1）的两根化为
$$
\Lambda_\pm=\frac{2K}{m}\bigl(1\pm\cos(\theta/2)\bigr),\qquad -\pi\le\theta\le\pi,
$$
因为这段区间 $\cos(\theta/2)\ge0$。取单个质点作一格时，格距为原来一半，单原子链的频率平方是 $2K(1-\cos q)/m$。在 $q=\theta/2$ 给出低支；在 $q=\theta/2+\pi$，余弦变号，给出高支。两个单点相位在跨两点时都给同一格间相位 $\theta$，这就是折叠。两支在 $\theta=\pm\pi$（同一区边相位）接触，频率平方为 $2K/m$。此时根号为零，两根不再简单，不能套用不等质量时端点的二次展开。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** $N=6$ 时，相位为 $0,\pm\pi/3,\pm2\pi/3,\pi$，其中 $\pi$ 与 $-\pi$ 是同一个。每一支上，频率随 $|\theta|\in[0,\pi]$ 严格单调，故有四个不同频率，由 $|\theta|=0,\pi/3,2\pi/3,\pi$ 产生，重数依次为 $1,2,2,1$。奇数 $N$ 的 $2\pi j/N$ 不可能等于 $\pi$ 模 $2\pi$，所以两支的区边频率均取不到。最大绝对相位随 $N$ 增长仍趋于 $\pi$，等距相位的 Riemann 和无论沿奇数还是偶数 $N$ 都收敛到相同积分，因而不会改变极限的态密度。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 频率平方的低根为 $\Lambda_-=\tfrac32-\sqrt{\tfrac94-2\sin^2(\theta/2)}$。令 $\epsilon=\pi-\theta$，则 $\sin^2(\theta/2)=1-\epsilon^2/4+O(\epsilon^4)$，故
$$
\sqrt{\tfrac94-2\sin^2(\theta/2)}
=\tfrac12+\tfrac12\epsilon^2+O(\epsilon^4),
\qquad
\omega_-(\pi-\epsilon)=1-\epsilon^2/4+O(\epsilon^4).
$$
所以 $\omega_-'(\theta)=\epsilon/2+O(\epsilon^3)$；这里的展开来自可微的偶解析函数。由 $\rho_-=1/(\pi\omega_-')$，结合 $\sqrt{1-\omega_-}=\epsilon/2+O(\epsilon^3)$，得到极限 $1/\pi$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 代入命题 7.3 得 $s=(9-9/2)/4=9/8$，所以格间乘子的和为 $2-4s=-5/2$、积为 $1$，两根为 $-1/2,-2$。向右衰减的一支可取 $A_j=C(-1/2)^j$。第二个原方程中 $2K-M\Lambda=-1$，因此
$$
B_j=-(A_j+A_{j+1})=-A_j/2 .
$$
这支向右衰减但向左增长；乘子 $-2$ 的另一支正相反。无缺陷的整条链必须在每格满足同一个递推，不能只在中间把增长根和衰减根任意互换。若右边平方可和，$-2$ 项的系数必须为零；若左边也平方可和，余下的 $-1/2$ 项也只能为零。要匹配两端衰减通常必须改变中间的方程。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 由（8.3），两带为 $[0,1]$ 和 $[4,5]$（坐标为 $\omega^2$），开隙是 $(1,4)$，中点是 $5/2$；即 $\lambda=k_\Sigma=5$。因 $1<4$，绕数为 $-1$。交换两劲度后，频带、谱隙和中点不变，绕数由命题 8.3 改为零。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** 由（8.3），两劲度中较小者等于 $ma/2$，较大者等于 $mb/2$，所以无序集合是 $\{ma/2,mb/2\}$，光学支的 $\omega^2$ 上端为 $2k_\Sigma/m=a+b$。任意 $\theta$ 处，频率公式只依赖两劲度的和与积（见 $|h|^2=k_\Sigma^2-2k_{\mathrm{in}}k_{\mathrm{out}}(1-\cos\theta)$），因此即使每个相位的频率都已知，也不能区分这两根弹簧的格内/格间命名。相位或端点条件是额外的结构信息。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** $\theta=0$ 时 $h=k_\Sigma>0$，下支两振幅同相、上支反相，分别为 $(1,1)$ 与 $(1,-1)$ 的倍数。到 $\theta=\pi$，$h=k_{\mathrm{in}}-k_{\mathrm{out}}$。若格内较硬，$h>0$，关系同前；若格内较软，$h<0$，下支用 $(-1,1)$（反相），上支用 $(-1,-1)$（同相）。穿过两劲度相等时，$\theta=\pi$ 的 $h$ 先经过零；在这个点两个频率相等，不能继续把两个固定相位关系当作不同特征值来编号。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** $h=3-4i,\ |h|=5,\ k_\Sigma=7$，故 $\lambda_-=2,\lambda_+=12$。下支可取 $((3-4i)/5,1)/\sqrt2$，上支可取 $((3-4i)/5,-1)/\sqrt2$。换胞元后 $h_{\rm new}=4-3i$，模仍为 $5$，故特征值不变；但振幅向量的第一项中的相位变为 $(4-3i)/5$，这是新的胞元约定下两珠的相对相位。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 在两簧间的珠子不加外力而静止时，两根弹簧承担相同的力 $F$。总伸长是 $F/k_{\mathrm{in}}+F/k_{\mathrm{out}}$，故 $k_{\rm eff}=k_{\mathrm{in}}k_{\mathrm{out}}/k_\Sigma$。均匀等效链的位移满足 $2m\ddot u_n=k_{\rm eff}(u_{n+1}+u_{n-1}-2u_n)$，代入 Bloch 相位得到 $\omega^2=4(k_{\rm eff}/(2m))\sin^2(\theta/2)$，所以小正波数的速度极限是 $d\sqrt{k_{\rm eff}/(2m)}$，恰与命题 8.2 相同。等效链每格只有一个自由度、只有一条频带；原双珠胞元还可能有光学支和谱隙，故这个低频一致性不能延伸到全部相位。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** $r=1/3$，所以需有 $U_0^2/(1-r^2)=1$。取正根得到
$$
U_0=\frac{2\sqrt2}{3},\qquad U_1=-\frac{2\sqrt2}{9},\qquad
U_2=\frac{2\sqrt2}{27};
$$
所有 $V_n=0$。衰减长度为 $d/\log3$。从 $N$ 开始的和为 $U_0^2 r^{2N}/(1-r^2)=3^{-2N}$，随 $N$ 指数减小。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 有 $|\mu|=1/2<|1-2|$，确在开隙中。代入（9.4）得到 $z+z^{-1}=-19/8$，两根是 $(-19\pm\sqrt{105})/16$，其中加号的根在 $(-1,0)$，是衰减根。补偿端的（9.5）要求 $0=-4-2z^{-1}$，即 $z=-1/2$。但 $(-1/2)+(-1/2)^{-1}=-5/2\ne-19/8$，故衰减根不能满足端点，不是局域模。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 在中点，$U_n=(-r)^nU_0,\ V_n=(-1/r)^nV_0$，自由端要求 $V_0=-U_0/r$。第一组 $r=1/2$，$V_n=(-2)^nV_0$ 若非零必增长，平方可和迫使 $V_0=0$，故端点再给 $U_0=0$。第二组 $r=2$，增长的是 $U_n=(-2)^nU_0$，故必须 $U_0=0$，端点又给 $V_0=0$。所以只看某一类珠子的衰减递推会得到错误结论；还要核对和另一类连接的端点方程。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** $k_\Sigma=4,\ r=1/3$，故 $k_{\mathrm{in}}r^{N-1}=1/27$。式（9.6）保证 $\lambda_-<4<\lambda_+$ 且区间端点为 $4\pm1/27$；除以 $m=2$，得到一个 $\omega^2$ 位于 $[2-1/54,2)$，另一个位于 $(2,2+1/54]$。体谱隙由（8.3）是 $(1,3)$，确实包含二者。若有二值相等，关于 $\lambda=4$ 的对称性迫使该值为 $4$，但此时 $V_0=0$ 和 $U_{N-1}=0$ 的两条边界递推只允许零振幅。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 在第一种半链里，第一根实际连接弹簧是 $u_0$ 到 $v_0$ 的劲度 $1$，切掉的是格间弹簧 $3$，故补偿劲度为 $3$。取原胞元时体绕数是 $-1$，且补偿端有一个开隙中点模。第二种从 $v_0$ 开始，第一根实际连接弹簧是 $v_0$ 到 $u_1$ 的劲度 $3$，切掉的是 $u_0$ 到 $v_0$ 的劲度 $1$，因此补偿劲度为 $1$。用新胞元 $(v_n,u_{n+1})$，格内劲度为 $3$、格间为 $1$，体绕数为零，且定理 9.2 给出没有开隙局域模。两种半链的无限体频带相同，但实际切口与补偿条件不同。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 在三个点平方频率分别是 $4$、$16$、$20$，所以频率为 $2,4,2\sqrt5$。在 $(\pi/2,0)$，$\omega^2=4\sin^2(\pi/4)=2$，且 $(a\sin q_1,b\sin q_2)=(1,0)$，故群速度为 $(1/\sqrt2,0)$。两个方向的刚度不同，即使角度分量对换，也不一定得到相同频率。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 取轴向 $(k,0)$，平方频率为 $a k^2-a k^4/12+O(k^6)$。对角方向取 $(k/\sqrt2,k/\sqrt2)$，两个二次项合成同一个 $a k^2$，而两个四次幂之和仅为 $k^4/2$，所以为 $a k^2-a k^4/24+O(k^6)$。最先看到方向区别的是四次项。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 第一方向的偶数周期格含 $q_1=\pi$，平方正弦项可取到 $1$。第二方向是奇数周期格，最靠近 $\pi$ 的两个角距它 $\pi/N_2$，所以最大的 $\sin^2(q_2/2)$ 为 $\sin^2((\pi-\pi/N_2)/2)=\cos^2(\pi/(2N_2))$。两个方向的选择彼此独立，可同时取最大，代入 (10.2) 即得所求。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 记 $A=c_1^2\xi_1^2+c_2^2\xi_2^2>0$、$B=(c_1^2\xi_1^4+c_2^2\xi_2^4)/12$。对 (10.5) 的平方根在 $A$ 附近展开，
$$
\omega(h\xi)=\sqrt A-\frac{h^2B}{2\sqrt A}+O(h^4).
$$
$\xi=0$ 时 $\omega(0)=0$ 对任意 $h$ 已精确成立，但 $A=0$，不能对这里的平方根使用在正数 $A$ 处的一阶 Taylor 公式。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** $\omega^2=2a+2b=10$，两个速度为 $1/\sqrt{10},4/\sqrt{10}$。左边为 $(1/10)/1+(16/10)/4=1/10+4/10=1/2$，没有恰取上界。证明中的 $\cos^2(q_i/2)$ 在此都等于 $1/2$，所以严格下降的来源可以直接看见。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 所求概率是 $(2/\pi)\arcsin(1/2)=(2/\pi)(\pi/6)=1/3$。也可直接数角的长度：在 $[-\pi,\pi]$ 中满足条件的是 $[-\pi/3,\pi/3]$，其长度为总长度的三分之一。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 均匀角 $Q$ 上 $\mathbb E\cos Q=0$、$\mathbb E\cos^2Q=1/2$。由于 $U=(1-\cos Q)/2$，所以 $\mathbb E U=1/2,\ \operatorname{Var}(U)=1/8$。独立两方向相加得 $\mathbb E S=1,\ \operatorname{Var}(S)=1/4$。最后乘 $4\kappa$ 得 $\mathbb E\lambda=4\kappa$、$\operatorname{Var}(\lambda)=4\kappa^2$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 由 $\lambda=4\kappa S$，密度 $\rho_\lambda(\lambda)=(4\kappa)^{-1}g(\lambda/(4\kappa))$，因此 $\lambda\downarrow0$ 时趋于 $1/(4\pi\kappa)$。再令 $\lambda=\omega^2$，对 $\omega>0$ 角频率的密度是 $2\omega\,\rho_\lambda(\omega^2)$，故首项为 $\omega/(2\pi\kappa)$。两种变量的带底密度不一样，差别是换元的 Jacobian。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 用两侧对称及 (11.4)，概率是
$$
2\int_0^\epsilon \left(\frac{2}{\pi^2}\log(1/t)+O(1)\right)dt
=\frac4{\pi^2}\epsilon\log(1/\epsilon)+O(\epsilon).
$$
除以带宽 $2\epsilon$ 后比值随 $\epsilon\downarrow0$ 增大，故每单位宽度的模式比例变高。但概率本身趋于零，所以单个点没有质量。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 条件 $\lambda=4\kappa$ 等价于 $\cos q_1+\cos q_2=0$。固定 $q_1$，解为 $q_2\equiv\pi+q_1$ 或 $q_2\equiv\pi-q_1$（模 $2\pi$）。因 $N$ 偶，两个角都在周期格上；只有 $q_1=0$ 或 $\pi$ 时这两个解合并，其余 $N-2$ 个 $q_1$ 各给两解。因此共有 $2(N-2)+2=2N-2$ 个，比例 $(2N-2)/N^2$ 趋零。这与连续密度在该点有可积奇性一致。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 令原点相对质量为 $\beta\ge1$，其余为一。将方程与 $u$ 作 $\ell^2$ 内积，得 $\langle u,Tu\rangle=\lambda[\|u\|^2+(\beta-1)|u(0)|^2]$。由 Fourier 符号 $0\le t\le8$，左端 $\le8\|u\|^2$；若 $u\ne0$ 且 $\lambda>8$，右端至少是 $\lambda\|u\|^2>8\|u\|^2$，矛盾。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 由 (12.2)，减重比例 $\epsilon=1/[\lambda G_{\lambda-8}(0)]$，质量比为
$$
1-\frac1{\lambda G_{\lambda-8}(0)} .
$$
$\lambda G_{\lambda-8}(0)$ 随 $\lambda$ 严格递减，故较小质量比对应较大 $\epsilon$ 与较大的 $\lambda$。还可以用 $J$ 的值域 $(1,\infty)$ 核对质量比确在零与一之间。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 旋转或反射保持 $T$、原点与 $\delta_0$，故四个相邻点的响应相等。在原点用核方程得 $(4+\delta)G_\delta(0)-4G_\delta(e_1)=1$，所以
$$
G_\delta(e_1)=\frac{(4+\delta)G_\delta(0)-1}{4}.
$$
路径展开表明该值严格正，但回到物理模态要乘 $(-1)^{x_1+x_2}$，所以最近邻的符号与原点相反。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 第十一章原来的频率平方除以 $\kappa$ 后，对 $t=4S$ 的密度在零处趋于 $(1/4)(1/\pi)=1/(4\pi)$。于是
$$
G_\delta(0)=\int_0^8\frac{\rho_T(s)}{\delta+s}\,ds.
$$
给定任意 $\eta>0$，取固定小 $b$ 使得 $0<s<b$ 时 $|\rho_T(s)-1/(4\pi)|<\eta$。这段积分以 $\log[(\delta+b)/\delta]$ 为共同因子，被 $1/(4\pi)\pm\eta$ 控制；$s\ge b$ 的积分有界于 $1/b$。除以 $\log(1/\delta)$ 先取极限，再让 $\eta\downarrow0$，得到 $1/(4\pi)$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $\delta=1$ 时 (12.3) 给 $G_1(x)\le(4/5)^{10}\approx0.1074$。推导把每个合法步长 $k\ge10$ 上到达同一格点的路径数，一律用所有 $4^k$ 条长度 $k$ 的方格路径上界。因此未区分路径终止位置、步数奇偶等约束，所得几何尾只是上界，不能由它认定实际核达到这个值或恰好按 $4/5$ 衰减。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 相邻时反号支要求 $\epsilon>1/2$，同号支总存在。质量比 $2/5$ 给减重 $\epsilon=3/5$，因此有两支，各通道一支；质量比 $3/4$ 给 $\epsilon=1/4$，只有同号支。各个频率下的空间维数都是一，因为两个通道的响应矩阵本征值不同。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 此时 $\epsilon=1/2$，所以 $\epsilon C_{e_1}=1$。$J_-$ 严格递减，任何 $\lambda>8$ 时 $\epsilon J_-(\lambda)<1$，故没有带上反号根。若强在带顶使用两点反号源，交错场的 Fourier 变换正比 $(1-e^{-iq_1})/t(q)$。在 $|q_1|\ge |q|/2$ 的小圆锥内其模至少为常数除以 $|q|$，平方在二维径向积分对数发散。标量极限匹配等于一不代表重构的场属于 $\ell^2$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 单缺陷条件为 $J(\lambda_0)=1/\epsilon$。在这个 $\lambda_0$ 上，同号响应 $J_+(\lambda_0)$ 增加了严格正的 $\lambda_0G_{\lambda_0-8}(d)$；反号则减去它。两响应都随 $\lambda$ 严格下降，所以同号交点只能移向更大 $\lambda$，反号交点（若存在）只能移向更小 $\lambda$。即 $\lambda_-<\lambda_0<\lambda_+$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 设 $\Omega=\sqrt{\kappa/m}$。由命题 13.3，平方值差 $0<\lambda_+-\lambda_-\le2Cr^{|d|_1}$。角频率差为
$$
\omega_+-\omega_-=
\Omega\frac{\lambda_+-\lambda_-}{\sqrt{\lambda_+}+\sqrt{\lambda_-}}
\le\frac{\Omega C}{\sqrt8}\,r^{|d|_1},
$$
因为两个 $\lambda$ 均大于八。这是上界，并非断言差必按同一个底数渐近。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 原点不改符号，$d$ 点乘 $(-1)^{d_1+d_2}$。若 $d=(1,0)$，此因子为负，故交错同号支的物理位移反号，交错反号支的物理位移同号。若 $d=(2,0)$，因子为正，两个名字分别对应原位移的同号与反号。这里判断的是存在该支时的符号，是否存在仍由 $C_d$ 与 $\epsilon$ 的阈值决定。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 缺陷空间一维，$u^\perp=\{0\}$，因此没有压缩谱，发散通道恒给一支。此时 $B(\lambda)$ 的唯一元素为 $\epsilon_1\lambda G_{\lambda-8}(0)$，故标量匹配式正是 $1=\epsilon_1\lambda G_{\lambda-8}(0)$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 压缩直线的单位向量为 $(\sqrt{\epsilon_2},-\sqrt{\epsilon_1})/\sqrt{\epsilon_1+\epsilon_2}$。$C$ 只有两个相同的非对角项 $-8D(d)\sqrt{\epsilon_1\epsilon_2}$，故在该向量上的二次型是
$$
\frac{16\epsilon_1\epsilon_2}{\epsilon_1+\epsilon_2}D(d).
$$
相邻时第十三章用坐标对称证明 $D(d)=1/4$；等比例 $\epsilon$ 时得到 $2\epsilon$，所以第二支当且仅当 $\epsilon>1/2$ 出现。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 此时 $u^\perp$ 是和为零的平面。交换两个邻点不变，故该平面上两个相互正交的单位向量 $(0,1,-1)/\sqrt2$ 和 $(-2,1,1)/\sqrt6$ 对角化压缩。非对角条目分别是 $-8\epsilon d_{\rm e}$（原点和两邻点）与 $-8\epsilon d_{\rm diag}$（两邻点之间），代入二次型得到
$$
8\epsilon d_{\rm diag},
\qquad \frac{8\epsilon}{3}(4d_{\rm e}-d_{\rm diag}).
$$
两条阈值需分别与 $1$ 比较，不凭缺陷个数预先决定模式数。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** Fourier 一侧要求 $\widehat v=p(q)/t(q)$，其中 $p(q)=\sum_j b_j e^{-iq\cdot d_j}$。如果 $p(0)\ne0$，商在零点邻域量级为 $|q|^{-2}$，平方不可积。若 $p(0)=0$ 但 $\nabla p(0)\ne0$，在线性项远离零的一个开圆锥里，$|p(q)|\ge c|q|$，商的平方至少量级 $|q|^{-2}$，二维积分仍发散。若两项都为零，Taylor 给 $p(q)=O(|q|^2)$，商在原点邻域有界、别处光滑，所以属于 $L^2$，反演得所需惟一 $\ell^2$ 解。因为 $p(0)=\sum b_j$、$\nabla p(0)=-i\sum b_jd_j$，即得结论。真实阈值模态还要求每项 $b_j=8\epsilon_j v(d_j)$；外加源可逆的条件并不能保证这组反馈匹配。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 全部减重同乘 $\sigma$ 时，$B(\lambda)$ 恰变为 $\sigma$ 乘固定权重下的矩阵。对当前存在的每一个排序根，若增大 $\sigma$，原 $\lambda$ 的对应特征值就严格大于一；曲线随 $\lambda$ 严格递减，且高频极限仍小于一，所以新根严格在原根之上，原模式不会消失。其他带边极限也按 $\sigma$ 放大，可能越过一产生新根，但不能降低计数。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 第十三章给出 $D((1,0))=1/4$。仅两个有序非对角点对贡献，所以 $\mathcal D=2\rho^2/4=\rho^2/2$，$S=2\rho$。代入定理 15.2 得极限 $\exp(-\pi/2)$。这里的参照是总减重 $2\varepsilon\rho$ 的单点，而不是其中一粒减重 $\varepsilon\rho$ 的点。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 非对角点对给 $\mathcal D=\rho_1\rho_2/2$。因此比值极限是 $\exp[-2\pi\rho_1\rho_2/S^2]$。固定 $S$ 时，$\rho_1\rho_2=S^2/4-(\rho_1-\rho_2)^2/4$，在等分时最大，故比值最小为 $e^{-\pi/2}$。先对每个固定权重取 $\varepsilon\downarrow0$，再令一侧权重趋零，所得数值趋于 $1$；这一步不主张两个极限可任意交换。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 共有四对边邻点、两对对角点，各自需数两个顺序。若共同权重为 $\rho$，则 $S^2=16\rho^2$ 且
$$
\mathcal D=2\rho^2\bigl[4D((1,0))+2D((1,1))\bigr].
$$
代入边位移常数 $1/4$，得到比值极限 $\exp[-\pi/2-\pi D((1,1))]$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** $B$ 是实对称矩阵，弱缺陷下最高通道简单，可以选实本征向量使其与 $e$ 的内积为正。向量 $a$ 趋于逐项正的 $e$，故两点交错坐标 $v$ 最终同号，且比值趋于 $1$。原物理坐标 $u(d)=(-1)^{d_1+d_2}v(d)$ 给两点不同的奇偶符号，故两振幅最终反号、比值趋于 $-1$。这里 $d=(d_1,d_2)$ 是一个格点的两个坐标。全局乘非零常数会在比值里抵消，所以无需先求全格点范数。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 用同一个减重 $\varepsilon S$ 的单点作参照，给两份定理 15.2 的比值，再相除：
$$
\frac{\delta_1(\varepsilon)}{\delta_2(\varepsilon)}
\longrightarrow \exp[-4\pi(\mathcal D_1-\mathcal D_2)/S^2].
$$
两份 $\log(1/\delta_i)$ 的 $1/\varepsilon$ 系数相同，都是 $\pi/(2S)$；但对数之差有有限极限，取指数后给出上式，而非自动得到 $1$。因此位置不改变小频隙的指数尺度，却改变它前面的系数。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

写 $\Delta u_j=u_{j+1}-2u_j+u_{j-1}$。冲激的奇阶时间导数在零点都为零，而二阶、四阶分别由 $c^2\Delta\delta_0,c^4\Delta^2\delta_0$ 给出。因为 $(\Delta\delta_0)_0=-2$、$(\Delta\delta_0)_1=1$、$(\Delta\delta_0)_2=0$，且 $(\Delta^2\delta_0)_2=1$，得到
$$
 C_0=1-c^2t^2+O(t^4),\qquad C_1=c^2t^2/2+O(t^4),\qquad
 C_2=c^4t^4/24+O(t^6).
$$
在贝塞尔级数中，$N=0$ 的 $q=1$ 项是 $-(ct)^2$，而 $N=2,4$ 的 $q=0$ 项分别是 $(ct)^2/2!$、$(ct)^4/4!$，互相核对。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

由级数取绝对值，有 $|C_j(t)|\le e^{(ct)^2}(ct)^{2|j|}/(2|j|)!$。故固定有界时间区间内，可以逐项求和，且乘 $j^2$ 仍绝对可和。给 $\widehat C(k)=\cos(2ct\sin(k/2))$ 取 $k=0$ 得 $\sum_j C_j(t)=1$，再对 $t$ 积分得 $\sum_j S_j(t)=t$。对 $\widehat C$ 在零点求二阶导数：$\widehat C(k)=1-c^2t^2 k^2/2+O(k^4)$。另一方面逐项微分给 $\widehat C''(0)=-\sum_j j^2 C_j(t)$，于是第二矩为 $c^2t^2$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

记 $Du_j=u_{j+1}-u_j$。在平方可和空间，$\Delta=-D^*D$，因为移位的伴随为反向移位。解和它的时间导数都在该空间，故可对内积范数求导：
$$
 E'(t)=\Re\langle\dot u,\ddot u\rangle+
           c^2\Re\langle D\dot u,Du\rangle
      =c^2\Re\langle\dot u,(\Delta+D^*D)u\rangle=0.
$$
位移冲激的 $D\delta_0$ 在两个位置取 $\pm1$，故能量为 $c^2$。速度冲激的初位移为零，初速度 $\delta_0$ 的范数为一，能量为 $1/2$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

固定定理选取的 $y>0$。对每个 $0\le s\le t$，
$$
 |C_j(s)|\le e^{-2|j|y+2cs\sinh y}
       \le e^{-2(c+\delta)ty+2ct\sinh y}=e^{-\eta t}.
$$
故 $\left|\int_0^t C_j(s)\,ds\right|\le t e^{-\eta t}$。此处控制了整个时间区间的振幅，不要求 $C_j$ 随时间单调。实际上 $C_j$ 会振荡、甚至在某些终点时刻为零，而这并不迫使它的过去时间积分为零，不能用终点值直接替代区间内的上界。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

令 $N=2|j|$、$z=ct>0$。交错级数相邻绝对值之比为 $z^2/[(q+1)(N+q+1)]\le z^2/(N+1)<1$。因此首项与首两项分别给上、下界：
$$
 \frac{z^N}{N!}\left(1-\frac{z^2}{N+1}\right)
       \le C_j(t)\le \frac{z^N}{N!}.
$$
括号正；固定 $z$ 而 $N\to\infty$ 时趋于一，所以 $C_j(t)\sim z^{2|j|}/(2|j|)!$。这也直接说明固定正时间并不会出现有限支撑。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

物理坐标为 $x=dj$，右前沿中心 $x=dc\,t$。由于 $\alpha=2(j-ct)/L$，固定范围的 $\alpha$ 对应物理长度标度 $dL/2$，即 $t^{1/3}$ 阶；这并不改变中心速度。最近整数带来至多 $1/2$ 格误差，故 $\alpha=2\beta+O(L^{-1})$。由定理和 Airy 函数的连续性，$LC_{j(t)}(t)\to\operatorname{Ai}(2\beta)$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

$H(1)=0$，且求导后两个含 $v/\sqrt{v^2-1}$ 的项相消，得 $H'(v)=\operatorname{arcosh}v$。由 $\cosh s=1+s^2/2+O(s^4)$，有 $\operatorname{arcosh}(1+\rho)\sim\sqrt{2\rho}$。积分得到
$$
 H(1+\rho)\sim \frac{2\sqrt2}{3}\rho^{3/2}\qquad(\rho\downarrow0).
$$
若 $j-ct=\beta(ct)^{1/3}+o((ct)^{1/3})$ 且 $\beta>0$，则 $\rho=j/(ct)-1\sim\beta(ct)^{-2/3}$，故锥外指数 $2ct H(1+\rho)\to 4\sqrt2\,\beta^{3/2}/3$。这个界不再随时间趋零，且没有给出 Airy 近似里的振幅因子。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

傅里叶乘子给 $u_j(t)=\sum_{\ell}C_{j-\ell}(t)g_\ell$，此和绝对收敛。取每项绝对值，用统一核界，得到 $\sup_j|u_j(t)|\le K_0(1+ct)^{-1/3}\sum_\ell|g_\ell|$。若能换成更大的幂，取 $g=\delta_0$，则它应在前沿最近整数上也成立，但那里 $L C_j(t)\to\operatorname{Ai}(0)>0$。乘 $L$ 后较大幂的假想上界会趋零，矛盾。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

对固定 $\ell$ 在前沿，$j-\ell>0$ 当 $t$ 充分大。其前沿坐标由 $\alpha$ 改为 $\alpha-2\ell/L$。各移位的 Airy 近似在同一个稍大的有界区间一致；又 Airy 函数在紧区间一致连续，故
$$
 L u_j(t)=\sum_\ell g_\ell\operatorname{Ai}(\alpha-2\ell/L)+O_g(L^{-1/2})
         =\operatorname{Ai}(\alpha)\sum_\ell g_\ell+o(1)
$$
且对有界 $\alpha$ 一致。取 $g=\delta_0-\delta_1$ 即消去主要项。这不是逐格位移恒等于零，只是前沿首项精确抵消。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

设 $\phi=N\theta-z\sin\theta$，$b(\theta)=1-e^{-2i\theta}$。贝塞尔积分用同一相位写成
$$
 C_j-C_{j-1}=\frac1{2\pi}\int_{-\pi}^{\pi} b(\theta)e^{i\phi(\theta)}\,d\theta .
$$
固定 $R$ 并令 $w=L\theta$，在 $|w|\le R$ 上 $Lb(w/L)\to2iw$，而相位一致趋近 $\alpha w+w^3/3$。故乘 $L^2$ 后的中段趋近对应的导数积分乘 $2$。

还需把尾部一致地去掉。设 $s=R/L$，对 $R$ 充分大及 $s\le\theta\le\pi$，有 $\phi'\ge c_1L^3\theta^2,\ \phi''\ge0$，其中 $c_1>0$ 固定；这是主文 $1-\cos\theta$ 的下界吸收了 $-AL$ 以后得到的。又 $|b|\le2\theta,\ |b'|\le2$。分部积分产生的两个端点项合计为 $O(1/(L^3s))$，含 $b'$ 的一项由 $\int_s^\pi 2/(c_1 L^3\theta^2)\,d\theta=O(1/(L^3s))$ 控制，剩余项用
$$
 \int_s^\pi\frac{\theta\phi''}{(\phi')^2}\,d\theta
   =[-\theta/\phi']_s^\pi+\int_s^\pi\frac{d\theta}{\phi'}
   =O(1/(L^3s)).
$$
乘 $L^2$ 后为 $O(1/R)$，负端同理。Airy 导数的尾也为 $O(1/R)$：在相位 $\alpha w+w^3/3$ 上用同一分部积分，将 $\phi'$ 换成 $\alpha+w^2$，振幅换成 $iw$ 即可。截断积分本身及其 $\alpha$ 导数因此都在紧区间一致收敛，导数积分确是 $\operatorname{Ai}'$。先令 $t\to\infty$ 再令 $R\to\infty$，得到所求的一致极限。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

例中 $v=0$，归一化后 $|u_n|^2=(3/5)4^{-|n|}$。由于 $M\ge1$，正、负两个尾部不相交，而且 $n$ 与 $-n$ 贡献相同。总和为
$$
 2\frac35\sum_{n=M}^\infty4^{-n}
 =\frac85\,4^{-M}.
$$
两边各贡献 $(4/5)4^{-M}$；这不是一般域壁都满足的性质，只来自这个例子左右绝对值完全对称。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

现在 $r_-<1<r_+$，故 $u=0$。跨界一步满足 $v_0=-b_{-1}v_{-1}/a_0=-2/2=-1$。左尾向左每步乘 $-1/2$，右尾向右每步也乘 $-1/2$，于是
$$
 v_{-1-k}=(-1/2)^k,\qquad v_k=-(-1/2)^k\qquad(k\ge0).
$$
总平方和是 $2\sum_{k\ge0}4^{-k}=8/3$，故乘 $\sqrt{3/8}$ 后归一。跨界系数同时用了左格的 $b_{-1}$ 和右格的 $a_0$；从左继续往右的体乘子本是 $-2$，进入右尾后才是 $-1/2$，二者都不等于实际跨界的 $-1$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

左尾与 $u_0=1$ 不变，原递推的第一步 $u_1=-1/2$ 变成 $u_1=-\eta/2$，右尾其余各步仍乘 $-1/2$，故 $u_n=\eta(-1/2)^n$（$n\ge1$）、$v=0$。中点的刚度值可能因补偿 $C$ 改选而变，但此时中点方程仍是 $Tu=0$。平方范数分两侧计为
$$
 \sum_{n\le0}4^{-|n|}+\eta^2\sum_{n\ge1}4^{-n}
 =\frac43+\frac{\eta^2}3.
$$
归一化后 $n\ge1$ 的振幅平方和就是 $\eta^2/(4+\eta^2)$，随 $\eta$ 增大而增大。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

左尾还是 $u_{-j}=(-1/2)^j$（$j\ge1$），平方和有限。右侧连乘为
$$
 u_n=(-1)^n\prod_{k=0}^{n-1}\left(\frac{k+1}{k+2}\right)^p
     =\frac{(-1)^n}{(n+1)^p}.
$$
因此右尾的平方和收敛当且仅当 $2p>1$。在 $p=1/2$ 正好是发散的调和级数。这里 $r_+=1$，对应的极限体链在中点闭隙；即使 $p>1/2$，振幅也只按幂衰减，且不满足定理中 $r_+\ne1$ 的假设。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

设 $g_n=(-1/2)^{|n|}$，$e_0$ 为第零格的基向量。未补偿刚度算子为 $3I-H-P$，其中 $P(u,v)=(u_0e_0,0)$。若特征值为 $3$，必须满足 $Tu=0,\ T^*v=-u_0e_0$。由定理使用的递推，$u=u_0g$ 且 $\ker T^*=\{0\}$。第一类珠子的方程与 $g$ 取内积，则
$$
 \langle g,T^*v\rangle=\langle Tg,v\rangle=0,\qquad
 \langle g,-u_0e_0\rangle=-u_0\quad(\langle g,e_0\rangle=1).
$$
因此 $u_0=0$，先有 $u=0$，再有 $T^*v=0$ 而 $v=0$。说明不补那一根弹簧不是只改旧模的振幅，确实消除了恰在 $\lambda=3$ 的模。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

此时 $r=1/2$，定理给
$$
 \lim_{N\to\infty}2^N s_1(T_N)
 =b(1-r^2)=2(1-1/4)=\frac32 .
$$
因此刚度劈裂为 $2s_1(T_N)=3\cdot2^{-N}(1+o(1))$。这是相邻两支 $\lambda$ 的差，不是各支离中点的距离，后者少一个因子 $2$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

$T_2=\bigl(\begin{smallmatrix}1&2\\0&1\end{smallmatrix}\bigr)$，所以 $T_2^*T_2=\bigl(\begin{smallmatrix}1&2\\2&5\end{smallmatrix}\bigr)$。特征多项式是 $x^2-6x+1$，根为 $3\pm2\sqrt2=(\sqrt2\pm1)^2$。两奇异值为 $\sqrt2-1,\sqrt2+1$；刚度谱是 $3\pm(\sqrt2-1)$ 和 $3\pm(\sqrt2+1)$。开体隙是 $(3-1,3+1)=(2,4)$，只有离中心距离 $\sqrt2-1<1$ 的前一对进入，后一对的距离超过 $1$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

$\|x\|=1$ 时，所给 $x_j=(-1)^j/\sqrt{N}$ 的前 $N-1$ 个分量经 $T_N$ 作用为 $(a-b)x_j$，末分量仅为 $ax_{N-1}$，因为右移到边界外被置零。因此
$$
 (a-b)^2\le s_1(T_N)^2\le\|T_Nx\|^2
 =(a-b)^2+\frac{b(2a-b)}{N}.
$$
系数 $b(2a-b)=a^2-(a-b)^2$ 就是末格不能与右邻抵消时，多出来的平方；用在每格均分的单位试向量后，它乘上 $1/N$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

由 $\sin t/t\to1$，有 $2N\sin(\pi/(4N+2))\to\pi/2$；这就是所求极限。$N=1$ 时 $T_1=[a]$，公式给 $2a\sin(\pi/6)=a$。$N=2$ 时 $T_2^*T_2/a^2=\bigl(\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\bigr)$，较小特征值是 $(3-\sqrt5)/2$。故 $s_1=a(\sqrt5-1)/2=2a\sin(\pi/10)$，与公式一致。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

令 $s=s_1(T_N)$。取正根并有理化差值：
$$
 \omega_+-\omega_-=\frac{2s}{\sqrt m\,(\sqrt{C+s}+\sqrt{C-s})}
 =\frac{b(1-r^2)}{\sqrt{mC}}r^N(1+o(1)).
$$
这里 $s>0$，因为有限链的 $T_N$ 可逆；又有 $s<C$，因为 $D_N$ 正定。故平方根的严格凹性给 $(\omega_++\omega_-)/2<\sqrt{C/m}$，两条频率关于 $\sqrt{C/m}$ 并不严格对称。

</div>

## 第二十章　交替半链的端点 Green 函数与局部谱测度

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

$\gamma=1,\beta=3$，两个闭谱带为 $[-3,-1]$ 与 $[1,3]$。弱首键给零处原子 $1-1/4=3/4$。在 $E=2$ 处，（20.3）给
$$
\rho_1(2)=\frac{\sqrt{(9-4)(4-1)}}{2\pi\cdot4\cdot2}=\frac{\sqrt{15}}{16\pi}.
$$
交换 $a,b$ 不改变两段谱带，但原子降为零，分母中的第二根键平方变为一，所以该处的密度为 $\sqrt{15}/(4\pi)$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

零能量首方程 $a u_1=0$，因此 $u_1=0$；后面从递推得奇数位置全为零，偶数位置 $u_{2j}=(-a/b)^j u_0$。非零解平方可和恰在 $a<b$，此时若令 $u_0=1$，平方范数为 $\sum_{j\ge0}(a/b)^{2j}=[1-(a/b)^2]^{-1}$。规范化后端点模平方为 $1-(a/b)^2$，并且零模空间只一维，端点测度在零的质量恰为单位端点投影到此模的平方范数。若 $a\ge b$，没有此模，也就没有原子。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

置 $E=2a\sin\theta$，$|\theta|\le\pi/2$。半圆密度乘 $dE$ 成为 $(2/\pi)\cos^2\theta\,d\theta$，积分是一。二阶矩为
$$
\frac{8a^2}{\pi}\int_{-\pi/2}^{\pi/2}\sin^2\theta\cos^2\theta\,d\theta=a^2.
$$
直接计算 $J_{a,a}e_0=a e_1$，故 $e_0^\ast J_{a,a}^2e_0=\|J_{a,a}e_0\|^2=a^2$，与密度积分一致。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

在三点上，尾部 $1,2$ 的 resolvent 首项是 $z/(z^2-b^2)$，再作一次 Schur 消去得
$$
m_{[0,2]}(z)=\frac{z^2-b^2}{z(z^2-a^2-b^2)}.
$$
展开为 $z^{-1}+a^2 z^{-3}+a^2(a^2+b^2)z^{-5}+O(z^{-7})$，所以二、四阶矩与无限链相同：从零出发并返回的长度四以内的路径不可能走到第三号点。有限式的零原子权为 $b^2/(a^2+b^2)$，因为这个奇数点的截断总有零模；无限时还须检查整个偶数尾的平方可和性，尤其 $a\ge b$ 时有限式里的零原子不能原样留下。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

$J_{a,b}e_0=a e_1$，再作用一次得 $J_{a,b}^2e_0=a^2e_0+ab e_2$。故 $M_2=a^2$、$M_4=a^4+a^2b^2$，于是
$$
a=\sqrt{M_2},\qquad b=\sqrt{M_4/M_2-M_2}.
$$
正键允许取正根。题给矩得 $a=2,\ b=\sqrt{5-4}=1$；这是强首键，虽然谱带与弱首键 $(1,2)$ 相同，端点矩已经区分两者。

</div>

## 第二十一章　只改端点：半链局域谱的完整门槛

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

均匀链的 $m_a$ 满足 $a^2m_a^2-zm_a+1=0$，故在真实外侧根上 $E=\tau+a^2/\tau$。这只有 $|\tau|>a$ 时才落在定理 21.2 允许的分支。沿该分支写成 $E=a^2m_a+1/m_a$，微分给 $m_a'(E)=1/(a^2-\tau^2)$。端点原子权因而为 $1-a^2/\tau^2$。在 $|\tau|=a$，候选到达 $\pm2a$，极点退化成平方根阶的边界奇性，不再有非零原子；权重从外侧趋零也与此相符。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

两种参数均有 $\tau+b^2/\tau=5$，候选同为 $(5-\sqrt{13})/2$ 和 $(5+\sqrt{13})/2$。前者在 $(0,1)$，后者在 $(3,\infty)$。$\tau=1<b$，真实特征值是从旧零模移动来的中隙小根；$\tau=4>b$，真实特征值是带外大根。平方消根抹掉了 $m_a$ 分支信息，故单看候选集合分不清两个情况。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

$\beta=3,\gamma=1$，中隙是 $(-1,1)$。式（21.4）成为 $E^2-\tfrac52 E-3=0$，解为
$$
E_+=\frac{5+\sqrt{73}}4>3,\qquad -1<E_-=\frac{5-\sqrt{73}}4<0 .
$$
因 $\tau=2>b=1$、$a>b$，定理 21.2 在正带外和负半中隙各给一个根，二者都是真实特征值，没有其他根。严格单调的 $m_a$ 限制的是**每个连通谱隙**中的根数，不限制不同谱隙合在一起总只有一个。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

定理 21.2 给 $0<|\tau|<b$ 时的唯一同号中隙根。由 $m_a(E)=1/\tau$ 且在这段中隙只有零处发散，$|\tau|\to0$ 时必有 $E(\tau)\to0$。将（21.4）乘 $\tau$ 并整理，得
$$
\frac{E(\tau)}{\tau}=\frac{b^2-a^2+E(\tau)^2}{b^2+\tau^2}
\ \longrightarrow\ 1-\frac{a^2}{b^2}.
$$
极限正是未扰动零模在端点的谱权；端点权越高，它受到同样小边界改动时的能量初速越大。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

半圆式给 $m_a(1+i0)=(1-i\sqrt3)/2$、$m_a(-1+i0)=(-1-i\sqrt3)/2$，原密度在两处均为 $\sqrt3/(2\pi)$。由（21.2），正侧分母为 $(3/4)^2+(\sqrt3/4)^2=3/4$，负侧为 $(5/4)^2+(\sqrt3/4)^2=7/4$。所以新密度分别是 $2\sqrt3/(3\pi)$、$2\sqrt3/(7\pi)$，比为 $7/3$。加端点对角修正破坏了原先把能量反号的对称性，因此原谱带位置不动，但端点分布不再对称。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 先由 $s_1=1$ 得 $b_0=1$。二阶矩给 $a_0^2=s_2-b_0^2=5-1=4$，而正键条件保证 $a_0=2$。三阶矩满足 $17=1+2\cdot1\cdot4+4b_1$，故 $b_1=2$。四阶矩由 (22.3) 给
$$
 97=5^2+4(1+2)^2+4a_1^2=61+4a_1^2,
$$
故 $a_1^2=9$、$a_1=3$。恢复结果为 $(b_0,b_1)=(1,2)$、$(a_0,a_1)=(2,3)$，并且正值规范消除了键系数平方根的符号歧义。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 端点向量经一次及两次作用分别为
$$
 Je_0=ae_1,\qquad J^2e_0=a^2e_0+abe_2 .
$$
由自伴性，$s_2=\|Je_0\|^2=a^2$，$s_4=\|J^2e_0\|^2=a^4+a^2b^2$。因为 $a,b$ 均正，反解为
$$
 a=\sqrt{s_2},\qquad b=\sqrt{\frac{s_4-s_2^2}{s_2}} .
$$
在这类半链中 $s_2>0,s_4>s_2^2$，两个根式有正值。如果首根键断开，$s_2=0$ 就不能用后一个公式恢复第二根键，这也与端点无法看到断开后的部分一致。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 对任意非零实列向量 $c=(c_0,\ldots,c_n)^T$，令 $P(x)=\sum_{i=0}^n c_i x^i$。由谱表示，
$$
 c^TG_nc=\int P(x)^2d\mu(x)=\|P(J)e_0\|^2 .
$$
引理22.1 表明最高非零次数项在对应最大坐标上的系数不为零，故 $P(J)e_0\ne0$，于是 Gram 矩阵实对称正定。若从端点数起第 $N$ 根键为零，即 $a_{N-1}=0$，所有 $J^ke_0$ 永远留在前 $N$ 个坐标；因此 $e_0,Je_0,\ldots,J^Ne_0$ 共 $N+1$ 个向量在线性维数最多为 $N$ 的空间内必相关。取一个非零关系的系数向量 $c$ 即有 $c^TG_Nc=0$，从而 $G_N$ 奇异。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 由 $p_0=1$ 得 $\kappa_0=1$，而 (22.5) 给 $\kappa_{j+1}=\kappa_j/a_j$。迭代即有 $\kappa_n=(a_0\cdots a_{n-1})^{-1}$。在均匀零对角链中，(22.6) 化为 $p_{j+1}=xp_j/a-p_{j-1}$（取 $p_{-1}=0$）。于是
$$
 p_0=1,\quad p_1=\frac xa,\quad
 p_2=\frac{x^2}{a^2}-1,\quad
 p_3=\frac{x^3}{a^3}-\frac{2x}a .
$$
每个首项系数都为 $a^{-j}$，与通式一致；由定理22.2，这些多项式关于端点局部谱测度标准正交。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 例如将所有后续键都取一，两条链的首根键分别取 $\varepsilon$ 和 $2\varepsilon$，其中 $0<\varepsilon<1/2$，且全部对角元均为零。第二十二章的二阶矩公式给两者分别为 $\varepsilon^2$ 和 $4\varepsilon^2$，差为 $3\varepsilon^2$。但恢复的首键差等于 $\varepsilon$，两种误差的比为
$$
 \frac{\varepsilon}{3\varepsilon^2}=\frac1{3\varepsilon}
 \longrightarrow\infty\quad(\varepsilon\downarrow0).
$$
因此即使键系数统一有界，只要没有统一正下界，就不存在对这族链将二阶矩差统一 Lipschitz 地转成首键差的常系数。这否定的是以二阶矩恢复首键的统一 Lipschitz 界，不否定准确矩下的唯一性。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** $J_1$ 是一阶矩阵 $(b_0)$，故 $s_0^{(1)}=1,s_1^{(1)}=b_0,s_2^{(1)}=b_0^2$。无限链由 (22.3) 有 $s_0=1,s_1=b_0,s_2=b_0^2+a_0^2$。所以前 $2N-1=1$ 阶及零阶一致，首差 $s_2-s_2^{(1)}=a_0^2$，正合 (23.1)。若改动截断对角元为 $b_0+c$，它的一阶矩变为 $b_0+c\ne s_1$，因此不再满足一阶一致。定理要求的是未经额外边界修正的主子矩阵。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 被删去的首个坐标为三，能够在六步之内到达它并返回端点的唯一额外路径为 $(0,1,2,3,2,1,0)$，取对应键权得
$$
 s_6-s_6^{(3)}=a^2b^2c^2 .
$$
三点截断为
$$
 \begin{pmatrix}0&a&0\\a&0&b\\0&b&0\end{pmatrix}.
$$
其特征多项式为 $z(z^2-a^2-b^2)$，因此本征值为 $0$、$\pm\sqrt{a^2+b^2}$。第三根键 $c$ 不进入截断本征值，却出现在首次漏掉的端点谱矩中。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 二点矩阵的本征值为 $-2,2$、端点权重各为 $1/2$，对无限链已知 $s_0=1,s_1=0,s_2=4,s_3=0,s_4=2\cdot2^4=32$。因此 $P(x)=1+x+x^2+x^3$ 的准确积分是 $1+4=5$，而有限求积为
$$
 \tfrac12[1-2+4-8]+\tfrac12[1+2+4+8]=5 .
$$
对 $P=x^4$，有限求积恰为 $16$，与无限链准确值之差为 $32-16=16$，即首两根键平方之积 $a^4$。这核对了最高统一精确次数为三，而非四。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 代入 (23.4)，得到
$$
 |m_0(z)-m_3(z)|\le
 \frac{2\cdot 2^6}{4^7(1-2/4)}=\frac1{64}.
$$
若 $z=i$，则 $|z|=1<R$，不满足将 resolvent 作为矩级数按 $R/|z|<1$ 求绝对尾和的条件，(23.4) 不能用。但函数 $f(x)=1/(i-x)$ 在整个实区间 $[-2,2]$ 上连续；其实部、虚部均可由多项式一致逼近。因此由 (23.3) 可知 $|m_0(i)-m_N(i)|\to0$。这一论证只给收敛性，若要定量收敛率还需一个相应的一致逼近界。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 对互异节点 $\xi_1,\ldots,\xi_N$，Lagrange 多项式 $L_i$ 的次数为 $N-1$，满足 $L_i(\xi_j)=0$ 在 $j\ne i$ 时、$L_i(\xi_i)=1$。所以 $L_i^2$ 次数为 $2N-2$，不超过给定的精确次数。用它作为被积函数得
$$
 \int L_i(x)^2d\mu(x)=\sum_j w_jL_i(\xi_j)^2=w_i .
$$
而 $L_i$ 为非零实多项式，上一章证明的矩内积正定性使该积分严格正。因此所有权重 $w_i>0$，没有额外的正权假设也能推出。

</div>

## 第二十四章

[回到本章习题](24_pinned_harmonic_chain_thermal_correlations.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$\Delta=\sqrt5$，$r=(3-\sqrt5)/2$。所以 $C(0)=1/\sqrt5$，$C(1)=(3-\sqrt5)/(2\sqrt5)$，相邻位移差方差为 $2[C(0)-C(1)]=1-1/\sqrt5$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

从 (24.3) 减去 $(\tau/\Delta)r^j$ 得
$$
  \frac{\tau}{\Delta}\frac{r^{N-j}+r^{N+j}}{1-r^N}.
$$
它为正。$0\le j\le M$ 时，两项都至多 $r^{N-M}$，所以统一上界为 $2\tau r^{N-M}/(\Delta(1-r^N))$。固定 $M$ 和模型参数时这按 $N$ 指数衰减。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

常向量满足 $K_N\mathbf1=\nu\mathbf1$，所以平均位移的方差为 $\tau\mathbf1^{\mathsf T}K_N^{-1}\mathbf1/N^2=\tau/(N\nu)$。另一方面，
$$
  \sum_{j\in\mathbb Z}C(j)
   =\frac{\tau}{\Delta}\frac{1+r}{1-r}
   =\frac{\tau r}{\kappa(1-r)^2}
   =\frac{\tau}{\nu},
$$
其中最后一步是 $\nu=\kappa(r+r^{-1}-2)$。无限链的协方差总和等于有限环的平均位移方差乘 $N$；也可从 (24.3) 的周期求和直接看出这个关系。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$\theta=-\log r=2\operatorname{arsinh}\sqrt{\nu/(4\kappa)}\sim\sqrt{\nu/\kappa}$，所以 $r^m=e^{-m\theta}\to e^{-b}$。同时 $2\sqrt{\kappa\nu}/\Delta=2\sqrt{\kappa/(\nu+4\kappa)}\to1$。将两式代入 (24.4) 的第一式得到极限 $1-e^{-b}$。固定 $m$ 的线性方差不能直接用于这段与相关长度同阶的距离。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

平移不变性给 $\operatorname{Cov}(g_0,g_m)=2C(m)-C(m-1)-C(m+1)$，其中 $C$ 为偶函数。$m=0$ 时就是单键方差 $\tau(2r/(1+r))/\kappa\to\tau/\kappa$。$m\ge1$ 时，
$$
  2C(m)-C(m-1)-C(m+1)
   =-\frac{\tau}{\Delta}r^{m-1}(1-r)^2
   =-\frac{\tau}{\kappa}\frac{r^m(1-r)}{1+r}\longrightarrow0 .
$$
因此任意固定有限组梯度的高斯协方差趋于 $(\tau/\kappa)I$，即局部伸长有有限涨落，且极限是独立的；发散的是未去掉共同平移的位移。

</div>

## 第二十五章

[回到本章习题](25_unpinned_chain_gradients_and_brownian_bridges.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

式 (25.1) 给 $\operatorname{Cov}(q_1,q_3)=\alpha(1-3/4)=\alpha/4$，$\operatorname{Var}(q_2)=\alpha(2-4/4)=\alpha$。两点相差两格，故差的方差为 $\alpha(2-2^2/4)=\alpha$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

各对 $i\in I,j\in J$ 都是不同键，每对协方差为 $-\alpha/N$，所以合计 $-\alpha uv/N$。负相关来自所有键合起来总伸长为零，并不是沿链从一组传到另一组的额外相互作用，故只依赖组大小。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$q_1,\ldots,q_N$ 与 $g_1,\ldots,g_N$ 由三角线性双射联系，不再有总和限制。Gibbs 密度在 $g$ 中是独立的 $N(0,\alpha)$ 乘积；部分和的协方差为 $\alpha\min(k,\ell)$。除以 $\alpha N$ 后得到标准布朗运动的格点协方差，故可同一条布朗运动进行格点耦合，连续性给出一致逼近。极限是标准布朗运动，而非布朗桥。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

写 $q_k=k a_N/N+\widetilde q_k$，其中 $\widetilde q_0=\widetilde q_N=0$。能量二次式的交叉项是 $2(a_N/N)(\widetilde q_N-\widetilde q_0)=0$，常数项不影响归一化。所以均值为 $k a_N/N$，协方差仍为 (25.1)。归一化后，线性均值部分一致趋于 $at$，余下部分依分布趋于 $B^0(t)$；极限是 $B^0(t)+at$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

周期条件仍给 $\sum_i g_i=0$。对任何这样的 $g$，取部分和 $s_0=0,s_k=\sum_{i=1}^k g_i$，再令 $q_k=s_k-\overline s$，其中 $\overline s=N^{-1}\sum_{i=0}^{N-1}s_i$，是唯一的零平均位移代表。两超平面之间的线性双射具有常数体积因子，所以 $g$ 仍服从命题 25.1 的投影高斯。归一化后的 $s$ 的插值可取为布朗桥的插值；由于 $s_N=s_0$，网格平均恰是该插值在 $[0,1]$ 上的积分（逐段积分取两端平均）。插值几乎处处一致收敛，积分也收敛。因此零平均周期插值的极限是
$$
        B^0(t)-\int_0^1 B^0(x)\,dx.
$$
它的左右端值相同，但这个共同端值通常并非零。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 若 $\lambda=i\omega$、$\omega\ne0$，指数模能量不变，因此耗散式要求 $p^*\Gamma p=0$，特别是 $p_1=0$。由 $p=i\omega q$ 得 $q_1=0$。动量方程第一行给 $(Kq)_1=0$，即 $-\kappa_1q_2=0$；再用第二行和之后各行，推出所有位移和动量为零，与非零本征模矛盾。若所有固定势刚度取零，常向量 $q=(1,\dots,1)$ 满足 $Kq=0$，与 $p=0$ 一起就是平移零模。命题中排除 $\lambda=0$ 的 $K$ 正定一步此时不能用。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 记 $C_T=T\operatorname{diag}(K^{-1},I)$。逐块算得
$$
 A C_T=T\begin{pmatrix}0&I\\-I&-\Gamma\end{pmatrix},\qquad
 C_T A^\top=T\begin{pmatrix}0&-I\\I&-\Gamma\end{pmatrix}.
$$
所以和仅余右下块 $-2T\Gamma$。必须加上噪声方差率的右下块 $2T\Gamma$ 才能使协方差导数为零。等价地，对 $\tfrac12p^2$ 的 Itô 二次变差贡献是方差率的一半，正好补偿温度 $T$ 时的平均摩擦功率。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 令 $d_j=q_{j+1}-q_j$。弹簧对左、右点做功分别为 $\kappa_j d_j p_j$ 与 $-\kappa_j d_j p_{j+1}$。每点还分到弹簧势能的一半，时间导数均为 $\tfrac12\kappa_j d_j(p_{j+1}-p_j)$。合并后左点的贡献是 $+\tfrac12\kappa_j d_j(p_j+p_{j+1})=-j_j$，右点是它的反号 $+j_j$。弹簧只把能量从一个局部账本移到另一个，双方的总和为零。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 两维浴温矩阵满足 $T_{\min}I\preceq D_T\preceq T_{\max}I$。乘上 $W,W^\top$ 后仍保留半正定顺序，故夹住整个噪声协方差率 $Q$；再做 $e^{As}(\cdot)e^{A^\top s}$ 合同与积分，得到
$$
 T_{\min}\operatorname{diag}(K^{-1},I)\preceq C
 \preceq T_{\max}\operatorname{diag}(K^{-1},I).
$$
将不等式在动量第 $j$ 个基向量上求二次型，就得到 $\mathbb E p_j^2$ 的两端界。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 对 $E=\tfrac12 p^\top p+\tfrac12 q^\top Kq$，保守力的两项 $p^\top(-Kq)$ 与 $q^\top Kp$ 完全抵消。剩下
$$
 \begin{aligned}
 dE={}&[\gamma_L(T_L-p_1^2)+\gamma_R(T_R-p_n^2)]\,dt\\
   &+\sqrt{2\gamma_L T_L}\,p_1\,dB_L
     +\sqrt{2\gamma_R T_R}\,p_n\,dB_R .
 \end{aligned}
$$
稳态下左端平均能量导数为零，随机积分平均值为零，所以左右平均注入率之和为零。左端若向系统净注入 $J$，右端就净抽取同样的 $J$。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 定义 $I_L=\tfrac2\pi\int_0^\infty\omega^2\gamma_L|G_{11}|^2d\omega$、$I_R=\tfrac2\pi\int_0^\infty\omega^2\gamma_R|G_{1n}|^2d\omega$。独立噪声对动量方差的贡献先相加，故 $\mathbb E p_1^2=T_L I_L+T_R I_R$。等温一时得到 $I_L+I_R=1$；代入热浴净注入的计算，
$$
 J=\gamma_L[T_L-(T_L I_L+T_R I_R)]
   =\gamma_L(T_L-T_R) I_R .
$$
这里是浴的补偿功率与实际方差相减才出现温差，而不是将两路随机响应直接相减。展开 $I_R$ 的前因子即得 (27.1)。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 写 $G^{-1}=M+i\omega\Gamma$、$(G^*)^{-1}=M-i\omega\Gamma$，其中 $M=K-\omega^2I$ 对称实。逆矩阵差为
$$
 G-G^*=G[(G^*)^{-1}-G^{-1}]G^*=-2i\omega G\Gamma G^* .
$$
左右乘 $W^\top,W$，并用 $\Gamma=WW^\top$，得 $H-H^*=-2i\omega HH^*$。展开 $S S^*=(I-2i\omega H)(I+2i\omega H^*)$ 后，线性差项和二次项相消，得单位矩阵。$S_{12}=-2i\omega\sqrt{\gamma_L\gamma_R}\,G_{1n}$，取其平方模就给 $\mathcal T$；幺正矩阵的每一行有单位平方范数。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 利用实正交变换，两个噪声增量是
$$
 dZ_\pm=\sqrt{\gamma T_L}\,dB_L\ \pm\sqrt{\gamma T_R}\,dB_R .
$$
两个自变差率均为 $\gamma(T_L+T_R)=2\gamma\bar T$，交叉变差率为 $\gamma(T_L-T_R)=\gamma\Delta$。摩擦同为 $\gamma$，而每个模态的边际都只受到自变差率为 $2\gamma\bar T$ 的噪声。这正是温度 $\bar T$ 的单模热浴，代入单模平衡或直接求二阶矩，都得 $\mathbb E p_\pm^2=\bar T$。但当 $\Delta\ne0$，两模态不因边际相同而独立。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 当 $\gamma$ 很小，分母的主项是 $2\kappa^2$，故 $J\sim\gamma\Delta/2$；当 $\gamma$ 很大，分母主项为 $2a\gamma^2$，故 $J\sim \kappa^2\Delta/(2a\gamma)$（温差非零）。由 $\kappa^2+a\gamma^2\ge2\kappa\gamma\sqrt a$，
$$
 |J|\le\frac{\kappa|\Delta|}{4\sqrt a}.
$$
当且仅当 $a\gamma^2=\kappa^2$ 时满足算术几何平均等号；取 $\gamma>0$ 恰为 $\kappa/\sqrt a$。如果 $\Delta=0$，所有 $\gamma$ 都给零热流，不能宣称唯一最佳。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** $G_{1n}$ 等于 $G^{-1}$ 的第 $n,1$ 余子式除以行列式。删去第 $n$ 行、第 $1$ 列之后，剩下行 $1,\ldots,n-1$、列 $2,\ldots,n$；三对角性使它成为下三角矩阵，其对角为 $-\kappa_1,\ldots,-\kappa_{n-1}$。因此余子式是 $(-1)^{n+1}(-1)^{n-1}\prod_j\kappa_j=\prod_j\kappa_j$。每根弹簧均有 $\kappa_j>0$，实频率上的原矩阵也可逆，故 $G_{1n}\ne0$。正频率处 $\omega^2$ 与两浴摩擦系数都正，传输量严格为正。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1　解。** $2c|\sin(\theta/2)|\le\Omega$ 等价于 $|\theta|\le2\arcsin(\Omega/(2c))$，故
$$
 F_0(\Omega)=\frac2\pi\arcsin\frac{\Omega}{2c},\qquad
 g_0(\Omega)=\frac1{\pi c}\left(1-\frac{\Omega^2}{4c^2}\right)^{-1/2}
 =\frac1{\pi c}\left(1+\frac{\Omega^2}{8c^2}+O(\Omega^4)\right).
$$
它与一般公式中 $v_1=2$、$A_1=1/(\pi c)$ 和 $\sum_jc_j^{-2}/(8d)=1/(8c^2)$ 一致。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2　解。** 代入 $v_2=\pi$、$c_\Pi=c^2$、$\sum_jc_j^{-2}=2/c^2$ 得
$$
 F_0(\Omega)=\frac{\Omega^2}{4\pi c^2}
       \left(1+\frac{\Omega^2}{16c^2}+O(\Omega^4)\right),\qquad
 g_0(\Omega)=\frac{\Omega}{2\pi c^2}
       \left(1+\frac{\Omega^2}{8c^2}+O(\Omega^4)\right).
$$
二维时首项是累积量的 $\Omega^2$，下一项是 $\Omega^4$，求导时系数分别乘二与四，因此下一项相对首项的权重变成两倍。等价地，球面和球体上坐标平方的平均不同。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3　解。** 两组都有 $c_\Pi=c^2$，故 $g_0$ 的领先系数相同。第一组 $\sum c_j^{-2}=2/c^2$，第二组则是 $1/(4c^2)+4/c^2=17/(4c^2)$，代 $B_2=\sum c_j^{-2}/16$ 得修正之比为 $17/8$。这里比较的是这模型保留的下一阶，并未完全辨识任意方向依赖的色散曲面。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4　解。** 用 $\sqrt{(\Delta+E)^2-\Delta^2}\sim\sqrt{2\Delta E}$，先得 $g_\Delta\sim A_d\Delta(2\Delta E)^{(d-2)/2}$。各维展开为
$$
 \begin{array}{c|c}
 d & g_\Delta(\Delta+E)\text{ 的主项}\\ \hline
 1 & \sqrt{\Delta/2}\,E^{-1/2}/(\pi c_1)\\
 2 & \Delta/(2\pi c_1c_2)\\
 3 & \Delta\sqrt{2\Delta}\,E^{1/2}/(2\pi^2 c_\Pi)
 \end{array}
$$
故分别发散、趋向有限正数、趋零。三者的累计体积仍都从带底连续上升。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5　解。** 单轴最低正的 $|\sin(\theta_j/2)|$ 为 $\sin(\pi/N)$，在相位 $\theta_j=\pm2\pi/N$ 取到。整格的平方频率是非负各轴贡献之和，因此最小正值只在一个最软轴上激发该相位、其他各轴都为零时取得。若有 $m$ 个轴满足 $c_j=\min_i c_i$，则最低正频率为 $2(\min_i c_i)\sin(\pi/N)$，重数为 $2m$（$N\ge3$ 保证两符号不同）。它随 $N$ 放大趋零；无限体积则有从任意小正频率起的连续累积量 $F_0(\Omega)\sim (A_d/d)\Omega^d$。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1　解。** $A_1=1/(\pi c)$、$B_1=1/(8c^2)$，配上 $\Gamma(3)=2$、$\Gamma(5)=24$，可把 (29.3) 改写为
$$
 \frac{C_0(T)}{k_B}=\frac{\pi}{3c}\,b^{-1}
        +\frac{\pi^3}{30c^3}\,b^{-3}+O(b^{-5}).
$$
若直接用温度，$b^{-1}=k_B T/\hbar$，所以是线性项与三次修正。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2　解。** 单标量支有 $A_3=1/(2\pi^2c^3)$，$\Gamma(5)\zeta(4)=4\pi^4/15$，故主项是
$$
 \frac{2\pi^2}{15c^3}\,b^{-3}.
$$
三条完全相同的独立支给三倍，即 $2\pi^2b^{-3}/(5c^3)$。真实晶体的纵、横偏振来自弹性张量的不同本征值，可能有不同方向依赖的速度；独立分支相加不等同于假设它们同速。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3　解。** $d=2$ 时 $(2\pi\Delta)^{d/2}=2\pi\Delta$，所以
$$
 \frac{C_\Delta(T)}{k_B}
 \sim \frac{\Delta^3}{2\pi c_1c_2}\,b\, e^{-b\Delta}.
$$
取负对数除以 $b$ 后，常系数贡献为 $O(b^{-1})$，而幂次贡献为 $O((\log b)/b)$，两者都消失，极限为 $\Delta$。不需要事先知道弹簧速度值才能从这个理想极限读出能隙（但这些速度影响有限温度下的前因子和误差）。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4　解。** 固定 $T>0$ 先令 $N\to\infty$ 时，按 (29.2) 对非零格点作 Riemann 和，少一个零频模的权重趋零。再令 $T\downarrow0$，比值趋于 $A_d\Gamma(d+2)\zeta(d+1)>0$。反之固定 $N$ 先降温，正频率都有固定下界 $2\min_jc_j\sin(\pi/N)>0$，所以每个模式的热核指数小，除以 $b^{-d}$ 后仍趋零。之后令 $N\to\infty$，结果仍为零。原因是最低正频率并不随 $N$ 一致远离零。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5　解。** 先将 Brillouin 盒上的积分换成 (28.3) 的 $p$ 坐标。在固定小球 $|p|<\delta$ 内改用 $y=bp$，使 $b\omega_{\nu/b}=\sqrt{\nu^2+|y|^2}$，并得到 $dp=b^{-d}dy$。除了 $c_\Pi^{-1}$ 外的 Jacobian 因子趋一，且在小球内一致有界。由于 $h$ 在零处连续，在无穷处有指数衰减，$h(\sqrt{\nu^2+|y|^2})$ 可由固定可积函数支配；于是可在扩张的小球上用支配收敛。余下区域的频率仍至少为 $\delta$，贡献乘 $b^d$ 后趋零。式中 $\nu=0$ 用球坐标化为 $A_d\int_0^\infty r^{d-1}h(r)dr$，正是 (29.3) 的首项常数；固定正的 $\Delta$ 则对应尺度 $b\Delta\to\infty$，并非这里的固定有限 $\nu$，故要用 (29.4) 而不是 Debye 幂律。

</div>
<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1　解。** 对 $0<\omega<a k_*^s$，$k=(\omega/a)^{1/s}$，每单位长度的右行态密度为 $g_+(\omega)=(2\pi s)^{-1}a^{-1/s}\omega^{1/s-1}$。而群速度 $v_g=as k^{s-1}=s a^{1/s}\omega^{1-1/s}$，所以 $v_g g_+=1/(2\pi)$。$s>1$ 时分开看的密度在零处发散、速度在那里为零，但它们的乘积从正频内趋于上述常数。孤立零点没有额外传播方向或独立能流；频率积分可先离开零做，再取下限趋零，其中 $\hbar\omega n_B$ 有界。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2　解。** 单库的正向贡献为 $(k_B^2 T^2/(2\pi\hbar))\int_0^\infty x/(e^x-1)\,dx$。用正级数求积分 $\sum_{j\ge1}j^{-2}=\pi^2/6$。因此 $J=\pi k_B^2(T_{\rm L}^2-T_{\rm R}^2)/(12\hbar)$。对称温差下两平方之差正好是 $2T\Delta T$，所以 $\kappa=\pi k_B^2 T/(6\hbar)=\kappa_Q$，且这里的有限温差关系在对称参数化下也是精确线性的。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3　解。** 缺额为 $(3/\pi^2)\int_b^\infty W(x)dx\ge0$。在 $x\ge b$ 上 $W(x)=x^2 e^{-x}[1+O(e^{-x})]$，且 $\int_b^\infty x^2e^{-x}dx=e^{-b}(b^2+2b+2)$。误差由 $\int_b^\infty x^2e^{-2x}dx=O(e^{-2b}(b^2+1))$ 控制。因此 $1-\kappa/\kappa_Q=(3/\pi^2)e^{-b}(b^2+2b+2)+O(e^{-2b}(b^2+1))$。此误差不同于透射自身在低频有二次曲率的情况，后者要另算幂律。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4　解。** 记 $b=\Omega/\omega_T$，把 $W(x)$ 写成 $\sum_{j\ge1}jx^2e^{-jx}$ 后在 $[b,\infty)$ 逐项积分，得 $\sum_{j\ge1}e^{-jb}(b^2+2b/j+2/j^2)$。当 $b\to\infty$，$j=1$ 的项给 $(b^2+2b+2)e^{-b}$，余项为 $O((b^2+1)e^{-2b})$。乘回 $k_B\omega_T/(2\pi)$，首项为 $k_B\Omega^2\omega_T^{-1} e^{-\Omega/\omega_T}/(2\pi)$，符合 $A=1$、$r=0$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5　解。** 总热导与单通道量子之比趋于 $2$，但首支只有趋一，可能在低频就损失 $a\sqrt{\omega}$，从而有比 $\omega_T$ 更大的修正，也可能损失 $a\omega$ 并额外改变系数。一个充分条件是 $\mathcal T_1(\omega)=1+o(\omega)$。此时首支的一阶系数为零，第三支因正频起点贡献被指数尾控制。第二支系数为 $-(3b/\pi^2)\Gamma(4)\zeta(3)=-18b\zeta(3)/\pi^2$，三支求和得 $2-18b\zeta(3)\omega_T/\pi^2+o(\omega_T)$。例子中可在远处截断或截到 $[0,1]$，对低频结论无影响。

</div>

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1　解。** 把左入射解的 $n$ 改成 $-n$，局部质量和弹簧配置不变，故右入射的透射振幅仍是 $t_{\rm tr}$，反射仍是 $r$。按「出左、出右」写矩阵，输入顺序为「从左、从右」，得到 $\begin{pmatrix}r&t_{\rm tr}\\ t_{\rm tr}&r\end{pmatrix}$。对角范数 $|r|^2+|t_{\rm tr}|^2=1$，而 $r\bar t_{\rm tr}=iBD/(B^2+D^2)$ 是纯虚，所以非对角内积 $r\bar t_{\rm tr}+t_{\rm tr}\bar r=0$。两列正交且单位长，矩阵酉。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2　解。** 开带内 $B>0$，$\mathcal T=1$ 当且仅当 $D=0$。$K_0>0$ 时这要求 $M>m$ 且 $0<K_0/(M-m)<\omega_D^2$，频率 $\omega=\sqrt{K_0/(M-m)}$。若取等号 $K_0=(M-m)\omega_D^2$，带内 $D=-(M-m)\omega_D^2(1-u^2)$。此时 $D^2/B^2$ 是常数乘 $(1-u^2)/u^2$，从下方趋零，故 $\mathcal T\to1$。带端通量基数为零，不能把开带公式写成在那个频率直接有一个单位传输模式。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3　解。** 将 (31.2) 的第一式展开后，四阶项是 $\Delta^2(\Delta^2-1)u^4$，误差 $O(u^6)$。由 (30.4)，归一化热核的四阶矩为 $(3/\pi^2)\Gamma(7)\zeta(6)=16\pi^4/7$；因此在原有二阶修正之后加 $\frac{16\pi^4}{7}\Delta^2(\Delta^2-1)(\omega_T/\omega_D)^4+O(\omega_T^6)$。正质量条件排除 $\Delta=-1$。零系数只在 $M/m=1$ 或 $2$；后者仍有二阶损失，且并非全通。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4　解。** 对固定 $x>0$，缺额透射因子为 $\eta^2/(x^2+\eta^2)=\eta^2/x^2+O(\eta^4/x^4)$。若直接积分首项，$W(x)/x^2$ 在零附近不可积，说明固定 $x$ 的展开不足以支配积分。在 $0\le x\le\eta$ 上该因子至少 $1/2$，对足够小的 $\eta$ 又有 $W(x)\ge1/2$，所以这段贡献至少为 $(3/(4\pi^2))\eta$。真正的整体系数要把 $x/\eta$ 固定再积分，所得为 $3/(2\pi)$，见 (31.5)。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5　解。** $p>1$ 时 $\eta_T=K_0(T)/(2\sqrt{Km}\omega_T)\to0$，定理 31.3 给 $1$；$p=1$ 给 $F(c/(2\sqrt{Km}))\in(0,1)$。若 $0<p<1$，则 $\eta_T\to\infty$。对每个固定 $x>0$，此时 $D/K_0(T)\to-1$、$B/(2\sqrt{Km}\omega_T)\to x$，故 $\eta_T^2\mathcal T(\omega_T x)\to x^2$。若 $M=m$，全带有 $\eta_T^2\mathcal T\le x^2$。若 $M\ne m$，在 $x\le [K_0(T)/(2|M-m|)]^{1/2}/\omega_T$ 内 $|D|\ge K_0(T)/2$，故 $\eta_T^2\mathcal T\le4x^2$；超过该界只用 $\eta_T^2\mathcal T\le\eta_T^2$，但界点按 $\omega_T^{p/2-1}$ 趋无穷，热核指数尾将其乘任何固定的温度负幂都压到零。于是 $\eta_T^2\kappa/\kappa_Q\to 4\pi^2/5$，亦即 $\kappa/\kappa_Q\sim (16\pi^2Km/(5c^2))\omega_T^{2-2p}$。恢复 $\kappa_Q\propto T$ 后，实际热导的温度幂为 $3-2p$。

</div>

## 第32章　晶格的振动矩阵为何还会计数所有生成树

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

每棵树从三边中删去一条，总权重 $uv+uw+vw$。设 $u$ 连顶点 1、2，$v$ 连顶点 2、3，$w$ 连顶点 3、1；删去顶点 3 后的主子矩阵为
$\left(\begin{smallmatrix}u+w&-u\\-u&u+v\end{smallmatrix}\right)$，
其行列式为 $(u+w)(u+v)-u^2=uv+uw+vw$，相合。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

环中每棵树恰好删去一条边。故
$$
 \tau(G,w)=\sum_{j=1}^N\prod_{i\ne j}w_i
           =\left(\prod_{i=1}^Nw_i\right)\sum_{j=1}^N w_j^{-1}.
$$
等权 $w_j=a$ 时为 $a^N\cdot N/a=Na^{N-1}$，与例题 32.2 相同。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$2(1-\cos(2\pi j/3))$ 的值是 $0,3,3$。二维谱里，恰一个指标非零的模态有四个，特征值 $3$；两个指标均非零的模态有四个，特征值 $6$。去掉唯一零模，由 (32.5)，$\tau_3=3^4 6^4/9=11664$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

每棵树有 $N^2-1$ 条边，因此所有边权乘 $\gamma$ 就使每棵树权重乘 $\gamma^{N^2-1}$，总和也如此。取对数除以 $N^2$，再由定理 32.3 取极限，得 $h(\gamma a,\gamma b)=\log\gamma+h(a,b)$。也可在积分中用 $p_{\gamma a,\gamma b}=\gamma p_{a,b}$ 核对。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

移位谱值全部正，角域被积函数 $\log(p(x,y)+\epsilon)$ 连续，故通常 Riemann 和给
$$
 \lim_{N\to\infty}N^{-2}\log\det(L+\epsilon I)
 =\frac1{(2\pi)^2}\int\log(p+\epsilon)\,dx\,dy.
$$
当 $0<\epsilon\le1$ 时，在原点外有 $\log p\le\log(p+\epsilon)\le\log(p+1)$，下界绝对值可积由 (32.7) 的证明，上界有界。对几乎处处的逐点极限使用支配收敛，即趋于 $h(a,b)$。固定 $\epsilon$ 的保留零模因子贡献 $\log\epsilon/N^2$，在先取尺寸极限时消失。

</div>

## 第33章　二维晶格生成树的对数权重为什么出现 Catalan 常数

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

取 $a=b=\gamma>0$，$t=1$，(33.3) 给 $h(\gamma,\gamma)=\log\gamma+4\mathcal G/\pi$。而第32.4题的缩放关系给 $h(\gamma,\gamma)=\log\gamma+h(1,1)$，两者完全一致。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$j=0,k\ne0$ 有两个参数 $0$，$j\ne0,k=0$ 有两个参数 $1$，两者均非零时四个参数为 $1/2$。故
$M_3\overset{d}=2+\mathrm{Bin}(4,1/2)$，$\mathbb P(M_3=2+q)=\binom4q/16$（$q=0,\ldots,4$）。均值 $2+4/2=4$，方差 $4/4=1$。这也满足每棵树总边数为 $8$ 及等权交换对称性。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$t=\sqrt3$，$\arctan\sqrt3=\pi/3$，故水平边比例极限是 $2/3$，归一化方差极限是 $\sqrt3/(4\pi)$。交换 $a,b$ 使 $t$ 变为 $1/t$，利用 $\arctan t+\arctan(1/t)=\pi/2$ 得水平比例改为 $1/3$（互补）；$t/(1+t^2)$ 在取倒数时不变，故归一化方差不变。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

令 $\theta=\log a$。有限树和式 $\tau_N=\sum_T e^{\theta M_N(T)}b^{N^2-1-M_N(T)}$ 的一阶导数加权因子为 $M_N$，二阶为 $M_N^2$，寄生在对数导数中的归一化项给 $-(\mathbb E M_N)^2$。故两阶对数导数依次为期望和方差。另一方面 (32.5) 的每一项 $\log(aA_j+bB_k)$ 依次对 $\theta$ 求导，得到 $aA_j/(aA_j+bB_k)$ 和 $aA_jbB_k/(aA_j+bB_k)^2$，恰为 (33.6) 的 $p_{jk}$ 与 $p_{jk}(1-p_{jk})$，完全一致。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

等权时期望精确为 $(N^2-1)/2$，而 (33.7) 给方差为 $O(N^2)$。由 Chebyshev 不等式，
$\mathbb P(|M_N/(N^2-1)-1/2|>\varepsilon)\le\operatorname{Var}M_N/((N^2-1)^2\varepsilon^2)\to0$。
进一步，
$$
 N\left(\frac{M_N}{N^2-1}-\frac12\right)
 =\frac{N^2}{N^2-1}\frac{M_N-\mathbb EM_N}{N}
 \Longrightarrow \mathcal N(0,1/(2\pi)),
$$
由 (33.8)（$t=1$）及 Slutsky 定理即得。

</div>

## 第34章　格点 Laplace 的质量项怎样把生成树问题变成有根森林的统计

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

单位权三点路径的生成树恰是两条边全选，只有一个分量，三种根选择，权总 $3t$。选恰一条边有两种边选择，每种分量大小为二与一、根选择数二，权总 $4t^2$。空边集每点独立为根，权 $t^3$。故配分为 $t^3+4t^2+3t=t(t+1)(t+3)$。该路径 Laplace 的特征值为 $0,1,3$（例如由常向量、$(1,0,-1)$、$(1,-2,1)$ 三特征向量核对），谱的行列式即同一式。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

由 (34.4)，$p_0=1$，所有其他 $p_j=t/(t+\lambda_j)\to0$。所以根数一的概率为 $\prod_{j\ge1}(1-p_j)\to1$（有限乘积）。给定根数一，森林是一棵生成树；对每棵无根树，全部根选择的权为 $nt\prod_{e\in F}w_e$。约去相同因子 $nt$，故无根生成树的条件概率为其边权乘积除以所有树边权乘积之和 $\tau(G)$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

对每个谱项 $t/(t+\lambda)$ 求导为 $\lambda/(t+\lambda)^2$，乘 $t$，求和恰为 (34.5) 的方差。若 $n\ge2$ 且图连通，至少有一个正特征值，故该方差及导数严格正，平均根数严格增加。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$\mathbb P(I_y=1\mid I_x=1)-\mathbb P(I_y=1)=\operatorname{Cov}(I_x,I_y)/\mathbb P(I_x=1)$。由 (34.7) 分子等于 $-t_xt_y(A^{-1})_{xy}^2\le0$，分母正，故结论成立。等号当且仅当 $(A^{-1})_{xy}=0$（因 $t_x,t_y>0$）。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

两点的根边际概率均为 $(wt+t^2)/(2wt+t^2)=(w+t)/(2w+t)$，联合为根概率 $t^2/(2wt+t^2)=t/(2w+t)$。协方差 $t/(t+2w)-(t+w)^2/(t+2w)^2=-w^2/(t+2w)^2$。各指标方差为 $w(t+w)/(t+2w)^2$，故根数方差为 $2w(t+w)/(t+2w)^2-2w^2/(t+2w)^2=2wt/(t+2w)^2$。由谱特征值 $0,2w$ 代 (34.5)，恰得同式。

</div>

## 第35章　周期格点的有根森林中，小质量参数使根越来越少，其速度为何依赖空间维数

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

由 $\Lambda(\theta)=4\sin^2(\theta/2)$，利用偶性及 $u=\tan(\theta/2)$，积分变为 $(2t/\pi)\int_0^\infty[t+(t+4)u^2]^{-1}du$，再缩放 $u=\sqrt{t/(t+4)}\,v$，结果是 $\sqrt{t/(t+4)}$。$t\downarrow0$ 时领先项 $\sqrt t/2$，与 (35.5) 相同。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

$t/(t+\Lambda)>0$，除零点外又严格小于一，且积分用概率归一测度，故 $0<\rho_d<1$。方差被积函数为 $p(1-p)$，其中 $p=t/(t+\Lambda)$；它非负不超过 $1/4$ 且几乎处处严格正，所以 $0<\sigma_d^2\le1/4$。由 (35.4)，$\rho_d'=\sigma_d^2/t>0$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

二维球内归一化积分为 $\frac{2\pi}{(2\pi)^2}\int_0^\epsilon tr/(t+r^2)\,dr$。原函数是 $\frac t2\log(t+r^2)$，故结果 $t/(4\pi)\log[(t+\epsilon^2)/t]$。因 $\epsilon>0$ 固定，$\log(t+\epsilon^2)$ 有界，主项是 $(t/(4\pi))\log(1/t)$，系数为 $1/(4\pi)$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

由 (35.5)，一维比值 $\sigma_1^2/\rho_1=2/(t+4)$，小 $t$ 极限 $1/2$。二维由 (35.6)、(35.9) 共有领先项 $t\log(1/t)/(4\pi)$，比值趋一。$d\ge3$ 由 (35.7)、(35.9) 共有严格正的 $tg_d$，比值亦趋一。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

固定有限周期格点的 Laplace 仅零波数本征值为零。由 (35.2)，该项恒为一，其他有限个正本征值的 $t/(t+\lambda_k)$ 均趋零。因此密度趋 $1/N^d$。若先让 $N\to\infty$，零本征值单点的归一贡献趋零，谱求和改为含任意靠近零的频率的积分；一维积分在小 $t$ 下为 $\sqrt t/2$。两个结果分别描述有限盒最低根对应的贡献与大盒连续低频结构，不能将固定 $N$ 的结果直接视为联合极限的统一公式。

</div>


## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

由 (36.4)，依次得
$$
 A_{5,1}=25,\quad A_{5,2}=50,\quad
 A_{5,3}=35,\quad A_{5,4}=10,\quad A_{5,5}=1.
$$
故 $Z_5(t)=25t+50t^2+35t^3+10t^4+t^5$。根 $\{0,2\}$ 的两个方向间距为 $2,3$，可各选一条切断边，共 $2\cdot3=6$ 个森林，概率为 $6t^2/Z_5(t)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

两段间距为 $(d,6-d)$，$1\le d\le5$，权重为 $d(6-d)$，总和 $5+8+9+8+5=35$。故概率依次为 $(5,8,9,8,5)/35$，对称性给均值 $3$。方差是
$$
 \frac{5\cdot4+8\cdot1+9\cdot0+8\cdot1+5\cdot4}{35}
 =\frac85.
$$
用 (36.6) 中 $M=4,k=2$ 亦得 $4\cdot1\cdot8/(4\cdot5)=8/5$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

给定根集合时，每个合法森林由各弧的一条切断边唯一确定，且其权重均为 $t^k$。因而每种切断位置数组的条件概率为 $1/\prod_j d_j$，即每段内逐边均匀，互相独立。切断总数是 $k$，在每段恰一条；根指标取值仅为 $0,1$，描述某顶点而非某边是否被选。即使 $k=1$ 且指定根为零，切断边仍在整个环的 $N$ 条边中均匀，不能与根位置等同。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$A_{N,1}=N^2$，$A_{N,2}=\frac N2\binom{N+1}{3}=N^2(N^2-1)/12$。于是
$$
 \mathbb P(K=2)=\frac{(N^2-1)t}{12}+O(t^2),
$$
而 $Z_N(t)=N^2 t[1+(N^2-1)t/12+O(t^2)]$，代入 $t(\log Z_N)'$ 得 $\mathbb E K=1+(N^2-1)t/12+O(t^2)$。固定 $N$ 的极限为 $(N^2-1)/12$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

利用 $t\,d/dt=\tanh(\theta/2)\,d/d\theta$，
$$
 \operatorname{Var}(K)=
 \frac N2\tanh(\theta/2)\operatorname{sech}^2(\theta/2)
                         \coth(N\theta/2)
 -\frac{N^2}{2}\tanh^2(\theta/2)\operatorname{csch}^2(N\theta/2).
$$
当 $\theta\to\infty$ 时 $\tanh$ 和 $\coth$ 趋一，两个平方衰减因子均趋零，所以方差趋零。这也符合大质量下全体顶点皆为根的概率趋一。

</div>

## 第三十七章习题解答

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$\cosh\alpha-1=\alpha^2/2+O(\alpha^4)$，分子为 $\alpha^4/24$，故 $\mathbb P(K_\alpha=2)=\alpha^2/12+O(\alpha^4)$。固定 $N$ 时的首项为 $(N^2-1)t/12$；若在该系数中取 $t=\alpha^2/N^2$ 并令 $N\to\infty$，便趋于 $\alpha^2/12$。这一系数相接本身不保证有限 $N$ 展开中余项对 $N$ 一致，完整缩放极限仍应由本章的精确公式证明。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

Dirichlet$(2,2,2)$ 的任一边际为 Beta$(2,4)$：也可直接对 (37.4) 积分第二坐标 $p_2\in(0,1-p)$，得到 $120 p\int_0^{1-p}p_2(1-p-p_2)dp_2=20p(1-p)^3$。均值为 $2/6=1/3$，方差为 $2\cdot4/(6^2\cdot7)=2/63$。总和确定且交换对称，任意两个不同坐标的协方差是 $-(2/63)/2=-1/63$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

令 $A=\alpha/2$。由二阶行列式，
$$
 \rho_2(x,y)=
 \frac{\alpha^2}{4\sinh^2 A}
 [\cosh^2 A-\cosh^2(A-\alpha h)] .
$$
括号关于 $h$ 在零处为零，导数为 $2\alpha\cosh A\sinh A$，故 $\rho_2(x,y)=\frac{\alpha^3}2\coth A\,h+O(h^2)$。线性消失反映这里的 Green 核在对角线附近虽连续但一般不可微，不必是二次消失。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

用圆周对称性把积分变为 $2\int_0^{1/2}$，令 $v=\alpha(1/2-y)$，积分为
$$
 \int Q_\alpha(0,y)dy
 =\frac1{\sinh A}\int_0^A\cosh v\,dv=1.
$$
平方积分则为
$$
 \int |Q_\alpha(0,y)|^2dy
 =\frac{\alpha}{2\sinh^2 A}\int_0^A\cosh^2v\,dv
 =\frac{\alpha}{2\sinh^2 A}\left(\frac A2+\frac{\sinh(2A)}4\right)
 =\frac{\alpha^2}8\operatorname{csch}^2 A+\frac\alpha4\coth A.
$$
由一阶密度，$\mathbb E K_\alpha=\alpha\coth A/2$；二阶密度积分给 $\mathbb E[K_\alpha(K_\alpha-1)]=(\mathbb EK_\alpha)^2-\int |Q_\alpha(0,y)|^2dy$。故方差为均值减该平方积分，恰等于 (37.2)。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

此时 $\theta_N=2\operatorname{arsinh}(\sqrt{t_N}/2)\sim\sqrt{t_N}$，所以 $N\theta_N\to0$。利用 (36.8) 与单根系数，
$$
 \mathbb P(K_N=1)=\frac{N^2t_N}{2(\cosh(N\theta_N)-1)}
 \longrightarrow1.
$$
给定只有一根，因循环平移不变性根在 $N$ 个顶点均匀，网格均匀测度弱收敛到圆周长度测度。对任意有界连续测度泛函，事件 $K_N\ne1$ 的贡献趋零，因此根过程收敛到一个均匀随机点。式 (37.1) 在 $\alpha=0$ 是 $0/0$，须取概率律的连续延拓即 $K=1$，而不是直接代入。

</div>


## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$L=c\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，非零特征值 $2c$。$e_1-e_2$ 是该特征空间中的范数平方为二的向量，故 $R(1,2)=2/(2c)=1/c$。唯一无序点对给 Kirchhoff 指数 $1/c$，则 $n\operatorname{tr}L^\dagger=2/(2c)=1/c$。独立均匀两点不同的概率为 $1/2$，平均电阻 $1/(2c)$。Foster 和 $cR=1=n-1$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

由 (38.8)，三个电阻分别是 $5/6,4/3,3/2$。Kirchhoff 指数 $6(36-1)/12=35/2$。逆迹 $(36-1)/12=35/12$，归一后为 $35/72$。两点均匀独立的平均电阻是其两倍 $35/36$，不是只取相邻点的 $5/6$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

$k=1,2,3$ 分别给 $4\sin^2(\pi/4)=2$、$4$、$2$。倒数之和 $1/2+1/4+1/2=5/4$，与 $(4^2-1)/12=15/12=5/4$ 相等。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$L$ 在常数正交补上作用为乘 $n$，故 $L^\dagger=n^{-1}(I-P_0)$。不同点的 $e_x-e_y$ 在该补空间内且范数平方二，所以 $R(x,y)=2/n$。无序点对数 $n(n-1)/2$，其电阻和为 $n-1$。完全图每个点对同时是单位权边，因此加权边电阻和亦为 $n-1$，吻合 Foster 恒等式。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

两个非零特征值均为三，所以消零模逆迹 $2/(3+\mu)$，零质量逆迹 $2/3$。差为
$$
 \frac23-\frac2{3+\mu}=\frac{2\mu}{3(3+\mu)}\le\frac{2\mu}{9}
   =\mu\sum_{j=2}^3\lambda_j^{-2}.
$$
当 $\mu\downarrow0$ 时差趋零，从下侧接近零质量逆迹。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$N=4$ 时，各单坐标的贡献在 $k_j=0,1,2,3$ 依次为 $0,2,4,2$。所以三个所求频率的特征值分别为 $2+0=2$、$4+2=6$、$4+4=8$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$N=3$ 时单坐标非零频率 $1,2$ 都贡献三。恰一个坐标非零有四个模式，特征值三；两个坐标都非零也有四个模式，特征值六。于是 $G_2(3)=\tfrac19(4/3+4/6)=2/9$，独立点对平均电阻为 $4/9$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

由 (39.3)，$G_1(N)=N/12-1/(12N)$，所以差 $G_1(2N)-G_1(N)=N/12+1/(24N)$。二维主项 (39.8) 只给 $G_2(2N)-G_2(N)=(\log2)/(2\pi)+O(1)$；因为两个有界修正项的差未知，不能直接断言该差趋零，也不能单凭这一式证明所提极限。若另证 $G_2(N)-(2\pi)^{-1}\log N$ 有极限，则可以推出该倍增极限。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$d=4$ 时每个整数环带点数 $O(m^3)$，乘以每个倒平方上界 $m^{-2}$ 后壳层贡献 $O(m)$。故半径 $R\ge1$ 的逆平方和至多常数乘 $R^2$。由 (39.4)，归一化逆谱和至多 $C N^{2-4}(\delta N)^2=C\delta^2$（若 $\delta N<1$ 则没有非零整点，和为零）。常数只依赖维数，故此估计对各 $N$ 一致。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

节点数 $n=4^3=64$，边数 $3n=192$；格的平移和坐标交换等对称使所有边等价。由 (38.7)，相邻点电阻为 $(64-1)/192=21/64$。与 $1/3$ 的差 $1/3-21/64=1/192$。这一计算仅需连通性、边数和边传递性，不需逐一计数特征值。

</div>


## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

顶点数为 $4^2=16$，边数为 $2\cdot16=32$，所有边由平移和坐标对称可互相映射。由 Foster 恒等式，边电阻和为 $16-1=15$，每边为 $15/32$。二维无限周期的相邻距离为 $1/2$，与 $N\to\infty$ 后 $(1-N^{-2})/2$ 的极限一致。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

$|z|^2=5$，故由 (40.5) 被积函数处处非负且（原点可任选定义）
$$
 \frac{2[1-\cos(\theta\cdot z)]}{\lambda(\theta)}
       \le5\pi^2/4.
$$
在小频率中，沿 $\theta=\varepsilon v$、$|v|=1$，Taylor 公式给分子为 $\varepsilon^2(v\cdot z)^2+O(\varepsilon^4)$，分母为 $\varepsilon^2+O(\varepsilon^4)$，比值趋 $(v\cdot z)^2$。例如沿第一坐标方向极限一、沿第二坐标方向极限四，故原点不存在统一方向无关的极限。但有限有界性已经足够用于定理40.2的 Riemann 和论证。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

对有限环面上的任何函数 $g$，每个平移项求和与原函数和相同，所以 $\sum_zL_Ng(z)=0$。在 (40.8) 的右侧，求和给 $-2+N^d(2N^{-d})=0$。若省掉均匀项，右侧总和为 $-2$，与左侧恒为零矛盾，故有限图的常数方向必须以此项平衡。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

非零格点处 $\mathcal LR_d(z)=0$，即
$$
  R_d(z)=\frac1{2d}\sum_{j=1}^d
             [R_d(z+\mathbf e_j)+R_d(z-\mathbf e_j)] .
$$
取 $z=(1,0)$、$d=2$，有 $R_2(z)=1/2$，左邻点 $(0,0)$ 的值零，上下邻点 $(1,\pm1)$ 的值相同。于是 $4(1/2)=R_2((2,0))+0+2R_2((1,1))$，所求和为二。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

由 (40.10)，$R_3((3,-2,1))\le(3+2+1)/3=2$。反三角不等式给
$$
 |R_3((3,-2,1))-R_3((2,-2,1))|
       \le R_3((1,0,0))=1/3.
$$
最后一步为三维格上单位步的精确距离。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

由 (41.1)，无限周期距离 $R_1(-7)=|-7|=7$。长度二十的环面值为 $7(20-7)/20=91/20$，比极限小 $49/20$；一般固定点差 $k$ 下，差恰为 $k^2/N$，随 $N$ 增大趋零。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

由 $0\le1-\cos(t\cos\alpha)\le t^2\cos^2\alpha/2$，角度平均得到
$$
 0\le1-J(t)\le(t^2/2)(1/2)=t^2/4.
$$
故 $\int_0^1(1-J(t))dt/t\le\int_0^1t/4\,dt=1/8$。这给低频积分的一个无特殊函数的有限上界。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

使用绝对值积分界，
$$
 \left|\int_M^\infty J(t)\frac{dt}{t}\right|
 \le C\int_M^\infty t^{-3/2}dt=\frac{2C}{\sqrt M}.
$$
所以 $\int_1^{ar}J(t)dt/t$ 当 $r\to\infty$ 不但有界而且收敛。来自常数一的积分 $\int_1^{ar}dt/t=\log(ar)$ 才产生对数发散项，角振荡平均不会改变它的系数。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

$\|(n,n)\|_2=\sqrt2 n$，故 $\log\|(n,n)\|=\log n+\tfrac12\log2$。式 (41.7) 给
$R_2(z_n)/\log n=1/\pi+O(1/\log n)\to1/\pi$。
而 $A_2=R_2/2$，其比值极限为 $1/(2\pi)$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

由于 $\vartheta$ 是归一化测度，且 $\lambda>0$ 几乎处处，Cauchy–Schwarz 给
$$
 1=\left(\int\sqrt\lambda\,\frac1{\sqrt\lambda}\,d\vartheta\right)^2
 \le \left(\int\lambda\,d\vartheta\right)
        \left(\int\frac1\lambda\,d\vartheta\right)
 =2d\,G_d^\infty.
$$
所以 $2G_d^\infty\ge1/d$。而单位格点距离为 $R_d(\mathbf e_1)=1/d$，即大距离平台不小于这一局部距离。实际上 $\lambda$ 非常数，Cauchy–Schwarz 严格，平台严格大于单位距离。这里使用逆谱可积性，故只在 $d\ge3$ 使用有限常数 $G_d^\infty$ 的定义。

</div>


## 第四十二章习题解答

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

利用 $\cos(\alpha+\beta)+\cos(\alpha-\beta)=2\cos\alpha\cos\beta$，对 $x\pm e_1$ 与 $x\pm e_2$ 两对邻点分别求和，得到 $2\cos(k\cdot x)\cos k_1+2\cos(k\cdot x)\cos k_2$。除以四即为 $\psi(k)\cos(k\cdot x)$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

由 $a(0)=0$，(42.3) 在原点成为 $\tfrac14\sum_{|e|=1}a(e)=1$。积分 (42.1) 关于坐标交换及翻号不变，所以四个邻点势核均相同，必都为一。非原点处 $(P-I)a=0$，但原点值为一而非零，故只在非原点处调和。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

对固定 $x$，$a(x)$ 为有限正数，而 (42.4) 的右边分母趋无穷，所以退出先于命中的概率趋零；两侧同乘 $\log R$ 并取极限得 $\pi a(x)/2$。对于起点可在小域内沿某条不经原点的有限路径先退出的情形，其有限 $R$ 时概率正，故并非恒零。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$|x_R|=\lfloor\sqrt R\rfloor$，故 $\log|x_R|/\log R\to1/2$。由 (42.2)，$a(x_R)=(2/\pi)\log|x_R|+O(1)$，代入 (42.4) 两侧都趋于 $1/2$，夹逼给退出概率极限为 $1/2$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

从原点出发第一步必到非零邻点，由已知命中结论下一次原点返回几乎必然有限。定义第 $j$ 次正时间返回时刻；若第 $j$ 次返回已几乎必然有限，则在这一停止时刻由强 Markov 性，之后的游走法重新是从原点开始，下一次正时间返回条件概率为一。从 $j=1$ 归纳，任意固定第 $j$ 次返回几乎必然有限，再取所有正整数 $j$ 的可数事件交，得到无限返回几乎必然。

</div>

## 第四十三章习题解答

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

由 $a(0)=0,a(-y)=a(y)$，$g_y(0)=0$，而 $g_y(y)=a(y)+a(y)-a(0)=2a(y)$。又 $(I-P)a(x)=-\mathbf1_{\{x=0\}}$、$(I-P)a(x-y)=-\mathbf1_{\{x=y\}}$，常数项 $a(y)$ 被 $I-P$ 消去，所以在 $x\ne0$ 时 $(I-P)g_y(x)=\mathbf1_{\{x=y\}}$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

固定 $y$ 给 $|e^{-ik\cdot y}-1|\le|k\cdot y|\le|k||y|$。分母与 $|k|^2$ 同阶，所以商近零点至多为常数乘 $|k|^{-1}$；极坐标二维积分为 $\int_0^\varepsilon r^{-1}r\,dr=\varepsilon$，有限。若只把分子界为二，则得到 $|k|^{-2}$ 的上界，该上界的二维径向积分 $\int_0^\varepsilon dr/r$ 发散，故这种粗界不能完成所需的可积性证明。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

由 (42.3) 的邻点值，$a(y)=1$，于是 (43.6) 给 $G_0(y,y)=2$。由 (43.4)，固定 $y$ 时 $G_0(x,y)=a(y)+[a(x)-a(x-y)]\to1$。二点先到概率利用强 Markov 性为 $G_0(x,y)/G_0(y,y)$，故趋于 $1/2$。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

此时 $x-y=-x$，由偶性 $a(x-y)=a(x)$。代入 (43.7) 分子为 $a(y)$，分母为 $2a(y)$，因此概率恰为 $1/2$；$a(y)>0$ 由 $y\ne0$ 确保。这一抵消仅使用了偶性和非零值，无需知道具体势核数值。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

随机有限的整数和仍可能具有无限期望，因此 $\tau_0<\infty$ 几乎必然只说明占用次数逐轨迹有限，不能单独给出期望上界。先在 $\tau_0\wedge\tau_R$ 应用 (43.5)，候选函数 $g_y$ 有界使停止端点项可积；再令 $R\to\infty$，在命中原点时端点项零，在退出时绝对值期望不超过 $\|g_y\|_\infty\Pr_x(\tau_R<\tau_0)\to0$。占用次数按停止时间单调递增，故其期望极限恰等于有限的 $g_y(x)$，从而得到真正的期望有限结论。

</div>
