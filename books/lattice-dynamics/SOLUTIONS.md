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
