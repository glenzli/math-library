# 第五十五章　快振子每一段都走得精确，为什么合起来仍会共振

一根很硬的弹簧旁边再并联一根很软的弹簧。若只解硬弹簧，位置和动量可以直接用正弦、余弦更新。于是可以每隔一段时间才计算软弹簧的力，把它分成两下动量更新，夹住中间精确的快运动。真系统仍是一个稳定振子。可是当这段时间恰为硬弹簧的半周期，每下更新都在快振荡的同一对位置上发生，动量偏差会逐次相加。下面从一步矩阵找出这种数值共振的整个步长区间，再看沿快轨线平均软势能如何改变它。

## 55.1 把快振荡的时间尺度保留在一步里

取单位质量、相空间 $(q,p)\in\mathbb R^2$、标准辛形式 $dq\wedge dp$。用无量纲量描述步长之前，先记快角频率为 $\omega>0$，慢弹簧刚度（除以质量）为 $\kappa\ge0$。Hamilton 函数为
$$
H=H_{\mathrm f}+H_{\mathrm s},\qquad
H_{\mathrm f}(q,p)=\frac12(p^2+\omega^2q^2),\qquad H_{\mathrm s}(q)=\frac{\kappa q^2}{2}.
\tag{55.1}
$$
两股力合在一起的方程是 $\ddot q=-(\omega^2+\kappa)q$。真实能量是正定二次型，在连续运动中保持，故它的每条轨道都在有界椭圆上。

令 $z=(x,y)^{\mathsf T}=(\omega q,p)^{\mathsf T}$，取 $\theta=\omega h$、$\varepsilon=\kappa/\omega^2$。$dx\wedge dy=\omega\,dq\wedge dp$，判断是否保辛可等价地用 $dx\wedge dy$。令 $\delta=\varepsilon\theta/2$。时间 $h$ 的快流和时间 $h/2$ 的慢势流分别为
$$
R_\theta=\begin{pmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{pmatrix},
\qquad
K_\delta=\begin{pmatrix}1&0\\-\delta&1\end{pmatrix}.
$$
**定义 55.1（脉冲法）。** 本章的脉冲步是 $S_h=K_\delta R_\theta K_\delta$，从右向左执行。每个慢势半步只改动动量，可在定步长的相邻整步交界处合并两次同位置更新。每步在全部 $\mathbb R^2$ 上可逆且保辛，因为三个因子的行列式都为一；令 $h$ 变号使三个因子各自取逆，所以 $S_{-h}=S_h^{-1}$，$h=0$ 给出恒等映射。按[第三章](03_exact_flow_splitting_and_order.md)的分裂估计，对固定的 $\omega,\kappa$，它在固定时间内收敛到二阶。这个小步长结论里的常数允许依赖 $\omega$。我们现在把 $\theta$ 留在矩阵里，直接检查 $\theta$ 接近 $\pi$ 或更高倍数时的行为。

乘出一步，记 $c=\cos\theta$、$s=\sin\theta$、$a=c-\delta s$：
$$
S_h=\begin{pmatrix}
a&s\\
-s-2\delta c+\delta^2s&a
\end{pmatrix},
\qquad
\det(\lambda I-S_h)=\lambda^2-2a\lambda+1.
\tag{55.2}
$$
若 $|a|<1$，两个互异特征值在单位圆上，复对角化给出 $\sup_{n\ge0}\|S_h^n\|<\infty$。若 $|a|>1$，两个实特征值互为倒数，存在模长大于一的特征值，从相应的实特征向量出发，能量按严格指数增长。若 $|a|=1$，Cayley–Hamilton 恒等式给出 $(S_h-aI)^2=0$。若 $S_h\ne aI$，则
$$
S_h^n=a^n\bigl(I+n a^{-1}(S_h-aI)\bigr).
$$
此时一部分初值的状态范数线性增长，故矩阵的幂不一致有界。迹的等号要单独检查，正如[第十八章](18_exact_oscillator_shears_and_mode_dependent_steps.md)中精确快流的 $-I$ 本身仍有界。

## 55.2 从失稳区间走到它的两个端点

**定理 55.2（脉冲步的数值共振）。** 令 $\kappa>0$、$h>0$。对每个整数 $k\ge1$，存在唯一的 $\eta_k\in(0,\pi)$ 满足
$$
\tan(\eta_k/2)=\frac{\varepsilon}{2}(k\pi-\eta_k).
\tag{55.3}
$$
当 $\theta\in((k-1)\pi,k\pi)$ 时，若 $\theta>k\pi-\eta_k$，则有初值的离散能量随步数指数增长；若 $\theta<k\pi-\eta_k$，则所有离散轨道有界。两端 $\theta=k\pi-\eta_k$ 与 $\theta=k\pi$ 的一步矩阵都不幂有界，并各有线性增长的状态初值。

**证明。** 写 $\eta=k\pi-\theta\in(0,\pi)$。此时 $(-1)^ka=\cos\eta+\delta\sin\eta>-1$。利用 $\sin\eta>0$ 和 $(1-\cos\eta)/\sin\eta=\tan(\eta/2)$，可见 $(-1)^k a>1$ 当且仅当 $\delta>\tan(\eta/2)$。$\tan(\eta/2)$ 从零严格增加至无穷，$\varepsilon(k\pi-\eta)/2$ 从正值严格减少，故只有一个交点，且交点两侧分别对应 $|a|<1$ 和 $|a|>1$。在交点处，$\sin\theta\ne0$，矩阵不是 $(-1)^k I$，由（55.2）之后的等号判据得到线性增长。再取 $\theta=k\pi$，直接代入得
$$
S_h=(-1)^k\begin{pmatrix}1&0\\-2\delta&1\end{pmatrix},
\qquad
S_h^n z_0=(-1)^{kn}\begin{pmatrix}x_0\\y_0-2 n\delta x_0\end{pmatrix}.
\tag{55.4}
$$
此处 $\delta>0$，任意 $x_0\ne0$ 均给出动量线性增长。若 $\kappa=0$，两次脉冲都消失，整个步是精确旋转，包括 $\theta=k\pi$ 时的 $(-1)^kI$。

**例题 55.3（一个半周期步长算一百步）。** 取 $\omega=10$、$\kappa=1$、$h=\pi/10$、$(q_0,p_0)=(1/10,0)$。此时 $\varepsilon=1/100$、$\theta=\pi$、$2\delta=\pi/100$。在 $z$ 坐标中初值是 $(1,0)$。一百步后由（55.4）得到 $(x_{100},y_{100})=(1,-\pi)$，所以真实 Hamilton 函数在该数值点的值为
$$
H(z_{100})=\frac12(1+\varepsilon+\pi^2).
$$
初始能量为 $(1+\varepsilon)/2$，连续解在任何时刻都保持该值。若略缩步长到 $\theta=\pi-0.01$，则 $\tan(0.005)<0.00501<\delta$，此步长落入指数增长的开区间。两种现象都来自相邻脉冲在离散轨道上的累积。$\theta=\pi$ 时 $R_\theta$ 只是交替变号，取更精确的快流也不会改变脉冲的作用位置。

## 55.3 用快流平均位置，再对慢势求导

只在一个快相位上读软弹簧，脉冲可能显得过强。取从 $(q,0)$ 出发的纯快流位置 $Q_{\mathrm f}(t;q,0)=\cos(\omega t)q$，在长为 $2|h|$ 的对称时间窗内求平均。所得位置是 $\psi(\theta)q$，其中
$$
\psi(\theta)=\operatorname{sinc}\theta
=\begin{cases}\sin\theta/\theta,&\theta\ne0,\\1,&\theta=0.\end{cases}
$$
这里 $h=0$ 取连续延拓。若一般慢力来自光滑势 $V:\mathbb R\to\mathbb R$，在平均位置上的势定义为 $V_h(q)=V(\psi(\theta)q)$。对原坐标 $q$ 求导，半步为
$$
(q,p)\longmapsto
\left(q,\ p-\frac h2\psi(\theta)V'(\psi(\theta)q)\right).
\tag{55.5}
$$
链式法则产生外面的另一个 $\psi(\theta)$，这正是所选平均势的正则动量剪切。对固定的 $h$，它是 $V_h$ 的精确流；$\psi$ 为偶函数，故反步将该剪切取逆。在中间仍用快流，便得到**平滑脉冲法**。对固定 $\omega$，小步下 $\psi(\omega h)=1+O(h^2)$。在 $q$ 的紧集上由 $V'$ 光滑得（55.5）与原来的慢势半步相差 $O(|h|^3)$。在一次组合中其余光滑因子的局部导数一致有界，故两种整步相差 $O(|h|^3)$，仍有同样的固定时间二阶误差。本章取 $[-|h|,|h|]$ 上的均匀对称窗，其滤波函数直接来自余弦平均。平滑脉冲的一般平均与变分推导，以及线性快力下的滤波表，见 [García-Archilla、Sanz-Serna 与 Skeel，SIAM J. Sci. Comput. 20 (1998)，§5，滤波表见第 949 页](https://doi.org/10.1137/S1064827596313851)。

**定理 55.4（标量二次模型的滤波稳定界）。** 在（55.1）中，设 $0\le\varepsilon<1$。将脉冲改为（55.5）后，所得矩阵 $S_h^{\mathrm f}$ 对任意固定实步长的幂都一致有界。设
$$
\chi(\theta)=1+\varepsilon\psi(\theta)\cos\theta
             -\frac{\varepsilon^2}{4}\sin^2\theta\,\psi(\theta)^2 .
\tag{55.6}
$$
该步精确保留 $E_\theta(x,y)=\tfrac12(y^2+\chi(\theta)x^2)$，其中 $1-\varepsilon\le\chi(\theta)\le1+\varepsilon$。因此对每个非负整数 $n$，
$$
|H(z_n)-H(z_0)|\le \frac{4\varepsilon}{1-\varepsilon}H(z_0),\qquad
z_n=(S_h^{\mathrm f})^n z_0 .
\tag{55.7}
$$
在非零 $\theta=k\pi$ 处，滤波步等于 $(-1)^k I$。

**证明。** 现在（55.2）的 $\delta$ 换成 $\delta_{\mathrm f}=\frac12\varepsilon\theta\psi(\theta)^2=\frac12\varepsilon s\psi(\theta)$。半迹 $a_{\mathrm f}=c-\delta_{\mathrm f}s$ 满足
$$
|a_{\mathrm f}-c|\le\frac{\varepsilon}{2}s^2
\le\varepsilon(1-|c|).
$$
若 $s\ne0$，则 $|a_{\mathrm f}|<1$，且
$$
\chi=\frac{1-a_{\mathrm f}^2}{s^2},
\qquad |\chi-1|=\frac{|a_{\mathrm f}-c||a_{\mathrm f}+c|}{s^2}\le\varepsilon.
$$
将 $\delta_{\mathrm f}$ 代入（55.2），左下元素正是 $-s\chi$。直接相乘可得
$$
(S_h^{\mathrm f})^{\mathsf T}\operatorname{diag}(\chi,1)S_h^{\mathrm f}
=\operatorname{diag}(\chi,1)
$$
因为对角式使用了 $a_{\mathrm f}^2+s^2\chi=1$，两个交叉项相消。若 $s=0$，$\delta_{\mathrm f}=0$，矩阵为 $\pm I$，$\chi$ 的界由（55.6）的连续性得到。正定二次量给出幂有界性。由于 $H-E_\theta=(1+\varepsilon-\chi)x^2/2$，有
$$
0\le H(z)-E_\theta(z)\le\varepsilon x^2
\le\frac{2\varepsilon}{1-\varepsilon}E_\theta(z).
$$
用守恒的 $E_\theta$ 控制两个端点，再以 $E_\theta(z_0)\le H(z_0)$，即得（55.7）。

在例题 55.3 的共振步长处，滤波矩阵为 $-I$，一百步后 $x=1$。真系统的一百步总相位是 $100\pi\sqrt{1.01}$，其超出 $100\pi$ 的部分为 $\pi/(\sqrt{1.01}+1)$，约为 $1.567$ 弧度，故真实 $x$ 约为 $0.0039$。滤波抵消了引发数值共振的慢势采样，同时在这个步长上丢掉了慢势造成的频率偏移。二次模型里的正定离散能量与幂界依赖于标量计算，遇到耦合模态时，需要重新考察步长、频率与相互作用。

## 习题

[查看本章题解](SOLUTIONS.md#第五十五章)

<div data-mb-exercise="ch55-ex01">

**练习 55.1（快步细分与慢力重采样）。** 取整数 $m\ge2$。先保留大步两端的脉冲，只把中间快流换成 $m$ 个等长精确子步。证明一步矩阵完全相同。再改为做 $m$ 个完整的脉冲法子步，求此复合映射对应的第一个正半周期共振位置，以大步的 $\theta=\omega h$ 表示。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2（只存位置能否看见共振）。** 用（55.2）推出所有 $h$ 下成立的位置递推 $x_{n+2}-2a x_{n+1}+x_n=0$。当 $\sin\theta\ne0$ 时，由 $x_n,x_{n+1}$ 恢复 $y_n$。在 $\theta=\pi$ 且 $\kappa>0$ 时，说明为什么位置递推看不见由 $x_0\ne0$ 引起的动量增长。

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3（失稳带的宽度）。** 固定 $k\ge1$，让 $\varepsilon\to0^+$。从（55.3）证明 $\eta_k=k\pi\varepsilon-k\pi\varepsilon^2+O(\varepsilon^3)$，并写出以实际步长 $h$ 表示的区间宽度。说明展开里的常数可以依赖的参数。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4（振幅有界仍会丢相位）。** 固定 $\omega>0$，令 $0<\varepsilon<1$ 且取 $h=\pi/\omega$、$z_0=(1,0)^{\mathsf T}$。令 $n_\varepsilon=\lfloor1/\varepsilon\rfloor$，分别求平滑脉冲法和连续系统的 $(-1)^{n_\varepsilon}x(n_\varepsilon h)$ 在 $\varepsilon\to0^+$ 时的极限。

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5（把平均时间窗减半）。** 将（55.5）的位置平均改用 $[-|h|/2,|h|/2]$ 的均匀时间窗。写出新滤波函数，并说明新步仍保辛且可反步。对（55.1）的 $\kappa>0$，判定哪些正整数倍 $\theta=k\pi$ 仍有动量线性增长，并计算 $\theta=\pi$ 时的增长率。

</div>
