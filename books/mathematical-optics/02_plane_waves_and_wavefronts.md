# 第二章　平面波、波前与波动方程

设想在一块均匀介质中布置许多测点，并把同一时刻的读数画成一张图。沿着一条水平测线，每隔一段距离就有一个峰值；而在垂直于测线的每张平面上，读数处处相同。稍后再测一次，峰值平面全都向右移了一段距离，彼此的间距却没有改变。要描述这个图样，似乎只需把一条曲线向右拖动，再把曲线上的每个读数铺到一整张平面上。可是在纸上，曲线想拖多快就拖多快；介质中的波也能这样吗？

前章用光学路径和光线方向描述传播，并在平面界面处比较入射与折射的方向。现在先留在界面的一侧，只看均匀介质内部。除了传播方向，我们还要记录每个位置的读数如何随时间改变。这样就能区分两件事：一个图样可以怎样移动，以及波动方程允许它怎样移动。

## 2.1 把一条剖面搬过空间

用 $x=(x_1,x_2,x_3)\in\mathbb R^3$ 表示位置，$t\in\mathbb R$ 表示时间。设 $u(x,t)$ 是一个实标量，且其二阶以内的偏导数连续。取常数 $c>0$，本章采用的理想模型是
$$
u_{tt}=c^2\Delta u,\qquad
\Delta u=\sum_{j=1}^3\frac{\partial^2u}{\partial x_j^2}.
\tag{2.1}
$$
这里 $c$ 具有速度的量纲，不一定是真空光速。我们把方程放在整个空间上研究，不加界面或边界；说一个场是解，指等式在每个 $(x,t)$ 处都成立。

要从一条曲线造出空间图样，可以让读数只依赖于位置在某个方向上的投影。取单位向量 $\mathbf n$，则 $\mathbf n\cdot x$ 相同的点排成一张平面。在这一投影坐标里，把曲线平移 $vt$，就得到下面的形式。

**定义 2.1（平面行波形式）。** 设 $\mathbf n\in\mathbb R^3$ 为单位向量，$v\in\mathbb R$，$F\in C^2(\mathbb R;\mathbb R)$。称
$$
u(x,t)=F(\mathbf n\cdot x-vt)
$$
为平面行波形式，$F$ 为剖面，$v$ 为沿 $\mathbf n$ 的带符号平移参数。这个名称只描述图样的构造，不预先断言它满足波动方程。

固定剖面上的一个坐标 $s_0$，它在时刻 $t$ 对应平面 $\mathbf n\cdot x=s_0+vt$。时间增加 $\tau$，整张平面就沿法向平移 $v\tau\mathbf n$，其上的读数仍是 $F(s_0)$。现在的问题是：哪些这样的平移与式 (2.1) 相容？

**命题 2.2（平面行波的检验）。** 设 $c>0$ 是常数，$\mathbf n\in\mathbb R^3$ 是单位向量，$v\in\mathbb R$，$F\in C^2(\mathbb R;\mathbb R)$。场 $u(x,t)=F(\mathbf n\cdot x-vt)$ 在 $\mathbb R^3\times\mathbb R$ 上满足式 (2.1)，当且仅当 $|v|=c$，或者 $F$ 是仿射函数，即 $F(s)=as+b$，其中 $a,b\in\mathbb R$。

**证明。** 令 $s=\mathbf n\cdot x-vt$，写 $n_j$ 为 $\mathbf n$ 的第 $j$ 个分量。由链式法则，
$$
u_{tt}=v^2F''(s),\qquad
\frac{\partial^2u}{\partial x_j^2}=n_j^2F''(s).
$$
由于 $\sum_{j=1}^3n_j^2=1$，代入式 (2.1) 得
$$
u_{tt}-c^2\Delta u=(v^2-c^2)F''(s).
$$
若 $|v|=c$，右端处处为零。若 $|v|\ne c$，右端处处为零等价于 $F''$ 在整条实轴上为零：取 $t=0$、$x=s\mathbf n$ 即可取得任意一个剖面坐标 $s$。由中值定理，$F''\equiv0$ 时 $F'$ 为常数 $a$，再对 $F(s)-as$ 用中值定理，得到 $F(s)=as+b$。反过来，仿射函数的二阶导数为零，代入上式即得所需结论。

**例题 2.3（能平移，不一定是解）。** 在波速参数为 $c>0$ 的模型中，检验 $u(x,t)=(x_1-2ct)^2$ 与 $w(x,t)=x_1-2ct$ 是否满足式 (2.1)。

**解。** 两个场都以 $2c$ 向 $x_1$ 轴正向平移。对第一个场，$u_{tt}=8c^2$ 而 $c^2\Delta u=2c^2$，所以它不是解。对第二个场，$w_{tt}=\Delta w=0$，所以它是解。这正是命题 2.2 的仿射例外：方程比较的是二阶导数，剖面若没有弯曲，改变平移参数也不会改变检验结果。常数场更特殊，不论指定什么 $v$，读数中都没有可追踪的运动。

## 2.2 简谐波：时间周期与空间周期

一般剖面可以只有一个峰，也可以没有规则的峰间距。余弦剖面不同：在一个测点等一会儿，读数会重复；在同一时刻沿法向走一段距离，读数也会重复。波动方程把这两种重复的尺度联系起来。

**定义 2.4（简谐形式）。** 取 $A\ge 0$、$\mathbf k\in\mathbb R^3$、$\omega,\phi\in\mathbb R$。简谐形式为
$$
u(x,t)=A\cos\Phi(x,t),\qquad
\Phi(x,t)=\mathbf k\cdot x-\omega t+\phi.
$$
其中 $A$ 是振幅，$\Phi$ 是相位，$\phi$ 是初相位；$\mathbf k$ 是波矢，$k=|\mathbf k|$ 是本章采用的角波数。$\omega$ 是带符号的角频率参数，角频率的大小为 $|\omega|$。当 $A>0$ 且 $\omega\ne0$ 时，记固定位置上读数的最小正时间周期为 $T$，频率为 $f=1/T$。当 $A>0$ 且 $k>0$ 时，记固定时刻沿 $\mathbf k/k$ 的最小正空间周期为 $\lambda$，称为波长。

**命题 2.5（简谐解的频率与波数）。** 设 $c>0$ 为常数，$u$ 是定义 2.4 中在 $\mathbb R^3\times\mathbb R$ 上给定的场。若 $A=0$ 或 $(\mathbf k,\omega)=(\mathbf 0,0)$，则 $u$ 为常数解。在其余情形，$u$ 满足式 (2.1) 当且仅当
$$
\omega^2=c^2 k^2.
\tag{2.2}
$$
非恒定的简谐解有 $k>0$、$\omega\ne0$，并且
$$
T=\frac{2\pi}{|\omega|},\qquad
f=\frac{|\omega|}{2\pi},\qquad
\lambda=\frac{2\pi}{k}.
$$

**证明。** 对定义 2.4 的余弦直接求导，得
$$
u_{tt}=-\omega^2u,\qquad
\frac{\partial^2u}{\partial x_j^2}=-k_j^2u,\qquad
u_{tt}-c^2\Delta u=(c^2 k^2-\omega^2)u.
$$
两个常数情形代入即得解。在其余情形，$A>0$，而且可以改变某个空间坐标或改变时间，使 $\Phi=0$。此处 $u=A\ne0$，所以要使上式处处为零，就必须有式 (2.2)。反过来，式 (2.2) 使上式处处为零。由于 $c>0$，$k$ 与 $\omega$ 若有一个为零，另一个也为零；非恒定解排除了这种情形。

对周期结论，若 $\cos(\theta+h)=\cos\theta$ 对每个 $\theta$ 都成立，取 $\theta=0$ 便知 $\cos h=1$，即 $h$ 是 $2\pi$ 的整数倍。反过来，这些相位增量都让余弦重复。固定位置而改变时间，相位取遍实数，时间增量 $T$ 造成的相位增量为 $-\omega T$。固定时刻而沿 $\mathbf k/k$ 移动距离 $\lambda$，相位也取遍实数，距离增量 $\lambda$ 造成的相位增量为 $k\lambda$。分别取能使读数重复的最小正增量，就得到命题中的周期和波长。

式 (2.2) 是这个模型的色散关系，即方程对频率与波数的约束。$f$ 数的是单位时间内重复多少次，$1/\lambda$ 数的是单位长度内重复多少次；而 $|\omega|$ 和 $k$ 量的是相位改变多少。一周相位是 $2\pi$，这就是两套量之间出现 $2\pi$ 的原因。

## 2.3 波前的法线指向哪一边

只看某一时刻的图样，可以找到峰面，却不能确定峰面正向哪一侧移动。要辨别方向，得在两个时刻之间追踪同一张平面，而不是在后一个时刻随便找一张读数相同的平面。

**定义 2.6（简谐波的波前）。** 对定义 2.4 中 $A>0$、$k>0$ 的场，选定参考相位 $\alpha\in[0,2\pi)$。在时刻 $t$，对每个整数 $m$，称等相位平面
$$
W_m(t)=\{x\in\mathbb R^3:\mathbf k\cdot x=\omega t-\phi+\alpha+2\pi m\}
$$
为一张波前。这里的波前是等相位面，不是指信号最早抵达的边界。

同一相位按模 $2\pi$ 计算，可以对应多张波前。反过来，读数相同却未必相位相同。例如，读数为零的平面既可能来自相位 $\pi/2$，也可能来自相位 $3\pi/2$，两者并不相差整周。峰面对应相位 $0$，但不必选峰面才能追踪波。

**命题 2.7（波前的法向与相速度）。** 在定义 2.6 的条件下，每张波前的单位法向可取 $\pm\mathbf k/k$。沿法向跟踪同一张波前所得的速度向量为
$$
\mathbf v_{\mathrm{ph}}=\frac{\omega}{k^2}\mathbf k.
$$
它沿 $\mathbf k/k$ 的带符号分量为 $\omega/k$。若该场满足式 (2.1)，则相速度的大小为 $f\lambda=c$。

**证明。** 由定义 2.6，同一平面上两点之差与 $\mathbf k$ 的内积为零；反过来，加上任意与 $\mathbf k$ 垂直的位移，点仍在原平面内。这给出了两个单位法向。固定 $\alpha$ 和 $m$，时间增加 $\tau$ 时，平面方程的右端增加 $\omega\tau$。沿 $\mathbf k/k$ 平移带符号距离 $d$，左端增加 $kd$，所以取 $d=\omega\tau/k$，恰好把原平面移到新的位置。切向平移不改变平面的位置，故相速度取上述纯法向速度。若该场是波动方程的解，由命题 2.5，
$$
|\mathbf v_{\mathrm{ph}}|=\frac{|\omega|}{k}=f\lambda=c.
$$

因此，写成 $\mathbf k\cdot x-\omega t+\phi$ 且取 $\omega>0$ 时，传播沿 $\mathbf k$；若写成 $\mathbf k\cdot x+\Omega t+\phi$ 且 $\Omega>0$，则 $\omega=-\Omega$，传播沿 $-\mathbf k$。余弦是偶函数，把 $\mathbf k,\omega,\phi$ 同时反号，既不改变读数，也不改变相速度向量。相速度是平面的移动速度，不是平面上某个物质点的速度。

可以把这幅图与前章的光学路径对照。在各向同性且折射率为正的常数的介质内，光学路径等于折射率乘几何长度；若连接两点的线段全在介质中，它便给出两点间的最短光学路径，因为任何连接曲线都不比线段短。这里沿传播方向画出的直线，正是垂直穿过一张张波前的线，而不是画在波前上的线。

## 2.4 两列波相遇：叠加与干涉

两列波在同一位置都有非零贡献，合起来的读数却可能为零。要理解这种现象，先分清相加的是什么：是带符号的场值，而不是各列波的振幅。

**命题 2.8（有限线性叠加）。** 固定常数 $c>0$。若 $u_1,\ldots,u_N$ 是同一个式 (2.1) 在 $\mathbb R^3\times\mathbb R$ 上的 $C^2$ 解，其中 $N$ 是正整数，则对任意实常数 $a_1,\ldots,a_N$，$w=\sum_{j=1}^N a_j u_j$ 也是该方程的 $C^2$ 解。

**证明。** 有限和保有 $C^2$ 正则性，且常系数可以移出偏导数。故式 (2.1) 左右两边之差为
$$
w_{tt}-c^2\Delta w=\sum_{j=1}^N a_j\bigl((u_j)_{tt}-c^2\Delta u_j\bigr)=0.
$$

**例题 2.9（一直安静的平面）。** 取 $A,k,c>0$，令 $\omega=ck$。把两列波
$$
u_+(x,t)=A\cos(kx_1-\omega t),\qquad
u_-(x,t)=A\cos(kx_1+\omega t)
$$
相加。求读数对所有时刻都为零的位置，并判断和场是否仍是一列平面行波。

**解。** 两列波都满足命题 2.5 的条件，由命题 2.7 知它们沿 $x_1$ 轴相向传播。命题 2.8 保证和场仍是解。余弦和差公式给出
$$
w=u_++u_-=2A\cos(kx_1)\cos(\omega t).
$$
由于 $t=0$ 时 $\cos(\omega t)=1$，读数始终为零恰好要求 $\cos(kx_1)=0$，即 $x_1=(m+\tfrac12)\pi/k$，$m\in\mathbb Z$。这些平面称为节点面。在 $x_1=m\pi/k$ 的平面上，两列波的读数始终相同，合振幅达到 $2A$。相消和相长出现在不同位置，这就是此例中的干涉。某些时刻全场也会同时过零，但这不会使别的位置变成节点。

这个解称为驻波。它随时间变化，因此不可能是定义 2.1 中 $v=0$ 的静止剖面。若它有 $v\ne0$ 的单列行波形式，则固定节点面上的任意一点，随着 $t$ 变化，剖面的参数 $\mathbf n\cdot x-vt$ 会取遍实数。该点始终读零便迫使整个剖面为零，这与 $w(0,0)=2A$ 矛盾。所以，波动方程的解不一定是单列行波。

## 2.5 分量方程不是整套 Maxwell 方程

标量模型可以说明波前怎样移动、场值怎样叠加，却没有指定电场和磁场的方向。它与电磁波确有联系，但这种联系要从 Maxwell 方程出发。这里把 Maxwell 方程和线性介质的本构关系作为已知的物理输入，不把它们当成式 (2.1) 的推论。真空中的 Maxwell 方程及其波动背景可与 [OpenStax《University Physics》第二卷 §16.1](https://openstax.org/books/university-physics-volume-2/pages/16-1-maxwells-equations-and-electromagnetic-waves) 对读；下面把常系数线性介质的关系明确列为假设。

**命题 2.10（电磁场的分量方程）。** 在无自由电荷、无自由电流的均匀各向同性介质中，取常数 $\varepsilon,\mu>0$，本构关系为 $\mathbf D=\varepsilon\mathbf E$、$\mathbf B=\mu\mathbf H$。设 $\mathbf E,\mathbf B$ 是定义在 $\mathbb R^3\times\mathbb R$ 上的 $C^2$ 实向量场，满足
$$
\begin{aligned}
\nabla\cdot\mathbf E&=0, &\nabla\cdot\mathbf B&=0,\\
\nabla\times\mathbf E&=-\partial_t\mathbf B,
&\nabla\times\mathbf B&=\varepsilon\mu\,\partial_t\mathbf E .
\end{aligned}
$$
则 $\mathbf E$ 和 $\mathbf B$ 的每个直角坐标分量都满足式 (2.1)，其中 $c=1/\sqrt{\varepsilon\mu}$。

**证明。** 对 $C^2$ 向量场 $\mathbf V$，使用空间微分恒等式 $\nabla\times(\nabla\times\mathbf V)=\nabla(\nabla\cdot\mathbf V)-\Delta\mathbf V$，其中 $\Delta$ 逐分量作用。$C^2$ 条件允许交换时间与空间的混合偏导。利用命题中的两条散度方程和两条旋度方程，依次得到
$$
\begin{aligned}
-\Delta\mathbf E
&=\nabla\times(\nabla\times\mathbf E)
=-\partial_t(\nabla\times\mathbf B)
=-\varepsilon\mu\,\mathbf E_{tt},\\
-\Delta\mathbf B
&=\nabla\times(\nabla\times\mathbf B)
=\varepsilon\mu\,\partial_t(\nabla\times\mathbf E)
=-\varepsilon\mu\,\mathbf B_{tt}.
\end{aligned}
$$
除以相应的常数并取各分量，便得到式 (2.1)。

**例题 2.11（能否补上一个磁场）。** 在命题 2.10 的介质中，取 $c=1/\sqrt{\varepsilon\mu}$、$k>0$，令 $\mathbf E=(\cos(kx_1-ckt),0,0)$。它的各个分量都是标量波动方程的解。是否存在磁场 $\mathbf B$，使这对场满足命题 2.10 的 Maxwell 方程？

**解。** 第一分量由命题 2.5 可知是解，其他两个分量为零。但 $\nabla\cdot\mathbf E=-k\sin(kx_1-ckt)$，在 $t=0$、$x_1=\pi/(2k)$ 处等于 $-k$，违反了命题 2.10 中不含 $\mathbf B$ 的散度方程。因此无论怎样选磁场，都不能补成所要求的一对场。

逐分量满足波动方程，是这里的 Maxwell 场必须满足的条件，而不是充分条件。有界面时，还要说明两侧的场怎样匹配。单侧的标量解能给出相位和传播方向，却不能代替完整的电磁折射计算。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1**　设 $c>0$，$F\in C^2(\mathbb R;\mathbb R)$ 不是仿射函数。令 $s=2x_1-x_2+2x_3-\beta t$，$u(x,t)=F(s)$。求使 $u$ 满足式 (2.1) 的所有 $\beta\in\mathbb R$，并求相应的标记平面 $s=0$ 的法向速度向量。若 $F$ 改为仿射函数，允许的 $\beta$ 有何变化？

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2**　位置用米计、时间用秒计。给定 $u(x,t)=2\cos(3x_1+4x_2+10t+\pi/3)$。求使它满足式 (2.1) 的 $c>0$，并求频率、波长与相速度向量。写出 $t=0$ 时经过原点的那张波前在任意时刻 $t$ 的方程。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3**　设 $c>0$，$F\in C^2(\mathbb R;\mathbb R)$。在 $u(x,t)=P(x_1-ct)+Q(x_1+ct)$ 的形式中，求满足 $u(x,0)=F(x_1)$、$u_t(x,0)=0$ 的所有 $C^2$ 剖面对 $P,Q$，并验证所得的场是式 (2.1) 的解。若 $F$ 不是仿射函数，证明所得的场不能写成定义 2.1 中的单列行波。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4**　取 $A_1,A_2,k,c>0$、$\delta\in\mathbb R$，令 $\omega=ck$，并设
$$
w(x,t)=A_1\cos(kx_1-\omega t)+A_2\cos(kx_2-\omega t+\delta).
$$
验证 $w$ 满足式 (2.1)。令 $T=2\pi/\omega$，计算固定位置处的均方读数 $T^{-1}\int_0^T w(x,t)^2\,dt$。它在什么平面上取最大值和最小值？何时存在读数对所有时刻都为零的位置？

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5**　在命题 2.10 的介质中，令 $c=1/\sqrt{\varepsilon\mu}$，取单位向量 $\mathbf n$ 和 $k>0$。设 $\Phi=k\mathbf n\cdot x-ckt$，$\mathbf E=\mathbf a\cos\Phi$，$\mathbf B=\mathbf b\cos\Phi$，其中 $\mathbf a,\mathbf b$ 是常向量。给定 $\mathbf a$，在什么条件下能选出 $\mathbf b$ 使四条 Maxwell 方程都成立？若能，求这种形式下的 $\mathbf b$。可用恒等式 $\mathbf n\times(\mathbf n\times\mathbf a)=\mathbf n(\mathbf n\cdot\mathbf a)-\mathbf a$。

</div>
