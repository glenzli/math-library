# 第一章　同一层气体，为什么斜着看更厚

从一个发光板层的顶部观察，正对表面的光线只穿过板层的竖直厚度。视线越斜，光在同一层气体中经过的路程越长，底部射来的光就受到更多吸收，沿途发射的光也会改变观测结果。为了同时处理这两种效应，先把几何高度换成吸收累计量，再为朝外和朝内的光各自找到它进入板层的边界。

## 1.1　沿光传播的方向写收支

在固定频率 $\nu>0$，考虑静止的平行板层 $0\le z\le L$，$L>0$，高度 $z$ 以米计并指向顶部 $z=L$。物质性质只随 $z$ 变。光线传播方向与向上法向的夹角为 $\vartheta$，方向余弦 $\mu=\cos\vartheta\in[-1,1]$；$\mu>0$ 向上，$\mu<0$ 向下。假定光场对绕法向的方位角不变，且只考虑真正的吸收和各向同性发射。

记 $I_\nu(z,\mu)$ 为比强度。对垂直于传播方向的小面积元 $\mathrm dA_\perp$，它给出频带 $\mathrm d\nu$、立体角 $\mathrm d\Omega$、时间 $\mathrm dt$ 内通过的能量

$$
\mathrm dE=I_\nu\,\mathrm dA_\perp\,\mathrm d\Omega\,\mathrm d\nu\,\mathrm dt.
$$

其 SI 单位为 $\mathrm{W\,m^{-2}\,sr^{-1}\,Hz^{-1}}$。取连续吸收系数 $\alpha_\nu(z)>0$，单位 $\mathrm{m^{-1}}$，以及连续发射系数 $j_\nu(z)\ge0$，单位 $\mathrm{W\,m^{-3}\,sr^{-1}\,Hz^{-1}}$。沿着光前进的距离 $s$，单位路程增加 $j_\nu$、损失 $\alpha_\nu I_\nu$，所以模型方程是

$$
\frac{\mathrm dI_\nu}{\mathrm ds}=j_\nu-\alpha_\nu I_\nu.
$$

因 $\mathrm dz/\mathrm ds=\mu$，左边为 $\mu\,\partial_z I_\nu$。沿路损失项始终为负；写成对高度的偏导时，$\mu$ 记录了光线传播与高度方向的关系。[Rutten，《Radiative Transfer in Stellar Atmospheres》，§4.1.1，式 (4.1)–(4.5)](https://www.bartol.udel.edu/~owocki/phys633/RuttenNotes.pdf)

定义从顶部向下量的**竖直光学深度**

$$
\tau(z)=\int_z^L\alpha_\nu(u)\,\mathrm du,\qquad
\tau_b=\tau(0)>0 .
$$

$\tau$ 无量纲，$\mathrm d\tau/\mathrm dz=-\alpha_\nu(z)<0$，所以它是高度的严格递减坐标，顶部为 $\tau=0$、底部为 $\tau=\tau_b$。在这个坐标下定义源函数 $S(\tau)=j_\nu(z(\tau))/\alpha_\nu(z(\tau))$，单位与 $I_\nu$ 相同。固定频率下省略 $\nu$ 下标，传输方程成为

$$
\mu\,\partial_\tau I(\tau,\mu)=I(\tau,\mu)-S(\tau).
\tag{1.1}
$$

若 $\mu\ne0$，竖直深度差为 $\Delta\tau$ 的两层之间，沿光线的吸收累计量为 $|\Delta\tau|/|\mu|$，因为沿程有 $\mathrm d\tau/\mathrm ds=-\mu\alpha_\nu$。在 $\mu=0$ 的水平分支，(1.1) 直接给出 $I(\tau,0)=S(\tau)$。

## 1.2　每条光线从自己的入射边界积分

向上的光线从底部进入，令 $I(\tau_b,\mu)=b_{\mathrm b}(\mu)$ 于 $0<\mu\le1$。向下的光线从顶部进入，令 $I(0,\mu)=b_{\mathrm t}(\mu)$ 于 $-1\le\mu<0$。设这两条入射数据都是有界非负的可测函数，$S$ 连续非负。边界所要预测的是另一半方向的强度。

**定理 1.1（有限板层的方向解）。** 对每个 $\mu\ne0$，(1.1) 在给定入射端有唯一的 $C^1$ 解。其表达式为

$$
\begin{aligned}
I(\tau,\mu)
&=b_{\mathrm b}(\mu)e^{-(\tau_b-\tau)/\mu}
+\frac1\mu\int_\tau^{\tau_b}e^{-(u-\tau)/\mu}S(u)\,\mathrm du
&&(\mu>0),\\
I(\tau,-m)
&=b_{\mathrm t}(-m)e^{-\tau/m}
+\frac1m\int_0^\tau e^{-(\tau-u)/m}S(u)\,\mathrm du
&&\big(m=|\mu|>0\big).
\end{aligned}
\tag{1.2}
$$

它非负，且由 $\|S\|_\infty$ 与两侧入射数据的共同上界控制。在所有 $0<\tau<\tau_b$ 的位置，还有 $\lim_{\mu\to0}I(\tau,\mu)=S(\tau)$。

**证明。** 若 $\mu>0$，将 (1.1) 乘以 $e^{-\tau/\mu}/\mu$ 得

$$
\partial_\tau(e^{-\tau/\mu}I)
=-\frac{1}{\mu}e^{-\tau/\mu}S .
$$

从 $\tau$ 积到 $\tau_b$，得到第一式。若方向为 $-m$，方程改为 $\partial_\tau I+I/m=S/m$，乘以 $e^{\tau/m}$ 后从 $0$ 积到 $\tau$，给出第二式。反过来两式可求导且满足相应边值，所以给出所求解；任意两解之差满足齐次方程，并在入射端为零，因此恒为零。

写 $\ell_\tau$ 为相应入射端到 $\tau$ 的竖直深度差，两个权重分别是 $e^{-\ell_\tau/|\mu|}$ 和 $1-e^{-\ell_\tau/|\mu|}$。后者是源项积分核的总质量。它们非负且相加为 $1$，因此得到非负性及共同上界。

固定一个内点 $\tau$，两侧 $\ell_\tau$ 都为正。入射项的权重趋于零。取 $0<\delta<\min(\tau,\tau_b-\tau)$，在 $|u-\tau|<\delta$ 内用 $S$ 的连续性控制 $|S(u)-S(\tau)|$，而剩余的积分核质量至多为 $e^{-\delta/|\mu|}$。先选 $\delta$ 使近处差值任意小，再令 $\mu\to0$，即得内点的极限。对入射面的掠射极限还要检查入射数据与 $S$ 是否相接。$\square$

## 1.3　同一板层中两条出射光线的比较

令源函数恒为 $S_0$，并用同一单位表示比强度。由 (1.2)，射出顶部时

$$
I(0,\mu)=S_0+\big(b_{\mathrm b}(\mu)-S_0\big)e^{-\tau_b/\mu}
\qquad(0<\mu\le1).
\tag{1.3}
$$

它是底部入射强度与板层源强度的加权平均。例如取 $S_0=1$、$b_{\mathrm b}=3$、$b_{\mathrm t}=0$、$\tau_b=\ln 2$。对正上方 $\mu=1$，有 $I(0,1)=2$；对 $\mu=1/2$，有 $I(0,1/2)=3/2$。较斜的光线减弱了来自底面的信号，出射强度更接近板层的源函数。若把同一板层改成底面入射为零，公式变成 $I(0,\mu)=1-e^{-\tau_b/\mu}$，较斜的出射方向反而更亮。这是因为入射与源函数的大小关系变了。

再考虑两侧入射都为零、$S_0>0$、$\tau_b>0$ 的板层。它满足给定的入射条件，然而 (1.3) 预言每个向上出射方向的强度严格为正。若同时要求出射为零，就没有满足这些条件的解。输运方程在每个方向上的边值必须从对应的入射侧给出。

知道各个角度的强度后，下一步常需要从它们求一个穿过水平面的总通量。[第二章](02_angular_moments_and_two_stream_closure.md) 会从方向方程严格得到通量关系，再说明只用两个方向替代全部角度时，哪些关系来自离散近似。

## 习题

<div data-mb-exercise="variable-opacity-optical-depth">

**1.1　高度和光学深度怎样换算。** 设 $\alpha_\nu(z)=\alpha_0(1+z/L)$，其中 $\alpha_0,L>0$。求 $\tau(z)$、$\tau_b$，及把板层从底到顶穿过的 $\mu=1/2$ 光线所受的总吸收光学深度。

</div>

<div data-mb-exercise="two-layer-traversal-order">

**1.2　两个发光层可以交换次序吗？** 上层和下层的竖直深度分别为 $T_1,T_2>0$，常源函数分别为 $S_1,S_2\ge0$。强度 $B\ge0$ 从最下方沿固定 $\mu>0$ 入射。求顶部出射强度，再求交换两层后的强度差。

</div>

<div data-mb-exercise="linear-source-in-finite-slab">

**1.3　源函数沿深度线性变化。** 设 $S(\tau)=a+b\tau$ 在 $[0,\tau_b]$ 非负，考虑方向 $\mu>0$，底部入射值为 $B$。求 $I(\tau,\mu)$ 及顶部出射强度。若要求这条方向上解为仿射函数，$B$ 需要满足什么条件？

</div>

<div data-mb-exercise="outflow-boundary-overprescription">

**1.4　什么时候两个端面的强度可以相同？** 设 $S=S_0$ 为常数，对固定 $\mu>0$，在底部规定 $I(\tau_b,\mu)=B$。若还要求 $I(0,\mu)=B$，证明当 $\tau_b>0$ 时必须 $B=S_0$，并验证这个条件充分。

</div>

<div data-mb-exercise="thin-layer-no-uniform-grazing-limit">

**1.5　薄层近似能用到掠射方向吗？** 在 (1.3) 取常数 $b_{\mathrm b}=B\ne S_0$，令 $\tau_b\downarrow0$。对任意固定 $0<\mu_0\le1$，求在 $\mu\in[\mu_0,1]$ 上一致的一阶展开和误差上界。再选 $\mu=\tau_b$，检验将同一展开推广到全部 $\mu>0$ 是否有一致趋零的误差。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
