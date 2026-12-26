# 第三章　Vlasov 特征流与自洽场能

同一位置的粒子可以有不同速度，单个流体速度只能记录它们的平均。把位置和速度分别保留，就能追踪一块相空间内的分布怎样移动。流虽然可以拉伸和折叠相空间中的区域，沿粒子轨道读出的分布值却保持原值。

静电场在这个模型里由分布的空间密度决定。为计算能量，需要把粒子流给电场的功率，与电场给粒子动能的功率分别写出来。两项的符号还可以用来检验：如果把电场丢掉，自由输运解什么时候会违反 Poisson 的自洽关系？

## 3.1 给定经典解以后，跟随相空间的特征流

取一维周期位置 $x\in\mathbb T$、连续速度 $v\in\mathbb R$。时间区间为 $0\le t\le T$，其中 $T>0$。沿用无量纲电荷和质量约定。相空间密度 $f(t,x,v)\ge0$ 给出移动组分的数密度和粒子流
$$
n(t,x)=\int_{\mathbb R}f(t,x,v)\,\mathrm dv,\qquad
j(t,x)=\int_{\mathbb R} v f(t,x,v)\,\mathrm dv.
$$
电子组分的电流为 $-j$。固定均匀正背景 $n_0>0$，取周期势产生的零平均场，无外加电荷。无碰撞、仅有静电作用的 Vlasov–Poisson 方程是
$$
\partial_t f+v\partial_x f-E\partial_v f=0,\qquad
\partial_x E=n_0-n,\qquad \langle E\rangle=0.
$$
初始数据须满足 $\langle n(0)\rangle=n_0$。本章对于在所给区间上已经存在的实经典解作推导。为处理无界速度域，假设 $f$ 及其一阶偏导数连续，并一致地以 $C(1+|v|)^{-5}$ 为绝对值上界，$E$ 的一阶偏导数连续。速度端点的分部积分边界项于是为零，各项矩积分及其必要的时间、空间导数均由可积函数控制。

固定初始点 $(x_0,v_0)$，定义特征流 $(X(t),V(t))=\Phi_t(x_0,v_0)$ 为
$$
\dot X=V,\qquad \dot V=-E(t,X),\qquad X(0)=x_0,\quad V(0)=v_0.
$$
$E$ 和 $\partial_x E$ 在紧的时空区间上有界。特征向量场在相空间变量上全局 Lipschitz，且有界加速度保证速度在有限时间有界，故可在整个所述区间内正、反向求解这些常微分方程。$X$ 可先在实线计算然后按 $2\pi$ 取模。

**命题 3.1（特征不变量与体积）。** 在以上条件下，$f(t,\Phi_t(x_0,v_0))=f(0,x_0,v_0)$，且 $\Phi_t$ 保持相空间体积。若 $p\ge1$ 且初始 $f\in L^p(\mathbb T\times\mathbb R)$，则 $\int|f(t,x,v)|^p\,\mathrm dx\,\mathrm dv$ 不随时间改变。

**证明。** 沿特征用链式法则，得 $\mathrm d f(t,X,V)/\mathrm dt=f_t+Vf_x-E(t,X)f_v=0$。由一阶连续偏导数的常微分方程流可微性，流的初值导数矩阵 $J=D\Phi_t$ 满足 $\dot J=A(t)J$、$J(0)=I$，其中
$$
A(t)=\begin{pmatrix}0&1\\-\partial_x E(t,X)&0\end{pmatrix}.
$$
流由反向方程给出逆映射。Jacobi 行列式公式给出 $\partial_t\det J=\operatorname{tr}(A)\det J=0$，从而 $\det J=1$。用该流作积分变量替换，并代入沿特征恒定性，就得到所有所述 $L^p$ 积分不变。$\square$

守恒的是相空间上的整体积分。对速度积分以后，固定空间位置上的 $n(t,x)$ 仍可以变化，电场正是由这个边缘密度重建的。

## 3.2 用两个速度矩追踪场能和动能

在方程中对 $v$ 积分一次，再乘以 $v$ 积分一次，得到
$$
\partial_t n+\partial_xj=0,\qquad
\partial_t j+\partial_x\Pi=-En,qquad
\Pi(t,x)=\int_{\mathbb R}v^2 f(t,x,v)\,\mathrm dv.
$$
积分号内的导数由先前的衰减假设控制。第一式中的速度导数积分为零。第二式用 $\int v\partial_v f\,\mathrm dv=-n$，所以电场对粒子流的作用是 $-En$。在流体方程里只给定 $n,u$ 两个场，$\Pi$ 的表达需要额外的本构假设。这里 $\Pi$ 由整个速度分布决定。

**定理 3.2（自洽电场与动能的收支）。** 对满足上述条件的经典解，令
$$
\mathcal K=\frac12\int_{\mathbb T\times\mathbb R}v^2 f\,\mathrm dx\,\mathrm dv,
\qquad
\mathcal U=\frac12\int_{\mathbb T}E^2\,\mathrm dx.
$$
则 $\partial_t E=j-\langle j\rangle$，并且
$$
\frac{\mathrm d\mathcal K}{\mathrm dt}=-\int_{\mathbb T}Ej\,\mathrm dx,qquad
\frac{\mathrm d\mathcal U}{\mathrm dt}=\int_{\mathbb T}Ej\,\mathrm dx.
$$
因此 $\mathcal K+\mathcal U$ 守恒。

**证明。** 由第一条矩方程，$\partial_t\partial_x E=-\partial_t n=\partial_xj$。也可以逐时把 $E$ 写成 $n_0-n$ 的零平均周期原函数后求导，所以 $\partial_t E-j$ 在 $x$ 上为常数。对该差求平均并用 $\langle E\rangle=0$，得 $\partial_t E=j-\langle j\rangle$。再乘以 $E$ 并积分，其中常量项的积分为零，得到场能变化率。

另一方面，将 Vlasov 方程改写为 $f_t=-v f_x+E f_v$ 并代入 $\mathcal K$ 的时间导数。空间输运项是周期全导数的积分，值为零。速度项分部积分给出 $\int (v^2/2)E f_v\,\mathrm dv=-E\int vf\,\mathrm dv=-Ej$。左右两项符号相反，和为零。$\square$

设 $F(v)=(2\pi)^{-1/2}\exp(-v^2/2)$，以
$$
f(0,x,v)=n_0(1+a\cos x)F(v-b\sin x),\qquad 0<a<1,\quad b\in\mathbb R
$$
为初始分布。高斯的积分为一、平均速度为零，平移后可直接得到 $n(0,x)=n_0(1+a\cos x)$，$j(0,x)=n_0(1+a\cos x)b\sin x$。因 $E_x=n_0-n$，初始电场为 $-n_0a\sin x$。于是
$$
\left.\frac{\mathrm d\mathcal K}{\mathrm dt}\right|_{t=0}
=n_0^2ab\int_0^{2\pi}(1+a\cos x)\sin^2 x\,\mathrm dx=\pi n_0^2ab.
$$
积分中的含 $\cos x$ 项在整周期上为零。若 $b>0$，初始动能增加且场能以相同速率减少。若 $b<0$，两者的变化方向互换。这是给定光滑解时的初始收支，无须预测它会在以后怎样演化。

## 3.3 线性化以后，自由输运仍只是一部分

令 $f_0(v)$ 是空间均匀平衡，$\int f_0\,\mathrm dv=n_0$。写 $f=f_0+\varepsilon g$、$E=\varepsilon e$，去掉含 $\varepsilon^2$ 的项，得到
$$
\partial_t g+v\partial_xg=e f_0'(v),\qquad
\partial_x e=-\int_{\mathbb R}g(t,x,v)\,\mathrm dv,\quad \langle e\rangle=0.
$$
按位置取第 $k\ne0$ 个 Fourier 系数，并把 $v$ 当参数，积分因子给出
$$
\widehat g(k,v,t)=\mathrm e^{-\mathrm i kvt}\widehat g(k,v,0)
+f_0'(v)\int_0^t\mathrm e^{-\mathrm i kv(t-s)}\widehat e(k,s)\,\mathrm ds.
$$
第一项是自由输运。不同速度的相位偏移可在速度平均时相消，详见《气体动理学》第二十八章。第二项把某一时刻的场重新带入随后时刻的分布，而 $\widehat e(k,t)=-(\mathrm i k)^{-1}\int\widehat g(k,v,t)\,\mathrm dv$ 又由整个分布确定。

取 $f_0=n_0F$、$g(0,x,v)=a f_0(v)\cos x$，$a\ne0$。此时 $e(0,x)=-a n_0\sin x$，且 $f_0'(v)=-v f_0(v)$。因此初始的耦合项是 $a n_0v f_0(v)\sin x$，在 $v\ne0$ 且 $\sin x\ne0$ 时非零。若直接以同一初值做自由输运，左端 $\partial_t g+v\partial_xg$ 恒为零，便不能满足带场方程。Landau 阻尼关心自洽电场的衰减，需要分析包含第二项的动力学以及所取平衡和初始扰动，单独第一项的相消公式没有给出这种结论。

## 练习

<div data-mb-exercise="plasma-vlasov-homogeneous-drift">

**练习 3.1.** 设 $f(t,x,v)=n_0F(v-v_*)$，其中 $F$ 是第 3.2 节的归一化高斯、$v_*$ 为任意常数。求 $n,j,E$ 并验证这是平衡。用此例说明场方程 $\partial_t E=j-\langle j\rangle$ 中为何要减去平均流。

</div>

<div data-mb-exercise="plasma-vlasov-momentum">

**练习 3.2.** 用第二条矩方程证明 $\int_{\mathbb T}j\,\mathrm dx$ 守恒。需要明确用到周期性、背景均匀性与电场的哪一个规范条件。

</div>

<div data-mb-exercise="plasma-vlasov-weighted-energy-exchange">

**练习 3.3.** 在第 3.2 节初始分布中，将高斯平移量改为 $b\sin2x$，其余数据保持不变。求初始时刻 $\mathcal K$ 与 $\mathcal U$ 的变化率，并解释为何不能仅凭 $\sin x$ 和 $\sin2x$ 的正交性断定功率为零。

</div>

<div data-mb-exercise="plasma-vlasov-zero-initial-field">

**练习 3.4.** 在线性化系统中，取 $f_0=n_0F$，$g(0,x,v)=f_0(v)\tanh(v)\cos x$。证明初始电场为零，但电场的初始时间导数不是零。可先对线性化方程取零阶速度矩。

</div>

<div data-mb-exercise="plasma-vlasov-field-weights-high-modes">

**练习 3.5.** 设 $n-n_0=a\cos(kx)$，$k$ 是正整数，$0<|a|<n_0$。求满足周期约束的 $E$、场能和 $\int_{\mathbb T}(n-n_0)^2\,\mathrm dx$。固定 $a$ 让 $k$ 增大时，这两个二次量如何变化？场能变小是否足以说明密度扰动在 $L^2$ 中变小？

</div>
