# 第十八章　只给各方向的边长，能把凸图形拼回来吗

给一只凸多边形的每条边记下长度和外法向，却不告诉我们顶点在哪里。能否把这些数据排成闭合的一圈？若测量来自光滑轮廓，就换成把边界弧长分给各个法向；问题依然一样。第十三章从图形算出了这份测度，现在反过来从测度找图形。平面的好处在于方程是线性的：先找出闭合必须满足的两个条件，再用圆周上的二阶方程把每个方向的支撑线找回来。

## 18.1　闭合条件正是不能被平移改变的两个分量

仍写 $n_\theta=(\cos\theta,\sin\theta)$、$\tau_\theta=(-\sin\theta,\cos\theta)$，令 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$。对有限非负测度 $\mu$，记方向平衡条件为
$$
\int_{\mathbb T}n_\theta\,\mathrm d\mu(\theta)=0.
\tag{18.1}
$$
若 $\mu=\sum_j \ell_j\delta_{\theta_j}$ 记录凸多边形的各条边，第 $j$ 边按逆时针走的位移是 $\ell_j\tau_{\theta_j}$；式（18.1）等价于所有位移相加为零。对任意紧凸集 $K$，第十三章的 $S_K=h_K+h_K''$ 在 $\cos\theta,\sin\theta$ 上的作用均为零，因为这两个函数与其二阶导数相加为零，因而 $S_K$ 必满足（18.1）。

把图形平移向量 $a$，支撑函数只加 $a\cdot n_\theta$，而测度不变。为了比较不同数据恢复的图形，定义
$$
s(K)=\frac1\pi\int_0^{2\pi}h_K(\theta)n_\theta\,\mathrm d\theta.
\tag{18.2}
$$
这叫平面的 **Steiner 点**。本文用它选定位置：因为 $\int_0^{2\pi}n_\theta n_\theta^{\mathsf T}\,\mathrm d\theta=\pi I$，平移 $a$ 使 $s(K)$ 恰加 $a$。取 $s(K)=0$，等价于去掉支撑函数的两个一阶谐波。

## 18.2　平面的存在与唯一性

**定理 18.1（平面 Minkowski 恢复）。** 有限非负圆周测度 $\mu$ 是某个非空紧凸集的表面积测度，恰当它满足（18.1）。这样的图形仅差一个平移；存在唯一 $s(K)=0$ 的代表。若 $\mu=0$，它是单点；若 $\mu$ 非零且集中于一对相反方向，它是一条非退化线段；在其余情形下图形有内部。

**证明。** 平衡条件已从测度公式推出。为反向构造，取圆周核
$$
G(t)=\frac1{2\pi}+\frac1\pi\sum_{k=2}^\infty\frac{\cos(kt)}{1-k^2}.
\tag{18.3}
$$
系数绝对可和，所以 $G$ 是连续的周期函数。用光滑周期函数试验它的二阶导数，得到
$$
G''+G=\delta_0-\frac1\pi\cos t.
\tag{18.4}
$$
具体地，左右对常数、各 $\cos(kt)$ 与各 $\sin(kt)$ 的配对一致：算子 $1+\partial_t^2$ 给第 $k$ 个谐波乘 $1-k^2$，而右边正是点质量减去它的一阶谐波。任一光滑试验函数的 Fourier 级数连同其二阶导数一致收敛，故这等式在全部光滑试验上成立。

置 $h(\theta)=\int_{\mathbb T}G(\theta-\phi)\,\mathrm d\mu(\phi)$。这是连续函数；将（18.4）按 $\phi$ 平移、积分后，余项消失，因为
$$
\int_{\mathbb T}\cos(\theta-\phi)\,\mathrm d\mu(\phi)
=n_\theta\cdot\int_{\mathbb T}n_\phi\,\mathrm d\mu(\phi)=0.
$$
因此 $h+h''=\mu$。卷积没有一阶谐波，故 $h$ 自动满足归零条件。

下一步需要确认 $h$ 真是支撑函数，而不是任意的方程解。让 $\varphi_\epsilon$ 是非负光滑圆周平均核，全积分为一，支撑向 $0$ 缩小。则 $h_\epsilon=\varphi_\epsilon*h+\epsilon$ 一致趋于 $h$，且
$$
h_\epsilon+h_\epsilon''=(\varphi_\epsilon*\mu)+\epsilon>0.
$$
由引理 12.1，$h_\epsilon$ 各是支撑函数；引理 12.2 证明过支撑函数的一致极限仍是支撑函数。所以存在 $K$，且由第十三章的分布定义，$S_K=\mu$。任意另一个连续支撑函数与 $h$ 的差 $u$ 满足 $u+u''=0$，于是除第一谐波外所有 Fourier 系数都为零，故 $u=a\cdot n_\theta$。这正是平移。

若 $\mu=0$，所选代表的 $h=0$，是原点。对经过原点、半长 $r$、方向 $\tau_\alpha$ 的线段，支撑函数为 $r|\sin(\theta-\alpha)|$；在两处折点外它满足齐次方程，两处导数各上跳 $2r$，于是 $S_K=2r(\delta_\alpha+\delta_{\alpha+\pi})$。反之，集中于这两个方向的非零测度由平衡必等分两处质量，故由唯一性恢复为该方向的线段。平面紧凸集无内部只能是点或线段，因而已穷尽退化情形。$\square$

这里重建的输入是随外法向分配的长度，不是支撑线到原点的距离。平面证明用到了圆周上的线性方程；更高维的表面积测度问题不由同一方程解决。可将离散问题对照 [Minkowski 的原文](https://gdz.sub.uni-goettingen.de/id/PPN252457811_1897?tify=%7B%22pages%22%3A%5B210%5D%2C%22view%22%3A%22info%22%7D)，一般维数的定理见 [Schneider 的表面积测度章节](https://www.cambridge.org/core/books/abs/convex-bodies-the-brunnminkowski-theory/determination-by-area-measures-and-curvatures/9F9AEC08F1672A84CB57D27636791534)。

## 18.3　回到只给了有限条边的场合

**推论 18.2。** 设 $\ell_j>0$，$\theta_j$ 是有限个互异法向角。若 $\sum_j\ell_j n_{\theta_j}=0$，而这些方向不全在一个相反方向对内，则存在凸多边形，以这些角为外法向、以对应 $\ell_j$ 为边长。依逆时针次序排列法向后，把 $\ell_j\tau_{\theta_j}$ 依次作向量加法便给出它的顶点，整体起点可任取。

**证明。** 由定理 18.1 有一个内部非空的紧凸集 $K$。在相邻原子之间的角区间里，$h_K+h_K''=0$。这里 $h_K$ 连续；把 $-h_K$ 连续积分两次，再从 $h_K$ 减去所得函数，分布二阶导数为零，剩下一次函数。所以 $h_K$ 在这个区间是经典方程解，形为 $v\cdot n_\theta$。引理 12.1 的支撑点公式在该区间给同一个顶点 $v$。取各区间顶点的凸包，它在这些角度的支撑值已经等于 $h_K$，再由连续性补齐有限个原子角，故此凸包就是 $K$。根据命题 13.1，边的外法向和长度正是输入的原子所在角和质量，顶点的依次差为 $\ell_j\tau_{\theta_j}$。$\square$

例如，法向为 $(0,-1),(-1,0),(1,2)/\sqrt5$，权重为 $2,1,\sqrt5$，三份权重乘外法向之和为零。按绕圆周的次序把各位移接起来，可得顶点 $(0,0),(2,0),(0,1)$ 的直角三角形。将全部边长乘上同一因子，只会同倍放大图形；将各朝向分别测偏时，则需要下一章的误差估计。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**18.1** 设 $\mathrm d\mu=(R+\varepsilon\cos(k\theta))\,\mathrm d\theta$，其中 $k\ge2$ 为整数，$R>|\varepsilon|$。检查平衡，求归零支撑函数及凸集面积。

</div>

<div data-mb-exercise="ch18-ex02">

**18.2** 给出 $\delta_0+2\delta_{\pi/2}+\lambda\delta_\alpha$，其中 $\lambda>0$。怎样选 $\lambda,\alpha$ 才能成为表面积测度？写出一份恢复三角形的顶点，求面积。

</div>

<div data-mb-exercise="ch18-ex03">

**18.3** 对 $a,b\ge0$，什么时候 $a\delta_0+b\delta_\pi$ 可以实现？分别判断单点、线段或有内部的情形；若得到线段，给出方向和长度。

</div>

<div data-mb-exercise="ch18-ex04">

**18.4** 证明恢复的图形中心对称，恰当测度在 $\theta\mapsto\theta+\pi$ 下不变。若图形以某点 $p$ 为对称中心，求 $s(K)$。

</div>

<div data-mb-exercise="ch18-ex05">

**18.5** 设 $K_\mu,K_\nu$ 是归零的恢复图形。证明 $K_{\mu+\nu}=K_\mu+K_\nu$，且 $K_{c\mu}=cK_\mu$ 对 $c\ge0$ 成立。用两条互相垂直的线段给出一个有内部的例子。

</div>
