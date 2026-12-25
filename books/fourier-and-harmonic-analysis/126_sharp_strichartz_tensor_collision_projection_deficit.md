# 第一百二十六章 锐利 Strichartz 不等式的张量碰撞投影与精确亏损恒等式

第94章及第123章通过圆形卷积纤维得到一维六次、二维四次抛物面延拓的尖锐常数。本章不再仅估计纤维上的 Cauchy–Schwarz 亏损，而将这一步精确表达为 Hilbert 空间正交投影。这样等号条件可以改写为张量在一族线性正交变换下的不变性。下一章将使用此形式证明全部非零极值均为 Gaussian。

## 126.1 两个临界整数情形的统一坐标

设参数维数与张量次数 $(n,k)$ 取 $(1,3)$ 或 $(2,2)$，因而 $n(k-1)=2$。沿用非单位 Fourier 规范，定义抛物面延拓

$$
Eg(x,t)=\int_{\mathbb R^n}e^{i(x\cdot\xi+t|\xi|^2)}g(\xi)d\xi .
$$

对 $k$ 个频率 $u=(\xi_1,\ldots,\xi_k)\in(\mathbb R^n)^k$，记总动量和能量为

$$
\zeta=\sum_{j=1}^k\xi_j,\qquad s=\sum_{j=1}^k|\xi_j|^2.
$$

将张量频率空间正交拆分为对角子空间 $\{(\xi,\ldots,\xi)\}$ 及其正交补 $\{\sum_j\xi_j=0\}$。对角坐标取 $\sigma=\zeta/\sqrt k\in\mathbb R^n$；正交补维数恰为二，固定其一组正交基，用 $v\in\mathbb R^2$ 表示剩余坐标。此变换整体正交，所以 $\prod_jd\xi_j=d\sigma\,dv=k^{-n/2}d\zeta\,dv$。总能量变为

$$
s=|\zeta|^2/k+|v|^2.
$$

因此在固定总动量、总能量后，除了临界的半径零纤维外，频率组构成一个圆，其角坐标由 $v=r\omega(\theta)$ 给出。坐标选择不会影响下文的圆均值，因为不同正交基只把圆作旋转或反射。

## 126.2 圆旋转平均是正交投影

设 $\mathscr H=L^2((\mathbb R^n)^k)$。令 $Q_\theta$ 是在 $(\sigma,v)$ 坐标中保持 $\sigma$、将 $v$ 旋转角 $\theta$ 的正交变换；对 $F\in\mathscr H$ 定义 $U_\theta F=F\circ Q_\theta$。它是酉算子，且在 $\theta$ 上强连续：对连续紧支撑函数由支配收敛显然成立，再由酉性及此类函数在 $L^2$ 中稠密推广。定义 Bochner 积分

$$
PF=\frac1{2\pi}\int_0^{2\pi} U_\theta F\,d\theta .
$$

这是有界算子 $\|P\|\le1$。旋转的群律及角周期性给 $U_\alpha P=P$，因此 $P^2=P$。又 $U_\theta^*=U_{-\theta}$，故积分给 $P^*=P$。所以 $P$ 为正交投影，其值域就是全部在这些旋转下不变的 $L^2$ 函数：投影后不变，反过来若 $U_\theta F=F$ 对所有 $\theta$ 成立，则 $PF=F$。

利用 Polar 坐标和 Fubini 也可把投影写为固定 $(\zeta,r)$ 的圆均值，即

$$
PF(\zeta,r,\varphi)=\frac1{2\pi}\int_0^{2\pi}F(\zeta,r,\theta)d\theta
$$

在几乎所有 $(\zeta,r,\varphi)$ 上成立。该公式先在连续紧支撑函数上可直接观察，再由收缩性传到一般 $L^2$（也可直接对几乎处处平方可积的角纤维定义）。半径零的坐标退化集合在全频率空间中零测，不会影响投影。

## 126.3 延拓乘积的精确平方范数

先取 Schwartz 函数 $g_j\in L^2(\mathbb R^n)$，令 $F(u)=\prod_{j=1}^k g_j(\xi_j)$。令 $G$ 为该带符号或复密度通过 $(\zeta,s)$ 映射推前的 Lebesgue 密度。由第1节换元，并使用 $dv=r\,dr\,d\theta$、$ds=2r\,dr$，对几乎处处 $s>|\zeta|^2/k$ 得

$$
G(\zeta,s)=\frac{k^{-n/2}}2\int_0^{2\pi}F(\zeta,r,\theta)d\theta
=C_{n,k}PF(\zeta,r),
\quad C_{n,k}=\pi k^{-n/2}.
$$

在 $s<|\zeta|^2/k$ 时密度为零，边界没有原子。严谨地说，此等式可先对紧支撑连续测试函数，从原频率积分换元证明，因 $F$ 可积而合法。对模平方的圆平均也用同一换元，即

$$
\|PF\|_{\mathscr H}^2=C_{n,k}
\int_{\mathbb R^n}\int_{|\zeta|^2/k}^\infty
|PF(\zeta,r)|^2\,ds\,d\zeta .
$$

所以 $\|G\|_2^2=C_{n,k}\|PF\|_{\mathscr H}^2$。还因 Schwartz 输入的张量可积，$G$ 可积。原延拓乘积为 $G$ 的正号 Fourier 积分；用 $n+1$ 维非单位 Plancherel 得

$$
\boxed{
\left\|\prod_{j=1}^k Eg_j\right\|_{L^2(\mathbb R^{n+1})}^2
=(2\pi)^{n+1} C_{n,k}\|P(g_1\otimes\cdots\otimes g_k)\|_{\mathscr H}^2 .
}
$$

因此由投影收缩性得到乘积估计。令各个 $g_j=g$，记 $A_{n,k}=(2\pi)^{n+1}C_{n,k}$，则

$$
\|Eg\|_{2k}^{2k}\le A_{n,k}\|g\|_2^{2k}.
$$

两个情形常数分别为 $A_{1,3}=4\pi^3/\sqrt3$、$A_{2,2}=4\pi^4$，符合先前的尖锐估计。Gaussian $g(\xi)=e^{-a|\xi|^2}$（$a>0$）的张量 $F=e^{-as}$ 已在旋转下不变，所以此处取等，常数确为最优。

## 126.4 对全部平方可积输入的亏损恒等式

上述乘积恒等式延伸到任意 $g_j\in L^2$。证明：先用对角估计把 $E$ 从稠密的 Schwartz 类连续延拓到 $L^{2k}$，然后对每个 $g_j$ 分别取 Schwartz 逼近。由 Hölder 和有限乘积的望远镜展开，

$$
\left\|\prod_j Eg_{j,m}-\prod_j Eg_j\right\|_2
\le\sum_i \|E(g_{i,m}-g_i)\|_{2k}
\prod_{j<i}\|Eg_{j,m}\|_{2k}\prod_{j>i}\|Eg_j\|_{2k},
$$

右侧趋零。张量积在 $\mathscr H$ 中也收敛，因为各单项张量的平方范数恰是各因子平方范数的积，同样望远镜求差即可。$P$ 有界，于是取极限得到原恒等式。这里一般 $L^2$ 输入的延拓用范数连续性定义，不假定其逐点积分绝对收敛。

对角情形的尖锐亏损因此具有精确表达

$$
\boxed{\mathcal D(g):=A_{n,k}\|g\|_2^{2k}-\|Eg\|_{2k}^{2k}
=A_{n,k}\|(I-P)g^{\otimes k}\|_{\mathscr H}^2 .}
$$

这是正交投影的勾股定理，不是另一个上界。特别等号成立当且仅当 $g^{\otimes k}$ 在所有圆旋转下以 $L^2$ 意义不变；这个条件比直接只知道函数某些积分相等更有结构。混合输入的乘积估计也有类似的精确亏损，只需把 $g^{\otimes k}$ 替换成 $\bigotimes_jg_j$。

还可将亏损写成相对旋转的平均差。对任意 $F\in\mathscr H$，酉性给

$$
\frac1{2\pi}\int_0^{2\pi}\|U_\theta F-F\|^2d\theta
=2\|F\|^2-2\operatorname{Re}\langle PF,F\rangle
=2\|(I-P)F\|^2.
$$

从而

$$
\mathcal D(g)=\frac{A_{n,k}}{4\pi}
\int_0^{2\pi}\|U_\theta g^{\otimes k}-g^{\otimes k}\|^2d\theta .
$$

若 $\|g\|_2=1$ 且 $\|Eg\|_{2k}^{2k}$ 接近尖锐值，这说明其张量在均方意义下接近碰撞旋转不变；尚未给出 $g$ 本身到 Gaussian 族的定量距离不等式。

## 126.5 何以出现复 Gaussian 与基本对称性

取 $g(\xi)=C\exp(-a|\xi|^2+b\cdot\xi)$，参数 $C\ne0$、$a\in\mathbb C$ 满足 $\operatorname{Re}a>0$、$b\in\mathbb C^n$，其中点积是复系数与实变量的双线性点积。它属于 $L^2$，且

$$
g^{\otimes k}(u)=C^k\exp(-as+b\cdot\zeta).
$$

这一表达只依赖被保留的总动量和总能量，故在全部 $Q_\theta$ 下不变，亏损零。它包含相位、调制、频率平移以及 Gaussian 尺度和二次相位变化等常用对称。

例如对任意实 $r$、实向量 $b_0$、实常数 $t_0$，用 $e^{i(r+b_0\cdot\xi+t_0|\xi|^2)}$ 乘 $g$，张量只增加一个模长一的、关于 $(\zeta,s)$ 的函数，因此投影与该乘法交换，$\|g\|_2$ 和 $\mathcal D(g)$ 不变。频率平移 $g(\xi-a_0)$ 使全体 $\xi_j$ 同时平移 $a_0$，仅改变中心坐标，正交补中的 $v$ 不变；故同样保持亏损。尺度 $g_\lambda(\xi)=\lambda^{-n/2}g(\xi/\lambda)$ 在张量空间表现为酉的整体伸缩，与正交旋转交换，也保持亏损。

这些对称性解释为何全体复 Gaussian 具有那么多参数。但要证明没有其他极值，需要从一般可测的 $L^2$ 张量旋转不变性反推因子结构，尤其处理未知的零点和复相位；下一章将给出这一反推的完整证明。

## 习题

<div data-mb-exercise="ch126-ex01">

在 $(n,k)=(1,3)$ 和 $(2,2)$ 两种情形构造中心和相对正交坐标，核对总能量、体积 Jacobian 与卷积圆密度常数。

</div>

<div data-mb-exercise="ch126-ex02">

证明旋转均值为 $L^2$ 正交投影，并求其值域及平均旋转差公式。

</div>

<div data-mb-exercise="ch126-ex03">

推导混合延拓乘积与张量投影的精确范数恒等式，并说明如何传递到全部 $L^2$ 输入。

</div>

<div data-mb-exercise="ch126-ex04">

求两种临界情形的尖锐常数、亏损投影恒等式及同角平均旋转差表达。解释等号与碰撞旋转不变的等价性。

</div>

<div data-mb-exercise="ch126-ex05">

证明全体可积复 Gaussian 取等，并验证频率平移、尺度和线性及二次相位变换都保持亏损。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十六章)
