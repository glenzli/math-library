# 第一百七十章　平衡 Dyson OU 半群的 Hermite 行列式基与精确谱隙

第 165 章证明了复 Hermitian 束缚 Dyson 过程的转移密度是一个 Ornstein–Uhlenbeck 单点转移行列式乘 Vandermonde 比值，第 166 章又用同步耦合得到平衡收缩。对于 $\beta=2$，我们可以利用这个行列式结构构造完整的平衡 $L^2$ 特征基，精确分辨不同谱统计的指数衰减速率。这样，原本带有奇异漂移的多粒子过程可由熟悉的一维 Hermite 模式求解。

## 170.1　一维 OU 的正交模式

取标准 Gaussian 概率测度 $\gamma(dx)=(2\pi)^{-1/2}e^{-x^2/2}dx$。本章使用第 165 章的未除以 $\sqrt n$ 的谱坐标。概率型 Hermite 多项式 $H_k$ 定义为
$$
e^{xs-s^2/2}=\sum_{k=0}^\infty H_k(x)\frac{s^k}{k!},
\qquad \varphi_k=H_k/\sqrt{k!}.
$$
由生成函数对 $s$ 求导，逐项比较系数，$H_0=1,H_1=x$，且有
$$
x\varphi_k(x)=\sqrt{k+1}\varphi_{k+1}(x)+\sqrt k\varphi_{k-1}(x),
\qquad \varphi_{-1}=0.
\tag{170.1}
$$
对标准正态变量 $Z$，两个生成函数的乘积期望等于 $e^{st}$，所以比较系数有 $\int H_k H_l\,d\gamma=\mathbf1_{k=l}k!$。这里在生成函数参数有界的复邻域内，由 Gaussian 指数矩可合法对积分求导。另由递推，$H_k$ 是首一的 $k$ 次多项式。

**引理 170.1（一维完备正交基与半群特征值）。** $\{\varphi_k:k\ge0\}$ 是 $L^2(\gamma)$ 的正交归一基。对于方程 $dY=dB-Ydt/2$ 的标量半群 $T_t$，
$$
T_t\varphi_k=e^{-kt/2}\varphi_k.
\tag{170.2}
$$

**证明。** 已验证正交归一。设 $f\in L^2(\gamma)$ 与所有 $H_k$ 正交，则也与所有多项式正交。函数 $F(s)=\int f(x)e^{sx}\gamma(dx)$ 在整个复平面解析，因为 Cauchy–Schwarz 与 Gaussian 指数矩保证在每个有界参数集上，任意阶含 $x^j$ 的导数被可积函数控制。其在零处各阶导数都为零，所以 $F=0$；特别 $F(it)=0$ 对所有实 $t$ 成立。这是有限复测度 $f\gamma$ 的 Fourier 变换，由 Fourier 唯一性知 $f=0$ 几乎处处。因此完备。对特征函数，标量显式解 $Y_t=e^{-t/2}x+\sqrt{1-e^{-t}}Z$ 给
$E_x e^{sY_t-s^2/2}=\exp(e^{-t/2}xs-e^{-t}s^2/2)$，依次读取两侧生成函数系数即为 (170.2)。证毕。

## 170.2　多粒子的反对称行列式基

令 $\mathcal C_n=\{x_1<\cdots<x_n\}$，$d=n(n-1)/2$、$h(x)=\prod_{i<j}(x_j-x_i)$。对严格递增非负整数列 $K=(k_1<\cdots<k_n)$，定义
$$
D_K(x)=\det[\varphi_{k_j}(x_i)]_{1\le i,j\le n}.
$$
令 $K_0=(0,1,\ldots,n-1)$，由每列的首一多项式结构，
$$
D_0(x):=D_{K_0}(x)=h(x)/\sqrt{\prod_{k=0}^{n-1}k!}.
\tag{170.3}
$$
所以在序室 $D_0$ 严格正，且非负平衡概率测度写为 $d\pi(x)=D_0(x)^2\prod_i\gamma(dx_i)$（仅在序室积分）。归一性和下面的正交性一起得到证明。

**命题 170.2（行列式基）。** 全部 $D_K$ 在 $L^2(\mathcal C_n,\gamma^{\otimes n})$ 中组成完备正交归一基，其中 $\gamma^{\otimes n}$ 限制于序室，不用再乘 $n!$。

**证明。** 两行列式的乘积是对称函数，但各个行列式自身是反对称函数。把全空间划分为 $n!$ 个置换序室（碰撞平面零测），得
$$
\int_{\mathcal C_n}D_K(x)D_L(x)\prod_i\gamma(dx_i)
=\frac1{n!}\int_{\mathbb R^n}D_KD_L\,d\gamma^{\otimes n}.
$$
全空间积分展开两个行列式后用一维正交性，得到 $n!\det[\langle\varphi_{k_i},\varphi_{l_j}\rangle]_{i,j}$，只在两有序指标列完全相同时为 $n!$。这给归一正交。特别 $D_0$ 的序室平方积分为一。

为证明完备性，把序室 $L^2$ 函数延伸为全空间的反对称函数，除以 $\sqrt{n!}$ 后范数不变。由引理 170.1，一维正交基的张量积在全空间 $L^2(\gamma^{\otimes n})$ 完备（可先对有限线性组合的乘积函数利用各维完备性，再用这些乘积函数的稠密性）。对任意张量基元素作反对称投影 $\frac1{n!}\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)f(x_{\sigma(1)},\ldots,x_{\sigma(n)})$，有重复指标则为零，否则就是某个 $D_K$ 的常数倍。故全空间反对称子空间由这些行列式闭张成，还原至序室即得结论。证毕。

## 170.3　多粒子 Dyson 半群的精确谱

设 $P_t$ 为第 165 章的 $\beta=2$ 束缚 Dyson 半群，平衡概率测度即 $\pi$。定义
$$
F_K(x)=\frac{D_K(x)}{D_0(x)},\qquad E_K=\sum_{j=1}^n k_j-d .
\tag{170.4}
$$
因 $k_j\ge j-1$，$E_K$ 是非负整数，等于零当且仅当 $K=K_0$。比值即使在接近碰撞平面时也属于 $L^2(\pi)$，因为其平方乘 $D_0^2$ 恰为 $D_K^2$；无需用可能发散的逐点倒数去估计该范数。

**定理 170.3（Dyson OU 半群的完备特征分解）。** $F_K$ 构成 $L^2(\pi)$ 的正交归一基，并有
$$
P_tF_K=e^{-E_Kt/2}F_K.
\tag{170.5}
$$
因而对任意 $f\in L^2(\pi)$，
$$
\|P_tf-\pi(f)\|_{L^2(\pi)}\le e^{-t/2}\|f-\pi(f)\|_{L^2(\pi)}.
\tag{170.6}
$$

**证明。** 将函数乘以 $D_0$ 是从 $L^2(\pi)$ 到 $L^2(\mathcal C_n,\gamma^{\otimes n})$ 的酉变换，逆为除以处处正的 $D_0$。命题 170.2 给出第一条完备性。对半群公式，按 (165.5) 及 (170.3)，
$$
(P_t F_K)(x)=\frac{e^{dt/2}}{D_0(x)}
\int_{\mathcal C_n}\det[p_t^{\rm OU}(x_i,y_j)]D_K(y)dy.
$$
在整个积分区域，两个因子乘积对 $y$ 的置换不变。扩至全空间再除以 $n!$，行列式的每个置换项都给对 $D_K$ 的独立 OU 积分（反对称符号恰抵消），故这个积分等于 $(T_t^{\otimes n}D_K)(x)$。使用生成行列式的逐列一维 (170.2)，得到 $e^{-t\sum_j k_j/2}D_K(x)$。合并指数得 (170.5)。这些积分均存在，因为 $D_K$ 是有限次多项式，且 OU 核为 Gaussian。对一般 $L^2$ 函数，平衡不变性和 Jensen 不等式使 $P_t$ 为 $L^2$ 收缩算子；由完备基展开可将此特征式延拓至整个 $L^2$。常数函数是 $F_{K_0}=1$，其他项均 $E_K\ge1$，所以 Parseval 即给 (170.6)。证毕。

最小非零 $E_K=1$ 的指标只能是 $(0,1,\ldots,n-2,n)$，因为若 $k_j>j-1$ 且 $j<n$，则后续严格递增迫使至少两个指标产生正位移。这个唯一的一阶模式正是归一化迹 $\sum_i x_i/\sqrt n$（见习题 170.3）。因此谱隙恰为 $1/2$，而不是仅有一个下界。下章利用同样的特征基位移判断线性谱统计究竟占据哪些更快的衰减模式。

## 170.4　Poincaré 不等式

**推论 170.4（平衡方差与 Dirichlet 能量）。** 对序室内光滑紧支撑的实函数 $f$，
$$
\operatorname{Var}_\pi f\le \int_{\mathcal C_n}|\nabla f|^2d\pi.
\tag{170.7}
$$

**证明。** 在序室内部生成元为 $\mathcal L f=\frac12\Delta f+\nabla\log D_0\cdot\nabla f-\frac12x\cdot\nabla f$。紧支撑排除了碰撞边界，分部积分给 $-\langle f,\mathcal L f\rangle=\frac12\int|\nabla f|^2d\pi$（也可由 (166.3) 取 $\beta=2$）。Itô 公式对这个有界紧支撑 $f$ 及有界 $\mathcal L f$ 给 $P_tf-f=\int_0^t P_s\mathcal L f\,ds$；在 $L^2(\pi)$ 中 $P_s$ 强连续（由 (170.5) 的完备展开和支配收敛），故生成元导数确为 $\mathcal L f$。用 (170.5) 的特征展开计算该内积，得到
$$
-\langle f,\mathcal L f\rangle
=\sum_{K\ne K_0}\frac{E_K}{2}|\langle f,F_K\rangle|^2\ge\frac12\operatorname{Var}_\pi f.
$$
等式可由 $t\downarrow0$ 取差商内积，并用单调收敛（$(1-e^{-at})/t\uparrow a$）合法得到。合并即证。证毕。

归一化迹平衡方差为一且梯度规范平方恒为一，说明其在自然的有限能量函数类中达到等号；上面的推论直接证明的是光滑紧支撑函数，对于迹本身则可直接核对这个方差与梯度等式。本章不把谱隙直接解释成任意初值分布的全变差收敛速度：一个确定性初值不是平衡测度的 $L^2$ 密度。

## 习题

[查看本章题解](SOLUTIONS.md#第一百七十章)

<div data-mb-exercise="ch170-ex01">

**习题 170.1。** 写出 $\varphi_0,\varphi_1,\varphi_2,\varphi_3$，用一维 OU 显式转移直接核对 $\varphi_2$ 的特征值。

</div>

<div data-mb-exercise="ch170-ex02">

**习题 170.2。** 取 $n=2$，显式计算 $D_0$ 与 $D_{(0,2)}$，核对 $F_{(0,2)}$ 的平衡均值、范数及半群特征值。

</div>

<div data-mb-exercise="ch170-ex03">

**习题 170.3。** 对任意 $n$，利用递推 (170.1) 和乘以迹的行列式逐列展开证明 $F_{(0,1,\ldots,n-2,n)}=\sum_i x_i/\sqrt n$。

</div>

<div data-mb-exercise="ch170-ex04">

**习题 170.4。** 对 $n\ge2$，找出所有满足 $E_K=2$ 的指标列并分别写出衰减因子。与 $n=1$ 的情况比较。

</div>

<div data-mb-exercise="ch170-ex05">

**习题 170.5。** 设 $f$ 为实平衡 $L^2$ 函数，且与常数和归一化迹都正交。证明其半群范数以至少 $e^{-t}$ 的速率衰减，并解释这一结论为何比 (170.6) 强。

</div>
