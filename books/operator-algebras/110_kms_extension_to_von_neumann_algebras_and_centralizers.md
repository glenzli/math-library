# 第一百一十章　热平衡态的中心化子就是不随时间改变的观测代数

在矩阵 Gibbs 态中，和密度矩阵对易的观测量可以在期望值内像迹那样移到乘积的另一侧。这个现象并不要求整个代数交换，也不意味着态本身是迹。上章将 KMS 态化为具有循环分离向量的表示，本章继续问：弱算子闭包以后，原来的热平衡关系是否仍然有效？由于弱闭包上的流一般只强连续，而不对每个观测量范数连续，不能直接照搬 C* 代数的解析元稠密性论证。需要重新建立强算子积分和有界解析逼近，才能证明中心化子恰等于模流（亦即原热时间流）的固定点代数。

## 110.1　强时间演化和有界卷积

设 $A$、$\alpha$、$\omega$ 满足第 109 章的条件，即 $\omega$ 为非零实逆温 $\beta$ 的 KMS 态，GNS 实现为 $(\pi,\mathcal H,\Omega)$。记 $M=\pi(A)''$，$U_t=e^{itL}$，定义

$$
\gamma_t(x)=U_txU_t^*\qquad(x\in M).
$$

因为 $U_t\pi(A)U_t^*=\pi(A)$，对任意算子求交换方，再求一次交换方，得 $U_tMU_t^*=M$。每个 $\gamma_t$ 是正规星自同构；对于固定 $x$ 和向量 $\xi$，$\gamma_t(x)\xi$ 随实 $t$ 范数连续（由 $U_t$、$U_t^*$ 强连续以及 $x$ 有界得到）。其伴随轨道也强连续。由 $U_t\Omega=\Omega$，向量态 $\phi(x)=\langle\Omega,x\Omega\rangle$ 不变；上一章已证明 $\phi$ 正规忠实。

令 $k\in L^1(\mathbb R)$，定义卷积

$$
x_k\xi=\int_{\mathbb R}k(s)\gamma_s(x)\xi\,ds\qquad(\xi\in\mathcal H).
$$

这是对向量的范数积分，而不是声称 $s\mapsto\gamma_s(x)$ 在算子范数中连续。由积分界得到 $x_k\in B(\mathcal H)$、$\|x_k\|\le\|k\|_1\|x\|$。对 $y\in M'$，$\gamma_s(x)y=y\gamma_s(x)$，积分后也交换，故 $x_k\in M$。从内积可检验 $(x_k)^*=(x^*)_{\bar k}$。

**命题 110.1（弱闭包中的整解析平滑）。** 令 $g_\varepsilon$ 为第 107 章的高斯核，$x_\varepsilon=x_{g_\varepsilon}$。则 $x_\varepsilon$ 的 $\gamma_t$ 实轨道存在范数全纯延拓

$$
\gamma_z(x_\varepsilon)=x_{k_{\varepsilon,z}},\qquad
k_{\varepsilon,z}(s)=\frac{e^{-(s-z)^2/\varepsilon^2}}{\sqrt\pi\,\varepsilon}.
$$

有 $\|\gamma_{r+iy}(x_\varepsilon)\|\le e^{y^2/\varepsilon^2}\|x\|$，且当 $\varepsilon\downarrow0$ 时 $x_\varepsilon\to x$ 为强星收敛，$\|x_\varepsilon\|\le\|x\|$。

**证明。** 对固定 $x$，$k\mapsto x_k$ 是从 $L^1$ 到 $M$ 的有界线性映射。高斯核在紧复域上可用可积函数控制差商和导数，故 $z\mapsto k_{\varepsilon,z}$ 在 $L^1$ 中整全纯。实移位的换元公式给所需实轨道；绝对值积分给范数界。对固定 $\xi$，

$$
\|(x_\varepsilon-x)\xi\|\le\int g_\varepsilon(s)\|(\gamma_s(x)-x)\xi\|\,ds.
$$

积分在零附近小，尾部由 $2\|x\|\|\xi\|$ 控制且随 $\varepsilon\downarrow0$ 趋零。由于 $g_\varepsilon$ 为实核，伴随同理。这证明强星逼近。证毕。

整解析元素仍构成星子代数，且复时间关系与命题 107.2 完全一样：当实轨道整延拓存在时，乘法、共轭参数后取星、以及复移位群律的证明都只依赖有界实自同构和解析唯一性。这里整解析元素一般不范数稠密于整个 $M$，但命题 110.1 证明它们在有界强星意义下稠密。

## 110.2　网的收敛怎样传过复高斯积分

**命题 110.2（有界强星网的平滑连续性）。** 若网 $x_j\in M$ 一致有界并强星收敛到 $x$，则对任意固定 $\varepsilon>0,z\in\mathbb C$，

$$
\gamma_z((x_j)_\varepsilon)\longrightarrow\gamma_z(x_\varepsilon)
$$

为强星收敛，且这些平滑值一致有界。

**证明。** 不能只援引对可数序列的支配收敛定理给任意网。固定 $\xi$ 和紧区间 $[-R,R]$。由于 $s\mapsto U_s^*\xi$ 范数连续，其像为紧集。均匀有界的算子网 $x_j-x$ 强趋零，因而在该紧集上一致趋零：用有限半径小球覆盖，取一个足够大的共同网指标控制各中心，再利用一致算子范数界控制余项。于是 $\|(\gamma_s(x_j)-\gamma_s(x))\xi\|=\|(x_j-x)U_s^*\xi\|$ 在 $[-R,R]$ 上一致趋零。乘以可积核后在紧区间取极限，外部尾积分则由一致范数界任意压小。伴随由 $x_j^*\to x^*$ 和共轭核应用相同论证。平滑算子范数的整体界来自 $L^1$ 核的范数。证毕。

这个引理的意义在于，Kaplansky 稠密定理提供的是网；即便 $\mathcal H$ 不可分，也无需把全空间偷换成可数个向量上的收敛。

## 110.3　热平衡公式延拓到弱闭包

**定理 110.3（GNS 弱闭包仍满足 KMS 关系）。** 对 $\gamma$ 的任意范数整解析元素 $x\in M$ 以及任意 $y\in M$，

$$
\phi(xy)=\phi(y\gamma_{i\beta}(x)).
\tag{110.1}
$$

**证明。** 先对 $x=\pi(a_\varepsilon)$，其中 $a\in A$，$a_\varepsilon$ 是原流的高斯平滑元素。表示 $\pi$ 与范数积分及其实轨道相容，由解析唯一性也与解析平移相容。所以当 $y=\pi(b)$ 时 (110.1) 由原 KMS 公式得到（第二因子可以任意 $b\in A$）。

固定此 $x$，用 Kaplansky 有界强星网将 $y$ 逼近到任意 $M$ 元素。乘积两侧只需对固定向量 $\Omega$ 的强极限，故得到任意 $y$ 的等式。接下来取任意 $x_0\in M$，用一致有界的 $\pi(a_j)$ 强星逼近 $x_0$。命题 110.2 表明 $(\pi(a_j))_\varepsilon=\pi((a_j)_\varepsilon)$ 以及对应的 $i\beta$ 时间平移都强星趋向相应的 $x_0$ 平滑值。因此 (110.1) 对 $x=(x_0)_\varepsilon$ 和任意 $y$ 成立。

最后若 $x_0$ 为整解析元，其轨道范数连续，故 $x=(x_0)_\varepsilon\to x_0$ 在范数中成立。解析移位与有界卷积交换（同第 108 章，借助 $z\mapsto(\gamma_z(x_0))_\varepsilon$ 的全纯性），所以 $\gamma_{i\beta}((x_0)_\varepsilon)=(\gamma_{i\beta}(x_0))_\varepsilon\to\gamma_{i\beta}(x_0)$ 同为范数收敛。两侧取极限即得全结论。证毕。

这一证明没有假定 $\pi$ 忠实，也没有假定全 von Neumann 代数的轨道范数连续。原态是否忠实由前章的双边理想决定，而弱闭包上的向量态已经忠实。

## 110.4　中心化子与固定点的等价

定义态 $\phi$ 的中心化子

$$
M_\phi=\{x\in M:\phi(xy)=\phi(yx)\text{ 对所有 }y\in M\}.
$$

中心化子不是中心：它要求在态取值后交换，而不是算子乘积本来相等。

**定理 110.4（中心化子定理）。** 有

$$
M_\phi=M^\gamma=\{x\in M:\gamma_t(x)=x\text{ 对所有 }t\in\mathbb R\}.
$$

因此 $M_\phi$ 是含幺 von Neumann 子代数，且 $\phi|_{M_\phi}$ 为正规忠实迹。根据上章的时间比例，$M^\gamma$ 也恰为模幺正群 $\operatorname{Ad}\Delta^{it}$ 的固定点代数。

**证明。** 若 $x$ 为固定点，其轨道由常值函数整延拓，文中 (110.1) 直接给出 $\phi(xy)=\phi(yx)$，故 $M^\gamma\subset M_\phi$。

反向先取 $x\in M_\phi$ 且整解析。由 (110.1)，

$$
\phi(y(\gamma_{i\beta}(x)-x))=0\qquad(y\in M).
$$

令 $d=\gamma_{i\beta}(x)-x$，取 $y=d^*$，以 $\phi$ 忠实性推出 $d=0$。因此整函数 $F(z)=\gamma_z(x)$ 具有虚周期 $i\beta$，因为复流群律给 $F(z+i\beta)=\gamma_z(\gamma_{i\beta}(x))=F(z)$。实时间等距且虚方向的紧区间上范数有界，故 $F$ 在整个复平面范数有界。对任意连续线性泛函应用 Liouville 定理并用泛函分离点，知 $F$ 常值，$x$ 为固定点。

一般 $x\in M_\phi$。由态的不变性，

$$
\phi(\gamma_s(x)y)=\phi(x\gamma_{-s}(y))
=\phi(\gamma_{-s}(y)x)=\phi(y\gamma_s(x)).
$$

故每个 $\gamma_s(x)$ 都在中心化子，且将这一等式对高斯核积分（向量泛函与乘法可移入积分）得 $x_\varepsilon\in M_\phi$。这些元整解析，已证明为固定点；而 $x_\varepsilon\to x$ 强星，固定点集合强闭（$\gamma_t$ 保强收敛），故 $x$ 固定。于是等价成立。固定点是星子代数且弱算子闭，于是为 von Neumann 子代数；态限制为迹是中心化子定义的直接结果，正规与忠实性也保留。最后 $\Delta^{it}$ 的时间参数为 $-\beta t$，因 $\beta\ne0$ 它扫过全实轴。证毕。

对于矩阵 Gibbs 态，中心化子由与 $H$ 对易的全部矩阵组成。若 $H$ 有重特征值，对应重特征块可任意取矩阵，通常远大于全矩阵代数的标量中心。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十章)

<div data-mb-exercise="ch110-ex01">

**练习 110.1（卷积的星运算）。** 对任意复核 $k\in L^1(\mathbb R)$，证明 $(x_k)^*=(x^*)_{\bar k}$。若 $k$ 为非负实函数且积分为一，证明 $x\mapsto x_k$ 是含幺完全正映射。

</div>

<div data-mb-exercise="ch110-ex02">

**练习 110.2（紧集上的强收敛）。** 设有界算子网 $T_j$ 强收敛为零且 $\sup_j\|T_j\|\le C$。证明对任意范数紧集 $K\subset\mathcal H$，$\sup_{\xi\in K}\|T_j\xi\|\to0$。说明缺乏一致有界性时此论证在哪一步失效。

</div>

<div data-mb-exercise="ch110-ex03">

**练习 110.3（重能级上的中心化子）。** 令 $H=\operatorname{diag}(0,0,1)$、$\beta=\log2$。求 Gibbs 态中心化子的块形式、态在各块上的总权，并给出两个互不对易的中心化子元素。

</div>

<div data-mb-exercise="ch110-ex04">

**练习 110.4（固定点的迹未必延到全代数）。** 取 $H=\operatorname{diag}(0,1)$、$\beta=\log3$，找出 $a,b$ 使 $\phi(ab)\ne\phi(ba)$，再验证限制到中心化子上为迹。

</div>

<div data-mb-exercise="ch110-ex05">

**练习 110.5（温度为零时的失败）。** 在 $C(\mathbb T)$ 的圆周平移上取 Haar 态。证明它忠实且不变，在零逆温为 KMS 态，然而其中心化子不是流的固定代数。指出定理 110.4 的哪一步不再成立。

</div>
