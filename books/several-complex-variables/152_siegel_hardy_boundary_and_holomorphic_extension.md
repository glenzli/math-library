# 第一百五十二章　Siegel 上半域的 Hardy 边界值与全纯延拓

在 Heisenberg 边界模型中，平方可积 CR 函数的横向 Fourier 频谱只位于正频轴，而每个正频率的函数系数属于 Fock 空间。这个事实不仅能用来描述边界投影，还能构造域内的全纯函数，并给出其边界值的等距对应。本章建立 Siegel 上半域的 Hardy 空间与 $L^2$ CR 边界空间的准确联系。

## 152.1　平行切片与 Hardy 范数

设
$$
                          \mathcal U=\{(z,w)\in\mathbb C^m\times\mathbb C:
                                                    \operatorname{Im}w>|z|^2\},
                                  \qquad m\ge1.
$$
令 $r=\operatorname{Im}w-|z|^2>0$，对域内全纯函数 $F$，定义其平行边界切片
$$
                   F_r(z,t)=F(z,t+i(|z|^2+r)).
$$
这里 $r$ 是向内的虚部增量而非第 149 章取负的边界定义函数。使用边界坐标上的 Lebesgue 测度 $dV(z)dt$，定义
$$
                     H^2(\mathcal U)=\left\{F\in\mathcal O(\mathcal U):
                        \|F\|_{H^2}^2=\sup_{r>0}\|F_r\|_{L^2}^2<\infty\right\}.
\tag{152.1}
$$
这个选择的边界测度是 Heisenberg 坐标测度，并非从环境 Euclidean 度量诱导的表面面积密度；本章所有常数和等距性均用 (152.1) 的规范。

因 $F$ 全纯，链式法则给每个切片的 CR 方程
$$
                 (\partial_{\bar z_j}-iz_j\partial_t) F_r=0.
$$
具体地 $\partial_{\bar z_j}F_r=i z_j F_w$，且 $\partial_tF_r=F_w$，两项抵消。同时
$$
                                \partial_rF_r=i\partial_tF_r .
\tag{152.2}
$$
对 $t$ 作 Fourier 变换，两类方程分别化为
$$
                    (\partial_{\bar z_j}+\lambda z_j)\widehat F_r=0,
                         \qquad\partial_r\widehat F_r=-\lambda\widehat F_r .
\tag{152.3}
$$
在第二式中，正频率沿域内方向指数衰减，与半平面上的经典 Hardy 理论相同。

## 152.2　从边界 CR 函数构造全纯延拓

取弱 CR 边界函数 $f\in L^2(\mathbb C^m\times\mathbb R)$，即各 $\bar L_j f=0$ 在分布意义成立。根据第 149.3–149.4 节的 Fourier–Fock 描述，$\widehat f(\cdot,\lambda)$ 几乎处处为零（当 $\lambda\le0$），当 $\lambda>0$ 时具有形式
$$
             g_\lambda(z)=\widehat f(z,\lambda)
                        =e^{-\lambda|z|^2}h_\lambda(z),
                 \qquad h_\lambda\in\mathcal F^2_{2\lambda},
\tag{152.4}
$$
其中 $\mathcal F^2_{2\lambda}$ 为整函数在权 $e^{-2\lambda|z|^2}$ 下的 Fock 空间。此处用权重乘子将无权 CR 模式与加权整函数等距识别，即 $\|g_\lambda\|_z=\|h_\lambda\|_{\mathcal F^2_{2\lambda}}$。Fock 再生核和 Cauchy–Schwarz 给
$$
                        |h_\lambda(z)|\le
                             (2\lambda/\pi)^{m/2}e^{\lambda|z|^2}
                                                \|g_\lambda\|_z .
\tag{152.5}
$$
这一界来自核的对角值 $K_\lambda(z,z)=(2\lambda/\pi)^m e^{2\lambda|z|^2}$ 的平方根。可取由 Fock 再生积分确定的唯一整函数代表；其对 $\lambda$ 的可测性可从核积分的截断与极限得到。

定义
$$
                 F(z,w)=\frac1{2\pi}\int_0^\infty e^{i\lambda w}
                                                     h_\lambda(z)\,d\lambda .
\tag{152.6}
$$
在任意域内紧集上，$r\ge r_0>0$，(152.5) 给被积绝对值上界
$$
                           (2\lambda/\pi)^{m/2}
                                     e^{-\lambda r_0}\|g_\lambda\|_z .
$$
它在 $\lambda$ 上可积，因为 Plancherel 给 $\int_0^\infty\|g_\lambda\|_z^2d\lambda=2\pi\|f\|^2$，而 $\lambda^m e^{-2\lambda r_0}$ 可积。故 (152.6) 在紧集上一致绝对收敛。每一频率的被积项关于 $(z,w)$ 全纯；由局部统一的可积支配，可以用坐标复圆周积分和 Fubini 验证 Cauchy 公式，或逐坐标用 Morera 再用分别全纯定理，得到 $F$ 在 $\mathcal U$ 全纯。

在高度 $r$ 的切片，(152.6) 为
$$
                 F_r(z,t)=\frac1{2\pi}\int_0^\infty
                             e^{i\lambda t}e^{-r\lambda}g_\lambda(z)\,d\lambda .
\tag{152.7}
$$
由 Plancherel，这是在 $L^2$ 中给出的逆变换；它和 (152.6) 的点态表达一致，例如先截断频率再用刚证明的局部一致收敛及 $L^2$ 收敛即可。于是
$$
                        \|F_r\|^2=\frac1{2\pi}\int_0^\infty
                                      e^{-2r\lambda}\|g_\lambda\|_z^2\,d\lambda.
\tag{152.8}
$$
右端小于等于 $\|f\|^2$，且 $r\downarrow0$ 时趋于 $\|f\|^2$；进一步由相同的支配收敛，$\|F_r-f\|^2=\frac1{2\pi}\int_0^\infty |e^{-r\lambda}-1|^2\|g_\lambda\|_z^2\,d\lambda\to0$。所以得到等距的全纯延拓及强 $L^2$ 边界值。

## 152.3　反向 Fourier 描述与唯一性

给定 $F\in H^2(\mathcal U)$，所有 $F_r$ 均为平方可积的 CR 函数，故由第 149 章在每个 $r>0$ 上有正频谱与 Fock 描述。为说明它们来自同一个边界数据，使用 (152.2) 的分布版本。由于 $F$ 在域内光滑，每个切片 $F_r$ 对紧支撑测试函数的积分光滑依赖于 $r$；一致的 $L^2$ 上界进一步使 $F_r$ 弱连续于全部 $L^2$ 测试函数（由紧支撑光滑函数在 $L^2$ 中稠密且一致估计延拓）。因此横向 Fourier 变换的方程 $\partial_r\widehat F_r=-\lambda\widehat F_r$ 可作为关于 $(r,z,\lambda)$ 的分布方程使用。

在任意有界频率区间，乘光滑因子 $e^{r\lambda}$，得 $\partial_r(e^{r\lambda}\widehat F_r)=0$。关于实变量 $r$ 分布导数为零意味着该分布常值于 $r$，可通过对 $r$ 测试函数分解为固定积分部分和导数部分直接证明。结合弱连续性，任意 $r>0$ 的变换都满足
$$
                           \widehat F_r=e^{-r\lambda}g_\lambda
\tag{152.9}
$$
其中例如从 $r=1$ 取 $g_\lambda=e^\lambda \widehat F_1$，先作有界频率限制，此式几乎处处全局成立。正频支持和 CR 条件使 $g_\lambda$ 具备 (152.4) 的整函数模式；但到目前尚未证明 $g_\lambda$ 在整个频率轴上平方可积。

由 Hardy 范数上界及 Plancherel，$\frac1{2\pi}\int e^{-2r\lambda}\|g_\lambda\|_z^2d\lambda\le\|F\|_{H^2}^2$。频率支撑为正，令 $r\downarrow0$，单调收敛给 $\frac1{2\pi}\int_0^\infty\|g_\lambda\|_z^2d\lambda\le\|F\|_{H^2}^2$。所以 $g$ 确对应某个 $f\in L^2$，且 $f$ 是弱 CR 函数（直接由 Fourier 系数方程）。如前述估计，$F_r\to f$ 于 $L^2$。由 (152.6) 重新构造的全纯函数在每个切片与 $F$ 的 $L^2$ 代表相等；两者在切片连续，几乎处处相等推出处处相等。因此延拓唯一，且
$$
                                  \|F\|_{H^2}=\|f\|_{L^2}.
\tag{152.10}
$$
这建立 $H^2(\mathcal U)$ 与 $L^2$ CR 边界空间的线性等距同构。这里证明的是指定 $L^2$ Hardy 意义下的全纯延拓；任意光滑局部 CR 分布或其他可积性类还涉及进一步的边界延拓理论。

## 152.4　与带衰减的 Szegő 核的关系

第 149.4 节从全体 $L^2$ 边界函数逐频率投影到 CR 子空间，并给出带衰减核 $S_\epsilon$。现在对 $f$ 已在 CR 子空间的情形，由投影 $P_\lambda g_\lambda=g_\lambda$，再乘 $e^{-r\lambda}$ 等于 (152.7) 的内移切片。因此该衰减核的算子有很自然的几何意义：它先取 CR 边界分量，再给出其向内全纯延拓的高度 $r=\epsilon$ 切片。核奇性在 $r>0$ 时已被平滑的频率指数衰减控制，而当 $r\downarrow0$ 时退回边界投影的强算子极限。

对 $f$ 在 $L^2$ 中任意给定，虽然它不一定是某个 Hardy 函数的边界值，但投影后的 CR 分量是，且其 Hardy 延拓范数等于投影范数 $\|Pf\|\le\|f\|$。这些结论直接联系前一章的投影核与域内全纯函数空间。

## 习题

<div data-mb-exercise="ch152-ex01">

**练习 152.1。** 从 $F_r(z,t)=F(z,t+i(|z|^2+r))$ 逐坐标求导，验证 (152.3) 两个 Fourier 方程。

</div>

<div data-mb-exercise="ch152-ex02">

**练习 152.2。** 使用 Fock 核对角值推出 (152.5)，并利用 Cauchy–Schwarz 证明 (152.6) 在距离边界正高度的紧集上一致绝对收敛。

</div>

<div data-mb-exercise="ch152-ex03">

**练习 152.3。** 假设边界函数的频谱支持于 $[\lambda_0,\lambda_1]$，其中 $0<\lambda_0<\lambda_1$。由 (152.8) 给出 $\|F_r\|$ 关于 $r$ 的上下指数估计。

</div>

<div data-mb-exercise="ch152-ex04">

**练习 152.4。** 若一个 $F\in H^2(\mathcal U)$ 的强 $L^2$ 边界值为零，用 (152.9) 证明 $F\equiv0$。

</div>

<div data-mb-exercise="ch152-ex05">

**练习 152.5。** 对 $m=1$，取 $g_\lambda(z)=\boldsymbol 1_{[1,2]}(\lambda)e^{-\lambda|z|^2}$。计算其边界 $L^2$ 范数平方，并在 $z=0,w=i r$ 处写出对应全纯延拓的函数值。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十二章)
