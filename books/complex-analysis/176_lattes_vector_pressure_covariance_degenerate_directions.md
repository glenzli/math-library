# 第一百七十六章 Lattès 向量观测的压力、协方差与退化子空间

前几章研究标量轨道观测的压力、大偏差与局部极限。本章将加权转移算子及其压力扩展到向量观测，建立压力 Hessian 的渐近协方差矩阵表示，并证明其核恰为观测的线性余边界子空间。因此所有实倾斜参数具有共同的退化子空间。

## 176.1 向量观测与多参数转移

沿用第172章的倍乘 Lattès 映射 $T:X\to X$，$X=\mathbb P^1$ 带平坦商度量，计重逆像 Markov 算子 $P$，原平衡概率 $\mu$。取 $d$ 维实向量观测 $f=(f_1,\ldots,f_d)^T$，各分量 Lipschitz，并假设逐分量中心化 $\mu(f)=0$。令

$$
S_Nf=\sum_{j=0}^{N-1}f\circ T^j,\qquad
Z_N(z)=\mu(e^{z^T S_Nf}),\quad z\in\mathbb C^d.
$$

定义 $\mathcal L_z g=P(e^{z^Tf}g)$，在复 Lipschitz Banach 空间 $\mathcal B$ 上有 $Z_N(z)=\mu(\mathcal L_z^N1)$，归纳理由与第170章标量乘积恒等式一样。映射 $z\mapsto e^{z^Tf}$ 对 Lipschitz 范数多变量整解析：因为 Lipschitz 函数的乘法是有界双线性运算，指数幂级数在紧参数集上一致收敛于该范数。因此 $z\mapsto\mathcal L_z$ 为 Banach 算子值整解析映射。

对任意实向量 $t\in\mathbb R^d$，势 $t^Tf$ 是实 Lipschitz 函数。第172章适用（也可直接把其正函数锥使用的 $|t|L_f$ 换成 $\operatorname{Lip}(t^Tf)$），给简单正主本征值 $\lambda_t$、严格正本征函数 $h_t$（$\mu(h_t)=1$）、归一化 Markov 算子及完整支持的唯一不变概率

$$
M_t g=\lambda_t^{-1}h_t^{-1}\mathcal L_t(h_t g),\qquad
\nu_t M_t=\nu_t .
$$

归一化算子在 Lipschitz 范数下具有谱隙，原算子的主谱投影为 $\Pi_tg=h_t\nu_t(g/h_t)$。参数 $t$ 的维数为观测空间维数，并不取决于 Lattès 状态空间的实维数。

## 176.2 全实解析压力与矩阵导数

在固定实 $t_0$ 的一个小复多圆盘中，用第170及173章的同一预解摄动：选围绕 $\lambda_{t_0}$ 的谱分离圆及围绕0的余谱圆；对紧圆上预解使用 Neumann 级数，得到解析秩一谱投影 $\Pi_z$ 及解析本征值 $\lambda(z)$。余谱幂由围绕0且半径 $r<\lambda_{t_0}$ 的预解积分统一控制为 $O(r^N)$，缩小多圆盘使 $r<\inf|\lambda(z)|$。多参数的投影解析性来自算子值 Neumann 级数在各复参数的局部一致收敛，秩保持一来自投影与原投影足够近；取标准的非零固定向量和线性泛函便可显式写出解析本征值。

实邻域内的分支仍是该参数的正主本征值：解析本征向量可归一化为接近 $h_{t_0}$ 的函数，因 $h_{t_0}$ 有严格正下界且实算子保持实函数，实参数下可取严格正本征向量；由正 Markov 平均的最大和最小点比较得其本征值必须等于 $\lambda_t$。因此

$$
\boxed{\Lambda(t)=\lim_{N\to\infty}N^{-1}\log Z_N(t)=\log\lambda_t}
$$

因此压力在整个实参数空间实解析。对每个固定参数，在其邻域内选取局部复对数分支，由 $C(z)=\mu(\Pi_z1)$ 的非零性（$C(t)=\nu_t(1/h_t)>0$）及上述余谱估计，得到

$$
\log Z_N(z)=N\Lambda(z)+\log C(z)+O(\theta^N),\quad 0<\theta<1 .
$$

这里对于充分大的 $N$ 在较小多圆盘一致成立，误差的任意固定阶混合偏导也可由逐坐标 Cauchy 估计控制。因此对有限轨道倾斜概率 $d\mu_{N,t}=e^{t^T S_N f}d\mu/Z_N(t)$，逐分量微分得到

$$
\mathbb E_{N,t}S_N f=N\nabla\Lambda(t)+O(1),\qquad
\operatorname{Cov}_{N,t}(S_N f)=N H_t+O(1),\quad
H_t=\nabla^2\Lambda(t).
$$

矩阵误差在任一固定有限维矩阵范数下均成立。由协方差矩阵的半正定性，Hessian 半正定，故压力全局凸。

实参数处的正本征向量可具体取 $h(z)=\Pi_z h_{t_0}/\mu(\Pi_z h_{t_0})$。分母在 $z=t_0$ 为一，故小多圆盘内非零。若 $z$ 为实向量，则 $\mathcal L_z$ 与复共轭交换，取关于实轴对称的 Riesz 圆周可知 $\Pi_z$ 也与复共轭交换，因而 $h(z)$ 为实函数。该函数在一致范数下接近 $h_{t_0}$，所以在实邻域内严格正；这正是识别解析主值支与实际正主本征值所需的条件。

## 176.3 平稳倾斜过程的渐近协方差

与第173章标量相同，$T_*\nu_t=\nu_t$，且在多复增量 $w$ 下有

$$
M_t(e^{w^Tf}\cdot)=\lambda_t^{-1}h_t^{-1}\mathcal L_{t+w}h_t.
$$

取 $N$ 次幂并用乘积恒等式及 $\nu_t$ 不变性，得到 $\log\nu_t(e^{w^T S_Nf})=N[\Lambda(t+w)-\Lambda(t)]+O(1)$，余项在 $w=0$ 附近有有界一、二阶导数。由于平稳性，$\nu_t(S_N f)=N\nu_t(f)$，故

$$
m_t:=\nabla\Lambda(t)=\nu_t(f),\qquad
H_t=\lim_{N\to\infty}N^{-1}\operatorname{Cov}_{\nu_t}(S_N f).
$$

记中心化向量 $f_t=f-m_t$，按各分量在 Lipschitz 范数下定义收敛级数及余边界修正后的向量

$$
G_t=\sum_{j=1}^\infty M_t^j f_t,\qquad
d_t=f_t+G_t-G_t\circ T .
$$

由谱隙及中心化收敛，且 $T$ 在商度量下 Lipschitz，$G_t,d_t$ 均为实 Lipschitz 向量。$M_t d_t=0$。对任意不同时间 $i<j$，用转移恒等式与平稳性逐矩阵项得

$$
\nu_t[(d_t\circ T^i)(d_t\circ T^j)^T]=0.
$$

例如第 $(r,s)$ 元等于 $\nu_t[d_{t,r}(d_{t,s}\circ T^{j-i})]=\nu_t[(M_t^{j-i}d_{t,r})d_{t,s}]=0$。同一时间矩阵则为 $\nu_t(d_t d_t^T)$。轨道和 $S_N f_t=S_N d_t-G_t+G_t\circ T^N$，最后两项统一有界；由 Cauchy–Schwarz，协方差矩阵除以 $N$ 后的差为 $O(N^{-1/2})$。因此

$$
\boxed{H_t=\nu_t(d_t d_t^T).}
$$

因此矩阵中的交叉协方差应通过消去动态余边界后的观测计算，而非直接取原观测的单时刻交叉乘积。

为明确矩阵误差的来源，令 $R_N=G_t\circ T^N-G_t$。由 $\nu_t M_t=\nu_t$ 得各分量的 $\nu_t(d_t)=0$；平稳性亦给 $\nu_t(R_N)=0$。对于任意分量 $r,s$，有 $\|(S_Nd_t)_r\|_2^2=N\nu_t(d_{t,r}^2)$，而 $\|(R_N)_s\|_2\le2\|G_{t,s}\|_\infty$。展开两个协方差矩阵之差并逐项应用 Cauchy–Schwarz，即得除以 $N$ 后为 $O(N^{-1/2})$，不要求不同时间独立。

## 176.4 Hessian 的核与余边界子空间

定义

$$
\mathcal N=\{u\in\mathbb R^d:\ u^Tf=g\circ T-g
\text{ 对某个实 Lipschitz }g\}.
$$

余边界关系关于线性组合封闭，故所定义的集合为线性子空间，且因有限维而自动闭合。下面证明

$$
\boxed{\ker H_t=\mathcal N\qquad
\text{对所有 }t\in\mathbb R^d.}
$$

若 $u\in\ker H_t$，由第3节 $0=u^T H_tu=\nu_t((u^Td_t)^2)$，完整支持性与连续性给 $u^Td_t=0$ 在全空间成立。因此 $u^Tf-u^Tm_t=(u^TG_t)\circ T-u^TG_t$，在原概率 $\mu$ 下积分并用 $\mu(f)=0$、$T_*\mu=\mu$，得 $u^Tm_t=0$。于是 $u\in\mathcal N$。

反过来，若 $u^Tf=g\circ T-g$，其轨道和 $u^T S_Nf=g\circ T^N-g$ 统一有界，故在任何 $\nu_t$ 下其方差除以 $N$ 趋零。由第3节 $u^TH_tu=0$；半正定矩阵的零二次型向量在核中（可由正交对角化证明），所以 $u\in\ker H_t$。这说明一个方向在零参数处退化，当且仅当该方向在全部实参数处退化。

进一步，压力沿该子空间中的任意方向保持不变。任取 $u\in\mathcal N$，相应轨道和的绝对值具有统一上界 $C_u$，因此

$$
e^{-C_u} Z_N(t)\le Z_N(t+u)\le e^{C_u} Z_N(t).
$$

取 $N^{-1}\log$ 极限，得到 $\Lambda(t+u)=\Lambda(t)$。设 $\mathcal V=\mathcal N^\perp$，则 $\Lambda(t)$ 仅依赖于参数到 $\mathcal V$ 的正交投影；若 $\mathcal V\ne\{0\}$，将 $\Lambda$ 限制于 $\mathcal V$，其 Hessian 在每个点均严格正定。这里 $\mathcal N$ 不依赖于参数，是由全支撑性质及余边界判据推出的，而不是通常凸解析函数的普遍性质。

## 176.5 向量中心极限定理与有效空间

对固定实倾斜参数 $t$，利用第2节解析压力展开，对于任意固定 $u\in\mathbb R^d$，取复增量 $iu/\sqrt N$，得到

$$
\mathbb E_{N,t}
\exp\left(iu^T\frac{S_N f-Nm_t}{\sqrt N}\right)
\longrightarrow \exp(-u^T H_tu/2).
$$

证明是 $N[\Lambda(t+iu/\sqrt N)-\Lambda(t)-iu^Tm_t/\sqrt N]$ 的二阶 Taylor 项为 $-u^TH_tu/2$，其余项 $O(N^{-1/2})$；前系数对数差趋0。由 Lévy 多变量连续性定理，有限轨道倾斜中心向量趋于协方差 $H_t$ 的中心 Gaussian，允许矩阵退化。在归一化不变概率 $\nu_t$ 下，第3节相似谱展开给同样极限。

取 $\mathcal N$ 的一组有限正交归一基，各退化坐标的原轨道和均为有界余边界差，故 $\|\operatorname{proj}_{\mathcal N}S_N f\|$ 具有统一上界。又 $m_t\perp\mathcal N$（压力沿 $\mathcal N$ 恒定），故 $\mathcal N$ 方向的归一化波动对每条路径均以 $O(N^{-1/2})$ 趋零。因此非退化的有效统计空间为 $\mathcal V$，其维数与倾斜参数无关。下一章在该空间上证明多维大偏差原理。

半正定矩阵 $H_t$ 的 Gaussian 极限可具体表示为 $H_t^{1/2}Z$，其中 $Z$ 为标准 $d$ 维中心正态向量、平方根为非负矩阵平方根。因此其分布支撑在 $\mathcal V$ 中；当 $\mathcal V=\{0\}$ 时极限为原点处的 Dirac 概率。

## 习题

<div data-mb-exercise="ch176-ex01">

证明向量指数转移的多参数解析性，并解释如何将任意实向量参数的谱隙归约到第172章的正实权重结论。

</div>

<div data-mb-exercise="ch176-ex02">

由局部多参数谱分解计算有限轨道倾斜的均值及协方差渐近，并验证平稳倾斜概率的渐近协方差矩阵。

</div>

<div data-mb-exercise="ch176-ex03">

以向量余边界改正证明跨时间协方差矩阵消失，导出 Hessian 的残差 Gram 表示。

</div>

<div data-mb-exercise="ch176-ex04">

证明 Hessian 的核在全部实参数下恰等于同一余边界子空间，并说明压力沿该子空间不变。

</div>

<div data-mb-exercise="ch176-ex05">

由多变量压力 Taylor 展开推导倾斜向量中心极限，解释退化方向的逐路径消失与有效空间。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十六章)
