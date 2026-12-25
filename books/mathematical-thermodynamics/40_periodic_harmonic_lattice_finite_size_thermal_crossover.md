# 第四十章　有限晶格在降温时先看见能隙，还是先看见 Debye 幂律

上一章用连续密度描述低频模态。但有限周期晶格没有任意小的非零波数，最小频率与系统线性大小有关。温度先趋于零，或先令晶格变大，并不产生相同的低温幂次。我们在一个可完全写出谱的标量谐振晶格上证明这两个极限，以及它们之间的有限尺寸过渡。零频率所对应的整体平移需要单独剔除，否则会误把一个无恢复力的自由度计入热容。讨论中还须始终区分总热容和每个格点的热容；两种归一化在过渡尺度上扮演不同角色。

## 40.1 从晶格的离散 Laplace 谱出发

设 $d\ge1$ 为整数，$L\ge3$ 为整数；晶格点集合为 $\mathbb Z_L^d$，即每个坐标都是模 $L$ 的整数，格距取一。每点的标量位移 $q_j$ 与共轭动量 $p_j$ 组成二次谐振模型

$$
 H=\frac12\sum_j p_j^2+\frac{c^2}2\sum_{j}\sum_{i=1}^d
          (q_{j+e_i}-q_j)^2,\qquad c>0 .
$$

剔除常数位移与其动量，只讨论零均值子空间。这样常数平移这个自由度不会被误当作频率为零的量子谐振子。在其他 $L^d-1$ 个正频率自由度上作量子谐振模态计数，仍取 $k_B=\hbar=1$。

用离散 Fourier 基函数 $L^{-d/2}\exp(2\pi i n\cdot j/L)$，离散差平方的谱给频率

$$
 \omega_L(n)=2c\left(\sum_{i=1}^d\sin^2(\pi n_i/L)\right)^{1/2},
 \qquad n\in I_L^d\setminus\{0\},\qquad
 I_L=\mathbb Z\cap[-L/2,L/2).
 \tag{40.1}
$$

确实，一次差分的乘数为 $\exp(2\pi i n_i/L)-1$，其绝对值平方为 $4\sin^2(\pi n_i/L)$。对实位移，共轭的一对 Fourier 复基向量对应两个实正交模态；若向量自共轭则是一实模态。因此每个非零索引计一个实自由度的谱重数是正确的。由上一章单模态公式，定义总热容与每点热容分别为

$$
 C_L(T)=\sum_{n\ne0}\mathcal C(\omega_L(n)/T),
       \qquad c_L(T)=L^{-d}C_L(T),
 \tag{40.2}
$$

求和限于 (40.1) 的索引集。

**命题 40.1（有限尺寸的最低频率律）。** 固定 $L\ge3$，令 $\omega_*=2c\sin(\pi/L)$。则

$$
 C_L(T)\sim 2d(\omega_*/T)^2\exp(-\omega_*/T)
 \qquad(T\downarrow0).
 \tag{40.3}
$$

**证明。** 在 $I_L$ 内，$\sin^2(\pi n_i/L)$ 随 $|n_i|$ 增加。除全零外最小正和由恰一个分量取 $\pm1$ 取得，其重数为 $2d$（因为 $L\ge3$ 保证两个符号的索引不同）。其余非零频率均更大。如果没有其余频率，则直接只求最低频率的项；若有，由 (39.3) 每个较大频率的热容与最低频率热容之比趋零，而索引数有限。最后用单模态热容渐近即得。证毕。

## 40.2 先把晶格变大再降温

在连续 Brillouin 角域 $[-\pi,\pi]^d$ 中，记

$$
 \omega(k)=2c\left(\sum_i\sin^2(k_i/2)\right)^{1/2}.
$$

固定 $T>0$ 时，$\mathcal C(\omega(k)/T)$（以 $\mathcal C(0)=1$ 作连续延拓）是连续周期函数，删去零频率对应的一个格点只改变每点热容 $L^{-d}$。故 Riemann 和给

$$
 \lim_{L\to\infty}c_L(T)
 = c_\infty(T)
 =\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}
                \mathcal C(\omega(k)/T)\,d^d k.
 \tag{40.4}
$$

**定理 40.2（精确晶格的低温极限）。** 设 $\sigma_{d-1}$ 是 $\mathbb R^d$ 单位球的表面积（$d=1$ 时取 $\sigma_0=2$），则

$$
 \lim_{T\downarrow0}\frac{c_\infty(T)}{T^d}
 =\frac{\sigma_{d-1}}{(2\pi c)^d}
     \Gamma(d+2)\zeta(d+1).
 \tag{40.5}
$$

**证明。** 取 $k=(T/c)y$，积分区域成为随 $T\downarrow0$ 扩大的方箱。在任何固定的 $y$ 处，
$\omega((T/c)y)/T\to |y|$，由 $\sin z/z\to1$。为使用支配收敛，需要一个全域估计。在 $|k_i|\le\pi$ 内，$\sin(|k_i|/2)\ge |k_i|/\pi$，所以 $\omega(k)\ge(2c/\pi)|k|$。因 $\mathcal C$ 递减，将被积函数在区域外补零后，得到可积支配函数 $\mathcal C(2|y|/\pi)$（由 (39.3) 与极坐标积分）。再应用支配收敛，$T^{-d}c_\infty(T)$ 趋于 $(2\pi c)^{-d}\int_{\mathbb R^d}\mathcal C(|y|)\,d^dy$。由极坐标及 (39.6) 的积分值，得到 (40.5)。证毕。

对每个固定 $L$，(40.3) 给 $T^{-d}c_L(T)\to0$；反之先取 $L\to\infty$ 再取 $T\downarrow0$，则 (40.5) 给严格正的常数。这说明考察**归一化低温系数**时两个迭代极限不可交换，并非说两个顺序的原始热容极限本身不同（原始每点热容都趋零）。

## 40.3 有限尺寸与温度一起改变

当 $T$ 与 $1/L$ 同阶时，最低模态频率除以温度不再趋于无穷或零。置无量纲参数 $\tau=LT/c$。以下固定 $\tau>0$，令 $T_L=c\tau/L$。

**定理 40.3（有限尺寸过渡函数）。** 有

$$
 \lim_{L\to\infty} C_L(T_L)
 =F_d(\tau):=\sum_{n\in\mathbb Z^d\setminus\{0\}}
       \mathcal C(2\pi|n|/\tau).
 \tag{40.6}
$$

且

$$
 \begin{aligned}
 F_d(\tau)&\sim 2d(2\pi/\tau)^2\exp(-2\pi/\tau)
                     &&(\tau\downarrow0),\\
 \frac{F_d(\tau)}{\tau^d}
 &\longrightarrow
 \frac{\sigma_{d-1}}{(2\pi)^d}\Gamma(d+2)\zeta(d+1)
                     &&(\tau\to\infty).
 \end{aligned}
 \tag{40.7}
$$

**证明。** 对每个固定 $n$，当 $L$ 充分大则 $n\in I_L^d$，且 $\omega_L(n)/T_L\to2\pi|n|/\tau$。统一地对在索引集合内的 $n$，

$$
 \frac{\omega_L(n)}{T_L}\ge4|n|/\tau ,
$$

这是 $\sin(\pi|n_i|/L)\ge2|n_i|/L$ 的直接结果。因 $\mathcal C$ 递减，相应项由 $\mathcal C(4|n|/\tau)$ 支配，集合外的项可补零。这个支配和有限：$\mathcal C(x)$ 对 $x\ge1$ 至多常数倍 $x^2\exp(-x)$，整数格点在半径 $r$ 内的数目不超过 $(2r+1)^d$，故径向分壳求和时指数可以压过多项式。由计数测度的支配收敛得 (40.6)。

若 $\tau\downarrow0$，令 $a=2\pi/\tau$，最低的 $|n|=1$ 重数为 $2d$。对 $a\ge1$，比值
$$
 \frac{\mathcal C(a|n|)}{\mathcal C(a)}
 =|n|^2\exp(-a(|n|-1))
   \left(\frac{1-\exp(-a)}{1-\exp(-a|n|)}\right)^2
 \le |n|^2\exp(-(|n|-1))
$$
给出可和支配，且 $|n|>1$ 的项逐点趋零；$|n|=1$ 的比值恰为一。再用 (39.3)，得第一渐近。

若 $\tau\to\infty$，格点和除以 $\tau^d$ 是函数 $f(y)=\mathcal C(2\pi|y|)$ 在网格 $n/\tau$ 上的 Riemann 和。对任一固定有界方箱，连续性保证和式趋于积分。为统一控制尾部，令 $\tau\ge1$，按 $m\le|n|/\tau<m+1$（整数 $m\ge1$）分壳。该壳格点数至多 $(2(m+1)\tau+1)^d\le (3(m+1))^d\tau^d$。每项不超过 $\mathcal C(2\pi m)$，故归一化尾的上界是 $\sum_{m\ge R}(3(m+1))^d\mathcal C(2\pi m)$，随整数 $R\to\infty$ 趋零且与 $\tau$ 无关。删去原点的 $1/\tau^d$ 也趋零，由此严格得全空间 Riemann 积分极限。极坐标代入 (39.6) 的积分值，即为第二渐近。证毕。

式 (40.6) 的对象是**总**热容，因为此尺度下每点热容趋零。将 $\tau^d=(LT/c)^d$ 代回大 $\tau$ 端的系数可见，它与热力学极限的 $L^d T^d$ 总热容系数吻合。这里是对过渡函数端点的严格比较，不声称已证明任意同时变化的 $L,T$ 序列的统一误差界。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 若将晶格边长改为 $L=2$，其最低正频率与重数是多少？验证 $d=1,L=2$ 的总热容正好只有一项，并解释为什么不能直接使用 (40.3) 的重数。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 求固定 $L$ 时 $c_L(T)$ 的高温极限，并证明二阶修正为 $-dc^2/(6T^2)$（$L\ge3$，其余误差为 $O(T^{-4})$）。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 求 $d=1$ 时 (40.5) 的系数。写出 $\lim_{T\downarrow0}\lim_{L\to\infty}T^{-1}c_L(T)$ 与逆序极限的值。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 改为长方形周期晶格，边长 $L_i=\lfloor \alpha_i L\rfloor$，$\alpha_i>0$ 固定、$L$ 充分大。以同样速度参数 $c$、温度 $T_L=c\tau/L$，证明总热容极限是
$\sum_{n\in\mathbb Z^d\setminus\{0\}}\mathcal C((2\pi/\tau)\sqrt{\sum_i n_i^2/\alpha_i^2})$。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 从 (40.6) 直接证明 $F_d(\tau)$ 在 $\tau>0$ 连续且严格递增。结合 (40.7) 求当 $d=2$ 时 $F_2(\tau)/\tau^2$ 的两个端点极限。

</div>
