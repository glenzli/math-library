# 第九十四章　Perelman 约化距离、极小路径及第一变分

普通测地线能量由固定空间度量确定。在 Ricci 流中，路径沿途经历的度量及标量曲率均随时间变化。Perelman 约化距离以同一加权作用量结合这两类数据。本章通过时间参数变换消除初端奇异权重，建立极小路径的存在性与正则性，并推导约化距离在光滑域内的端点变分。

## 94.1 反向时间的作用量与约化距离

设 $M$ 为非空紧闭连通 $n$ 维流形，$g(\tau)$ 为给定的光滑**反向** Ricci 流，
$$
 \partial_\tau g=2\operatorname{Ric}_{g(\tau)},\qquad 0\le\tau\le T .
$$
这里 $\tau=0$ 是被选定的较晚时间，$\tau>0$ 表示向过去移动。固定基点 $p\in M$。对从 $p$ 到在反向时刻 $\tau>0$ 的 $q$ 的路径 $\gamma(s)$，$s\in[0,\tau]$，定义
$$
 \mathcal L(\gamma)=\int_0^\tau \sqrt{s}
              (R(\gamma(s),s)+|\dot\gamma(s)|_{g(s)}^2)\,ds .
 \tag{94.1}
$$
标量曲率 $R$ 的符号约定沿用第八十六章。由于曲率项可取负值，该作用量并非通常的非负路径长度，亦不具备方向可逆性或通常的空间三角不等式。

当曲率项为零且度量静止时，$\ell$ 也只是距离平方的归一化，而非距离本身。例如同一条直线上依次取位置 $0,1,2$，固定相同的正终时间，$\ell(0,2)=4/(4\tau)>\ell(0,1)+\ell(1,2)=2/(4\tau)$。这给出不满足通常三角不等式的简单例子。

约化距离由
$$
 L(q,\tau)=\inf_{\gamma(0)=p,\gamma(\tau)=q}\mathcal L(\gamma),
 \qquad \ell(q,\tau)=\frac{L(q,\tau)}{2\sqrt\tau}
 \tag{94.2}
$$
定义。归一化的理由可以从平直模型直接看出：若空间固定为 Euclidean，曲率为零，则加权 Cauchy–Schwarz 给
$$
 |q-p|^2
       \le\left(\int_0^\tau s^{-1/2}ds\right)
                           \int_0^\tau\sqrt s\,|\dot\gamma|^2ds
       =2\sqrt\tau\,\mathcal L(\gamma).
$$
等号由 $\gamma(s)=p+\sqrt{s/\tau}(q-p)$ 达到。这条路径在 $s=0$ 的速度通常无界，但作用量有限。于是
$$
 \ell(q,\tau)=\frac{|q-p|^2}{4\tau},
$$
即与第八十三章中 Gaussian 权的指数相同。该例说明，在旧时间参数下预设 $\dot\gamma$ 于初端有界且光滑，会排除上述极小路径。

## 94.2 初端正则化与极小路径存在性

置 $r=\sqrt s$，$b=\sqrt\tau$，$\sigma(r)=\gamma(r^2)$。于是 $\dot\gamma(s)=\sigma'(r)/(2r)$，$ds=2r\,dr$，并有
$$
 \boxed{
 \mathcal L(\gamma)
   =\int_0^b\big(\tfrac12|\sigma'(r)|_{g(r^2)}^2
                      +2r^2R(\sigma(r),r^2)\big)\,dr .
 }
 \tag{94.3}
$$
我们用右侧定义允许类：$\sigma$ 为在任意固定光滑度量下具有平方可积弱速度的绝对连续路径，且端点为 $p,q$。这样 $\sigma$ 可以在新参数中平滑经过初端，同时允许 $\gamma$ 的旧参数速度发散。

此处平方可积速度是相对于固定光滑正定背景度量的 $L^2$ 弱速度；在紧流形及时空参数的紧区间内，换任何其他固定背景度量均得到相同允许类。新参数中光滑的路径在旧参数 $s>0$ 内也光滑，但初端的速度允许呈 $s^{-1/2}$ 阶增长。

由于 $M$ 紧闭、$g(s)$ 光滑正定，在 $[0,\tau]$ 上存在 $0<c\le C<\infty$、$A<\infty$，使 $c g(0)\le g(s)\le C g(0)$ 和 $|R|\le A$。由 (94.3)、Cauchy–Schwarz，
$$
 \mathcal L(\gamma)\ge\frac{c\,d_{g(0)}(p,q)^2}{2b}-\frac23 A b^3 .
$$
另一方面，沿 $g(0)$ 从 $p$ 到 $q$ 的最短测地线以新参数 $r$ 匀速行进（紧连通保证最短路存在），其作用量不超过 $C d_{g(0)}(p,q)^2/(2b)+(2/3)A b^3$。因此
$$
 \frac{c\,d_{g(0)}(p,q)^2}{4\tau}-\frac{A\tau}{3}
  \le\ell(q,\tau)\le
 \frac{C\,d_{g(0)}(p,q)^2}{4\tau}+\frac{A\tau}{3}.
 \tag{94.4}
$$
式 (94.4) 给出约化距离的有限性及双边尺度估计；它不意味着动态度量中的极小路径一定是初始度量的最短测地线。

实际上，(94.3) 有作用量最小路径。取一列逼近下确界的路径；曲率项统一有界及动能下界保证它们在固定度量 $g(0)$ 下有统一的 $L^2$ 速度界。故由 Cauchy–Schwarz，它们具有共同的 $1/2$ Hölder 连续模，Arzelà–Ascoli 给出一致收敛子列，极限保留端点。将极限路径的参数区间分成有限小段，使每段处于一个坐标图的紧子域。由一致收敛，充分靠后的路径也在同一个图内；坐标速度的 $L^2$ 界给弱收敛子列，其弱极限是极限路径的分布导数。动能矩阵在这些小段上一致收敛到极限路径的动能矩阵：用它与原矩阵的范数差乘统一能量界，误差趋零；固定极限系数后的正定平方范数通过弱下半连续给动能下界。势能项则由一致收敛直接收敛。因此极限路径属于允许类且达到下确界。

上述有限坐标分段可由极限路径的一致连续性与其紧像的坐标覆盖取出。各分段上的弱极限速度通过一致收敛及分布导数定义唯一确定，拼接点的函数值一致，故拼接后仍为绝对连续、总平方速度可积的路径。在每一分段，动能系数矩阵有统一正定下界，且其平方根对系数连续，固定极限系数后的动能是一个 $L^2$ 范数平方，弱下半连续性适用。

取局部坐标变分，(94.3) 的动量 $\pi_i=g_{ij}(r^2)\sigma'^j$ 满足分布意义下的 Euler–Lagrange 方程；右端由光滑系数乘二次速度以及光滑势能导数组成，因速度属于 $L^2$，右端可积。因此 $\pi$ 有绝对连续代表。再由 $\sigma'=g^{-1}\pi$ 得连续速度，Euler–Lagrange 右端连续，进而逐次提升正则性。故极小路径 $\sigma$ 在新参数中光滑（端点取单侧导数）。这个论证给最小路径存在与正则性，但不提供全局唯一性。

具体地，局部坐标中的方程为
$$
 \frac{d\pi_i}{dr}=\frac12\partial_i g_{jk}(r^2)\sigma'^j\sigma'^k
                      +2r^2\partial_i R(\sigma(r),r^2).
$$
其右侧属于 $L^1$，故 $\pi$ 存在绝对连续代表，并在端点有单侧极限。与路径连续性配合，$g^{-1}\pi$ 连续，产生经典一阶速度，再由光滑常微分方程迭代得到端点单侧正则性。

## 94.3 作用量第一变分与路径方程

记旧参数的速度为 $X=\dot\gamma$。对固定时间的路径变分 $\gamma(s,a)$，令 $Y=\partial_a\gamma|_{a=0}$。在沿着曲线使用的、由各时刻度量给出的协变导数 $D_s$ 下，固定时空端点的一阶变分由 (94.1) 给
$$
 \delta\mathcal L=\int_0^\tau\sqrt s
       \left(\langle\nabla R,Y\rangle+2\langle D_sY,X\rangle\right)ds.
$$
这里利用了在给定 $s$ 处度量与变分参数 $a$ 无关、联络无挠，故速度的变分等于 $D_sY$。但沿时间微分内积时，额外出现 $\partial_sg=2\operatorname{Ric}$：
$$
 \frac d{ds}\langle Y,X\rangle
    =\langle D_s Y,X\rangle+\langle Y,D_s X\rangle
                                      +2\operatorname{Ric}(Y,X).
$$
因此分部积分给
$$
 \begin{aligned}
 \delta\mathcal L
  &=\left[2\sqrt s\,\langle Y,X\rangle\right]_0^\tau\\
  &\quad+\int_0^\tau\sqrt s\left\langle
         \nabla R-2D_sX-\frac{X}{s}-4\operatorname{Ric}^\sharp X,
          Y\right\rangle ds .
 \end{aligned}
 \tag{94.5}
$$
初端若固定，$Y=O(\sqrt s)$ 且 $X=O(s^{-1/2})$（在新参数中光滑），故边界项的初端为零。对内点任意紧支撑变分使积分消失，得到所谓 $\mathcal L$-测地线方程

对初端积分可先在 $[\epsilon,\tau]$ 上分部积分，再令 $\epsilon\downarrow0$；(94.3) 的变分在新参数中光滑可积，且初端边界项为 $O(\sqrt\epsilon)$。由此得到 (94.5) 的初端无贡献，而不是直接假设旧速度在零点有界。
$$
 \boxed{D_sX+\frac{X}{2s}+2\operatorname{Ric}^\sharp X
                                    -\tfrac12\nabla R=0.}
 \tag{94.6}
$$
从新参数出发，这等价于
$$
 D_r\sigma'+4r\operatorname{Ric}^\sharp\sigma'
                                  -2r^2\nabla R=0 .
 \tag{94.7}
$$
曲率与联络均在 $(\sigma(r),r^2)$ 处计算。方程 (94.7) 在 $r=0$ 处没有奇异系数，与最小路径在新时间参数下的光滑正则性一致。

从旧参数向新参数转换时，$\sigma'=2rX$，有 $D_r\sigma'=2X+4r^2D_sX$，再乘 (94.6) 以 $4r^2$ 得 (94.7)；反向转换仅在 $r>0$ 进行。

## 94.4 光滑域中的 Hamilton–Jacobi 关系

以下额外假设在某个端点 $(q,\tau)$ 的时空邻域有光滑依赖端点与终时间的最小路径族（在新参数中重标到共同区间），使得 $L$ 可在该邻域光滑计算。这个条件不能从上一节的存在性直接推出；在多个最小路径竞争处，$\ell$ 一般可能不可微。

先固定 $\tau$，移动终点 $q$，内部一阶变分由 (94.6) 消失，故 (94.5) 给 $\nabla_q L=2\sqrt\tau\, X(\tau)$。再固定 $q$ 并改变终时间。为使初端无奇异，用新参数终点 $b=\sqrt\tau$。作用量 (94.3) 按 $b$ 求导，在固定终点的变分中有
$Y(b)=-\sigma'(b)$（因为对 $\sigma_b(b)=q$ 求导），内部仍由 Euler–Lagrange 方程消掉。因此
$$
 \frac{dL}{db}=\tfrac12|\sigma'(b)|^2+2b^2R
                         +\langle\sigma'(b),-\sigma'(b)\rangle
               =2b^2 R-\tfrac12|\sigma'(b)|^2.
$$
由于 $db/d\tau=1/(2b)$、$\sigma'(b)=2b X(\tau)$，
$$
 \partial_\tau L=\sqrt\tau(R-|X(\tau)|^2).
$$
现在给 (94.2) 求导，得
$$
 \boxed{\nabla\ell=X(\tau),\qquad
    \partial_\tau\ell=\tfrac12(R-|\nabla\ell|^2)-\frac{\ell}{2\tau}.}
 \tag{94.8}
$$
其中 $\partial_\tau\ell$ 在固定终点 $q$ 下计算。该式为光滑最小路径域上的一阶方程；下一章将通过第二变分建立 Laplace 比较，并进一步研究约化体积单调性。

以固定终时度量表示梯度时，终端变分恒等式实际是 $d_qL(Y)=2\sqrt\tau\,g(\tau)(X(\tau),Y)$；除以 $2\sqrt\tau$ 得 (94.8)。在割集不可微点，不能将任意最小路径的终速度当作唯一经典梯度。

## 习题

<div data-mb-exercise="ch94-ex01">

**练习 94.1。** 直接由 (94.3) 计算其 Euler–Lagrange 方程，验证 (94.7)，并在 $s=r^2$ 变换下还原 (94.6)。

</div>

<div data-mb-exercise="ch94-ex02">

**练习 94.2。** 对固定的闭 Ricci 平坦流形证明 $\ell(q,\tau)=d_g(p,q)^2/(4\tau)$。为什么即便路径存在、作用量有限，该距离也可能在某些非基点处不可微？

</div>

<div data-mb-exercise="ch94-ex03">

**练习 94.3。** 若反向 Ricci 流为 $g(s)=(1+2\lambda s)g_0$，其中 $\operatorname{Ric}_{g_0}=\lambda g_0$ 且倍率在所选时间区间正，计算最小作用量中的动能部分。用 $d_0=d_{g_0}(p,q)$ 和显式一维积分表示 $\ell$，并核对 $\lambda=0$ 时的退化情形。

</div>

<div data-mb-exercise="ch94-ex04">

**练习 94.4。** 在平直 Euclidean 模型上，用 $\ell=|q-p|^2/(4\tau)$ 直接验证 (94.8) 的一阶方程及端点速度公式。

</div>

<div data-mb-exercise="ch94-ex05">

**练习 94.5。** 给定反向光滑流及 $\gamma$ 的最小作用量路径 $\sigma(r)$，说明若把它限制到任意较早的参数时刻 $r_1<b$，就必须仍是连接 $p$ 与 $\sigma(r_1)$ 的最小作用量路径。再解释这个最优子路径性质为何并不自动推出动态约化距离的普通空间三角不等式。

</div>

[查看本章题解](SOLUTIONS.md#第九十四章)
