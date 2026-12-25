# 第二百七十四章　Krivine 张量舍入与实 Grothendieck 不等式：为什么一般双线性符号问题也可用向量松弛控制？

上一章直接舍入 Gram 矩阵的向量得到正负符号，但使用反正弦级数的论证依赖目标矩阵半正定。如果两个集合的符号之间通过任意带正负权重的矩阵相互作用，就不能简单比较每个较高次项的符号。Krivine 构造的办法是先改变单位向量的嵌入，使舍入后的反正弦相关恰好变成原来的内积，而不仅是某个未知的非线性变换。这个构造给任意实矩阵的双线性符号优化与高维向量优化之间的统一常数界，也给出了控制矩形求和差异的一个通用方法。

## 274.1 双线性符号最优值与向量最优值

设 $A$ 为任意 $m\times n$ 实矩阵（不要求平方、对称或半正定）。定义
$$
 \begin{aligned}
 B(A)&=\max_{\varepsilon_i,\eta_j\in\{-1,1\}}
 \left|\sum_{i,j}A_{ij}\varepsilon_i\eta_j\right|,\\
 V(A)&=\sup_{\|u_i\|=\|v_j\|=1}
 \left|\sum_{i,j}A_{ij}\langle u_i,v_j\rangle\right|.
 \end{aligned}
$$
这里两组向量允许处在任意共同实欧氏空间内。任何 $m+n$ 个向量的线性张成空间维数至多 $m+n$，所以只需考虑该固定维数，且可行向量集紧；因此这个上确界实际上可取得。符号可以作为单位一维向量，所以 $B(A)\le V(A)$。

目标是在任意矩阵上证明反向常数界 $V(A)\le K B(A)$，且 $K$ 与维数无关。因为 $A$ 各项符号任意，直接在式 (273.1) 中代入 $t=\langle u_i,v_j\rangle$ 后，再将 $\arcsin t$ 和 $t$ 的目标逐项比较并不可行；我们将选择新的向量，使其内积在舍入前已经完成必要的反变换。

## 274.2 将正弦写成两组单位向量的交内积

取
$$
 c=\ln(1+\sqrt2),
$$
则 $\sinh c=(e^c-e^{-c})/2=1$，且 $0<c<1<\pi/2$（因为 $\sinh 1>1$）。先固定一个有限维实欧氏空间 $E$ 中的单位向量 $u,v$。构造 Hilbert 直和
$$
 \mathcal K=\bigoplus_{k=0}^\infty E^{\otimes(2k+1)}.
$$
直和中的内积按各分量内积求和，对平方范数和有限的元素有意义。定义两个不同的向量映射
$$
 \begin{aligned}
 U(u)&=\bigoplus_{k\ge0}
 \sqrt{\frac{c^{2k+1}}{(2k+1)!}}\,u^{\otimes(2k+1)},\\
 W(v)&=\bigoplus_{k\ge0}
 (-1)^k\sqrt{\frac{c^{2k+1}}{(2k+1)!}}\,v^{\otimes(2k+1)} .
 \end{aligned}
$$
单位向量的任意纯张量幂的范数仍为一，所以二者的平方范数皆为
$$
 \sum_{k\ge0}\frac{c^{2k+1}}{(2k+1)!}=\sinh c=1.
$$
这也证明了直和向量定义合法。由纯张量积内积的乘法性质，
$$
 \langle U(u),W(v)\rangle
 =\sum_{k\ge0}(-1)^k\frac{c^{2k+1}}{(2k+1)!}
             \langle u,v\rangle^{2k+1}
 =\sin(c\langle u,v\rangle).
 \tag{274.1}
$$
正弦系数有交替符号；我们把绝对值的平方根放入两个映射，并把符号放在其中一个映射中，而不是直接要求正弦函数生成一个单组 Gram 矩阵。这允许任意交内积出现正确的正负幂系数。

## 274.3 用高斯相关抵消正弦变换

对于给定的两组单位向量 $u_i,v_j$，构造 $U(u_i),W(v_j)$。虽然它们定义于无限直和，但这总共只有 $m+n$ 个实际向量；其共同张成空间是一个有限维实内积空间，可选择正交基与普通欧氏空间等距识别。所以在该空间中使用[高斯超平面舍入](273_gaussian_hyperplane_rounding_and_psd_quadratic_forms.md)完全合法，不需要构造无限维空间上的标准高斯向量。

设两个符号分别为 $\varepsilon_i=\operatorname{sgn}\langle g,U(u_i)\rangle$、$\eta_j=\operatorname{sgn}\langle g,W(v_j)\rangle$。由式 (273.1) 和式 (274.1)，
$$
 \mathbb E[\varepsilon_i\eta_j]
 =\frac2\pi\arcsin(\sin(c\langle u_i,v_j\rangle))
 =\frac{2c}\pi\langle u_i,v_j\rangle.
 \tag{274.2}
$$
最后一个等号因为 $|c\langle u_i,v_j\rangle|\le c<\pi/2$，位于反正弦的主值区间内。这是新嵌入的关键：舍入后的相关性与原内积精确成同一个比例，与具体的两个向量无关。

**定理（实 Grothendieck 不等式的 Krivine 上界）。** 对任意有限实矩阵 $A$，
$$
 B(A)\le V(A)\le\frac{\pi}{2\ln(1+\sqrt2)}B(A).
 \tag{274.3}
$$

**证明。** 第一不等式已说明。对 $V(A)$ 的任一组单位向量，应用式 (274.2)，得到
$$
 \frac{2c}\pi\left|\sum_{i,j}A_{ij}\langle u_i,v_j\rangle\right|
 =\left|\mathbb E\sum_{i,j}A_{ij}\varepsilon_i\eta_j\right|
 \le\mathbb E\left|\sum_{i,j}A_{ij}\varepsilon_i\eta_j\right|\le B(A).
$$
此论证未对 $A$ 的符号施加任何限制。对全部单位向量取上确界并除以 $2c/\pi>0$，即得式 (274.3)。证毕。

这证明了实 Grothendieck 常数存在，并给出一个明确的经典上界。它没有证明这个常数是最优常数；更强的估计需要别的构造。

## 274.4 与矩形和控制的联系

对 $A$ 定义矩形和范数
$$
 \|A\|_{\square}=\max_{S\subseteq[m],\ T\subseteq[n]}
 \left|\sum_{i\in S,j\in T}A_{ij}\right|.
$$
它也常称割范数（有些文献选不同的规范化系数）。有
$$
 \|A\|_{\square}\le B(A)\le4\|A\|_{\square}.
 \tag{274.4}
$$

**证明。** 固定矩形 $S\times T$。在行侧对 $i\in S$ 取确定符号一、其余行指标取独立公平符号；列侧对 $j\in T$ 取一、其余取公平符号，并让行列两组随机选择独立。所得符号乘积期望为 $\mathbf1_{i\in S}\mathbf1_{j\in T}$。所以矩形和是随机双线性符号和的期望，绝对值至多 $B(A)$，得左界。

反过来固定任意行列符号，分别按正负划分行列集合，双线性符号和是四个矩形和的带符号总和，绝对值至多四个矩形和绝对值之和，故至多 $4\|A\|_{\square}$。证毕。

如果 $A$ 的每一行和与每一列和均为零，那么还得到精确等式 $B(A)=4\|A\|_{\square}$。因为任意符号向量都可以写成 $2\mathbf1_S-\mathbf1$ 与 $2\mathbf1_T-\mathbf1$，将其代入双线性和后，由行和列和为零，除 $4\sum_{S\times T}A_{ij}$ 外其他项全部消失。这个范数关系连同式 (274.3)，使得向量松弛可以给任意矩阵的矩形偏差一个统一常数级证书。

## 习题

<div data-mb-exercise="ch274-ex01">

对 $c=\ln(1+\sqrt2)$，证明 $e^{-c}=\sqrt2-1$、$\sinh c=1$。解释构造中的两种张量映射为什么各自的范数都是一。

</div>

<div data-mb-exercise="ch274-ex02">

对 $\langle u,v\rangle=0,1,-1$ 的三种情形，计算新向量的交内积以及式 (274.2) 对应的符号相关值。为什么内积为一时，新向量 $U(u),W(v)$ 也未必相等？

</div>

<div data-mb-exercise="ch274-ex03">

说明在式 (274.1) 使用无限直和后，为什么仍然可以应用只为有限维欧氏空间定义的标准高斯向量？需要考虑多少维的有限子空间就足够？

</div>

<div data-mb-exercise="ch274-ex04">

对矩阵 $A=\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$，求 $\|A\|_\square$、$B(A)$ 和 $V(A)$ 的精确值，并核对式 (274.3) 与式 (274.4)。

</div>

<div data-mb-exercise="ch274-ex05">

对矩阵 $A=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$，直接枚举行符号求 $B(A)$；再取两个互相正交的列单位向量 $v_1,v_2$，将行向量分别选为和与差方向，求得一个 $V(A)$ 的下界。说明这一例如何展示向量松弛的严格优势。

</div>
