# 习题解答

## 第一章　双组分扩散失稳的模态判据

<div data-mb-solution="patterns-two-by-two-determinant-test-proof" data-mb-for="patterns-two-by-two-determinant-test">

**练习 1.1 解。** $\operatorname{tr}J=-2<0$，$\det J=2(-4)-(-3)3=1>0$，故均匀反应稳定。这里 $S=2\cdot6-4=8$，$q(s)=1-8s+6s^2$，两根为 $(4\pm\sqrt{10})/6$，之间为增长区间。在 $s=1$，迹是 $-2-7=-9$，行列式是 $1-8+6=-1$，故正特征值为 $(-9+\sqrt{85})/2$。

</div>

<div data-mb-solution="patterns-diffusion-ratio-threshold-proof" data-mb-for="patterns-diffusion-ratio-threshold">

**练习 1.2 解。** 条件 $S>0$ 成为 $p>4$。另一个条件是
$$
(p-4)^2-8p=p^2-16p+16>0 .
$$
二次式的根为 $8\pm4\sqrt3$，且较小根小于 $4$。与 $p>4$ 联立，得 $p>8+4\sqrt3$。对 $p=15$，$S=11$、判别式为 $1$，所以根为 $(11-1)/30=1/3$ 与 $(11+1)/30=2/5$，增长发生在其间。

</div>

<div data-mb-solution="patterns-signs-of-reaction-feedback-proof" data-mb-for="patterns-signs-of-reaction-feedback">

**练习 1.3 解。** 失稳要求 $S=a d_v+d d_u>0$。因为两个扩散系数都正，若 $a,d$ 均非正，则 $S\le0$。又因为 $a+d<0$，两者不能都正，并且一旦一个为正，另一个必为负。由 $\delta_0=ad-bc>0$ 得 $bc<ad<0$。若 $a>0$，迹不等式给 $-d>a$，而 $S>0$ 给 $a d_v>(-d)d_u>a d_u$，所以 $d_v>d_u$。

</div>

<div data-mb-solution="patterns-neutral-interval-endpoint-proof" data-mb-for="patterns-neutral-interval-endpoint">

**练习 1.4 解。** 模态矩阵为
$$
J_0-\tfrac14D_0=\begin{pmatrix}3/4&-2\\3&-8\end{pmatrix}.
$$
第二行是第一行的四倍，核由 $(8,3)^{\mathsf T}$ 张成。另一个特征值等于迹 $3/4-8=-29/4$。一个沿零方向的初始振幅在时间里恒等于初始值，因为常值函数已满足对应的线性常微分方程。

</div>

<div data-mb-solution="patterns-common-diffusion-rescaling-proof" data-mb-for="patterns-common-diffusion-rescaling">

**练习 1.5 解。** 新模态矩阵 $J-s(\kappa D)=J-(\kappa s)D$ 等于旧系统在谱参数 $\kappa s$ 处的矩阵。因而若旧增长区间是 $(s_-,s_+)$，新区间为 $(s_-/\kappa,s_+/\kappa)$，对应波数模长区间为 $(\sqrt{s_-}/\sqrt\kappa,\sqrt{s_+}/\sqrt\kappa)$。$\kappa=4$ 时，新谱区间是 $(1/16,1/8)$，波数模长区间是 $(1/4,1/(2\sqrt2))$。

</div>

## 第二章　有限区间的 Neumann 谱与模态选择

<div data-mb-solution="patterns-neumann-nonmonotone-length-proof" data-mb-for="patterns-neumann-nonmonotone-length">

**练习 2.1 解。** $L=3\pi$ 时 $s_n=n^2/9$，$s_1=1/9$ 过小，$s_2=4/9$ 在增长区间内，$s_3=1$ 及更高阶过大。只有 $n=2$ 增长，且无中性非零模态。$L=4\pi$ 时 $s_n=n^2/16$，$s_2=1/4$ 成为中性模态，$s_1$ 过小，$s_3=9/16$ 及更高阶过大，所以没有增长模态。随着 $L$ 增大，$n=2$ 的谱参数从区间内部下移至下端，而下一个模态尚未进入。

</div>

<div data-mb-solution="patterns-neumann-single-mode-length-window-proof" data-mb-for="patterns-neumann-single-mode-length-window">

**练习 2.2 解。** $s_2=(2\pi/L)^2$。代入 $1/4<(2\pi/L)^2<1/2$，得到 $2\sqrt2\,\pi<L<4\pi$。在较短端 $L=2\sqrt2\,\pi$ 时，$s_2=1/2$。在较长端 $L=4\pi$ 时，$s_2=1/4$。它们都是行列式为零的中性端点，故严格增长窗口不包含两端。

</div>

<div data-mb-solution="patterns-neumann-open-integer-count-proof" data-mb-for="patterns-neumann-open-integer-count">

**练习 2.3 解。** 整数须满足 $5<n<5\sqrt2$，而 $7<5\sqrt2<8$，所以计数公式给 $\lceil5\sqrt2\rceil-\lfloor5\rfloor-1=8-5-1=2$。允许指标为 $n=6,7$，谱值分别是 $36/100=9/25$ 和 $49/100$。$n=5$ 凑到下端 $s_5=1/4$，给一个非零中性模态。上端需要 $n=5\sqrt2$，无法由整数取得。

</div>

<div data-mb-solution="patterns-periodic-versus-neumann-proof" data-mb-for="patterns-periodic-versus-neumann">

**练习 2.4 解。** Neumann 基本非零波数是 $\pi/L=5/8$，最小正特征值为 $25/64$，它处于增长区间。其后第二个指标的特征值是 $25/16$，超过上端，所以恰有一个增长模态。周期条件的最小非零波数模长是 $2\pi/L=5/4$，最小正特征值为 $25/16$。虽然此特征值对应两种实函数余弦和正弦，二者的参数都过大，所以周期条件没有增长模态。

</div>

<div data-mb-solution="patterns-neutral-mode-time-evolution-proof" data-mb-for="patterns-neutral-mode-time-evolution">

**练习 2.5 解。** $s_1=(\pi/L)^2=1/2$，所以
$$
J_0-s_1 D_0=\begin{pmatrix}1/2&-2\\3&-12\end{pmatrix}.
$$
零特征向量可取 $(4,1)^{\mathsf T}$，特征值 $-23/2$ 的向量可取 $(1,6)^{\mathsf T}$。初值分解为 $(6/23)(4,1)^{\mathsf T}-(1/23)(1,6)^{\mathsf T}$。于是
$$
z_1(t)=\frac6{23}\begin{pmatrix}4\\1\end{pmatrix}
-\frac{\mathrm e^{-23t/2}}{23}\begin{pmatrix}1\\6\end{pmatrix},
$$
其极限为 $(24/23,6/23)^{\mathsf T}$。这是固定空间余弦上的非零中性极限，另一个时间分量衰减。

</div>

## 第三章　矩形的谱重数与耗散排除条件

<div data-mb-solution="patterns-square-eigenvalue-multiplicity-proof" data-mb-for="patterns-square-eigenvalue-multiplicity">

**练习 3.1 解。** 谱值为 $(m^2+n^2)/9$，所以要求 $9/4<m^2+n^2<9/2$。只可能取整数 $3,4$。因为两坐标平方在这个范围内只能是 $0,1,4$，和为 $3$ 无解，而和为 $4$ 时只能为 $(m,n)=(2,0),(0,2)$。特征值都是 $4/9$，空间重数为二，所以有两个独立增长方向。

</div>

<div data-mb-solution="patterns-equal-area-rectangle-no-growth-proof" data-mb-for="patterns-equal-area-rectangle-no-growth">

**练习 3.2 解。** 面积是 $(12\pi/5)(16\pi/15)=64\pi^2/25=(8\pi/5)^2$。若 $n\ge1$，矩形的 $s_{mn}$ 至少为 $(15/16)^2=225/256>1/2$。若 $n=0$，$m=1$ 的特征值为 $25/144<1/4$，$m\ge2$ 时至少为 $25/36>1/2$，故矩形无增长方向。正方形的 $s_{10}=s_{01}=25/64$ 给两个方向，次小正谱值超过增长区间。

</div>

<div data-mb-solution="patterns-rectangle-growth-and-neutrality-proof" data-mb-for="patterns-rectangle-growth-and-neutrality">

**练习 3.3 解。** 这里 $s_{mn}=(25/64)m^2+n^2/2$。$(1,0)$ 给 $25/64$，严格处于增长区间。$(0,1)$ 给 $1/2$，恰是中性右端。若两指标均正，最小值为 $25/64+1/2>1/2$。若任一指标至少为二，其相应平方项已经大于 $1/2$。常值 $(0,0)$ 的 $s=0$ 仍对应稳定的均匀反应。

</div>

<div data-mb-solution="patterns-equal-diffusion-transient-growth-proof" data-mb-for="patterns-equal-diffusion-transient-growth">

**练习 3.4 解。** 在 $s=1$ 时，$J-D$ 的对角元均为 $-2$，右上元为 $6$。第二个分量为 $\mathrm e^{-2t}$，第一分量用积分因子 $\mathrm e^{2t}$ 求得 $(1+6t)\mathrm e^{-2t}$。初始的能量导数为
$$
z(0)^{\mathsf T}(J-D)z(0)=(1,1)\cdot(4,-2)=2>0 .
$$
所以欧氏范数开始时增大。不过两个特征值都是 $-2$，且显式解整体随 $t\to\infty$ 衰减，故这个瞬时增大没有对应的正指数增长率。

</div>

<div data-mb-solution="patterns-diagonal-metric-condition-proof" data-mb-for="patterns-diagonal-metric-condition">

**练习 3.5 解。** 直接算出
$$
J^{\mathsf T}P+PJ=\begin{pmatrix}-2&4\\4&-4p\end{pmatrix}.
$$
对称矩阵的左上角是 $-2<0$，行列式为 $8p-16$，严格负定当且仅当 $p>2$。取 $p=4$，要验证 $\eta=1/4$，只需检验
$$
J^{\mathsf T}P+PJ+\tfrac12P=\begin{pmatrix}-3/2&4\\4&-14\end{pmatrix}\preceq0 .
$$
其左上角严格负，行列式为 $21-16=5>0$，于是严格负定，命题的条件成立。

</div>
