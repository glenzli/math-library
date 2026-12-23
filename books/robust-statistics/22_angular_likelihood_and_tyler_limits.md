# 第二十二章　半径没有方差，也能给形状画误差条吗

在[第二十一章](21_tyler_shape_geodesics_and_iteration.md)中，任意拉长一条读数都没有移动 Tyler 形状，但真的把两条方向转到同一直线上，却可能让估计根本不存在。现在把这种差别带进抽样：每条读数的长度可以有很长的尾巴，甚至没有均值，而方向仍能给出正常的误差条。关键不是证明一个不存在的协方差收敛，而是先定清楚究竟识别了什么，再在球面上计算估计所用的信息。我们从单位球的四阶矩出发，求出误差的维数因子，并用一处单点污染检验这个因子。

## 22.1　角度模型：只识别椭圆的形状

设 $p\ge2$ 固定，$\sigma$ 是单位球 $\mathbb S^{p-1}$ 上的均匀概率测度，$U\sim\sigma$。设已知的中心已移至零，观测为
$$
X=R S_*^{1/2}U,\qquad R>0\text{ 且有限几乎处处},\qquad S_*\succ0,\quad \det S_*=1.
$$
不必要求 $R$ 与 $U$ 独立，也不用给 $R$ 任何可积矩。观测方向 $V=X/\|X\|$ 的分布完全不含 $R$；重复抽样时要求这些观测记录独立同分布。

**命题 22.1（球角密度与识别）。** 一般正定形状参数 $S$ 诱导的 $V$ 相对于 $\sigma$ 的密度为
$$
f_S(v)=(\det S)^{-1/2}(v^\mathsf TS^{-1}v)^{-p/2},\qquad v\in\mathbb S^{p-1}.
\tag{22.1}
$$
两个参数给出同一分布，当且仅当二者成正比例；设定 $\det S=1$ 后，形状唯一确定。

**证明。** 令 $G\sim N_p(0,I_p)$。由正交旋转不变性，其单位方向是均匀的，所以 $S^{1/2}G$ 的方向与 $V$ 同分布。对其高斯密度写 $x=rv$，沿半径积分得到
$$
(\det S)^{-1/2}\int_0^\infty r^{p-1}e^{-r^2(v^\mathsf TS^{-1}v)/2}\,dr
$$
乘上与 $v,S$ 无关的因子。将 $r$ 乘 $\sqrt{v^\mathsf TS^{-1}v}$ 并与 $S=I_p$ 的积分相比，便得 (22.1)。相同的密度先是几乎处处相等，再由连续性及球面测度的完全支撑变成处处相等；对两边取 $-2/p$ 次幂可见两个精度二次型成正比例。二次型在整个球面上的值确定对称矩阵，行列式归一消掉唯一的尺度自由度。

样本负对数似然乘 $2/n$ 正是 $\log\det S+(p/n)\sum_i\log(v_i^\mathsf TS^{-1}v_i)$，在归一截面上就是 (21.1)。由于角密度处处正且相对于球面均匀测度连续分布，任意不多于 $p$ 条独立样本几乎必然线性无关：逐条加入时，先前张成的真子空间在球面上测度为零。故只要 $n>p$，第二十一章的严格条件几乎处处成立。

这个参数不是量纲完整的协方差。若 $R$ 独立于 $U$ 且 $\mathbb ER^2<\infty$，则 $\operatorname{Cov}(X)=(\mathbb ER^2/p)S_*$；若 $R$ 没有二阶矩，即使在径向独立的模型里，这种协方差也可能根本不存在。单纯的空间方向矩 $\mathbb E(VV^\mathsf T)$ 也是另一个量。例如在平面 $S_*=\operatorname{diag}(a,a^{-1})$，其两个特征值比是 $a$，却不是 $S_*$ 的比 $a^2$（见练习 22.1）。

## 22.2　均匀球面的信息有一个简单常数

由仿射变换公式先把 $S_*$ 白化到 $I_p$；这不需要知道半径，也不表示实际估计时应把未知真值输入算法。记 $\mathcal T=\{H=H^\mathsf T:\operatorname{tr}H=0\}$，内积是 $\langle H,K\rangle=\operatorname{tr}(HK)$。用 $S=e^H$ 参数化形状，样本目标为
$$
\ell_n(H)=\frac pn\sum_{i=1}^n\log(U_i^\mathsf T e^{-H}U_i).
\tag{22.2}
$$

**引理 22.2（球面的二阶与四阶矩）。** $\mathbb E(UU^\mathsf T)=I_p/p$，且对任意实对称矩阵 $H,K$，
$$
\mathbb E[(U^\mathsf THU)(U^\mathsf TKU)]=\frac{\operatorname{tr}H\operatorname{tr}K+2\operatorname{tr}(HK)}{p(p+2)}.
\tag{22.3}
$$

**证明。** 符号反转让含某一奇数次坐标的项消失；坐标对称令 $a=\mathbb EU_1^4$、$b=\mathbb EU_1^2U_2^2$ 分别适用于所有单坐标和不同坐标。旋转 $\pi/4$ 得 $a=(2a+6b)/4$，故 $a=3b$。平方展开 $\sum_jU_j^2=1$ 得 $1=pa+p(p-1)b=p(p+2)b$；由坐标对称同样给出二阶矩。代回二次型乘积，三种坐标配对分别给迹之积和两个 $\operatorname{tr}(HK)$。

**定理 22.3（形状的渐近正态）。** 在白化坐标令 $\widehat S_n$ 为样本的行列式归一 Tyler 形状，$n\to\infty$ 时，
$$
\widehat S_n-I_p=(p+2)\left(\frac1n\sum_iU_iU_i^\mathsf T-\frac{I_p}{p}\right)+o_{\mathbb P}(n^{-1/2}).
\tag{22.4}
$$
因此对固定 $H,K\in\mathcal T$，标准化误差在这些方向上的联合正态极限，其协方差为
$$
\Gamma(H,K)=\frac{2(p+2)}p\operatorname{tr}(HK).
\tag{22.5}
$$
此处协方差指极限正态向量的协方差，并未由收敛分布直接断言所有有限样本估计的二阶矩收敛。

**证明。** 在 (22.2) 的原点，一条读数对梯度的贡献为 $I_p-pUU^\mathsf T$。沿 $H,K$ 的混合二阶导数则为
$$
p\left[U^\mathsf T\frac{HK+KH}{2}U-(U^\mathsf THU)(U^\mathsf TKU)\right].
$$
由 (22.3)，平均 Hessian 在 $\mathcal T$ 上为 $\mathcal H=(p/(p+2))\operatorname{Id}$。经验梯度为 $O_{\mathbb P}(n^{-1/2})$，原点经验 Hessian 依大数律趋于 $\mathcal H$。在原点周围一个固定小球，每条球面读数的三阶导数有统一界：指数矩阵的导数连续，且 $U^\mathsf Te^{-H}U\ge e^{-\|H\|_{\rm op}}$。因此取足够小的球，以趋于一的概率，球中样本 Hessian 一直有严格正下界 $c\operatorname{Id}$。

在该事件下，对半径为 $\delta$ 的球面，$\ell_n(H)-\ell_n(0)\ge-\delta\|\nabla\ell_n(0)\|+\tfrac12 c\delta^2>0$ 的概率趋于一。球内存在一个内部最小点，其梯度为零；全局最小唯一，且沿正定矩阵连接曲线凸，所以该内部驻点就是 $\widehat H_n=\log\widehat S_n$。沿从零到 $\widehat H_n$ 的线段积分 Hessian，下界给出 $\|\widehat H_n\|\le\|\nabla\ell_n(0)\|/c=O_{\mathbb P}(n^{-1/2})$。再用同一积分恒等式，整个线段上的样本 Hessian 是 $\mathcal H+o_{\mathbb P}(1)$，从而
$$
\widehat H_n=-\mathcal H^{-1}\nabla\ell_n(0)+o_{\mathbb P}(n^{-1/2}).
$$
$\widehat S_n=I_p+\widehat H_n+O_{\mathbb P}(n^{-1})$ 给出 (22.4)。最后用 (22.3) 算出 $U^\mathsf THU$ 与 $U^\mathsf TKU$ 的协方差，对有界的独立向量应用多元中心极限定理，即得 (22.5)。

在原坐标，仿射变换把归一化误差写成 $S_*^{-1/2}\widehat S_n S_*^{-1/2}-I_p$：因 $\det S_*=1$，这里不用再乘尺度因子。结论适用于固定维数、中心已知、形状正定的抽样；若维数与样本数一同增长，或用同一批数据先估中心，不可直接沿用这条证明。

## 22.3　污染的影响取决于朝向，不取决于距离

对于均匀球面基准，把一个单位方向 $v$ 以比例 $\epsilon$ 混入，得 $P_\epsilon=(1-\epsilon)\sigma+\epsilon\delta_v$。记 $S(P_\epsilon)$ 为将 (22.2) 的样本平均换成该总体平均后得到的行列式一形状。

**命题 22.4（单位形状处的影响）。** 对固定单位方向 $v$，$S(P_\epsilon)$ 在 $\epsilon=0$ 的右导数为
$$
\operatorname{IF}(v)=(p+2)(vv^\mathsf T-I_p/p).
\tag{22.6}
$$
其算子范数上界为 $(p+2)(1-1/p)$，与产生该方向的原始读数半径无关。

**证明。** 原点的总体梯度对 $\epsilon$ 的导数为 $I_p-pvv^\mathsf T$，对 $H$ 的雅可比矩阵为 $\mathcal H$，可逆。隐函数定理在 $\epsilon=0$ 附近给出平滑的驻点分支。均匀部分有正质量时，对任一非平凡的矩阵连接曲线，均匀方向几乎都不落在单个特征空间，因此这一部分严格凸；点质量部分凸。驻点于是唯一全局最优。对梯度等式求导再从 $H$ 转到 $e^H$，得到 (22.6)。矩阵 $vv^\mathsf T-I_p/p$ 沿 $v$ 的特征值为 $1-1/p$，正交补上的特征值为 $-1/p$，故范数结论成立。

这并不意味着把一定比例的读数同时转向也只有小影响。平面中若有近一半方向都沿同一条直线，形状会剧烈拉长。练习 22.4 给出连续总体加一条方向的精确曲线；它在零污染附近的切线有限，在比例到一半时却已无有限椭圆。下结论前要先分清是在改变一条的半径、给一条方向无穷小权重，还是把许多条方向堆在一起。

## 22.4　误差条只告诉了哪一部分

半径未知甚至没有二阶矩，仍可估沿各方向的**相对**尺度。球角密度提供了识别，球面的四阶矩给出 $\mathcal H$ 与极限方差，影响函数则告诉我们一条异常方向会怎样改变椭圆。这个模型和参数化可参读 Tyler 的[球角高斯模型论文](https://doi.org/10.1093/biomet/74.3.579)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1（单位方向矩不是形状）。** 设 $p=2$、$S=\operatorname{diag}(a,a^{-1})$，$a>0$。令 $U=(\cos\theta,\sin\theta)$，其中 $\theta$ 在一周上均匀。用 $t=\tan\theta$ 证明 $\mathbb E V_1^2=a/(1+a)$，并写出 $\mathbb E(VV^\mathsf T)$。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2（两个方向误差）。** 当 $p=3$ 时，求 $\mathbb EU_1^4$、$\mathbb EU_1^2U_2^2$。利用 (22.5) 计算 $\sqrt n(\widehat S_{11}-\widehat S_{22})$ 与 $\sqrt n\widehat S_{12}$ 的极限方差及协方差，假设真形状为 $I_3$。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3（没有二阶矩的样本）。** 在 $p=2$ 的单位形状模型，令 $R$ 与 $U$ 独立，且 $\mathbb P(R>r)=r^{-3/2}$（$r\ge1$）。说明原读数的两个对角二阶矩是否有限。给出 $\log(\widehat S_{11}/\widehat S_{22})$ 的渐近标准误，并解释换另一种半径规律为何不改变它。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4（接近一半的方向污染）。** 当 $p=2$ 且 $P_\epsilon=(1-\epsilon)\sigma+\epsilon\delta_{e_1}$ 时，利用反射对称与 (22.1)，或用练习 22.1 的方向矩，计算 $0\le\epsilon<1/2$ 的精确形状及 $\epsilon=1/2$ 时是否仍有正定最优点。把零点导数与 (22.6) 核对。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5（固定轴与排序后的特征值）。** 当 $p=2$、真形状为单位阵时，求 $\sqrt n\log(\widehat\lambda_1/\widehat\lambda_2)$ 的极限分布，其中 $\widehat\lambda_1\ge\widehat\lambda_2$ 是样本形状特征值。解释为何不能把练习 22.3 的标量正态极限直接用于这项排序后的比值。

</div>
