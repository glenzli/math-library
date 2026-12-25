# 第二十五章　拿到一个两比特态，哪四个测量方向最能拉开经典界

上一章知道存在达到两倍根号二的联合态，但手里的状态通常不是理想的 Bell 态。对给定的两比特密度矩阵，每边各选两个空间方向，直接扫四个球面既费力，也分不清近似最大与真最大。本章把最优值化成一个三阶相关矩阵的两个奇异值；再用两个态族说明，证明已有纠缠和证明这项试验能越过经典界，为什么不是一回事。

## 25.1　两个方向的和与差，自动给一对正交轴

记 $(\sigma_1,\sigma_2,\sigma_3)=(X,Y,Z)$，把非退化的二值投影测量写成 $\boldsymbol a\cdot\boldsymbol\sigma$，其中 $\boldsymbol a$ 是实单位向量；这两个投影各有一个维度。固定两比特状态 $\rho$，令实相关矩阵
$$
 T_{ij}=\operatorname{tr}(\rho\,\sigma_i\otimes\sigma_j),\qquad 1\le i,j\le3.
$$
那么方向 $\boldsymbol a,\boldsymbol b$ 的相关值是 $\boldsymbol a^{\mathsf T}T\boldsymbol b$。对 [CHSH](24_chsh_local_bound_and_tsirelson_operator_square.md) 的四项组合，
$$
 S=\boldsymbol a_0^{\mathsf T}T(\boldsymbol b_0+\boldsymbol b_1)
       +\boldsymbol a_1^{\mathsf T}T(\boldsymbol b_0-\boldsymbol b_1).
$$
两条 $\boldsymbol b$ 都是单位向量，所以和、差必定正交，且两者长度平方之和为四。因而可写
$$
 \boldsymbol b_0+\boldsymbol b_1=2\cos\theta\,\boldsymbol c,\qquad
 \boldsymbol b_0-\boldsymbol b_1=2\sin\theta\,\boldsymbol d,
$$
其中 $\boldsymbol c,\boldsymbol d$ 正交单位，$0\le\theta\le\pi/2$。若有一项为零，沿其对应方向补任意正交单位向量即可。反过来任意这样选取的三元组都来自两个单位方向。

**定理 25.1（最优的非退化方向）。** 若 $\lambda_1\ge\lambda_2\ge\lambda_3\ge0$ 为 $T^{\mathsf T}T$ 的特征值，则上述方向测量的 CHSH 最大绝对值为
$$
 S_{\rm axes}=2\sqrt{\lambda_1+\lambda_2}.
 \tag{25.1}
$$

**证明。** 先对两条 $\boldsymbol a$ 分别取与 $T\boldsymbol c,T\boldsymbol d$ 同向（若为零，则任取），再对 $\theta$ 最大化，得到 $2\sqrt{\|T\boldsymbol c\|^2+\|T\boldsymbol d\|^2}$。取 $T^{\mathsf T}T$ 的正交本征基 $e_i$，有
$$
 \|T\boldsymbol c\|^2+\|T\boldsymbol d\|^2
   =\sum_i\lambda_i w_i,\qquad
 w_i=|e_i^{\mathsf T}\boldsymbol c|^2+|e_i^{\mathsf T}\boldsymbol d|^2 .
$$
这里 $0\le w_i\le1$，因为 $w_i$ 是单位向量 $e_i$ 在所选平面上的投影模平方，且 $\sum_iw_i=2$。故加权和至多 $\lambda_1+\lambda_2$；选最大两个特征方向的平面达到。以上最大化的是正值，若要取反号可同时翻转两条 $\boldsymbol a$，所以也是绝对值最大。$\square$

对最大特征方向 $\boldsymbol c,\boldsymbol d$，具体可令 $(\cos\theta,\sin\theta)$ 沿 $(\|T\boldsymbol c\|,\|T\boldsymbol d\|)$ 的方向；两者都为零时随意。这一步给的不只是上界，还给了实现的设置。原判别见 [Horodecki 等人的论文](https://doi.org/10.1016/0375-9601(95)00214-N)。

## 25.2　若允许某个设置恒定输出，最大值还有保底的二

**命题 25.2（包含退化观测量）。** 若允许全部二值投影测量，包括恒定输出，其最优值为 $\max(2,S_{\rm axes})$。即使放宽为任意二值 POVM，最大值也不变。因此能否违反 CHSH 仍只看 $\lambda_1+\lambda_2>1$。

**证明。** 对比特而言，自伴矩阵若平方为单位阵，或是单位 Pauli 方向，或是 $\pm I$。只要存在一个 $\pm I$，该侧两个观测量就交换；上一章的平方恒等式约束 $|S|\le2$。四个都取 $+I$ 便可达到二。

对于二值 POVM，观测量是两个效果之差，其特征值落在 $[-1,1]$；反过来任意此类自伴矩阵都构成一个二值 POVM。固定另外三项时，对剩余矩阵 $A$ 的目标是实线性的 $\operatorname{tr}(AK)$，$K$ 自伴。在 $K$ 的本征基里，对角元至多为一且至少为负一，取 $A$ 各对角元为对应特征值的符号（零特征值随意取 $\pm1$）就能实现最大，且 $A^2=I$。从紧集合上的一个全局最大值逐一替换四个变量，每次都不会降低目标，故最优值可由投影测量达到。绝对值的负号可在一侧同时改号，所以也纳入同一结论。$\square$

因此，极度混合的状态在真实的空间测量方向上可能达不到二，但如果某些设置只是直接宣布结果，就至少能达到经典的二。比较报告时，要看所谓“最大值”采用了哪一类设置。

## 25.3　白噪声把纠缠阈值与违反阈值分开

对纯态 $|\psi_\alpha\rangle=\cos\alpha\,|00\rangle+\sin\alpha\,|11\rangle$，$0\le\alpha\le\pi/4$，Pauli 相关矩阵为
$$
 T=\operatorname{diag}(\sin2\alpha,-\sin2\alpha,1).
$$
例如 $X\otimes X$ 交换两个基向量，$Y\otimes Y$ 交换且取负号，$Z\otimes Z$ 在两项上都取正号；一个因子翻转而另一不翻转的交叉期望为零，$X\otimes Y,Y\otimes X$ 的两个虚贡献也相消。于是最优值为 $2\sqrt{1+\sin^2 2\alpha}$，只要 $\alpha>0$ 就严格超过二。任意两比特纯态可经局部基变换写成这个 Schmidt 形式，因此同一结论适用于任意纠缠的两比特纯态。

再取混合态 $\rho_p=p|\Psi^-\rangle\langle\Psi^-|+(1-p)I/4$，$0\le p\le1$。此时 $T=-pI_3$，所以非退化方向最优值为 $2\sqrt2\,p$，仅在 $p>1/\sqrt2$ 时违反 CHSH。而[可分八面体判别](23_bell_diagonal_separability_and_pauli_octahedron.md)给可分当且仅当 $3p\le1$。所以 $1/3<p\le1/\sqrt2$ 是明确的反例区间：这些状态有纠缠，却没有任何这类 CHSH 设置使其越过经典界。这个结论不等于为它们的所有可能试验都构造了局部模型。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　在边界上找出测量设置。** 对 Bell 对角状态 $T=\operatorname{diag}(4/5,-3/5,3/5)$，先核对状态的四个 Bell 概率为非负，再求方向测量的最大值，并找一组达到它的方向。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　换局部基不应改变最优值。** 说明局部酉共轭在 Pauli 的实无迹空间上给正交变换，证明 $T$ 在两侧乘正交矩阵后 (25.1) 不变。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　略有纠缠的纯态，最优轴已经倾斜。** 令 $\alpha=\pi/12$，给出最优 CHSH 值和一组实现它的测量方向；说明哪两条方向是供第二方取和差的主轴。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　处于两个阈值之间意味着什么。** 取文末 $\rho_p$ 的 $p=1/2$。算出其最小部分转置本征值、非退化方向的 CHSH 最优值和允许恒定输出后的最优值。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　用非投影效果为什么也不能更高。** 设给定一个实线性优化项 $\operatorname{tr}(AK)$，其中 $K=K^*$，$-I\le A\le I$。证明最优值就是 $\sum_i|\kappa_i|$，$\kappa_i$ 是 $K$ 的本征值；说明若某个 $\kappa_i=0$，为何仍能选出 $A^2=I$ 的最优点。

</div>

[查看习题解答](SOLUTIONS.md#第二十五章)
