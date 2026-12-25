# 第三十七章　两个连续坐标组成的纯高斯态，为何单独看一边会得到热谱

上一章通过随机相干态混合得到了几何谱的单模热态。另一个产生混合态的机制并非外部随机性，而是将更大纯态的一部分自由度取偏迹。在两个连续坐标的 Hilbert 空间上，我们构造一个归一化的实高斯波函数，用上一章的热核直接获得 Schmidt 展开，随后计算约化熵、纯态偏转置谱，以及可观察的二次矩相关。

## 37.1 两个坐标共享的高斯纯态

设 $r\ge0$，$\mathcal H=L^2(\mathbb R)$，在 $\mathcal H\otimes\mathcal H=L^2(\mathbb R^2)$ 中定义
$$
 \Psi_r(x,y)=\frac1{\sqrt\pi}
  \exp\!\left[-\frac12\left(
     \cosh(2r)(x^2+y^2)-2\sinh(2r)xy\right)\right].
 \tag{37.1}
$$
矩阵
$$
 A_r=\begin{pmatrix}\cosh(2r)&-\sinh(2r)\\
                    -\sinh(2r)&\cosh(2r)\end{pmatrix}
$$
有本征值 $\exp(2r),\exp(-2r)>0$，故行列式为一。标准二维高斯积分给 $\int|\Psi_r|^2=1$。$r=0$ 时是两个振子基态 $\phi_0(x)\phi_0(y)$，$r>0$ 时交叉项不消失。此处 $r$ 只是连续的一族纯态参数，不必预先假定某种物理制备方法。

**命题 37.1（二次矩的结构）。** 对 $\Psi_r$，所有位置及动量均值为零。按位置向量 $(Q_1,Q_2)$ 和动量向量 $(P_1,P_2)$ 排列，二者实对称协方差块为
$$
 \Gamma_{QQ}=\frac12 A_r^{-1},\qquad
 \Gamma_{PP}=\frac12 A_r,\qquad
 \Gamma_{QP}=0.
 \tag{37.2}
$$

**证明。** $|\Psi_r|^2=\pi^{-1}\exp(-(x,y)A_r(x,y)^{\mathsf T})$，由中心高斯密度直接得均值零和位置块 $A_r^{-1}/2$。对任一坐标微分可得 $P_j\Psi_r=i(A_r \mathbf x)_j\Psi_r$，其中 $\mathbf x=(x,y)^{\mathsf T}$。所以两动量作用向量的实 Gram 矩阵为 $A_r(A_r^{-1}/2)A_r=A_r/2$；位置与动量作用向量的内积纯虚，故实对称交叉块为零。各动量均值为零亦由中心性给出。证毕。

例如每一个子系统的位置与动量局部方差均为 $\cosh(2r)/2$，但它们的跨子系统位置协方差为 $+\sinh(2r)/2$，动量协方差为 $-\sinh(2r)/2$。仅看各自方差并不能读出跨子系统的这些符号关系。

## 37.2 使用热核而不是逐级求偏迹

**定理 37.2（共同 Hermite Schmidt 展开）。** 令 $t=\tanh r\in[0,1)$，则
$$
 \Psi_r=\sqrt{1-t^2}\sum_{n=0}^\infty
               t^n\,\phi_n\otimes\phi_n
 \tag{37.3}
$$
在 $L^2(\mathbb R^2)$ 中收敛，并是 Schmidt 展开（省去零系数）。其两个约化密度算子均为热型密度算子 $\rho_{t^2}$，即其本征值为 $(1-t^2)t^{2n}$。

**证明。** 将 (37.1) 看作一张定义 Hilbert–Schmidt 积分算子的实对称核。其指数可写成
$$
 -\frac{\exp(-2r)}4(x+y)^2
 -\frac{\exp(2r)}4(x-y)^2 .
$$
上一章参数 $s=t$ 的热态参考核，即 (36.4) 中 $v=\nu=(1+t)/(2(1-t))=\exp(2r)/2$，有完全相同的指数，前置系数为 $\exp(-r)/\sqrt\pi$。故波函数核等于 $\exp(r)$ 倍的该热态积分核。由热态在 Hermite 基中的谱分解（36.1），其核展开于 $L^2(\mathbb R^2)$ 中收敛（热态本身为 Hilbert–Schmidt，Hermite 核组合也是 Hilbert–Schmidt）。乘 $\exp(r)$，得到 (37.3)，因为
$\exp(r)(1-t)=1/\cosh r=\sqrt{1-t^2}$。

由 $0\le t<1$，系数非负且平方和为一；两组 Hermite 系列分别正交归一，正是 Schmidt 展开。将全 pure state 投影按另一侧正交基取偏迹，得到约化本征值平方 $(1-t^2)t^{2n}$；也可先取有限 Schmidt 截断再在迹范数中取极限（偏迹为迹类上的连续映射）。证毕。

特别当 $r>0$ 时至少两个 Schmidt 系数严格正，因此 $\Psi_r$ 不是可分离的乘积纯态。约化热谱对应平均模态数 $t^2/(1-t^2)=\sinh^2 r$，并且由上一章的公式，其局部协方差系数应为 $\sinh^2 r+1/2=\cosh(2r)/2$，与 (37.2) 一致。

## 37.3 约化熵与偏转置的谱

**命题 37.3（两种纯态纠缠量）。** 每个约化态的纯度与熵为
$$
 \operatorname{tr}\rho_{\mathrm{red}}^2=
        \frac{1-t^2}{1+t^2}=\frac1{\cosh(2r)},\qquad
 S(\rho_{\mathrm{red}})=
       \cosh^2 r\log(\cosh^2 r)-\sinh^2 r\log(\sinh^2 r).
 \tag{37.4}
$$
设全态 $\rho=|\Psi_r\rangle\langle\Psi_r|$。在右侧 Hermite 基下定义偏转置 $\rho^{T_2}$，则此态的偏转置为迹类，且
$$
 \|\rho^{T_2}\|_1=\frac{1+t}{1-t}=\exp(2r),\qquad
 \log\|\rho^{T_2}\|_1=2r.
 \tag{37.5}
$$

**证明。** 约化态为 $\rho_{t^2}$，代入 (36.7) 立即得到 (37.4)。对偏转置，记 $a_n=\sqrt{1-t^2}t^n$。用 Schmidt 展开时 $\sum_n a_n^2=1$，且 $\sum_n a_n<\infty$。故
$$
 \rho^{T_2}
 =\sum_{n,m\ge0}a_n a_m\,
     |\phi_n\otimes\phi_m\rangle\langle\phi_m\otimes\phi_n|
$$
的绝对迹范数和不超过 $\sum_{n,m}a_na_m<\infty$，从而对该特殊态这是合法的迹类极限；不需要假定无限维偏转置对任意迹类算子均有界。它在每个对角方向 $\phi_n\otimes\phi_n$ 上的本征值为 $a_n^2$，在 $n<m$ 的二维子空间（交换两个指标）上的本征值为 $\pm a_n a_m$。这些子空间正交并覆盖整个 Hilbert 空间，故迹范数为 $\sum_n a_n^2+2\sum_{n<m}a_na_m=(\sum_n a_n)^2$。几何级数给 $(\sum a_n)^2=(1-t^2)/(1-t)^2=(1+t)/(1-t)$，再用双曲函数关系得 (37.5)。证毕。

全态一直是纯态，熵为零；约化熵越大，表示单独一侧缺少的整个双系统纯态信息越多。对 $r=0$ 的乘积情形该熵为零、偏转置迹范数为一，亦符合有限维纯态结果。

## 37.4 相关的降低并不表示每侧局部方差降低

由 (37.2)，两个组合算符的方差为
$$
 \operatorname{Var}(Q_1-Q_2)=\exp(-2r),\qquad
 \operatorname{Var}(P_1+P_2)=\exp(-2r).
 \tag{37.6}
$$
这些组合在 Schwartz 态上彼此交换：$[Q_1-Q_2,P_1+P_2]=i-i=0$。两个方差同时减小并不违反局部位置动量的不确定性。事实上每一侧的两种方差均为 $\cosh(2r)/2\ge1/2$。

作为对照，对任意一个乘积态（两个子系统均有有限二次矩），两侧不同系统的协方差为零，下式成立：
$$
 \operatorname{Var}(Q_1-Q_2)+\operatorname{Var}(P_1+P_2)\ge2 .
 \tag{37.7}
$$
原因是每侧的两个方差之和至少为一。对纯态由第三十五章不确定性界与算术几何平均不等式得到；对有有限二次矩的混合态，按正交谱分解成纯态，由全方差分解，混合态的方差不小于加权纯态方差之和。正权重的谱分量皆有有限局部二次矩，因为整体二次矩有限。对乘积态有限凸混合，方差同样至少是混合前的加权方差，故 (37.7) 仍成立。我们的高斯态 (37.1) 在 $r>0$ 时左侧为 $2\exp(-2r)<2$，与 Schmidt 展开的非乘积性一致。上述方差证明明确针对具有有限二次矩的乘积态及其有限混合；无限维一般可分离态的拓扑闭包与无界观测量的连续性需要额外论证，本章不使用它来证明 (37.1) 的纠缠。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 取 $r=\log2$，求 $\tanh r$、$\cosh(2r)$、约化谱的首个本征值、约化纯度与偏转置迹范数。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 不用 Schmidt 展开，直接对 (37.1) 求第一侧的偏迹积分核
$K_{\rm red}(x,x')=\int\Psi_r(x,y)\Psi_r(x',y)dy$，验证它与第三十六章热核的参数 $\nu=\cosh(2r)/2$ 一致。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 证明 $r>0$ 时约化态的熵严格随 $r$ 增长，并求 $r\downarrow0$ 时它的极限。全态的纯度有无变化？

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 求 $\operatorname{Var}(Q_1+Q_2)$ 与 $\operatorname{Var}(P_1-P_2)$，并与 (37.6) 比较。证明 $\operatorname{Var}(Q_1-Q_2)\operatorname{Var}(P_1-P_2)=1$，指出这两个组合的对易子。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 用 (37.3) 的前 $N+1$ 项作归一化截断纯态 $\Psi_{r,N}$，求它与 $\Psi_r$ 的内积绝对值平方，并求其约化密度算子与原约化密度算子的迹范数距离。先取 $r>0,N\ge0$。

</div>
