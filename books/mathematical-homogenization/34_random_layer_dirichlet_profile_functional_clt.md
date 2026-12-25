# 第三十四章　随机层的温度曲线不仅有高斯波动，它的两个端点还必须保持固定

第十一章计算了串联随机层的表观导热率和它的标量中心极限定理。然而两个端点之间的温度曲线也在波动：如果某一部分材料的热阻比平均值大，曲线既不能简单地整体上移，又必须维持共同的端温。下面以等宽独立随机层为例，证明整条温度曲线的函数型极限，解释为何极限是 Brownian bridge 而不是自由 Brownian motion，并给出有限层数下的精确协方差关系。

## 34.1 将曲线写成归一化的热阻原函数

设 $B_1,B_2,\ldots$ 是独立同分布的实随机变量，满足 $0<b_-\le B_i\le b_+<\infty$ 几乎处处，记 $\mu=\mathbb E B_i>0$，$\sigma^2=\operatorname{Var}B_i$。在单位区间 $[0,1]$ 取 $n$ 个等长层，令 $b_n(x)=B_i$ 当 $(i-1)/n\le x<i/n$，导热率为 $a_n=1/b_n$。定义
$$
 R_n(x)=\int_0^x b_n(y)dy,\qquad
 G_n(x)=\sqrt n(R_n(x)-\mu x).
 \tag{34.1}
$$

因此 $R_n(1)=n^{-1}\sum_{i=1}^n B_i$，而 $G_n$ 是中心化部分和按 $n^{-1/2}$ 缩放后作线性插值的随机过程。采用第十章的数学通量 $q_n=a_n u_n'$，无体源时 $q_n$ 是常数。给定固定的两端温度 $u_n(0)=u_0,u_n(1)=u_1$，令 $D=u_1-u_0$，则精确解为
$$
 q_n=\frac D{R_n(1)},\qquad
 u_n(x)=u_0+D\frac{R_n(x)}{R_n(1)},\qquad
 a_n^{\mathrm{app}}=\frac1{R_n(1)}.
 \tag{34.2}
$$

最后一个定义也适用于 $D=0$，因为它是材料的等效系数，并不需要实际除以温差。第十一章的强大数论证给 $R_n(x)\to\mu x$ 几乎处处于样本空间且关于 $x$ 一致，故均匀化温度为 $u(x)=u_0+Dx$。这是一阶确定性极限。

## 34.2 归一化分母扣掉了哪部分随机性

记 $W(x)$ 是 $[0,1]$ 上从零出发的标准 Brownian motion，其协方差为 $\min(x,y)$。我们使用经典独立同分布有限方差的 Donsker 函数型中心极限定理（在连续折线插值、统一范数的 $C([0,1])$ 版本）：(34.1) 的 $G_n$ 在分布意义弱收敛到 $\sigma W$。有界独立热阻层满足其假设；若 $\sigma=0$，$G_n$ 恒为零。

**定理 34.1（曲线与有效系数的联合涨落）。** 在 $C([0,1])\times\mathbb R$ 中，
$$
 \left(\sqrt n(u_n-u),\,\sqrt n(a_n^{\mathrm{app}}-1/\mu)\right)
 \ \Longrightarrow\
 \left(\frac{D\sigma}{\mu}\,[W(x)-xW(1)],\
          -\frac{\sigma}{\mu^2}W(1)\right).
 \tag{34.3}
$$

前者是常数倍的标准 Brownian bridge，其与后一个高斯变量相互独立（常数随机量也视为独立）。

**证明。** 直接使用精确公式 (34.2)，得
$$
 \sqrt n(u_n(x)-u(x))=\frac{D[G_n(x)-xG_n(1)]}{R_n(1)},\qquad
 \sqrt n(a_n^{\mathrm{app}}-1/\mu)
 =-\frac{G_n(1)}{\mu R_n(1)} .
$$
一致范数下的取端点和线性积分算子都是连续映射；$R_n(1)\to\mu$ 几乎必然且 $R_n(1)\ge b_->0$。由连续映射及 Slutsky 定理的乘积形式得到 (34.3)。

标准 Brownian bridge $W(x)-xW(1)$ 是零均值高斯过程，协方差 $\min(x,y)-xy$。与 $W(1)$ 的协方差为 $\operatorname{Cov}(W(x),W(1))-x\operatorname{Var}(W(1))=x-x=0$。联合高斯性质使任何有限多个桥取值和 $W(1)$ 独立；过程连续，$C([0,1])$ 的 Borel 信息由有理点取值生成，故整个桥过程与 $W(1)$ 独立。证毕。

若 $D\ne0,\sigma>0$，在内点 $x$ 的温度涨落方差为 $(D\sigma/\mu)^2x(1-x)$，在两端恰为零，且在中点达到最大。对于同时观测曲线和数学通量 $q_n=D a_n^{\mathrm{app}}$，它们的极限波动也独立。这里说的是极限的独立，不是所有有限样本数下已严格独立。

## 34.3 有限层数也有桥的协方差形状

记 $S_n=\sum_{i=1}^n B_i$，$P_i=B_i/S_n$。这些相对热阻满足 $\sum P_i=1$，且联合分布对层编号交换不变。令 $v_n=\operatorname{Var}(P_1)$，对 $n\ge2$ 有
$$
 \mathbb E P_i=1/n,\qquad
 \operatorname{Cov}(P_i,P_j)=-\frac{v_n}{n-1}\quad(i\ne j).
 \tag{34.4}
$$

第一式来自交换性和固定总和；第二式来自 $\operatorname{Var}(\sum P_i)=0$，所有不同指标协方差相等。以下仍假设无体源。

**命题 34.2（精确均值与协方差）。** 对任意 $n$，$\mathbb E u_n(x)=u(x)$ 在全区间成立。对 $n\ge2$，格点 $x=k/n,y=l/n$（$k,l=0,\ldots,n$）满足
$$
 \operatorname{Cov}(u_n(k/n),u_n(l/n))
 =D^2\frac{v_n}{n-1}\,[n\min(k,l)-kl].
 \tag{34.5}
$$
而 $n^2v_n\to\sigma^2/\mu^2$。

**证明。** 格点温度 $u_n(k/n)=u_0+D\sum_{i=1}^kP_i$，所以由 (34.4) 求期望得 $u_0+Dk/n$；在相邻格点之间线性插值，整条曲线都有精确均值。对格点的双和协方差，恰有 $\min(k,l)$ 对指标相等，$kl-\min(k,l)$ 对不同；用 (34.4) 得 (34.5)。又 $nP_1=B_1/(S_n/n)\to B_1/\mu$ 几乎必然，且 $0<nP_1\le b_+/b_-$。由支配收敛，前两阶矩都收敛，故 $\operatorname{Var}(nP_1)\to\operatorname{Var}(B_1/\mu)$，即所求。证毕。

这也从直接有限样本计算核对了函数型极限的协方差。在格点 $k_n/n\to x,\ l_n/n\to y$ 上，令 (34.5) 乘 $n$ 并取极限，得到 $(D\sigma/\mu)^2(\min(x,y)-xy)$。特别地，有限层的温度均值没有偏差，并不与表观导热率存在正的 Jensen 偏差（第十一章）矛盾：两者的分子分母不一样，温度使用的是归一化的部分热阻。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 设 $B_i$ 以相等概率取 $1$ 与 $3$，$u_0=0,u_1=4$。求极限桥在 $x=1/2$ 的方差、表观系数极限涨落方差以及二者的极限协方差。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 在 $n=2$、$B_i$ 以相等概率取 $1,3$、$D=1$ 时，枚举中点温度与其精确方差（取 $u_0=0$），并核对 (34.5)。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 对 $0\le x\le y\le1$，求 (34.3) 中温度极限桥在两点的协方差，并求其在 $x\ne y$ 时的增量方差。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 证明任意有限 $n$ 的温度 $u_n(x)$ 与 $a_n^{\mathrm{app}}$ 的协方差均为零。说明为何这不必然意味着有限样本下独立，并用练习 34.2 的模型给出反例。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 证明 $\sqrt n\|u_n-u\|_\infty$ 依分布收敛到哪一个随机变量？若 $D=0$ 或 $\sigma=0$，分别讨论其退化情况。

</div>
