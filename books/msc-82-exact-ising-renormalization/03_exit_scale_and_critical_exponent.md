# 第三章　离开临界区需要多少次粗粒化

从临界耦合稍微挪开一点后，前几步的有效参数仍可能和临界值几乎相同。每做一次缩并，观察的端点距离却翻一倍。要把参数变化转换成空间尺度，可以先找出迭代首次离开一个固定临界区的时刻，再把步数换成图距离。计算时，每一步都可以用临界处的导数近似，还需要检查这些近似误差在退出前会积累多少。

## 3.1　规定一个可计算的退出尺度

沿用[第二章](02_diamond_hierarchy_and_fixed_point.md)的 $\Phi(K)=\log\cosh(2K)$ 和正不动点 $K_c$。记 $\lambda=\Phi'(K_c)$，所以 $1<\lambda<2$。固定一个足够小的半径 $\rho>0$，要求 $K_c-\rho>0$。当 $0<|\delta|<\rho$ 时，从 $K_0=K_c+\delta$ 出发，令

$$
N_\rho(\delta)=\min\{n\ge0:\ |K_n-K_c|\ge\rho\},\qquad
L_\rho(\delta)=2^{N_\rho(\delta)}.
$$

依照定理 2.2 的流向，任何非零初始偏差最终都会离开这个邻域，因此最小值存在。第二章的图距离计算说明 $L_\rho$ 是第一次退出时对应的端点距离。通过定义退出区域，可以将空间尺度和所需的迭代步数明确对应。

## 3.2　逐步控制线性化误差

**定理 3.1（退出次数与长度指数）。** 选定足够小的 $\rho$ 后，令 $\delta$ 从任一侧趋向零，则

$$
N_\rho(\delta)=\frac{\log(1/|\delta|)}{\log\lambda}+O(1),\qquad
L_\rho(\delta)\asymp |\delta|^{-\nu},\qquad
\nu=\frac{\log2}{\log\lambda}. \tag{3.1}
$$

其中 $O(1)$ 对小 $\delta$ 一致，$\asymp$ 表示两者的比值夹在两个正的常数之间，常数可以依赖所选的 $\rho$。

**证明。** 写 $s_j=K_j-K_c$，记 $N=N_\rho(\delta)$。因为 $\lambda>1$，由导数连续性可选常数 $1<a<\lambda<b$，使 $a\le\Phi'(K)\le b$ 在 $|K-K_c|\le\rho$ 成立。若 $j<N$，中值定理给

$$
a|s_j|\le |s_{j+1}|\le b|s_j|.
$$

于是 $\rho\le|s_N|<b\rho$，且 $\sum_{j=0}^{N-1}|s_j|\le |s_N|/(a-1)$，其上界与初值 $\delta$ 无关。

又因 $\Phi$ 二次连续可微，Taylor 公式给出 $|s_{j+1}|/|s_j|=\lambda+O(|s_j|)$。上述比值至少为 $a$，故对数的误差也有一致界

$$
\log\frac{|s_{j+1}|}{|s_j|}=\log\lambda+O(|s_j|).
$$

把这些等式求和，再用偏差总和的上界，得到 $\log|s_N|-\log|\delta|=N\log\lambda+O(1)$。因为 $|s_N|$ 落在 $[\rho,b\rho)$，第一式成立。取两边相应的指数即得退出距离的常数倍估计。$\square$

## 3.3　如何解释这个指数

线性化只说明单步放大率靠近 $\lambda$；短时间的近似若直接乘上许多步，误差未必仍小。定理中单步误差乘积的对数可以求和，是因为直到退出前，各步的绝对偏差按至少一个固定倍数增长。最后几步占了误差总量的大部分，初始非常接近 $K_c$ 时增加的步骤只有很小的偏差。

例如当 $\delta$ 缩小到原来的千分之一，所增加的退出次数在 $\log(1000)/\log\lambda$ 附近，上下容许一个与原始小偏差无关的常数量。$1<\lambda<2$ 还给出 $\nu>1$。这个指数度量本册所定义的菱形层级格退出距离；若要解释另一种无限图上的远距离相关，需要先建立该图的缩并规律及其尺度与相关的对应。

## 习题

<div data-mb-exercise="diamond-unstable-derivative">

**3.1　临界导数的精确表达式。** 用 $t_c=\tanh K_c$ 写出 $\lambda$，说明其落在区间 $(1,2)$，并推知 $\nu$ 的一个严格下界。

</div>

<div data-mb-exercise="linear-exit-time-example">

**3.2　完全线性的对照。** 设偏差满足 $s_{j+1}=\tfrac32s_j$，取退出半径 $\rho=1/4$ 和初始偏差 $s_0=1/16$。算首次达到退出条件的步数与长度 $2^N$。

</div>

<div data-mb-exercise="changing-exit-radius">

**3.3　更改退出范围。** 设 $0<\rho_1<\rho_2\le\rho$，起始偏差小于 $\rho_1$。用证明中的下增长率 $a>1$，给出从第一次达到 $\rho_1$ 到第一次达到 $\rho_2$ 的步数上界。

</div>

<div data-mb-exercise="quadratic-correction-on-product">

**3.4　误差为什么不需要乘以步数。** 对 $s_{j+1}=\lambda s_j+\gamma s_j^2$、$\lambda>1,\ \gamma>0,\ s_0>0$，设按半径 $\rho$ 退出。把 $\log(s_N/s_0)-N\log\lambda$ 写成一项非负的和，并给出不依赖 $N$ 的上界。

</div>

<div data-mb-exercise="chain-zero-temperature-exit">

**3.5　一维链的另一条距离律。** 对第一章的 $t_{n+1}=t_n^2$，取 $t_0=1-\delta$，$0<\delta<\rho<1$。令 $N$ 为 $t_n\le1-\rho$ 的首次时刻。求 $2^N$ 关于 $\delta$ 的常数倍渐近，并比较所用的不动点与菱形模型的正不动点。

</div>
