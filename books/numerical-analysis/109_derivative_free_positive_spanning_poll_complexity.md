# 第一百零九章 正生成方向轮询的无导数下降与评价复杂度

信赖域和三次正则化方法需要梯度乃至 Hessian 的信息。但如果目标函数来自一次数值仿真，只能得到函数值，仍可通过有限组试探方向取得可验证的一阶驻点。关键不是简单测试许多点，而是方向覆盖的定量性质，以及在不能下降时如何反推出梯度范数界。例如只有正负坐标方向时，一轮最多测试两倍维数的点；若改用较少或方向分布不均的集合，失败轮询所能提供的驻点保证也会改变。

## 109.1 从正生成到余弦覆盖

设 $D=\{d_1,\ldots,d_m\}\subset\mathbb R^n$ 是有限组单位向量。称它正生成 $\mathbb R^n$，若每个向量都可表示为 $d_i$ 的非负系数线性组合。定义方向覆盖常数
$$
\kappa=\min_{\|g\|=1}\max_{d\in D}(-g^Td).
$$
如果 $D$ 正生成，则对每个非零 $g$，至少存在一个 $d$ 使 $g^Td<0$：否则任何非负组合均与 $g$ 内积非负，但 $-g$ 是非负组合，矛盾。单位球紧而最大值函数连续，所以 $\kappa>0$。于是每个 $g\ne0$ 有试探方向满足 $g^Td\le-\kappa\|g\|$。

反之，若 $\kappa>0$，有限点的凸包 $K=\operatorname{conv}D$ 必包含原点的某个邻域。否则原点在 $K$ 外或在边界，从有限维分离或支撑超平面定理找到非零 $g$ 使 $g^Td_i\ge0$ 对全部方向成立，矛盾。原点邻域中的任意小向量可表示为凸组合，放大即得到任意向量的非负线性组合。因此这两个条件等价。

最简单一组是 $D=\{\pm e_i:1\le i\le n\}$，此时 $\max_d(-g^Td)=\max_i|g_i|=\|g\|_\infty$，且 $\|g\|_\infty\ge\|g\|/\sqrt n$，在所有分量绝对值相等时等号成立。所以 $m=2n,\kappa=1/\sqrt n$。若只使用正坐标方向则一般不能正生成，例如梯度所有分量为正时这些方向全部上升。

## 109.2 完整轮询及失败证书

设 $f:\mathbb R^n\to\mathbb R$ 连续可微、有下界 $f_*$，且梯度全局 $L$-Lipschitz（$L>0$）。固定充分下降参数 $\sigma>0$、缩小因子 $0<\theta<1$、初始步长 $\Delta_0>0$。在当前点 $x_k$ 及轮询尺度 $\Delta_k$，计算所有 $f(x_k+\Delta_k d)$，$d\in D$，选其中最小值的方向 $d_k$。

- 若 $f(x_k)-f(x_k+\Delta_kd_k)\ge\sigma\Delta_k^2$，成功，取 $x_{k+1}=x_k+\Delta_kd_k,\Delta_{k+1}=\Delta_k$。
- 否则失败，取 $x_{k+1}=x_k,\Delta_{k+1}=\theta\Delta_k$。

算法不需要梯度；只在证明时用积分形式的下降引理
$$
f(x+\Delta d)\le f(x)+\Delta\nabla f(x)^Td+\frac L2\Delta^2,\qquad \|d\|=1.
$$
从方向覆盖选择 $d$，其真实下降至少 $\kappa\|\nabla f(x)\|\Delta-L\Delta^2/2$。当完整轮询失败时，所有试探下降都小于 $\sigma\Delta^2$，因此
$$
\boxed{\|\nabla f(x)\|\le\frac{\sigma+L/2}{\kappa}\Delta.}
$$
注意这是失败点的梯度证书，而非仅由 $\Delta$ 小就推断当前梯度小。完整轮询失败才意味着覆盖方向没有通过测试，提前结束未检查的方向会失去这个结论。

## 109.3 取得指定精度的评价代价

令目标 $\|\nabla f(x)\|\le\varepsilon$，$\varepsilon>0$，定义
$$
\delta_\varepsilon=\frac{\kappa\varepsilon}{\sigma+L/2}.
$$
在首次出现轮询失败且 $\Delta_k\le\delta_\varepsilon$ 时终止并输出 $x_k$，上节证书保证目标。虽然实现可能没有 $L$ 的先验上界，但这个定量停止规则需要一个已知的 $L$ 上界；若没有，只能把步长和梯度界的常数作为分析关系，而不能宣称按无已知参数的停止即认证梯度。

证明有限终止和最坏代价如下。记
$$
\underline\Delta=\min(\Delta_0,\theta\delta_\varepsilon)>0,\qquad F_0=f(x_0)-f_*.
$$
在终止前后所有已测试尺度均至少 $\underline\Delta$：步长只在非终止失败处缩小，而那时旧尺度 $>\delta_\varepsilon$，所以新尺度 $>\theta\delta_\varepsilon$。每成功一次真实下降至少 $\sigma\underline\Delta^2$。由于失败不改变点、$f$ 有下界，成功次数 $N_s$ 至多 $F_0/(\sigma\underline\Delta^2)$。另一方面每失败一次尺度乘 $\theta$，非终止失败次数不会超过
$$
N_f^{\rm nonterm}\le
\max\left(0,\left\lceil\frac{\log(\Delta_0/\delta_\varepsilon)}{\log(1/\theta)}\right\rceil\right).
$$
再加一次终止失败。若不终止，则总共只有有限个成功与失败，矛盾于迭代继续进行，所以终止确实发生。完整轮询每次最多 $m$ 个新函数值，保留当前点的真实函数值（初始需一次评价），总评价数上界为
$$
1+m\left(
\frac{F_0}{\sigma\underline\Delta^2}
+1+\max\left(0,\left\lceil\frac{\log(\Delta_0/\delta_\varepsilon)}{\log(1/\theta)}\right\rceil\right)
\right).
$$
在其他参数固定、$\varepsilon\downarrow0$ 时，成功次数为 $O(\varepsilon^{-2})$，失败次数仅 $O(\log(1/\varepsilon))$。显式代入坐标方向的 $\kappa=1/\sqrt n$、$m=2n$ 可看到直接使用这个粗界时评价主项按 $n^2\varepsilon^{-2}$ 增长，本证明未声称维数依赖最优。

## 109.4 不停止运行的全序列梯度收敛

若不设置终止条件，假定始终按照第2节运行。由有下界的目标值，每个固定正尺度下成功次数有限。因此失败无限发生，$\Delta_k\to0$，而失败点的梯度范数依证书趋于零。当然，仅这条失败子序列还不足以证明每一步的梯度趋零。

完整轮询的最小值选择有更强的性质：成功时，实际下降至少
$$
f(x_k)-f(x_{k+1})\ge
\kappa\|\nabla f(x_k)\|\Delta_k-\frac L2\Delta_k^2.
$$
假设存在 $\varepsilon>0$ 使任意晚仍能遇到 $\|\nabla f(x_k)\|\ge\varepsilon$ 的点。因为失败无限且其梯度趋零，从足够晚的这样的 $k$ 开始，存在首个 $j>k$ 使 $\|\nabla f(x_j)\|<\varepsilon/2$。在 $k,\ldots,j-1$ 上梯度至少 $\varepsilon/2$，且可要求 $\Delta_i\le\kappa\varepsilon/(2L)$。任何成功步便满足
$$
f(x_i)-f(x_{i+1})\ge\frac{\kappa\varepsilon}{4}\Delta_i .
$$
由梯度 Lipschitz 界和路径长度，
$$
\frac{\varepsilon}{2}<\|\nabla f(x_k)-\nabla f(x_j)\|
\le L\|x_k-x_j\|\le L\sum_{\substack{k\le i<j\\i\text{ 成功}}}\Delta_i .
$$
加总下降得 $f(x_k)-f(x_j)>\kappa\varepsilon^2/(8L)$。然而 $f(x_i)$ 单调有界，故任意足够晚的两个点之间的函数值差都小于该固定正数，矛盾。于是
$$
\|\nabla f(x_k)\|\longrightarrow0 .
$$
这个证明强调了选择完整轮询中的最佳值的作用。如果只在找到第一个充分下降方向后接受，失败证书和有限容差计数仍成立，但上述全序列证明不能直接使用最佳方向的强下降式。

## 习题

<div data-mb-exercise="ch109-ex01">

证明正生成与正余弦覆盖常数等价，并精算坐标正负方向的覆盖常数。

</div>
<div data-mb-exercise="ch109-ex02">

从 Lipschitz 梯度的积分公式证明下降引理，并据完整轮询失败推出梯度范数证书。

</div>
<div data-mb-exercise="ch109-ex03">

证明终止尺度的统一下界、成功与失败次数及总函数评价数的估计，说明需要哪些已知常数。

</div>
<div data-mb-exercise="ch109-ex04">

对于无限运行的完整最佳方向轮询，证明全序列梯度趋零，特别说明如何从失败子序列推广到所有步。

</div>
<div data-mb-exercise="ch109-ex05">

取 $f(x)=\|x\|^2/2$、$D=\{\pm e_i\}$。精确写出最佳轮询成功条件及失败梯度界；对 $x=(a,\ldots,a)$、$a\ge0$，说明证书的常数不能任意缩小。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
