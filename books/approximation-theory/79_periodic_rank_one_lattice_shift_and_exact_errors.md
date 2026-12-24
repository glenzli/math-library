# 第七十九章 周期秩一格点求积与随机平移精确误差

张量网格和稀疏网格通过坐标层级组织样本；秩一格点则把全部节点排成有限循环群，仅需一个整数生成向量。其误差由一组整频率上的同余条件决定，特别适合周期 Fourier 函数空间。随机整体平移不会改变这组同余条件，却能将不同频率的误差交叉项消除。因此同一格点规则的确定性最坏误差和随机化均方最坏误差有本质不同的精确表达。本章建立这些表达，下一章再讨论如何选择生成向量。

## 79.1 周期混合光滑空间

设 $\mathbb T^d=\mathbb R^d/\mathbb Z^d$，积分使用归一化 Lebesgue 测度。对 $k\in\mathbb Z^d$，记 $e_k(x)=e^{2\pi i k\cdot x}$。给定每个坐标的光滑指数 $s_j>1/2$，定义乘积权重

$$
w(k)=\prod_{j=1}^d\max(1,|k_j|)^{2s_j},\qquad
\|f\|_H^2=\sum_{k\in\mathbb Z^d}w(k)|\widehat f(k)|^2.
$$

这里的 Hilbert 空间可等价地定义成满足上述平方可和条件的 Fourier 系数序列。因为
$\sum_k w(k)^{-1}=\prod_j(1+2\zeta(2s_j))<\infty$，Cauchy–Schwarz 保证系数绝对可和，故每个元素有唯一的连续周期代表；所有点值求积以及逐项积分均合法。积分 $I(f)=\widehat f(0)$。

取 $N\ge2$，整数向量 $z\in\mathbb Z^d$，令 $Q_{N,z,\theta}$ 为带整体平移 $\theta\in\mathbb T^d$ 的秩一格点求积，

$$
Q_{N,z,\theta}(f)=\frac1N\sum_{\ell=0}^{N-1} f(\theta+\ell z/N).
$$

若 $\gcd(N,z_1,\ldots,z_d)=1$，这些点互不相同：若两个指标差 $h$ 给出同一点，则 $N$ 整除每个 $hz_j$，再由 Bézout 恒等式知 $N$ 整除 $h$。下文的 Fourier 公式在有重复节点时也成立，但样本数解释须区分。

定义对偶频率集合

$$
L^\perp=L^\perp_{N,z}=\{k\in\mathbb Z^d:k\cdot z\equiv0\pmod N\}.
$$

由有限几何级数，

$$
Q_{N,z,\theta}(e_k)=e_k(\theta)\mathbf1_{\{k\in L^\perp\}},
\qquad
Q_{N,z,\theta}(f)-I(f)=\sum_{k\in L^\perp\setminus\{0\}}\widehat f(k)e_k(\theta).
$$

## 79.2 固定平移的确定性最坏误差

固定 $\theta,z$，在 Hilbert 单位球上，记最坏绝对误差为 $E_{\rm det}$。由 Cauchy–Schwarz 得

$$
E_{\rm det}^2(N,z)=\sum_{k\in L^\perp\setminus\{0\}}w(k)^{-1}.
$$

上界能够达到：取在非零对偶频率上的系数 $C w(k)^{-1}e_{-k}(\theta)$，其余为零，$C$ 为平方权重总和的平方根倒数。该总和有限且非零（例如 $Ne_j$ 总属于对偶集合），所构造的范数为一且所有误差项同相。因 $w(-k)=w(k)$，构造也可用于实函数空间。故确定性最坏误差与固定平移的位置无关，但达到最大误差的函数可以依赖平移位置。

一维中取 $z$ 与 $N$ 互素，则非零对偶频率为 $Nm$，$m\in\mathbb Z\setminus\{0\}$，因而 $E_{\rm det}=\sqrt{2\zeta(2s)}\,N^{-s}$。多维时，低阶整数向量若意外满足同余式，可能让误差很大。

## 79.3 均匀随机平移的精确均方误差

令 $\Theta$ 是独立于固定输入 $f$ 的均匀随机平移。因为非零频率的均值为零，$Q_{N,z,\Theta}$ 无偏。再由 Fourier 正交性，

$$
\mathbb E_\Theta|Q_{N,z,\Theta}(f)-I(f)|^2
=\sum_{k\in L^\perp\setminus\{0\}}|\widehat f(k)|^2.
$$

这可先对有限 Fourier 多项式证明，再由绝对一致收敛推广，也可直接使用 Parseval 等式。注意全部节点使用同一个随机平移，而不是独立随机采样；样本之间一般相关。

在单位球上取上确界，得到最坏均方根

$$
E_{\rm rms}(N,z)^2=\max_{k\in L^\perp\setminus\{0\}}w(k)^{-1}.
$$

每个 $s_j>0$ 保证任何有限权重子水平集有限，故最小非零对偶频率权重确实达到。取一个达到最大值的 Fourier 模式，就得到等号；若限定实值输入，使用相应归一化余弦即可达到相同均方值。这里的上确界在随机平移抽样之前取，与先知道平移再选择输入的确定性最坏误差不同。如果重复 $R$ 个独立均匀平移并平均，仍然无偏且方差除以 $R$；总函数评价数不超过 $RN$，不能只算一次格点的开销。

一维中因此 $E_{\rm rms}=N^{-s}$。两种精确误差只差一个常数，但在多维中累计对偶频率的确定性误差与单个最小频率权重控制的均方误差可以差别更显著。

## 79.4 习题

<div data-mb-exercise="ch79-ex01">

若 $g=\gcd(N,z_1,\ldots,z_d)>1$，证明节点恰有 $N/g$ 个不同位置，每个重复 $g$ 次，并将规则写成一个缩小的格点规则。

</div>

<div data-mb-exercise="ch79-ex02">

在 $d=2$ 且 $z=(1,0)$ 时，计算 $E_{\rm det}^2$ 与 $E_{\rm rms}$。解释为何只沿第一坐标细化不能保证全空间上的一致收敛。

</div>

<div data-mb-exercise="ch79-ex03">

对一维 $N=4$、$z=1$、$f(x)=2\cos(8\pi x)+3\sin(16\pi x)+\cos(6\pi x)$，计算固定平移误差、随机平移的均方误差及平均 $R$ 个独立平移后的方差。

</div>

<div data-mb-exercise="ch79-ex04">

严格证明随机平移最坏均方根公式对实函数也达到等号，并说明该达到函数为何无需依赖 $\Theta$ 的实现值。

</div>

<div data-mb-exercise="ch79-ex05">

在独立平移重复平均的情况下，使用 Chebyshev 不等式给出固定 $f$ 的误差概率界，并以 Hilbert 范数写出统一的概率界。指出为何节点的相关性不妨碍这一重复策略。

</div>

[本章习题解答](SOLUTIONS.md#第七十九章)
