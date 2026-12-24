# 第十六章　一个光点落进像素后，丢掉了多少定位信息

理想探测器能告诉我们每个光子落下的连续坐标；普通像素只告诉我们它在哪一格。即使点扩散形状完全已知，这两种记录也不等价。一个很宽的像素正好盖住光点时，微小位移几乎不改变它数到的光子；让同一个光点落在宽像素的交界，左右计数反而能提供方向信息。本章把这个差别算成 Fisher 信息，并用条件方差将损失精确定位在“同一格内看不见的位置”。像素足够窄时，这份损失的首项还能化成一个简单的平方律。

## 16.1 区间积分是像素的概率，不是中心点采样

考虑一维已知宽度 $\sigma>0$ 的高斯点扩散函数
$$
\varphi_\sigma(z)=(2\pi\sigma^2)^{-1/2}\exp(-z^2/(2\sigma^2)).
$$
连续落点 $X$ 的密度是 $\varphi_\sigma(x-\theta)$，未知量 $\theta$ 是光点位置。网格步幅 $h>0$、偏移 $\delta$，格 $j\in\mathbb Z$ 为 $[\ell_j,u_j)=[\delta+jh,\delta+(j+1)h)$，记录格号 $J$。其概率与导数为
$$
p_j(\theta)=\int_{\ell_j}^{u_j}\varphi_\sigma(x-\theta)\,dx,\qquad
p_j'(\theta)=\varphi_\sigma(\ell_j-\theta)-\varphi_\sigma(u_j-\theta).
\tag{16.1}
$$
求导时边界固定：只用换元 $z=x-\theta$ 再对两个端点求导。所有 $p_j>0$、总和为一。无论比较哪种格相位，求局部位置的导数都按选定的 $\delta,h$ 固定计算。

**定义 16.1（格号的单位光子信息）。** 单个光子的 Fisher 信息是格对数概率导数的平方期望：
$$
I_{h,\delta}(\theta)=\sum_j p_j(\theta)\left(\frac{p_j'(\theta)}{p_j(\theta)}\right)^2.
$$
连续落点的对数密度导数为 $S=(X-\theta)/\sigma^2$，因此连续信息 $I_{\rm cont}=\mathbb E_\theta S^2=1/\sigma^2$。

## 16.2 条件方差给出恰好的信息亏损

**定理 16.2（分箱信息亏损）。** 单光子格号的信息恰为
$$
I_{h,\delta}(\theta)=\frac1{\sigma^2}
-\frac{\mathbb E_\theta[\operatorname{Var}(X\mid J)]}{\sigma^4},
\qquad
0<I_{h,\delta}(\theta)<\frac1{\sigma^2}.
\tag{16.2}
$$
并且 $I_{\rm cont}-I_{h,\delta}(\theta)\le h^2/(4\sigma^4)$。

**证明。** 对固定格，密度关于位置的导数为 $(x-\theta)\varphi_\sigma(x-\theta)/\sigma^2$，其积分就是式（16.1）的 $p_j'$。故 $p_j'/p_j=\mathbb E_\theta(S\mid J=j)$。平方取期望，再用全方差公式
$$
\mathbb E_\theta S^2
=\mathbb E_\theta\bigl[\mathbb E_\theta(S\mid J)^2\bigr]
 +\mathbb E_\theta\operatorname{Var}(S\mid J),
$$
便给精确亏损；该式还保证无穷和收敛。每一格的条件分布在非空区间上有正密度，方差严格正，所以严格少于连续信息。若格的两个端点距 $\theta$ 不相同，则式（16.1）导数不为零；总能选到这样的格，故信息严格正。条件方差不大于用格中心作为近似值所得的条件均方误差，而相差的模至多 $h/2$，由此得上界。

**推论 16.3（合并像素只会丢信息）。** 若细记录 $L$ 可以决定粗记录 $J$，则 $I_J\le I_L$，且两者之差为
$$
\mathbb E_\theta\bigl[(\mathbb E_\theta(S\mid L)-\mathbb E_\theta(S\mid J))^2\bigr].
$$
这也说明什么情况下合并不花代价。

**证明。** 设 $U=\mathbb E_\theta(S\mid L)$。由 $J$ 是 $L$ 的函数，有 $\mathbb E_\theta(U\mid J)=\mathbb E_\theta(S\mid J)$。再用一次全方差公式即得所列差值；差为零当且仅当细格的得分期望在每个粗格内不再随细格变化。

如果无背景，一次曝光的期望光子数为 $F$，它不随 $\theta$ 变；各光子独立落下，条件在总数上，格号光子得分求和。该和条件方差是光子数乘单位信息，因为每个格得分的均值为 $\mathbb E_\theta S=0$。若总数为泊松的 $F$ 均值，这次曝光的总 Fisher 信息正好为 $F I_{h,\delta}(\theta)$。下章再处理有背景、视野裁切以及通量未知时应如何改写。

## 16.3 细格的平方律与粗格的两种极端

**定理 16.4（足够细时的首项）。** 固定 $\sigma>0$，当 $h\downarrow0$ 时，
$$
I_{h,\delta}(\theta)=\sigma^{-2}-\frac{h^2}{12\sigma^4}+o(h^2),
\tag{16.3}
$$
余项对 $\theta,\delta$ 的相对格相位一致。

**证明。** 固定 $R>0$，看所有与 $[\theta-R,\theta+R]$ 相交的格。对 $h\le1$，格内 $|x-\theta|\le R+1$，所以对数密度的空间导数模至多 $(R+1)/\sigma^2$。于是同一格的最大与最小密度之比至多 $\exp((R+1)h/\sigma^2)$，和把一个格缩成单位长度后的均匀密度之比也在这个数及其倒数之间。格内缩放变量 $(X-(\ell_j+u_j)/2)/h$ 的一、二阶条件矩因此一致趋于均匀分布在 $[-1/2,1/2]$ 上的一、二阶矩，其方差是 $1/12$。其他各格的缩放后条件方差至多 $1/4$，合计概率不超过 $\Pr(|X-\theta|>R)$；这个尾概率不依赖相位。先令 $h$ 趋零，再令 $R$ 趋无穷，得到 $\mathbb E_\theta[\operatorname{Var}(X\mid J)]/h^2\to1/12$，代回式（16.2）即得。

**命题 16.5（粗格时是否靠近边界至关重要）。** 若每个宽度 $h$ 下选择格相位使 $\theta$ 恰在某格中心，当 $h\to\infty$ 时格号信息趋于零；若选择 $\theta$ 恰在格边界，则信息趋于 $2/(\pi\sigma^2)$。

**证明。** 居中时，中心格的得分为零；所有其余格的信息和不超过 $\mathbb E_\theta[S^2\mathbf 1_{\{|X-\theta|\ge h/2\}}]$，这是对每格条件均值使用 Cauchy–Schwarz 后相加。该尾矩趋零。边界处，紧邻的左右两格概率都趋于 $1/2$，两导数趋于 $\mp\varphi_\sigma(0)$；它们的信息和趋于 $4\varphi_\sigma(0)^2=2/(\pi\sigma^2)$。剩余各格的信息同样受从距离 $h$ 开始的尾二阶矩控制，因而消失。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 直接求一个像素格的 $p_j'(\theta)$。解释为什么光点位于某格中心时该格导数为零，而光点位于公共边界时，两侧邻格的导数异号。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 若探测器只记录落点在固定阈值 $t$ 左边还是右边，求在 $\theta=t$ 处的单位信息，并与连续坐标的信息比较。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 取 $\sigma=2,h=1$，仅用定理 16.2 的通用界给出任意格相位下的单位信息范围；若总期望光子数为 $64$，给整次曝光的信息范围。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 把连续网格中相邻的两个细格合为一个粗格。对高斯位置模型，说明这次合并为何一定带来严格的信息亏损，而不仅是不增加。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 记 $D_h=I_{\rm cont}-I_{h,\delta}(\theta)$。求 $h\downarrow0$ 时 $D_h/D_{h/2}$ 的极限，解释为什么只知道通用方差上界不能得出这个极限。

</div>
