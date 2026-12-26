# 习题解答

## 第一章　方位和轴线要怎样平均

<div data-mb-solution="direction-01-01-answer" data-mb-for="direction-01-01">

**解 1.1。** 两个方向的第一坐标都为 $\sqrt3/2$。第二坐标分别为 $-1/2,1/2$，按权重合为 $1/4$。于是
$$
m=(\sqrt3/2,1/4)^\top,\qquad R=\sqrt{3/4+1/16}=\sqrt{13}/4.
$$
两个坐标都正，平均方向的角度为 $\arctan((1/4)/(\sqrt3/2))=\arctan(1/(2\sqrt3))$。最小风险为 $2-\sqrt{13}/2$。把这个方向的单位向量 $m/R$ 代回 $2-2a^\top m$，也得到同一个风险值。

</div>

<div data-mb-solution="direction-01-02-answer" data-mb-for="direction-01-02">

**解 1.2。** 展开平方得 $\|v_i-v_j\|^2=2-2v_i^\top v_j$。常数项经两个权重求和得 $2$，内积项为 $2(\sum_i w_i v_i)^\top(\sum_jw_jv_j)=2R^2$。左侧的每项非负，和为零当且仅当任意两个正权重的观测方向相同。因而这一条件等价于 $R=1$。

四个等间隔方位的合成向量为零，所求和为 $2$。也可以直接在十六个有序对中计数。四个相同方向对距离为零，八个直角对的距离平方为 $2$，四个对径对的距离平方为 $4$。给每对权重 $1/16$ 得到 $(8\cdot2+4\cdot4)/16=2$。

</div>

<div data-mb-solution="direction-01-03-answer" data-mb-for="direction-01-03">

**解 1.3。** 倍角后水平轴给出 $1$，竖直轴给出 $-1$，所以 $B=2p-1$。$p>1/2$ 时最优轴为水平轴，$p<1/2$ 时为竖直轴。$p=1/2$ 时 $B=0$，所有轴都最优。最小代价为 $1-|2p-1|$。

用投影矩阵计算，$M=\operatorname{diag}(p,1-p)$，最大特征值为 $\max(p,1-p)$，所以最小代价也可以写成 $2(1-\max(p,1-p))$。当两个特征值相等时，整个平面都是最大特征空间。否则最大特征空间是对应较大权重的轴，给出相同的唯一性判别。

</div>

<div data-mb-solution="direction-01-04-answer" data-mb-for="direction-01-04">

**解 1.4。** 由向量的三角不等式及 $\|v_i\|=1$，有
$$
\|m_q-m_w\|=\left\|\sum_i(q_i-w_i)v_i\right\|\le\sum_i|q_i-w_i|=:D.
$$
若 $D<r\le R_w$，则 $\|m_q\|\ge R_w-D>0$。第 1.3 节的标准化估计给出两方向的弦长至多为 $2D/R_w\le2D/r$。

反过来，取四方向 $e_1,-e_1,e_2,-e_2$，初始权重均为 $1/4$。令 $w$ 把 $-e_1$ 的质量 $\epsilon$ 转给 $e_1$，令 $q$ 把 $-e_2$ 的质量 $\epsilon$ 转给 $e_2$，其中 $0<\epsilon<1/4$。于是 $m_w=2\epsilon e_1$、$m_q=2\epsilon e_2$，且 $D=4\epsilon$。虽然这个差可任意小，报告方向始终相差 $\pi/2$，在弦长上的距离始终为 $\sqrt2$。

</div>

<div data-mb-solution="direction-01-05-answer" data-mb-for="direction-01-05">

**解 1.5。** 第一组数据给 $M=\operatorname{diag}(1/2,1/3,1/6)$，最大特征值 $1/2$ 的方向只能来自第一坐标轴，所以最优轴唯一且最小代价为 $1$。

第二组数据的 $M=\operatorname{diag}(2/5,2/5,1/5)$。最大特征空间是第一、第二坐标轴张成的平面，最优集合包含这个平面内通过原点的每条轴，最小值为 $2(1-2/5)=6/5$。例如由 $(e_1+e_2)/\sqrt2$ 生成的轴，与三个坐标轴都不同，但它的坐标全部落在最大特征空间，因此同样最优。

</div>

## 第二章　圆周上的似然与均匀性检验

<div data-mb-solution="direction-02-01-answer" data-mb-for="direction-02-01">

**解 2.1。** 两个单位复数为 $e^{\mathrm i\phi}e^{\pm\mathrm i\delta}$。相加后除以 $2$ 得 $m_2=e^{\mathrm i\phi}\cos\delta$，所以 $R_2=\cos\delta\in(0,1)$。中心估计是 $\phi$（模 $2\pi$），集中度唯一解满足 $A(\widehat\kappa)=\cos\delta$。

$\delta=0$ 时两个读数相同，$R_2=1$，所有有限集中度都可以通过继续增大集中度来提高最大似然，因此不存在有限解。$\delta=\pi/2$ 时两个单位复数反向，$R_2=0$，最优集中度为零，所有角度都对应同一个均匀拟合密度。

</div>

<div data-mb-solution="direction-02-02-answer" data-mb-for="direction-02-02">

**解 2.2。** 若两个分布相等，则它们的总体合成向量相等，即 $A(\kappa)e^{\mathrm i\mu}=A(\kappa')e^{\mathrm i\mu'}$。先取绝对值得 $A(\kappa)=A(\kappa')$，再用 $A$ 严格递增得 $\kappa=\kappa'$。若这个参数为正，$A(\kappa)>0$，除去其长度便有 $e^{\mathrm i\mu}=e^{\mathrm i\mu'}$。如果参数为零，定义 2.1 里的密度与角度无关。反过来，正集中度的两个参数都相同会给同一密度，两个集中度都为零也会给同一密度。这覆盖了所有情形。

</div>

<div data-mb-solution="direction-02-03-answer" data-mb-for="direction-02-03">

**解 2.3。** 取 $c=\cos t$。在 $\kappa$ 接近零时，指数函数的 Taylor 余项对 $|c|\le1$ 可统一控制。整周内 $\cos t$ 与 $\cos^3 t$ 的积分都为零，因为作平移 $t\mapsto t+\pi$ 会改变符号。$\cos^2 t$ 的积分为 $\pi$。于是
$$
\begin{aligned}
Z(\kappa)&=2\pi+(\kappa^2/2)\pi+O(\kappa^4),\\
Z'(\kappa)&=\int_{-\pi}^\pi c e^{\kappa c}\,\mathrm dt=\pi\kappa+O(\kappa^3).
\end{aligned}
$$
除法给 $A(\kappa)=\kappa/2+O(\kappa^3)$。若 $R\downarrow0$，其反函数 $\kappa=A^{-1}(R)$ 也趋于零。充分小的 $\kappa$ 满足 $A(\kappa)\ge\kappa/4$，故 $\kappa=O(R)$。将 $R=\kappa/2+O(\kappa^3)$ 改写为 $\kappa=2R+O(\kappa^3)$，再代入这个量级界，得到 $A^{-1}(R)=2R+O(R^3)$。

</div>

<div data-mb-solution="direction-02-04-answer" data-mb-for="direction-02-04">

**解 2.4。** 整体旋转角度 $\gamma$ 将每个单位复数乘以 $e^{\mathrm i\gamma}$。新的平均同样乘这个单位复数，长度保持为 $R_n$，因此 $2nR_n^2$ 不变。

样本量为 $100$ 时，$n\alpha=100/20=5$，阈值为 $r=1/\sqrt5$。样本量为 $10$ 时，$n\alpha=10/20=1/2$，阈值是 $\sqrt2$。由于 $R_n\le1$，第二个阈值下不存在拒绝样本。检验水平的有限样本保证仍成立，此时拒绝概率恰为零。

</div>

<div data-mb-solution="direction-02-05-answer" data-mb-for="direction-02-05">

**解 2.5。** 四个单位复数分别为 $1,\mathrm i,-1,-\mathrm i$，平均为零。它们各自的四次方都等于 $1$，所以 $\mathbb E e^{4\mathrm i\Theta}=1$。在均匀分布中，$(2\pi)^{-1}\int_{-\pi}^{\pi}e^{4\mathrm i t}\,\mathrm dt=0$，因为四周整数倍的复指数积分相消。

在四点分布下，第四谐波读数 $|n^{-1}\sum_j e^{4\mathrm i\Theta_j}|$ 恒等于 $1$。在均匀分布下，对实部和虚部各用强大数律，则读数几乎必然趋于零。用任一固定阈值 $c\in(0,1)$，把读数超过 $c$ 的样本归给四点分布。这一规则在四点分布下总判正确，在均匀分布下错判的概率由控制收敛趋于零。

</div>
