# 习题解答

## 第一章　固定线索与收敛

<div data-mb-solution="solution-associative-scalar-rate" data-mb-for="associative-scalar-rate">

**练习 1.1 解答。** 单线索预测等于其权重。由命题 1.1 的递推，$v_t=2[1-(3/4)^t]$。前三次更新分别得到 $1/2,7/8,37/32$。前两次均低于一，第三次超过一，因此首次达到所给阈值的是第三次更新。

</div>

<div data-mb-solution="solution-associative-scalar-oscillation" data-mb-for="associative-scalar-oscillation">

**练习 1.2 解答。** 对 $\eta=3/2$，$v_t=1-(-1/2)^t$，奇数步在目标上方、偶数步在目标下方，偏差绝对值是 $2^{-t}$，所以趋于一。对 $\eta=2$，$v_t=1-(-1)^t$，在零与二之间交替，偏差绝对值恒为一，序列不收敛。

</div>

<div data-mb-solution="solution-associative-repeat-scaled-step" data-mb-for="associative-repeat-scaled-step">

**练习 1.3 解答。** $\|x\|_2^2=3$，所以预测误差每步乘以 $1-3\eta$。初始预测为零，故收敛到一要求且只要求 $0<\eta<2/3$。初始正交分量为零，由式 (1.3) 得极限 $x/3=(1/3,1/3,1/3)^\top$。当 $\eta=1/3$，误差乘数是零，一次更新便到达该向量。

</div>

<div data-mb-solution="solution-associative-invisible-direction" data-mb-for="associative-invisible-direction">

**练习 1.4 解答。** $\|x\|_2^2=2$，两个初始总预测都是零，式 (1.2) 给出 $p_t=2(1-2^{-t})$。从零出发的极限是 $2x/2=(1,0,1)^\top$。另一初始向量 $(1,3,-1)^\top$ 与 $x$ 正交，所以由式 (1.3) 一直保留这个完整的差向量。另一极限为 $(2,3,0)^\top$。差向量的第二个坐标从未出现，而第一、三个坐标的差在总预测中相消。

</div>

<div data-mb-solution="solution-associative-rate-recover" data-mb-for="associative-rate-recover">

**练习 1.5 解答。** 固定步长和目标时，相邻增量满足 $v_{t+2}-v_{t+1}=(1-\eta)(v_{t+1}-v_t)$。这里两个增量分别是 $3/4$ 和 $3/16$，所以 $1-\eta=(3/16)/(3/4)=1/4$，即 $\eta=3/4$。由首步 $3/4=\eta r$，得到 $r=1$。若连续预测均等于同一个数 $c$，首步增量满足 $\eta(r-c)=0$。已知 $\eta>0$，故目标只能是 $c$，但任何正步长都与这段恒定记录相容。

</div>

## 第二章　多线索投影与竞争

<div data-mb-solution="solution-associative-relaxed-double-cue" data-mb-for="associative-relaxed-double-cue">

**练习 2.1 解答。** 初始预测为二，误差为 $-1$。取 $\eta=1/2$ 得 $v_1=(3/2,-1/2)^\top$，两坐标和为一，且改变量平行法线 $(1,1)^\top$。因此它是正交投影。取 $\eta=1/4$ 得 $v_1=(7/4,-1/4)^\top$，两坐标和为 $3/2$，尚未到达要求的平面，只走了前一更新的半程。

</div>

<div data-mb-solution="solution-associative-two-line-cycle" data-mb-for="associative-two-line-cycle">

**练习 2.2 解答。** 第一个周期从 $(0,2)^\top$ 到 $(1,2)^\top$，再因组合误差为 $-2$ 到 $(0,1)^\top$。第二个周期依次到 $(1,1)^\top$、$(1/2,1/2)^\top$。共同解为 $(1,0)^\top$。两个步长对应的 $\rho_j$ 都是一，按式 (2.1)，一个周期对误差的矩阵为

$$
\begin{pmatrix}1/2&-1/2\\-1/2&1/2\end{pmatrix}
\begin{pmatrix}0&0\\0&1\end{pmatrix}
=
\begin{pmatrix}0&-1/2\\0&1/2\end{pmatrix}.
$$

第一周期末误差是 $(-1,1)^\top$。矩阵将这个方向乘以 $1/2$，所以后续每个周期末误差都比前一个周期末减半。

</div>

<div data-mb-solution="solution-associative-compound-unseen-coordinate" data-mb-for="associative-compound-unseen-coordinate">

**练习 2.3 解答。** 与两个模式都正交的方向由 $(1,-1,1)^\top$ 张成。写当前权重的三个坐标为 $(u_1,u_2,u_3)$，则 $u_1-u_2+u_3$ 在每步都保持为初值给出的一。再用两条目标方程 $u_1+u_2=1,\ u_2+u_3=2$，得到 $3-3u_2=1$。于是极限是 $(1/3,2/3,4/3)^\top$。两模式的平方范数都是二，故给定步长让两个 $\rho_j$ 都为一，满足定理 2.1 的条件。

</div>

<div data-mb-solution="solution-associative-blocking-soft-prior" data-mb-for="associative-blocking-soft-prior">

**练习 2.4 解答。** 第一次单独呈现 $A$ 后权重为 $(1/2,0)^\top$。再做一次，甲增加 $(1/2)(1-1/2)=1/4$，得 $(3/4,0)^\top$。呈现组合时，总预测只有 $3/4$，误差为 $1/4$，故两条线索各增加 $1/8$，结果为 $(7/8,1/8)^\top$。乙有正更新是由于这时甲还无法单独给出目标值一。

</div>

<div data-mb-solution="solution-associative-incompatible-cycle" data-mb-for="associative-incompatible-cycle">

**练习 2.5 解答。** 首步把 $z_k$ 变成 $z_k/2$，第二步变成 $z_{k+1}=z_k/4+1/2$。此递推的固定点为 $2/3$，且每周期相对固定点的误差乘以 $1/4$，故第二步后的值趋于 $2/3$。第一步后的值为 $z_k/2$，趋于 $1/3$。两个子序列的极限不同，整个逐时刻序列不收敛。单一权重也无法同时等于零和一两个目标。

</div>

## 第三章　随机均值、方差与轨迹

<div data-mb-solution="solution-associative-random-mean-two-cues" data-mb-for="associative-random-mean-two-cues">

**练习 3.1 解答。** 对两个等概率模式取平均得到

$$
M=\frac12\begin{pmatrix}2&1\\1&1\end{pmatrix},\qquad
g=\begin{pmatrix}1/2\\0\end{pmatrix}.
$$

$M$ 的迹为 $3/2$、行列式为 $1/4$，故特征值为 $(3\pm\sqrt5)/4$，最大者为 $(3+\sqrt5)/4$。由定理 3.1，步长区间为 $0<\eta<8/(3+\sqrt5)$。取 $\eta=1/2$ 从零出发，第一步均值为 $\eta g=(1/4,0)^\top$。解 $M m=g$ 得唯一极限 $(1,-1)^\top$。

</div>

<div data-mb-solution="solution-associative-random-invisible-coordinate" data-mb-for="associative-random-invisible-coordinate">

**练习 3.2 解答。** $M=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$ 且 $g=(1/2,1/2)^\top$。非零特征值为一，给定步长 $\eta=1/2$ 满足均值收敛条件。方程 $M m=g$ 要求极限两个分量和为一。从 $(2,0)^\top$ 开始，任一次更新要么给两条线索加同一个数，要么两者都不变，故实际轨迹的分量差始终为二，均值也如此。联立和与差得到极限均值 $(3/2,-1/2)^\top$。

</div>

<div data-mb-solution="solution-associative-random-biased-variance" data-mb-for="associative-random-biased-variance">

**练习 3.3 解答。** 将 $p(1-p)=3/16$ 和 $\eta=1/2$ 代入式 (3.4)，得到

$$
\mathbb E v_t=\tfrac14(1-2^{-t}),\qquad
\operatorname{Var}(v_t)=\tfrac1{16}(1-4^{-t}).
$$

它们分别趋于 $1/4$ 与 $1/16$。目标零和一都以正概率独立出现，所以几乎必然各自出现无穷次。若权重序列有有限极限，则由递推得到的 $R_t=2v_{t+1}-v_t$ 也必收敛，这与两种目标反复出现矛盾。

</div>

<div data-mb-solution="solution-associative-random-dyadic-openings" data-mb-for="associative-random-dyadic-openings">

**练习 3.4 解答。** $v_3=(R_0+2R_1+4R_2)/8$，三次独立公平目标的八种组合给出 $j/8$，$j=0,\ldots,7$，每个概率 $1/8$。不小于 $3/4$ 的是 $6/8$ 与 $7/8$，故尾概率为 $1/4$。方差由式 (3.4) 直接得到 $(1/12)(1-4^{-3})=21/256$。也可从这八点的平方平均与均值 $7/16$ 计算，结果相同。

</div>

<div data-mb-solution="solution-associative-random-mean-masks-divergence" data-mb-for="associative-random-mean-masks-divergence">

**练习 3.5 解答。** 两种线索分别使误差 $v_t-1$ 乘以 $-2$ 与一。它们与此前的误差独立，平均乘数为 $(-2+1)/2=-1/2$，所以

$$
\mathbb E v_t-1=(-1/2)^t(v_0-1).
$$

均值趋于一。若 $N_t$ 是前 $t$ 次更新出现非零线索的次数，实际误差绝对值为 $2^{N_t}|v_0-1|$。非零线索几乎必然出现无穷次，因为从任意确定时刻起永远只抽到零线索的概率为零。初始误差非零，所以几乎每条轨迹的误差绝对值都趋于无穷。这一例的非零模式步长超过单步的稳定区间，均值的缩小来自平均时的符号抵消。

</div>
