# 第三十章　只存每段的事件数，究竟丢掉哪些统计信息

一台记录器本来能写下每次脉冲的到达时刻。为了减少存储，可以把时间分成若干格，只留下每格总数。这样的汇总不总是坏事：如果未知量只把每格的强度一起放大，格内几点先到没有额外意义。但如果未知量还会把同一格里的事件从开头挪到结尾，计数就抹掉了一部分证据。本章分别对完整记录与分格记录写似然，把这部分损失精确表示成格内得分的协方差，并用相对熵比较两套给定的强度。

## 30.1 总数之外还有一份格内位置律

在固定窗 $[0,T]$ 上令 $N$ 是非齐次 Poisson 过程。参数 $\theta$ 取连通开集 $\Theta\subset\mathbb R^d$，确定强度为 $\lambda_\theta(t)>0$，在每个参数值下对时间有上下正界。假设在参数的每个紧邻域上，强度及其一阶参数导数一致有界且强度有正下界；对每个固定时刻强度关于参数一阶连续可微。这些条件保证本章所需的交换积分、微分和取二阶矩。时间分格 $J_1,\ldots,J_m$ 为不相交的有正长度区间的划分，端点约定不影响概率。定义
$$
 \Lambda_\theta(J)=\int_J\lambda_\theta(t)\,dt,\qquad
 w_{\theta,J}(t)=\lambda_\theta(t)/\Lambda_\theta(J)
       \quad(t\in J).
$$
把[第二章](02_poisson_spatial_counting.md)的条件均匀推广到非齐次情形：每格总数互相独立，分别是参数 $\Lambda_\theta(J)$ 的 Poisson 变量；给定计数，每格独立地产生那样多个密度为 $w_{\theta,J}$ 的点，再按时序排列。核对办法是先在一格内任意细分，计数给定总数时由独立 Poisson 的联合式化为多项分布，格内小块概率为积分强度的比例。因此条件位置不是均匀的，除非强度在格内恒定。

**命题 30.1（精确时刻与分格的似然）。** 给定有序时刻 $0<t_1<\cdots<t_n<T$，全记录似然相对于各有序单纯形内的 Lebesgue 测度为
$$
 L_{\rm full}(\theta)=e^{-\Lambda_\theta([0,T])}
            \prod_{i=1}^n \lambda_\theta(t_i).
 \tag{30.1}
$$
给定分格计数 $n_j=N(J_j)$，分格似然为
$$
 L_{\rm bin}(\theta)=\prod_{j=1}^m
          e^{-\Lambda_\theta(J_j)}
          \frac{\Lambda_\theta(J_j)^{n_j}}{n_j!}.
 \tag{30.2}
$$
分格计数对该参数族充分，当且仅当每格的 $w_{\theta,J_j}$ 不依赖于参数（作为概率密度按几乎处处相等来理解）。

**证明。** 完整似然由 Poisson 总数质量与有序位置密度相乘得到：后者的排序因子 $n!$ 恰抵消总数式里的分母。空记录通常也有正概率，此时乘积取一，仍保留窗口末尾的无事件因子 $e^{-\Lambda_\theta([0,T])}$。分格似然直接来自独立 Poisson 计数。给定格数后，每格的条件密度由 $w_{\theta,J_j}$ 决定，故若这些分布与参数无关，分格计数充分。反过来，只看计数向量里第 $j$ 格为一，其余为零的事件：在任意参数下该向量都有正概率，一个点的位置密度必须不随参数改变，于是得到必要性。

## 30.2 信息损失是一张半正定的格内协方差

删去不会影响导数的常数后，定义单点得分 $s_\theta(t)=\nabla_\theta\log\lambda_\theta(t)$，并记 $\bar s_{\theta,J}=\int_J s_\theta(t) w_{\theta,J}(t)\,dt$。此处 Fisher 信息是整份得分的协方差，而不是事件数本身。由（30.1），完整得分为 $\int_0^T s_\theta(t)[N(dt)-\lambda_\theta(t)dt]$；由（30.2），分格得分为 $\sum_J\bar s_{\theta,J}[N(J)-\Lambda_\theta(J)]$。

**定理 30.2（分格的 Fisher 信息损失）。** 有
$$
 \begin{split}
 I_{\rm full}(\theta)&=\int_0^T\lambda_\theta(t)s_\theta(t)s_\theta(t)^{\mathsf T}\,dt,\\
 I_{\rm bin}(\theta)&=\sum_J\Lambda_\theta(J)\bar s_{\theta,J}\bar s_{\theta,J}^{\mathsf T},\\
 I_{\rm full}(\theta)-I_{\rm bin}(\theta)&=\sum_J\Lambda_\theta(J)
        \operatorname{Cov}_{w_{\theta,J}}(s_\theta).
 \end{split}
 \tag{30.3}
$$
尤其沿参数方向 $v$ 的损失为零，当且仅当 $v^{\mathsf T}s_\theta(t)$ 在每格各自几乎处处为常数。常数可以因格而异。

**证明。** 两个得分的均值均为零。对完整记录用[第三章](03_campbell_integral_variance.md)的 Poisson 积分方差（向量情形可逐方向使用），得到第一式；对分格记录用独立 Poisson 计数且其方差等于均值，得到第二式。第一式按格拆开，再分别扣掉每格条件均值的外积，即为第三式。投影后的每一项是正权重乘一个方差，因此总和为零恰在每项为零时。也可以从条件期望看同一件事：已知分格计数时，完整得分的条件期望就是分格得分；条件协方差所余的部分在解除条件后正是第三式。

**例题 30.3（常量和斜率的损失不同）。** 在 $[0,1]$ 令 $\lambda_{\alpha,\beta}(t)=e^{\alpha+\beta t}$。当 $\beta=0$、$c=e^\alpha$，单点得分为 $(1,t)^{\mathsf T}$。分成两个等长格后，格内 $t$ 的方差各为 $(1/2)^2/12=1/48$，格强度合计 $c$。因此信息损失只有斜率的对角元不为零，值为 $c/48$；截距的方向含义是整段只做等比放大，不需要保存具体位置。

## 30.3 两套强度的差别也能拆开

**命题 30.4（相对熵的计数部分与位置部分）。** 若 $\lambda(t),\nu(t)$ 是两条在窗内有上下正界的确定强度，以 $P_\lambda,P_\nu$ 为完全记录律。则
$$
 \begin{split}
 D(P_\lambda\|P_\nu)&=\int_0^T[
       \lambda\log(\lambda/\nu)-\lambda+\nu]\,dt,\\
 D(P_\lambda\|P_\nu)-D(P_\lambda^{\rm bin}\|P_\nu^{\rm bin})
       &=\sum_J\Lambda_\lambda(J)D(w_{\lambda,J}\|w_{\nu,J}).
 \end{split}
 \tag{30.4}
$$
这里格内的 $D$ 是两个归一化位置密度的普通相对熵。

**证明。** 取（30.1）两个似然的对数比，再在 $P_\lambda$ 下用 Poisson 积分均值，得第一式。按格在强度比内写
$\log(\lambda/\nu)=\log(\Lambda_\lambda(J)/\Lambda_\nu(J))+\log(w_{\lambda,J}/w_{\nu,J})$，则第一部分相加恰给各 Poisson 格计数的对数比期望，剩下第二式。特别地，即使所有格的平均数完全相同，位置密度仍可能不同，因而完整记录能区分两套强度但分格记录不能。这是针对两套给定强度的比较，不要求先有光滑参数族。

## 30.4 小结：计数留下的是格内平均得分

总数的似然不是不精确，它精确衡量了总数可提供的信息。遗失部分只来自同一格内的相对强度变化。某一点导数给出零损失，和在全参数范围充分也不是一回事；后一件事需要格内条件分布不变。[下一章](31_poisson_high_resolution_optimal_time_bins.md)在固定参数处考察随着分格变细，损失减少的速度和较好的分格方法。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 设 $\lambda_\theta(t)=\theta f(t)$，其中 $\theta>0$，$f$ 已知且有上下正界。证明整个窗口总数充分，并求该统计量的 Fisher 信息。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 在例题 30.3 的 $\beta=0$ 处改成整个窗口只存一个总数，求完整记录与总数各自的 $2\times2$ 信息矩阵。若截距未知，为何总数对斜率的局部有效信息为零？

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 窗口 $[0,1]$ 的两个半段内，强度 $\lambda$ 依次为 $1+\delta,1-\delta$，而 $\nu$ 的顺序相反，$0<\delta<1$。只保存整窗总数时求两律的相对熵，再求精确时刻记录的相对熵。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 取 $\lambda_\theta(t)=e^\theta(1+\theta^2 t)$，$t\in[0,1]$、$-1<\theta<1$。证明在 $\theta=0$ 处只保存总数不损失局部信息，但总数并非该族的充分统计量。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 将原来的一格 $J$ 拆成 $A$、$B$，写出分格信息矩阵增加多少。说明其秩和它在什么条件下为零。

</div>
