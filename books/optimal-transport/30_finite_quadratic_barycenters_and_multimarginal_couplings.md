# 第三十章　几份有限支撑的分布怎样在高维取 Wasserstein 重心

第十一章利用实线分位数求出了 Wasserstein 重心，但高维欧氏空间没有一个同时兼顾所有方向的排序。即使每份分布都只有有限个原子，重心的未知支撑仍可能位于原有节点之外。本章将有限输入分布的二次 Wasserstein 重心精确降为一个多边缘耦合问题，再证明存在支撑具有线性规模上界的最优重心。整个论证不要求把高维分布压到同一条实线。

## 30.1　有限输入与未知重心

在 $\mathbb R^d$ 中给定 $m\ge2$ 份有限支撑概率分布
$$
 \mu_r=\sum_{i=1}^{n_r} a_{ri}\delta_{x_{ri}},\qquad
 a_{ri}>0,\quad \sum_i a_{ri}=1,\qquad r=1,\ldots,m .
$$
假设每一份分布自身的原子位置 $x_{ri}$ 互不相同（不同分布之间可以重合）；零质量节点可先删去，重复原子可先合并。取权重 $\lambda_r>0$ 且 $\sum_r\lambda_r=1$。在所有二阶矩有限的概率分布 $\nu\in\mathcal P_2(\mathbb R^d)$ 上定义
$$
 J(\nu)=\sum_{r=1}^m\lambda_r W_2^2(\nu,\mu_r).
 \tag{30.1}
$$
重心就是 $J$ 的全局最小点。这里没有预先要求 $\nu$ 的支撑有限，更没有要求它必须在输入原子的并集中。

对任意固定位置组 $\boldsymbol x=(x_1,\ldots,x_m)$，记
$$
 z(\boldsymbol x)=\sum_r\lambda_r x_r,\qquad
 c(\boldsymbol x)=\sum_r\lambda_r|x_r-z(\boldsymbol x)|^2.
$$

**引理 30.1（加权方差恒等式）。** 对任意 $y\in\mathbb R^d$，
$$
 \sum_r\lambda_r|x_r-y|^2=c(\boldsymbol x)+|z(\boldsymbol x)-y|^2,
 \qquad
 c(\boldsymbol x)=\sum_{r<s}\lambda_r\lambda_s|x_r-x_s|^2.
 \tag{30.2}
$$

**证明。** 写 $x_r-y=(x_r-z)+(z-y)$，交叉项之和因 $\sum_r\lambda_r(x_r-z)=0$ 消失，平方项给第一式。将第二式右端对所有有序对求和再除以二，利用 $\sum_r\lambda_r=1$，展开得到 $\sum_r\lambda_r|x_r|^2-|\sum_r\lambda_r x_r|^2$，正是 $c(\boldsymbol x)$。证毕。

因而固定一个位置组时，完全不受限制的最佳重心位置恰是它们的加权 Euclidean 平均，而不是输入位置中的一个节点。

## 30.2　把任意重心的各个耦合重新拼接

在有限笛卡尔积 $\prod_{r=1}^m \{1,\ldots,n_r\}$ 上定义多边缘耦合数组 $\pi_{\boldsymbol i}\ge0$，其每个坐标边缘固定为 $a_{ri}$：
$$
 \sum_{\boldsymbol i:\,i_r=i}\pi_{\boldsymbol i}=a_{ri},
     \qquad r=1,\ldots,m,\quad i=1,\ldots,n_r.
 \tag{30.3}
$$
记可行集合为 $\Pi_m$，它是非空紧凸多面体（例如乘积数组 $\prod_r a_{ri_r}$ 可行），总和为一。写
$$
 z_{\boldsymbol i}=\sum_r\lambda_r x_{r i_r},\qquad
 c_{\boldsymbol i}=c(x_{1i_1},\ldots,x_{mi_m}).
$$

**定理 30.2（有限多边缘重心等价）。** 有
$$
 \min_{\nu\in\mathcal P_2(\mathbb R^d)}J(\nu)
 =\min_{\pi\in\Pi_m}\sum_{\boldsymbol i}c_{\boldsymbol i}\pi_{\boldsymbol i}.
 \tag{30.4}
$$
右侧有最优数组 $\pi_*$；对任一这样的数组，
$$
 \nu_*=\sum_{\boldsymbol i}\pi_{*,\boldsymbol i}\delta_{z_{\boldsymbol i}}
 \tag{30.5}
$$
都是左侧的最优重心。

**证明。** 先取任意多边缘数组 $\pi$，令 $\nu=z_\#\pi$ 为按加权平均位置推出的分布。对于第 $r$ 份分布，从同一数组取 $(z_{\boldsymbol i},x_{ri_r})$ 的联合律，恰给 $\nu,\mu_r$ 的一个耦合。因此
$$
 J(\nu)\le\sum_{\boldsymbol i}\pi_{\boldsymbol i}\sum_r
            \lambda_r|z_{\boldsymbol i}-x_{ri_r}|^2
         =\sum_{\boldsymbol i}c_{\boldsymbol i}\pi_{\boldsymbol i}.
 \tag{30.6}
$$

反过来取任意 $\nu\in\mathcal P_2$。对每个 $r$ 选择一个 $\nu,\mu_r$ 间的最优耦合 $\eta_r$。最优耦合存在是 Wasserstein 二次输运的基本存在性结论；在这里也可由边缘固定保证耦合集一致紧，再用非负连续费用 $|y-x|^2$ 的弱下半连续性得到。将 $\eta_r$ 限制到第二坐标原子 $x_{ri}$，得到第一坐标上的次概率测度 $\eta_{ri}$；其和为 $\nu$，故每个均绝对连续于 $\nu$。记 Radon–Nikodym 密度为 $p_{ri}(y)$，则 $p_{ri}\ge0$、$\sum_i p_{ri}=1$ 几乎处处，且 $\int p_{ri}\,d\nu=a_{ri}$。

据此构造位置 $y$ 和多个标签组成的联合律：
$$
 d\rho(y,\boldsymbol i)=\nu(dy)\prod_{r=1}^m p_{r i_r}(y).
 \tag{30.7}
$$
沿除 $i_r$ 以外的标签求和，恰还原 $\nu(dy)p_{r i_r}(y)=\eta_{r i_r}(dy)$。因此积分掉 $y$ 的数组 $\pi_{\boldsymbol i}=\rho(\mathbb R^d,\boldsymbol i)$ 属于 $\Pi_m$。使用 (30.2)，
$$
 \begin{aligned}
 J(\nu)
 &=\int\sum_r\lambda_r|y-x_{ri_r}|^2\,d\rho(y,\boldsymbol i)\\
 &=\sum_{\boldsymbol i}c_{\boldsymbol i}\pi_{\boldsymbol i}
     +\int |y-z_{\boldsymbol i}|^2\,d\rho(y,\boldsymbol i)
 \ge \min_{\widetilde\pi\in\Pi_m}\sum_{\boldsymbol i}
                    c_{\boldsymbol i}\widetilde\pi_{\boldsymbol i}.
 \end{aligned}
 \tag{30.8}
$$
再由紧性知右侧有限规划有最优解。对其应用 (30.6)，和 (30.8) 夹逼相等，同时给出左侧最优解 (30.5)。证毕。

这个拼接没有假定各输入本来具有某个联合律。联合律是通过共同变量 $y$ 以及给定 $y$ 后对不同输入分别取条件标签构造出来。加权方差恒等式恰把共同位置变量消去，因此最终只需优化一张有限多维数组。

## 30.3　所有最优重心都只出现在有限候选位置上

**推论 30.3（最优重心的支撑与耦合刻画）。** 若 $\nu$ 是 (30.1) 的任一最优解，则存在 (30.4) 右侧的最优数组 $\pi$，使 $\nu=z_\#\pi$。特别地，所有最优重心都支撑在有限集合
$$
 \mathcal Z=\left\{\sum_r\lambda_r x_{ri_r}:
                       1\le i_r\le n_r\right\}.
 \tag{30.9}
$$

**证明。** 对这个最优 $\nu$ 使用 (30.7)–(30.8) 的构造。左侧已经是全局最优值，而 (30.8) 的第一项不少于多边缘最优值，第二项非负。由等价定理，两项必须分别达到相应下界。因此 $\pi$ 最优，且 $|y-z_{\boldsymbol i}|^2=0$ 对 $\rho$ 几乎处处，即 $y$ 恰等于该标签组的加权平均位置。将 $\rho$ 投影到 $y$ 得 $\nu=z_\#\pi$，支撑结论立即成立。证毕。

这一推论不同于只构造出某个有限支撑的重心；它说明即使最初允许任意二阶矩有限的候选分布，所有最优重心的位置都被限制在 (30.9) 内。但 $\mathcal Z$ 的基数仍可能达到 $\prod_r n_r$，因此还需要更细的支撑规模结论。

## 30.4　为什么存在只用少数位置的最优解

将 (30.3) 记成线性方程 $D\pi=a$。矩阵的列对应标签组 $\boldsymbol i$，每一列在 $m$ 个边缘块内各有一个一，其余为零。设 $N=\sum_r n_r$ 为边缘方程的数量。由于每个边缘块内所有行相加都是同一条总和等式，至少存在 $m-1$ 个独立行关系，因此
$$
 \operatorname{rank}D\le N-m+1 .
$$
事实上对于完整笛卡尔积，上式取等：任何行关系可以写作 $\sum_r u_{ri_r}=0$ 对所有标签组成立。固定其他标签单独改变某个 $i_r$，知该块内所有 $u_{ri}$ 都相同；而这 $m$ 个块常数只需总和零，正好组成 $m-1$ 维关系空间。

**定理 30.4（线性规模的最优支撑）。** 存在一个多边缘最优数组，正质量标签组数量不超过 $\sum_r n_r-m+1$。因此至少有一个最优重心的原子数不超过此值。

**证明。** 取任一最优数组 $\pi$，其正质量支撑 $I_+$ 若含有超过 $\operatorname{rank}D$ 个标签组，则对应列线性相关。存在非零向量 $d$ 支撑于 $I_+$ 且 $Dd=0$。因等式包含总和约束，$\sum_{\boldsymbol i}d_{\boldsymbol i}=0$，所以 $d$ 同时有正负坐标。取充分小的 $t>0$，两份数组 $\pi+td,\pi-td$ 均非负且满足等式，属于 $\Pi_m$。

若 $c^\mathsf Td\ne0$，其中一个方向会严格降低费用，与最优性矛盾。故 $c^\mathsf Td=0$，沿 $d$ 方向可在不变更费用的条件下移动。取 $t=\min_{d_{\boldsymbol i}<0}\pi_{\boldsymbol i}/(-d_{\boldsymbol i})>0$，则至少一处正质量降为零，且其他条目仍非负，零支撑外条目保持零。重复这个有限减少支撑的步骤，最终得到不超过秩的最优支撑。由 (30.5) 推出重心支撑上界；若多个标签组映到同一个 $z$，原子数还会进一步减少。证毕。

这个上界针对存在某个稀疏最优解，而非所有最优解都满足。多个最优数组可以混合而保持最优，此时其支撑可能增大。

## 30.5　高维非唯一的具体例子

取 $m=3,d=2$，$\lambda_r=1/3$。第一份分布在 $\pm e_1$ 处各有质量 $1/2$，第二份分布在 $\pm e_2$ 处各有质量 $1/2$，第三份分布为 $\delta_0$。对任意标签组 $(\pm e_1,\pm e_2,0)$，
$$
 z=(\pm e_1\pm e_2)/3,\qquad
 c=\frac23-|z|^2=\frac49 .
$$
因此所有耦合数组费用均为 $4/9$，由 (30.4) 都是最优的。若两个非零输入标签总取相同符号，重心在 $(1/3,1/3)$ 和 $(-1/3,-1/3)$ 各有一半质量；若总取相反符号，重心在 $(1/3,-1/3)$ 与 $(-1/3,1/3)$；若两符号独立，重心在上述四个位置各有质量 $1/4$。

这显示了两个边界：高维有限支撑重心不保证唯一，且定理30.4的存在性稀疏上界在这里为 $2+2+1-3+1=3$，独立标签重心却有四个原子，所以该上界不能错误地要求所有最优重心成立。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　位置组的费用。** 取实线上三个位置 $0,2,5$ 和权重 $(1/2,1/4,1/4)$，求 $z,c$，并用两两距离形式 (30.2) 核对 $c$。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　点质量重心。** 若所有输入均为点质量 $\mu_r=\delta_{x_r}$，证明重心唯一，给最小值和最优重心。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　候选位置数和稀疏数。** 四份分布各自有 $n_r=(2,3,4,5)$ 个原子。求候选标签组数量与定理30.4给出的稀疏最优重心原子数上界。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　完整多边缘方程的秩。** 对三份分布各有两个标签，证明矩阵 $D$ 的秩为四；为何这立即限制某个最优耦合数组的正质量格子数？

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　最优重心的混合。** 对第30.5节的高维例子，取同号和异号两个最优耦合数组的等权混合。给出对应重心及费用，说明它为何不违反定理30.4。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
