# 第一百五十九章　截断 Haar 最大模的 Gumbel 波动：独立半径的非同分布极值

第 157 章给出固定环境比值下截断 Haar 的谱半径极限。极值的下一个精度需要注意：独立 Beta 半径虽有 $n$ 个，形状参数却从一增加到 $n$，只有靠近最大的若干参数的半径能参与最外根竞争。上一章统一的相对尾概率估计恰可控制这个增长但又很窄的区域。本章据此证明谱半径的平方在明确的中心和尺度下有 Gumbel 极限。

## 159.1　最高半径的中心与相邻形状的梯度

固定 $M=M_n\ge n$ 且 $M_n/n\to\gamma\in[1,\infty)$ 为有限常数。按第 157 章，$R(A)^2$ 在分布上等于相互独立的 $B_{k,n}\sim\operatorname{Beta}(k,M_n)$ 的最大值。对最大形状参数 $k=n$，记
$$
\mu_n=\frac n{n+M_n},\quad \sigma_n^2=\frac{nM_n}{(n+M_n)^2(n+M_n+1)},\quad
\delta_n=\frac{M_n}{(n+M_n)^2\sigma_n}.
$$
$\delta_n$ 是 Beta 均值 $k/(k+M_n)$ 在 $k=n$ 的导数（视 $k$ 为实变量）除以 $\sigma_n$，表示相邻形状参数之间的标准化均值间隔。直接化简得
$$
\delta_n^2=\frac{M_n(n+M_n+1)}{n(n+M_n)^2}\sim\frac{\gamma}{(1+\gamma)n}.
\tag{159.1}
$$
取 $a_n>0$ 为唯一满足
$$
\frac{\phi(a_n)}{\delta_n a_n^2}=1
\tag{159.2}
$$
的数。存在唯一性源于左侧在正半轴从无穷降至零，且导数严格负。由于 $\delta_n\to0$，得 $a_n\to\infty$。

**引理 159.1（精确中心的对数等价）。** 令 $b_n=\log(\delta_n^{-2})$，则
$$
a_n^2=b_n-2\log b_n-\log(2\pi)+o(1),\qquad a_n\sim\sqrt{\log n}.
\tag{159.3}
$$

**证明。** 对 (159.2) 取对数可得 $a_n^2=b_n-2\log a_n^2-\log(2\pi)$。右侧 $b_n\sim\log n$。由于 $a_n\to\infty$，首先 $a_n^2\le b_n$ 对充分大 $n$ 成立。再用该界代回等式得 $a_n^2\ge b_n-2\log b_n-\log(2\pi)$，故比值 $a_n^2/b_n\to1$。从而 $\log a_n^2=\log b_n+o(1)$，第二次代回即得第一式，第二式由 $b_n\sim\log n$ 得到。证毕。

对固定实数 $x$，令目标阈值
$$
t_n(x)=\mu_n+\sigma_n(a_n+x/a_n).
\tag{159.4}
$$
这个中心比最大单个 Beta 均值高约 $\sqrt{\log n}$ 个标准差，波动尺度却缩小到 $\sigma_n/a_n$。式 (159.3) 中的二阶对数校正会影响这一精细尺度，不能只使用 $\sqrt{\log n}$ 代替 $a_n$。

## 159.2　最高形状区域的尾概率比较

记 $J_n=\lfloor\sqrt n\log n\rfloor$、$j=n-k$。对 $0\le j\le J_n$，令 $\mu_{n-j}=(n-j)/(n-j+M_n)$、$\sigma_{n-j}^2=(n-j)M_n/[(n-j+M_n)^2(n-j+M_n+1)]$。以下所有公式对充分大的 $n$ 使用，此时 $n-J_n\ge n/2$。

**引理 159.2（最高形状区域的统一尾近似）。** 对任意固定实数 $x$，
$$
\Pr(B_{n-j,n}>t_n(x))=(1+o(1))\bar\Phi(a_n+x/a_n+\delta_n j)
\tag{159.5}
$$
其中 $o(1)$ 对 $0\le j\le J_n$ 一致。

**证明。** 视 $k$ 为实变量，$\mu'(k)=M_n/(k+M_n)^2$，$\mu''(k)=-2M_n/(k+M_n)^3=O(n^{-2})$ 在此区域一致。展开得 $\mu_n-\mu_{n-j}=\mu'(n)j+O(j^2/n^2)$。直接对 $\log\sigma_k$ 求导，或比较上面的显式方差比，得 $\sigma_{n-j}/\sigma_n=1+O(j/n)$，因为所有 $k$、$M_n$ 和它们的和在此区域均与 $n$ 同阶。故实际标准化阈值为
$$
\frac{t_n(x)-\mu_{n-j}}{\sigma_{n-j}}
=a_n+x/a_n+\delta_n j+O((\log n)^2/\sqrt n),
$$
其中利用 $j\le\sqrt n\log n$、$\sigma_n\asymp n^{-1/2}$、$\delta_n\asymp n^{-1/2}$。阈值统一在 $[1,L\log n]$ 内，$L$ 可取仅依固定 $x,\gamma$ 的充分大常数。因此形状参数在合法的统一区间内，定理 158.3 将 Beta 尾转化成相对精确的 Gaussian 尾；推论 158.4 说明阈值误差不改变其相对主项（$O((\log n)^3/\sqrt n)\to0$）。得结论。证毕。

**引理 159.3（远离最高形状的总贡献可忽略）。** 对相同阈值，
$$
\sum_{k<n-J_n}\Pr(B_{k,n}>t_n(x))\to0.
\tag{159.6}
$$

**证明。** 第 157.4 题的 Gamma 耦合证明 $\operatorname{Beta}(k,M_n)$ 随 $k$ 一阶随机递增。因此各个 $k<n-J_n$ 的尾概率不超过最高边界变量 $B_{n-J_n,n}$ 的尾概率。由 (159.5)，它等价于 $\bar\Phi(a_n+x/a_n+\delta_n J_n)$。结合 (159.1)，$\delta_n J_n\ge c_0\log n$ 对某个固定 $c_0>0$ 成立，且 $a_n+x/a_n$ 正。于是由第 158.5 题或 Mills 上界，乘以至多 $n$ 项仍趋零。证毕。

## 159.3　Gaussian 尾的算术序列求和

**引理 159.4（增长阈值和缩小间隔的尾和）。** 若 $v\to\infty$、$\delta>0$ 且 $\delta v\to0$，则
$$
\sum_{j=0}^\infty\bar\Phi(v+\delta j)\sim\frac{\phi(v)}{\delta v^2}.
\tag{159.7}
$$

**证明。** 对正的单调函数用积分夹逼，有
$$
\frac1\delta\int_v^\infty\bar\Phi(u)du\le\sum_{j=0}^\infty\bar\Phi(v+\delta j)\le\bar\Phi(v)+\frac1\delta\int_v^\infty\bar\Phi(u)du.
$$
令 $u=v+w/v$，用 Mills 界可得对固定 $w\ge0$，$\bar\Phi(v+w/v)/(\phi(v)/v)\to e^{-w}$，并且该比值不超过 $e^{-w}$（利用 $\phi(v+w/v)/\phi(v)=e^{-w-w^2/(2v^2)}$）。因此由支配收敛，
$$
\int_v^\infty\bar\Phi(u)du\sim\phi(v)/v^2.
$$
又 $\bar\Phi(v)\sim\phi(v)/v$，其和积分主项除以 $\delta$ 的比为约 $\delta v\to0$。两界相同即得结论。证毕。

**命题 159.5（临界阈值的期望超阈计数）。** 对 (159.4)，
$$
\sum_{k=1}^n\Pr(B_{k,n}>t_n(x))\to e^{-x},\qquad
\max_{1\le k\le n}\Pr(B_{k,n}>t_n(x))\to0.
\tag{159.8}
$$

**证明。** 令 $v=a_n+x/a_n$。由 (159.1)、(159.3)，$v\to\infty$ 且 $\delta_n v\to0$，故引理 159.4 给尾和约为 $\phi(v)/(\delta_n v^2)$。由定义 (159.2)，
$$
\frac{\phi(v)}{\delta_n v^2}
=\frac{\phi(a_n)}{\delta_n a_n^2}\cdot\exp(-x-x^2/(2a_n^2))\frac{a_n^2}{v^2}\to e^{-x}.
$$
这和只取 $j\le J_n$ 的尾和有相同极限：在 $j>J_n$ 的尾和用积分夹逼，其上界为 $\bar\Phi(v+\delta_n J_n)+\delta_n^{-1}\int_{v+\delta_n J_n}^\infty\bar\Phi$，阈值至少常数倍 $\log n$，由 Mills 界及 (159.7) 证明中的积分估计，二者均是趋零的超多项式小量（$\delta_n^{-1}=O(\sqrt n)$）。引理 159.2 的统一相对误差允许把该有限尾和替换为对应 Beta 概率和，再由引理 159.3 抛弃剩余形状，得到第一式。最后最大尾概率由随机序是 $k=n$ 项，近似 $\bar\Phi(v)$，因 $v\to\infty$ 而趋零。证毕。

## 159.4　Gumbel 谱半径与超阈 Poisson 计数

**定理 159.6（截断 Haar 谱半径的 Gumbel 极限）。** 在上述 $M_n\ge n$、有限正比例极限的条件下，
$$
\Pr\left(a_n\left(\frac{R(A)^2-\mu_n}{\sigma_n}-a_n\right)\le x\right)\longrightarrow \exp(-e^{-x}),\qquad x\in\mathbb R.
\tag{159.9}
$$
更一般地，所有模平方超过 $t_n(x)$ 的特征值数目趋于均值 $e^{-x}$ 的 Poisson 分布。

**证明。** 由独立 Beta 半径表示（定理 157.1），超过阈值的计数在分布上是独立 Bernoulli 变量之和，各成功概率 $p_{k,n}=\Pr(B_{k,n}>t_n(x))$。命题 159.5 给 $\sum_kp_{k,n}\to e^{-x}$、$\max_kp_{k,n}\to0$，因此 $\sum_kp_{k,n}^2\le(\max_kp_{k,n})\sum_kp_{k,n}\to0$。其特征函数为 $\prod_k[1+p_{k,n}(e^{it}-1)]$。取一的邻域内对数并用 $\log(1+u)=u+O(|u|^2)$，极限为 $\exp(e^{-x}(e^{it}-1))$，即 Poisson 特征函数。故计数弱收敛。由于最大模平方不超过阈值等价于此计数为零，而零点概率在非负整数弱收敛下收敛，得到 (159.9) 中的 Gumbel 分布函数。证毕。

若希望描述谱半径本身而非平方，令 $r_n^*=\sqrt{\mu_n+\sigma_na_n}$。因为 $r_n^*$ 以及 $R(A)$ 都依概率趋于 $1/\sqrt{1+\gamma}>0$（后者由第 157.3 节给出），有
$$
\frac{2r_n^* a_n}{\sigma_n}(R(A)-r_n^*)
\Rightarrow\text{标准 Gumbel 分布}.
$$
理由是 (159.9) 左侧变量等于 $(a_n/\sigma_n)(R(A)+r_n^*)(R(A)-r_n^*)$，相应倍数 $2r_n^*/(R(A)+r_n^*)$ 依概率趋一，应用 Slutsky 即可。中心上移量在平方坐标为 $\sigma_na_n$，波动尺度为 $\sigma_n/a_n$；两者相差一个 $a_n^2$ 的因子。

本章证明的是 $M_n/n$ 有限且 $M_n\ge n$ 的模型。不能只把 $\gamma$ 替换为零或无穷而宣布同一证明适用，因为第 158 章形状参数的同阶条件及上一章矩阵球密度的证明范围都可能失效。宏观圆律与极值中心极限是不同精度的命题。

## 习题

[查看本章题解](SOLUTIONS.md#第一百五十九章)

<div data-mb-exercise="ch159-ex01">

**习题 159.1。** 设 $M_n=n$。求 $\mu_n,\sigma_n,\delta_n$ 的精确式，并将 $a_n^2$ 写成 $\log n$ 及 $\log\log n$ 的渐近展开，保留常数项。

</div>

<div data-mb-exercise="ch159-ex02">

**习题 159.2。** 证明 $\Pr(B_{n,n}>t_n(x))\sim\delta_n a_n e^{-x}$，并解释为什么直接将 $n\Pr(B_{n,n}>t_n(x))$ 当成全部谱点超阈数期望会得到错误的尺度。

</div>

<div data-mb-exercise="ch159-ex03">

**习题 159.3。** 用独立 Bernoulli 超阈计数的极限，计算标准化谱半径的极限中位数；并求极限中超过阈值 $t_n(0)$ 的特征值数恰好为二的概率。

</div>

<div data-mb-exercise="ch159-ex04">

**习题 159.4。** 说明 Gumbel 定理中的 $\mu_n$ 为什么不能一般地替换为 $1/(1+\gamma)$，即使 $M_n/n\to\gamma$。给出一个使这种替换误差超过 Gumbel 尺度的具体参数序列。

</div>

<div data-mb-exercise="ch159-ex05">

**习题 159.5。** 设 $R_{(2),n}$ 为第二大特征值模。使用定理 159.6 的 Poisson 超阈计数给出 $a_n((R_{(2),n}^2-\mu_n)/\sigma_n-a_n)$ 的极限分布函数，并与最大值的 Gumbel 分布比较。

</div>
