# 第二十六章　局部依赖下的 Chen–Stein Poisson 近似

局部依赖的指示变量可由相互独立的基础观测通过重叠指标集构造。例如，在独立 Bernoulli 序列中统计相邻两项均成功的次数：相邻窗口共享一个观测，而不相交窗口相互独立。对这类计数，独立 Bernoulli 和的耦合界不能直接使用。本章利用 Poisson 分布的 Stein 方程建立局部依赖下的近似界，分别控制邻域内边际概率乘积与联合成功概率之和。

## 26.1　Poisson 分布的 Stein 方程

取 $Z\sim\operatorname{Pois}(\lambda)$，$\lambda>0$。由 $k\mathbb P(Z=k)=\lambda\mathbb P(Z=k-1)$，对有界 $g$ 有 $\mathbb E[\lambda g(Z+1)-Zg(Z)]=0$。若 $h$ 为事件的示性函数，可将差 $h(W)-\mathbb Eh(Z)$ 表示为相同形式的算子作用，从而将分布近似误差转化为关于 $W$ 的期望估计。

**引理 26.1（一个有界差分的 Stein 解）。** 给定 $\lambda>0$ 和任意 $h=\mathbf1_A$，存在定义于正整数的 $g$ 使
$$
\lambda g(k+1)-kg(k)=h(k)-\mathbb E h(Z),\qquad k\ge0
\tag{26.1}
$$
（$k=0$ 时第二项作零），且 $\sup_{k\ge1}|g(k+1)-g(k)|\le1$。

**证明。** 构造移民—死亡过程：初始有 $k$ 个个体，各自具有相互独立的速率为一的指数寿命；新个体按速率为 $\lambda$ 的 Poisson 过程到达，并具有独立的速率为一的指数寿命。时刻 $t$ 的个体数 $Y_t^k$ 服从 $\operatorname{Bin}(k,e^{-t})+\operatorname{Pois}(\lambda(1-e^{-t}))$ 的分布，两项相互独立；新到达个体在时刻 $t$ 存活的概率（给定到达时刻 $s$）为 $e^{-(t-s)}$，由独立抽稀得到相应的 Poisson 参数。具体地，给定到达总数，未排序的到达时刻可取为区间上的独立均匀变量，故每个到达个体独立存活的平均概率为 $(1-e^{-t})/t$（$t>0$）；将此二项条件分布与总到达数的 Poisson 分布混合，即得上述参数。所用的给定点数及独立抽稀性质见《点过程》第四章定理 4.4 与第五章引理 5.5 的一维时间版本，$t=0$ 时无需抽稀。由指数分布的无记忆性得到转移半群 $P_t$；若初始个体数为独立的 Poisson 变量 $Z$，初始个体中存活者的个数服从 $\operatorname{Pois}(\lambda e^{-t})$，故该过程的个体数分布仍与 $Z$ 相同。

将以 $k$ 和 $Z$ 为初始个体数的两个过程耦合，使新到达个体及其寿命相同；当两组初始个体均已死亡时，两过程在该时刻的个体数相等。故 $|P_t h(k)-\mathbb E h(Z)|\le(k+\lambda)e^{-t}$。定义
$$
H(k)=-\int_0^\infty [P_t h(k)-\mathbb E h(Z)]\,dt .
$$
该积分绝对收敛且 $|H(k)|\le k+\lambda$。由半群与绝对可积性，
$$
P_sH(k)-H(k)=\int_0^s[P_t h(k)-\mathbb E h(Z)]\,dt.
$$
短时内从 $k$ 出发，恰增一、恰减一的概率一阶分别为 $\lambda s$、$ks$。可用前述分布，将“初始离开”和“新到而仍在”看作独立的二项与 Poisson 变量；两者总数的二阶下降阶乘是 $O_k(s^2)$，与 $H$ 的线性上界一起使两次以上的改动对期望只贡献 $O_k(s^2)$。于是把上式除以 $s$ 后取右极限，得
$$
\lambda[H(k+1)-H(k)]+k[H(k-1)-H(k)]=h(k)-\mathbb E h(Z).
$$
令 $g(k)=H(k)-H(k-1)$（$k\ge1$），得到 (26.1)。

再将初始个体数为 $k-1,k,k+1$ 的三个过程耦合，使基础个体及新到达个体一致，新增的两个初始个体独立地以概率 $e^{-t}$ 存活。若基础过程的个体数为 $Y$，$P_t h(k+1)-2P_t h(k)+P_t h(k-1)$ 因此等于
$$
e^{-2t}\,\mathbb E[h(Y+2)-2h(Y+1)+h(Y)].
$$
括号的绝对值至多二，所以 $|g(k+1)-g(k)|\le\int_0^\infty 2e^{-2t}dt=1$，完成证明。

## 26.2　局部依赖的 Chen–Stein 误差界

设 $X_i$ 是 Bernoulli 变量，未必相互独立，$p_i=\mathbb E X_i$，$W=\sum_iX_i$，$\lambda=\sum_i p_i$。对每个 $i$ 给一个含 $i$ 的索引邻域 $B_i$，要求 $X_i$ 独立于邻域外的**整个向量** $(X_j)_{j\notin B_i}$。不要求邻域内的变量独立，两两不相关也不能替代这里的向量独立。

**定理 26.2（局部依赖的 Chen–Stein 界）。** 定义
$$
b_1=\sum_i \sum_{j\in B_i}p_i p_j,\qquad
b_2=\sum_i \sum_{j\in B_i\setminus\{i\}}\mathbb E(X_iX_j).
$$
则
$$
d_{\rm TV}(\mathcal L(W),\operatorname{Pois}(\lambda))\le b_1+b_2 .
\tag{26.2}
$$

**证明。** 若 $\lambda=0$，所有 Bernoulli 变量几乎必然为零，结论直接成立。否则用引理 26.1 比较事件 $A$ 的概率。记 $W_i=\sum_{j\notin B_i}X_j$。独立性给 $\mathbb E[X_i g(W_i+1)]=p_i\mathbb E g(W_i+1)$，故
$$
\mathbb P(W\in A)-\mathbb P(Z\in A)
=\sum_i p_i\,\mathbb E[g(W+1)-g(W_i+1)]
-\sum_i\mathbb E[X_i(g(W)-g(W_i+1))].
$$
对第一个求和项，$W+1$ 与 $W_i+1$ 的差是 $\sum_{j\in B_i}X_j$，用差分界后总贡献至多 $b_1$。第二项只有在 $X_i=1$ 时有贡献，此时 $W-(W_i+1)=\sum_{j\in B_i\setminus\{i\}}X_j\ge0$，且两处的 $g$ 都在正整数上评价。再用差分界并求期望，得到 $b_2$。对所有 $A$ 取上确界得结论。

$b_1$ 为邻域内各指标边际成功概率乘积的总和，$b_2$ 为不同邻域指标的联合成功概率之和。由于总变差距离不超过一，右侧界超过一时不能给出更强的估计。此处采用常数为一的差分界，未使用可随 $\lambda$ 增大而改善的更精细界。

## 26.3　重叠事件的 Poisson 极限

令 $Y_1,\ldots,Y_n$ 相互独立且服从 Bernoulli$(p)$，取 $X_i=Y_iY_{i+1}$，$1\le i\le m=n-1$。每个指标对应相邻两个基础试验同时成功的事件。$B_i$ 可取有效范围内指标 $i-1,i,i+1$；邻域外各 $X_j$ 所依赖的原始 $Y$ 与 $X_i$ 所依赖的两个基础变量均不重叠，故满足指标与整个邻域外向量独立的条件。

每个 $p_i=p^2$，两个相邻指标同时成功等价于三个连续基础试验均成功，故 $\mathbb E(X_iX_{i+1})=p^3$。用有序邻居计数得到
$$
\lambda=mp^2,\qquad b_1=(3m-2)p^4,\qquad b_2=2(m-1)p^3
\quad(m\ge1).
$$
当 $p=c/\sqrt n$（只考虑 $p\le1$ 的样本量）时，$\lambda\to c^2$，$b_1=O(n^{-1})$、$b_2=O(n^{-1/2})$。再用[上一章](25_poisson_binomial_and_coupling_bounds.md)对 Poisson 均值变动的配对，得 $W$ 在总变差下趋于 $\operatorname{Pois}(c^2)$。即使有重叠，只要三连发的总机会也随样本量消失，计数的 Poisson 近似仍成立；若邻居总在一起发生，$b_2$ 就可能根本不消失。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 设六个基础试验相互独立，单个试验的成功概率为 $p=0.1$，统计相邻两项均成功的窗口数。求 Poisson 参数、$b_1,b_2$ 及至少一个窗口成功事件的绝对概率误差界。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 将相邻对改为连续三盆皆冒芽的窗口，设 $n\ge5$。给出合适的依赖邻域与 $b_1,b_2$，并证明当 $p=c n^{-1/3}$ 时，总窗口数在总变差下趋于 $\operatorname{Pois}(c^3)$。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** $n\ge3$，以概率 $q=n/[2(n-1)]$ 从 $n$ 个位置均匀选恰好两个标记，否则一个都不选，令 $X_i$ 为是否入选。证明任意两个 $X_i$ 独立，但取 $B_i=\{i\}$ 不满足定理要求。说明若错误地采用该邻域将导出何种错误的极限分布。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 有 $n$ 组，每组两个指标，两者都等于同一个 Bernoulli$(1/(2n))$；各组相互独立。为每个指标取其所在组作邻域，求 $\lambda,b_1,b_2$。利用成功总数的奇偶性，建立其分布与相应 Poisson 分布的总变差距离的严格正下界。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 当所有指标相互独立时，取最小的邻域，证明 (26.2) 恢复 (25.2) 的平方和上界。比较该界与上一章逐项耦合所得的较精细界。

</div>

## 继续阅读

Louis H. Y. Chen，[Poisson Approximation for Dependent Trials](https://doi.org/10.1214/aop/1176996359)，The Annals of Probability，1975。
